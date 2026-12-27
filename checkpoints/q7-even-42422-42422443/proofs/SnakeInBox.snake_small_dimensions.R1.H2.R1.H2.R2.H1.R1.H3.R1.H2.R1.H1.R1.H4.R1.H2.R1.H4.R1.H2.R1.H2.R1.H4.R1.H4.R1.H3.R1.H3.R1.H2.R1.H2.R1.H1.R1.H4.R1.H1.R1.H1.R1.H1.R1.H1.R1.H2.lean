import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s31881 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3228009) (lf 90117) (lf 90117)) (node (lf 1384489) (lf 117659958689846) (lf 1384489) (lf 1384489)) (node (lf 6107521091) (lf 124809066274904) (lf 6107521091) (lf 6107521091)) (node (lf 16175177901) (lf 990879888884105236) (lf 16175177901) (lf 16175177901))) (node (node (lf 1138699) (lf 15033171973) (lf 1138699) (lf 1138699)) (node (lf 8707709976289488437388) (lf 126459138850916) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6107586627) (lf 1022431474957811738) (lf 6107586627) (lf 6107586627)) (node (lf 8523800679) (lf 972859989864153110) (lf 8523800679) (lf 8523800679))) (node (node (lf 14161191059) (lf 1026920779524898870) (lf 14161191059) (lf 14161191059)) (node (lf 101717107957927) (lf 1026943867054456884) (lf 101717107957927) (lf 101717107957927)) (node (lf 120410684874907) (lf 108864268427334) (lf 120410684874907) (lf 120410684874907)) (node (lf 3244301) (lf 990893084097576996) (lf 3244301) (lf 3244301))) (node (node (lf 12684845205) (lf 1035947770123173978) (lf 12684845205) (lf 12684845205)) (node (lf 175926021586976) (lf 119852807913548) (lf 175926021586976) (lf 175926021586976)) (node (lf 107598678076771388835266596) (lf 122058408296460) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3506491) (lf 120958627938360) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1597575) (lf 3506547) (lf 1597575) (lf 1597575)) (node (lf 12416589993) (lf 131953878499386) (lf 12416589993) (lf 12416589993)) (node (lf 1695823) (lf 124809334849548) (lf 1695823) (lf 1695823)) (node (lf 16040911055) (lf 828743702276407316) (lf 16040911055) (lf 16040911055))) (node (node (lf 1155085) (lf 16912539772) (lf 1155085) (lf 1155085)) (node (lf 1071961176328683662) (lf 9371783753541599313964) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 12544308436063486509076) (lf 124805308022816) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 2056411) (lf 972862188887408666) (lf 2056411) (lf 2056411))) (node (node (lf 10256777027746147745798) (lf 5637767173) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 3825655849) (lf 9371873831031705026614) (lf 3825655849) (lf 3825655849)) (node (lf 122610245099727) (lf 1022425980218163268) (lf 122610245099727) (lf 122610245099727)) (node (lf 3211543) (lf 828753597881057318) (lf 3211543) (lf 3211543))) (node (node (lf 990879889287708812) (lf 1080989263820882020) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 97926090784102505085681668) (lf 1080990361923141708) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 127008761233574) (lf 7305586271203111387150) (lf 127008761233574) (lf 127008761233574)) (node (lf 3260743) (lf 114361826607184) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1105927) (lf 3441023) (lf 1105927) (lf 1105927)) (node (lf 12550758563) (lf 123159127523406) (lf 12550758563) (lf 12550758563)) (node (lf 8191291231262545068174) (lf 124809469083662) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16175177905) (lf 6493974572352735019030) (lf 16175177905) (lf 16175177905))) (node (node (lf 927820697673220230) (lf 1080958476085460999) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 3959857203) (lf 8855446056262632734764) (lf 3959857203) (lf 3959857203)) (node (lf 999917878962176198) (lf 103365233893414) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 1720444884832141374) (lf 7674674284960909033504) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 3825475609) (lf 113258758045774) (lf 3825475609) (lf 3825475609)) (node (lf 103916399648939) (lf 981886979388571706) (lf 103916399648939) (lf 103916399648939)) (node (lf 123710025212121) (lf 124809469624400) (lf 123710025212121) (lf 123710025212121)) (node (lf 3178789) (lf 122058408591408) (lf 3178789) (lf 3178789))) (node (node (lf 12013838499) (lf 1144052852877934716) (lf 12013838499) (lf 12013838499)) (node (lf 113812943986883) (lf 1144037459110920276) (lf 113812943986883) (lf 113812943986883)) (node (lf 909387) (lf 7674638246268285353998) (lf 909387) (lf 909387)) (node (lf 3490133) (lf 990906280384790596) (lf 3490133) (lf 3490133)))) (node (node (node (lf 79791760605869320014184452) (lf 1089612) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 103915460059277) (lf 125358687682646) (lf 103915460059277) (lf 103915460059277)) (node (lf 101553310987325458780586000) (lf 1022408384944848918) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2007251) (lf 7674674279463350894614) (lf 2007251) (lf 2007251))) (node (node (lf 10805715085) (lf 119855827861556) (lf 10805715085) (lf 10805715085)) (node (lf 11363716796102272647188) (lf 123151745384500) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 15101272217) (lf 124809335144496) (lf 15101272217) (lf 15101272217)) (node (lf 3195139) (lf 882793494874718240) (lf 3195139) (lf 3195139))) (node (node (lf 1270046982567772170) (lf 138547525812308) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 4228341815) (lf 8412679170193105797178) (lf 4228341815) (lf 4228341815)) (node (lf 123709622460577) (lf 5903633720499123699724) (lf 123709622460577) (lf 123709622460577)) (node (lf 3260721) (lf 120958091067440) (lf 3260721) (lf 3260721))) (node (node (lf 1026913085091496068) (lf 12482723892) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 5973286981) (lf 9371972930014716657754) (lf 5973286981) (lf 5973286981)) (node (lf 1859755) (lf 122055320993806) (lf 1859755) (lf 1859755)) (node (lf 3539291) (lf 972891875701358672) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 155659) (lf 3359083) (lf 155659) (lf 155659)) (node (lf 7046766631) (lf 126456051843126) (lf 7046766631) (lf 7046766631)) (node (lf 13893197963) (lf 1022405085738827788) (lf 13893197963) (lf 13893197963)) (node (lf 1135039063399366828) (lf 6789140490831622602772) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 5033271307) (lf 15301910628) (lf 5033271307) (lf 5033271307)) (node (lf 11879637135) (lf 131956831289446) (lf 11879637135) (lf 11879637135)) (node (lf 14430134419) (lf 1022408385615937568) (lf 14430134419) (lf 14430134419)) (node (lf 7986798647) (lf 7231844337501482516506) (lf 7986798647) (lf 7986798647))) (node (node (lf 12013756563) (lf 1135007170581987382) (lf 12013756563) (lf 12013756563)) (node (lf 101717107859607) (lf 1144039658134208564) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224362949183415074970) (lf 124809066807384) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3162383) (lf 120958896865316) (lf 3162383) (lf 3162383))) (node (node (lf 14832607387) (lf 1026943869269082208) (lf 14832607387) (lf 14832607387)) (node (lf 13624713411) (lf 139646433132620) (lf 13624713411) (lf 13624713411)) (node (lf 1099004218327990436) (lf 7674737324360576057356) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3375425) (lf 936853188714823742) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1335443) (lf 3187075) (lf 1335443) (lf 1335443)) (node (lf 3959791659) (lf 688204) (lf 3959791659) (lf 3959791659)) (node (lf 12322920481182758551566) (lf 1022405085873045518) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 1958095) (lf 120958896734228) (lf 1958095) (lf 1958095))) (node (node (lf 81000834017446539126980612) (lf 94566925893676) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7583703081) (lf 1144008871808434220) (lf 7583703081) (lf 7583703081)) (node (lf 12618104419557713788950) (lf 103365099675684) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 1711436586065756268) (lf 7010501426313609642016) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 963853893275631750) (lf 125353251864652) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 11511025036863824265240) (lf 9298122883533751631926) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 9371954918371161194702) (lf 124809469526084) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3326231) (lf 999907980068044838) (lf 3326231) (lf 3326231))) (node (node (lf 990895282853150860) (lf 1135032459483644004) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 109964384813188) (lf 1144027563506171982) (lf 109964384813188) (lf 109964384813188)) (node (lf 62129454243913) (lf 5903651735997144842254) (lf 62129454243913) (lf 62129454243913)) (node (lf 3440973) (lf 14765490280) (lf 3440973) (lf 3440973)))) (node (node (node (lf 581639) (lf 11543085061) (lf 581639) (lf 581639)) (node (lf 24741897609229) (lf 138552290541646) (lf 24741897609229) (lf 24741897609229)) (node (lf 8781650092016033906830) (lf 1022408384810631188) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 958563) (lf 7969714098252183502870) (lf 958563) (lf 958563))) (node (node (lf 3288473615) (lf 1144008871808172039) (lf 3288473615) (lf 3288473615)) (node (lf 3691405347) (lf 9372026947921477763116) (lf 3691405347) (lf 3691405347)) (node (lf 999917328870719638) (lf 1022431475763118118) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 17114587327) (lf 828750299346173984) (lf 17114587327) (lf 17114587327))) (node (node (lf 10805780631) (lf 1035941172919189582) (lf 10805780631) (lf 10805780631)) (node (lf 102816351084699) (lf 1144016568389828666) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101321433) (lf 124809469689944) (lf 15101321433) (lf 15101321433)) (node (lf 3309861) (lf 999903582692556848) (lf 3309861) (lf 3309861))) (node (node (lf 1351717) (lf 11543347244) (lf 1351717) (lf 1351717)) (node (lf 127008023109831) (lf 1144052852273938516) (lf 127008023109831) (lf 127008023109831)) (node (lf 614443) (lf 855787292823371790) (lf 614443) (lf 614443)) (node (lf 3473751) (lf 122060556238916) (lf 3473751) (lf 3473751)))) (node (node (node (lf 1646727) (lf 13825515598) (lf 1646727) (lf 1646727)) (node (lf 103915728511117) (lf 139652339056726) (lf 103915728511117) (lf 103915728511117)) (node (lf 1080987069898670280) (lf 124807187447830) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 1859763) (lf 936852086653059094) (lf 1859763) (lf 1859763))) (node (node (lf 14027071633) (lf 125353386082356) (lf 14027071633) (lf 14027071633)) (node (lf 31339772796967) (lf 1008919572671742004) (lf 31339772796967) (lf 31339772796967)) (node (lf 1558312547387064346) (lf 124807187726392) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 3416479) (lf 990910676015448096) (lf 3416479) (lf 3416479))) (node (node (lf 10404369013426299748362) (lf 139647037456468) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 1432213954964701238) (lf 9371927876426256826426) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 827491) (lf 6125039685380314759180) (lf 827491) (lf 827491)) (node (lf 3473717) (lf 122058408656952) (lf 3473717) (lf 3473717))) (node (node (lf 56628540153895) (lf 14362001460) (lf 56628540153895) (lf 56628540153895)) (node (lf 7047159881) (lf 9371972933313251541088) (lf 7047159881) (lf 7047159881)) (node (lf 1941613) (lf 846759203250028564) (lf 1941613) (lf 1941613)) (node (lf 3473761) (lf 122060556402776) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 548883) (lf 3408241) (lf 548883) (lf 548883)) (node (lf 3825606697) (lf 12482871354) (lf 3825606697) (lf 3825606697)) (node (lf 44535388921869) (lf 1022418279878557708) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584211023) (lf 7010555462912068419604) (lf 7584211023) (lf 7584211023))) (node (node (lf 10403029131) (lf 15436144742) (lf 10403029131) (lf 10403029131)) (node (lf 12819193999) (lf 139654083887216) (lf 12819193999) (lf 12819193999)) (node (lf 48933972369477) (lf 124807187529760) (lf 48933972369477) (lf 48933972369477)) (node (lf 1777849) (lf 7969732114849716273178) (lf 1777849) (lf 1777849))) (node (node (lf 46732801122323) (lf 102259682131975) (lf 46732801122323) (lf 46732801122323)) (node (lf 105015642742935) (lf 9371783759039157452854) (lf 105015642742935) (lf 105015642742935)) (node (lf 16980386013) (lf 15235530940) (lf 16980386013) (lf 16980386013)) (node (lf 3326223) (lf 990906278237306916) (lf 3326223) (lf 3326223))) (node (node (lf 12684894349) (lf 1080987063388209157) (lf 12684894349) (lf 12684894349)) (node (lf 14161633475) (lf 1080983764853276748) (lf 14161633475) (lf 14161633475)) (node (lf 57731273252903) (lf 936825695286984716) (lf 57731273252903) (lf 57731273252903)) (node (lf 3547567) (lf 104466221957182) (lf 3547567) (lf 3547567)))) (node (node (node (lf 106501) (lf 3416479) (lf 106501) (lf 106501)) (node (lf 10994520700901422022666) (lf 15301640268) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 114912858267791) (lf 1022418280012775438) (lf 114912858267791) (lf 114912858267791)) (node (lf 13577312605488510992464) (lf 990906277163565076) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 11611021453) (lf 963864887183458348) (lf 11611021453) (lf 11611021453)) (node (lf 11879686289) (lf 1008900880974118956) (lf 11879686289) (lf 11879686289)) (node (lf 119311441748119) (lf 1022425978070679588) (lf 119311441748119) (lf 119311441748119)) (node (lf 208915598835820) (lf 747685506053357600) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 1253401) (lf 131950321729612) (lf 1253401) (lf 1253401)) (node (lf 1531963) (lf 9371954895824997842998) (lf 1531963) (lf 1531963)) (node (lf 1144037465621446862) (lf 124809335324742) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3277083) (lf 846777896827027504) (lf 3277083) (lf 3277083))) (node (node (lf 1297089471455625232) (lf 1080990363332509798) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 125357748953220) (lf 9371954909019137376334) (lf 125357748953220) (lf 125357748953220)) (node (lf 13282128667113555558440) (lf 6493974567954688507918) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3440975) (lf 999913479236878398) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1630343) (lf 425991) (lf 1630343) (lf 1630343)) (node (lf 11068532859376786292748) (lf 15033172052) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 62128917192783) (lf 1022424877485293588) (lf 62128917192783) (lf 62128917192783)) (node (lf 974931) (lf 990882088041611286) (lf 974931) (lf 974931))) (node (node (lf 5435957261) (lf 8926101556) (lf 5435957261) (lf 5435957261)) (node (lf 12550824099) (lf 1144014369366392884) (lf 12550824099) (lf 12550824099)) (node (lf 103971162662587912732344344) (lf 124805710676006) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2089201) (lf 120958896832544) (lf 2089201) (lf 2089201))) (node (node (lf 12416393365) (lf 1144027563976278094) (lf 12416393365) (lf 12416393365)) (node (lf 9224218816401005428890) (lf 9371873833230728282170) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15101321377) (lf 15235530856) (lf 15101321377) (lf 15101321377)) (node (lf 3309863) (lf 7674737344151785357360) (lf 3309863) (lf 3309863))) (node (node (lf 88253503491431971867082756) (lf 119858310889516) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8486466157489772093574) (lf 9371954913417183887446) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 2056429) (lf 990900779202691086) (lf 2056429) (lf 2056429)) (node (lf 3277145) (lf 999913479773749318) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1646725) (lf 1089620) (lf 1646725) (lf 1646725)) (node (lf 130304812884133) (lf 131956025983066) (lf 130304812884133) (lf 130304812884133)) (node (lf 8855446076609906933904) (lf 1022435872735952918) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 8389566549) (lf 990899680227917846) (lf 8389566549) (lf 8389566549))) (node (node (lf 1543675923) (lf 131950455947316) (lf 1543675923) (lf 1543675923)) (node (lf 31339772698647) (lf 125351037141044) (lf 31339772698647) (lf 31339772698647)) (node (lf 122610379350219) (lf 1022431476971077688) (lf 122610379350219) (lf 122610379350219)) (node (lf 3178761) (lf 747687705076613156) (lf 3178761) (lf 3178761))) (node (node (lf 14698111115) (lf 1035945570965700694) (lf 14698111115) (lf 14698111115)) (node (lf 17114325175) (lf 9371972912422530613306) (lf 17114325175) (lf 17114325175)) (node (lf 1876195) (lf 7674566187574735667212) (lf 1876195) (lf 1876195)) (node (lf 3178809) (lf 7674728341350577111096) (lf 3178809) (lf 3178809))) (node (node (lf 10847144912192706764806) (lf 15435874356) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 14027399365) (lf 9298194966416557129828) (lf 14027399365) (lf 14027399365)) (node (lf 7584194605) (lf 6051225691885624573972) (lf 7584194605) (lf 7584194605)) (lf 3391845)))) (node (node (node (node (lf 1335429) (lf 3359091) (lf 1335429) (lf 1335429)) (node (lf 11879653543) (lf 119859250413626) (lf 11879653543) (lf 11879653543)) (node (lf 12248998395249496195084) (lf 1022424876948422668) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 16175194343) (lf 7010591491709087449108) (lf 16175194343) (lf 16175194343))) (node (node (lf 13624270987) (lf 16107233392) (lf 13624270987) (lf 13624270987)) (node (lf 1071961176731369638) (lf 1080958476085526572) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 64327135043605) (lf 1022431475360464928) (lf 64327135043605) (lf 64327135043605)) (node (lf 1007707) (lf 103364428627994) (lf 1007707) (lf 1007707))) (node (node (lf 83418980840614172431630340) (lf 1080966174076698682) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 855785096552431766) (lf 1035927976699068470) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 140202833862875) (lf 1022431477373730878) (lf 140202833862875) (lf 140202833862875)) (node (lf 3277077) (lf 6789194543922755797030) (lf 3277077) (lf 3277077))) (node (node (lf 14832279693) (lf 1144037459580928096) (lf 14832279693) (lf 14832279693)) (node (lf 55531042021443) (lf 1144037459110920268) (lf 55531042021443) (lf 55531042021443)) (node (lf 131407143297191) (lf 990873291411587086) (lf 131407143297191) (lf 131407143297191)) (node (lf 3293509) (lf 122059079778374) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1155205) (lf 3539325) (lf 1155205) (lf 1155205)) (node (lf 11611234443) (lf 17046683724) (lf 11611234443) (lf 11611234443)) (node (lf 122609439694991) (lf 1022425976594284558) (lf 122609439694991) (lf 122609439694991)) (node (lf 13577312604388730732592) (lf 6051225692985136201750) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 9961593089371192508422) (lf 1008900883591462956) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 132503030833297) (lf 9371909854331165917228) (lf 132503030833297) (lf 132503030833297)) (node (lf 122609976631495) (lf 124809469263908) (lf 122609976631495) (lf 122609976631495)) (node (lf 9335178535360133824700) (lf 999895885037305888) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 5972893719) (lf 139646433067013) (lf 5972893719) (lf 5972893719)) (node (lf 11585104751532957843482) (lf 9371981917422762115126) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 193520556769360) (lf 1022435876628267088) (lf 193520556769360) (lf 193520556769360)) (node (lf 3244321) (lf 828759095439196208) (lf 3244321) (lf 3244321))) (node (node (lf 2617548835) (lf 1135039056419192944) (lf 2617548835) (lf 2617548835)) (node (lf 98530627489893313900199942) (lf 1035945568885194836) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 893027) (lf 720654012684435470) (lf 893027) (lf 893027)) (node (lf 3342673) (lf 7674737355146901635140) (lf 3342673) (lf 3342673)))) (node (node (node (lf 335889) (lf 12214255623) (lf 335889) (lf 335889)) (node (lf 103915728511147) (lf 16912449620) (lf 103915728511147) (lf 103915728511147)) (node (lf 62128917192781) (lf 124804502716436) (lf 62128917192781) (lf 62128917192781)) (node (lf 679987) (lf 7674593214670058078230) (lf 679987) (lf 679987))) (node (node (lf 9731956877) (lf 9060384820) (lf 9731956877) (lf 9731956877)) (node (lf 31339638464533) (lf 1144016568389681204) (lf 31339638464533) (lf 31339638464533)) (node (lf 15101272279) (lf 1022424879364341808) (lf 15101272279) (lf 15101272279)) (node (lf 16980517089) (lf 990896382364074016) (lf 16980517089) (lf 16980517089))) (node (node (lf 14564139161) (lf 123154362794068) (lf 14564139161) (lf 14564139161)) (node (lf 16980091067) (lf 1026922976333430842) (lf 16980091067) (lf 16980091067)) (node (lf 15101305041) (lf 5903624713299868942348) (lf 15101305041) (lf 15101305041)) (node (lf 3440941) (lf 936845486496284720) (lf 3440941) (lf 3440941))) (node (node (lf 125905692565667) (lf 131952938975276) (lf 125905692565667) (lf 125905692565667)) (node (lf 5436416071) (lf 8486511200076538052698) (lf 5436416071) (lf 5436416071)) (node (lf 2056431) (lf 990910674807488526) (lf 2056431) (lf 2056431)) (node (lf 3391835) (lf 122060556255302) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1384601) (lf 14630469637) (lf 1384601) (lf 1384601)) (node (lf 8707709976289488486564) (lf 126458870415456) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6107603027) (lf 1022407285701640218) (lf 6107603027) (lf 6107603027)) (node (lf 7852433461) (lf 999907978994302998) (lf 7852433461) (lf 7852433461))) (node (node (lf 5570256915) (lf 100064484229174) (lf 5570256915) (lf 5570256915)) (node (lf 93696104730989123407855654) (lf 1008926169741606964) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 121510733373595) (lf 104466221916222) (lf 121510733373595) (lf 121510733373595)) (node (lf 3293449) (lf 7969786163542802956324) (lf 3293449) (lf 3293449))) (node (node (lf 10805797005) (lf 1144031962157006934) (lf 10805797005) (lf 10805797005)) (node (lf 4228259873) (lf 113255335444556) (lf 4228259873) (lf 4228259873)) (node (lf 1876069) (lf 7674638245168773726220) (lf 1876069) (lf 1876069)) (node (lf 3359035) (lf 999913478834225208) (lf 3359035) (lf 3359035))) (node (node (lf 15503515811) (lf 102266795671606) (lf 15503515811) (lf 15503515811)) (node (lf 1663051) (lf 9372026979807314968678) (lf 1663051) (lf 1663051)) (node (lf 8389501005) (lf 846764700808249364) (lf 8389501005) (lf 8389501005)) (lf 3424615))))) (node (node (node (node (node (lf 155653) (lf 3260777) (lf 155653) (lf 155653)) (node (lf 2751782949) (lf 119858981978166) (lf 2751782949) (lf 2751782949)) (node (lf 6107521035) (lf 1022395190134030348) (lf 6107521035) (lf 6107521035)) (node (lf 16980484325) (lf 999887088138846228) (lf 16980484325) (lf 16980484325))) (node (node (lf 1006739467) (lf 15033475168) (lf 1006739467) (lf 1006739467)) (node (lf 12819243179) (lf 131956697071716) (lf 12819243179) (lf 12819243179)) (node (lf 6107586579) (lf 124809334964250) (lf 6107586579) (lf 6107586579)) (node (lf 8523800663) (lf 122060555862038) (lf 8523800663) (lf 8523800663))) (node (node (lf 10403111059) (lf 1035927978913873974) (lf 10403111059) (lf 10403111059)) (node (lf 101717107957911) (lf 1080987063388209204) (lf 101717107957911) (lf 101717107957911)) (node (lf 9224371956933029675210) (lf 114361826566224) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3260685) (lf 828752498369429540) (lf 3260685) (lf 3260685))) (node (node (lf 14832328853) (lf 1080983766396960858) (lf 14832328853) (lf 14832328853)) (node (lf 175925618933792) (lf 125351037141068) (lf 175925618933792) (lf 175925618933792)) (node (lf 134705543946405) (lf 990896381021896716) (lf 134705543946405) (lf 134705543946405)) (node (lf 3522875) (lf 122058139566136) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1204363) (lf 3539315) (lf 1204363) (lf 1204363)) (node (lf 828759099802173604) (lf 138550948364346) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 44535523106831) (lf 124809469067276) (lf 44535523106831) (lf 44535523106831)) (node (lf 1958119) (lf 855787293226024980) (lf 1958119) (lf 1958119))) (node (node (lf 42334217707533) (lf 17046741118) (lf 42334217707533) (lf 42334217707533)) (node (lf 1450033) (lf 94563637755948) (lf 1450033) (lf 1450033)) (node (lf 1761367) (lf 1022408385884373028) (lf 1761367) (lf 1761367)) (node (lf 2056379) (lf 120956614672410) (lf 2056379) (lf 2056379))) (node (node (lf 84023517546404981246148614) (lf 117656804573260) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 3825655833) (lf 963870381587464246) (lf 3825655833) (lf 3825655833)) (node (lf 140202699612375) (lf 1022431477776384068) (lf 140202699612375) (lf 140202699612375)) (node (lf 3227927) (lf 855787294433984550) (lf 3227927) (lf 3227927))) (node (node (lf 990895282853200020) (lf 1080989263955099748) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 97926681079912863791333380) (lf 1144040757645852748) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1071983720075411622) (lf 7674521152677973508110) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3293511) (lf 120960776110168) (lf 3293511) (lf 3293511)))) (node (node (node (lf 122887) (lf 3473791) (lf 122887) (lf 122887)) (node (lf 12550758539) (lf 125358150811726) (lf 12550758539) (lf 12550758539)) (node (lf 8781587041621250719886) (lf 124804100063246) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16174948529) (lf 6789122477532624715798) (lf 16174948529) (lf 16174948529))) (node (node (lf 1187857) (lf 1135001673023848492) (lf 1187857) (lf 1187857)) (node (lf 3557187619) (lf 9371954890327439704108) (lf 3557187619) (lf 3557187619)) (node (lf 999917878962176150) (lf 124807187578918) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 1720444884832075838) (lf 7969822190140798730272) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 5972959257) (lf 963883579015348302) (lf 5972959257) (lf 5972959257)) (node (lf 103916399648923) (lf 1008908577555447866) (lf 103916399648923) (lf 103916399648923)) (node (lf 15101321437) (lf 124808529248336) (lf 15101321437) (lf 15101321437)) (node (lf 3195173) (lf 103365905023024) (lf 3195173) (lf 3195173))) (node (node (lf 12013854883) (lf 11543150636) (lf 12013854883) (lf 12013854883)) (node (lf 118210990497987) (lf 1144039658134208596) (lf 118210990497987) (lf 118210990497987)) (node (lf 909355) (lf 990888684574605326) (lf 909355) (lf 909355)) (node (lf 3539285) (lf 999913479639531588) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1187975) (lf 622599) (lf 1187975) (lf 1187975)) (node (lf 103915728511141) (lf 126458199326806) (lf 103915728511141) (lf 103915728511141)) (node (lf 101553901283135817486237712) (lf 1022413882503069718) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2007219) (lf 7969822184643240591382) (lf 2007219) (lf 2007219))) (node (node (lf 11879456909) (lf 123154228576308) (lf 11879456909) (lf 11879456909)) (node (lf 11363716797751741415444) (lf 125351037075508) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 1008925627905540248) (lf 124809469362224) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3227907) (lf 990906277968871456) (lf 3227907) (lf 3227907))) (node (node (lf 1270064574753816586) (lf 139646433132549) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 8523341883) (lf 9371909862027747311674) (lf 8523341883) (lf 8523341883)) (node (lf 15101272225) (lf 7674521151578461880332) (lf 15101272225) (lf 15101272225)) (node (lf 3309873) (lf 855787295641944120) (lf 3309873) (lf 3309873))) (node (node (lf 1026915284114751620) (lf 622644) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7047028805) (lf 9371981937213971415130) (lf 7047028805) (lf 7047028805)) (node (lf 2056395) (lf 5903633724897170210836) (lf 2056395) (lf 2056395)) (node (lf 3318163) (lf 122060556337232) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 286731) (lf 3457387) (lf 286731) (lf 286731)) (node (lf 3288670245) (lf 131953610063926) (lf 3288670245) (lf 3288670245)) (node (lf 14698504387) (lf 1022407284762116108) (lf 14698504387) (lf 14698504387)) (node (lf 1957999) (lf 846766899831537684) (lf 1957999) (lf 1957999))) (node (node (lf 1812062219) (lf 15301927012) (lf 1812062219) (lf 1812062219)) (node (lf 12819243151) (lf 138553901154406) (lf 12819243151) (lf 12819243151)) (node (lf 14698569923) (lf 1022413883174158368) (lf 14698569923) (lf 14698569923)) (node (lf 7986667575) (lf 7674566195271317061658) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161240211) (lf 1144014369836744758) (lf 14161240211) (lf 14161240211)) (node (lf 105015642841255) (lf 1144040757645852724) (lf 105015642841255) (lf 105015642841255)) (node (lf 9224371956382669815962) (lf 14765490275) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3211535) (lf 122058408493092) (lf 3211535) (lf 3211535))) (node (node (lf 10805747853) (lf 1026943867054456839) (lf 10805747853) (lf 10805747853)) (node (lf 14161584323) (lf 1035945568885194828) (lf 14161584323) (lf 14161584323)) (node (lf 9003074083391570215076) (lf 7969930265536739541004) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3408193) (lf 972881985733853246) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1597587) (lf 3219847) (lf 1597587) (lf 1597587)) (node (lf 3020251147) (lf 14362001484) (lf 3020251147) (lf 3020251147)) (node (lf 12322920480632667160590) (lf 1022407284896333838) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 1974385) (lf 990896381558767636) (lf 1974385) (lf 1974385))) (node (node (lf 9887797121270329483268) (lf 819749699107340332) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 7583703057) (lf 8265069181109560524844) (lf 7583703057) (lf 7583703057)) (node (lf 12618104419007622332438) (lf 124807187562532) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 208915598884980) (lf 999889287967440928) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 7896026202252887867526) (lf 125351037075463) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12416639145) (lf 8265123229802647207990) (lf 12416639145) (lf 12416639145)) (node (lf 1008928926708973774) (lf 124807723941956) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3162395) (lf 990906278371524646) (lf 3162395) (lf 3162395))) (node (node (lf 1318945) (lf 1144039658604183652) (lf 1318945) (lf 1318945)) (node (lf 1026930679425286276) (lf 8265123242996786741326) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 62129454227529) (lf 7674539167076483022862) (lf 62129454227529) (lf 62129454227529)) (node (lf 3457357) (lf 14899708008) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1171591) (lf 11543085063) (lf 1171591) (lf 1171591)) (node (lf 26941055082509) (lf 139651802185806) (lf 26941055082509) (lf 26941055082509)) (node (lf 1712209) (lf 1022413882368851988) (lf 1712209) (lf 1712209)) (node (lf 958547) (lf 720658410730946582) (lf 958547) (lf 958547))) (node (node (lf 5435957263) (lf 1144008872412823596) (lf 5435957263) (lf 5435957263)) (node (lf 12550856883) (lf 9372080991117006307372) (lf 12550856883) (lf 12550856883)) (node (lf 1777753) (lf 1022435873809694758) (lf 1777753) (lf 1777753)) (node (lf 1148555359906676926) (lf 855787294031331360) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 12416393367) (lf 1035941173053407310) (lf 12416393367) (lf 12416393367)) (node (lf 9224227824150620029098) (lf 8265069188806141919290) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 123710025179297) (lf 124809066119256) (lf 123710025179297) (lf 123710025179297)) (node (lf 3162407) (lf 7674728336952530599984) (lf 3162407) (lf 3162407))) (node (node (lf 29140078338083) (lf 113261241024556) (lf 29140078338083) (lf 29140078338083)) (node (lf 7896134315035445444742) (lf 8265123247394833252438) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 109412288176133264657432618) (lf 936852086116188174) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3178841) (lf 120959433244740) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1187973) (lf 13825064967) (lf 1187973) (lf 1187973)) (node (lf 130304812916909) (lf 123159932829786) (lf 130304812916909) (lf 130304812916909)) (node (lf 1008921229322158224) (lf 1022424877619511318) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1728691) (lf 972880883672088598) (lf 1728691) (lf 1728691))) (node (node (lf 14027202705) (lf 126452763508788) (lf 14027202705) (lf 14027202705)) (node (lf 34638441930791) (lf 1080977167783411764) (lf 34638441930791) (lf 34638441930791)) (node (lf 1558312547386998810) (lf 1022421581366280248) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 3514795) (lf 122060555943968) (lf 3514795) (lf 3514795))) (node (node (lf 12550627475) (lf 981902375571374166) (lf 12550627475) (lf 12550627475)) (node (lf 12819325111) (lf 8855446063959214129210) (lf 12819325111) (lf 12819325111)) (node (lf 843875) (lf 6493974566855176880140) (lf 843875) (lf 843875)) (node (lf 3522869) (lf 7674701319752812838968) (lf 3522869) (lf 3522869))) (node (node (lf 10846928731713944436742) (lf 14630469684) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 13490512069) (lf 9371981940512506298464) (lf 13490512069) (lf 13490512069)) (node (lf 7584194661) (lf 7010438369321756573716) (lf 7584194661) (lf 7584194661)) (node (lf 3490145) (lf 120960775422040) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457393) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046832169) (lf 113262180548666) (lf 7046832169) (lf 7046832169)) (node (lf 59928820162629) (lf 103363489062924) (lf 59928820162629) (lf 59928820162629)) (node (lf 8523735143) (lf 7674638249566820237332) (lf 8523735143) (lf 8523735143))) (node (node (lf 11476770955) (lf 16107044869) (lf 11476770955) (lf 11476770955)) (node (lf 12819161231) (lf 139654889193596) (lf 12819161231) (lf 12819161231)) (node (lf 46734814781461) (lf 1022421579755667488) (lf 46734814781461) (lf 46734814781461)) (node (lf 16376332472) (lf 990888685379911706) (lf 16376332472) (lf 16376332472))) (node (node (lf 46732801155093) (lf 963872580610506757) (lf 46732801155093) (lf 46732801155093)) (node (lf 855785096552530086) (lf 927841584031563830) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 138553499295962) (lf 12617318499) (lf 138553499295962) (lf 138553499295962)) (node (lf 3178773) (lf 999913477492047908) (lf 3178773) (lf 3178773))) (node (node (lf 14832377997) (lf 1080987063388209159) (lf 14832377997) (lf 14832377997)) (node (lf 8338874188302428700867) (lf 1144034160575987788) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 108203214782563847118798918) (lf 122060555780108) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3178821) (lf 936856487249707076) (lf 3178821) (lf 3178821)))) (node (node (node (lf 172037) (lf 3441021) (lf 172037) (lf 172037)) (node (lf 1417387) (lf 15435874380) (lf 1417387) (lf 1417387)) (node (lf 122609573945487) (lf 103363623280654) (lf 122609573945487) (lf 122609573945487)) (node (lf 13577312605488510992432) (lf 999913476418306068) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 774698310208405636) (lf 963864887317676076) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16174686381) (lf 1080958476085788716) (lf 16174686381) (lf 16174686381)) (node (lf 122610110881991) (lf 1022431475628900388) (lf 122610110881991) (lf 122610110881991)) (node (lf 16980549853) (lf 6789194540624220913696) (lf 16980549853) (lf 16980549853))) (node (node (lf 1677910037) (lf 131950455947340) (lf 1677910037) (lf 1677910037)) (node (lf 34638576050203) (lf 8486529194683838267446) (lf 34638576050203) (lf 34638576050203)) (node (lf 1144036915530088654) (lf 124809469542470) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3293467) (lf 7674674293757002055728) (lf 3293467) (lf 3293467))) (node (node (lf 15100813465) (lf 1080990363466727526) (lf 15100813465) (lf 15100813465)) (node (lf 1630279) (lf 9298194954321929224270) (lf 1630279) (lf 1630279)) (node (lf 13282160193960348811304) (lf 7231844330904412749838) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3457359) (lf 990910678028714046) (lf 3457359) (lf 3457359)))) (node (node (node (lf 204807) (lf 1105972) (lf 204807) (lf 204807)) (node (lf 11068532857727317475340) (lf 15301640276) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 62127843434513) (lf 1022431474555158548) (lf 62127843434513) (lf 62127843434513)) (node (lf 974899) (lf 6494001593950499291158) (lf 974899) (lf 974899))) (node (node (lf 3288604689) (lf 5100699655) (lf 3288604689) (lf 3288604689)) (node (lf 12550824083) (lf 102259682132020) (lf 12550824083) (lf 12550824083)) (node (lf 12691760790363645214744) (lf 1022418282294476848) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 2089185) (lf 122058408460320) (lf 2089185) (lf 2089185))) (node (node (lf 14563877013) (lf 1144027563506122759) (lf 14563877013) (lf 14563877013)) (node (lf 9224227823600260169882) (lf 963872580610719802) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123709890961617) (lf 5903597691702104670220) (lf 123709890961617) (lf 123709890961617)) (node (lf 3326247) (lf 999907980739133488) (lf 3326247) (lf 3326247))) (node (node (lf 88255274378863047984037892) (lf 123156845821996) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8486466157489704943750) (lf 8486529212276024311894) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1941707) (lf 990906276760911886) (lf 1941707) (lf 1941707)) (node (lf 3293529) (lf 936857581124190278) (lf 3293529) (lf 3293529)))) (node (node (node (lf 1253521) (lf 1106004) (lf 1253521) (lf 1253521)) (node (lf 130303739076749) (lf 138553095848026) (lf 130303739076749) (lf 130303739076749)) (node (lf 1080987069898621072) (lf 124809334931478) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 8389566517) (lf 882787997316579350) (lf 8389566517) (lf 8389566517))) (node (node (lf 1812111379) (lf 138547391594548) (lf 1812111379) (lf 1812111379)) (node (lf 34638307581975) (lf 131948912214068) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610379350171) (lf 124809335210040) (lf 122610379350171) (lf 122610379350171)) (node (lf 3211529) (lf 6789194542823244169252) (lf 3211529) (lf 3211529))) (node (node (lf 14698373275) (lf 1035945571099918422) (lf 14698373275) (lf 14698373275)) (node (lf 139650796044470) (lf 9371981919621785370682) (lf 139650796044470) (lf 139650796044470)) (node (lf 1892579) (lf 7231862344203410636812) (lf 1892579) (lf 1892579)) (node (lf 3277113) (lf 990899682509619256) (lf 3277113) (lf 3277113))) (node (node (lf 12282306727) (lf 16107044916) (lf 12282306727) (lf 12282306727)) (node (lf 14564270277) (lf 9371981942711529554020) (lf 14564270277) (lf 14564270277)) (node (lf 8389501029) (lf 693635713455046676) (lf 8389501029) (lf 8389501029)) (lf 3424613)))) (node (node (node (node (lf 1138823) (lf 3391859) (lf 1138823) (lf 1138823)) (node (lf 12416524455) (lf 123157785346106) (lf 12416524455) (lf 12416524455)) (node (lf 12249124497688531386380) (lf 1022425976460066828) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 16175194319) (lf 7674674278363839266836) (lf 16175194319) (lf 16175194319))) (node (node (lf 11476885643) (lf 16912449541) (lf 11476885643) (lf 11476885643)) (node (lf 1071953479747289230) (lf 1144008871808237612) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 12544308436063486623812) (lf 1022435873407041568) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1007675) (lf 882790196339834906) (lf 1007675) (lf 1007675))) (node (node (lf 83572884127876) (lf 1080966174210916410) (lf 83572884127876) (lf 83572884127876)) (node (lf 855784546461073558) (lf 1080963973643862070) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 123710025162959) (lf 1022435875420307518) (lf 123710025162959) (lf 123710025162959)) (node (lf 3293461) (lf 792724800862027814) (lf 3293461) (lf 3293461))) (node (node (lf 14832607381) (lf 1144037459715145824) (lf 14832607381) (lf 14832607381)) (node (lf 46734412161093) (lf 1080989262411497548) (lf 46734412161093) (lf 46734412161093)) (node (lf 130857387704518) (lf 5682272792713718054926) (lf 130857387704518) (lf 130857387704518)) (node (lf 3342661) (lf 972891881338503248) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1220741) (lf 3359103) (lf 1220741) (lf 1220741)) (node (lf 1400995) (lf 13825114190) (lf 1400995) (lf 1400995)) (node (lf 122609439662223) (lf 1022431474152505358) (lf 122609439662223) (lf 122609439662223)) (node (lf 16175194321) (lf 7231817313704694988822) (lf 16175194321) (lf 16175194321))) (node (node (lf 1216014781417381894) (lf 1026915281966759980) (lf 1216014781417381894) (lf 1216014781417381894)) (node (lf 1080961228892078224) (lf 8265123224305089069100) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 122609976631447) (lf 124805576458276) (lf 122609976631447) (lf 122609976631447)) (node (lf 2089087) (lf 792721502327144480) (lf 2089087) (lf 2089087))) (node (node (lf 2214797333) (lf 139646903238732) (lf 2214797333) (lf 2214797333)) (node (lf 11585104749883086422042) (lf 9372026953419035902006) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 193520556769312) (lf 972891876976427088) (lf 193520556769312) (lf 193520556769312)) (node (lf 3277089) (lf 855787295105073200) (lf 3277089) (lf 3277089))) (node (node (lf 3422904355) (lf 1135039056553410672) (lf 3422904355) (lf 3422904355)) (node (lf 98531217785703672605851654) (lf 1135024762163740756) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 893003) (lf 7674584203072756809742) (lf 893003) (lf 893003)) (node (lf 3375445) (lf 999907982081310788) (lf 3375445) (lf 3375445)))) (node (node (node (lf 598033) (lf 12214919222) (lf 598033) (lf 598033)) (node (lf 97318390292621) (lf 17046683732) (lf 97318390292621) (lf 97318390292621)) (node (lf 62127843418129) (lf 1022401787874983958) (lf 62127843418129) (lf 62127843418129)) (node (lf 111830139851395718072385586) (lf 846773497035620374) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10805715087) (lf 117653515960325) (lf 10805715087) (lf 10805715087)) (node (lf 11363446580124630417428) (lf 113254932774964) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 14564384969) (lf 1022425978875985968) (lf 14564384969) (lf 14564384969)) (node (lf 1974497) (lf 999903581618815008) (lf 1974497) (lf 1974497))) (node (node (lf 1269787) (lf 125351037140999) (lf 1269787) (lf 1269787)) (node (lf 16980091053) (lf 1080966172667183162) (lf 16980091053) (lf 16980091053)) (node (lf 123709890896033) (lf 6051198665889813790732) (lf 123709890896033) (lf 123709890896033)) (node (lf 3457325) (lf 999917876343930928) (lf 3457325) (lf 3457325))) (node (node (lf 125905692598437) (lf 138550008840236) (lf 125905692598437) (lf 125905692598437)) (node (lf 5973286983) (lf 8855446081551400173658) (lf 5973286983) (lf 5973286983)) (node (lf 1958091) (lf 999917874062229518) (lf 1958091) (lf 1958091)) (node (lf 3440987) (lf 122059079090246) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1646745) (lf 14630821978) (lf 1646745) (lf 1646745)) (node (lf 8707655931444491223180) (lf 131956428636256) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5704933443) (lf 103364428587034) (lf 5704933443) (lf 5704933443)) (node (lf 2072821) (lf 990906277297782806) (lf 2072821) (lf 2072821))) (node (node (lf 10134659219) (lf 100064618446902) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730989123407855638) (lf 1026940568519524404) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 122610245066955) (lf 124807321976894) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326217) (lf 990888686051000356) (lf 3326217) (lf 3326217))) (node (node (lf 12684894363) (lf 1008926172358901850) (lf 12684894363) (lf 12684894363)) (node (lf 3825606689) (lf 1008919572671742028) (lf 3825606689) (lf 3825606689)) (node (lf 57731139018789) (lf 990888684440387596) (lf 57731139018789) (lf 57731139018789)) (node (lf 3391803) (lf 990910677626060856) (lf 3391803) (lf 3391803))) (node (node (lf 127005875298467) (lf 12214435894) (lf 127005875298467) (lf 127005875298467)) (node (lf 5302231115) (lf 9372081023002843512934) (lf 5302231115) (lf 5302231115)) (node (lf 8389500973) (lf 7010483405318030360596) (lf 8389500973) (lf 8389500973)) (lf 3457383))))) (node (node (node (node (node (lf 90119) (lf 3309929) (lf 90119) (lf 90119)) (node (lf 3288670247) (lf 123157516910646) (lf 3288670247) (lf 3288670247)) (node (lf 13893198019) (lf 1022398488668962828) (lf 13893198019) (lf 13893198019)) (node (lf 15906676909) (lf 720657311219318804) (lf 15906676909) (lf 15906676909))) (node (node (lf 1812045835) (lf 15033171975) (lf 1812045835) (lf 1812045835)) (node (lf 11879669903) (lf 138553766936676) (lf 11879669903) (lf 11879669903)) (node (lf 14698602707) (lf 124804905369626) (lf 14698602707) (lf 14698602707)) (node (lf 8523800631) (lf 120956346236950) (lf 8523800631) (lf 8523800631))) (node (node (lf 12013723795) (lf 1080963975053443126) (lf 12013723795) (lf 12013723795)) (node (lf 105015777091751) (lf 1144037459110920244) (lf 105015777091751) (lf 105015777091751)) (node (lf 9224371956933029675162) (lf 124808529936464) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3293453) (lf 855787294299766820) (lf 3293453) (lf 3293453))) (node (node (lf 12684845197) (lf 1135026961925505114) (lf 12684845197) (lf 12684845197)) (node (lf 4765294659) (lf 126450682986572) (lf 4765294659) (lf 4765294659)) (node (lf 1099008066820260036) (lf 7674728317161321299980) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3277119) (lf 882809993186279486) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1335435) (lf 3252619) (lf 1335435) (lf 1335435)) (node (lf 1400875) (lf 139650460008506) (lf 1400875) (lf 1400875)) (node (lf 43435743043599) (lf 124803965845516) (lf 43435743043599) (lf 43435743043599)) (node (lf 17114718415) (lf 936852086518841364) (lf 17114718415) (lf 17114718415))) (node (node (lf 9887652990688889487364) (lf 17046683655) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 3288702993) (lf 1008900880974053420) (lf 3288702993) (lf 3288702993)) (node (lf 48934106488855) (lf 1022413883442593828) (lf 48934106488855) (lf 48934106488855)) (node (lf 2072701) (lf 6493992592248802672672) (lf 2072701) (lf 2072701))) (node (node (lf 118209782145171) (lf 119855827861580) (lf 118209782145171) (lf 118209782145171)) (node (lf 3825639465) (lf 1144014369366638646) (lf 3825639465) (lf 3825639465)) (node (lf 140202699612367) (lf 1022435875822960708) (lf 140202699612367) (lf 140202699612367)) (node (lf 3277079) (lf 103365233934374) (lf 3277079) (lf 3277079))) (node (node (lf 990895282853200012) (lf 1135032459349426276) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 97926681115941660810297348) (lf 1144046255204073548) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 62129454243941) (lf 7969669057857863204878) (lf 62129454243941) (lf 62129454243941)) (node (lf 3342663) (lf 122060287737944) (lf 3342663) (lf 3342663)))) (node (node (node (lf 188423) (lf 3506559) (lf 188423) (lf 188423)) (node (lf 1417261) (lf 126457662455886) (lf 1417261) (lf 1417261)) (node (lf 8781650092566125297806) (lf 1022405086275698708) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1085498367919390896) (lf 7305631311597431685142) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1140973581) (lf 1144008871808172037) (lf 1140973581) (lf 1140973581)) (node (lf 3557187603) (lf 9371972904725949218860) (lf 3557187603) (lf 3557187603)) (node (lf 972895731106496662) (lf 1022424878693253158) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 17114718431) (lf 990893083829141536) (lf 17114718431) (lf 17114718431))) (node (node (lf 5973155865) (lf 981897977524863054) (lf 5973155865) (lf 5973155865)) (node (lf 103916399583387) (lf 1026922976333365306) (lf 103916399583387) (lf 103916399583387)) (node (lf 123710025212065) (lf 120960775381080) (lf 123710025212065) (lf 123710025212065)) (node (lf 3227941) (lf 7674701315354766327856) (lf 3227941) (lf 3227941))) (node (node (lf 12013887651) (lf 100067101294636) (lf 12013887651) (lf 12013887651)) (node (lf 118211393151171) (lf 1144040757645852756) (lf 118211393151171) (lf 118211393151171)) (node (lf 811083) (lf 999895883829346318) (lf 811083) (lf 811083)) (node (lf 3359063) (lf 936856481612562500) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1253511) (lf 1105996) (lf 1253511) (lf 1253511)) (node (lf 97318390243469) (lf 131955757547606) (lf 97318390243469) (lf 97318390243469)) (node (lf 132505178595529) (lf 1022418280549646358) (lf 132505178595529) (lf 132505178595529)) (node (lf 2056419) (lf 855787293360242710) (lf 2056419) (lf 2056419))) (node (node (lf 14026940557) (lf 123154362794036) (lf 14026940557) (lf 14026940557)) (node (lf 1499191) (lf 131948912148532) (lf 1499191) (lf 1499191)) (node (lf 1794139) (lf 124806381764656) (lf 1794139) (lf 1794139)) (node (lf 3260675) (lf 999913477223612448) (lf 3260675) (lf 3260675))) (node (node (lf 1270064576834265106) (lf 139646903238740) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 8523341879) (lf 8265123232001670463546) (lf 8523341879) (lf 8523341879)) (node (lf 15101206689) (lf 7674539165976971395084) (lf 15101206689) (lf 15101206689)) (node (lf 3375413) (lf 936852088934760504) (lf 3375413) (lf 3375413))) (node (node (lf 1026915284316102788) (lf 13825065012) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 5973352521) (lf 9372081016405773746266) (lf 5973352521) (lf 5973352521)) (node (lf 1663147) (lf 6051207677487115059220) (lf 1663147) (lf 1663147)) (node (lf 3375457) (lf 120960238551120) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 548875) (lf 3285391) (lf 548875) (lf 548875)) (node (lf 3825541157) (lf 138550679928886) (lf 3825541157) (lf 3825541157)) (node (lf 14698504331) (lf 1022408384273760268) (lf 14698504331) (lf 14698504331)) (node (lf 7584211047) (lf 7231862348601457147924) (lf 7584211047) (lf 7584211047))) (node (node (lf 2885902347) (lf 15436128358) (lf 2885902347) (lf 2885902347)) (node (lf 16040583345) (lf 139653412798566) (lf 16040583345) (lf 16040583345)) (node (lf 14698569875) (lf 1022418281220735008) (lf 14698569875) (lf 14698569875)) (node (lf 2007257) (lf 720660609754202138) (lf 2007257) (lf 2007257))) (node (node (lf 7748434236364146507923) (lf 1144014369970962486) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015642841239) (lf 1144046255204073524) (lf 105015642841239) (lf 105015642841239)) (node (lf 15101305051) (lf 15235514556) (lf 15101305051) (lf 15101305051)) (node (lf 3244303) (lf 103365099716644) (lf 3244303) (lf 3244303))) (node (node (lf 12684894357) (lf 1026943869403299936) (lf 12684894357) (lf 12684894357)) (node (lf 13624729795) (lf 1008926169741606988) (lf 13624729795) (lf 13624729795)) (node (lf 1892455) (lf 990906276626694156) (lf 1892455) (lf 1892455)) (node (lf 3473729) (lf 120959031279678) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1597603) (lf 3375485) (lf 1597603) (lf 1597603)) (node (lf 3959775267) (lf 14630469708) (lf 3959775267) (lf 3959775267)) (node (lf 114912858300559) (lf 1022408384407977998) (lf 114912858300559) (lf 114912858300559)) (node (lf 62129856913489) (lf 7674728321559367811092) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 9731940491) (lf 837764097616855084) (lf 9731940491) (lf 9731940491)) (node (lf 11216124826914660876304) (lf 9371873825534146887724) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 122610110882003) (lf 1022421580024102948) (lf 122610110882003) (lf 122610110882003)) (node (lf 208915598884972) (lf 6789149504627947126816) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 963870386017198214) (lf 126452763508812) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 12416639129) (lf 9371927874227233570870) (lf 12416639129) (lf 12416639129)) (node (lf 1144037465621479638) (lf 1022431477910601798) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3195163) (lf 999913477626265638) (lf 3195163) (lf 3195163))) (node (node (lf 6509830169) (lf 1144039658134208519) (lf 6509830169) (lf 6509830169)) (node (lf 1026930679425286276) (lf 8412697195586731589710) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 62129454227497) (lf 693632414920163342) (lf 62129454227497) (lf 62129454227497)) (node (lf 3490125) (lf 990899682912272446) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1237127) (lf 11543830572) (lf 1237127) (lf 1237127)) (node (lf 11068262641749675245580) (lf 14362001492) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 53331750412365) (lf 103364025933844) (lf 53331750412365) (lf 53331750412365)) (node (lf 958515) (lf 7674584207470803320854) (lf 958515) (lf 958515))) (node (node (lf 2214731789) (lf 100064484048948) (lf 2214731789) (lf 2214731789)) (node (lf 12282388643) (lf 100061195714612) (lf 12282388643) (lf 12282388643)) (node (lf 53332287348821) (lf 124809335062566) (lf 53332287348821) (lf 53332287348821)) (node (lf 2089213) (lf 936852087324147744) (lf 2089213) (lf 2089213))) (node (node (lf 14563877015) (lf 1080977169327194190) (lf 14563877015) (lf 14563877015)) (node (lf 9224227824150620029082) (lf 8412643141396086767674) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15101321425) (lf 15235530972) (lf 15101321425) (lf 15101321425)) (node (lf 3211559) (lf 990899681972748336) (lf 3211559) (lf 3211559))) (node (node (lf 55528894308389) (lf 11543412780) (lf 55528894308389) (lf 55528894308389)) (node (lf 8486430125394151096454) (lf 8412724221582542372950) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1958125) (lf 990896381156114446) (lf 1958125) (lf 1958125)) (node (lf 3211609) (lf 7969930297422576746566) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1253509) (lf 13825531982) (lf 1253509) (lf 1253509)) (node (lf 130304007577741) (lf 125358956118106) (lf 130304007577741) (lf 130304007577741)) (node (lf 1080978823360086160) (lf 1022425977131155478) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 1126034062429536434) (lf 122058408378390) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 7674638256168252850316) (lf 131950321729588) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 34638441930775) (lf 1144027563506122804) (lf 34638441930775) (lf 34638441930775)) (node (lf 12765696388194831515674) (lf 1022424879901212728) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3547567) (lf 120957017325600) (lf 3547567) (lf 3547567))) (node (node (lf 14698111123) (lf 1008923973335646294) (lf 14698111123) (lf 14698111123)) (node (lf 140200551866551) (lf 9371954898024021098554) (lf 140200551866551) (lf 140200551866551)) (node (lf 811075) (lf 6789122472035066576908) (lf 811075) (lf 811075)) (node (lf 3408183) (lf 990896383974686776) (lf 3408183) (lf 3408183))) (node (node (lf 10847144904496058220550) (lf 15033172020) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14027399367) (lf 9372026976508780085344) (lf 14027399367) (lf 14027399367)) (node (lf 8389533805) (lf 7969669061156398088212) (lf 8389533805) (lf 8389533805)) (node (lf 3514795) (lf 14899970152) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1138821) (lf 3482023) (lf 1138821) (lf 1138821)) (node (lf 7046897705) (lf 12482936890) (lf 7046897705) (lf 7046897705)) (node (lf 44535388872717) (lf 124807187365900) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449927759) (lf 990888684977258516) (lf 7449927759) (lf 7449927759))) (node (node (lf 13624254603) (lf 16107217008) (lf 13624254603) (lf 13624254603)) (node (lf 16040583311) (lf 94563100688428) (lf 16040583311) (lf 16040583311)) (node (lf 64327403610181) (lf 1022424878290599968) (lf 64327403610181) (lf 64327403610181)) (node (lf 1024123) (lf 855787293628678170) (lf 1024123) (lf 1024123))) (node (node (lf 10182836929063844724740) (lf 981886979388424197) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 855785096552530070) (lf 981884780365316150) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 123710025195735) (lf 15235252328) (lf 123710025195735) (lf 123710025195735)) (node (lf 3195157) (lf 936838889426518052) (lf 3195157) (lf 3195157))) (node (node (lf 14832607393) (lf 1080987064931844192) (lf 14832607393) (lf 14832607393)) (node (lf 1613893) (lf 1026943867054456908) (lf 1613893) (lf 1613893)) (node (lf 108203214782563847118798886) (lf 5534689832924518449166) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3195205) (lf 120959433932868) (lf 3195205) (lf 3195205)))) (node (node (node (lf 303109) (lf 3473789) (lf 303109) (lf 303109)) (node (lf 11611234467) (lf 16107044940) (lf 11611234467) (lf 11611234467)) (node (lf 122609439695047) (lf 124807187382286) (lf 122609439695047) (lf 122609439695047)) (node (lf 13577312605488510795824) (lf 122060555845652) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1171471) (lf 981879285692973100) (lf 1171471) (lf 1171471)) (node (lf 16174686377) (lf 1144008871808499756) (lf 16174686377) (lf 16174686377)) (node (lf 122610110881943) (lf 1022435873675477028) (lf 122610110881943) (lf 122610110881943)) (node (lf 16980484285) (lf 7674638256163890004000) (lf 16980484285) (lf 16980484285))) (node (node (lf 2214797335) (lf 138547391594572) (lf 2214797335) (lf 2214797335)) (node (lf 11585104751532957909034) (lf 9371972910223507357750) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1843297) (lf 124807858159686) (lf 1843297) (lf 1843297)) (node (lf 3178785) (lf 990893084902883376) (lf 3178785) (lf 3178785))) (node (node (lf 15100813457) (lf 1135033558861054054) (lf 15100813457) (lf 15100813457)) (node (lf 56630151028807) (lf 9372026966613175435342) (lf 56630151028807) (lf 56630151028807)) (node (lf 13282160193960214593576) (lf 7674566188674247294990) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3211601) (lf 122060556189758) (lf 3211601) (lf 3211601)))) (node (node (node (lf 204805) (lf 12214255621) (lf 204805) (lf 204805)) (node (lf 11068532859376786243596) (lf 15435874388) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 53331750395977) (lf 1022435872601735188) (lf 53331750395977) (lf 53331750395977)) (node (lf 811091) (lf 846767999477399574) (lf 811091) (lf 811091))) (node (node (lf 5436088337) (lf 9060319284) (lf 5436088337) (lf 5436088337)) (node (lf 837769598262853778) (lf 981886979388424244) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 12691792317210438467608) (lf 103365904982064) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 2072817) (lf 103364831281184) (lf 2072817) (lf 2072817))) (node (node (lf 12416458905) (lf 117656804573268) (lf 12416458905) (lf 12416458905)) (node (lf 12685107373) (lf 981886979388637242) (lf 12685107373) (lf 12685107373)) (node (lf 15101305049) (lf 6493893502061884063756) (lf 15101305049) (lf 15101305049)) (node (lf 3309867) (lf 990906279042613296) (lf 3309867) (lf 3309867))) (node (node (lf 88255274414891845003001860) (lf 125355869110316) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1646665) (lf 9298194958719975735382) (lf 1646665) (lf 1646665)) (node (lf 1941675) (lf 999913476015652878) (lf 1941675) (lf 1941675)) (node (lf 3342681) (lf 999917877820325958) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1384593) (lf 14362386518) (lf 1384593) (lf 1384593)) (node (lf 130304812884109) (lf 139652607492186) (lf 130304812884109) (lf 130304812884109)) (node (lf 1728595) (lf 124809469149206) (lf 1728595) (lf 1728595)) (node (lf 7852564565) (lf 7674737329858134196246) (lf 7852564565) (lf 7852564565))) (node (node (lf 1812127763) (lf 139646903238708) (lf 1812127763) (lf 1812127763)) (node (lf 65425170161703) (lf 139646433132596) (lf 65425170161703) (lf 65425170161703)) (node (lf 121510733439179) (lf 124809469427768) (lf 121510733439179) (lf 121510733439179)) (node (lf 3227913) (lf 846773497975144484) (lf 3227913) (lf 3227913))) (node (node (lf 981886983751221386) (lf 1080981567373705302) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 4228325425) (lf 9372026955618059157562) (lf 4228325425) (lf 4228325425)) (node (lf 1859779) (lf 7674584201973245181964) (lf 1859779) (lf 1859779)) (node (lf 3309881) (lf 999907981276004408) (lf 3309881) (lf 3309881))) (node (node (lf 15503532199) (lf 16912449588) (lf 15503532199) (lf 15503532199)) (node (lf 14564335817) (lf 9372026978707803340900) (lf 14564335817) (lf 14564335817)) (node (lf 7315693645) (lf 6493974571253223391252) (lf 7315693645) (lf 7315693645)) (lf 3457381)))) (node (node (node (node (lf 1204359) (lf 3424627) (lf 1204359) (lf 1204359)) (node (lf 11879653541) (lf 125356808634426) (lf 11879653541) (lf 11879653541)) (node (lf 12249124496039062568972) (lf 1022431474018287628) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1974511) (lf 7969822183543728963604) (lf 1974511) (lf 1974511))) (node (node (lf 13624369291) (lf 16912523388) (lf 13624369291) (lf 13624369291)) (node (lf 1071961176731369614) (lf 819749695282135084) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 12544308436063486623764) (lf 124809335013408) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2072827) (lf 990906277566218266) (lf 2072827) (lf 2072827))) (node (node (lf 1237015) (lf 1135009369605242938) (lf 1237015) (lf 1237015)) (node (lf 1515577) (lf 1144014369366573110) (lf 1515577) (lf 1515577)) (node (lf 140202833862871) (lf 124809335259198) (lf 140202833862871) (lf 140202833862871)) (node (lf 3326229) (lf 846777896155938854) (lf 3326229) (lf 3326229))) (node (node (lf 14832607373) (lf 1035953267547095140) (lf 14832607373) (lf 14832607373)) (node (lf 55531042054213) (lf 1135032458745249868) (lf 55531042054213) (lf 55531042054213)) (node (lf 130857387704486) (lf 5903633721598635327502) (lf 130857387704486) (lf 130857387704486)) (node (lf 3162439) (lf 120960239239248) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1351813) (lf 3383707) (lf 1351813) (lf 1351813)) (node (lf 1532075) (lf 117661569302606) (lf 1532075) (lf 1532075)) (node (lf 131406606491791) (lf 1022435872199081998) (lf 131406606491791) (lf 131406606491791)) (node (lf 16175194289) (lf 693636812966674454) (lf 16175194289) (lf 16175194289))) (node (node (lf 13892722831) (lf 1035922481221517356) (lf 13892722831) (lf 13892722831)) (node (lf 1466419) (lf 8855419034664868462636) (lf 1466419) (lf 1466419)) (node (lf 118211661586583) (lf 1022413883576811558) (lf 118211661586583) (lf 118211661586583)) (node (lf 1720444884832141422) (lf 846777895753285664) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 3825410069) (lf 139646433067015) (lf 3825410069) (lf 3825410069)) (node (lf 105016045559987) (lf 9372080996614564446262) (lf 105016045559987) (lf 105016045559987)) (node (lf 193520556703776) (lf 124809335406672) (lf 193520556703776) (lf 193520556703776)) (node (lf 3359011) (lf 936852088397889584) (lf 3359011) (lf 3359011))) (node (node (lf 87650737709102135901454371) (lf 1144046255808168048) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 98531217821732469624815622) (lf 1144031961552699476) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 892971) (lf 7674593210272011567118) (lf 892971) (lf 892971)) (node (lf 3424597) (lf 891820485338775620) (lf 3424597) (lf 3424597)))) (node (node (node (lf 335897) (lf 12483338298) (lf 335897) (lf 335897)) (node (lf 103915460059301) (lf 119861129461846) (lf 103915460059301) (lf 103915460059301)) (node (lf 62128917192777) (lf 1022405086409916438) (lf 62128917192777) (lf 62128917192777)) (node (lf 2056437) (lf 7674638250666331865110) (lf 2056437) (lf 2056437))) (node (node (lf 11879456911) (lf 117656804573236) (lf 11879456911) (lf 11879456911)) (node (lf 11363716797751741530148) (lf 5637767220) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 14564384921) (lf 1022431476434206768) (lf 14564384921) (lf 14564384921)) (node (lf 139654890127584) (lf 7674728328156437577760) (lf 139654890127584) (lf 139654890127584))) (node (node (lf 50031738707987) (lf 126452897726548) (lf 50031738707987) (lf 50031738707987)) (node (lf 138551150198956) (lf 1144016568389894202) (lf 138551150198956) (lf 138551150198956)) (node (lf 15101304993) (lf 7231790286609372577804) (lf 15101304993) (lf 15101304993)) (node (lf 3506477) (lf 972874283515314224) (lf 3506477) (lf 3506477))) (node (node (lf 774711505958748292) (lf 139649520484396) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 7047028807) (lf 9371954915616207143002) (lf 7047028807) (lf 7047028807)) (node (lf 1958059) (lf 972855591817641998) (lf 1958059) (lf 1958059)) (node (lf 3473755) (lf 990910679236673616) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1646761) (lf 14630469639) (lf 1646761) (lf 1646761)) (node (lf 8707709976289488486540) (lf 138553498501216) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5704933395) (lf 124807187480602) (lf 5704933395) (lf 5704933395)) (node (lf 2007269) (lf 999913476552523798) (lf 2007269) (lf 2007269))) (node (node (lf 10403094675) (lf 100064618512438) (lf 10403094675) (lf 10403094675)) (node (lf 93696104730988573316399126) (lf 1080983764853276724) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 122610245066907) (lf 107764756799556) (lf 122610245066907) (lf 122610245066907)) (node (lf 3178765) (lf 792723701350400036) (lf 3178765) (lf 3178765))) (node (node (lf 14832378011) (lf 1026940570734198874) (lf 14832378011) (lf 14832378011)) (node (lf 175926021652528) (lf 1026933971449659468) (lf 175926021652528) (lf 175926021652528)) (node (lf 107598678076773038304280644) (lf 7674674273965792755724) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3440955) (lf 999917876880801848) (lf 3440955) (lf 3440955))) (node (node (lf 15503646887) (lf 113261912113206) (lf 15503646887) (lf 15503646887)) (node (lf 6107537483) (lf 16845865059) (lf 6107537483) (lf 6107537483)) (node (lf 7315497005) (lf 7674566191972782178324) (lf 7315497005) (lf 7315497005)) (lf 3178857))))) (node (node (node (node (node (lf 155655) (lf 3342697) (lf 155655) (lf 155655)) (node (lf 3825541159) (lf 125356540198966) (lf 3825541159) (lf 3825541159)) (node (lf 14698537163) (lf 1022399588180606988) (lf 14698537163) (lf 14698537163)) (node (lf 16980484269) (lf 6493992585651732906004) (lf 16980484269) (lf 16980484269))) (node (node (lf 2885787659) (lf 15033491552) (lf 2885787659) (lf 2885787659)) (node (lf 12819243175) (lf 139653278580836) (lf 12819243175) (lf 12819243175)) (node (lf 14430134467) (lf 1022407286104293408) (lf 14430134467) (lf 14430134467)) (node (lf 7986798679) (lf 6051252716781923729434) (lf 7986798679) (lf 7986798679))) (node (node (lf 14161207443) (lf 1080963975187660854) (lf 14161207443) (lf 14161207443)) (node (lf 105015777091735) (lf 1080989262411497524) (lf 105015777091735) (lf 105015777091735)) (node (lf 9224371956933029609626) (lf 118759873077336) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3326221) (lf 936852087592583204) (lf 3326221) (lf 3326221))) (node (node (lf 14832328845) (lf 1144034161180262490) (lf 14832328845) (lf 14832328845)) (node (lf 13356277955) (lf 131948912214092) (lf 13356277955) (lf 13356277955)) (node (lf 1099008066820260004) (lf 990899679556829196) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3350935) (lf 891817192441036862) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597579) (lf 3449251) (lf 1597579) (lf 1597579)) (node (lf 3020251171) (lf 13825065036) (lf 3020251171) (lf 3020251171)) (node (lf 12322920481182758551622) (lf 1022399588314824718) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 2089199) (lf 972880883537870868) (lf 2089199) (lf 2089199))) (node (node (lf 9887797105876965343236) (lf 17046757502) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 7583703085) (lf 1035922479140929580) (lf 7583703085) (lf 7583703085)) (node (lf 12618104419557713788998) (lf 1022418281489170468) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 1711436586065756268) (lf 846766900636844064) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 819738705199775878) (lf 123154362794060) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 3825639449) (lf 8486466144289054965814) (lf 3825639449) (lf 3825639449)) (node (lf 140202699579599) (lf 124809335308356) (lf 140202699579599) (lf 140202699579599)) (node (lf 3293463) (lf 7674701309857208188966) (lf 3293463) (lf 3293463))) (node (node (lf 990895282450497676) (lf 1135032458745249799) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 125907571876035) (lf 1080977167783460942) (lf 125907571876035) (lf 125907571876035)) (node (lf 57731273498665) (lf 999881590177972238) (lf 57731273498665) (lf 57731273498665)) (node (lf 3375437) (lf 14899970236) (lf 3375437) (lf 3375437)))) (node (node (node (lf 319495) (lf 3539327) (lf 319495) (lf 319495)) (node (lf 26941055131661) (lf 131955220676686) (lf 26941055131661) (lf 26941055131661)) (node (lf 8781650092566125265038) (lf 1022407285298987028) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 974965) (lf 7674566193072293806102) (lf 974965) (lf 974965))) (node (node (lf 2214731791) (lf 1144008872278605868) (lf 2214731791) (lf 2214731791)) (node (lf 3959873587) (lf 9371981911925203976236) (lf 3959873587) (lf 3959873587)) (node (lf 999917878962077846) (lf 1022425978204897318) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 17114718399) (lf 999900283083882528) (lf 17114718399) (lf 17114718399))) (node (node (lf 10268893333) (lf 1008919575289135182) (lf 10268893333) (lf 10268893333)) (node (lf 105015911276699) (lf 1080966172667117626) (lf 105015911276699) (lf 105015911276699)) (node (lf 123710025179345) (lf 124809335472216) (lf 123710025179345) (lf 123710025179345)) (node (lf 3260709) (lf 990896383437815856) (lf 3260709) (lf 3260709))) (node (node (lf 8338730055520019054755) (lf 102266124582956) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 127008023044291) (lf 1144046255204073556) (lf 127008023044291) (lf 127008023044291)) (node (lf 811051) (lf 7674674275065304383502) (lf 811051) (lf 811051)) (node (lf 3424599) (lf 972885278631592004) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1384583) (lf 13825064965) (lf 1384583) (lf 1384583)) (node (lf 130304007577765) (lf 138552827412566) (lf 130304007577765) (lf 130304007577765)) (node (lf 132505178595473) (lf 103364160151574) (lf 132505178595473) (lf 132505178595473)) (node (lf 1859795) (lf 882808891124514838) (lf 1859795) (lf 1859795))) (node (node (lf 11879587985) (lf 125353251864628) (lf 11879587985) (lf 11879587985)) (node (lf 34638441930803) (lf 139646433067060) (lf 34638441930803) (lf 34638441930803)) (node (lf 1558312547387064394) (lf 103366441852984) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 3293443) (lf 936836690403262496) (lf 3293443) (lf 3293443))) (node (node (lf 1270064576834265098) (lf 139646433132551) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 69823216705591) (lf 9298140900131284402234) (lf 69823216705591) (lf 69823216705591)) (node (lf 8302034753247350751392) (lf 6051252709085342334988) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3424565) (lf 120958897029176) (lf 3424565) (lf 3424565))) (node (node (lf 1368103) (lf 688180) (lf 1368103) (lf 1368103)) (node (lf 7047094345) (lf 8855464099248444571744) (lf 7047094345) (lf 7047094345)) (node (lf 9224444023323630321834) (lf 6789077440436839301140) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3408225) (lf 122059750178896) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 286739) (lf 3375473) (lf 286739) (lf 286739)) (node (lf 7046766629) (lf 139650191573046) (lf 7046766629) (lf 7046766629)) (node (lf 981897982089117834) (lf 1022413881831981068) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8523751535) (lf 6789194534027151147028) (lf 8523751535) (lf 8523751535))) (node (node (lf 9597722763) (lf 15435874311) (lf 9597722763) (lf 9597722763)) (node (lf 16040468623) (lf 138554572243056) (lf 16040468623) (lf 16040468623)) (node (lf 981902380672499858) (lf 103364831240224) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2007225) (lf 6493992588950267789338) (lf 2007225) (lf 2007225))) (node (node (lf 1220629) (lf 102259682131973) (lf 1220629) (lf 1220629)) (node (lf 100617327796375) (lf 837769591349788726) (lf 100617327796375) (lf 100617327796375)) (node (lf 16980353243) (lf 14899708003) (lf 16980353243) (lf 16980353243)) (node (lf 3260687) (lf 990896382632509476) (lf 3260687) (lf 3260687))) (node (node (lf 14832378005) (lf 1035951068658057312) (lf 14832378005) (lf 14832378005)) (node (lf 14161600707) (lf 1026940568519524428) (lf 14161600707) (lf 14161600707)) (node (lf 65427989127207) (lf 999913475881435148) (lf 65427989127207) (lf 65427989127207)) (node (lf 3522881) (lf 122058542907454) (lf 3522881) (lf 3522881)))) (node (node (node (lf 7158066364012550996100) (lf 3391869) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3959775243) (lf 15033172044) (lf 3959775243) (lf 3959775243)) (node (lf 122609573945543) (lf 1022413881966198798) (lf 122609573945543) (lf 122609573945543)) (node (lf 62129454063665) (lf 990899680093700116) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 11610988683) (lf 94566926090284) (lf 11610988683) (lf 11610988683)) (node (lf 11879686313) (lf 963864884029325356) (lf 11879686313) (lf 11879686313)) (node (lf 119311441748167) (lf 1022424878559035428) (lf 119311441748167) (lf 119311441748167)) (node (lf 1711436586065756268) (lf 7674593220167616217120) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 963870385950048390) (lf 131948912148485) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 101717040758936) (lf 9298167919530025418806) (lf 101717040758936) (lf 101717040758936)) (node (lf 1144037465621479630) (lf 1022435875957178438) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3244315) (lf 122060555993126) (lf 3244315) (lf 3244315))) (node (node (lf 6509830161) (lf 1144039658738401380) (lf 6509830161) (lf 6509830161)) (node (lf 125357547602052) (lf 8412724217184495861838) (lf 125357547602052) (lf 125357547602052)) (node (lf 108807456308923179341512744) (lf 6125039686479826386958) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3408207) (lf 990906279982137406) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1368199) (lf 425989) (lf 1368199) (lf 1368199)) (node (lf 11068532859376786292772) (lf 14630469716) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 62127843434573) (lf 124807187431444) (lf 62127843434573) (lf 62127843434573)) (node (lf 974947) (lf 7969732112650693017622) (lf 974947) (lf 974947))) (node (node (lf 3288473613) (lf 100064618266676) (lf 3288473613) (lf 3288473613)) (node (lf 12282388627) (lf 1080963973643681844) (lf 12282388627) (lf 12282388627)) (node (lf 53332287332377) (lf 124809469280294) (lf 53332287332377) (lf 53332287332377)) (node (lf 17114833121) (lf 972880884343177248) (lf 17114833121) (lf 17114833121))) (node (node (lf 10805780629) (lf 1135020364855738446) (lf 10805780629) (lf 10805780629)) (node (lf 9224227824150619963546) (lf 8855364999165921312826) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 123710025113761) (lf 15235514472) (lf 123710025113761) (lf 123710025113761)) (node (lf 3227943) (lf 882802290967740464) (lf 3227943) (lf 3227943))) (node (node (lf 55528894341157) (lf 117659287601196) (lf 55528894341157) (lf 55528894341157)) (node (lf 8486466154191170060422) (lf 8855446079352376918102) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1941731) (lf 999906878945787918) (lf 1941731) (lf 1941731)) (node (lf 3227993) (lf 990906280519008326) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1384581) (lf 688133) (lf 1384581) (lf 1384581)) (node (lf 103915460010125) (lf 126458467762266) (lf 103915460010125) (lf 103915460010125)) (node (lf 1080987069898670224) (lf 1022431474689376278) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 8389566565) (lf 7674701301061115166742) (lf 8389566565) (lf 8389566565))) (node (node (lf 1204243) (lf 131948911951879) (lf 1204243) (lf 1204243)) (node (lf 65425170178103) (lf 117653516222516) (lf 65425170178103) (lf 65425170178103)) (node (lf 122610379350227) (lf 1022425979412856888) (lf 122610379350227) (lf 122610379350227)) (node (lf 3383707) (lf 7674593222366639472676) (lf 3383707) (lf 3383707))) (node (node (lf 12550627467) (lf 1026938371845161046) (lf 12550627467) (lf 12550627467)) (node (lf 17114325179) (lf 8855464078357723643962) (lf 17114325179) (lf 17114325179)) (node (lf 811043) (lf 7231844329804901122060) (lf 811043) (lf 811043)) (node (lf 3424567) (lf 855785091249979448) (lf 3424567) (lf 3424567))) (node (node (lf 88859811120682653817520134) (lf 15301640244) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14564270279) (lf 9372081019704308629600) (lf 14564270279) (lf 14564270279)) (node (lf 7584194637) (lf 675621314945531924) (lf 7584194637) (lf 7584194637)) (lf 3375461)))) (node (node (node (node (lf 1204357) (lf 3506545) (lf 1204357) (lf 1204357)) (node (lf 11342766245) (lf 117660227125306) (lf 11342766245) (lf 11342766245)) (node (lf 12249124497688531386436) (lf 1022421578413490188) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 8523735119) (lf 999895884231999508) (lf 8523735119) (lf 8523735119))) (node (node (lf 10403045515) (lf 16107044871) (lf 10403045515) (lf 10403045515)) (node (lf 855780697633505422) (lf 981879282806980652) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 48933972254741) (lf 1022425977802244128) (lf 48933972254741) (lf 48933972254741)) (node (lf 1040507) (lf 882808891392950298) (lf 1040507) (lf 1040507))) (node (node (lf 10182981044251920580612) (lf 1026922978548154426) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 828762948696850582) (lf 1026920777310109750) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 123710025195727) (lf 1022424880303865918) (lf 123710025195727) (lf 123710025195727)) (node (lf 3227925) (lf 120957285761060) (lf 3227925) (lf 3227925))) (node (node (lf 12684796045) (lf 1135030260460388448) (lf 12684796045) (lf 12684796045)) (node (lf 46734412128323) (lf 1080987063388209228) (lf 46734412128323) (lf 46734412128323)) (node (lf 108203214782563297027211302) (lf 7674512145478718750734) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3227973) (lf 122058945560644) (lf 3227973) (lf 3227973)))) (node (node (node (lf 565253) (lf 3506557) (lf 565253) (lf 565253)) (node (lf 12550774955) (lf 16912449612) (lf 12550774955) (lf 12550774955)) (node (lf 113813078204559) (lf 1022424877082640398) (lf 113813078204559) (lf 113813078204559)) (node (lf 13577312605488242360368) (lf 120956212019220) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1215980696489771014) (lf 1008900883457245228) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 16174686353) (lf 8265105209906579554348) (lf 16174686353) (lf 16174686353)) (node (lf 119311441649815) (lf 124809335046180) (lf 119311441649815) (lf 119311441649815)) (node (lf 16980353213) (lf 990888685782564896) (lf 16980353213) (lf 16980353213))) (node (node (lf 3825410071) (lf 138547525812300) (lf 3825410071) (lf 3825410071)) (node (lf 11585104751532957909018) (lf 9298194941127789690934) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 53332287299617) (lf 972891875365814352) (lf 53332287299617) (lf 53332287299617)) (node (lf 3211553) (lf 999900284157624368) (lf 3211553) (lf 3211553))) (node (node (lf 123156108083344) (lf 1135033558995271782) (lf 123156108083344) (lf 123156108083344)) (node (lf 56630687948871) (lf 1026938369496236116) (lf 56630687948871) (lf 56630687948871)) (node (lf 909421) (lf 990879888481452046) (lf 909421) (lf 909421)) (node (lf 3260753) (lf 122058542219326) (lf 3260753) (lf 3260753)))) (node (node (node (lf 204817) (lf 12214902838) (lf 204817) (lf 204817)) (node (lf 97318390292645) (lf 16107044948) (lf 97318390292645) (lf 97318390292645)) (node (lf 62127843418185) (lf 124809334915092) (lf 62127843418185) (lf 62127843418185)) (node (lf 811059) (lf 7305658333195195957270) (lf 811059) (lf 811059))) (node (node (lf 5436219409) (lf 113258757996596) (lf 5436219409) (lf 5436219409)) (node (lf 29140480991253) (lf 1080966172666970164) (lf 29140480991253) (lf 29140480991253)) (node (lf 12691792317210304249880) (lf 124807187660848) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 2072801) (lf 7674701306558673305632) (lf 2072801) (lf 2072801))) (node (node (lf 14563942553) (lf 119855827861588) (lf 14563942553) (lf 14563942553)) (node (lf 139100906021037) (lf 1008908577555513402) (lf 139100906021037) (lf 139100906021037)) (node (lf 123709890961569) (lf 7674485122781442850828) (lf 123709890961569) (lf 123709890961569)) (node (lf 3375405) (lf 999913478297354288) (lf 3375405) (lf 3375405))) (node (node (lf 88255274414894044227608580) (lf 126455380754476) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 4899528773) (lf 8412724223781565628506) (lf 4899528773) (lf 4899528773)) (node (lf 1958115) (lf 936826794798612494) (lf 1958115) (lf 1958115)) (node (lf 3359067) (lf 972886378143219782) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1646737) (lf 14362402902) (lf 1646737) (lf 1646737)) (node (lf 6936768500368374268044) (lf 125359358771296) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5839167571) (lf 124804636934166) (lf 5839167571) (lf 5839167571)) (node (lf 7852564533) (lf 7969885235038023893014) (lf 7852564533) (lf 7852564533))) (node (node (lf 3422773267) (lf 139647037456436) (lf 3422773267) (lf 3422773267)) (node (lf 93694038668630720082395158) (lf 1008923970718318644) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 121510733439131) (lf 124806918635576) (lf 121510733439131) (lf 121510733439131)) (node (lf 3260681) (lf 7231916400593078714404) (lf 3260681) (lf 3260681))) (node (node (lf 10805797013) (lf 1135024762902249558) (lf 10805797013) (lf 10805797013)) (node (lf 4228325409) (lf 9372080998813587701818) (lf 4228325409) (lf 4228325409)) (node (lf 1859747) (lf 7674593209172499939340) (lf 1859747) (lf 1859747)) (node (lf 3326265) (lf 990906279579484216) (lf 3326265) (lf 3326265))) (node (node (lf 12282290339) (lf 17046683700) (lf 12282290339) (lf 12282290339)) (node (lf 972891882211819716) (lf 9372081021903331885156) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 7315693613) (lf 6789122476433113088020) (lf 7315693613) (lf 7315693613)) (lf 3506533)))) (node (node (node (node (lf 1335431) (lf 3473779) (lf 1335431) (lf 1335431)) (node (lf 12416524453) (lf 126456320278586) (lf 12416524453) (lf 12416524453)) (node (lf 12249124497688531337228) (lf 1022435872064864268) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 17114718439) (lf 990893083023835156) (lf 17114718439) (lf 17114718439))) (node (node (lf 7453250302387237781643) (lf 16912449543) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1071961176731336846) (lf 9371765739143089799212) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 12544308434414017740820) (lf 124809469231136) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2089211) (lf 936833391868379162) (lf 2089211) (lf 2089211))) (node (node (lf 10256632912558071889926) (lf 113258757996620) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 3825655861) (lf 9298086854736732602422) (lf 3825655861) (lf 3825655861)) (node (lf 140202833862863) (lf 124807321288766) (lf 140202833862863) (lf 140202833862863)) (node (lf 3162391) (lf 7674674288259443916838) (lf 3162391) (lf 3162391))) (node (node (lf 846764701211852940) (lf 1035953267681312868) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 55531042086981) (lf 1144039658134208588) (lf 55531042086981) (lf 55531042086981)) (node (lf 1071983720075411622) (lf 7231799294908138962958) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3211591) (lf 122059750867024) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1613957) (lf 3408255) (lf 1613957) (lf 1613957)) (node (lf 1400971) (lf 119860592590926) (lf 1400971) (lf 1400971)) (node (lf 8781650092566125297862) (lf 124809334865934) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16175177937) (lf 6051252714582900473878) (lf 16175177937) (lf 16175177937))) (node (node (lf 13892706443) (lf 1080958477495304236) (lf 13892706443) (lf 13892706443)) (node (lf 3691421747) (lf 9371927868729675431980) (lf 3691421747) (lf 3691421747)) (node (lf 122609976533143) (lf 1022418281623388198) (lf 122609976533143) (lf 122609976533143)) (node (lf 14093884496544902529086) (lf 7010591498306157215776) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 5972893717) (lf 139647037456460) (lf 5972893717) (lf 5972893717)) (node (lf 105016045559963) (lf 927843783054819386) (lf 105016045559963) (lf 105016045559963)) (node (lf 1585320401054597152) (lf 122059750137936) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3424547) (lf 120958896963632) (lf 3424547) (lf 3424547))) (node (node (lf 11208532131) (lf 1144052852743716988) (lf 11208532131) (lf 11208532131)) (node (lf 98531217821735768226848774) (lf 1080987063388209236) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 909411) (lf 999890386271125518) (lf 909411) (lf 909411)) (node (lf 3473749) (lf 7969930296323065118788) (lf 3473749) (lf 3473749)))) (node (node (node (lf 598041) (lf 12483354682) (lf 598041) (lf 598041)) (node (lf 95119232770189) (lf 123159664394326) (lf 95119232770189) (lf 95119232770189)) (node (lf 62128917192721) (lf 1022407285433204758) (lf 62128917192721) (lf 62128917192721)) (node (lf 2007267) (lf 846777895082197014) (lf 2007267) (lf 2007267))) (node (node (lf 14026940559) (lf 119852807651333) (lf 14026940559) (lf 14026940559)) (node (lf 11363716797751741530132) (lf 119852807847988) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 15101272265) (lf 1022435874480783408) (lf 15101272265) (lf 15101272265)) (node (lf 3162371) (lf 990899680899006496) (lf 3162371) (lf 3162371))) (node (node (lf 50031738707979) (lf 131950455947348) (lf 50031738707979) (lf 50031738707979)) (node (lf 1564735) (lf 8265105217603160948794) (lf 1564735) (lf 1564735)) (node (lf 15101272273) (lf 7674512144379207122956) (lf 15101272273) (lf 15101272273)) (node (lf 3522861) (lf 122060556075056) (lf 3522861) (lf 3522861))) (node (node (lf 8412490009117514285188) (lf 12214255668) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5436416069) (lf 8855464095949909688410) (lf 5436416069) (lf 5436416069)) (node (lf 1859787) (lf 122060555796494) (lf 1859787) (lf 1859787)) (node (lf 3490139) (lf 999917878491414608) (lf 3490139) (lf 3490139)))) (node (node (node (lf 7379454317793767374980) (lf 14630838362) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 8707709974640019669132) (lf 139653010145376) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6107619411) (lf 1022424877887946778) (lf 6107619411) (lf 6107619411)) (node (lf 16980549861) (lf 936831192845123606) (lf 16980549861) (lf 16980549861))) (node (node (lf 12013707411) (lf 981884783385329718) (lf 12013707411) (lf 12013707411)) (node (lf 105015777091763) (lf 1144034160575987764) (lf 105015777091763) (lf 105015777091763)) (node (lf 122610245001371) (lf 124807724630084) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195149) (lf 7231952429390097743908) (lf 3195149) (lf 3195149))) (node (node (lf 10403094669) (lf 1026940570868416602) (lf 10403094669) (lf 10403094669)) (node (lf 175926021652512) (lf 1144027563506122828) (lf 175926021652512) (lf 175926021652512)) (node (lf 107598678076773038304280612) (lf 855787292689154060) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3473723) (lf 122060556140600) (lf 3473723) (lf 3473723))) (node (node (lf 8486322021408760414342) (lf 12214501430) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 6107553867) (lf 15235252347) (lf 6107553867) (lf 6107553867)) (node (lf 16175177957) (lf 7969714097152671875092) (lf 16175177957) (lf 16175177957)) (lf 3211625))))))
set_option maxRecDepth 524288 in
private def p31881 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3e12357c6af0ef1457641c86ed06f944ee24b913aa2b712bc336515985aa19b28abc8472169455616e87f58fea20543b45153845243da8a8c039007a0acc119827aa29f1fcc4138758a29b0afc18f82f8a07340e432d514b8406334289bd13700c14526142828b06a5451e03091370155451630c859ca0e740c43c447d78fae20f43f285388ff341cc20b45858ae216123d8c7f9104e1ec22c2c67d0b09450e40a87f48177010c05d51418c26164a37ac8250dea018288fc061223e074289fc7f3104e20ca89ec14b00fd44b689684d48e3f20a438f512582aa449240dc8311036196a37bc6f700c144ae0d8912b0e4544ee89d81170f9a1c564158714a2770f8426b513980c2029489bd1290de544d60788120a0bf053409346ffa0be1bfa899c04b009e0a6a898c2fb10821dbe413876ea25f19dc40ec827103a196a3e7c8250f9d1c264148708a25b1f3c895c8250e711ed63da912990561bfa893c157224b039c03f512381d201fa890c06103a6447e3a186f2a23b0acc1ae43b1807e0ec237bc6f7022e203438c511b89ae41a603090690fa10ae615c807ea233012c1504745904a1d127ffcfff06f9445e0ac807ea22b08a419c51138566444630e829c8d4f400c33885bb0d4d443e242838f0795443618d83130206052c094510b8d42141c2ed86caa00f0d54803510982f6062476c51078f061e443f0502da05a1f5a882c0e7036d1f1e41387c6a20703ac03f51018f221e0a3fdc8150ff541ee34d836720f543fe1e4859aa1fb20ec3bc86bf8d2e1afc3298334a1f71f9c29d50f9a06220b287bc69b06c241ea87ac47f09cd43ce075847300fa0aea878c6690bcd43be41887e6a13f1a8c1b786270bce13fc206840b213e0d4a83ec56b20f943b634086130d7943ae06e80c0a13f0b4484f50e98bbe199c28450e7876e164a853c6a31fee0d447fc82d105a6429a395c8290e55439639d90e3a0d201827fbc6a30bca09041218ff68eeb1f8c3ba46ef8dde1d5a405c60f0d79172e40585caa17b180420390bca1c3187414c50df8d2a1a0c36050a58d4619ac16882d3214a142a86dc6a321b6141286ec6a30a1a05cc28385050bca436e33583528dd31ba441750d9889e18d2847c69907fa17e484750d7847a179a86ac6a306de189c36550d3907a1f5a361c6970d8543461e48ff2a19f185c36150cd905e20c43c550cb8c3641223f5c6850d811bae37587eaa193040c09750c78c1e431634286bca187133425450c18bf242e285fc75704a142f630d85e6a1771024202802ea1731a5c35390b7a10242d634b86810c261afa2cbc56b0b2d168e2b986210792168a859c5f90d6319c435850b1842e161a404c6ef1012172a3efc6eb0fbd42463519090a15f17e4856c69721521a9c855c82d0dde1f5c41d878ea1530ffc30b86970c8e192c35e846f09cd1f6641887d8a14f1034852c40b005d428e35e846f88de1f62850c3570c0e09e284fc2d3005d42761538632a0ff41fc420509b8aea15dc01750998d061af284bc8350f5720543d55095905e20c440850939ffa203a848c3590d71423e41f86e90fb220ec377882d0d4e192c273508d8c1e422e34b86bea1130a9c31a50878ae219fc3018586a10b08f414e50838ae218148245081a0de20ea83fc8270ff141f61db85968f931fec40a87c8a0f70b1c19a507988ee129a35ec6970d7941de273841b20e741cc3eb5075907641ce41e87a6a0e31f5c837c83d105941b631181fea0d703ec08d5069901a1bda833c3870799419601e8217037e0782831c307065d418638a905f90561cda0b3c4850a0905960b3800902c9417608080ff0cd90016002800702c1416e33584c0a0b312b433650578076054403f45998ae616642f35055837e0772829c1bf03bd0eae2b885750755414682485e70d4205d2826c219042e09e2773d04d1dc20f7c773504f886a0e341e5504d87ce0f8c76e504b886a3fc2824c6a3046e179a823c04f043601fa822c62706e512e625c866ca08709a415d50418ae61a7c336474390561d0a81ec217207940fe0aa81b6a07b013c0df81fe8f3b20a43ce46af8dde20b4357503ba0761abc41686ef0ef2206419a85c70cb540ee2dc85bd0cb60cd481cc81d104e1df280cc6a10a2e406281bc07309c540d623b84cd094d40ce3148448a00b121435090050a16102c1e65031907a1de2817d01f0a7140b641e87e488df1ba441f446988d201dc237502b889a0fec20d4ff59fea142a807c5690cee17dc8075029863e0dfa250c5690bea0e7c25082d90b01409e3eb8479073e1bbc3dd849aa04b02840e4827ea047133429c50218ae216123c7c6970c2e0ffc35e865109cd1bb6376878ea03f3ff43f2501d8d5a16f419a501b8d4212142909019880e140a80bc6a1090a1484203850aa02319cc2fd86a8a0171a5c80b477b8d2e4044377882d20161dec374883f202f1b0436186470b6e1aa2805c3370c9a402a80ac83f202720c43bd50118d2e1de441d83370ca61b02807c1cf0b0140362268538a0170ce42de86a8a0131a5c3eb87d90dde1ba4416883f0d4e16dc35e5007846e0d3a802c407090a142a801c69908f2139a800c38707d619f41d64fff8f123ff641e883a9ff717ec3564ff98a1219ac1a84ff78a123fd6245848d005d3fce2b9862303fa168a7f8c38d07a53fbe03980790575) (ReplayFast.packedGroup 6 0x47a61c583a8a013402427385bb0b82479e35490810d79479633c881ca3b719c4353900909ce20fc8ed51e3a02a1b028f0c6a923bf16dc35e51dd9ffa139c8edc5c10d791f161cf867508ee126c3dd87c5094e47661d9859aa3af1f7c27451d5a1021aa28e9c6230b3547460e081dca39f1f0441b51cd870e0f2a8e5d195089a46368c68836a3931aa48e3d0f9066d471630f83ef0b35470e0a8832ea3831f6427351bf86b20dca8dec81b107d467e301919ea3770e7c8d551b98296049a8dbc23706a143ee26686a721f546d6110832ea3671bcc8d8c75103d546be14e829f047607fa8d6c23d0695439e2fa90e6a35744d482a51a9907e1f6482a51a78bf61aa2353c7d90dd21a9a8d2c39f099a11dc33a849aa3471b8438551a182461c7c372519f8cfe40828cec09721d5466e04b80c0a05b40b429d51998936465e3e087f6a32b17e43545193a0e21aaa8a4c407229146462fc9177231f41c4354518d8dd614e28bbc47f22af0ff427351498a1a140a8a3c21d03c945061ff84e6a26b126c3de87daa24b040c093511587fa13aa886c4c70982122409350f58a2a121428150e7873e15f2220c5db0881427e1c383cea0ef1f7c27350638dbe1b9282ac3fd2005410e0189146a03b08f484f50058d3241da7fdc69520753fe634a901c894319dc2504ff58ae2455a41ed06f22191a9e34a86a690631a847fa482b807a4152414c68721cd209e0289004904b1a8c7fc48238ad645da410c6a32291207e0229134903315ac8a0481584424492409c69b2229203634c90f4900f1a547fd48058296418a3f5c6970fd5200e10f832e9003038c82143398d360ce22bec5690af9045601981148b2715ac2c941d3806a074a0eac03503a9074601a81d0874700dc1d143a1806e0e821d2c037074902a601880a8814b00c405240a78062029a055c0310155048e022812282430114090411f808a047a08cc033023102de02180b68173010c05c41ed808e07b20f7c04703dd07ae02381ea83af00d40eb41f1808e07c208bc033022d0eee02483ba877b01241de43b980920ee21dfc049077d1b0634b86c08b2b15ac2ca47f190621fc237dc83d0df51be641e86f88f8b20f43e24013901a004a3a3c80d0e8d1c0e40687028fdb20344014761901a1d82387c80d0e1d1ede40687b68f4320343d046e3904a1b8a3cbc82510011e4641287968e9f20943a74723904a1c8a38bc8250e2d1dae3c8876a8ebf1e443af47c18fda1f023d6c7ed0f59172e40a85ca8fe7205440941bd904e06f23b3c8270ecd1ef641387bc8f37209c3f947878f0e1e6a3f1c787100d1f563c387d48f731e1c3dc47a58f0e1e92118c7e304611e563f188048ec71f8c3b147518fc61d423a4c7e30e911b8641586e08eab20ac3ca472d90561cb236fc8290dbd1d2e414874a8cb7208c32d473f9042196a39ec81f0cb51bee40c865a84631d5411841bd8e7e06f237cc73d0379018637d80608de71be403046f18de60182372c6f100c1004e37280128dcf1b9c00946e38dc6004a370c6e10025462e1cf85f50cea1074050827f039216028c4c8472115433e34b90ce866b1a6c19a43378d360cda19dc69b06751ab634a86ac89d71a6427544e78d32139a274c69909d113b634c84ec8aff15a42bf45818ad216028bac05122e902660258098a0bf013482f50eb809643aa887c051221d401e3519006a22708cc889506d809e41b2858c571216141ae01d906aa0cf014483350a1846e4282864c04d2191461e30b909882cf1a840b3504b80a2412a827c051209d414e10b905283ff013c0ff43cf80a20f3a1e9c05107a50f3602883cc879701441e543d180a20f427f8c0511fe11b2e34f86ca83bf00f40ef45078d42141a282c6a10a090d4e35183528a171a8428545038d42140a284c6a10a11071e2bb81c6872715d41c94129809a04a2095c04d025504be026812e825b013409640c180960302059c0390165046e01d811a824f013409345878ae2161a2c4c5710b1116862b985a08b3f15cc2cf459d8ae616722cdc5730b35077601e81dc83cb00f40f241e1807a07820f1c03d03c50ea601f83a8875f00fc1d743ad807e0eb21a5c6a306950d36351834c869f1a8c1a743518d460d42808c6952021162e2b8858a8d731a7435c442d809610b25b3c69516cd2f9634a8be4803f00f400f51858bfe16128a8c60122a143a635090e8875700fc1d55001807e400236fc6df0025460e1e78575071e19b28c0c66d021a45ea8bfc5e104860904336917d890e1224017517b8bc245ea89dc13f006e44ea8bdc5df013e426a8bcc1a90346024405951778c261652216c0df085a02628bac38d0799026604c80c0a2e708f41b5829ca28b15cc0fe914496cf1a6434d8b66a2e317dc0e7824e97cb1a6434b8be4a2df186c87fc57321fd45b602884c6a2af15dc2f081e104f543be1fd844d08512f56340868317a93aae196832b00fd380e7558e0305b23b1a00fc067003e0782837c04d009e0c6a3c1c7830f22455a357c6950d5d20be877882e8ef31a5483746ef8dde1de241dc83d107642d28b5c66f0be61aa634a86a8a2d315cc8a251678ed21d6e40a875aa2cb0ffc8015163807600f48b0cc4f19560b64674515f8e560582355c6950d5543f612c85e6a0df1aa47c8d06f21f93e167c28f908f6720543d94f858af6)) (q (ReplayFast.packedGroup 6 0xcea9e2cd3d0c5e33829e1c0cd010a029437fc6ff03614f061ec86f0a77f15c42bb9386a77b40c43b253bb88620f329dcc57b19294ede09a812098db01240228c6ca76b199c2b98575098a130c21783cca76719a42b9857703fe0dc418a53b1993a4ebe69e85371a8d4eb622c839f1a454eae64a849719354ea621992aea74f11fc27453a580d601d407280eb1fe94e7e9cf8c88a7471e5437953a18ae615d425983cea73f164464b539da25202929cdccbb18b20b6467b539987e24e329cbc5710ae62f0c5e385a517894e5641f9013066d4e4e67b837b19c94e46653857b19d94e3e64e8cf306f633829c6c0e508e54e2e8328298a71303942355387843e07829c2c6770af60b7263acd331a92129463a538386b64e0633f86b882db05c40b6802ea6ff02740848174a0d341a4268537d83860b529bdd06510564de63029020a6ef0e1c1d65375880e111225ec4bd0cd94dce10d81fe861f0c3c093506b828e41aa9b8c2d104820d2a6c0cd811e16092c7a0536f8d1e19b2852c66b2149090e2f28241048620c299cc39f26714db6342908aa6d7087c0f253698e1e1cc29b3c68308fe4022414c56b10514d960a48128a6c719ac27784fd1fee0d4a9b0d07109d94d7e354907122814d763eb9140a6b7469c84a909ca6b30afc34586fa9daf148c3654ec19d6a3b5c1ba8ec0a6af20d43f98630a14b142c20690a4a6ab12142605353879213029a8c4fd214d4d3e302827ca69b0fec213534ba20246229a4c51502cd4d1e203843ea68b1694306909ca687422c2e18334a6830a9c127533f85960d2a84ec5f12139484694d82bf24214cf68f483a9070e130299dd1430fb91fde3fb841ca67315f420b87f78f5a1fda99bc60f06c64aa299ac3b7230e210c3d98426a6670e5420b5331a2824cbe3ef88370d594cb62928468a0e741cc1be532b854e0df2994c60f0bde1164318532784520cd2992c60504f11fc63f88810a647055c990c0e9036d4c7e2d2857ca63b424c35e531b88d211cc06f8448a6330b640e8531782564c5608381050cd94c4e0088009084602e41dc87118f4a1c42988c23b03f24c3e3118298a61b00a40a481f7024d4c2e0a684b702514b96168824106a10e861eb8385022e4b941d053098c0a161a983c73903614c162c881ed077e4c0e3d28752a6031c7c08f52ff8062034437244478f4a1ca2220c441088d4bf630f86caa5f71bcc3b182aca5c70824023803503724b8c0f6874b0e821b942d581d2a5f34b4c3a052f787421e1c38352f580fa01ec19752f381d611ca978c0e508e14bbe03e807909c54bb608f800f03d54bae9728116a5d30a9c05252e78e02029a972c7870e394b8e01a85a90b4a4482970c3dd0de94b7e2f692dd8ce61aa296dc62303fa167296cc5d30bca09e296bc02107514b563fd873ca5a71d2c0f6529581b24a52968c1090cd94b3e0788116a59b07040f052cb8aa6138a964c02b07514b1e33e8586a58b128c2714303860619b2187c30f0cd94b0e0798116a5831c8495fc715022d4af607892bb822e1c4c38f881ea5731d2438d52b7a2521c2a95ac6050bce097c2c3526b822a49ac09052b381ea058c09087230e5d4ac604280a502c61cac37e52af811e036406046bf9ffa40c435f52ad8f161e248098ffd0d7d4aae3348316a5531a6c95292a78b961dfc42186bea54b193c32b92a3a1164a8680a8334a53f08740f0529d843e077a94dc2bf063e0b7294cc0e7207d4a5e09a928901ea1c343918120a52b023c0595293890a130a948c5b721154a3e3298334a51b03d408f528b8192031c75a5289811602e2943c0d5019636c2942c723023d38360198037006a3832941c6f30f2a16d2940d17d09850a4614885e6a13f0fac84f527f8372074262dc0b90116316a93ec26503bd49ee29b913aa4f319bc85c52778a6e03c489d52758d86407c29e50f18d4608f431490f106a112ae1d984aaa4871a8c9215273846e0d3a92dc2cb24b549c623b849ca4df0524096526d822a49ae38a8720a4d31d9c16f5267857e487a932c2d91ad9498e1658314a4c3083c871525f8ce2469a918c5f5246149761608336a4b70dac92cc23d06a5495e1fe841ca4ab438c3e884d2a4a745fc1a5525185960dac912524f8d061b02926c1fd0635492e2fc86aca493040c09452478ca2170427342fb863e0afc17d5225847a4892922c23706aa0d2a5a7c845106e402a5a3cb4f089a2d1a921c2cb0cd943fe31090fea483073c33b857ea47f0afc40e523d8ce21aaa90ed21d067548ee119827ca47308cc14e52378466179a91ac1cf05b948ce23c84e8a4630e7c2c04aeb95ca1134575522f868619b2916d0bb0bcd48ae35490810d8148a68bf8350a3db18848f652278b8a139a912c35303120d2a911c2bf0ce6487a910c147024d487e2b58689103948762e484eaa43719cc355434d825e4324082834ca4331bec41650c388ee430a90bc5e504f948561638336a427053409652118ed6196a907c5bf0d7948360398472a36f0d548db520b84e2179a904c149024d481e38a86f0a40b18142c552038ce246548389054a40305cc85351ff8c0e0d6c35c51fd8c52179a8fdc477093547e634184cd0d82407c29d51f7867e0dca8fac237069547ce33884cd0d5620bc29d51f1847a0d428f7c66f0d51476e23c91daa3db0f2421f51eb8cda) (ReplayFast.packedGroup 6 0x527e1f8949ea24701348914255827a0952a16c0cb2859509e1f19426a13f0fac84f541982725062054c0cb0151531609d8116a633083498c41bd8ade06f237cc56f0df152d607194b4a877051ca1d482b8a8e20aaa19c561286549fe101927ea74b173c9d253838c064e0a890c5cf2241530e0a8811a90531854414527d843a49f2945c0cb25154a1e06b928690471a04411481f8266207a40cc681103120061108800a6ef0fac9bb534b87e60eaa8e6c3eb2399419e1f59066a0a700f4829507b86ce4d2c83d54c1a5a202740ba54bfa3aa4db2a5ec2b3247552ee8188334a973461430c944f0b354a8e2db85bd2545445e1109116a96f0eb401380b2a96b087413282baa96708740ee54b190361db417c54af8c524abaa56c2090af606e40e9400d8772003405c54ab81be10cc8cd54a989b2131aa53c6290885529610a81450de9528e3008644a94317342ee8278a93f00fc072807f00420eb2a4ec0e50165026e04e809b0bcd526e0748472a93303940d44387870e500aa4bc433292b037c23554938bf20ff420b51238292448aa48c16f02d6426aa47c3fb082d523615391a72917425431a548987da0f3214fc7090e3e02e4004811e852f0a7c2ee8296a90f15ac3068808a90b2c447f98b72a90708f41a7451d8a3a147c51e53818c064e02a40c83f20264852a3fc5070a121214298547d83b2071a800d09b20020e1c33682d1005d46b616591aca63f17ac98f547b81b6466aa3cc4850a46140aa3bc663062951d611c809e9fab376c7ef84231fa94b0607892c0a59f04cc9675473897e04a2a38c14b060e049aa37c3a9289e0e2421f546da252512aa35c6f50e1a02da982c0c108424c12a34c70d2801519e9d185b0a8630f2ca1883cea5a3042c96851b1810603140534727a3621c9a12fc25f0bcd51960dc81eaa8c70fbc03f542d811650b2a30c0850062035409a80450dca1bc438f872b2252047c090816302c24f8c053847f22a6441c8ab46ff8dfe029aa2fc43b255d517687187d109a9516e3d280609e633cec1768f30a8b3438c39d81b08503037c140545787e60ea2140c431018109de13b85d50501048e0919455888e0ef295fc4d3257e1f32a29c1dd26f20782a28c083016d513e1c383eb075151360688415014d512e04280a6a0c304ec83054498a4e5082895c13522560482a23c15727e3036c0db52c182664b049f8544584360cbaa21c083018a02e2a20d315025150fe186866ca87b0fbc1e5506181e24182a1dc0fb025150e617f866ca86f229c451807ea5c30124970543583820b52a0bd315282d50ce1fa80e908d5427e1c3909f079650c6310859ca58704ec9614093812602542f3542f896a5092415c3f5029a12d42714217842e20aaa16c423017150ae03a807d0166009c1d446f780661bdaa14c033027e0f9437b5427870a16441dd40a9810610540545425829a4922a11c3f50abe11caa10c6250d95507e314843ea83b149c86a46bf86c608a435f541b8d0a0d9418f8fff21150a3e1c583ae850b0a1414785e6a8331294090425581e60b6408a424d849a16f412a5417829a12d40945415808e0f742c886f328271d440f75411805a078225dc4bb020e04a2a07c10320bd40de03b9036a81b080c0dc81d4a817087c2c354098876466a95ec1332579501e96d83d0a0c306c48308116a80b0fac21d91cca8070fc41d45401811602da9fdc37719f54fde2528c76a7bb0de466b504da09a0a1c18a81fea7b3335c1bd8ce89a37307429b8c1e9a33346c29b8d18a6bb025c84d5297818e4a5a890c5e127f5075e9fb86070cbe0d6c36686d50dae178435c850f2802075c94f827e9a23013402792aa91e30a2c144831291b311e49ae471b8e3628941b08a0e8e370d8c1b289f883af15c42ba83af280217849f286670cd209140c380af0332099468881d711b2426c38d810c91cb27841b189f691b315c42ba83af00d2236447488f111ca23549ee93ac8e37313c09d804d213603bc08a87190e8e452c661927f1955075e33485710aea0ebc2f093e50cce15cc2bb8245009e41340ff909b05ca03bc0868309189e04ec08a87190e361d1c3ba8cab03ae083419441d799ee4e4410781d69a2309942f093e50cce19a42b9857722c20884688804f03fe0c249ec4d1184ca17849f282450cbe19a4333912127ba01a403d807d07ea426c349810d065e04942968d10a80317849f286670cd215c42bb865f04fa09e40c380af03324efc0f0801f0d2601f403c909b09c6043425a8d10a7ff031c61d53fd87aa4f749ea53f7a7ee181c1ad865f0d7217840c993fb84fe4a7c13e53f9988a04fc64d53f786b632429fac65f0d2502ae20a80d101554fce09993f181e2047a9f7c28b186d4fb63f987dca7d715ec65553d9821a426a9ead3d51a560f7c6a1514ba7b2452c65d5121a79e34546558c4f19fe330c68293d927aa04ec2bd80470372035489053e9828604ec62a53e78e32045a9f2c03d007209fa9f1c0cd27c30214052529f8ae215dc94f53df85e22b329eec55927194f6e68285371a114f66107820919454f5e01b8035195d4f561f383e31a45447e0dc911ea7a7105482153d1819a035460e53cf806600dc62853cd8c5e4bea9e5d3cb19ca081466853cb8426082465e53a187de4e826a4cc9f1a8214dc6a453c981e644ea9e3c5cb0efe))) (q (q (ReplayFast.packedGroup 6 0xe7ca474005800a1b4c3dc8abf2afa2e4a55fcaed0f720014a7586710da655ec55f8ac721992bb6a9187b9000a1b4c5c947b9800a53ac33886d30f722bb458882cb0bda1aa441c86ed24b646b41b5957d24a20604715837d15fe0b6418e8f0f042e0c4a588c2a72afa2afa576d4eb0ce21b4c2f686a910721bb4a8c837d158e05cc2868507080e27dc18f8a9f16421844ab24ac7965a0c7c57f4ac582e629d23dcc8f7000a53ac33885ed0d5220e437688330ece20d43d591430da60d54a918b2d15fe0c7c94d837d03920a8ca50827725b2420c0508be121ce0e7c317841e8eeb050415387f30eb617241288ac526810016369800514491c1e3d591430ce2439c1cf862f29250016002877508c353ac36985352aa60b2c33885ed0d5211e441690d3106a1fcca9084ed2a6e1704201925124b646b41b5817b03020614884906f1c56360c09d80cd014e1bf438387090f7202e46e68ac70c6618d41f38460958f0a9c154955f118e232455690431eda02f41ea8eaa958b033410695668eeb23dc00247058eea1c1247bc2cb06d649123cbc31f163908c656285a5158d001600286d314710016a7586710bda1aa441987bd08f2557441c86ed105a434c41a87f30f561b4c29a952104620df41c09561028206c439a87390e561e5c00288f70c6a524c31c860d073e0e6c10a85b091ef115c37a8321141d08c633885ed0d5220b4869952102b60ff441987bd08f255743b388350fe61eac8a1869505460a9c15482ab0462439c5888aed2926106c318839b27c2184438088f7264a0d544648a9f0dea0c7c15f953891ef4d3c47b4b118ece2c4456c8b7125360afc90f81c92a262dca576c44f054e0a8c41690d32a42056c41a91430ce22bb4992835513b94c9633889dd105a434ca90815b047a0d4416982bd25ca54cc992831f121a2c84ac08b34a64b20cc3b382dd03924c945434aed95da4d3e1aa8a9a84630a8c1fe90d32a4211e42f686710d2a18bca49841b073e0e6c050808527c21c0438287970b62521c11282310376487c5888a9f166a0d549a74aed8c5e113c8738ad911ef4b948f882d311ea2a6c47b8aed1612560685d8629210555fe3318692aafb0dac86e557baa462c7455490cd063e2b9aabcc31f06f955de87c91a6aaeb113c7d755738d163feaab8c31f05bd55be02780510b3d55b62f2827aaa6f11e4a9b556b81a64beaa91c3552a4555a61fe841aaacf0a9c2e485c1080653d484e8635014e0f9c89b555382b6496a7a3d5531e8d1ed63da8460a657189c36550cda34e43349955565889e5232ab1c50d02e64d22ab0c45b019a18d42e0841aaa4714340b995228dff021406686feaabf0dd41bd8ed8a4db49b408f555d806600dc24f555b857a0d4aa9fc56b2a7d1b9e3a886e6a9c70b34a715559880e145c2835159805600b48ac5557847e08ec0175555889e523a8cbd1970b01547e33a85ef2a3e439a81cc69b058e454c34590388c5b0e7c33a856907fa17bc8a187ab0b96439c3168416aaa70ddc75b4ee9892e3ba2aa8c36124291f0624d873f8f821cfaaa7c56b0c2a172aaa6c4850cd9552e28a9354aa9344ac1bf5547859e00baa6cc629080e145ca6f823b29b1551631484070bcd550e0ad9348a0e741cc9935541a52a0682a9fc687103954f630f859caa7703f408d553982260b7aa2ec13f28b954de1ff84ecaa6b178c96885e7047e05d2a79d4f302e954ce01e803904ed54c631383710d9510462088634973b17bc2f58b9caa5f00ac0ba552d81c602caa95c10328e154a61659244a1b3184486c552786de520aa92c243214a0d42a91c5050a0e19ac2f28350a4b30dbc92c551d8cea0e7ca8e952188f254828c5d1430f56462aa90c3fd09d9547e3f88632aa3b4cec2c051798352038c8bc51ad86d646b2a8dca912a330a9c4ee54f7a04253dc1d4551787120ea2a8ac50d2691544e33e91d3289e1622a33c3e728cd53ae36b94eaaa23054c08d43c780a20f1c017550f8bb6142aa77d05305320a8410e94eeaa1b17ac2d293450fe24902a85c14d025154260fe930ea9b35364281550785760a72a82c47909d9540e07582baaa030e4424750dba1b6179428354ff8cd60d0c28454fd853243ac15054fba0b6417c2645119809e4462a7cc1f7053553de03e81dd0b0d53d62f88250a9e7009c24754f18d3211e440d54ef81ba0aeaa76c243214a0d4aa75c6d31525470684c847f238220faa74c14b0251539e311859ca9cb1a147fe90312116170c87b54e3847607dc0e3457f8be619bc2bf54e18a1a537ea6d816d0a0a141c24694dd881a00baa6dc48b0816140aa6cc6670bcd535e11b8278a78f1a6c9e354d58bd653443779326a9a7183c153941aa9a3073ca67c22926815336354882d20620d8c34290f70b864752a5dc82d0b8652ea99fc237267d532e11986010bcd53262869200a197180420390caa98f05cc16583508ebf1d7c41c51d5a3aa422a993c2c1264d5306009873102c548a63519228a4a71a8c92945e38bc65302a5fc5ed297d4afe09f92bea82b0824a0a52b58ae24ad28bfc6a322fd460e0289182a00b0ff4802507b8d0a41eaa52c3e9294947ee33891faa91b17b4a46512b81ea44aaa30c0f528c14c4e0659312a66b185c99a535189de4d42952c5bf254946ae23c91aaa37719d48dd4ff58b9e3fd29b6c60f26d9) (ReplayFast.packedGroup 6 0x17bc31a55c58c1e18c29a6c44d269948b630d922c85fb011c02282fcab871d0c3ff4b078bee2c1a5bec45108b22df2ad9c45915b540ee34e903aa9ff53fcad955c1a52a54b4adfc409088956f6119861d05660a62addd101108e1e043ef847f211656e62e084ecab6f187414d52078bca0a6a08cd20702314be60dc92f903a956d620a86feab67185c84554cd858e0d9ca66426784660a6a12bc25704ce179a3e0c569073e1f02ad8c60f0c2e291a164c56f05921bea0a3c147025556be95191d48b7f11e42df503b8c5240eaad4c01d2b514a4635783348b7f4a442dc85bf23a956b63b382dcab5717b435455a980ca046a82bc22120ad569e1e28392a4d349a441955a5a042513c8e951d987f647642135227906620b440e90d3244d568e8ca9081230d52fe30794beab43101ca50559f8452497c87c8334a5231a5440d881d107e20cc948559d8c1e4262a99c6990d7a2104a99883ea29f453c8b8559b85820b829dec2c10452073c19d93bd05c15666015802929ed565e05a82a08fdf40c43f75595a0264c9aac9c5dd04f956462ff9020ab1f180413d558d8cd6551c205850aa5234a4435454dda9b6537428153439ffa40c49a143398b860ce2ac5c171081a142aac4c1f729f9561e300827c8b2f184c2cb52198582486496e5585a0e248caac1c3af07ed56060d181a9012205d2abec0db01812ba65748ae0aaf705cc8db5547859a551a3bdc3630ef52c0e2f2840b081a4f940174ae99606113c57455758d7e1d5aa65c617299555ce28181890a15559e2919530aacb1214291850aaac305cc80b55578a4a5082aa9d031264d46a68d486c0a147428c82a55378fbe4152a99c81d0fb2489a32dc6970cb5533695194cca11317c48445325a1d24c94284552382e6496aa8dc60f0bda4752a67d4cf143553fe2379140a9d71df4a75465ba54a196c40e910129d721049a152a58b8e4a92a67c36314fd435e30e90d6a99717ec8ea54a18c3a532aa46c69f0c4e435aa42c1731fed4f0e3648352a69f11dc563532589161234aab85e6a4db29042938a5ea47f17e45ca502da05a459291bc0f1026649b28ddc35723e944261ac91aca1cb055c0db50dd8c3e166a841c5f1299d40ee30381d7246d3ede1f983b09e1f11343eb90549b9b056c08781ab033d360e059819e96e711e48dd40b1816206a2002c6db00092da6092848902192d8e3558b518ed620e225ec05122fa12f40864b2d8362011c8724b1185461912563c69506c20b1c345903a8f6b177c3364707858e19c438340058da60014548433387360cca22bc14327850cce22b8416800b001458886d329d60ccc1af88a711460d8450787b514d219c42f686a9106627dc1608b21158d1ed62868515269243d4a7085df0f692c86338869515fd2c46199850d29d619c42f680050d5220b481888330da61a544fb82c124ba056c9a48a6908ee54fc7fd8a8d0d164b6c5074aff88ee54fa576c5c70cae0cd23cbc4070a0d1c161948705014d1c1e23b9572866753ac36987070ce217b400286a9105a1a543cb8a751472434c1fe95210666521c563d2db15191e5e3698a7529d619c42f680050d5220b481886d313ee0b0419a85c90ce217b4354882d21a6400a383d4eb0da6001433885ed0d5220cc3b388390dda283c1b082c7106a1a5453a89f7147211e418f929b243e0df40e48a8d0e0e1e5a55fc62f1f6d2ae694d837d03920a8c13d4aad89b24a4a3dac6a1059a07dc41e8313090a4dba002c0050da628921a7c3e70f6900161a7800483f307e4a7344619e8e3cd21a7c35f08c243740b9850d0aa2145c49f823d06a60d3c16882d329fe176c206840b29fa013c017493f807200ec0d044618da6118451c47b581a21ed405344618da61184a7585ed0ce21aa4419882d21a624fc92d94eb0da619c42f686a9105a434c0ad952114e924fe3b3835f0ce21a5453a823d08f254840ad8353141e27744fb82bd243e4a6c54681c9039e1e5ea898a8688c30d7ca7585ed0ce2401c0ad8a750d5220b48699521147100163698461000a53ac2a685430bda19c43cb8b690a2a145c5a48b6316a2184422783fb2aea1aa41b9883505ca1ecc21383b3076e52123cbc6710d5220b4869905516911186a7586d3157e24fc23085ed0ce205cc35488390dda496c3cb49538cfa1a4a3cbd51b06fa1e5c57347758cc21a4a230c93f157e00142a8854329d617b436986710d2a14d45c984790d4e1aa43c5881108c220d4419882d0eb61ef4869955d22ca400c2e485c10b8a100c3ba851b12a62ab41538251213a523406680a707ce1ed2556ca9f15722a6c345923e92a70dfc1c08ed1054e4d3c18f8a9e8eeb17b45568953054e43343ba8380958b0f9c37a493f957e00142a885430da62b1411b835502e6209497281a5236e1034205803905a624fc0174ac5957e00142a885430da62e4c1aa94eb0ce217b4354882d21a620cc3b3923302b623dc8db81a3163a2b9c15e810f2ae12afe00294eb0bda1b4c33886a9106a20b43f990d320aa2afc53a85172a3643645254abfa9d61b4c55f82cb0ce217b4354882d21a6415456291b6957f0014a7586710bda1aa441690d320aa15342a8854329d61b4c1aa8abf02e646dc0d182d30076046c03294c8957f0d5433885ed0d5220e43768ac71f3a0df43178fa8800b1b4c0028a248f73)) (q (ReplayFast.packedGroup 6 0x1d9c2be86310c660e541f0844b05460aac13d90690b2a164c0f383b305360fdc06c807ea0d3194c34382df027e41a2b4ec571000a2f0aa8cc2c105b94eb636e81d7152215c42b993ad17d22fac582950d15854eb6548951900ee1b740eb93ad01d65a744ee53ad83ae15c42b98575075a59dc9d6969715514eb62b893ad150d5a5e2b8857317462e7ca868ae6aa332a4468f86dd03ae0cac15d95192d2e3392b4fcc4b092e3362b4ec2a719ae1adc670527f88b22b0a3a3c3290e8e49fa68fca912d32197c34986d72d2e347ab4dc16d21d15a5e2b88573150e169454653d38ae22a1a118c5710ae608c268fd69719ee32ecb4d8d1f1942055c8828c4319ca0324021820d0bae178414e829b062206dc63b807701d2038409b83ab1a86309469593d504964f4a68fccf72d2e32ec10682e50cd205049c983771a3e0a1c18b8cd1037207ac3a58771065241ac9cd569bad2a511c9c98ca0ad33197c34986dd0a925a046a8551f8b4a547ab4bc5710aee078c0eb865f0d261b742aa85491a995a5633488f0ad274f6464856918ae215dc131968f843a077a9e2d3c51a9d5a360e78ac88ddf08a4160837b06ee1bbc8b8568b800a2f1ab44c2c10cee08a40e7917122ce0b72b43ccb70af6349ab42c5710aea0eba89bcc95183231fc066813b226d4d76081935cad0712dc21f5681800a4e5ab3fc0050db959f61fa8470acf718748b950ad8bda42b22cbd0ed20fe165ab3cc6810fed59de57a8bc5156a2f1ca868bc2aceb18149635269a4d21aa2b39d5470cd9377e7f18ddf08463f62b38c4852cc959662039658acdf43b450f566d8fb21ba48ab864b232959ae034806509c5187e30f956eacd30fbc1fa843e96a32d4417056678d0a0d948a65665809a014426451a3a34602e2b31c2cd0cd959860b9850d2ab1488607d9220a8c70144a31500782e6401a3e0c6750f81597eab285db1dad565e0f395969c533e5471484971f45597641f90132cb70d8c99354b1857e19e418f94b0ab771a0cadd56598c4a1122b2bc3ed079d595616086732521517632686a8a0fb1a1c83e47b58d421ed428551e588ee1a0c32d41fb83f6167a7fdc47923c91abe068945c8caf1abc19d441f8caa192432786571ff5106620f85bb0831594e859913f24611de611483630ef2594c32692a0aca7422c3238778a6db0d9c9b651ef8bea47bab28c7df108a1f84880963c84830b441208352ab733ff4869847f2b724262b27c24b181141f630a907cac9b1ad42c3564b812200ba93cc5f324f15536350954cac931964328864b2b5f0d8ca5dd2a32b5e52ec3545647940645944fe511f808e447aa5ec601297959162f9935eac83590487350f58a1a43d2b21c36323a947ee1cf90b3239e47eab20d13f2165532e1b294caac1f094c067824e84a3583c29e80d3019a0942b07c0d701a209428eed0d323b91fde8b2846f2c1d19761cf85f50c02197c32e94a1056608cc1fc92d904fa072405087f724612ca696d8b28ac7f0d943f547c5899a1f12b1ec363251d58ee84086c2ac7317cc3585271899a49c2124c5c904914a3e36186c10b864a3ab1ac4772c691c1606681ad0e0958de23c839f093d3e167c28f04ac6b133424d52a78d2e185c1fd92a68ee70ff423c85f5073e1a5c2b4961d20aa2dcc3ee87db22861eac2e587bd21ce107420b8613093e083c1f380d1027e16ca3a3c7470ee5425e2f5839f212e42ca3fcc5eb073e0ff482a84590ff158ce34191daac63183c361555588a21ac44179022a12f425caaa562fab0a1ac2b16d0e7227e1aa2b15c5a52ba94d7e23c935eac531494b1354cd8d0a5332b13c4070a1558962f686b0ac47548483890b2ac43012402385969623112c588515fa2be1c4a8a4c5172291587e1b1908b210248f2b07c6170d794e8e1ff960e8493092420e45b3a74616cab0ed055267648c2b0dc625087d58661f783ceac2f101c2928502ac2b17e43288647231e455ab09c7e70fca1f647fe91570ca21b02b08c09702e9583e30b91c0ac1b183c8e0560b889a408ab04c401080657f2b03c4510bda14e441786a8ac0b08ecaa25603857e19e440d52ed8a5a10fa88fc203223d1c8e391874f25d9046609f80f30231580607182baa90b576c2879484abff046c0cf55fd80261cc40b055ada022073cad68832a3fb08f48fe55fb88fe4502afcc57f227e45aaafbc3e107ca524aafac1c9210d44de89b93e2abe71fcc3bf55f181e21bdaabbd57722a557be1fe85caabdb11fc56355eba10e085c2ce52f9a0261ba487b85bd0d5149b610192f8a1af1a8c86b451d8a3a49b2aa2c6a12a894c4e1ec9312a46319d491845978d02165a556c5151559439e33a90e6973b17b45ce52418bee4902af4c1c1270d576e287835902e60d4433195db104940060289000a60b082498253c787f64f1a8aac5f72482073c8aa55e782761bdaaf2c5f52bc1297652e8b2114dd578e1fa846a8b7311e491386a90b7216ec40e87db2005576603d95d8a78f18449e35479a8f2406c8ba55e1873e5772aefc8350f565772377c6ef06695776226948eabb7174c35c55d980e611b2aebc61108a218c2aeac60d0c61574e04592b2a0b71a7c33684c920b60534ae8d315024d573e1ca919ea4d704cc078926aa1b317bc86c51c7a38e1aaaae6c2b32945572e30d8442ab93114431a55c788b2) (q (ReplayFast.packedGroup 6 0x4efc16482a4892333fc6558cc307c615eca0695c30b690b2611886d50d22046431582b90ae215cc67f83e317fe32ac684820f0af6124424a8bf3166a2fdc2da86ab0d121ffc419882d0e86487c16482bf03a931662bd8c47996a125c62342a58ae22f0c9f58cfe83bf306460f84971809046634881df1a2a086c66880470442339410f8cbb040234ac6a583e1006e15c4677906918b2125c5e18ab5039e0a941258119184a061464250698336353a677c2311a9634ac2f085cf0442087c13d8cef032e3162677c24504363344023822119ca080403a83e1006e18ac09f92fb0db6034c81f8ca083bf34ac6a582310c560ae42b9857703fe33444df81df048a0cbc02383e1006e0c7415c85710ae604c40aa81510296328462c8c77092e2f0c5e28b25179207a4179956b22b9077e15c91c30aee15c40ef8cbb1a9634ac62c849717862ad40e78af4937f1b54118d3bf0b9e197c83489bf273e4e5cb4086910dba075c35c8231054e33bc67f8571031e32ac66b8c910af64e949ed8be8a73f34544dfc9bf0d6e06240cd86dd0d2214d4b408d2b1a9632149e48c58937f26fc36e96811a9d26fe6a786910ae2075c2b9967720d208c4153939f2d2e26fc67093a58442540a9cfc801032e3292899d3ab188941a62b8968b0dba075c8348c87197541a62b88bf52d0e5a2c36e93970ae22fd435b8ba5073e33fa829d3b9194133be6848cff092e313a652d69f19bd321e5fa968d16192e262f086692d351fbe21985308b2b49043f7932685730ae436a8594937f308469e84151a4d231e2b885772d1d0b8e6598c0b082a32ba15ccb8905c60cb419588c7057216542eb85710b9e329462c8d15137e1914a4f86911a56321c6a54ca5918e0ae46524b89918e0ae45c48ca58332353a5c4cb89118e0b8c2ca857106560cb4a4f8ba9137e414a5d4c5d70b9e19125c4c8c7014200e417182b90b2a175c2b885cf18b234ac82989bf0c8a1a4436d80e51a96125c5e18969178217cc8b58eab106a11943d58b8920562ea24dfc269030a26fa643c497179126ae60a8cff082a3412463c59505c6231c9df85e10b9e41a415c835d1a29231e2ca866906d6496c83789ab2922454446349ab8cd20dac837925b05c615c49289491277e23d44d581cf196d24ee6048c8b0496321a465c8cb118e5242171ccef12765a4c171819d271d26fe92d835c85c70b8c677893b137e17842e7827b13ba32f44b28ca518960b644fb49bfad26066c9c7496586f6593c643493b857234542ca82b306ba344415c857124b652444df88f5135624ec33985f32c5a2592677c59519de0acc829835d02f6496a677ccef20a70ae468a4d1f8166069a677c2e30bc219a42e78cef032205ec13d835306b933be2f085cf032209ec1b5835c99a7338465b824b184132f66698ca7049630425f5c57117d6347c6554beb8ae240444168cab2062073c9938b7085c70b8c2ca85d70b9e4a7c32242e3a7ea0b8c3dcc56126450b8e2ca82b91942190c9c942b98b2a15cc32f8a9305c61a4c26586db27a60ae422587b9197a33bc5f5916b106e1bac29f4cef8b2a197c34986db197a0fd489986690ae215dc0ef905300ea33ba899c3f50cd215c42bb81e120ca4e94677c079062e32b40db939e997b197c34983f50b2a190c334857120ca0c5c6568573151a26664cc837b19b6164465e4999997e164467747b98b2a197c17182b90db61a4c99187b892a307cc11147b98b2a197c17182b90c864f4c349934b27224ee41bd85b3994a15ec66c42b9a7a6165432f82e30db61a4c68885d70b9e1914955814d0f7232b415c934b0b650ae62b88577007a087415c81de8b67175c2e785950c8a344431585df0b66086415982b72d2a01fca5388f51332231c4a881cf1276113465945b3a7224f5417291050b6532b62b98575096e0f3a3dcc2e30cbe1a4c2eb85cf0b2a1914955814d27a61b6c31582e500ee01f41ea83f307de1ee414381b7253e4e442d9c21527ae4ee40a08ca3008e32b46598cb101aa16442d94cad8af606e46918d2101aa5052651cca30af633123dcc5d70b9e165432285710aee0acc0ef9391195a15ec6938d170f7233fa656ccab195a32dc3dcc19506ee4ee21c1d49106a50b8e2e783830d224efc54993d30cde17cc18e85e122d620d441991430ece1ee401c88f504f6231c4b281cf196a160424b82e28f730e0c3dc85d70bc244ca3dcc7b90b9e16542eb83830db64f4c322844b063a2a4c755846701be59eca4793ae8f734f4c549916b106a1eac2ca85d70b9e0e0c32284650db62a4c9e985f30896523c5d88b990f722f02a47ca39149620d43d585f32bc2296a9d7c8330ece20d43d585f3160a2db45d88b9905824e14a47515da2ba45aa1c1d3bf0b2a2a4c36d86910c860acc151831d27a645ac33488390dda5a74582837d07060d7c9d7569d90721bb433785f30cd20df41c1835f2d3a2b0c9d7d3db275e48941ae569d90661d9c41a9143039e32d4659858105ba0b8c29b82c522755a6ea488350a55719a418a828725554ee69dc8c86a75b4f6c6485069856609ea68fcbf7039e2b2a4b1c5770aea5a6a2cacd1f065a4efc19593ad0a6a0c74548969d0d221b5c00285eb0bae17842b885cf0ae64e5c5e4967712ca25a457a8967178a258c65d8d4b0cde4b7c30681cd106a20cc8a187fb0fe6) (ReplayFast.packedGroup 6 0x32541108155065d2dc605e8c6b0e4203c433486650ae6197c5b88d25276a460c5bbd4191a412dc605e8c6b0e42056440f84a31a52151c2714b6398d615cc2ba83d51a560f7469083cf166b128c40f40bd817a2cd466c4b3d8e162a7e0629450817b052c5888cc5008e00cc2eb85e10ae615d41518205053604b40938023167a2a7c03b80bd01b6037c1e68c951a46348409d93c0953f2c440a585e10bae0a8c14d812d024e008c59e8cc5040a011c0198b63192a04ec54f86f096c7052c58885e10bae0a8c14d8127004603040968b3d198a08140238033036e146c5b18d25221a04fc21886f107ca348a5b1c51b0bae177c2b09682967b030c06b80d30182348c64a8433086206dc2b0910c967318bc6954b358442052c1978b11998a2c44598c2091a552c46172874d277e51946574aa186120b949f98c6a918f011c10486f08ee3011c0228cc5061231aa250c4a1026205040a28c951a4a158c88244a189421dc45508207008e15c42bb8b0b118e49f41228c1900621bc437291290e9607ac00580a49617011c65793d7037246ca3b8c77105ca0bc49108c6a9543081c54f8c6b05e22a7c635805f00b60f5469593d517f60f7407586430abe34842388421086230dc05d87230e191dc618e929f0ee20bc46358c51195e06e432f813d279e081c02384a1153e1b943a581ed1a5616446908aa115a30fbc3494aa18ae615d41e784bf1a512a7e6958a9b87aa2fec1ee8999995a34823b8cc51027a081c65781b905b207ac3a587710651228e38c93d521c51286103805b00ae228c65781b91332336454d8a9f192a1d2c25081eb18d60b941758b0b0292345c07d8103220a314463f8535025a128c12a871d0faa1354692828b0ac230dc0658d22953f2a7c61b80c5019630646918aa115a12c2e17282f1241231aa568ca9b192a030c2b286431fde06da550c26919fd2a7e54d8c950ee2228c6578057040e0a2c68b82eb065233fc16c818d18a12a6e1bb80c727de345a451c8a319b2266606980cf121b3254485cc191197064467f48a3ad2233fa2dac13b022916ce4638245014914fe1bd8cd88943081c17881ea8933175c2f082a1135a0a7224ac0c701a630ba248d3fb19d10ae663180fb1895046629f84a109220d7c08c82b90ae215cc2bb88cb114607fc4d6807d00ea01e42da86db036e5a4c2d9849513ee2a1c54d8498914712441af85d70bc20a8448584a1023219a42d988a313ee0d4c18f935d18ca0bcc65f490b8bae178488c48cb8bae17842b9903d253e0a622d9c361144914fe4fb857703ae15c40f1853f0b6612662f0866909220d7c1a984a102324f4c24c88ca8b67128408c857116e21264550453f89220d84250c2b9141d125667b837519c9124615c8573092a2ce42b88b351616169459d86db0daa2cc425082b9092a242c4868b890572125459e8571166a17cc33786a910721bb441b86eb0232197c2b98b390d26132c2d28b3b0b4e14fc9a593d9056626b44638a9f17d61242250c2b9092a15cc59c8571166a2c2c2d28b3b0daa2cf436d8b310232197c34984cb121624342eb86670cd219942e7857522d620dc41c86eb0dda14fc25081ab207a5a444cc938f0c8a0fbc1e68cad033606740c484312301128615c849515a215cc59c8571166a2c2c2d28b3b0232197c34984cb0db62cc436a8b3d22d620dc37588390dda14fc0d584a10c860fd49c78a9b2696067454f939112ca16ca250c2b9092a15cc59c8571166a169459d81190cbe1a4c265916b10661ef441a91430bae173c32282a322ba2c742508b248a7f175c2e7853f16220e02585c2b9092a15c459a8b0b167a075c54f8b631976073c5684b6383ae15c42bb81e296170ae424a8571166a34548b58835228615fc0e49069057204649cd8ad095b3346464949ad8ae615dc10c81fe8b6b0464b4c449593ee16d424a81190ae215dc4d68ad917ee2ddc1aa81e309322b2a56ccad902320c7c67b4ad98232197c34982bf063e4f4c8b588330ece4e149a58cec953717842b885cf0aea09ec0ce83ad2d0d26b6198831f02320ae41b98cea91eb08a494845b5823216d46758495057246fa2dac4950ae616d418f8b0a8b6b075c2b8831f06b216d224ac49519f516d656c8a9b1612454c36a877f161a1fcc9a24495823233a424a85b511ea458c5c448f5823233a424a88f5171116d615c8372892b01340278494899f0dcc1504499863e073c653449598d20bc466142a5854a34b2118c231192d0a966a18591199108c6644859119410466b4293bf04620c7415c8571092a2cd408c810f16120afc36a8bf70ce62d8c16f41198d220ae42b88495166a15cc5f989ad137e452c9eb82a5023208c43158bc3000a2fa45fd8bff099e300462a84990926351c35b8bf7247a16d441987ff243e1d0c15f8bc4899f125c2678c57250606bc0ca8c4497ff2fec6288d25027e349c94181af032a32525fdc3e307d234925e2cbc5188e5034665849718912f16657940d198912565ff8119057226fc6518495059216442b98231178a19d459c83dd008e452c9eb82a5063a2c2c36a8691057e2fec62c8c512d0e56b40ce8189032a44da5ffc119054a066cb4349bf8ae615dc9b9449584621b6c33382b9054a04644df85df092a55cc97a85730aea0f3c29083cc892b144cb4342c99a4215ec65842a58232))))) (q (q (q (ReplayFast.packedGroup 6 0x207a15cc99f019a30544cf80cd0572031c6018289181a4f446128c191836164400f9691181615ec2b885731501267e06a899f05722d8c5bb8d04933f15dc15c857124fa031c00f865f178a310c615857b185e267c5998c27137e1a4a613cc3d1872199c2b88c47184d2cce0638bc5133e30bc61c801f0572310c2bb857124fa30ac2bd805b00b230b42c893f50b621ffc3218743274a0914a56499f818e2f146178c39003e0ae462185770ae249f4615857b0072030c2b983f51882309c61b8c2d0b22267c88b92ab18620bc45994c41818e2f144158c4098a3016c02c87950b61311e26284a514c130de02789ad222e4aaa617c0c7178a30042178c40983310c46004bc5811e0ae45e290ea980315cc2ba9488978b0ae42bb857124fa10cc21882b90512007c2b88573199e32e46998d510af616445404727870a0ee224ac727023d0ae606980d50cce19a424a8bc519ba012c047803921360ae408e8ce1030e066408642b998320ae4670855914a10ae6631890d0cd2197c33393a90f6a012c01c808f21360ae4087801f072a329467085531801306663193a9121a19a432f86670f6a14d46708c01a52a075c28947138ae215dc16c8d050e2632ca5ffc3d921c52fee6a5820f19692fdea3686f097d72dc44df8c6c8def03cc37b4bc581a603346074b89828604d46384b718092011c6634b6381aa4ffa59ccd4b27ee34d2598c2f30516324a588c5e105392c2e09995f095a305240db49bf861226fa550c477093d007eb42801e8a67199c364852f0a6615242624a9b8d9214ba4ccc1492491243602681030941232e95b80a49147048439487d58faa1352381c6670a7f013402884c483a3190c979401f803e349a08ac5730aea595a00fc01f18a2066c67f40bda2524f8200fc01f017a2c2c676401f803e02f4676813d03a231ac07887031832228c08a890d0a7d228e05e8ced0ae215dc16c8caf19fe1c4e13781e28e07074463580f1008a007c69180bd19da04f401985710aee034429f811505b232bc94f81e319b234ac9ea87128a7f011405e8ced027a00cc45141d1817a33b4381871903a232bc12a8aa118fd12862bb85750072592a0e8c01f1a46128429f81d1186e02f494f8cd9008633b409e80330ae215dc0f18d2b0e2709149e641d1803e348c25087030e3214fc02680bd19da04f401985710aee1c4c66c81d1195e00f49ae8c7f20ca078c67f8cc51a56091413788c7183244a454d41d18e061c643898cd9003e348c250853f009a02f4676813d00660b6412a811518fe001c007935d0de200e43a18c1904960742389c04d017a33b409e929f195e0b6412a811518fe03bc9ae806d2d2a049a250c0bd19da035c0658cd9186e12843894703803e2434381471385123312381c01f1a4614fc05e8ced027a00cc32f90e3009234845688033003e348c29f80bd19da04f48718043186e012469085730aea0f3421d8d288a7f0f541f283d91332349200fc0bd19da1c0c64a853f0e06325405e8ced0e26007c61b471386ee0a2c68b401f8e0632545888c7f01e602f4676813d003e04543898709018e5002381c0bd19da03a438184a1198a26b495581490aca06da381cb31195e2c4463f80f3017a33b409e801f022a1c643818cd9119630641258a9a96632c4463f80f3017a33b409e801f022a1c6438185710aee4a7c0f18cd9048a2a6c60c826f19fd2a6e04280cf0149007e5888c7f017a33b4585813d021e00cc33386690cca15c42b985770aea197c16c8caf19fe00f494f81e1003e078c832826f19b201f46958245198a3064067804727c21c0437a92e1153634849dd918096232c445c48c94962302f4676837706f6345c66c828709423312585c2151a552a865b88cfe8ee3084c97045b384f60d7205eccff16e22c2c63f8771183216cc05e912927c609145888cd912170884075864305751dc663f877111964efc6578aa11662242a550c5b30ae615d41ea805b1a562a6c1ee8b631a421c941e6870f084210c49448c368ee3011c3b889bf1989242e2d98cff1216336432188009217325409d8c7f0066034c37a870d178a16cc9d48d288b6700cc5508cc5008e24342d98cd9040a242c64a813b1a462ce49ea86f50e1a4bec1228b1119fe30640c2929518fe2f16a008c36921716cc66c80bd121a44a44858b1127c231fc5c4c17d1a4d2c462b88577048a092c94e8cae8b6716cc585cb11192916ce5858c371712306404180bd15423314486804727aa348c8948033027616cc65791b104061bd439c870d017211340d84b89961630dc5508cc5121a011c9ea80330ae215dc93e8caf040633fc0c28c7f0116064464a813b28d516d607985b496172c2c67f8b7784d24a52585c0331542331448693bf195e080c9ea80471622325409d8cff1616091489b8b718312349a585ccaf04060374110828b0576345c58586d106ca0462588ccff032a349a486cd2301a203544864aa1a7aa348c55080d7019633641448c3695432a844df830918d604cc3b882e50066438c39293f2954315c42bb8aa10e4a1c3c5888cd9051230dca288c1924fa32bc598c20f1a552c462b8820b20ca32ba05ec721017a2a8655089be817b1c840198cc5008e2c4405e8c6b02662cc45b186f116e22e246914b71817a31ac0788b710e420fd41f68b771a492e2606b80d519b2) (ReplayFast.packedGroup 6 0x22ec19788ed0772308c47588aa91db26e448488eb8b4a0c7c7c048bb90ba162c43890ed1086450c88489b90b4a439c49a4889a2a21b5446148758b1621c442e8875039e222445d91450daa23ac4da90ed1086450c918893491d745140e7887110ba4044b29882d1ffa239e876892c9177162c43a8889039e21c433a856900da01bc19788bb11f221c4b2986d5121122ee438885d0d2e00ec01e803f11cd222643a858b039e222445d48e78d0a0c7c9088e0909263bfa45dc1cf10e219d442e88bb120a0d9494d87eb1ffa1d9245dc8711176497c4dc885d25b626c4876965d22122462471c23d06d6542245dc1cf10e219d442e8833105a1d9c7fe929b185d2226122887110ba1aec035803b007a00fc037862b054e0aec77b8ef51c0e125c77d8ef911071adc2aa86dc90eb09142c5806b00de21d44798883057623b415388d111da21c4035803f00e20e7c36b88e308e611647a5488390ea1b5447948758b1621c433a885d234e20b47fe887511da220cb1f88cc910721748a290ed11d521d64388675234e20b47fe88350fe621749a290c711d64b6c466458b807a00fc2c58aaf11cd162e2c58acd117621d444184d11349220e42e92df105a3ff486388888b1700f401f8aaf0b16269442e88831022404cb2d89171252300c4be4929910620443ec887108f2455c4944883959a24a42c58acd134a17f436a8882920359448ab488390ba268430782a70c6a116436b89888b1700f401f8883120219f462a858a9203220c808882d1ffa21744d094d3111322244804883a02220b47fe885d007e46144ce8901228a220a62ac6a5048a00f401f8aaf0c11311e307909c9887404489f900e8ee719d43b9497190ba20b47fe90ed25b6217445e897122a256744d8499d90ba0d942fd90110ce620cc85c876f133a599c0f39168961701145854c418c1e427461ed093218d30de45f9169117930c61b294be985f241496d90ed136130b630785ed23cd21d643a88ba985708cc303827a984724641dc88be9803125c7e44b8b808a468241ed25b059643440fe883c927f1944405489588b24d5a444d2db110743b44ce487b8ad244ba43ad151134121a62f686ac90c310548d8485d980221c443d88610da221a486a885c90d3189c5c586c910ba01ac037823d200e541a430c62710f61b44366888310ea308c43085230a4a21a2430cc230d960d7c49f867100da005c09386d100d600ec01e803f25261a4434694230b12215c44a886111120b1cabb85ed08b2594c1cf91c9252238b47b8822d03bd309e0c4901698471b3444e4875aa62559c292889d10d348f441b86eb10ea408c43484511129220e3698882983f19c49a7493f90ae1c1c43a487b8da2225436686d310f62274036806b036e17b4b17815b0a2624fa60dc6710bda4d7a60cc5ed2aa9303e76f8ee91c01300e11e95da980301b4035806f00e250da5e9c1411c392f161db907887730d5c1dc4b8b80d600545b1c52501812cce1fc903a91eb17ec47a48cb8106031446594509663453c920488da5b62232566c03d007e2abe33e85888f0b438c3c247cb873e403a2a2c783264d13461ad83b98466181c9f243a1809e0134335831a84ab013c02585e50bb60a82118c38500c21e9496283b883bf4c640a7d2b904a9048e0d081a304ea02ca051d0ed210258e202dc5f52671015e7e184231f75003e00782b900ae016c0ce8c9080b70ae464e4057801e064c0c88d0c801f0ae402b801f072a17842e781df019e15140a7854f022a003c66d8c8b18c6337c2528ce1031e06546258ca504fa03c41d080a3155d003e26881df018a0ae406187cb001e0b944d6903f18ba30a45988c88801f1f2c26881df018a0ae4061800f051240fc614400f8f96053c2a2854f022a134415c805700b60164061801f159a40fc64d8c890462325c1c284a5077a048c3d1800f28252b363e584d10572030c81f8c5c8f9715149fa454f8cce153c262414f8a8a13440ef80cf018a034415c80c3003e32646378c3b19ba34e41448cc9207e33c495582f1036e053c629929f092e32cc16c8acc8a8b15140ef80d1057232640ab84d11789151606184d121ca15122adc01f072a15ec651939105e2317a2a2c3f509a2077c06780c50572030c6148c8b0a8a10cc32184708a8b0ae464f44d183be0ae426885450ac2154c64e454581a20ae42b18c9889a3077c06882b90cce134426284c30a3630042a88c9889a3077c15c8b330a8a1f2c2688c5d0ab631ca3e5cc9b0ab6351a268c535019e031415c805700b6007c2b885730aca30a46458c9705120e142528231077a2e2c5e9879d073e1f2c268454583be034415c8c991a7a15146a04b3383be031406885730aea04541e98c3b087635022a7c3ed2769077e15c8c091666153c60d85730aea308c0ef811518060f4a0efc01f072a153c60d8c232742077c6028b63180d300e21d8c1d0196300a5b1c4a301e2015c95d454f96c60ae46048c230a9e300c60c8c1d01ae303c1448c0d184e307c2a28c20984f3014603801f072a05540ab929f18224aac0ef8c0b05b24f7a60fc2b9178a302260ccc23057230242a78c0316c6016c2198c07180a03c400f83952866077c60f84a5257d153e61182b91812030c0658c1d0a9e06dc32f815502ae1a4a5e2c0c3036d2d8e15c8c091667063c610499fa8aa)) (q (ReplayFast.packedGroup 6 0x54ac64cd9802a4c9225ec0150979334600a94e0878f00541e34ccf802a45e2663c01529b1331600a94de99870054a644cbf802a448a65cc015222d32d600a900084870054121416d802a05b2658c01526c532be00a90a4995b00549a84ca7802a48a2652c0152501327e00a9252992f00548be4c95802a45fa649c0151fe9322600a918098ff00548bd4c71802a3aaa637c015224d205600a881498d700547fb4c5f802a407262cc015214d315600a90ba9887005484d4831802a20c261bc015208d00be00a802e80ff005403f4c2f9af63d5420a8f4c903715a433b82bf103530ae2de85c32c761aa2611c48b090a0f4a5ffd63b2b552fde0df826503b92f2600a83f5220516e634a85b8922f012448b4bc38d323fea5b4c66b29f52cc601a911e964b19d4b2242498b7a0922581c6bb00092b3633995ac955f19c49af46f7889e1bda4dcc6a323f926d61148b30936319cca8c49a58aee598a4d0c6752c6d26762fa951c8e4f0f5c393488d8812223241ec36b1079080e10194649313148c9494487890e569a4bec5252cb125c61678b6892cf148cb38494987ba4c122dfc6710b7d24d634c9226926319dc9de492d8ba62c0a494c5f1268118b634c862c923b557c7a3491986ca53922f1c5df0bc5245e06a8bfe9163105445848f38dd2404c16092dd0b7a0cd2476c3710c4e48e245fc6832b5d041e18d8313020e53a21c1c0150bc20e0a453c04b00a222fc22088a70a5a01440258407294d229e453804b00a222fc47984212036221c432887f11da2284b0a891691db128c0328063003a006c025804d0d4a1ae447681b708b239ec6e98ee3252e3a741ac8174922f423c87686bd1122182cab748f991f20682484c67b21211ae633d86b8920b46144de48f980c6006c1ad80b291e717342e9844291db2284473c6d5113122fe45f8887004201a4436888b10ca0eb42268873073e3f02461c661098922fe4368865110e239c46188bf0a62214c33991cb099623aa473c8e7114123ae028804d090a1312473c02100d20ea48cf48d1894a3f52461c52f1185233673c84231cf9230e43688bf80a2012c6ef48bda0aa4cec87341df8372077a21ec43d0872179a45dc4b5242522de34793148f43036c81f44bb829612ec18195d08dcf011c37381ec8e1f00c45fb400d8e1e1e8400648b58062034437947b18062031437245938b261ec421341d187ea0742458c0cd289522be1ef83e71f7922b630887b3089e476237bc3fb0c22109a2cacbc3058216545e181cf0bee091437b88ad0ed21d6ca6886d5178d22b65e1867725362c9496d86d52ced1bde5e185f71792259c96e82290582073c33b85f7106a20cc41691430eb61d9c818900f049e583ca8c82e106760f8c108813d0ded165633b8229166245541ba85949157052c19748a9806a498244ec1390241223611f80bf013d222622c844f169521d62dd86ac90e30cfc081831a90bb08f414c48578c46167410b95128c6717fc9634619802a013489e458b85da4fca268c671231e5412249c8350d590ee616c8ea480e319dc91a405780ae373a037d12d036101b634191e680d718642cd403f857e21ea01ed0812b5500ee1cf8c428073210c3f995c4802f0d941538fff218d0056438885d0d2e162c2b4867510ea005c01d803d1152230c00a88ab0d0a0d9415f850f116a11e4a7894b1107e079c86390b5186d005643a803d115221c42c5867510ba01ac00a806f00720aec45f806d115a0d8c160963123ca20fc4589013066a089401f88bd0c4607f486880c1053500fe43a803d007222fc42e806d115a0d8cb18883f0b1600ec461801710e219d42b48681007d01b601e887500764424461403990ea00ec01e88c3002e21c42c586750ad2217401c9145107e22f4340803f24a222b201fc8a9058253c428788b4807b00ec268889c807721d4438858b0cea21742f9916b106620b43b78ffd007600f401f90c710ad00fe42e89050d0a0d94915403d905a3ff442e90ed111900ee42e862b22a222a401c88ab06ca599c93c81e7186d00e68a8807110b9005e43a88710b162174036803b007e01bc00b803d22a200e4454839f2ca642cc717882d05b23ff47b9832f00e3451487688bc807b162c43a8017007a217403888a9117e169496f88bd105a4b6c7fe90c7115501c62c5801710ea01c400b86a50b1621c442e86bb007e0e7c859882d0dba3ff481883b91f2a0d54b1e8918877321c400b90b3105a3ff401d803f0b160e7c717965310ea00f442e806d00de169484b90c707720cbc46682d91ee50ee601f92db12e23f2428d894880e300f442e88d11262169496f892d105a4b6c7fe90c711f100f62f988710cea2174b2086a9105a3ff401c8931218e23e496d88e68073454445740198c1e18ca00bc875007a227433d869d0072188c2b988751112162c438806d00d6005c00c803f00de01c496d859b065e1a4c36b84e3095e43fc336847105aa0cc41dc8c23115622bc45b831f073e11647b8403990ea00e445e84d1136900e643a8039007b22a426888f2807322ec42e868110ea2224438858b0cea00ec01c89b9123a17ac2d283630582196ca75879b0afa124c71b403990ba184c43a858b10e200e401e90ed1086450c3f988eb0bd616948738633054630ac45748eb89a222fa45dc8751112162c036806f0662) (ReplayFast.packedGroup 6 0x413c86e4291a08a0a42229c45f08b6114c5bd46378c6e033406a8d788c6f35ac0688eb4818b18dc6d880c51ad5354e6ab8d531d753cce22c8451144d354e06880cb1aa53aee6b880c51b69355e06680d5018e355a6cccd991c1d384679983771e89379e75a8ebb1c820f9c5854dc1958a1c326ccc3771c2102de05b8d989aab050409a8de68c734a2c9438dc08c6f03340638d54836706cc0da807e8b6f18e42db86368c47188cab7515d827645728c1c0c91b693f5e1ec8fd6a3031a7ca20517f81da01fa26bc53709ad45f67f285371fd545ee12589d49b43010c6d0517984962bd28b3c5a513ad458e06480cf1aa5457609f81331c9137b609a81431bd9455606f9150a2a7040c0954f83a2524ba2097c4bf025d3cde7028b0b1c953c8630285849e372b143804b35808a00cc372871f166a138a2ecc62b0db9174634f85d90ba21a7432286dc9e33356409345838b060ec2774c2652a5936be02380431b5d3ac67588ee9042608147904ee99d623c641048f389d63081c10a82111e353ab67748ead042a3ac2774c209040e3b226b6c5e709fe54d2562c21515890efe2529419088e0efa64ac2cb192935a679b8f790c5e3e0a6b0c2d316d12f5623c8bd49ab312c4a1f47479ad235646b08d6d1ace04cc178820705b21d1a6d4c085010636a2008d13b092e00240088ee8a0870f7c1cf9042a2a30fc42394dcb818e372a8a7c2290bf6517419a513f8bde1eacae78416a27b19cc8605137846644be2b886050bcd228e07a83e5114544b609f8143028a37da893c5df0bae110a388c423285a1c441dd4001808a0a7c05c80010dc9448e07283f108d5115e29b8456a23f4c549b25117894a03c495f487182ae138a094d1ad24b60b2c11e83710c4e0c4c18d8299054221c40a580dd0252466a886c695243122fe1608673117d387699a862f1c39440e266902f2b3942ee31492ec8feb0afc3fa5091804a4242853c1c303fd42968c19047079d2c9e34286810d062c9a555c4591555135e1f284d6a137037403f4d5fa136357c06a8d58a13703440668dfca123008c16a507f8fca14ea83cc2bf0d0a54ca813c675204e54825aed02f2c612d1e0e081e2961319d433c8b0895af2b5c1b38ace9557113c55547f580e21fd48074af58af6275255ac889168e2daa444c8891686114459f459595ea2ad42ca8b5ca0d317542e691189ae700dc01a80311ae53afe34282f89d53154caf14dfb9d7e3aa416c8dfaa08f00ac01682d4a07b15ec1f192828b7716ec32584e6a03b19cca664e239e0a3d8c16c8e22a0030b0419a4fff8a7a20bc3564ffba9024db27fcc1e70b453fde039832e9feb2b2493f8aa89f870e7c8cc92308823183c11482a706c61afc6bd92a9101e10427dec3650d0a0b1c48c92a3105a1ab241ec679058247921b5c623047a0dac0fe925b107a53f404b82a09f7701ec9064f738bde1164aea4f718bf24cbc8bb403d807a567243dc2c110f53d361b1908b202a49727a3c23528f90eb61c583ac82031424080811a9e87036ca044eff8bde1fcc20885ca914704e44514efb86a24b9433482d319d53bd628791fe825351240944ee9a89a105497b4edf81ea058a67bc17319ed3aae02781bf19893a962b8867d0cd92f568eb87ea969f496c3408b4f02e629bc52a8a33176754dc3f54b4f8d061a04165835f20de2d3c33d8a6306b2327a5a7c68124b646b45a7835513ad2d3e3408a8b0c8e469c41690d302b605cc537923314a92cde3f586c10d861f7c9234723806604ec06986e4892b0814391870d016e0024005849496531a143f587df0d2e11e427385c10b8a422cb01883e8fd7211436088450d862114b188b4f0fd61a145058845216a58c45a787eb1512185c3418ea488630fb421894948fd721143618b290daa211430b86c10fd61a0c7554b2996521b5442290b50fd62cda594c845219e2ca436a8845216a45145d94b299dbe0b9436a884517aa493c5944bd59dbe1b544228bd50d813b7e36a8845216a45bc5454eab965245bc8a28b1e9d4b29948688a469c5f0d642894d7b8452183c153957529e934ce9bb828f1f6e1302695c3fd26c24652693c093016524be7b086b71e851bbe33b81cf0dde5a24a8c83792aa61d92490c5ff0c89244e34c95ee90df19cc6bd44939c5e21bc48984930db624ba489c493122524560188035054e0932489c9210ce234ac8e795aa91bf57642b348db86c6422c41f90130dd21aac3268ff890df21bc71789150ce200dc01988db247a20cc3de955d1542244cb24800491b719c401b803311b62a843de8ea491b7237cab188da922b19c475280350066349a489c9151226143426c954b289e34ca752c833247939e641986a89b0f19c46954d33806e34cc7ca44938bf2124c6c34e2f8dae226a716c36529fd3876414907f230d382690394a69b9f4174a884d87806200dc92b4d7b806a00ccacd4d4b8c0e1ae2699c031006e00cc6c381971c5d34ae23c955c9a530b848b382529a4f1ef43b3955d0cb20b82691c5f322d644fc69144938f56124a692c67108f255743df87ab006200dc2fc92569a4700d401b866f0b0134861789236802b00549ae4d19802a52424b1c01512c5345e00a946299ff0054b394cf7802a53b2677c015240133b600a948499d700549164ce5802a549266fc0152a8d337600a94dc99b7))) (q (q (ReplayFast.packedGroup 6 0x22be5ce862b156a3b9c5be83370cee40c48e487892af22c7a1dcd0370c5659f40bd868d0d221a7c0c482111d6e0ee41f7909a877335741dc4747a9b63a12207c27104ba3d3c280953483ff05348a940098172060434686cd0d2240dc31586c90d8a07fcb3e800883ff08cc34f92d10a4a07fc91c826b06aa35b20ffc3552c21002634f83891e4208cc81b817b285e35549778245233648e4150826304d6026c2f38d8509fe103c8258513005a39bc0ff82e5016e22bc5be8009008a3942229c52503bd02e631380b908a61b2481b819104d218aca118691033a1d0675b8d671ebd11867aa837b1eed114e05c82610d3e09d42f382690d960a7421c92ae84b3118448e83791ed9077e289811f9d4e3ada05cc627206e18aca11868d08a61b2c73891cf1e421b3434882450d3e373c08f8d570342144c05c826b04b2179c143828b2a8a102ca1e87471ae61d044658dc71b2e36ec6d581df1b7935ce7738b7d1ae616b40e695f91d5935ce6aa8d5d1ae51d1e6a98d551aba1d1c6d78da9273902e636686cb1aae068428986911e421a3412290a5042255cc24580b926ea59a4b0d8d91852650c26b3c37b1ad102e66ae943d01720ee61dc8f5706f63de21dccd551ae502e631b8dfd1b223b946aa8e411dce2df402283b91ace410c05c4d57a06e439208fcf2125de40dc34f825d1e9e355c27a811e9afb0a1c145953d1c311d063a08d7c9aaf3d3ca2980292a01114e36491cf0d9a1a3434f84530336144c0ca835509de1494278866d282e355c6bac26b21f9355e977869f1e421a347a78d57238a43741e592db1e05355e348868d042240dc31594230c6e3554977824507a208cc14c829d214e030417280811aae37ea108cd7504223bcc1078f389aaf35746b98e751aba36647608d571ed6379a760d0e30dea1c9438093f3014a358a6b9cd731e6622126fdcec11d923b9c6fd8375077135ce799891688a740dc346869f1b9e047e87281a0816f36344658dd2801335cc2298b7d21c61bd472887250e1a4fcc08f8009016d2dee8e28b7a9d4f24747538f769d6f3adc77151cf8d3e0e228dfc5a90b562a021c4c3f31f6e0ea4b3a838904b946ce03a8f4e9bf337e47738ecca343468433485d70f6a0cfc36551a18d3e19b46b783432a1e1b2a1e7c5750bbe0f3a8ccc6252636586a893d3a1224d395e72b8ecca3073ad476651819412169450351598432429a7b1c5cf0bc209fa798ceb51dc52ebe12d826d0bcd2df65be8baf16fa113c5ca4f1d8ba6485a6fbc5cd2b2536168e28d849aab35546fb43d187de0f4212ec25d241539c60a691809b0b1a7ca9e90dd1b0a166272fc36d24c52cbe86e8e7109664bf258fcb2f08a22c7a72dcf311cb509ce72f8f6305e63c7212fc27304bd42962e9956ca1370f2c1c78f029f273c1c7d0857b1f253ee675a8ec09ed70f8c1ee8fb89c1f04ec7074eb59d6a3d92707c1411c1d3a9e7b584609c3704ec0a08e1a9c233b047538e109ed718bc6f34ea786f60de47b54247848e232a6fccea71bf13ace7b28e2505b23c1a6fac2d91eed36ce0d08269034536666d98d98877337d41dc8eb2a0834a7c10e826323a219b2810c02521353dbe30190209abb00cc01b80311ab93d3ea2992cd1e9d2c461808b110cd93c0610d8301214d18de31b8f009e4f3f4c1eb8fc49d6b0ddc7c44da1809236826fbceb51bc604dc6fb4e5985ca4df472c4f179e6628ba54ecaab15393bf6af9833a9ceb01240228e749dcf18ac57484512b65379e1bc837b1edd36467808ee71bce37f21e7c3cf2c3535d61088efc8e83358c6ba87411b2118de06986369e0318dc06b80cf1ae1356e01980350062356a742c0272a5d39c6a9e904103860c2c16a4e1988820fbc70c493ba0a624ec4ea48af87b222ba737cf01041a085478b49b593be28244fc89c5140e16944da4e599cb23dac73782f11e4d39667388e6105d63962738c2ed05e63c7a728ce711d0a15ec728509b805205d27c1c1350282398279bc10d18853c0e2ba91589dc31a7ca9e90a49dbb0a9c4e94e419c8218bc7254eb79d6e18bc7764e57a3323d926f3cde7213538663128445088210141e7491781aa06c439c873b0dea245c4574e05808a395a31cc0d30c71372e06a8dca9bfb38146fe470b8e1618e26d9c37b06f238626aac13b1aa935be34f833d0cd91c2e06b91828423084c10582111d623c0a05cc62b1ade3b843178edd284611a406f84211b66020c05c8f830e15355e79b8d569dfb3ac477e4b47968e078c7a7c5770cd93ac6100937b1d613cde1ef83e71e9d3bf610682151df93886518845914ed38166fa862f1c09379e2258f370c5e379a707ce0f0c5e3882764ceb30c5e3b228ccc37b1e7936161c683ca9aef42440ba4741828236146b28d77295a03d417893010e81463e1ee8b349a430b6469047b18f621c24a21509b9dce2c2c7234e578092011c72b4f019e02083c7c04d9d808a367275ec04f043201fa6b3d2651acd3a9e75e82d91d4d413e134960106ba189c10c823d06de0a82568c0db15a1411607994289eb71164228891e9e9714dc7ad4f45847608cc0ee4d9d80863672777c20f04123bba75dc6252a692f4e8968bd29d5b3ccc53e4daf9dce36bc75686f09d6b04f409d81331c8536c609a92e29af3012c84d4d6b8186354c025807e9aaf3d641f18f4a96f7) (ReplayFast.packedGroup 6 0x4fc200cd08d2126006255fcfb1157e3d226b3cd671d3935ce2e685d505310abe15882af00fd031e06a80c71ba935b60b9852c9acf3a4c3178ea2868f0d1c1b94d6586c60d945874aab8276387a54ec62b156a2df477386ef153a506c7fa4aa78c562ad45be8ee70b4a53545558aa69aaf500454f8d6498db1024a3a4c3b84c24a520edd67503b609bc8bf4c17a63a18d231cc5eb0be22752135cfb704d6097498440c58c720312608c55308d105660ac84e2980f459c4ea4c0589fa53ca5bdcb9d1c2122be03a832e8713245ca2c83891e4d20ae1c5848e8b7319c42dc470b8cbe19a43338c888c73034c8b145998c721c2a229cf5508a603246e94549840e3c9228fc9d513a2274c4e487f91399114e2a48f54887310e414243d18cf6373a1e7cf111bea38c2171c5db01c6349a004c00902a620ac00483d108a6054c312869f0da61a3427182e32cd10026004855f0c560fd445784728013002428f83d10c4a1a7c31586cd16f615542cc807b0d1a1b2c86a838f012e54c4149953d079e4b440ba84071dc246625bdc0090a3e0f44312868d0d9643543a3838f052654f4b0c843f080e178a1c7d3750bc61112004c62b115e508c36986cd0a3e0f4431286cb0012166403d86250c56144c9ba84072c4e46641c78d9080130f44312851f001222bc87281a1252a56fc059451f87a2147c31588af08a60fd4239445387a2147c45790e5001218ac97782bb0d9a1a443648452915f1b4c81b482b87ea157c27145998aaa138cb3484070a250f4636983d08a9339ec7bb8f2b1ba604dc58f4091812202ca1e8c009206e18ac97782bb0d2259f46ab8c0500121b341ae90d50a9240dc87280090c564bbc15d86912cfa1b2470885491739096e279851283eb4374a9e81f5052603b468b41478cd2199c79b410d81f6051a004c10d0012091434f862b0da61a4481b92ef28460f440c5819904b64cac3638599255e3014a1d94b5050e2e747668f831b963f9479592e31e2116660a98d170d1a10fc171c5df1b9d096e08686d30d9a0f440cc9037031618aca11869100121a7c36485990a4a077c12d826d10560b8c21e482b8d1a449c6e74599801204341e886c90da6066481b818b0c56508c3488b9d1e610f46369862b206e508c3468691021a002434f83d126561b1c4158f211aae2dec0c385991afa1a7cb4992d1180e0a4c86a953d115d301e2228e1925b24194a9e4b7b80121b4c315903728460f449958d570b321b4c36686c716f6435434695310526068c28984072cd23b84b0d4b7ba6ea144c0d145998012043436986910c5640dca1183d10d1a4cac34f86c710563c846ab8c05296a2e747598f9313dd0f4631586d3206e508c366868d0d220434004869f0d921b141e891c521ba54f45bd88710b323ee40ef85251739166612d826d0b310f4634f966b180e061c0bc83d10a4a047c1368c1105c63aea608cd1902d64dc462a948c87a3061c048869f105659ac1e8852b09fe13f44b183930cda05b411a81c329f9301e81b8c070a4a144c87281a2980f1a7c4158f2125de355c60381a309de3d3c6fc8b9d1d69301e3158513023e3cc4a5a8b7d1f2a3ea42bd8f08915f1d1cac09619268d20ae7db826b25690436369810c881f2e7405b410d915e054c81b810d25de301c00486270d960a2c68b84e307ea20ac34682450d3e2e742078dce980f0024086903725de189c36588af02a6345c27183f510561a440db8c059cae2e767998f17089e2902457d0370c56508c4574b1f85e21252457c10d00124bbc31386cb0d9a1a3434f8d57033e06a428984f7163e3c84457937505162e72457cb1f001204343668d57033e06a428984f702e6056c977868d1e42189c365835f0d9a1a7c60295310546448433682bd115e3e7a602cf21173b3d3c13b4b1f80121b346ab819f0352144c27c86270d3e44dc7db482b8882586c1458f1c821b0024890810c85c7124464e410d821a09a6346869f1b9d04362a486cd206e00240868513021a13cc872819e821b43940d440098da618ac0049037021a508c134819d2789043636980090bae043436585730aea58640eb934b0bbe199c2b8865f0d3e18ac81b92ef2ae6324c7a7828b206659f42898d4f1a7a5a1c5be410d80124d2c33385710cbe091434f854925de1a44086818d033641ac7a7800f276631cc6668cb71a9e36c464e410d8a921a44977800903ae4d2c33385710cbe091434f810d10560534a178c931e9e44140d085130a4a22ecb4a801f0ae2103c7738b7d1e2e4e6c2bd82e2881f30744658c3a821b152434892ef0d9200249a585d70cce17842b8865f048a1a7c9d98f4f2232452c2b985752c3231b400785490d2240dc9a5862b28464f54086817b031235546668cb725c6353a086c5e10bae0a84007801f006e199c334810d1886020405f852b12c606546aa86f521c61c0439280a5180a305c608858b180d0ee60228da08713245c7b5945884d70fcca8b40b98092011472240098da602e40c2869f01724bbc34690370c560024313823321aa508c1c483b91e42103c58f826b2a8a54d258fc6270d964354a98868d214a59a4222961b05263b821dcc009017240dc8cd862b2cfa189c365835f0d1a1a7c968953120be4354119818102b64bbc366824507123c8420783b9054609ac2f395350a0213e433682bd016e)) (q (ReplayFast.packedGroup 6 0xe141eb83bc892b3154a0f4487984e144a208c095032a1042229c0f5276d1046208869f0d1a137422984b52a625742229c411012a1adc22985230a25114e04a86b708a61324242851288a7104404a86b708a606740c4932b0a2607d626e84db03ea209a229c0950d6e06242298461a02e144a229c0950c56304221bc8a52c42223a208c0950d6e1762207c69f079f053498a8f18871f183c5ff41078cd6041a076c50d01d90e0e09d8bd286330b2c6b0430f8286135a185c5ef08210a462f695d684d7449c6d44269827637b2118c4d92a95088e10f81dc83a3157c0e842118cd20e0a00ac04b00290796202848683bf19fcb2641db805212f20e1c6150b2505d6066870e824719cc934411f8d423362076c6a1198d03663518cb4815b2ec42278b98812f0f7411840958d2202540c6938f0c5602540c6809704d21b7204bc69d271e0f4204ac097030a178c2e8862b0d1a025404b819109b602b436e8eb701da512406c866b091212bc6d5919900964a5461d8c55052609bc0e340d9a8924f146b780d90992356482d40d9a78a51246b38191023e023c21b80d92a62048c148411f8842064475b8d511bce37046c940ed973a1182056c095012e178c05684af023e025c0c880ad0962355425784dd0bc6025434684db255e16648ff8dbd173a467c1088db51fda474c1538c06815b025404b85e301da12dc056811f8b0e1102056c5e3012e064434684dd0d9a1ad407692af114e174426d91ff06b2076c8cf8b4716f6103c1b9807f12e235640568c4281db178c36688a70d6a137404b8191012a174434684db0992161c6de919f01da0f146d48359023e0dcc314809319fd03b62c388a7173a47fc1ac8b4716f6103c1b9807f12e202b4621866d0616114a04ac0970322178c04a862b0dba1b2429181de812b178c2e8868d012e064436680ed030a406c45384ad0a1243a404a840b19fe33b41b98b7a81db178c26e84b5095a025c26d81850d9a14bc21086b50d1a06446aa85870b3247fc0ed919f0a3e0a9c6c98d66812f18ac04b80ed02ea027624294db2ce2140c282809d0bbe1a8426d868d0dba4b446d08cff165e51e482d417581da025c31585230db903b60ba867b012e406c24286a10bc6136c36688a701da140ca6d85db0bbe027467f866d25a236845b482d51b5e45d2076c4dd0bc605d40bd86cd114e1ad433d80972036121435084db096612d427f91ff02e2258c33680ed233601d48e890871f6e0e4c67f834716f503b633d86a112c619b415e91ff19da18dc0ad862b01da01fc0e183b11b86079484390b1063222240e4835f066e1dfc880875b108e58c48418ff4838719ec35089630cda47fc8cf8393168e070c0b641e584020ec46e190b105ca35546da81e506f62c7a0f2cdc71cc2125478f41758cf6025c24286a10bc6137428490e90a0a17942ed840d0816148c25988a719fe166c0d081b7288e576c03a8373235d025e31581e5012e05d4a0e86dc82eb0d6404bc26b06ba13740f2826b0bc6174434684db0d6a0c3c111817b20423a1431b83a929ee08440f1838f012e05d4081896525a10e3e314838e8447137487f85d1094635f40d084411b5606dc25b944f00ea4744111430f8d6a079413585e30ba21a3426e84db096a0c3c0bd90211d0a0ea4a7b821103c618dc4b28df8861f12d425686cd114e137487f85d1094635f40d08c89036e01d48e890871f6e088e843851f079e38841538c2f125e169451941e58c5607941ac86dd21aa178c0f28359278a18ac36e85d10d1a12b436286c920b236841a08d7d05390796135835d04d6178c2e8868d09ba136c36686b5114e14bc0f2817b20423a14a7b81e312a212c40818175012e03b403f8d41061e088a4a8d02103c63a1429788a712a2025c0ba8c9725a213242b983cc92a303b403f8b7b081f25441b941e58d9a14bc45385d109ba35f40d081b700ea079455f837312e231fc6ac41e58a5e136c2518dbd233e07945ce83ce84d70d5420785e30ba218ac346835b0dba4f14293862504d6318c9689611071d318e26e8f210ba235f40d08445088206dc85284af23651d0634090a2881f318c2f18245081e05ec3a0440f9afa103a631c5e30c560d6c36e86c50d92318c0bd811e98c735f491c4c4ba48657422f1c4db0c564e3426e9321271e178a4b2d34b0ae224ec2b885732726301c65e8d550ae215cc9c98965237e312c59a8c628bc7137499081a10c561a3426d8dfb0dba1a7c968846920365124293833f0bc64664257866d03420cfc31586dd2a6235da6fdc4dd26420684315868d0d3a1ad41ac8469203637e631495349beb0c0414b4dd18092010c6e84de781a603547aa4dc39e060ea26e0c37b1f0218bc7bb458786b64a520edc69d07560ec4336858703b650ac8e84db59cba384c7a8918f1eb10f3e1e78db48387070c1114dbda3d2513c2644dbb8682179a6dace3124d639ea0edd19f25ae076a6d8c5cd0baa0a6a6d7c1c30b3936ae2208da922b52c7e7578e47163e36d26d4c5df0bae1112108ceb104213686351922e9b33022c76f4d97a3fe1b726c9cf351b8638547aa8f6100864a240198dc09b23556404c85069ad317940e38c54957f35a455f83751ebd36167f18d93082a3f226a8ce0f1c3535066a08ce30c5e3542690cf791e5a38cc7898d211cf935f60d081570ac6) (q (ReplayFast.packedGroup 6 0x19c423c9165243e291c87f8a88879b1ad436a83cd1076132c52888e3854a296451d89e7125e28a21e6c6b50daa0f3224cd0b324be0d5455243cd893220ec1e688e314fa48f44168ffd15660d94a918a04956720ec15290cf1481238e1e686b50932286c53e8a2f06c619c47de85f9217228148a28a78893329fc1e6c83b054a2acc35a84cb163e2cbc338923d105a3ff424c90ed08962afc47183cd1489238eb1f90ed239628cc47189fa965f28dc524900d0fd21f943d58ffd2bca43b454294b915152c7e58f8671247a20b47fe90312c7a284c8e58a10963f288c51b8a4906c6403480f90ce957f174c2ed864495671ad441d8a93247a20d43d58a390bf22acc1528a4a95675774af28395230a2a1a41dc6b510762acc55f8359136b293c52c8951147645bc52a89b514512afe41d835910762acc55f8b1794e648f44168ffd21da58fc53788e314052afe35a883b1566161c23c84cb14fa2a76338923d106628bc3de849b072a0e7c8c28a768b0f2afc2c3916f153a476c901868114652a765458a9d146d161e2978a490b0e476c342925113f92afe23c842112a22a9c2978a0d24a2161a559ca5b06b22aca41dc6b5157e20ec36a8af3949e285443a8a5890772afc35a86d5095f2bcc2578a73147e286491e916f06c620b441d8a6e895f185c53984af14312bce23c8af310ea480c5084af39446240451b4abf94b61ad436a8ab394ea2a4c9018a388b771ab42dd86aa954f1a14716458789963d7c3488586953f1a5c34091bd21d92a76309874090eb59241b18b372ca220fc27386e910e926d684790ec895f19c491e8363095d259623c913522c9254685490ab0d551e3e7fe878e911f47743f246b5812a132c35a8359111e1742497c67323951ad604a868d0dba1a4435b8d970d6a406c54883cf94420d8c51a89f313b20f3c52348a594e211e451089011469223e152871394ae29ec373ca8f146a291c33891ca8d6b025426585d914f629c454886b521fe2a242b5868121da210451089f305822f0a35ac52f1ebe3dfc1bd902d148d17665e38b5b15662bcc1b1965b2202211c85a90cf151243fc5d345879efe0dec1ba85868ba32a3c52b8a91247a20b48698a7123b648cc342815b24b6282a2c3c53b0dd61faa28fc365165112b65478a71152228841b184ac899f594427344af98563e42256c6a7107e2cda24cd18d2479121e2f989d487a328d42268a46879f185c2fe8229264e4a9c880864f23110f3603584b30bc50a96243901a837328e401d8a8681bb18cc33e918523a247aa04bd143201d02561e786cd01ba025431583cf03ae3fbc2e8969109b61a4435b81b9084209ac144914b104e35342598b71012d06e606e869109b6025431583cf03ae3fbc1ac85d1003e5a442eb85e10ae615d41e681b901c62ddc0cb8ebd05420d7c1e88d43199233c465982a518a61c4c2bd926c87a315c42b98ee7154e4e6a0dcc0dd0aea15cc26d83cd079e0464348860f012a075c1ac85d1003e0e54b48857105460f440c6818120d6544495580ef135a06e45be8a9d20a506e68a5801f006e32046968cc9183a32cc1528085070a06e43734445803e0e549ea8ca11a863094642946118ed0f4606e85750ae6136c1e683cf0d6e1a4404a81d706b217441e88445096a467495583730931111600f83950cce132400a88a487a318ac7f7910503410f3e04a80dd2d2217442ef801f072a17642b88691079e33cc6a78d3d2d0e2df413585272c360a245bb84b7199a30849558c73082a0bc458b43cf8312161a04bc01f006e33cc64e8d311a9e050415c809681bb147c04a83590d3a19ec1e886b70d6a0374314901b079e209ca9a888e879f147c35b80dd203602541ad86290d6a1a741e8867b06b217441e784b30886209ca9a84092a5a06821e7c0950a3e037487f86290d9a1a7433d83590ba211046d5844500a212bc1e285e5081233fc8ac84ce81bb025428f86b50d3a0f3c04cc0dd01320a121e7c62b012a147c1ad8fef220a025428f835b0d9a1a4435a86b70d3a0f4433d83590ba20a8c45383cf095a12d425990590a5e41048e9908705c64b440b884ff05063edc1c98cff173a39644da42e38a5e0684171947e879f147c35b85d109b60f3c49781851b7a2292497c3cf0a3e1adc2e8862b012a0d6c3488fef0d3a0f4426d81a101c652d475e8b9d1a410f3e28f86b7012a1b34348869d07a219ec1ac84b1079e410449748a5973a3614452492f925e3b6c70188e4925f3ed41bb8f7e914b36346e991b1256e2a7a28fc51f0c562294a2486dc914b147c31588a50a4e1b72452c095051618ac2e8851f0dba1a7c363868d012a209c9ba84451b56413c6e78513067a4dfc0d0488f9b665502410c04b01ba43ac8ce8ebd004e0abca7383cd06ba0c64410451f812a18ac28f84850d1a1b7429189672342136c26e870f855e0d7228fc0950546132c44784b30a5e4374387851e911f025426585d90546147c305870f0d960a1ca9e451f973a147a413c15722091c465578a6a8e1f18343088a448a3f164c52c8593149229cc46c8a7c815b147c056845116fd178e24295728ba318ac04a83f525e50a0e141828d0bcd164e2f6948b10d11046307860d1519025631580950822199c2ef86b70dba144c29195728b0f5594289451f88b202b2281c3d9133d135e1ec8710897b) (ReplayFast.packedGroup 6 0x26462038468868318a489b4039807258c2056c0ad06810d9e5058367144126361ee8fcc92c7022404385ca92b345f477648e38f4a509a048c0e50121229609b8e4890f719c4337867315e11efe1f883ed0725121e2fd848688cf3ecc7d785371db104066868467020222946a586d50f7e4e045f68ac3054e2b0c5f4887b16091efe3df8d4b0daa1ae42ea89592702238c1a881a305a6530cabf48e382b635b453d860f054e29ac4718bcd15ee073c7a091471e15238e23f95b921321d5c41f87d909da17241fe8b9522e22b823dfd3811a961b544718bd116da2f745f68bc117d22e645618229054e18b433a839f1e7e1efc550810f199d238e4ac89630452238c0ad898d034a02846bd498d97b626444c98b9717ce1dcc5df496396ca2d7c5a18b6b125e2d5a4accac115762adc5588aa5125f183c34190a2923b1a0cb2e86c091c70d8c4099101108e58c45e795bb17b52296677810108ce352c36a8a1b14f629fc1e6ca2f0616274a080c3cd19de040243dc1cf1e7e451c78447798d3621ea387c459220504061e684670e1e040453486b90c0e1dd650b8a6514560c2c4e741018d72181c9c081010b2a13347678a25150e27dc37789dc8e270dcc7c641018d061ae430385d327021c4c0ad81a30a1204040a887748e271de4413836323c61c4a413ca15143a0e7c50847798ef2202c360882186c628823bcc843107e450c809871313c2287480789c68e270d8c409925d13851c3e36a84668dcf17b430787788d6b02b45f644678dba0f346778466895f0764319446788ce286c23384af14fe29f41b18f8d06e6451453c89d30c2617662fd8778895f119c1e686a1095e1762346d0df107e404c374914e8bb3331411a84ad0bb2286c53f83631f1d176611a83730c3a0acca5e92af29f1119e1e68cef1f4e119c2e8cfa31da214dc7ce44679da2190c79f853106f20dec23284671f1a3d9c6388372896312c477544998c7612622dfc0350b0f010c299c20f2079132611a802e89633f8c29b8fe8895f5684298430386061a4a256c6a12179126631f80e51a4d103e8549366879f13347ea43cd8a5a3e9a1d5c0df2bc50b8e31d82e286832e942268bb4840b084c10582051de1092e16c824b1529096648e82591d890b8e31f85e6854b186c22441f587ea525a063c01f07c60f5c69a409d89b6027433380c705c659940fa89670a42143c15242e3818e02740fa82b58a1e258a0fac0c7013a075c04a83590daa1b342ec88a50231031e0fa809d003e15c4063821192b226341cf8926818f07d406384db013a0eac2eb85cf012a084434882b50c8a4c8c9c742b5803e00dc2b89691104e190c9ea8d4f19e639bc64e968702820ae44c592828423031c04e85d70bbe199c33486650b9e197c26e84db033606240ce85130bc612d415a8c8883eb031c26d809d0bae177c33385e10cd219942b885cf0ae6197c26e81f50da2178c08c84b50a420a940cd8189033a08441a9835f056a3224445889124f22282108c2a5033a06240cd81190bae199c33486650b9e197c2658211056b525c15a8644854b258c031846b114d08466448b1f10e507d6063809d003e00dc33386650ae2197c04a81f506aa2d1c34886d1054a209c3218513114e084465b8c9d1cde353c679828705720504666804720790a9604e8119018e26d42c38b1683eb031c04e86d1095e0462063c09514f6025426586e7018e027404a85d121aa12d425985270a6608440fa895e81bb338c1bd8cf4818f027406380950996177c2f185210e25031e04a8a570d6a12b204ec2a509920d540638a51018e0f3417186d10992136c04e86a101ba0f3c1a08a7d0932420420743cf879e2f021a0c3cd2ce20d02207c4b321da01ac53c4341879a13240b98340879f2fbc5618b05173200ec5f440dd8c66087406e43cd879e0d640638a51018e29ac26580c705c611e454e80c714f90d163428365057e16fa1a1c04b00a21102171c3cd018f031c152c359079d031e1e780c70d4602741aa8173054a209c1a18523068a51fc2e982e30d1a373a1a2c0c7079e0d0c20786a3013a13c4346863d0c8236ec82c4343879e05ccb388341995e1a34aa640c7881e1b4404e83cf104e103c351868d0d22190c31e86411b9e12c438788a7018e0d043518dcf06aa136ca3795c1230a06848a38345068605ac2f38dab051235a2063c82709ba136c29788211aaa3bac7f18e351fda3dfc74180c707ce085459a4341a0b20b44169834119d512c635184dd0962312a387ce2f079d0ad615a8d78881f0f3c1ac840f012a132c373c8e3054a1b9a207c3cf012a103ca0e81f514ad103e1e780950ba10f3e1e786d1081d1326264840f879e1b3420743cf879e1b541e784c9a23a0272257c4af15e50ade15a82b700fd0f3e04a8a57081e19ec04a84c91522143c77a901b079d132604a88a51521103e04a809d09ba136c44c870e879b025453d409d813a0d641e686d1013a0f3404a84c9081e295a264c4850a461a348d0440f813a0f3404a941d03eb2a3c5388a4722ca41c491e409d879a1b341e68095013a24bc3688a56813b0f3424285230da20a942f184690bb63b5c346809d081e06240ce819503ea1322497c3cd0da20f3404a86b596ce2a3c91e882d21a6288435a8a0b107754c42938a4722ca29c235ad23d105a20cc53882c721a6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8440a3496f8ae215cc53d8a7714f22d9c517860d1dba547a39ccba90016177c33385e10cd2067435b85130dba55cc2d3c6c906a616ca005d3f50b4e002a00ac1512a75002e58885d70bc2002ca9589bf002a0a82005c535104e002c634896f1622153465981a92d22003c2a7811517d6031c63a8c9b17f613543e787390362327264dc827193532ce2b88577121a061493e854f022a031c6224c6992de1b5c5888c6903520cfc2d9c5e10b9e4efc2d94c6992de007c1ca86670cca15c432f8c691933087c7a74c6996222434005854f022a031c0c28c44867f0cfc659496f8ab2002a491c01f0ae2248c4aa839f12dd2c469fa8b110b4f002c29a85710ae615342ac906b0a9e04545f580c718ea31a45308a630b4e353a588c00b0ab214d462948a5914a007a005d3f516220544a9d800b1622326429a86ffa0d62e2400f8395192226ac60a86ff18f932660058b1103323432634c00f1712326a588c00b0a6a2c44008cc93003e34246828c150022313a588d3bf162224340058c93030e311262ed13b18ad3116007801f072a34546278cab18d238a41078b0a9623002c29a8457803e342462793c918f902de1828b1080174fd4622800b0db61b5c6498535277e06040cd906b19322db41228c5d051202dc6a38c9d1842115c6414c5d9712003c8a58c6119352e265c48c5c9937007c01b945919393266835800f03024efc649801f006e0e542f085710b9e15cc2bb827b12760d745c4925b23864dcc1008cf4988b065c005c00b27e907ae649801f193632640f58c44987301240218c389927007c1ef83e11a71312694a829a801714d40058c49192532ce68c806700ca0cba649c01f072a4f54678433f8cd2346419f906e9893002c29a818518a5002e00f839527aa209c36b8535006e06240ce8c932d221bcc605914b181a011c0058c491936331c88d400b9816007c1ca93d50de65a4441382e50015302e332804f051226fc385400b803e0e549ea914b00163032413d3e927f11bce00f82b91abe326c64c81eb80223022005c047003e00dc37886f322521d440f58203001632cca268c0a8233046400f857106c6209a649c19d003e0e549ea80370ae615dc31b8c9326e64f2c60680471892326c6228cc719c531262b9857726e63034023801f006e3362606c01f181a332c66480111891324e0ce832b192649441ae4cf598c25162678c01f1a8e34f462b80111841338e09f911a99b34fa4a2c4cc7803e0e548994c29819230a265ec6b70a25317664d813918b93186023804518c132ee1378222996b084c10593bf197532c63148e08991b01a4031847298cb3194646813718b9319609a814118c932966ad8e6f0de9110e392889c87a30f4422140b98092011473a80b90a6e39da650c6a3047a19042f34c89804a006c011823919d50ed61f6938883870ed40e14c858c7a35d24dac66326f257a2452c3d707c234ba2a4c3e707ca3f5a001c003136a22947614443973a29ea04ac09500110bae6fb8f1d088509ce17582731cca0bc479142ed842a1522175c27305da0bac72a4aab990a05045554c859d8a04f47004661898619843358ca6980b14dc7654af59f563c2c7cb8d8115e92dee6028fa484eb09a45bd426184c209d42f34c7f898e014465246618cc2130a600ce3518023fa263bcfdd1c62125c7e04c639c6e3fac24b8fca98a7007c62b8c832792351a61dcc1d08d930be55a836301592006400869296f745745bd81391bc5137661784dd1fc20f8c7df4b8b81e22e2a617c3e5185d0e0e1c1912d1875310e01980351c15000e0a1800298773b0c09e81411bfd30be1ef83e71f8d13761f083e91f89136e26e84db00fd30ae1b2868522624312613d19f2bd12bae0eb8c269147086c83646b58a6e228a056c0ad0d692ba65758ae8984f08dc3038df71e3a179a612cfa5094a39b2575c5351dce2baa60ec0751fed2fbe09f8de886af0d5c5f747e5a1da2a223c7c4510a7a1f9c3f287d90f1d2f163438bc49823404c8004c07a3ba41fa602cf9f0a6e3b4a49ac47f12692ffe33e8f2107e61a4a152c04b00a20a925f7d03b26e231525f6c15b1a5500fe345803e88570edc3d987fb0856565c83e4be787fe0ff459f4a9f8ad62a7a5e9c14b262d04767f9811d24992f4634088da979f0e54ac84bcd8fe643625acc6710cde2d625e0c2a70b2512ae1ca8584823b04742554bbf881a102c12a802e8b2f0edc2cb4bb588ee4b525d8c67322192e9e34582c710392e561ab927296ff0d8c9ca86c296fb2df47694b1f963e3cea5becf6906f63d025bdc26922ba37fa5bbc869247a295a5b6cfef06ba496c8da4b6b9d164f846b84b6794ae273452a89e72a1a294a5abccb10a11042e0858c04968f271c1b089c4915f4bd47dd88af08e52d0e3219150966b4e9434943d19e660f42597d13704664e2a58fcf851e0a45ec6bf4b1787e247a257bc3f12a2d2bce61b943095e301140218da495c303a481f4ac3827204fc6f54ac18d721b7255dd4a109312ade6fb94a28bbb17542ee864495673ba4132802529652ac6347814b28812a96a6180ff26dd2a8632186dc953b36649b492888caf17cc91f429f87620ebc03e9410828b19cc1608656800704e40a24001853e0004372870d00064a120a2c1451c8526d60a081351cc5264e6ec8dd30a6e36da0f0cf2103c1) (ReplayFast.packedGroup 6 0x1594990400b800206340058001032a007c1ca96910ae206446a38d4f1a7a308462b9687082a125c5c1400b80020634000865f0d26173c2eb8645277e065400585e104f6007c0bd8d4719c234f49e28c8318ae308466980cf196a230424b904480170644000c00b018e010400095a91a22013c0268571253e458446788e90ab63452000c00b1a1a0044000906b018e06640c181d1018e010495589ad18c24a7c8a58c65001e002c648801f006e0e549ea86f50e02007c6828c15116231f2008c001018e074402080c7253e002c8b08669003e0e542f085cf0ae615dc9ea80110346333c0d4890d048a413465b8aab199a003c59840118082031c94f800b22c203f400080110daa066c145826b15d23412008c0fd0a26031c00086690cbe199c2bb857502da1ed49d080110016007c1ca93d500824a7c8b080fd022a1b440cb84b50232066e2488c90832f4a7c8b0801f006e003c63292ab135a452c8718c91189e31f438c85b4822b1b74364852515d2460a07ec001018e002c27084df0aaa0454a88802301fa0694157952c822b0abc66740dd8aa6118475440c78002002c3489692801715cc2ba8001013a586406380dd03a21a4408a819700225a440058181003e327469e8cf31cde30846418141082a05d208ac00b0ae615d4000809d2c3203740089691003e00dc3488115206e4bbc0cd8c9d196e2aac6a782b90a6618ac04a86dc8337075c36a82ba822b037400081d10d22002c2b98575013a586400896910a6a007c01b8395193a34f45558e6f122d03760008691271e002e0cd800a813b136404e400b8002002c0e880010016154c04e80dd25de007c1ca86670cca15c432f8f4e81bb04540ce8041003e0e542f085710b9e09ec06e893a822b00040058553013a06740c483f50aa604542a981f4801700042aa800b013a0024368801f0ae2295c51a81eb873e2a0a005c00b0002155404e86b70bbe199c36e818903d6046415a41eb8cd217841a9911c823314c4145826a801700042aa86b70bbe199c2b881890232002c83281eb056b142c28941eb8bae17845fd400b8cbe046400085550b9e06740c485d70c8a1adc33385e104f60d7400591a10a2504662e785d70c8a220c00041158cca138cb35814d0e150106348800180024fd2008cc3905122dc2005c5e10cd20d749e186dc800300440058001277e0544835811b0a9e03bc08a8beb114a2e240078d47196e353c6398d3111521c94a0c40118002002c0cd8199277e3d8c48580aa8017000400581811a1a00040c1800b8002002c00893b120d62e2400f8c9d1a7a320cada8c2080230004008819b27590046005800103361bfa005c00b00223272005cc93277e002c00f80370ae20ae400893b11a8e32dc6a78143041e15ec4c5945880230664000c04100020044413800b023206a400f83950cce19942b8865f1932002c413801100020104486854f022a229462281198b9e07ac36a86cd191a242415a82c90a9e54ac08c8d1c859314b46a641eb830a4efc19f85b31542190c9798469115e0f541f684212a622faca558cb71842353c61f820f0f6101060008011030e01040eb86b70daa2c449d280ab99ae007c2b88c15195645e468a40418016004400080410bbe15dc2ba851304b605b4152806900c611aa020c5770aea144c646816c800300040d18001002202ac0208c9c8157197c3218801034101060008577034232ec15c801f072a15c46a38c57190633846a783e1092e03cc65a968712b6579a000c0ab192201040eb865f01562c4433280110daa2cd433385d7033e4a54005938d00fa3eec19780b722960b942348421003e0e549fe8827000220149ee8cfa80030ae40008c3481571adc020c0110016199c334865f0082067c28987b50156051c55040ab8cd2197c33387b50022002c0a386dd0c5602ac15c93a91852322a055d3bf104e007c01b85e10b9e09e494a8cab186a161c68a40418022002c02086431542199c334865f0a2611a429287b4808306740088827001602ac0ce86670cd2197c28987b5028e0102055c2b91916033c60440418dba18ac2d9801f006e0e5405593bf00d20134020804f00a2018c3818923229622942358b3900c210849418ca311c60b220a3c6d1265902ae2eb85e10cd20d4c36480ab137e115c03e9497053502ae332854f0fde1c2a008c00b192600449d880ab19e2007c2b88211094203bc62e8d468157314c008c0ab001600446a484f3197a4eb2008c0ab028e061c0084147831202ae0f593ad03d6051c110800b2d221adc28984e5033a302c8a585a7088a02ac22b835c897f12fc09644578bc219a440283528157052c2d38d49104e19a42b98575048a46dc4028ad9015612fc1e99557023102ae649801f006e0e541fb8beb1ad61bc489480aa888b5a44605914b1926209c00f8037001e318422286f122521cb422b80ab048a0d72055c01f27c202ac64045a79a36302222bc00f2d22007c01b833106aa2db4315853302ca31e20f5c457028e324c413801f006e5a440ce86f303d6302c606914b1659051e0a385a727590006021801f006e1b94384800118b5169e6a48ba900161784334819d0d6e169c36e4147828e1ce49df896e97f71b2414c496f833e17844df85d70b9e09e462441479752002c39c819f028e25ba588c5770445051e00f8571015e)) (q (ReplayFast.packedGroup 6 0x56c0b9952114d507860f08222916f040c90448b1a732186c9c4482990524e32178c2f1114905460a88802914b04d49464883885e473243dc0fb298520a6216855b252900063008000903b23346d3426d84da4b9462a90f0900314dc7be47c985a605ac8db473986be1ce23dcc5f910f61aa204ec09d0d251ede9b98692878b00cc01a889b078a213a3dac4a129851d7e2fd91a70ebe093a3c7c04d22d9075eabf81d723711e0e1fe862d044a462a357c8330f7a20d43d5914308f217e4338839f2462439c4d0949324ae126c10783e70d5d11262fc867105822f0c73c443f872a513c20b83f90892455421f4175861605d20efc75b03bd1c668b28aaf0fc216f488090f689d30a9c4e44463a2ca1f7c3c783790fd5083636b8a2f09d208346018a2b0a6a1a0c2318719211a21043e3860f0c561aec8e083f9145240d488183b3089642ec1e844e9841a300c5164463841a1c6451586d5066224cc6768b910dae2e5c34186c1108a1bac41f87d910821f1c23f84e92746139c5c38403099a47e486190350a7206bc07a83d902c2118c3db8730841b284438c8a2b0d061e0c36a8ae5211a210c41f87f30fb219ec3da8c4704191ed63c18a2b0e321b54572867b0d06423442386ed107e404c3ec88430fe61d6c4698175041b2a5477a8add15be1fdc4068b3315b505d630785f1045235ec153881312520df431a8381041a0f9c0a081748f071c64515867b107a1a0c16087b50cb611fc5c08ef50daa2a8c3c18b8729aa2e0a3dac83d0cf619dc5c187831dea1b545c08b872152183c5bc8b3323811e0e55188572cb61e0c5c2473982b62f5238cc36506c6284488489fa899311e460344c18ad61a1c5da8828893f056c5bf4489a326139a1e4c36317250f1633992df05822d421cbc3651389077e49481c903bd08e611c84c8801b032c211800c868b1f245e2433fa3d23a920fdc6db017d07e62ad842d222506ee33e86052b4903de3388c30817f1b4c288850d017e29cc05f850d14e203dc05f850d0c1e17b40dd81f914320d8c7de90b914064b6c53741f98c8e19c446d8b548377183c2868a4f145a42cc4168ffd218a494450140f7817e143453a40bf8a1a14442a18559032e0cfc05f8a3714b22a3c51183630fdd02fe1a29633017e1c6451a8a111456183c8568a2703f628cc340961e817f0d14b19867117ca14d42fc90af017e28845238a651f7a0d8c50590b903f62a2205fd0b3105a3ff485785f92c6619c40fc92db0c1e42cc41a87fb0f56450c41688332c46056c8579633086e0f2407b8a1f148a0c2c4eb80bf072e325c0dd83c509810e5ea7181c903b248c454041bb805e31fc07d8970817f02bc05f8c6c81ef183c3de8d250bf20ff433884790ad61a04a43881d2c3e02340dd80f702c257f439783970f9e126c24f95f7027e13521e4ca1717a2298a0fcc7b50336431c38d90b914124d4c8f681f909110d1639c8a28867f14441a28a370a2214340cb834514b22f94547860f125e299c9288479067e28344208aa70ede29244fa867924ce599c7fc8a8a868b065c286851117ca0f241a292510f710d1640089f3068a49445054801a16620b4419962302b642bc2fc83fd2c6619c423c880124a242cc4168ffd03361ed48638827a1fe2822400cffd0ad61a0485a9487103a0d7c112955a8f6b431c50043c9a4a21ed20fdc62123da4d4c1e481fb0913122462a47ef8fde415238cca351452359438c47ef8fbe2114b1847b9946a27ec1b287188f6b295c4ff8365297e1ec633989e68e7303f452b4725a406296a38cc671297e27ea385c3631079003e0e7800e8e1330947cc400180023222381c00119091bfe0008ca084c3000413046f380022f4a336c001157519a60008ab08ccf0004b02466580022eba171c00105c512b600084ac8cbf00049b745e780022a9224cc00109310a0e00082828bc300046d045df8002312a2ebc0011ae910e6000843884bf000412f425d800209722e7c001223d16d60008d268977000425d45b3800222da21ec0010879169e00089b884af000412b4587800233fa2bdc0012a9915de0008cea8aeb000486b41db8002076a04dc001013515ce000948c8ae30004aa2455b800252822a9c0012195024e0008092850b0004142454f80024b42299c00128711386000931489bf000492144b98002317a250c00120b9125600084b88923000482444618002414222bc0010bcd1116000866c87ab17ec2fc8aa8877f184cb0f438593fa0afc4f2433fa18a2832181d0812c610b261c283bc85731874ae642b5804e00b42058830855f101ca0f40ab8c0208dc055426b94de0dac501424b8c1e58ec4344099800202620fac3631431078e96d8a1e83af000418141a5800a2ef20cdd0c713f9065e0028a5a83232c9c845418d96ae436a08cc343092904560758b4281fb423cb0a880a80df050c03740c7806a14ca055c6a31df5010610c8bf6803f0f6c1df401187b6445a007c6751f85002e07583f51971000600780010f7200440058d0c8023002c000800f02ae155c88280010326063c2f085710b9e15dc13e869103c60042007c00f27e90046890801f072a335c6278cab182a26ac1258ce8801f002c686800102aa157488280010326002c2f085cf04fa2c44055400b8016027400081570ac640dc0db400b8002197c005869302aa) (ReplayFast.packedGroup 6 0xbac15d8cb085d70d6c77a88650c1e21fc1fe85e10bde014402587ab0fe6106cae380a105460baa1dbc0fd076e015a207c45910c90f3e07e80570daa1b444b089c100a201ac4db8997079e25dc028806b136e43b442187ab0c261a040108069126e0ea48519185130a26a429095e5129d0f3e87688410f8e184c028804b099a2f144a795cb07f2101c8e08984876f229c287852e81fb015c1e7840f0dae1b6c44c88a121da20fc37492df076e110428b80fc876f43b441f86e925be0edc212851501fb235407e88e088834b7c46b4425a5be23721dbd0ed107e1ba496f88430f660edc37b88d4881f1b4c2d143cf8c462242174c6bf101e311a02bc2e90da6012c028844110da0ba402b80ab0c3e014443f889112ce21dc1db8fd108a21b4444c405785d2187c02b8051079e103c23184511fa22364212895c88c71b444dd895f0ce22abc59289650bd212ac4d1440f80ae0ba420783cf00a2013426584c708c61b444ba446380a2013426584c705d2187c4b984511fa210963a08462881f0f3c0258051009a2074251840f08a200244688fd0881f0f3c23f84a30c3e57ec3ed87c70da226cc1db868711c6129a1e7c9970da2294460d899485d3015c21282e91142221c459840f1336128c0328051009601a427183cf12d122ce443805705d2228421288b3133625e43c784cb12d219c459289652c0e26bc1ca89049167015c17488a1084a22cc02890ad12ea255403591db0d0225ca459c2e900ae10944508051009e01343c790a90d221684b3284750cd6402418b86850d02240a443c05705d222842128051009a221ca548979215e28aa443c05705d222842d1963310e50ba602b88a110e610940328051009601a433888870a6a22cc4c382e912d6138c1e742e980a2013c026878f0d2259942d0846308ea19ac4c08317153e1d0447f8f2905d23dd2459d67100d2019429a84e300a2012c7ea84cd10ed221e2128887133625ecb38896d230e20fc37490b3124d221e212887f00a2012c2868dde884b012c028844110d9015e02b84248e83013c02585911b7e108c796446380a2012c7ed8de108463f9a212c6cd04230194031806700d250da02bc6d700960144220804d00ae25044a386d5129a183c21284c7042213344a1442592820144027966b0b4259c44a589450e82247a108c04b00a211047ad8fde80af1b54028804f0042012c02680690cf6221c21296710f1e5994265869108ea19ac18b83a900ae467c108846311fa2a9c4ab446388c624941cf897e88c73c3c55388fa884b012c028804d103a019403484e31faa22e447184511baa3f44252842512aa22cc77a896b145617842318bcc917322e4528896d1dea1a0c3fb897a910f018c028804d00ce091415d888711a6132c26388e9054e2652474c2a711c725d4266895e91a7018c03382450576221c028804f00963f54b3582a70b4259c44af8a892cf2260a443c0510096221c7a945a3800a25a2270c52f0b4614b2183c30709c246e2467d18d0d59233653a850f15251ac62fc95df0d61230630895c889130ffc32686590911223624286a11d49221e6e284231ead22161b09072891f123c2224343991a0d0a440c67915fd1d8603d851c8ebf17e430b9195106a1eac3d9873ba056232c87747118efe210c94745e18fba210c49f84e6817f02fc2b3453f8a7e161a2bec093111914760d181a7079b03840db439d86c228820f4c1bb259905d680a80f78c1e0d8c0ba909c81570e7453f80f70daa29ec0558a1b079a03dc1ce8a7f0daa29ec0f4867b1dea294453587ef145d0e7636680f683d303dc05586cd299d03de53e8a510ce202ac50d89ed0582221c07b89d3045217ecabb8a050a3a1b4453d91a71dba20cc3af8b21039e29e442b8a7681ef091444380ab143627b41608a7d14a219c42f08a0506c20c7c97c876d0f1640a41be80d301ee29e42b58689229a0bec0f4813503621cec3b082ad0bda47245d88477225503de0558a1b14fa27b452882c1110e1784502831f06c219c497c878b06fa40a407b80d313da281418f80ab14360b0453e8a510ce2221444085ed2c4a0aa441a883322861d9c94d82df0392044ca89945914ee0e742d5857c8bc31b4453d85ed2c4a20cc28e8b210bc11476a988a5f0a3a559c38848878156286c4f682c114fa29443388a7f299e5334a5d8a050d02178696d8a78815702ac36685e1119e03de3688a7a8157294453f80ab14f603dc517888711821f7c42290c722122812443c88714fe02ac53d80f719da29ac52883590cf628bc4978a5f08f2183c65389ed059619e483c8a048157294436a8a7d0bc219c44668a2f216620b47fe88330ece46b453f8887140a4314469861701562902466c17314d6056c36a8a7d14a2588c51745e194fa2944338835513a6178453f80f714f6497c419882d0ece434c46688d393a627b4471863314ee073c46948e393da0724469d29b24b628122f0c35513a627b453e8a510ce21a5492f88330ece234c50282bf063e4a6c56681c914ee544c33e863314f229ec2b5868924ce2c848668bc308ea297c1af8a6b0bc2597a469ca7d06aa274c528925f105a434c466925a919f03dc53f8a5114fa19c4ad5882d21a6549c466c15b02e648cc53540f78d7603dc502860f14fa17b4528867106d62d3c8f340f794fe29f407b8a509183))) (q (q (ReplayFast.packedGroup 6 0x116e1b382c308121b5c0f4845b08b202aa22dc1e91452278c20cc36308f258c4267883f0b923042204ca2d0466293c1ad860703d2183c2f7840908b2116c42187ab0fe61f94ae382a324760284815841908360e541fc8f2120762eb222dc60f06c61b0a204c2330dae19ec57c83630812116c3888a4f03d20d6c30387e5227e2f5a22dc3f907f640ec5d54409949e0d8c41e8bcb058219e40f4860f0d3a116c2278bab20761024202858716560c7c48c8ffb18561e24aa44587a1a2161c5ec84750d02196a161c36714320d6c30386d703d2183c1618a2914a20ff42f784590bc21eac3f9841b2b8e193e05082a324750b0e36b81e9058620743fb86810c9e287a161c78303d2183c87f82c3143d1e0e1ad86070dae07a4307820d07fa41548e087dd16be1e0c35b8b608c9f11e43078be71112139c3ef87d9103a1f7440b87af0fee10a4213864f0d0a0ecc4188ff3161d20c62f7900521b2091c489481d91122f9c59f8b4b0bc21fe489f8b4c858711e42b5868121da428c420883f121e24445698bc30fb20b0c16292332c12139a40ac28704f101960328ec683d31b540f44801a2ca2b6a3f2c39f22861eac918902508311f5e699933d25ea2ffa3c7c20d17491d061db8ea48def0d6c3038ac083d307a453883678cf63bd20f4c1e914ae1b3451a847915222ecc8ab83670fbe211487686d9a5b62a220f4ca5706b6181c34e82370d9a242436c815b030e2bac13f821d146a54843ef884515222ecc876835f151207a492246d986b61b3411b8a57172a0d441af82cb14161b645d28b2915c91b665d98a908d7b128408d42e98c1e0ba235bc3fd0abb116489f455987ca0fa47e94555829a187a2a1c5430ab215742aa801a8cc30b1c19a46578daa295a05fc14324a9006e00d80be84db006c1364239803608e20fdc01b03f50ad600d82b48017006c00544db8036136a312c01b0cc10d5e00d8356831b006c0c646238036415a080c01b02010ade00d82b68367006c0d94621803633da30fc01b1791161e00d85868bd7006c6774577803615da2d1c01b19c9167e00d8cde8b23006c496455f8036337229fc01b19b5047e00d811e89c3006c64a44c780363342076c01b01d912e600d8cc488e3006c6614463803632e2121c01b048505b600d816c8883006c657440f803632b21e7c01b193d0ede00d8c968743006c6384343803631ba1a0c01b10290bae00d8c6a84e7006c25c42118036316207ec01b18a901fe00d8830805f006c0174069803601fa033cf4b1ead01964008f7880af19cc8c884a30d5620b4869806302b6015c3688a3480af19cc355882d1066434cafd8a2708fe1a5402b804f24b62844160953f25b628ca031d3a709d60ff451540578d160eda027c04f0d9a2832028d17708b21f5a027c04f21fe280436980ab0bda1ab441b86eb13f627fc22c9022809f1a7c36980ab009e27141538a090c1a164c22c89fa809f28242f689fb08b221a441a87ab0fe63dcc8c083411e420fe4999404d8c1e305a025d59d0fc900862f5962a803b223c29c401b8036008400e855f0a9a1e3a00ec8770422007400d9187107e1ba443984210042018c034846d0db222848598864803b013400d8211003a1444027401d8096019400e80510236015c00d8565004101460268211009f2284439963310fd013600d804b0a1a5564436401b8156008402682110d02184c225801b10e6014426584cd0f1e21da00dc04b009e01940109321009a0844033869d0d76112c29690ed108a1bac29c84cb10e621fc432801b1765019e032801d0a1e046c02bc8f903450136010804d1121014681786bc809f2284027821100a2214c339885b06ca52fc44c806b112244f4432404f809e012c92d885e809f0084026821110a619cc16088910d0256ba026c06300a2013c034859f00d61884238404b8042012c2a680568037014402688c306be0d9400d885a80af012c0ad82110d76013c02b887f09c22244876883f0fb213ac1fe886480af056c108817310be0d8c3bd88a100ae4404423963111cd015e92e88528097084435d8063009e012c03380fd06be0d941b1805710b6217c14b9529057503f610886bb00a2013c139887f02e603f47da83731fe622447978fd90b223fb207ec02100c601a428684f901fa11aa139c15b04222f54439421184e60842152d595102109ce36986d10042018c034847106861894364804f0096019c14b82a10466540a12ac279033a429207ec06300d20a94239405780ca018c0338069286e0954834857506c6217a010c05701fa0bac35283cf0dba09cc1d0835f00a201ac03280630042012c03380690752461420788a709e2572c29888eb099650dc439867110ca43048e5894a881f266c4c78a510cae19c485c427381fa0bac1e786a50dba0144035806500c6013c026806700d250dc44886810c2643b446d883f10be1ba48b58807111621343198355267e200c139885a879f0bac07e805700a2012c1e7897d0a461b4444c80ab10da21dc60c8872879f0bac43f8873240621921dbd2df0ce60afc49a43a18a26229a00dc01b00420e8429f42eb879e228436682eb01fa26f41db89831266229c35b895f17660d941b18907235a246a175c0fd01561b3420782ea884b203cae342eb85d608421dbc50f114d0bae1db867b00c60144027804b00ce) (ReplayFast.packedGroup 6 0x15bc2b581ec85c3036c10d8309261a345c9b988a30b350b1630b842884a712149aa84bb0989091e1fd86110bde1eac3d987f30b96106c8778247118107c619381ad06fd073626c801a837b0acc119958e811b023411395fc82bf496c0ad84d082270dd412740d986c20c7c55c408794b6021c06c80391525036651c90550af21f7c41b87b8817b004c9f34087871a27dc33b85790ad21a64043859508f202f449e893915522d242fb81cf058208a406c81bd22e2583c129821302be073405381130e020b84498874f0ed21d940ae914320621bec2c0932707321b8c37c82f503e106f616081cf0bee19dc3ac875d0f361d9c375858105c2125c00286ef0a762e620afc2290582073c2fb84790cee1bd437287010e960b14088831904a61d643ab879b0ece1de481882dd06764c9c0af82ef03e216040de83990dbd07c62c781f08633073405342c584520b040e785f70cee24c4694815f014d036623c83e907c603620e6c08508060c6205ec579010e16544fb841113b9029605e86f0810f28e452d838d13ee106446288c908562b2c16288c9118a0e7c2fa83fd0cee15e4a90899d204e1f743ed81cd07d21eac3de841d082e0d5c06886f12252029404386d50c5a321a162c41913ee0e34b0e839f0bea0ff4162845b08390b1646288c9073e17d41fe82c5082e116e3d390d320a90b1604281cd066219dc1f380d1014a1c0437e86f50e560c9c08983570f861dac16f82c502c110ae1cf85f507fa19dc3549623106a20cc8a187ab0f7a48c420e949306ae073404283e701a244e220cc9f70823073cb0e438d871a28e2091c3270226048a1c6c8bd14b50d6e13f80390b290d5e23c839f134204fc24d431988f208a4160833b0f021f7c27642c3960a1164573427f8cae00e413f82c30d9e2944527836f047a0d64a41834b02b6198c51485ef07fa116427587dd0f56105c1ca8f6f14a50b0e13f8a53149e296c36b8a5114520ac61fe86b70bc109fe3668a5b149e09b413f85a50562210c3f98a290c1e116484489cc8563431c146427f84fe204440787d91ffa202c328915714510a3652a836b13fd09fe9948a2884db1b5c52841e98d9a288c3698a1b0da21b4c13681e9156a11a469f85f90d2a288450983fb0c22285485988350f561ecc3f985cb205643bc12395c683d31b4c1368ab514421b240f485230c4e284c50c86112cda1ebc40890ef2b8e422405a82a32472271a0f4c1e9142d09b60f4826d0a4e285a136c1e92a62285c51090ff143e183422c8a170bf2492c4678593106a132c15387f3138e58ac50e87d71e4107a60a181e90da2288460c8a1483d33dc43688a210286128c313869f0012285450c8a130ce213348fd9557080e28741af867d226e271c866831d0d2507962a081fa82871b4c05540fd8c2a553c112842a81b319d48cb849a80b70d040cf40398d9a1b5c0a187c906b600e4972805b01fa40ea02dc1430f920d6c01c92e503d218ac37b86b3221247c413680af005e064c0508b9506be19ac02d8c030a5e58c4421883f0f561f640f290a104fe2da406c8c2716f909fe10685ef01563ccc8159569147d07960a186070d3a0a8c14183f9071a0c640f2426d82862e541af866b06b64b9402d82370f92300c0f486070d3a2bac13f82a3043a0ac414183f901fa14bcb188843107e1f640f284db03ae18920f2c7f303d2183c0a18c0306b6181c10695c70586113c5289055175500e60f4862b0dee050c884805b0f92300c1ad86070d3a056c0b7818715d600e41ab90eb02860d6c34e860703d2300c3e4805b221218ac37b815b030e2bac01c83570a5e0914315846901563ccc6c788cb1ba900e6151860f048a0d7c14183f9015600e451680ad940630f4ae3403997aa00e4514405b83d218ac0a181970dee104411b8c0306b6181c34e826d0392419405691bb06a2056c0c38aeb05060a341fc805b03ca128422c8a3883cb2e4c22c8bdc80b708dc1a8815b0b3a116c5278b0917262f8402d8be2815b10440a1826d053e07a431581970dee1acc3e4835b0d3a0b4496695e900fa01d410e847315d61a4c057819325de00bc0f280ad1cad09b60f4862b032e050c37b823718060d6c30394d704fe061c3e4826d015a1062250ca5117d226745cc445b94b628e44ce8a868823116c2088a3888b74e0c28880aa8823050c0f48459270614443158c0306b6104420cc4690a5e3e7a208c1430f9240ec07e81d9210d050e3668143032e10440a181e90c561a9446686f68823050c3668a5b02861b5c3668411015628e423c823303d20d6c3038419014209fc0e4961d150d106622c85ef2009104636b80ab0d9a050c51c841903d211642f7847908220284802441186b607a422c85ef07fa181c366923b0546467c1ca944f082e474c3d688170822571a20cc6cd0286296a204c4a10a9e067a1b3d16527da230202dc5a500b500e62f7860f238211645d9803885871fcc3d585ef0836193c31a414385860d8c22d836708121b5c0f4860f048a106481d83f92382133c5148a510bde00e63f58b5d24ea050c01c44cf86c611e483b87ea883310241ad86d703d21aec3158469083214a47cf441986c607a412284a3083228a452883fd0bde584c3f580390a7214f40a1c7df0f5a050c1f484d3035e13acab480bd0f9910660f4836317661fac20c87df1001)) (q (ReplayFast.packedGroup 6 0x214619945f182501563c9803700ba017c683849700aa313202fc06f0f221c043c380370092319c022805300ea340c17780c301ce036c070806119aa30cc609805f041602a46608ca9048a085a06bc7870f320124633804500a615ac2b48d17040201846288d1280eb055c3cc806f0f2a15ac2b480e907ea01a4100839880df0f8c689405d8f0e1c740248c6700ba4b3c626405d8f2600dc02ac04918ce01142b7856d031605dc6098c7b010a03d436f404980ba01bc02e8075116e31ec079805519fa014c2b5926f094601243cf84bd1a0212dc683849725d60d5a024c05d00ea22dc63d80f300aa33f401b856f0ada1d541ab8d07096e3404024831880eb323c02e9221189a015467e856b00ea341c1f084970276343c3c987870f3a1c7496194c518f603bc864812f09460b24680407580ba03aa02ac05d00ea340c06b8055191e14dc68380eb9176343a02acd1300ba49bc251814900aa335403a8d030ada15ac2b4821307ce18bc2d787fd0f3a343c1de84bf1a01035e03a8d0300aa33542b5856901ae1fb4689821307ce18bc2d740d79a261f4402e80eb24de128c9108c4d0066015466a80751a06035c029821307ce04f426a8d0681d7015466a8bfd191e0de41bd8cf919ce16cca384079a89e340203ac05d00ea341c1f892c920bd01d61f8805519aa0434647807501d6052c03c40eb80ba4884034912501ca067a03cc37b19cd01d6100807900ea043464783f100aa335402e856f0ada4494093812d244231ec01180ef020a128c62680eb0066339c61b8d1319820fa402380fb0e4630cc04586de821b0fc402a8cd500ba014c2b7856d029232fc45b80e9040231ec93792092442128c01180ef020a313401980eb19ce30dc6898cc107d2011c07d8c330192022c83140fb8ade0a044a48d0081d708046898c4d0046128c1f88bfd0ada15ac1f483090ffa1ffc3ce8743077a0ca46808ca90b06076a037d2211899015602a80eb19ce0174037810d189a03ec683855503fe080410e8c7b029e32a207dc0551a16132c0fd811480df01540758ce701f6341c0378535022903ee2aa8201043a344c07d8ca881d70884075406f894601bc1d2805309a901be3e987950621015609f812b00aa128c6478d031a0e14dc1f280d51a0e01bc647405580aa30cc021805d021a3134019813f191e340c0958d070a6e03540f78ce700a64c1ca528d1280ab04fc64781ef19ce0a2c02a412b827e323c0f78ce71a060fcc689814d01aa0174029856f0ada08541f38265195208740348d7901c630cc609804300624bfc041813d0dbe03bc0954265842a017401a813d03fe043463d8c4d029f053c194413f83de339c02e856b0ad2099468383f3068604fc68982ed043a330465480fb021a313416c926c81f700d42b5856901f604f462887a284cb039c0a481ef19ce340c2b7856b04ca3af40348cc10402344c18492d30ff909961f2814900ba15b42b583eb1a26340418487fd0f3a0ef4251812c83df017411088aa80bb0994660805f00b903ae1f880eb0c31017602e8d0703de0e961f48d1283df0b942b7856b04ca33040f785690ea61f8c1ccc5b11a250d5e1f0813a865315bc2b482d903a90c4668983098ad615a410a83e90b6109961888cf90612339c02e8d0705ca014c2b585691a2608541f485b10ffe1f8c3ca87550eee0ca41bb8375191e3354835814901ce0864626806905b232a410b8265182604ec67e83eb07e234046818049116904ee2b68569092e0e9202ec13b06ae3304184805c86af017c09dc39906ae0b942b7856b027633040f7874b008e41aca128c8f189a00cc0a680532a1600ac0d1945719fa0f5c68180d507be1b921ebc3f525950e6625a8d0e86af0b942b7856b027633040f787530f4a0d5c07d8d12871b5254619435785ca15bc2b5813b198207bc3a6804720d63134019856d133231ec07983198dc2021460982e18326342a09dc3090622339c67c813b191e0b844cc8c7b029a15b42b5837519aa039c10c85631a2e187c5688d011a06135c61942e18276323c1888cf90612339c8358c4d0066014c2b6856b094612dc680804905c233f41eb83bd0f3a1b9406182ef9a16155c87242e187e604fc1ba8cd4827f08641a1413d896e3404024805301f60f74a2d413b862233e4184813786ee339a09ac0d501a6340c66a82190c3d03ee2b6856b094612dc68083dd0779017e1048d1280bb339c10a8d1280ab0ddc67c405380a6323c09a8c67027631340a0887b19cd014e07d8053116e319c09981771899014e07d805319ce04f409b8c4d2442319a029cc7b063231340998c67027e341c079805500a60174098856f0ada017c3fe874b0dbe022c61982e105de330202fcd1300be01742b585690b6103ee07d8d07027e0d5a07dc0fb18ce04cc1abcc4d0633063c68542f5810a07b60c58c12824b022c081c17718f503ee172805500a601742b7856d0ad6049461981ed01de040c07d8c7b189a022c09e86e119ce1d3418481ef198107b6172805f00ba15bc2b6856b26ca4c2c2518d01077a1e8c3a881ef03d9049602f805d0ada15ac06d812526ca4c2c2518d01077a1e8c3a882ef03db33041848ce720d604f4626412580be0174098856f0ada15ac0158023024a03ec0608c4d084204f46738309198207b43a987a5077634041f78af285df) (q (ReplayFast.packedGroup 6 0x10b42ba40bf8bda0ffc308829108a22304afd8429084e14e429e821301920f7405f4127906621048f041258f761ef47fe883323c10486364947f1535046e19f83b0822b0a5ca578298821b055440141038a861b7207dd57f23e903c61e8801081df046c0d340eb810e2e7a008cfdd18ee39ec7e780111c61039e1e9958281bb13f40b689a523ed036e03c89c881af358c6c584a51b11032e0dc89dc8153122c1c940a5858e23d204dc1dd228e00b41d4918481171a8412940838d362e9a03cc685299501d62e9825480df15340a340618db6073202fc09b0af90176175882480b30f6c2ac405584ee2bd2029c277163d012612b8b2e80831a8c2ef4037810e2a1a019c039138d00ae32190f2801b0f64006401f85520a9c05240138426034c585400b802600dc68380410092319c0158c4d01e2002c67e8535113a1ca4a27806f07b63402009c04918ce00ac62680f1006e341c020889d0e42002c67e856b0026108400f8078802715b42b7804918ce00ac62680f100660114370800b19fa004c1f891231826020c1c64037806e004c2a38d0e806f004c0298037075630ca029c013006e30cc2198d0e806f15b42b7804918ce00ac62680f10066011401b8c13010601d201bc013001633f4a01802707e20ec4a4e860515ee2ff468785471162097c963402b801633f40098037280600aca8840378026002c67e804918ce341c0208d0b070e34041ed8037031e1e94647872908a60172020c4a30026002c67e804918ce129468788831a01004e0098033806600c402a8c4c8027343c0208d0700261504685401380a6004c0548c8f0082341c6818d0b030613cc626805919f21a4409b40598092319c3648a9b0a5a10ec25180591a01014e0098d030092319c619805f189a03c406580831826061c68540139a0601246338c7b01ea004c619808b0195004e63d8013010a304c02987150e5a02a46478d03001633f40208d0707e6171432486551a160664a278c4d1a024b0c1ec849b00c21eec68790d320621504273815902ca339c1bb8aec80a702a4647804918ce03d468180d50082341c0058cfd008a014c39093b7114a128c68794051a021a441ec8ce706421bc2009c0a9191e012463380f5008a15bc2b686e100261c8439888a50092319c07a85c50caa171c0b0816321ee441c27340a9801633f40208d0707e6340c0248c67008a014c2b7856d02ae02a463d80f505c2304c01880d1010a1b8406b8c3301b601a410086f107b201e206bc04918ce03d406540a9801633f40208d0707e602a425188710a96343a054c04918ce002c67e8177189a340c03c80598ada15ac28140418082323c68180a9189a0124633805901ea040a02ccd030082323c0548c4d01ba30cc02c80d702ee0bd463d405980b2343a06bc04918ce01142b7856d113a1c8406b86e081bb340c0208c8f0152313406e80cb01af00c40f640cb8196002c67e804918ce0114029856f0ada1b8406b87210842108c0908d010946473206ec0a9024a3132054c00b19fa01246338045006603c468780a90946129402c8d0118664734065842101ae020c0458c1302f231ea06bc56f0ada468a054cd0f0092319c078803307ca01142b7856d0ad6207c4cf87211a021b8468581931826020c0428c331e8631ea037c0530fa901660058cfd0092319c25184a5280a3402020cd030a6e03541f2800b19fa0124633805303621cd43ce8079006f15b42b584a50779002e2b685690016010468383e106ae0e8c62680590082341c0058d0b06ae31340248c670ad6060c63d80f500de34040fd803680df506422380a8806f01bc00580411a0e0d5c626856d1a160124633818318f603d401b80450ade10c41da8c331826022c03ac6e1167901be00580411a0e0d5c6268d0b0092319c0c18c7b01ea15ac210801f1a0210bc68740418082340c1fa806f191e055c07485612936138c68586d502fa0372037c06f0d22339a037c0411a060dec0e88cd480c30124633856d0ad6128c4cf8d010966343a020c56d0ad2002c1ef83a3082a304c68580410326323a020cd1301aa15b42b4800b07be0e8c20a8c13006e0124633804500a615aca3382090426083c6608cd5008232a202ec18318f50166681841500ab304c0cc8d0a801701bc02a8c8f0f261c7c0248c6700ba341c02c8c4d02a6018406980d5026a01d466a8d03198231ec00582f119cd018601b87870092319c022805300c2035c0738cd481af0124633804500a61e1c01b8061040201746838059189a054c3aa861f1a06035c6198d13118e03aa06bc05d1a0e016462681530f221c043c9879d006e03bc68080d701c6218460940ef8ada15ac0864059806e1e1c02e8d070f261c7c3ce804918ce0114029856f0ada15ac07886df00b2018407780e7186633540418c1301c603ec673800b08c6340c1f78d01021b108c1dd40fb8092319c103858b19820a1c67c405980aa323c3cc874900b2034c06680d519aa304c681800b19ce0ca45598ca881df0124633804500a601840738cd501de0a2c67c40ef8092319c9f982f301d70a2466040e78426344a02ec055191e1e1c38e804918ce017462680f1092e5312054c4a5097901d6066817f1825017601b879300aa323c02e8c7b00bf060c685405d8e3e012463380450ade15b422980f5094a1b7c6878d010116) (ReplayFast.packedGroup 6 0x1420dcc04b099a11fc25180390a721fa43f387f30fb2455c4068aa90f1e170484441858eb61fcc8b885c32b8d05de3f9908882eb57d44944159802e29d2025c0170d9a29d2007c0d1001e012c00b8a4f0946083438786d514e1050636a80331511012e25186d500660834025846f22ed013600b8a70801f003c06884a30072005c0a086d5041a05d40268afd08fe455c3ef88452c7e4424567404d8d0600e400b959d08b220fc02687d9054e45dc54b4141801e1a0c0ac81772b3a05043604177907e1f64251801702ee2b520acc00f01a21a0c25183630d8220fc3ec815902ef11fc8ab820c826b11442148427026a51a20bac639160e2a620acc68306c61b0442087bd0946005c1068afb234a293a083c45d0b5618c2007c0d1001e005c083827f002e293c23f83fd22ae58343ef87eb02831b5441041078946083204ec03913aa00c45b7401d81e6457c08b400f8946083423b84cd0d0600e4387800f0cf22dcc26491ab2352428c00e91dd13aa0de420984150b8642fa007c039002e1b5455e800f17bd00ce01c81b880433f8c3648fae802f1b340108c030072005c019867b0daa041c0a08a13148e272c04e89e482831b5c0558033002e00e46018107219e20fc809815908a205020acc9d914424c9c4f94141802e00cc01c8c03020e1b5c05590cf10861fccad886972112271c95282471391041e36b80ab149627745128a9113ee184422882a52111008628780330daa008436b83d108d23f8a010c0330a1e1b5c35c85d328fe056c2f485cd0daa0f449c08c030072005c2988107057a0504ad886c3108620fc3f9901302b2272c4e489d913aa22b401089d682b342244098a208283292c4ee8a25152228e4114800b278d041e33d857a802f1b5c055810700661b3429881590cf615ec15e869d06be1c6c06a81410072143ca3f86d502b6005c1b18a9114962774308845104523bf484440178dae02ac2988a25142628844e382a708a217c40268681143e073400b415986b205020abc1e9142105060a080330dae143c36686b90ba651fa0a0c039180605c40a086cd11c9050608384f327020d7c01986d70cf61b3436a86b90a621c6c61785cd0baa11a42bd94ef29fa0c048c181771d65041e083835f0066300c366871b0a1e12e435c802503ee08ec2e694fc823f0e7450541078d3a00cc1af867b0d9a0d6438d80d5023e0d8c5099573090a041c96d8a1703ce165c50f411f8dae02ac33d869d06be1b341ac871b0066035452d95731496121408392db14d2079c54684cd068a41f206ac5e50bb6103420595890b3e2efc24684448067143c01940cd8a424a4a041c4770cea020a019c0cd180600cc4f040d18dae02aa066c0cd006600e44e140cd8d9a1b5480d8033019a05644fb40cd93e600ce01980391806143c80d86d50d9a28845488a6513b2208448e40338d9a101c287901b006618a406682c10d36143c01c89dd14d20a9c11481d5141e296c068932706760d7c0ad8509023e041c30181fd150e543454640d193ba1dfc3be875b110245c454695eb150d033601c815906c6273c41e89cc806700cc60186cd144900ce287901b0dae00cc05585f1054e300c50b8683009a11641064033980600ca053c5eb2af605cc278844080330d64153860f0032029c85a88430fe6571c8d689fa814f46b450440198b1a0a9c2f8860f2c62210c3f995c7118200648d680a6802f0d6406680d1002d022615385f10c1e08a46bd82e906164ab499b907b29aa02242d6837d0e0a0e02068c60f25b60344114907b29aa277a068c9f929a62782066c3590d764b6c38d40a7963243fc5894019854e183cae3820c802f006400b830b03b646b450e4019940e431c41f86e910d2050200bc0cd140e05042f882a70d0a0d9400c860f218e210c3f9908907ce211c37688410ede1d6ca6994bf01a2245400b83810c9a08ac11383230642035417e86f122521d0c0538156828300c454240cd83b646b496d8b450062183c2ec836304521afc95689a717e242d43ab880f02e900c615385f10c1e06141b182291af60ba435f830b255a4cdc1c0837d101e02240668141211200c4053892b1e3506160c291091439061650390c710861fcca6986d7054e183c58095c715c50276153818502b20c7404e41db83da076a068c2a70be2183c34b8c41002e431c34283650646210c42091d50eb61fcc3b786490c9a2454a7a908905fa034477f8963158a4b9a0f6c1ef03da281a0f7c9ef25be20b47fe82450d4a0d741b590ed150107b6863883f0dd221a20edca850d7600e41ac89d503b628720eec60d290e10920edca3106162a1a0eac31f110906e630181b9289e16120e8c6130d02428c13f41cd8cf61a740dc9087092a12cc0e0822312a506e62d08217210d063e2d290e70fe200820c5c6971ffa483c37d418586c641ca0c1c47f0d323ff49ac8b1d2b3a2c6a0bfca2114ca20f44f9417d8b4a13020b2d0b513e1001600286d314b505869a48515029215ea0acc30b0419055e0ea824c82a70d8c2a2414fa7e6385a0a6c0290046153c03f40bfa2ca02fa0a4c66b059a04242af4147955a1b6c286851520364d2445b940f11be449209fcdd50a6e376a09ec627210904ee0be874680cf019c75c41378c4e1c6a09ac8c10ee2575a097c40d005d017e314805e82570d4c0c2834a8193))))) (q (q (q (ReplayFast.packedGroup 6 0x3d747ac84cd061d024e05b8e4a808709d40498043016f38f473f8def1ce63a04056c0f324f5010e0218dd71b5a1ad46ee4043aba63a62003c0450086001c6ca8da324f6367a049cdb91d1a574c725408fa5ea46d431e86ff0682052c06f85a309e2084202dc02302e6008c60e86db207e168c20786a10125008e60e804d0db61a84347805b004640fc2044023983a1a84011863d0c820acc2da40238046307455f86a10ab602ca02dcc1d009a1874047802500b65734059405b81a2023c30e80ad25ea1b6c36886a10d2202dc8da86410682016c0a5845701bf13e427f85010986040205bd4bd0c3a0134490931105324dac10d90a7016d016e97a8c1d0c46016a068c6d106e502de36d86d10d421a3c348865f0af6071c10d94452386055408084f7033d023e056861d25ea1b4435082d50cbe046c2458089230a00bc22b93870c820dcc888808f0e36014a056c04d0bba4bd41a086db0da21a8434885e50baa0a0c055871b1f1230147c540938bce067a026c6db0d22024c3688ae102021a3c05b86a10de618fc31d80ad08ae013432180df0e360dcc79d8ecb1cca034c068865f09de3e3a068c3730e361a8427281c505aa0344084938910523a542108a9d1b91037e31f80ad0ae9024e05b863f0d4218ec0568457009a1b6c36884e50d1e1a44251857b0116071406f80930502039c248849881cf1c6c16a83731b923e2c07f8109020a2b0c74a95d31cc9037e57081c5183a03442358349202d034616a80ff0212067a05bc04d0c861a3c1d080df016e15ec18082ff052d02de02683a101d2037c072832d0c76190c36d86d10d421a3c348810101a214cc05b829681a3123427b95fe815b013436d86d10d421a3c34884070816103423580e9183a167c32f857b09ea0402026c68f0db61b4434883ed011601342328530813b08fc2cf404d801e1b741f8918508ca01f431d8643013a4dac83281e1046a0134ac3409d8d4218fc31d864301a202b436886db0d221a3c03b807b07da022c068809d036e040204ec3ed07e21a44347808b00f601f419780d101ce02a4350863f0c76115c075809d0a1503ae350817109ee167c32f40e78d4201ec205840d0b3e197c246850109ea03ba068c00f00f601f419786a107e20fb4321868f01a2039c1ae862102e60b2c26f8243060a0b8c0e3808881cf1a84852958f029a02a411c40d180f601f4197819d29c612e2056c499012609e411a92d90972061c03f409d801e0fc48c2846500fa190c2f286db0da208cc11e823f047619b47a2835d005e1234294805481130e44246812e810f003c54740718d0209aa006c00d2626110a026d2af053500fe1b992db29c607dc18b829b06560e8415d81d901cd00e60078a7314ea28647de8a0280632a4c007c6cd001d005e1939538801f003c00b80391399005e0078039002e2744018800f007227245d98363072e44244e34031801e00e44ee400f801e00c43668a5a8063003c018803f002e293c1b1804d2202211c59b404d86c608a400b8a4f066a19644808a28807f005c13f86d516b500ce114836312022cdc32c92a08063003c018860f002e293c51483fd08b205dc2f0403184da003e36a800f009a003c01880171432003c018803300e21b3401f4071802e2d04366822917260f2430786bf01121d5c0ba8b8e807f0c2c0ac4033802e1b5c5c68b6517b60c2c3668bdc80631b3400786d52212005c0ac803117222c54a698ade8063003c88486d502b2005c36b803117b62caca698af88063003c88486d502b2005c53880170c1e0a9c056400f801e442401f400f801e11e406880311766455c3ee87df228621141b190ed143e00cc36a809d0f9601c2018c6cd144a1b34068800f0daa08a40188033006d00c60438479152217f41fe8699054e07740188bf280970a9c11481dc807f03440078479007e455c3ef88450096104428f8a0721da0ac40a0404b81a200fc0078bb3002e01c402586d5056205040e88ad680e311e48ab87db0f7a1f743d586750ff20e7cb0e955d04921dcc36a88ee80970d94503403f8daa00fc3668a90807f00fc3668036807f034400783fd08f200c62ae87dd22ad003e00789e280330d8c508400f8dae02ac018800f14561b5433d83590d9a28e428f8a3500320d7c1e782cb13f500c6508804b0daa0b0433c847900622e8454f86cd174900c6114803909d217c401f86cd0062072412787572062596c51c40319472421c018404b9422012c36a86cd00662e7c0188b9a80971b5451a803f8d9a53541b18086801f1b540dc80d1001e012c00b86cd030603ac01f8bf500a20d6a01fc0d1001e03ac366803903722774025869922ee1f6c23f803f0fba060c01c818500e2442459d4185854e0612075c0d1001e06e4366818301d6012a038cac916ea2fd416082290ad219dc81c8b3b25b62fe4343953f0df61d643be876522e24c9c1ba80708307073433f86030096128c01c80170f1e077c5a4835904fe002cacc919f0cf220ac1ca84df2c6a060c3dd41df809611fc34c82c103be002c5148033233e19e45d183950d0e1cfcb1a41df80722aa415381d5163a0b04114804b08fe1a6496d8ba30ad61a1c0ef873d0cf228a20e6c04b0c0607342668679095646aa0e6c04b07fa45dc3ee855d178d06e6068800f13ce1b5c36686d503720b0c5864051899a) (ReplayFast.packedGroup 6 0x2a4c525800d14722f3c3584045801e01144ff8a3b13ce296402489cc808b4bd418e804500a617fc319940b01362482022c00f0cea011451b89fb01b6289a029c00f14862a144f789d5140e01263398078808b003c1cf8045141a276c3fa89f4808b0e7c91e86b1106a279404b89ca8087003c11e861d019a154c2b885e90bfe00340228043149a27a45338a2b139e00ec5304045801e210c41f91430dd21ab44ed8a3713ea2a143e58a5880871a0cb1f90ed13fe27ec50387c5141100fe1758241031a0d4c205840d00470b4c017400d801e296c4fb80cb1525001e0118fa70d1e003435085250d92008c3da86d3000e1a44049817109fa13fc32f803f02aa51ec882903f1bea307201fc1a9007e4bc43df859f25e900fe2e880aa80471a3c35087b5001a1b4c0248045000e008c27884f309de1b243628525097601bc32f803f183a424481f819f01660f443328f891d9a0de479e403f8d220b941968301007e44143d08296807f010c621819f255e02ac1e88e691d9a3c1c7d08e251f36372c10783e9258213345c54023801a54c4348800d0da6001c60e903f115e008a00dc6a109163c0a00ac6d30d421a3c457806f08d214cca10400d801e1a3c35087b5000e040c36e8049008a1a4400693492ab2069c0d180e10aa205542b285cf1b220ad42828507098e19ac2f285db038e00fc06a9444801b003c00381030dba012402286a10d1e056c00a800d00ee01f497a816100a606a400d84fd09fe145c8cd865f0a660af41808f8d25b60a5c15d96750cca182c00786dd032e2dfc34b8821143e28745118a15142e284c5ac817c80a7154400dd4e3098d003600780070dba0124022868f001a154409d8179036a0d041d483a10b121c6c1b98052801b003c00a8007020606a400780070dba01143508691001a197c27e801b01ca0e8438d83731f1d0036007800702061b74348866b229200340a48c3b003500360078691008a001c35086dd0cd64524347854f03ae2ab402a92af02e213fc2a6805b0b3e0f2c1a3871b0019016e3359149208e501c0544055a55e1a3c33583a9208e14cc1d0830101c60a5a006cf8b1cca3e1c7c4800d1b9101260078045000e1a84347821f00aa153c02486dd020605c402d81c123a257a44da94350b3e12e419683a70aa21ed4058806880b7003c02a800700921b7408186a10d1e153c10f80450d22197c2bd84fd29863aac02d832d011601741f6909f003638a40bc8d85145101760078691000e087c02486dd02060154350865f09fa1a3c2a794c3008a15ec24586691d56016c196808b02da1c240d2805d0aca0fdc3ba8f47053d01760078691000e087c02486dd02060154350865f09fa1a3c2a794c3008a15ec755805b065a022c96d801b03520fc40488f2100b9022e03481b32932006a02dc71b0e250126350868f00aa153c022804909ee13cc32f95312869012602a86a1043e3e9c27e84ff0d92012202ac0070d1e015402d808f01161464049c1a302aa1472047c6a10f69022e00786dd0aa2068a02dc05502ce141428387970cd6123404485d30bb61034a6181bf0b3a3fc402d805d03b216148f480771a3d017600780070dba087c02286a10d220a7c714805d0cd2003c384831b034a2eec5778b53203a2c8a02ec00f06be201438481a517762edc93c8bb880b701543cb850702ce176c2828089037e16747f8848d2986174c335821f0d221b4c88588050e12016c7a3829f1c52293202dd36b0b0a1d848f44055801e001c081805b00aa088c01494c32656088c0128371183a04346c1405580b6001c347869100ba003c08186c70116150c35080550f420a2c78e814d2986067a02ac2b50d4201540a6825728ea08e4017827d037e36c202ac6a109ea3c74299929900a9022e2a186a104be26440c9802280bb003c02d80072656040a02dc00f000e040c10f86a10d9213c427780498d8a197c02491d080ab05440cf4045808a17aa026c00f0a4a406436e4045801e001c08181732a4d010e0218e6b0266389a021c13917dd001e02186410c7a001c196804d0db61b44350868f0d224a6405585d116f613c42778457050a197c04e82b7008a14c41e095ca808b0f0c04540438d1e1b6c003804d0bba2afc0218055015601143d09110808b1a442ee86a10ba22dec27780450cbd015619686a1060a18742ad829b0d7a4a543d0819e801b129400640438db6001c02685dd298e0cb43508171008640fc1e68077156e016c242810b23d246149b5805480b71a3c32f8533008b0c0487040438d421a3c2a786db0da21a4402181010ba2022c24289a5078e406c83385e71c522942021c6910db613cc011cb7b0155001e02686db0da21a3c3488023011e016c0b98abf06624bd460e86a100ba168c97284bb207e1874003401d87ce0fa44c640138426082472940078c561394a5189210166066494a94b70446020413a859909ba010c009801d1cce01146ce800715e1011613a80c71c9e393471f80ad1bc900766cd8e390b7e38ea009c275008a00740098e87018e3a22009c0451d2e031c7488df1008a125c06380131d1d00760228e0d01ea05a439787310dea22a41098e071dee3be424b801c8087383426e859904ea010c04980d1008a02da068cdf31d1a3a7c74d92771d4102de07a81690e5e1cb43e786f50e6e3b540d88f0d0416)) (q (ReplayFast.packedGroup 6 0x589441a88370fe61bac460853d054606ac12c409b93fe27f45008c1900a901fe02c807f13fe280c4fe8c1b00a901fe02c86d301361b4c234807f06c2055a04dc0ab01360d541e884691f39026e04d805b009a014c00c85f1054e0d9a04dc5ed013621ac4338a3b147e272c33896250d4e11e441a8833105a1f9c3ad876721a6400c4f283850b921704091831f159a01e494d825117824d6c1079466813717b422886111782274455789cc80b3021c52b805914e2480c51a4059810e1b4c0558a570ce2291c76b8a65099a472c51a402f8d3e0db4165924524b604a40b7816b02e607dc10b802f00b2397c32f868f076e54041c58589002a15ca02cd25b235a0db4165817b24a254c434f809b00b223c412c4059a4b646b40c0817b0d3e1b4c11e9531013650bc1c1816b02520db4165812b248a085c6ad81f324a2189c17283310d7645cc15d8fef2a06030ca39809c803b152400e80591fc10276055846712b237447378369003a1e1204dc68f0975025e3f9875b054e17242e083ff080653d4844834f2139024e2d28f73212a47ba048c421106a1fec8a184a321a2287c2d2931f1032208c2bf87272606080a047c0070d25022e0b08146811308a42fd81131361020615f957080ff0f447d7407d8416003203dca0b14ae021c51089d9023e19c405240798d2a488a007c00f020501de00783c480eb003c12d4073801e227a034c00f1135019e00786dc80bb003c533405b801e292202ac00f1419014e0078a72809b003c52c4049801e288a022c00f1515010e007835c8083003c4fa403f801e144a013c00f146d006600789da802b003c3044013801e2a12008c213001b033c89c4007801e1a84009865f057a001c006835d0d1e0044166853306020b3c00a80190d8a1a841198bbf0bae0a62012c00f142a288c5108a131832285a00cc00f004a2394ade8bbf02061b7402690f5032e01141b180190cf2288c50995a3142d0096007802514b656f4b3f4025801e009450a8a230ce20e3cade8a20804b003cade8bbf0206013428495b1093d005616695732b1612e427c853e8023003c34786a10f6a004c32f8007001a0d7434892f500221c6c1b98015136a006c02a819d037a040a00dc00f142a27fc4f38a59203a296a00ac01b07510046347800d00364bd41d48007183a1b4c81f86d10d1e003400d92f50d421ed40098691002a00440c4802513120c1cb2f4025801e1a84009865f001a42440038c1d0d221a3c3da92f500361b4c368903f06ba005400881892c52030426e89b51c1a0c74334827507960ee486e8f01004a1b2436284f10bae48e2012c00f033a354c0c4962907a202ac1ae82452ae64cac2f2807506be0a8c1be80490f1a1e2c37a87f30dd23bbc5bb85b7151d004605586a12c2e010c1e884bb0a460f2c0084013801e001c006835d0d421a3c3488485091a122c3da8239002601ec0aa832d004e00fc012805304e206fc0ec826f28620eb40d085a100b6140423086c70081014e007802700260cb40aa807300f61a3c35087b509161214003800d06ba1a441d4805300b61b4c36880ab008613ec362826080b71c6c1b98055008a296a02acfb31f5a125c7154053801e0d74245848d04721a840d0850109fa014c02180ab0da647dc38d8fb480a71c0cac740438a6a11cc2584027801e004c0aa813100e601ec2458007001a0d7424682390d1e1a843da84850cd2091434884f50a1a06240ce84ef01560ea40218f211aba1b4499584730d8e13742eb825d0c6e019c013829326ea0f4488780b900921bd410582131e290126380870d16d6355c09f4027801e122c1d484dd01561234242866b038e54f4a18820500fe04640244013801e122c003800d06ba123411c868f0d421ed424286690cd609143488013032a13d42868189033a13bc13a80ab00861b4499586c70bae09748978d5b075e54c460e92f5288a0cbc01388af15e654f4100807f055e18dc03384dd009302e4040804925f629345338a3d1456425c530404981560f4461180b92272035a021c00f0ab6040a009c00f0916001c006835d091a08e434786a10f6a1214334866b0d2200fc009802680831a8424286690d221b4c368955718460a3c23480f0804f200ca2281c68027003c012848b06ba123411c84850cd61a8417292db29c607dc131827103b209bc18d866706be0dc46118e050082010c0bd850104ea009c2ad825d0a6a065c2b38493052a2c5c062804502fe303c63181b1237e1cd4a2c871f0552053c0094045801e28544f38a59117e2932021c1a10a0e55f42ed82668083122c35080dd09f604842a881a0807f122c246823902da022425c802f015e068404f85510f410036350868f001a19a40a58485008100360b9800c804f003c05586dd05c612c2006c0070d421a4492d823d183a4bd400686d121aa09cc4c4925906de189c29285d3007e0a7414c8b630436429c01383cb23a500fe00785d716d90036007800724b64bd434786a10f6a1a4418e800d0dba040c0cb8aad2ab200fcad8835f067a197c88791d309260644421883f108e1fec37486ed086e0df41bf82690086295c4f392df14b1010e003803f067a4bd460e868f0d421ed4aac86a10cbe443c29a869101a611b408d8c6304260e22006c00f24b64bd460e868f0d221b6c30e80ab008611ac15c804514b6) (ReplayFast.packedGroup 6 0x1a544f2807926b2272c1aa800a8123005c048852321a90246051809100d618ac1e88469007e3e7203cc9fd00b601ac51d962510661d9c04b89e5070a0c7c94d8acd00f2072452195131489028e51d8a3f08f2016c0359625106618ac04b80170d2a00bc1aa89fd070a272c4f2921f063e2b345228857148501ae02d8a4700d600e43688a4a80d7291c51e8a3b08ee024405584cd0da2292c341809700b6049c3e384a707660494b1a8395230a01ac52180a31489025e05b805a80e3189c04e401793ca016c04880ab147648f441c86ed105a40c4419876f0ece20d43d5867100e2292c50982c1002e025c4fe8361183e1984abb80812aa2107c81485bd0b9208bc4e58111035e289c0628689148a06ec5219203073e4ac420e40c586c2112495982fa812f28ec02d82c1247a20cc96d8a45164228f4ab38a3f2406289a048ca3b012e27f402d86db148e19c4ad5882d1ffa431c048409780b61b6c52385ed012e1b4c52595b106d62d3c51d867123cd02de3388a3a812f01c4048c6d3149501c650989e500b622fc01c8a3c80c33ff481890ed2c7a29141b58a12807300e4030814701a1018604b806121fe29543388071018e025c03090ff012228ca04bc071012e4b6c4a88a44812301c4925882d20623ff44a8963d143e43fc509406180e21a04066806123b62852030c061216a20fc37480b280c30b2c35186130ad6108404880710d2e0d7c030924b07fa17e4416880921a608941a9815b09da11d475240618596491405b8807105a434c1659245016e01c417280c50072496c8d6817b0a361b6c030844b178228d204bc07112a2163401c85351476035c91e82cb106a20b48698ffd216a0d7c92d815b2a0a588c36d8a47248a025c05b40cd8c262f42048c091019a294c06a80dc819b02441b1927901bd024604880cd1425037e07090ff0122037c52a40e1a5b6291206fc071247a20b47fe8363216a20cc3de8d87106a1fec01c85350d76128c87f84370d5e28ca06eca4321fe2a0206bc951142628ec52280d58d020efa066c07100720dac36d95b1169e03342f9866f23cd03368ed8a52812300e487f8091143a294c165923d105a3ff4066835f248a1b6c8d680b703b62a0a048c03905ca45ac33780d501221b6c51040d5807243fc35d916b106a1fec21b882d1ffa01c416580cd06be491405b86db24b6056c8b5882d21a620d4691853509462d9c3579505012e28d2066cb4f007242d484686db151101c60388039019a14542869349155a08c426c815b20d6513c3bd8c011429033601c8a4f03ea19c41c780d480e30b9401c80cd149e19c403880d58db629c2038c60f0bda01c48f340cdaac600e601c80cd016620b47fe80d701a9036e876826a81af0b94876828d04d6476c1b58b4e81ab0334068c0b3105a3ff4869803901a243b4b1f964705190346059882d1ffa43b4b1f8826819b00e4a9180ab016620b47fe80cd202e58fc067c82d1ffa20d43d989fd13f643b430b934d14120ecc8e940cd82e600e2059d23d2436279a01cc039019e20fa01cc0d1019a00e486880b3105a40c4b1e8a1912a2284a01cc6bb0e362cdc01c40d18d76034438d836321da078a068d0b5219e0344338923d105a40c406a8a451426533496d89fc81ab405c87f815b143e49744f840d194aa43fc51d40cf8dd248f450a89e706c623ca066c0cd149e07d453790b72479033604d8875107e59ba065c36b14c5031e172828d146611e45f6925a818b170430990030519030e3f088390b7501f603e89cc818306bc22f853c80fb03044e780b713ba01f433891911391030605b89dd018617b406040c3939a02dc4ee807d0d5a20cc34a867108f22abc4e58527018a2714061921f21aa0b1c4e340c5816e54c44ee40c3a1fe275a05bc6bb13ba02dc4e289cd247a20b47fe963e816f277406189d9139a19c405b8c2d06c61a044e3836b13ad030e4e489dd0bf21ab44168ffd21da45144eb407d93a201f4060c6d113b101f64e680c1139e01f40a18c1913961494a9840c1aace01f64e280c10286212442589c7168e0b1c06189c90bf2492c41a8833105a20e43d5876720621bb4aa8866102b608bc80b89c3139a272c339831f2536005c358839b205601f41be40c3938a03044e389cf183e2732060c173017b189c86a925b06de149404e40b98c0a08dc168937103b220547a340b786065892059c6ab0d5a191c8ef40b183ca01d2057c5ef0665020e2b48082815b19c4092849c8113404441a8833105a1d6c3b3903101124c9a054c89523290296479883f251e43e4805409fa0020dfc11681ad01790276368802481371f6437485ba80ff282c0438a5714ca047c3834059848e009a012c6d300fe00fc02c86cb0da602ac76b8009013601bc1e8809d004a013402e8027099a582c69b8d3b048e1fa2012c6d301563b5c1e8809d0c221a542f68bc1013e28a44e69007004a0d84356841f048e20d204fc6952c4a306441a8a2b115a091c2b58a62813b016c51e8a3b204620bcb12407f80b21b4c055807f1dae001c004809b013a016c51e8a3b0d2a133434584770ce258947bd8fb31a8a20b417386fa813b1b4c055805900fe3b5c04d8009000e1b2c228809d009a0174266806f1fb9027676b86d3015602742f6861108a22f044e69007004a0d847b6859306f63ffa04ec5ed08a2))) (q (q (ReplayFast.packedGroup 6 0xff48ab85fd006644542e580f90902023202ac053005e00c4307802700aa00641858049009a0dac5a790a280ab00bc02a88f7009101560188363004e014c3f7804c805f01540178013009a016c02e847700ca010202dc04d005e004c02d805500620d94020806508f2014cab180ab2ac2009c00585f52bc241d4867406580621a1434b881b107e0192035d5e5001500be017806b003200c402a94d3008100be035805b00aa0104017821700fd0196b1f8030805f00a411e801d006200bc022861328360a8c03280a7014501ae058806b00b6010430282370d46015401883650d0a1f2405c802700f2002c30b908b10821dbcb3380b508e2014c8d4804c816b00c402a868506ca185c84588430f660fec055844d058a02d400b81e700b608dc03240b1804200c402a868506ca423442386ed10821d9c02d8041057e0c7c3078c2b00d61814a0d837f005a0a8c155853529ae072416e82db0cf24182035c35500b7008402a803106ca1a14039804906e6016c8468843107e211c3ad87f320261bb407b804b00d602c400986050062183c024907b0b921a141b2908d108e1bb403988430eb620fc80987f301ee012c11982a310821dbc3b382c700820c7c17d966703ce4c3c14c8115008a18a406c827b001619e40e48e1d257a0b6a058c02100620154342836500b6423442386ed009201cc421875b107e404c3f980f7009601ac11982a310821dbc3b382c706e6010418f96670cee0b740f381c91ae602c2035c05500b600c4307941b0081016e018805500920b1c010836506e602dc0228613216a41ec112806b00b502de0188685058e0d94a75876f005e079c8a680408163045413d4065ab6e0192001c62b0005016e02d8064801f18ac00740a781920192051c92100c9026636d8064812f07e403240018002019204ac4af00c9021e256806480ff18cc032407d8cba019203cc57700c9019e2ba806480c7156c032405fa28a0192028d18500c900be8b48064805b18ac033402b8da20192014c61d00c9009630d806480471804032401d8bfe019200bc2b300c90056322806480070dbc03183550c4e0dbc0178097002e1b4c86a852b084200947f7802f025a4414015806506de018c04a823d0c4e1a8c8da800300520a8410c82172c02354c4a980150b4e017c20284350772008c912925903020074652870d015602ec4c9402385a2008a014c02900a1009600b80248053254c00a4025a1aa0dbc369802506de018c1aa86d300ca025486a80790c4e217411e802f0d46507421e843b002a474c33e87b7005a00a4168848e80eb17b42288ffe804b14ac01794490c4e0092031d52700c61b4c0178c1d115e1a44055903f0ba22dec369807480c700bc03886d30d760194a1085272aae013c055803110d220b4869807d1f76549c0ad806313d628b418f84591ec901f6032804f2842149c1a680090da602ac07d804b054e396c88290f3290602c42e8407b86aa029a03cc36f0279019652b8087016620b481888331126225c03e83310ce21a5403c811f1416485433082c7045a08bc0328a89243e11e423e847b2981019603f8079010e019403e833100f643fc0058a35037607ac3584097a892009203cc07f00f2021c059882d21a6559c41d407f810e02cc419807d0662299403f89f305822c8436c407d80fa056c03c8097017a288204bca2100f201f40ad808724b649641b7862714e20af42dc8a0b013a1a2ca0e8a64812311dc9ac4079810e19c4355882d10661f1c03c8a9080fb01f40438a2116ee20cc41687c700f22a4400bc36f0c4e555c00b4079810e19c401c8a6508ee01e203eca71010e56145bb40799ffa1a0c04390df031658fc876835f057a282c08e8a8880cb02ac36980870ce22a4401c923d14ca20b4b1986831ffa40c453891870a1a002c07696612ab217a4510882102b60ce4b21406186f247ca02dc3651082211c3b786ed1d7e0df40f382a321c1014621c809880630084018404b80fa0062010c05100921a6c3688087004e008436980ab08b254c403480730096128cab3852725b6014c0058041008a0ff4160856b048e1da43ee87e922ca455c29e80c10a72192c3288483035a016c2d481c280b7495495f832505bd012e368802100a2012434d8087004e1b4c055953106e2189c02e805b0a4a012a02dc05d010e009c055800b00b61fa4b05804c80b70fec2f788ad01fa0112028c0210da200ba010c6d1010e009c31380210da60dbc02d80ab004a555c02e804b80a60144026402180aa009c3688087009201341b08061160602ac22c804b08d200840298523000e01e405586d1010e010418f8f65012a065403240799eee01ae18f80408043139401f802080971b440438027009a189c02a804900c22c0c0558459058e1a6c2f7852721fe01142b58689031e004c33e806b00a60ff423c804b0032010433c8bc324221ea40e4843f2409012e34d85ef009501ae3688087004e013431380550092018458180ab08b243fc022818f00261a7c20391370032010415381d480c30134163869b004e1b44043805d00121a2c23b86d30156133402887c100a6004c33e808e80b7189c368836f283a005e01780248017005c0058a4a802f016c0358a3b2c4a20b47fe80610335002e035862b002e024451e802f13fa28ec23b805b00d658944168097002e) (ReplayFast.packedGroup 6 0x17b401540158026003c369800b0912030c88086ab105a434c90e802b07fe003c055809b10221f9c3d785ed00ee03043088075035a04d2009c0130a4e005423c847f149900560098527001e00ac434882d21a6455c00789e300ae28aa009d53100190026007836310ea02944f54007801a4b6c00380ab002a003c00985ed003619cc0028363117e42e453140078026001c29a802c800f003c00d801325be20d43f985ed001a0064025956706e254c436980070012555c055806f00162e7446082a3011e23b47088ad128ed004e00680190096007c1b880170025007e014801b0032012c011800f0ce608cc2b8800b003e28e42fc9195106a1eacaee839500a2296caf08a86803f0d8c052401b801a0cc4007801b005627dc47289e3249620b47fe805f02c9006e00d800f10d220b47fe850d0da6003c2f6833113ee239484686470ca61a0c8e4954313d1006e0078869105a20d40068027083e006c323864d2686007a013c00f10d220d40068363003e15ac96d89f08037003c434882d206220d4006841f0036056c19b86532a36007e055800f0d2a007a00dc0ab001e21a441a800d0d2a006c01e801f93ee0dc4aab89e300163b9c123401b8156003400c800f13d2559c80b89f700161d7c4f1400d8032012c0078021001a0d8416392f90f5e006c355841f238e20d4419882d02b61eac3b3903121ee08942de85c3003e139436980ab005e009c2b889e30e76002a017d03121ee08b411785c30b7a4be4408878b0eda0b1c1b08695063e40a40f88081253621bc1be80d301e6082c0b1872f0e661cc438b87450ec6045c0e982ad0122041c95990e3008e0bda013c5d30c0a55944f789e7010627a200fc01b0286003c00680210d5620b481890f7045e17242e185bd058e0d848e3801b25f220443c5876d003200bc019802b003e571c4f1401f8b7a003c00f837b13c611647ff401f8552213c42885c90b7a003c35588350f560dfc06981ad13c600c401a8027082e0f8c00f4033801a003c00c802106c24be43c582c7238e1aac416903121ee16f42e4822f005e0574af6853521a620cc3b388350f56107c00d88110fce1ebc3b68695063e40a40f88081253621bc1be81ab041600cc01a8863145600ac05f800b21fe28cc344921f1786120404f4035806255a2019c10f02b6028401f81a08063034c22c84552c2a0bf497d402f801e1aac4198767106a1eac4f5887910fa0c7c81481f101024a6c1be80d301e6082c95881630e5e28b437a84550835006e0078021001a533400d8a69158e11dc52d401b801a0d84007802125f21e2ca6689f7063e0df4151833106e61db416380190096006c00582330c520a640f382f90d1243fc546401b801a0d84007802125f21e2ca6689f7063e0df481480d306620b1c00c802f09ca051c055801b247a471c41a8833105a1eac3b3903105be43dc51c80f30b7a4ac4815402f801a003c01094cd14ea1c6452d400d801e277c0068a0f117e00e4500400d80561b4c05589df0032003c2f692df009e20d44168839001601c43d587f320621bb41af95d71182400410985c9045e07c44fd800f0bda02ac42a885913fe40ac057800c8053026405540278b8616f400780a90285008600786710f610066007802700720084007801913ee00b404481cf039201fc54340278042003c00c80ab004e19c491e88330f7a00a41b18a692c6a0e54010800f003227dc0168089039e01445434029801e08a42fd9655005200844fb4029801e0084013959f0ca617ec338922a804f003c52d8a4d06c61a32010c0190042279c12283310156010c015800f0ce255dc4ef923d10661ef441a87f30eb608a42fd82a729ea2304050800b06e25124aab89e913d658bc87d8dcd24e10086122800f003202ac2fd86732022022416081cf2aee20d4419882d106e1fcc81886eb264e0d7c010802b054e230400594492aae0304013802925b629740074029801e17ec1148145202220d43ad82a729ea021441690d3011200d40e5815d2406400ca2584010e02218c3714027949a293c529893510ae1a1c52a402186be0cc409b809d009e00aa00cc00f01321b9c0024015801e00e400240138d4200a401180970029003e0078033003200c434b8363254a0104010805d0026178c87a852101561c44005845100b1004e020802100ba006401784070816103400580270b3e113c026888d0026063c96d8044808300cc198800f008608cc02082c100620d8c00c86a1005e017c0318087008a102c206802700161a042cf80212686013402e87a70132223405595e500250086020803100aa00ca007c041006600c40108363001d00860038018801f01240198019005e00c4007831506260134835883d1c4601744469064801f00bc33182cd059e014c0108033003200c4016800f0116016a024c033003200bc010803100920b34167830d00a600b4556805b80ba0156385804c80a700cc00c86a1005e00c402f804502a6012c2c88062809300bc00c804d00660084018883d00ba15ec446801325b60114309868102a63d34025815b2a2a009c016807c8067012400c817324b600ba00cc02f0062014c00c803300920b2c0268355046e47d439c83508067014c0188363009a2ecc013401980620154017805f008a43b441f87d91086184c2b5801900a601cc03480270d2e)) (q (ReplayFast.packedGroup 4 0x296c534923d099a20cc3de9635072a014454391fb1471001e0078003013202ac004803914b648f44198767106a1eac4fb8007144a00040109523141e28e494d81c900fe55840358a86800300240108003001e02640558007016620cc41687bd0ece434c0068a2513ee296c53a80130d46459400e805100fe19f4005839503920094b1a929b14d2283c16584e10002115c1ea83f902bd00360078003016620b47fe8021000e00e4b1f90ed001a00449b380da801b003450b4013801200dc53a4009800600aa002c00f1456298401d8a4c800700240018013000a00b2009c009001e00541b280130ce630b4341868100720032009c01506ca002400789df06d62d3c0098c2c802b092c00740138ce2279a004c00f0bda001c4f0867300122894307806d0072285a008c011105a3ff400390ed2c7e287c02f89f88023003c003923d142900360658a008013055c003c00d000e00440048a748023003c43a8725001e21d451c4001801e02cc52d882d08f2434c8a0800b000200dc04a8740801b001c00680190096003c34f86d30156004c01585ed0c4e28b44348459106a20b47ff87ab0fe606b400a8459001e17b443e88790d2a4b6c89b8a6f07f21834a438f730836571c11785a90021005653692db012629ba009c0130016003c00a864b2662) (q (ReplayFast.packedGroup 2 0x1c00080210006003c04c80ab016620cc3b3800b000a007403f81c92536003c0018099015602cc0048001047a548c2b880ce8017008c03d8066800b003c059882d1ffa20cc3de88350eb6012c243800500da1a0c86f85c30c2658fc146847724e201840c582d7049d002600380090042000c00780990156) (ReplayFast.packedGroup 1 0xc004800500020042002c009000e000c00780990156279c4f4923d08ee13343418833105a02b43e38ffd095258fc91b40018012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31881 : (runProg 6 (evenMask 217) (s31881,get4 s31881 0) p31881).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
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
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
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
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z4049 := (m.poolC true [14, 21] [1] 0 0 (by decide))
  have Z4051 := (m.poolC true [14, 21] [2] 0 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4059 := (m.poolC true [14, 25] [2] 0 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4075 := (m.poolC true [14, 37] [2] 0 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4079 := (m.poolC true [14, 38] [2] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4081 := (m.poolC true [14, 41] [1] 0 0 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 61] [2] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5915 := (m.poolC false [29] [48, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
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
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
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
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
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
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6655 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h15 h30 h32 h46 h47 h64 h78 h79 h87 h90 h96 h102 h106 h116 h123 h124 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u23 := (R u87 Z1129 87)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s31881 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3795,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z970,(R (R Z4957 u15 15) u79 79),Z970,Z970⟩,⟨(R u53 Z1888 53),Z5935,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2783 117),(R Z7078 u46 46),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z175,(R (R Z4093 u15 15) u79 79),Z175,Z175⟩,⟨Z1128,(R (R Z5042 u15 15) u79 79),Z1128,Z1128⟩,⟨(R u57 Z2100 57),Z6270,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z3010 57),(R Z7285 u116 116),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4346,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1369,(R Z5397 u90 90),Z1369,Z1369⟩,⟨Z2339,(R Z6541 u30 30),Z2339,Z2339⟩,⟨Z3375,(R Z7518 u46 46),Z3375,Z3375⟩⟩,⟨⟨(R u78 Z684 78),Z4632,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R Z5664 u102 102) u106 106),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨Z2585,(R (R Z6845 u30 30) u47 47),Z2585,Z2585⟩,⟨Z3595,(R (R Z7728 u46 46) u116 116),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3840,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z1013 68),(R (R Z4975 u15 15) u79 79),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1977,(R Z6014 u46 46),Z1977,Z1977⟩,⟨(R u117 Z2844 117),(R Z7126 u116 116),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z228,(R (R Z4116 u15 15) u79 79),Z228,Z228⟩,⟨(R u87 Z1181 87),Z5114,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R Z2162 u46 46),(R Z6342 u116 116),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7390 u116 116),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z4473 u102 102) u106 106),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u32 Z1399 32),Z5463,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2438,Z6602,Z2438,Z2438⟩,⟨Z3424,(R Z7586 u116 116),Z3424,Z3424⟩⟩,⟨⟨(R u78 Z700 78),Z4678,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1734,(R Z5698 u102 102),Z1734,Z1734⟩,⟨(R (R Z2663 u116 116) u123 123),Z6910,(R (R Z2663 u116 116) u123 123),(R (R Z2663 u116 116) u123 123)⟩,⟨Z3647,(R (R Z7757 u30 30) u116 116),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z88,Z3883,Z88,Z88⟩,⟨(R u117 Z1067 117),(R (R Z5005 u15 15) u79 79),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2025,(R Z6090 u47 47),Z2025,Z2025⟩,⟨(R u128 Z2900 128),Z7190,(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R Z329 u79 79),Z4175,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R u57 Z1242 57),Z5174,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2236 u123 123),(R Z6409 u30 30),(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨(R (R Z3234 u47 47) u64 64),Z7438,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4516 u106 106),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1478,(R Z5524 u102 102),Z1478,Z1478⟩,⟨Z2481,(R Z6662 u47 47),Z2481,Z2481⟩,⟨Z3488,(R (R Z7649 u30 30) u47 47),Z3488,Z3488⟩⟩,⟨⟨(R u65 Z845 65),Z4732,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1792,(R Z5773 u106 106),Z1792,Z1792⟩,⟨(R u53 Z2728 53),Z6976,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3713,(R Z7804 u46 46),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R (R Z4074 u15 15) u79 79) u102 102),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1110,(R (R Z5023 u15 15) u79 79),Z1110,Z1110⟩,⟨Z2052,Z6182,Z2052,Z2052⟩,⟨(R u121 Z2933 121),Z7242,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4284 u90 90),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1313 u30 30),(R (R Z5356 u90 90) u102 102),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R u124 Z2287 124),(R Z6478 u46 46),(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z3319,(R Z7466 u116 116),Z3319,Z3319⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R Z4584 u106 106),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R u32 Z1554 32),Z5553,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2498,Z6749,Z2498,Z2498⟩,⟨Z3548,(R (R Z7683 u46 46) u116 116),Z3548,Z3548⟩⟩,⟨⟨(R Z914 u90 90),(R (R (R Z4938 u15 15) u79 79) u90 90),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u4 Z1833 4),Z5827,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2748 117),(R (R Z7034 u47 47) u116 116),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3741,(R Z7835 u116 116),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3801,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z980 4),(R (R Z4961 u15 15) u79 79),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1913 117),Z5970,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R Z2805 u102 102),Z7084,(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R u1 Z182 1),(R (R Z4098 u15 15) u79 79),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R u87 Z1161 87),(R (R Z5047 u15 15) u79 79),(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨(R u121 Z2125 121),Z6298,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3014 57),Z7299,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4362,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1375,(R Z5407 u90 90),Z1375,Z1375⟩,⟨Z2346,(R Z6550 u30 30),Z2346,Z2346⟩,⟨Z3382,(R (R Z7527 u30 30) u46 46),Z3382,Z3382⟩⟩,⟨⟨(R u78 Z688 78),Z4650,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R u65 Z1692 65),(R (R Z5671 u102 102) u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2610 u116 116),Z6863,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3614,(R Z7735 u30 30),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3866,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u53 Z1032 53),(R (R (R (R Z4992 u15 15) u79 79) u102 102) u106 106),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z2001 u47 47),Z6042,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u117 (R u87 Z2848 87) 117),(R (R Z7133 u30 30) u46 46),(R u117 (R u87 Z2848 87) 117),(R u117 (R u87 Z2848 87) 117)⟩⟩,⟨⟨Z251,(R Z4126 u90 90),Z251,Z251⟩,⟨(R u32 Z1200 32),(R Z5137 u102 102),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R Z2212 u47 47),(R Z6361 u30 30),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R (R Z3180 u30 30) u64 64),Z7402,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4490 u102 102),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R Z1418 u60 60),Z5479,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2448,(R Z6618 u47 47),Z2448,Z2448⟩,⟨Z3430,(R Z7615 u47 47),Z3430,Z3430⟩⟩,⟨⟨(R u78 Z704 78),Z4688,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5716 u106 106),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2672,Z6917,Z2672,Z2672⟩,⟨Z3674,(R (R (R Z7764 u30 30) u46 46) u116 116),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4049 u15 15) u79 79),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1082,(R (R Z5010 u15 15) u79 79),Z1082,Z1082⟩,⟨Z2029,Z6118,Z2029,Z2029⟩,⟨(R u57 Z2916 57),Z7197,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z340 4),Z4187,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u57 Z1250 57),Z5189,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2241 u123 123),Z6426,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨(R u128 Z3247 128),(R Z7442 u116 116),(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩,⟨⟨(R u68 Z577 68),Z4534,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1490,(R Z5531 u102 102),Z1490,Z1490⟩,⟨(R u128 Z2486 128),(R Z6678 u47 47),(R u128 Z2486 128),(R u128 Z2486 128)⟩,⟨Z3495,(R Z7657 u47 47),Z3495,Z3495⟩⟩,⟨⟨Z864,(R (R (R Z4909 u15 15) u79 79) u102 102),Z864,Z864⟩,⟨Z1808,(R Z5788 u106 106),Z1808,Z1808⟩,⟨(R u53 Z2735 53),(R Z6992 u30 30),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3721,(R (R Z7812 u46 46) u47 47),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4078 u15 15) u79 79),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1116,(R (R Z5028 u15 15) u79 79),Z1116,Z1116⟩,⟨(R Z2077 u102 102),(R Z6194 u30 30),(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R u121 Z2943 121),(R Z7251 u30 30),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4292 u90 90),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1343,(R Z5366 u90 90),Z1343,Z1343⟩,⟨(R (R Z2318 u46 46) u47 47),(R Z6494 u30 30),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨Z3331,(R Z7479 u46 46),Z3331,Z3331⟩⟩,⟨⟨(R Z624 u14 14),(R Z4588 u106 106),(R Z624 u14 14),(R Z624 u14 14)⟩,⟨(R (R Z1579 u15 15) u23 23),Z5565,(R (R Z1579 u15 15) u23 23),(R (R Z1579 u15 15) u23 23)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6780,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3568,(R (R Z7694 u30 30) u47 47),Z3568,Z3568⟩⟩,⟨⟨Z926,(R (R (R Z4943 u15 15) u79 79) u90 90),Z926,Z926⟩,⟨(R u4 Z1838 4),Z5842,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2753,(R Z7043 u30 30),Z2753,Z2753⟩,⟨Z3761,(R (R Z7843 u46 46) u47 47),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3827,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u4 Z987 4),(R (R (R Z4967 u15 15) u79 79) u102 102),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1928,Z5986,Z1928,Z1928⟩,⟨(R u53 Z2809 53),Z7109,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z206 65),(R (R Z4104 u15 15) u79 79),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u87 Z1169 87),(R (R Z5053 u15 15) u79 79),(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨Z2138,(R Z6310 u30 30),Z2138,Z2138⟩,⟨(R u128 (R u124 Z3097 124) 128),Z7315,(R u128 (R u124 Z3097 124) 128),(R u128 (R u124 Z3097 124) 128)⟩⟩,⟨⟨Z450,(R Z4375 u102 102),Z450,Z450⟩,⟨Z1384,Z5430,Z1384,Z1384⟩,⟨(R u78 Z2390 78),(R (R Z6558 u30 30) u47 47),(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨Z3390,(R Z7553 u46 46),Z3390,Z3390⟩⟩,⟨⟨(R u78 Z692 78),Z4657,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u65 Z1703 65),(R Z5683 u102 102),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2623,(R Z6872 u116 116),Z2623,Z2623⟩,⟨Z3620,(R (R Z7739 u30 30) u116 116),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3875,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z1044 u23 23),(R (R (R Z4996 u15 15) u79 79) u102 102),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z2010,Z6058,Z2010,Z2010⟩,⟨(R Z2880 u64 64),(R Z7159 u46 46),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u78 Z268 78),Z4154,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R u87 Z1211 87),(R Z5150 u106 106),(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨Z2219,Z6374,Z2219,Z2219⟩,⟨(R (R (R Z3184 u30 30) u46 46) u64 64),(R Z7421 u116 116),(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R (R Z3184 u30 30) u46 46) u64 64)⟩⟩,⟨⟨Z546,(R Z4498 u102 102),Z546,Z546⟩,⟨Z1447,Z5493,Z1447,Z1447⟩,⟨(R Z2452 u79 79),(R Z6638 u46 46),(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨Z3446,(R Z7633 u30 30),Z3446,Z3446⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),Z4694,(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R (R Z1764 u102 102) u106 106),Z5737,(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨(R Z2690 u60 60),Z6934,(R Z2690 u60 60),(R Z2690 u60 60)⟩,⟨Z3683,(R Z7784 u47 47),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R (R Z4059 u15 15) u79 79) u90 90),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1100 u30 30),(R (R (R Z5014 u15 15) u79 79) u106 106),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2038,Z6138,Z2038,Z2038⟩,⟨(R u57 Z2921 57),(R Z7211 u46 46),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4266 u90 90) u102 102),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u121 Z1279 121),(R Z5326 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2264,(R Z6442 u116 116),Z2264,Z2264⟩,⟨(R u128 (R u124 Z3295 124) 128),(R (R Z7449 u30 30) u46 46),(R u128 (R u124 Z3295 124) 128),(R u128 (R u124 Z3295 124) 128)⟩⟩,⟨⟨(R u68 Z586 68),Z4550,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1498,Z5541,Z1498,Z1498⟩,⟨(R u128 Z2490 128),(R (R Z6702 u47 47) u116 116),(R u128 Z2490 128),(R u128 Z2490 128)⟩,⟨Z3505,Z7667,Z3505,Z3505⟩⟩,⟨⟨Z885,(R (R Z4913 u15 15) u79 79),Z885,Z885⟩,⟨Z1816,Z5801,Z1816,Z1816⟩,⟨(R u117 Z2739 117),(R Z7018 u46 46),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3729,(R Z7820 u47 47),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R (R Z4082 u15 15) u79 79) u106 106),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1120,(R (R Z5032 u15 15) u79 79),Z1120,Z1120⟩,⟨Z2081,Z6214,Z2081,Z2081⟩,⟨(R u57 Z2952 57),(R Z7268 u46 46),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4300 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1349,(R (R Z5376 u90 90) u106 106),Z1349,Z1349⟩,⟨Z2323,Z6510,Z2323,Z2323⟩,⟨Z3351,(R Z7499 u116 116),Z3351,Z3351⟩⟩,⟨⟨(R u78 Z634 78),Z4602,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u87 Z1597 87),Z5576,(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6787,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3581,Z7706,Z3581,Z3581⟩⟩,⟨⟨(R Z942 u23 23),(R (R (R Z4947 u15 15) u79 79) u90 90),(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R u68 Z1857 68),Z5855,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2757 53),Z7054,(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3833,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1002 68),(R (R Z4971 u15 15) u79 79),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z1946 u46 46),Z5998,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u117 Z2833 117),Z7119,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4108 u15 15) u79 79),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u87 Z1177 87),(R Z5084 u90 90),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2156,Z6326,Z2156,Z2156⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7360 u30 30) u116 116),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z464,Z4406,Z464,Z464⟩,⟨(R Z1392 u123 123),(R Z5449 u102 102),(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨Z2430,Z6578,Z2430,Z2430⟩,⟨Z3417,Z7567,Z3417,Z3417⟩⟩,⟨⟨(R u78 Z696 78),Z4670,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1720,(R Z5692 u102 102),Z1720,Z1720⟩,⟨Z2658,(R Z6897 u46 46),Z2658,Z2658⟩,⟨Z3639,(R (R Z7751 u30 30) u47 47),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3879,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1059 117),(R (R (R Z5001 u15 15) u79 79) u102 102),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2018,Z6074,Z2018,Z2018⟩,⟨(R Z2885 u64 64),Z7174,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R Z303 u15 15),Z4164,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1224,Z5164,Z1224,Z1224⟩,⟨Z2226,(R Z6390 u47 47),Z2226,Z2226⟩,⟨Z3209,(R Z7431 u47 47),Z3209,Z3209⟩⟩,⟨⟨(R u4 Z555 4),(R Z4509 u102 102),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1471 u30 30),Z5502,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z6654,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3471,(R Z7641 u116 116),Z3471,Z3471⟩⟩,⟨⟨(R u1 Z814 1),Z4714,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1787,(R Z5756 u106 106),Z1787,Z1787⟩,⟨(R u53 Z2722 53),(R Z6944 u116 116),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3696,Z7797,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4063 u15 15) u79 79),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1104,(R (R (R Z5019 u15 15) u79 79) u106 106),Z1104,Z1104⟩,⟨Z2044,(R Z6162 u116 116),Z2044,Z2044⟩,⟨(R u57 Z2928 57),Z7221,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4276 u90 90) u106 106),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1302,(R Z5339 u90 90),Z1302,Z1302⟩,⟨(R u124 Z2274 124),Z6462,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u128 Z3304 128),(R Z7457 u46 46),(R u128 Z3304 128),(R u128 Z3304 128)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4564 u106 106),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u78 Z1536 78),(R Z5545 u106 106),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u128 Z2494 128),Z6733,(R u128 Z2494 128),(R u128 Z2494 128)⟩,⟨Z3530,(R Z7676 u116 116),Z3530,Z3530⟩⟩,⟨⟨Z897,(R (R Z4917 u15 15) u79 79),Z897,Z897⟩,⟨(R u4 Z1825 4),Z5818,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2743 117),(R Z7027 u46 46),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3735,(R (R Z7827 u46 46) u47 47),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4089 u15 15) u79 79),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1124,(R (R Z5037 u15 15) u79 79),Z1124,Z1124⟩,⟨(R u57 Z2089 57),Z6238,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2956 57),(R Z7275 u47 47),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4322 u102 102),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1363,(R Z5390 u90 90),Z1363,Z1363⟩,⟨Z2330,(R Z6533 u30 30),Z2330,Z2330⟩,⟨Z3357,Z7507,Z3357,Z3357⟩⟩,⟨⟨(R u78 Z680 78),Z4620,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u32 Z1614 32),(R (R Z5653 u102 102) u106 106),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2560,Z6823,Z2560,Z2560⟩,⟨Z3589,(R Z7720 u47 47),Z3589,Z3589⟩⟩,⟨⟨(R u87 Z956 87),(R (R Z4952 u15 15) u79 79),(R u87 Z956 87),(R u87 Z956 87)⟩,⟨Z1871,Z5865,Z1871,Z1871⟩,⟨(R u53 Z2761 53),(R Z7072 u30 30),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3797,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u4 Z973 4),(R (R Z4958 u15 15) u79 79),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u53 Z1891 53),Z5954,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2784 117),(R Z7079 u47 47),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u1 Z176 1),(R (R Z4094 u15 15) u79 79),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u87 Z1157 87),(R (R Z5043 u15 15) u79 79),(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨(R u57 Z2102 57),(R Z6278 u46 46),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z3011 57),(R (R Z7287 u46 46) u47 47),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4352,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1370,(R Z5399 u90 90),Z1370,Z1370⟩,⟨Z2342,(R Z6545 u30 30),Z2342,Z2342⟩,⟨Z3376,(R Z7520 u116 116),Z3376,Z3376⟩⟩,⟨⟨(R u78 Z685 78),Z4636,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R Z5666 u102 102) u106 106),(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨Z2606,(R Z6852 u46 46),Z2606,Z2606⟩,⟨Z3596,(R (R Z7730 u47 47) u116 116),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3841,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1018 u116 116),(R (R Z4977 u15 15) u79 79),(R Z1018 u116 116),(R Z1018 u116 116)⟩,⟨Z1984,(R Z6018 u47 47),Z1984,Z1984⟩,⟨(R u117 (R u87 Z2845 87) 117),(R Z7128 u30 30),(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩,⟨⟨Z244,(R (R Z4118 u15 15) u79 79),Z244,Z244⟩,⟨Z1182,(R (R Z5128 u102 102) u106 106),Z1182,Z1182⟩,⟨Z2189,Z6350,Z2189,Z2189⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7393 u46 46) u116 116),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z517,(R Z4480 u102 102),Z517,Z517⟩,⟨(R u32 Z1400 32),(R Z5464 u106 106),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2439,Z6606,Z2439,Z2439⟩,⟨Z3425,(R Z7588 u30 30),Z3425,Z3425⟩⟩,⟨⟨(R u78 Z701 78),Z4680,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨Z1735,(R Z5701 u102 102),Z1735,Z1735⟩,⟨(R Z2665 u123 123),Z6911,(R Z2665 u123 123),(R Z2665 u123 123)⟩,⟨Z3649,(R (R Z7759 u30 30) u46 46),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3884,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1069 117),(R (R Z5006 u15 15) u79 79),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2026,(R Z6094 u116 116),Z2026,Z2026⟩,⟨(R u128 Z2905 128),Z7191,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨Z334,Z4182,Z334,Z334⟩,⟨(R u57 Z1244 57),Z5177,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2238 u123 123),(R Z6410 u30 30),(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨(R (R Z3235 u47 47) u64 64),Z7439,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u4 Z564 4),Z4520,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1479,(R Z5525 u102 102),Z1479,Z1479⟩,⟨(R u128 Z2483 128),(R Z6666 u116 116),(R u128 Z2483 128),(R u128 Z2483 128)⟩,⟨Z3489,(R (R Z7650 u30 30) u116 116),Z3489,Z3489⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4905 u15 15) u79 79) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1793,(R Z5778 u106 106),Z1793,Z1793⟩,⟨(R u53 Z2729 53),(R Z6978 u46 46),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3715,(R Z7805 u47 47),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R (R Z4075 u15 15) u79 79) u102 102),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1113,(R (R Z5024 u15 15) u79 79),Z1113,Z1113⟩,⟨Z2053,Z6186,Z2053,Z2053⟩,⟨(R u121 Z2934 121),Z7243,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4286 u90 90),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1314 u30 30),(R (R Z5357 u90 90) u102 102),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨(R Z2290 u106 106),(R Z6482 u47 47),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3321,(R Z7475 u46 46),Z3321,Z3321⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z4585 u106 106),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u32 Z1557 32),Z5558,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u128 Z2499 128),Z6758,(R u128 Z2499 128),(R u128 Z2499 128)⟩,⟨Z3550,(R Z7688 u30 30),Z3550,Z3550⟩⟩,⟨⟨(R Z915 u90 90),(R (R (R (R Z4940 u15 15) u79 79) u90 90) u102 102),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u4 Z1834 4),Z5831,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2749 117),Z7038,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3756,(R (R Z7837 u46 46) u47 47),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3806,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z982 4),(R (R Z4962 u15 15) u79 79),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1914 117),Z5974,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2806,(R Z7085 u30 30),Z2806,Z2806⟩⟩,⟨⟨(R u1 Z186 1),(R (R Z4100 u15 15) u79 79),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u87 Z1163 87),(R (R Z5049 u15 15) u79 79),(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨(R u121 Z2126 121),Z6302,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3015 57),Z7301,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4366,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1378,(R Z5411 u90 90),Z1378,Z1378⟩,⟨Z2347,(R (R Z6553 u30 30) u46 46),Z2347,Z2347⟩,⟨Z3384,(R (R Z7528 u30 30) u47 47),Z3384,Z3384⟩⟩,⟨⟨(R u78 Z689 78),Z4651,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u65 Z1694 65),(R Z5675 u102 102),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2611,Z6869,Z2611,Z2611⟩,⟨Z3615,(R Z7736 u30 30),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3868,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u53 Z1033 53),(R (R (R Z4993 u15 15) u79 79) u102 102),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R Z2003 u47 47),Z6046,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨Z2859,(R Z7141 u46 46),Z2859,Z2859⟩⟩,⟨⟨(R Z254 u14 14),Z4130,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u32 Z1202 32),Z5141,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R Z2215 u47 47),(R Z6362 u30 30),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),(R Z7408 u47 47),(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩,⟨⟨Z543,(R Z4491 u102 102),Z543,Z543⟩,⟨(R u124 Z1429 124),Z5481,(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R Z2449 u79 79),(R Z6622 u116 116),(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3441,(R Z7619 u46 46),Z3441,Z3441⟩⟩,⟨⟨Z758,Z4690,Z758,Z758⟩,⟨(R Z1761 u102 102),Z5725,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2678,Z6926,Z2678,Z2678⟩,⟨Z3675,(R (R (R Z7766 u30 30) u47 47) u116 116),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4051 u15 15) u79 79),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1088,(R (R Z5011 u15 15) u79 79),Z1088,Z1088⟩,⟨Z2030,Z6122,Z2030,Z2030⟩,⟨(R u57 Z2917 57),(R Z7200 u116 116),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z341 4),Z4188,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u121 Z1274 121),Z5192,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2242,Z6430,Z2242,Z2242⟩,⟨(R Z3263 u123 123),(R Z7444 u30 30),(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨(R u68 Z580 68),Z4536,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1495,Z5535,Z1495,Z1495⟩,⟨Z2487,(R Z6682 u116 116),Z2487,Z2487⟩,⟨Z3498,Z7661,Z3498,Z3498⟩⟩,⟨⟨Z869,(R (R Z4910 u15 15) u79 79),Z869,Z869⟩,⟨Z1813,Z5789,Z1813,Z1813⟩,⟨(R u53 Z2736 53),(R Z6995 u30 30),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3725,(R (R Z7813 u46 46) u116 116),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4079 u15 15) u79 79),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1117,(R (R Z5029 u15 15) u79 79),Z1117,Z1117⟩,⟨(R Z2078 u102 102),Z6202,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u121 Z2944 121),(R Z7252 u30 30),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4294 u90 90),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1346,(R Z5369 u90 90),Z1346,Z1346⟩,⟨(R (R Z2319 u46 46) u47 47),Z6498,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨Z3337,(R (R Z7483 u46 46) u47 47),Z3337,Z3337⟩⟩,⟨⟨(R u78 Z631 78),Z4592,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u87 Z1590 87),Z5568,(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6781,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3570,Z7699,Z3570,Z3570⟩⟩,⟨⟨(R Z938 u23 23),(R (R (R Z4944 u15 15) u79 79) u90 90),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R u68 Z1848 68),Z5846,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2754 53),Z7044,(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3762,(R (R Z7844 u46 46) u116 116),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3829,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z989 4),(R (R Z4968 u15 15) u79 79),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1936,(R Z5989 u30 30),Z1936,Z1936⟩,⟨(R u53 Z2817 53),Z7112,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z4105 u15 15) u79 79),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u87 Z1172 87),(R (R Z5056 u15 15) u79 79),(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z2145,Z6314,Z2145,Z2145⟩,⟨(R u124 (R (R Z3102 u116 116) u123 123) 124),(R Z7339 u46 46),(R u124 (R (R Z3102 u116 116) u123 123) 124),(R u124 (R (R Z3102 u116 116) u123 123) 124)⟩⟩,⟨⟨Z456,Z4385,Z456,Z456⟩,⟨(R Z1389 u123 123),(R Z5443 u102 102),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R (R Z2395 u102 102) u106 106),(R (R Z6561 u30 30) u116 116),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨Z3412,(R Z7554 u47 47),Z3412,Z3412⟩⟩,⟨⟨(R u78 Z693 78),Z4659,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1706,(R Z5686 u102 102),Z1706,Z1706⟩,⟨Z2634,(R (R Z6878 u46 46) u47 47),Z2634,Z2634⟩,⟨Z3632,(R Z7742 u30 30),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3876,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 (R u87 Z1053 87) 117),(R (R (R Z4997 u15 15) u79 79) u102 102),(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨Z2012,(R Z6061 u30 30),Z2012,Z2012⟩,⟨(R Z2881 u64 64),(R Z7160 u47 47),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R Z277 u102 102),Z4156,(R Z277 u102 102),(R Z277 u102 102)⟩,⟨(R u87 Z1212 87),(R Z5153 u106 106),(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z2220,Z6378,Z2220,Z2220⟩,⟨(R u128 Z3196 128),Z7423,(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4500 u102 102),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1461,Z5494,Z1461,Z1461⟩,⟨(R Z2453 u79 79),(R Z6642 u47 47),(R Z2453 u79 79),(R Z2453 u79 79)⟩,⟨Z3447,Z7637,Z3447,Z3447⟩⟩,⟨⟨(R u78 Z797 78),Z4696,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1765,Z5745,Z1765,Z1765⟩,⟨(R Z2691 u60 60),Z6938,(R Z2691 u60 60),(R Z2691 u60 60)⟩,⟨Z3684,(R Z7787 u46 46),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R (R Z4060 u15 15) u79 79) u90 90),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R Z1101 u30 30),(R (R (R Z5015 u15 15) u79 79) u106 106),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2040,Z6146,Z2040,Z2040⟩,⟨(R u57 Z2922 57),Z7215,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4267 u90 90) u102 102),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u121 Z1280 121),(R (R Z5328 u90 90) u102 102),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2266 u60 60),Z6450,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u128 (R u124 Z3296 124) 128),(R (R Z7450 u30 30) u47 47),(R u128 (R u124 Z3296 124) 128),(R u128 (R u124 Z3296 124) 128)⟩⟩,⟨⟨(R u68 Z587 68),Z4551,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1499,(R Z5542 u106 106),Z1499,Z1499⟩,⟨Z2491,Z6716,Z2491,Z2491⟩,⟨Z3506,(R Z7670 u47 47),Z3506,Z3506⟩⟩,⟨⟨Z887,(R (R Z4914 u15 15) u79 79),Z887,Z887⟩,⟨Z1817,Z5802,Z1817,Z1817⟩,⟨(R u117 Z2740 117),(R Z7023 u46 46),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3730,(R Z7821 u116 116),Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R (R Z4084 u15 15) u79 79) u106 106),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1121,(R (R Z5034 u15 15) u79 79),Z1121,Z1121⟩,⟨(R Z2082 u102 102),(R Z6218 u46 46),(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R u57 Z2953 57),(R Z7270 u116 116),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4306 u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1358,(R (R Z5378 u90 90) u106 106),Z1358,Z1358⟩,⟨Z2325,(R Z6518 u46 46),Z2325,Z2325⟩,⟨Z3352,Z7501,Z3352,Z3352⟩⟩,⟨⟨(R u78 Z635 78),Z4604,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R (R Z1602 u79 79) u96 96),Z5580,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6798,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3585,(R Z7708 u46 46),Z3585,Z3585⟩⟩,⟨⟨(R u87 Z948 87),(R (R (R Z4948 u15 15) u79 79) u90 90),(R u87 Z948 87),(R u87 Z948 87)⟩,⟨(R u68 Z1859 68),Z5856,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2758 53),(R Z7066 u116 116),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3835,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1004 68),(R (R Z4972 u15 15) u79 79),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1948 u46 46),Z6002,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2835 117),Z7122,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4113 u15 15) u79 79),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u87 Z1178 87),(R Z5087 u90 90),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R Z2157 u46 46),Z6330,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7375 u116 116),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z4408,(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨(R Z1393 u123 123),(R Z5450 u102 102),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z2432,Z6582,Z2432,Z2432⟩,⟨Z3418,(R Z7576 u116 116),Z3418,Z3418⟩⟩,⟨⟨(R u78 Z697 78),Z4672,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨Z1723,(R Z5694 u102 102),Z1723,Z1723⟩,⟨(R (R Z2660 u116 116) u123 123),Z6901,(R (R Z2660 u116 116) u123 123),(R (R Z2660 u116 116) u123 123)⟩,⟨Z3641,(R Z7754 u30 30),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3880,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 (R u87 Z1062 87) 117),(R (R (R Z5002 u15 15) u79 79) u106 106),(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨Z2021,Z6078,Z2021,Z2021⟩,⟨(R u128 Z2893 128),Z7180,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R (R Z306 u15 15) u23 23),Z4166,(R (R Z306 u15 15) u23 23),(R (R Z306 u15 15) u23 23)⟩,⟨(R Z1234 u96 96),Z5165,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2228,(R Z6394 u116 116),Z2228,Z2228⟩,⟨Z3211,(R Z7432 u116 116),Z3211,Z3211⟩⟩,⟨⟨(R u4 Z557 4),(R Z4510 u102 102),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1472 u30 30),Z5505,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z6655,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3472,(R Z7643 u30 30),Z3472,Z3472⟩⟩,⟨⟨(R u1 Z828 1),Z4716,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1788,(R Z5759 u106 106),Z1788,Z1788⟩,⟨(R u53 Z2724 53),Z6953,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3707,(R Z7800 u47 47),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4064 u15 15) u79 79),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1105,(R (R (R Z5020 u15 15) u79 79) u106 106),Z1105,Z1105⟩,⟨Z2046,Z6170,Z2046,Z2046⟩,⟨(R u57 Z2929 57),(R Z7228 u30 30),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4277 u90 90),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1309 u30 30),(R (R Z5352 u90 90) u102 102),(R Z1309 u30 30),(R Z1309 u30 30)⟩,⟨(R u124 Z2276 124),Z6466,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u128 (R u124 Z3307 124) 128),(R Z7458 u47 47),(R u128 (R u124 Z3307 124) 128),(R u128 (R u124 Z3307 124) 128)⟩⟩,⟨⟨Z599,(R Z4567 u106 106),Z599,Z599⟩,⟨(R u78 Z1546 78),(R Z5547 u106 106),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2495,Z6734,Z2495,Z2495⟩,⟨Z3531,(R Z7679 u47 47),Z3531,Z3531⟩⟩,⟨⟨Z903,(R (R Z4919 u15 15) u79 79),Z903,Z903⟩,⟨(R u4 Z1827 4),Z5819,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2744 117),(R Z7028 u47 47),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3737,(R (R Z7830 u47 47) u116 116),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4090 u15 15) u79 79),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1125,(R (R Z5038 u15 15) u79 79),Z1125,Z1125⟩,⟨(R u57 Z2091 57),(R Z6253 u30 30),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u124 (R u121 Z2973 121) 124),(R Z7279 u46 46),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4324 u102 102),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1364,(R Z5391 u90 90),Z1364,Z1364⟩,⟨Z2332,(R Z6534 u30 30),Z2332,Z2332⟩,⟨Z3359,(R Z7508 u46 46),Z3359,Z3359⟩⟩,⟨⟨(R u78 Z681 78),Z4624,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u32 Z1623 32),(R Z5656 u102 102),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2576,(R Z6825 u46 46),Z2576,Z2576⟩,⟨Z3591,(R Z7723 u46 46),Z3591,Z3591⟩⟩,⟨⟨Z958,(R (R (R Z4954 u15 15) u79 79) u102 102),Z958,Z958⟩,⟨(R u53 Z1874 53),Z5868,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2762 53),Z7073,(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3799,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u4 Z976 4),(R (R Z4959 u15 15) u79 79),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 Z1909 117),Z5958,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2786 117),(R Z7080 u116 116),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u1 Z180 1),(R (R Z4095 u15 15) u79 79),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u87 Z1158 87),(R (R Z5045 u15 15) u79 79),(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨(R u121 Z2121 121),(R Z6286 u116 116),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3012 57),(R (R Z7288 u46 46) u116 116),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4354,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1372,(R Z5402 u90 90),Z1372,Z1372⟩,⟨Z2344,(R Z6546 u30 30),Z2344,Z2344⟩,⟨Z3378,(R Z7522 u30 30),Z3378,Z3378⟩⟩,⟨⟨(R u78 Z686 78),Z4644,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u1 Z1663 1),(R (R Z5667 u102 102) u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2607 u116 116),Z6857,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3610,(R Z7733 u30 30),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3854,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1023,(R (R Z4978 u15 15) u79 79),Z1023,Z1023⟩,⟨Z1990,(R Z6022 u116 116),Z1990,Z1990⟩,⟨(R u117 Z2846 117),(R Z7131 u30 30),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R Z249 u14 14),(R (R Z4119 u15 15) u79 79),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u32 Z1196 32),(R Z5131 u102 102),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2198,Z6354,Z2198,Z2198⟩,⟨Z3158,Z7399,Z3158,Z3158⟩⟩,⟨⟨Z535,(R Z4484 u102 102),Z535,Z535⟩,⟨(R u32 Z1405 32),(R Z5472 u106 106),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2441,Z6610,Z2441,Z2441⟩,⟨Z3427,(R (R Z7595 u30 30) u116 116),Z3427,Z3427⟩⟩,⟨⟨(R u78 Z702 78),Z4686,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1736,(R Z5704 u102 102),Z1736,Z1736⟩,⟨Z2667,Z6912,Z2667,Z2667⟩,⟨Z3651,(R (R Z7760 u30 30) u47 47),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3885,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1076,(R (R Z5007 u15 15) u79 79),Z1076,Z1076⟩,⟨Z2027,Z6110,Z2027,Z2027⟩,⟨(R Z2908 u116 116),Z7195,(R Z2908 u116 116),(R Z2908 u116 116)⟩⟩,⟨⟨(R u4 Z335 4),Z4185,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u57 Z1245 57),Z5182,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2239 u123 123),Z6418,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R u128 Z3245 128),(R Z7440 u46 46),(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨(R u4 Z566 4),Z4524,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1481,(R Z5526 u102 102),Z1481,Z1481⟩,⟨Z2484,(R Z6673 u46 46),Z2484,Z2484⟩,⟨Z3491,Z7654,Z3491,Z3491⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4906 u15 15) u79 79),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1802,(R Z5782 u106 106),Z1802,Z1802⟩,⟨(R u53 Z2731 53),(R Z6979 u47 47),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3716,(R Z7806 u116 116),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R (R Z4076 u15 15) u79 79) u102 102),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1114,(R (R Z5025 u15 15) u79 79),Z1114,Z1114⟩,⟨Z2062,Z6190,Z2062,Z2062⟩,⟨(R u121 Z2939 121),(R Z7248 u30 30),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4288 u90 90),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1341,(R (R Z5359 u90 90) u102 102),Z1341,Z1341⟩,⟨Z2295,(R Z6486 u116 116),Z2295,Z2295⟩,⟨Z3323,(R Z7476 u47 47),Z3323,Z3323⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R Z4586 u106 106),(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨(R u32 Z1560 32),Z5559,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u128 Z2500 128),Z6773,(R u128 Z2500 128),(R u128 Z2500 128)⟩,⟨Z3563,(R Z7691 u30 30),Z3563,Z3563⟩⟩,⟨⟨(R Z916 u90 90),(R (R (R Z4941 u15 15) u79 79) u90 90),(R Z916 u90 90),(R Z916 u90 90)⟩,⟨(R u4 Z1836 4),Z5837,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2751 117),Z7039,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3758,(R (R Z7838 u46 46) u116 116),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3823,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z984 4),(R (R Z4964 u15 15) u79 79),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1917 117),Z5978,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2807 53),Z7087,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u1 Z192 1),(R (R Z4102 u15 15) u79 79),(R u1 Z192 1),(R u1 Z192 1)⟩,⟨(R u87 Z1164 87),(R (R Z5050 u15 15) u79 79),(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨(R u121 Z2128 121),Z6306,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u128 (R u124 Z3090 124) 128),(R Z7305 u116 116),(R u128 (R u124 Z3090 124) 128),(R u128 (R u124 Z3090 124) 128)⟩⟩,⟨⟨Z436,Z4368,Z436,Z436⟩,⟨Z1379,(R Z5414 u90 90),Z1379,Z1379⟩,⟨(R u78 Z2378 78),(R (R Z6554 u30 30) u46 46),(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨Z3385,(R (R Z7529 u30 30) u116 116),Z3385,Z3385⟩⟩,⟨⟨(R u78 Z690 78),Z4652,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u65 Z1698 65),(R Z5680 u102 102),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2613,(R Z6870 u46 46),Z2613,Z2613⟩,⟨Z3617,(R (R Z7737 u30 30) u46 46),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3873,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u53 Z1041 53),(R (R (R Z4994 u15 15) u79 79) u102 102),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2007,Z6050,Z2007,Z2007⟩,⟨Z2865,Z7146,Z2865,Z2865⟩⟩,⟨⟨(R u78 Z256 78),Z4134,(R u78 Z256 78),(R u78 Z256 78)⟩,⟨(R Z1205 u23 23),Z5147,(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨Z2216,Z6366,Z2216,Z2216⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),Z7412,(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R Z544 u79 79),(R Z4494 u102 102),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u124 Z1430 124),Z5487,(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨(R Z2450 u79 79),Z6630,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3443,(R Z7620 u47 47),Z3443,Z3443⟩⟩,⟨⟨(R u32 Z777 32),Z4691,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R Z1762 u106 106),Z5726,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2679,(R Z6930 u116 116),Z2679,Z2679⟩,⟨Z3677,(R Z7772 u46 46),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4052 u15 15) u79 79),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1097 u30 30),(R (R (R Z5012 u15 15) u79 79) u106 106),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2032,(R Z6129 u30 30),Z2032,Z2032⟩,⟨(R u57 Z2918 57),Z7209,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4254 u90 90),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u121 Z1276 121),(R (R Z5317 u90 90) u106 106),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2243,(R Z6434 u46 46),Z2243,Z2243⟩,⟨(R u128 (R u124 Z3291 124) 128),(R Z7447 u30 30),(R u128 (R u124 Z3291 124) 128),(R u128 (R u124 Z3291 124) 128)⟩⟩,⟨⟨(R u68 Z581 68),Z4540,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1496,Z5536,Z1496,Z1496⟩,⟨(R u128 Z2488 128),(R (R Z6690 u46 46) u47 47),(R u128 Z2488 128),(R u128 Z2488 128)⟩,⟨Z3500,(R Z7663 u46 46),Z3500,Z3500⟩⟩,⟨⟨Z879,(R (R (R Z4911 u15 15) u79 79) u106 106),Z879,Z879⟩,⟨Z1814,Z5796,Z1814,Z1814⟩,⟨(R u117 Z2737 117),(R Z7005 u46 46),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3726,Z7818,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4080 u15 15) u79 79),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1118,(R (R Z5030 u15 15) u79 79),Z1118,Z1118⟩,⟨(R Z2079 u102 102),Z6206,(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R (R u121 Z2945 121) u123 123),(R (R Z7254 u30 30) u47 47),(R (R u121 Z2945 121) u123 123),(R (R u121 Z2945 121) u123 123)⟩⟩,⟨⟨Z384,(R Z4298 u90 90),Z384,Z384⟩,⟨Z1347,(R Z5372 u90 90),Z1347,Z1347⟩,⟨(R Z2320 u46 46),Z6502,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3339,(R (R Z7484 u46 46) u116 116),Z3339,Z3339⟩⟩,⟨⟨(R u78 Z632 78),Z4596,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1592,Z5571,Z1592,Z1592⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6782,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3574,(R Z7701 u46 46),Z3574,Z3574⟩⟩,⟨⟨(R Z940 u23 23),(R (R (R Z4945 u15 15) u79 79) u90 90),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u68 Z1851 68),Z5849,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2755 53),Z7048,(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3763,(R (R (R Z7849 u46 46) u47 47) u116 116),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3830,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z990 4),(R (R (R Z4969 u15 15) u79 79) u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1937,(R Z5990 u30 30),Z1937,Z1937⟩,⟨(R u53 Z2818 53),(R Z7114 u46 46),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z4106 u15 15) u79 79),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u87 Z1175 87),(R (R Z5076 u90 90) u102 102),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2150,Z6318,Z2150,Z2150⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7353 u30 30),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R Z461 u14 14),Z4389,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R Z1390 u123 123),(R Z5446 u102 102),(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨Z2428,(R (R Z6562 u30 30) u116 116),Z2428,Z2428⟩,⟨Z3413,(R Z7555 u116 116),Z3413,Z3413⟩⟩,⟨⟨(R u78 Z694 78),Z4660,(R u78 Z694 78),(R u78 Z694 78)⟩,⟨Z1712,(R Z5687 u102 102),Z1712,Z1712⟩,⟨Z2635,Z6884,Z2635,Z2635⟩,⟨Z3633,(R (R Z7744 u30 30) u46 46),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3877,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1056 117),(R (R (R Z4998 u15 15) u79 79) u102 102),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2014,(R Z6062 u30 30),Z2014,Z2014⟩,⟨(R Z2883 u64 64),(R (R Z7167 u46 46) u47 47),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z281,Z4158,Z281,Z281⟩,⟨(R u87 Z1215 87),(R Z5156 u106 106),(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨Z2222,Z6382,Z2222,Z2222⟩,⟨(R u128 Z3199 128),Z7428,(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4506 u102 102),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1469 u30 30),Z5498,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2454,(R Z6646 u116 116),Z2454,Z2454⟩,⟨Z3469,(R Z7639 u46 46),Z3469,Z3469⟩⟩,⟨⟨(R u78 Z799 78),Z4702,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1771,Z5749,Z1771,Z1771⟩,⟨(R Z2692 u60 60),Z6940,(R Z2692 u60 60),(R Z2692 u60 60)⟩,⟨Z3690,(R (R Z7791 u46 46) u47 47),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),(R (R Z4061 u15 15) u79 79),(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R Z1102 u30 30),(R (R (R Z5016 u15 15) u79 79) u106 106),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2041,Z6150,Z2041,Z2041⟩,⟨(R u57 Z2926 57),(R Z7217 u30 30),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4268 u90 90) u102 102),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R Z1282 u90 90),(R Z5332 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2267 u60 60),(R Z6453 u30 30),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u128 (R u124 Z3301 124) 128),(R (R Z7451 u30 30) u116 116),(R u128 (R u124 Z3301 124) 128),(R u128 (R u124 Z3301 124) 128)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4556 u106 106),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u78 Z1534 78),(R Z5543 u106 106),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R u128 Z2492 128),Z6719,(R u128 Z2492 128),(R u128 Z2492 128)⟩,⟨Z3524,(R Z7674 u46 46),Z3524,Z3524⟩⟩,⟨⟨Z888,(R (R Z4915 u15 15) u79 79),Z888,Z888⟩,⟨Z1818,Z5809,Z1818,Z1818⟩,⟨(R u117 Z2741 117),(R Z7024 u47 47),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3732,(R Z7824 u47 47),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4086 u15 15) u79 79),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1122,(R (R Z5035 u15 15) u79 79),Z1122,Z1122⟩,⟨Z2083,(R Z6222 u47 47),Z2083,Z2083⟩,⟨(R u57 Z2954 57),Z7272,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4310 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1359,(R (R Z5381 u90 90) u106 106),Z1359,Z1359⟩,⟨Z2326,(R Z6522 u47 47),Z2326,Z2326⟩,⟨Z3353,(R Z7502 u30 30),Z3353,Z3353⟩⟩,⟨⟨(R Z651 u79 79),Z4608,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u32 Z1611 32),Z5583,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6800,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3586,(R Z7715 u47 47),Z3586,Z3586⟩⟩,⟨⟨(R u87 Z950 87),(R (R (R Z4950 u15 15) u79 79) u90 90),(R u87 Z950 87),(R u87 Z950 87)⟩,⟨(R u68 Z1862 68),Z5859,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2759 53),Z7070,(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3837,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1008 68),(R (R Z4973 u15 15) u79 79),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1949 u46 46),Z6006,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 (R u87 Z2836 87) 117),Z7123,(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4114 u15 15) u79 79),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u87 Z1179 87),(R Z5090 u102 102),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R Z2159 u46 46),(R Z6334 u46 46),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7384 u46 46),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z493,Z4414,Z493,Z493⟩,⟨Z1394,(R Z5453 u102 102),Z1394,Z1394⟩,⟨Z2433,(R Z6586 u46 46),Z2433,Z2433⟩,⟨Z3420,(R Z7578 u30 30),Z3420,Z3420⟩⟩,⟨⟨(R u78 Z698 78),Z4674,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1726,(R Z5696 u102 102),Z1726,Z1726⟩,⟨(R (R Z2661 u116 116) u123 123),Z6902,(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩,⟨Z3642,(R (R Z7755 u30 30) u46 46),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3881,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 (R u87 Z1064 87) 117),(R (R Z5003 u15 15) u79 79),(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨Z2023,Z6082,Z2023,Z2023⟩,⟨(R u128 Z2894 128),(R Z7186 u116 116),(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R u87 Z317 87),Z4170,(R u87 Z317 87),(R u87 Z317 87)⟩,⟨Z1235,Z5168,Z1235,Z1235⟩,⟨Z2230,Z6402,Z2230,Z2230⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7434 u30 30),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4511 u102 102),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1474,Z5508,Z1474,Z1474⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R Z6658 u46 46),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3477,(R Z7646 u30 30),Z3477,Z3477⟩⟩,⟨⟨Z833,Z4720,Z833,Z833⟩,⟨Z1789,(R Z5760 u106 106),Z1789,Z1789⟩,⟨(R u53 Z2725 53),Z6965,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3710,(R Z7801 u116 116),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R Z4066 u15 15) u79 79),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1107,(R (R Z5021 u15 15) u79 79),Z1107,Z1107⟩,⟨Z2047,Z6174,Z2047,Z2047⟩,⟨(R u121 Z2931 121),Z7232,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4280 u90 90),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1310 u30 30),(R (R (R Z5353 u90 90) u102 102) u106 106),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R u124 Z2278 124),Z6470,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u128 (R Z3314 u96 96) 128),Z7462,(R u128 (R Z3314 u96 96) 128),(R u128 (R Z3314 u96 96) 128)⟩⟩,⟨⟨Z618,(R Z4572 u106 106),Z618,Z618⟩,⟨(R (R Z1548 u90 90) u96 96),(R Z5550 u106 106),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u128 Z2496 128),Z6740,(R u128 Z2496 128),(R u128 Z2496 128)⟩,⟨Z3533,(R Z7680 u116 116),Z3533,Z3533⟩⟩,⟨⟨(R Z911 u90 90),(R (R Z4920 u15 15) u79 79),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R u4 Z1828 4),Z5822,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2745 117),(R Z7029 u116 116),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3738,(R Z7833 u46 46),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4091 u15 15) u79 79),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1126,(R (R Z5040 u15 15) u79 79),Z1126,Z1126⟩,⟨(R u57 Z2093 57),(R Z6254 u30 30),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u124 (R u121 Z2974 121) 124),(R Z7280 u47 47),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4332 u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1367,(R Z5393 u90 90),Z1367,Z1367⟩,⟨Z2334,(R Z6537 u30 30),Z2334,Z2334⟩,⟨Z3372,(R Z7510 u116 116),Z3372,Z3372⟩⟩,⟨⟨(R u78 Z682 78),Z4626,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R Z5657 u102 102),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨Z2581,Z6833,Z2581,Z2581⟩,⟨Z3593,(R Z7724 u47 47),Z3593,Z3593⟩⟩,⟨⟨(R u87 Z961 87),(R (R Z4955 u15 15) u79 79),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R u53 Z1879 53),(R Z5914 u30 30),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2763 53),Z7076,(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3800,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u4 Z978 4),(R (R Z4960 u15 15) u79 79),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 Z1911 117),Z5962,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2788 117),Z7083,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u1 Z181 1),(R (R Z4096 u15 15) u79 79),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u87 Z1160 87),(R (R Z5046 u15 15) u79 79),(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨(R u121 Z2123 121),Z6294,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3013 57),Z7293,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4356,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1373,(R Z5404 u90 90),Z1373,Z1373⟩,⟨Z2345,(R Z6549 u30 30),Z2345,Z2345⟩,⟨Z3380,(R Z7525 u30 30),Z3380,Z3380⟩⟩,⟨⟨(R u78 Z687 78),Z4648,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u65 Z1689 65),(R (R Z5668 u102 102) u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2608 u116 116),(R Z6859 u46 46),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3613,(R Z7734 u30 30),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3861,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u53 Z1030 53),(R (R (R Z4991 u15 15) u79 79) u102 102),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R Z1998 u47 47),Z6034,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u117 (R u87 Z2847 87) 117),(R Z7132 u30 30),(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩⟩,⟨⟨(R Z250 u14 14),(R (R Z4120 u15 15) u79 79),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u32 Z1197 32),(R Z5133 u102 102),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R Z2210 u47 47),Z6358,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7401 u30 30),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R Z540 u79 79),(R Z4488 u102 102),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u32 Z1406 32),Z5476,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2444,(R Z6614 u46 46),Z2444,Z2444⟩,⟨Z3428,Z7599,Z3428,Z3428⟩⟩,⟨⟨(R u78 Z703 78),Z4687,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1741,(R Z5713 u106 106),Z1741,Z1741⟩,⟨Z2670,(R Z6914 u47 47),Z2670,Z2670⟩,⟨Z3671,(R (R (R Z7763 u30 30) u46 46) u47 47),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3886,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1079,(R (R Z5008 u15 15) u79 79),Z1079,Z1079⟩,⟨Z2028,Z6114,Z2028,Z2028⟩,⟨(R u57 Z2914 57),Z7196,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z339 4),Z4186,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u57 Z1248 57),Z5186,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2240 u123 123),Z6422,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨(R u128 Z3246 128),(R Z7441 u47 47),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨(R u68 Z574 68),Z4528,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1485,(R Z5528 u102 102),Z1485,Z1485⟩,⟨Z2485,(R Z6674 u46 46),Z2485,Z2485⟩,⟨Z3493,(R Z7656 u46 46),Z3493,Z3493⟩⟩,⟨⟨Z859,(R (R Z4907 u15 15) u79 79),Z859,Z859⟩,⟨Z1805,(R Z5785 u106 106),Z1805,Z1805⟩,⟨(R u53 Z2732 53),Z6986,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3719,(R Z7810 u116 116),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4077 u15 15) u79 79),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1115,(R (R Z5027 u15 15) u79 79),Z1115,Z1115⟩,⟨Z2066,(R Z6193 u30 30),Z2066,Z2066⟩,⟨(R u121 Z2942 121),(R Z7249 u30 30),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4290 u90 90),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1342,(R (R Z5362 u90 90) u102 102),Z1342,Z1342⟩,⟨(R (R Z2316 u46 46) u47 47),(R Z6493 u30 30),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨Z3325,(R Z7477 u116 116),Z3325,Z3325⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R Z4587 u106 106),(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨Z1566,Z5564,Z1566,Z1566⟩,⟨Z2502,Z6779,Z2502,Z2502⟩,⟨Z3566,(R (R Z7693 u30 30) u46 46),Z3566,Z3566⟩⟩,⟨⟨Z917,(R (R (R (R Z4942 u15 15) u79 79) u90 90) u106 106),Z917,Z917⟩,⟨(R u4 Z1837 4),Z5839,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2752 117),Z7042,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3759,(R (R Z7840 u47 47) u116 116),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3826,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z986 4),(R (R Z4965 u15 15) u79 79),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1919 u102 102),Z5982,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u53 Z2808 53),Z7107,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z4103 u15 15) u79 79),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u87 Z1165 87),(R (R Z5052 u15 15) u79 79),(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨(R Z2131 u106 106),(R Z6309 u30 30),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u128 (R u124 Z3091 124) 128),Z7308,(R u128 (R u124 Z3091 124) 128),(R u128 (R u124 Z3091 124) 128)⟩⟩,⟨⟨Z440,(R Z4373 u102 102),Z440,Z440⟩,⟨Z1381,(R Z5419 u102 102),Z1381,Z1381⟩,⟨(R u78 Z2384 78),(R (R Z6557 u30 30) u47 47),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3386,(R Z7535 u46 46),Z3386,Z3386⟩⟩,⟨⟨(R u78 Z691 78),Z4656,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u65 Z1700 65),(R Z5681 u102 102),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2622,(R Z6871 u47 47),Z2622,Z2622⟩,⟨Z3619,(R (R Z7738 u30 30) u47 47),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3874,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u53 Z1043 53),(R (R (R Z4995 u15 15) u79 79) u102 102),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2008,Z6054,Z2008,Z2008⟩,⟨Z2878,(R Z7148 u46 46),Z2878,Z2878⟩⟩,⟨⟨(R u78 Z262 78),(R Z4142 u102 102),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u87 Z1209 87),(R Z5148 u106 106),(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨Z2217,Z6370,Z2217,Z2217⟩,⟨(R (R Z3183 u30 30) u46 46),Z7417,(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩,⟨⟨(R Z545 u79 79),(R Z4497 u102 102),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R (R Z1441 u90 90) u96 96),Z5492,(R (R Z1441 u90 90) u96 96),(R (R Z1441 u90 90) u96 96)⟩,⟨(R Z2451 u79 79),Z6634,(R Z2451 u79 79),(R Z2451 u79 79)⟩,⟨Z3445,(R (R Z7627 u46 46) u47 47),Z3445,Z3445⟩⟩,⟨⟨(R u32 Z778 32),Z4692,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R (R Z1763 u102 102) u106 106),Z5732,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2689,Z6933,Z2689,Z2689⟩,⟨Z3682,(R Z7783 u46 46),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R (R Z4057 u15 15) u79 79) u90 90),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1098 u30 30),(R (R (R Z5013 u15 15) u79 79) u106 106),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2033,(R Z6130 u30 30),Z2033,Z2033⟩,⟨(R u57 Z2920 57),Z7210,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4256 u90 90),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u121 Z1277 121),(R Z5323 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2255,(R Z6438 u47 47),Z2255,Z2255⟩,⟨(R u128 Z3293 128),(R Z7448 u30 30),(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩,⟨⟨(R u68 Z583 68),Z4548,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1497,Z5538,Z1497,Z1497⟩,⟨Z2489,(R (R Z6694 u46 46) u116 116),Z2489,Z2489⟩,⟨Z3501,(R Z7665 u116 116),Z3501,Z3501⟩⟩,⟨⟨Z882,(R (R Z4912 u15 15) u79 79),Z882,Z882⟩,⟨Z1815,Z5798,Z1815,Z1815⟩,⟨(R u117 Z2738 117),(R Z7013 u47 47),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3727,(R Z7819 u46 46),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R (R Z4081 u15 15) u79 79) u106 106),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1119,(R (R Z5031 u15 15) u79 79),Z1119,Z1119⟩,⟨(R Z2080 u102 102),Z6210,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u57 Z2951 57),Z7259,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z387,(R Z4299 u90 90),Z387,Z387⟩,⟨Z1348,(R (R Z5373 u90 90) u106 106),Z1348,Z1348⟩,⟨Z2322,Z6506,Z2322,Z2322⟩,⟨Z3341,Z7495,Z3341,Z3341⟩⟩,⟨⟨(R u78 Z633 78),Z4600,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u87 Z1594 87),Z5573,(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6785,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3575,(R Z7703 u116 116),Z3575,Z3575⟩⟩,⟨⟨Z941,(R (R (R Z4946 u15 15) u79 79) u90 90),Z941,Z941⟩,⟨(R u68 Z1853 68),Z5852,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2756 53),(R Z7051 u116 116),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3831,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z999 68),(R (R Z4970 u15 15) u79 79),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z1945 u46 46),Z5994,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2820 53),(R Z7115 u47 47),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4107 u15 15) u79 79),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u87 Z1176 87),(R Z5080 u90 90),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2151,Z6322,Z2151,Z2151⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7354 u30 30),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R Z462 u14 14),Z4398,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R Z1391 u123 123),(R Z5448 u102 102),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨Z2429,Z6570,Z2429,Z2429⟩,⟨Z3415,(R (R Z7562 u46 46) u116 116),Z3415,Z3415⟩⟩,⟨⟨(R u78 Z695 78),Z4668,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1717,(R Z5689 u102 102),Z1717,Z1717⟩,⟨Z2639,Z6895,Z2639,Z2639⟩,⟨Z3635,(R (R Z7745 u30 30) u47 47),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3878,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1058 117),(R (R (R Z5000 u15 15) u79 79) u102 102),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2016,Z6070,Z2016,Z2016⟩,⟨(R Z2884 u64 64),(R (R Z7168 u46 46) u116 116),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R (R Z302 u15 15) u23 23),Z4162,(R (R Z302 u15 15) u23 23),(R (R Z302 u15 15) u23 23)⟩,⟨(R u87 Z1218 87),Z5158,(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨Z2224,(R Z6386 u46 46),Z2224,Z2224⟩,⟨(R u128 Z3200 128),(R Z7430 u46 46),(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4508 u102 102),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1470 u30 30),Z5501,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2472,Z6653,Z2472,Z2472⟩,⟨Z3470,(R Z7640 u47 47),Z3470,Z3470⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z4704,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1782,(R Z5755 u106 106),Z1782,Z1782⟩,⟨(R u53 Z2721 53),(R Z6942 u46 46),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3692,(R (R Z7794 u47 47) u116 116),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4062 u15 15) u79 79),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1103,(R (R (R Z5017 u15 15) u79 79) u106 106),Z1103,Z1103⟩,⟨Z2042,(R Z6154 u46 46),Z2042,Z2042⟩,⟨(R u57 Z2927 57),Z7220,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4272 u90 90),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1296,(R Z5336 u90 90),Z1296,Z1296⟩,⟨(R Z2268 u60 60),(R Z6454 u30 30),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u128 (R u124 Z3302 124) 128),Z7455,(R u128 (R u124 Z3302 124) 128),(R u128 (R u124 Z3302 124) 128)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4560 u106 106),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1535,(R Z5544 u106 106),Z1535,Z1535⟩,⟨Z2493,Z6725,Z2493,Z2493⟩,⟨Z3527,(R Z7675 u47 47),Z3527,Z3527⟩⟩,⟨⟨Z890,(R (R Z4916 u15 15) u79 79),Z890,Z890⟩,⟨(R u4 Z1822 4),Z5817,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2742 117),(R Z7025 u116 116),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3733,(R Z7825 u116 116),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4088 u15 15) u79 79),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1123,(R (R Z5036 u15 15) u79 79),Z1123,Z1123⟩,⟨(R u57 Z2086 57),(R Z6226 u116 116),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2955 57),Z7273,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4312 u90 90),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1362,(R Z5383 u90 90),Z1362,Z1362⟩,⟨Z2328,(R Z6526 u116 116),Z2328,Z2328⟩,⟨Z3355,Z7504,Z3355,Z3355⟩⟩,⟨⟨(R u78 Z679 78),Z4616,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u32 Z1612 32),Z5586,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6812,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3587,(R Z7719 u46 46),Z3587,Z3587⟩⟩,⟨⟨(R u87 Z954 87),(R (R (R Z4951 u15 15) u79 79) u90 90),(R u87 Z954 87),(R u87 Z954 87)⟩,⟨(R Z1865 u116 116),Z5862,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u53 Z2760 53),Z7071,(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3839,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1010 68),(R (R Z4974 u15 15) u79 79),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1950 u46 46),Z6010,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 Z2843 117),(R Z7124 u46 46),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z225,(R (R Z4115 u15 15) u79 79),Z225,Z225⟩,⟨(R u87 Z1180 87),Z5101,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R Z2161 u46 46),(R Z6338 u47 47),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7386 u116 116),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R Z514 u15 15),(R Z4472 u102 102),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u32 Z1395 32),Z5462,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2435,(R Z6594 u116 116),Z2435,Z2435⟩,⟨Z3422,Z7582,Z3422,Z3422⟩⟩,⟨⟨(R u78 Z699 78),Z4676,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1729,(R Z5697 u102 102),Z1729,Z1729⟩,⟨(R Z2662 u116 116),Z6909,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3644,(R (R Z7756 u30 30) u47 47),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3882,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 (R u87 Z1065 87) 117),(R (R Z5004 u15 15) u79 79),(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨Z2024,(R Z6086 u46 46),Z2024,Z2024⟩,⟨(R u128 Z2899 128),Z7188,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R u87 Z323 87),Z4174,(R u87 Z323 87),(R u87 Z323 87)⟩,⟨(R u57 Z1239 57),Z5171,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2233,Z6406,Z2233,Z2233⟩,⟨(R Z3233 u64 64),Z7435,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4512 u102 102),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1476,(R Z5521 u102 102),Z1476,Z1476⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6661 u47 47),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3481,(R (R Z7648 u30 30) u46 46),Z3481,Z3481⟩⟩,⟨⟨(R u65 Z840 65),Z4730,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1790,(R Z5770 u106 106),Z1790,Z1790⟩,⟨(R u53 Z2726 53),(R Z6968 u47 47),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3712,Z7803,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z4068 u15 15) u79 79),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1108,(R (R Z5022 u15 15) u79 79),Z1108,Z1108⟩,⟨Z2050,Z6178,Z2050,Z2050⟩,⟨(R u121 Z2932 121),(R Z7238 u30 30),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4281 u90 90),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1311 u30 30),(R (R Z5355 u90 90) u102 102),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R u124 Z2285 124),Z6474,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨Z3317,(R Z7464 u46 46),Z3317,Z3317⟩⟩,⟨⟨Z619,(R Z4576 u106 106),Z619,Z619⟩,⟨Z1553,Z5552,Z1553,Z1553⟩,⟨(R u128 Z2497 128),Z6742,(R u128 Z2497 128),(R u128 Z2497 128)⟩,⟨Z3534,(R (R Z7682 u46 46) u47 47),Z3534,Z3534⟩⟩,⟨⟨Z913,(R (R (R Z4937 u15 15) u79 79) u90 90),Z913,Z913⟩,⟨(R u4 Z1831 4),Z5824,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2747 117),(R (R Z7031 u46 46) u47 47),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3739,(R Z7834 u47 47),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4092 u15 15) u79 79),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1127,(R (R Z5041 u15 15) u79 79),Z1127,Z1127⟩,⟨(R u57 Z2095 57),Z6262,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2977 121),(R Z7281 u116 116),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4340,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1368,(R Z5396 u90 90),Z1368,Z1368⟩,⟨Z2336,(R Z6538 u30 30),Z2336,Z2336⟩,⟨Z3373,Z7514,Z3373,Z3373⟩⟩,⟨⟨(R u78 Z683 78),Z4628,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),(R Z5662 u102 102),(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨Z2582,(R Z6839 u30 30),Z2582,Z2582⟩,⟨Z3594,(R (R Z7727 u46 46) u47 47),Z3594,Z3594⟩⟩,⟨⟨Z967,(R (R (R Z4956 u15 15) u79 79) u106 106),Z967,Z967⟩,⟨(R u53 Z1885 53),(R Z5915 u30 30),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2780 117),Z7077,(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3794⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31881 ok31881)
