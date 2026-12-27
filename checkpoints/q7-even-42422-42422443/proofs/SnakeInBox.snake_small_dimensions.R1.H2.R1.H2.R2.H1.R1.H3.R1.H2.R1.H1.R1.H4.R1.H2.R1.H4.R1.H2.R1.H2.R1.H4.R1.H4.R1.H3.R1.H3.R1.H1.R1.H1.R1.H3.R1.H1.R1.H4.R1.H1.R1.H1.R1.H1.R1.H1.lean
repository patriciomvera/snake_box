import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s38209 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375445) (lf 990893083023835156) (lf 90117)) (node (lf 2617548835) (lf 15435874332) (lf 882808893406216248) (lf 2617548835)) (node (lf 4228325409) (lf 113262180548666) (lf 4228325409) (lf 4228325409)) (node (lf 128108608413863) (lf 1022425979412856888) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1646737) (lf 3539327) (lf 882808891124514838) (lf 1646737)) (node (lf 15637881001) (lf 9371900839435329765406) (lf 8560262135479863541828) (lf 15637881001)) (node (lf 5973286981) (lf 138552290541646) (lf 5973286981) (lf 5973286981)) (node (lf 679987) (lf 639588118269378572) (lf 679987) (lf 679987))) (node (node (lf 3288473613) (lf 1035926877187244039) (lf 118757591335000) (lf 3288473613)) (node (lf 1450033) (lf 810743594062610478) (lf 1450033) (lf 1450033)) (node (lf 14295916739) (lf 1022413881966198798) (lf 14295916739) (lf 14295916739)) (node (lf 14093884496544902529118) (lf 8560145011103226118156) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 5972893717) (lf 86867458637852) (lf 855787294299766820) (lf 5972893717)) (node (lf 101716906541208) (lf 9371900851529957670964) (lf 101716906541208) (lf 101716906541208)) (node (lf 12765696389844703002698) (lf 16846127258) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3195173) (lf 7305766415188206534670) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1597573) (lf 3539291) (lf 882786896194338836) (lf 1597573)) (node (lf 99517145063587) (lf 783713200205316126) (lf 891813886658396216) (lf 99517145063587)) (node (lf 14161633475) (lf 138550948364346) (lf 14161633475) (lf 14161633475)) (node (lf 15638241481) (lf 15235514556) (lf 15638241481) (lf 15638241481))) (node (node (lf 11476885643) (lf 1089564) (lf 747685509408800800) (lf 11476885643)) (node (lf 1417261) (lf 138549069316126) (lf 1417261) (lf 1417261)) (node (lf 6107521035) (lf 1144031961552732246) (lf 6107521035) (lf 6107521035)) (node (lf 1728691) (lf 8559964867118130970636) (lf 1728691) (lf 1728691))) (node (node (lf 10403094675) (lf 1026922978548154426) (lf 792721500716531744) (lf 10403094675)) (node (lf 3959873587) (lf 102266258800686) (lf 3959873587) (lf 3959873587)) (node (lf 121510599237829) (lf 1022407285298987028) (lf 121510599237829) (lf 121510599237829)) (node (lf 3195139) (lf 693636815516778510) (lf 3195139) (lf 3195139))) (node (node (lf 102815008776331) (lf 1035926877187244060) (lf 1153022670817132582) (lf 102815008776331)) (node (lf 105015911276699) (lf 954865381221548086) (lf 105015911276699) (lf 105015911276699)) (node (lf 69825364418639) (lf 1022435873407041568) (lf 69825364418639) (lf 69825364418639)) (node (lf 3457327) (lf 1153040261392826382) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1351813) (lf 3309929) (lf 855768601662570518) (lf 1351813)) (node (lf 56628540203047) (lf 927828389891850270) (lf 972885284268736580) (lf 56628540203047)) (node (lf 125908377247941) (lf 1035940071327088716) (lf 125908377247941) (lf 125908377247941)) (node (lf 2056395) (lf 124807723745348) (lf 2056395) (lf 2056395))) (node (node (lf 112711552868493) (lf 10603446277) (lf 140748629688358) (lf 112711552868493)) (node (lf 103915728511117) (lf 7600896322462261133356) (lf 103915728511117) (lf 103915728511117)) (node (lf 121509793849485) (lf 9372081021903331885156) (lf 121509793849485) (lf 121509793849485)) (node (lf 8523800679) (lf 7010483400919983849484) (lf 8523800679) (lf 8523800679))) (node (node (lf 83418980840614172431630340) (lf 14228168788) (lf 120958896832544) (lf 83418980840614172431630340)) (node (lf 101716973740197) (lf 963865983809404974) (lf 101716973740197) (lf 101716973740197)) (node (lf 52232775721031) (lf 137999045279766) (lf 52232775721031) (lf 52232775721031)) (node (lf 3260685) (lf 846764700405596174) (lf 3260685) (lf 3260685))) (node (node (lf 52229017165847) (lf 102260621656092) (lf 846777896827027504) (lf 52229017165847)) (node (lf 138551150149804) (lf 13825065014) (lf 138551150149804) (lf 138551150149804)) (node (lf 1859683) (lf 1044959919126413348) (lf 1859683) (lf 1859683)) (node (lf 3391803) (lf 1153003977911222292) (lf 3391803) (lf 3391803)))) (node (node (node (lf 598033) (lf 3449251) (lf 6789149499130388987926) (lf 598033)) (node (lf 7046766631) (lf 7896125284738862252062) (lf 1153029269497610302) (lf 7046766631)) (node (lf 127008023060679) (lf 9298113889528636407886) (lf 127008023060679) (lf 127008023060679)) (node (lf 17248886961) (lf 17181728848) (lf 17248886961) (lf 17248886961))) (node (node (lf 113811198713999) (lf 11543814188) (lf 118759873527896) (lf 113811198713999)) (node (lf 91277957943849737030778894) (lf 954857685043019820) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 13893189774) (lf 1022424876948422668) (lf 13893189774) (lf 13893189774)) (node (lf 2056379) (lf 7231952416195958210572) (lf 2056379) (lf 2056379))) (node (node (lf 84023517546408279781031942) (lf 15435874309) (lf 972865486348484640) (lf 84023517546408279781031942)) (node (lf 9002857885867424645268) (lf 12080037940) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1108004270019068054) (lf 124805308432416) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3326231) (lf 792711605111881742) (lf 3326231) (lf 3326231))) (node (node (lf 87421577519247) (lf 963886874261880860) (lf 1044938479454978096) (lf 87421577519247)) (node (lf 69823216705583) (lf 138546787336246) (lf 69823216705583) (lf 69823216705583)) (node (lf 134705812644037) (lf 138001327194160) (lf 134705812644037) (lf 134705812644037)) (node (lf 3342661) (lf 7969714097152671875092) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 155655) (lf 3424599) (lf 972880883537870868) (lf 155655)) (node (lf 12013838499) (lf 1144052852273938460) (lf 120958897029176) (lf 12013838499)) (node (lf 175926021652528) (lf 9371900854828492554298) (lf 175926021652528) (lf 175926021652528)) (node (lf 1044962122311188646) (lf 124806918553656) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 7379454317793767374980) (lf 98964972404764) (lf 140750106050582) (lf 7379454317793767374980)) (node (lf 3959808043) (lf 9371909846634584522782) (lf 140750776565830) (lf 3959808043)) (node (lf 7047159881) (lf 117661971955796) (lf 7047159881) (lf 7047159881)) (node (lf 2007267) (lf 6051198665889813790732) (lf 2007267) (lf 2007267))) (node (node (lf 5436219409) (lf 12080701492) (lf 17181671578) (lf 5436219409)) (node (lf 11215841098488869093392) (lf 918829986595913774) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 963886882651390098) (lf 1022421578547707918) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 115457101795695841518534718) (lf 1153030365653811212) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10268893333) (lf 94561624227868) (lf 990899681167441956) (lf 10268893333)) (node (lf 11585104751532957909034) (lf 12080332852) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 12765696389844703002698) (lf 17181728922) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3326245) (lf 1153025967741452302) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1335435) (lf 3342687) (lf 1153029266679037972) (lf 1335435)) (node (lf 125906229436579) (lf 7895990176750040891422) (lf 101161378644024) (lf 125906229436579)) (node (lf 55530505183301) (lf 7896134317226884448332) (lf 55530505183301) (lf 55530505183301)) (node (lf 893027) (lf 127555966140515) (lf 893027) (lf 893027))) (node (node (lf 15944059559947) (lf 774706006386376734) (lf 855771900465889312) (lf 15944059559947)) (node (lf 11068532859376786292772) (lf 8486285994806401679404) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 13893198019) (lf 138552827412566) (lf 13893198019) (lf 13893198019)) (node (lf 8389566549) (lf 792718206208180236) (lf 8389566549) (lf 8389566549))) (node (node (lf 12013723795) (lf 12483354682) (lf 1153018272367902752) (lf 12013723795)) (node (lf 12148170915) (lf 8486421103894734667822) (lf 12148170915) (lf 12148170915)) (node (lf 134704738771093) (lf 1022421578950361108) (lf 134704738771093) (lf 134704738771093)) (node (lf 3482023) (lf 7969669057857863204878) (lf 3482023) (lf 3482023))) (node (node (lf 102265185853578) (lf 112155286749212) (lf 972880884745830438) (lf 102265185853578)) (node (lf 9224227824150620029082) (lf 1135009369000722486) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12913288357382577569822) (lf 1044959918857977888) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3375413) (lf 140747018584078) (lf 3375413) (lf 3375413)))) (node (node (node (lf 319495) (lf 3457387) (lf 6125039690877872898070) (lf 319495)) (node (lf 96218610196643) (lf 10603642910) (lf 140750777450566) (lf 96218610196643)) (node (lf 8412670172895966150788) (lf 125358016593996) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8389501029) (lf 1044959921273897028) (lf 8389501029) (lf 8389501029))) (node (node (lf 918828891447050372) (lf 1134993975837704197) (lf 120958091477040) (lf 918828891447050372)) (node (lf 846773498580123788) (lf 9297996777246626889772) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 120960038027404) (lf 139654889193596) (lf 120960038027404) (lf 120960038027404)) (node (lf 7986798647) (lf 1153009474932572172) (lf 7986798647) (lf 7986798647))) (node (node (lf 117110136316053) (lf 14362001413) (lf 855771895499833376) (lf 117110136316053)) (node (lf 103916265447589) (lf 9371909855430677545006) (lf 103916265447589) (lf 103916265447589)) (node (lf 52232641372183) (lf 103364160151574) (lf 52232641372183) (lf 52232641372183)) (node (lf 3260687) (lf 8560009904213916385294) (lf 3260687) (lf 3260687))) (node (node (lf 34636696838159) (lf 954875276826345500) (lf 7969822198936891752496) (lf 34636696838159)) (node (lf 4228341791) (lf 116554273030198) (lf 4228341791) (lf 4228341791)) (node (lf 811043) (lf 103365233893414) (lf 811043) (lf 811043)) (node (lf 3522875) (lf 828747003764080660) (lf 3522875) (lf 3522875)))) (node (node (node (lf 79791760605869320014184452) (lf 3391869) (lf 1153012774138593302) (lf 79791760605869320014184452)) (node (lf 3825606697) (lf 9298077834343338311710) (lf 104459913527358) (lf 3825606697)) (node (lf 127008023109831) (lf 8486466157483194499150) (lf 127008023109831) (lf 127008023109831)) (node (lf 2097328) (lf 140752723837016) (lf 2097328) (lf 2097328))) (node (node (lf 113811198828687) (lf 810743599364210734) (lf 104463940059198) (lf 113811198828687)) (node (lf 105015240155303) (lf 117659287601196) (lf 105015240155303) (lf 105015240155303)) (node (lf 12396576851988690042896) (lf 124809334849548) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 208915598884980) (lf 1153022669072302092) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 711652314142883974) (lf 1144040758250029158) (lf 120957017243680) (lf 711652314142883974)) (node (lf 31339772698647) (lf 102266661453876) (lf 31339772698647) (lf 31339772698647)) (node (lf 1777753) (lf 124806382174256) (lf 1777753) (lf 1777753)) (node (lf 3473693) (lf 7010591488410552565774) (lf 3473693) (lf 3473693))) (node (node (lf 720663361889681550) (lf 117653784674332) (lf 990896383437815856) (lf 720663361889681550)) (node (lf 69823216672799) (lf 1144040757645852726) (lf 69823216672799) (lf 69823216672799)) (node (lf 1099005867797004484) (lf 124806381568048) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3260743) (lf 990882087907393556) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 286731) (lf 3277145) (lf 140750106034196) (lf 286731)) (node (lf 1351717) (lf 7600833264370896437278) (lf 7969849224932702535736) (lf 1351717)) (node (lf 1597507) (lf 9298122885732774887482) (lf 1597507) (lf 1597507)) (node (lf 57731273498665) (lf 124807321976894) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 5033287691) (lf 112159246352412) (lf 891795195900248086) (lf 5033287691)) (node (lf 11611234467) (lf 1134993975838195742) (lf 118753564754000) (lf 11611234467)) (node (lf 14564270277) (lf 9371972926716181774420) (lf 14564270277) (lf 14564270277)) (node (lf 2023651) (lf 7231790286609372577804) (lf 2023651) (lf 2023651))) (node (node (lf 10805715085) (lf 102263507337270) (lf 6493992592248802672672) (lf 10805715085)) (node (lf 11879702697) (lf 95663551856686) (lf 11879702697) (lf 11879702697)) (node (lf 12544308436063486623812) (lf 124809334865934) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1153061709118619838) (lf 120955675066380) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 10805780629) (lf 1035922479140667420) (lf 990888686185218086) (lf 10805780629)) (node (lf 11585104751532957909034) (lf 9371972909123995729972) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 139103053717709) (lf 1022413883174158368) (lf 139103053717709) (lf 139103053717709)) (node (lf 3309863) (lf 1153029266276384782) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1597603) (lf 3457381) (lf 140747421122580) (lf 1597603)) (node (lf 125906229502117) (lf 9297942726354516951070) (lf 1153040264211398712) (lf 125906229502117)) (node (lf 97926681115941660810297348) (lf 9371873843126332932172) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 909387) (lf 17181409403) (lf 909387) (lf 909387))) (node (node (lf 42334217707533) (lf 927828393717252126) (lf 120957017735200) (lf 42334217707533)) (node (lf 97318390292645) (lf 98967589650476) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535388921869) (lf 1135032458745249882) (lf 44535388921869) (lf 44535388921869)) (node (lf 7852433461) (lf 84671791235084) (lf 7852433461) (lf 7852433461))) (node (node (lf 7748434236364146507923) (lf 963883575726948357) (lf 7969822190140798730272) (lf 7748434236364146507923)) (node (lf 1482805) (lf 7896134300734210031662) (lf 1482805) (lf 1482805)) (node (lf 134704470204565) (lf 124804502519828) (lf 134704470204565) (lf 134704470204565)) (node (lf 3178761) (lf 1153003977508569102) (lf 3178761) (lf 3178761))) (node (node (lf 1279039888305586188) (lf 6040240156) (lf 140750106181670) (lf 1279039888305586188)) (node (lf 103916399665325) (lf 1035940071326974006) (lf 103916399665325) (lf 103916399665325)) (node (lf 17248788641) (lf 1022418281489170468) (lf 17248788641) (lf 17248788641)) (node (lf 3408183) (lf 6789077440436839301140) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1368199) (lf 3482023) (lf 720658409120333846) (lf 1368199)) (node (lf 8486285992611741450374) (lf 7822257243650597011486) (lf 120960776110168) (lf 8486285992611741450374)) (node (lf 56630687948871) (lf 9371981929517390020684) (lf 56630687948871) (lf 56630687948871)) (node (lf 8389500973) (lf 124809335324742) (lf 8389500973) (lf 8389500973))) (node (node (lf 43433863667727) (lf 783720902088310828) (lf 855785094605422648) (lf 43433863667727)) (node (lf 34637904994343) (lf 9298077842039919706156) (lf 34637904994343) (lf 34637904994343)) (node (lf 44535523106831) (lf 1022399588180606988) (lf 44535523106831) (lf 44535523106831)) (node (lf 16577781975) (lf 846767998806310924) (lf 16577781975) (lf 16577781975))) (node (node (lf 954862087049461892) (lf 126450683035655) (lf 8560145022098342395936) (lf 954862087049461892)) (node (lf 134702591025301) (lf 1144009971320176686) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311441748119) (lf 1022425977131155478) (lf 119311441748119) (lf 119311441748119)) (node (lf 3277077) (lf 6789149494732342476814) (lf 3277077) (lf 3277077))) (node (node (lf 10551816850933027094542) (lf 13690830876) (lf 1153022671488221232) (lf 10551816850933027094542)) (node (lf 8523341879) (lf 1026938369496236086) (lf 8523341879) (lf 8523341879)) (node (lf 1859747) (lf 1022425978204897318) (lf 1859747) (lf 1859747)) (node (lf 3522881) (lf 972862191840198676) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1384583) (lf 3506557) (lf 846777895082197014) (lf 1384583)) (node (lf 11879653543) (lf 8486430102297896402974) (lf 120959030509630) (lf 11879653543)) (node (lf 8486466157489772093574) (lf 1026933971449757774) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 958547) (lf 17181728988) (lf 958547) (lf 958547))) (node (node (lf 7600842271574581174406) (lf 11678031918) (lf 120959433654340) (lf 7600842271574581174406)) (node (lf 96218744414351) (lf 1135001672419590188) (lf 96218744414351) (lf 96218744414351)) (node (lf 1513254010118275088) (lf 140752723214348) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 141304224522429) (lf 120958896668684) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 963857191810515078) (lf 16912539772) (lf 6789149506826970382372) (lf 963857191810515078)) (node (lf 93696104730988573316399126) (lf 9371864822732938641460) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1549287205720621080) (lf 16845865114) (lf 1549287205720621080) (lf 1549287205720621080)) (node (lf 3408159) (lf 828740403070435342) (lf 3408159) (lf 3408159))) (node (node (lf 855771350710796430) (lf 1144031961552699420) (lf 1153030368069730352) (lf 855771350710796430)) (node (lf 140200551866527) (lf 7600977394952135344186) (lf 140200551866527) (lf 140200551866527)) (node (lf 1099004218327990436) (lf 140749300326448) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3457357) (lf 846767999343181844) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391835) (lf 855765299369590804) (lf 77978150488493595035746308)) (node (lf 55528894341157) (lf 94568603549726) (lf 882806687403638840) (lf 55528894341157)) (node (lf 13624713411) (lf 1144016568389943354) (lf 13624713411) (lf 13624713411)) (node (lf 15638257893) (lf 12617277520) (lf 15638257893) (lf 15638257893))) (node (node (lf 13624254603) (lf 125353251864604) (lf 120956346155030) (lf 13624254603)) (node (lf 12550791339) (lf 9371972897029367824414) (lf 120960775340120) (lf 12550791339)) (node (lf 1663051) (lf 9372081013107238862932) (lf 1663051) (lf 1663051)) (node (lf 2056403) (lf 6493929530858903093260) (lf 2056403) (lf 2056403))) (node (node (lf 1204243) (lf 1089590) (lf 6494001599448057430048) (lf 1204243)) (node (lf 797232803100295312) (lf 1144009971319881774) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 119311307530389) (lf 140754333843470) (lf 119311307530389) (lf 119311307530389)) (node (lf 17249067261) (lf 666610815545278478) (lf 17249067261) (lf 17249067261))) (node (node (lf 14563942553) (lf 95661135872028) (lf 7010591501604692099110) (lf 14563942553)) (node (lf 103916399648939) (lf 139650057355316) (lf 103916399648939) (lf 103916399648939)) (node (lf 52232909938719) (lf 1022421579755667488) (lf 52232909938719) (lf 52232909938719)) (node (lf 3457325) (lf 1153030365788028942) (lf 3457325) (lf 3457325)))) (node (node (node (lf 303109) (lf 3424615) (lf 140747421237268) (lf 303109)) (node (lf 8412526040113556504708) (lf 98966650126366) (lf 120959031279678) (lf 8412526040113556504708)) (node (lf 125908377182403) (lf 963882476483821644) (lf 125908377182403) (lf 125908377182403)) (node (lf 614443) (lf 124809335259198) (lf 614443) (lf 614443))) (node (node (lf 81000834017446539126980612) (lf 86870479028254) (lf 120957286170660) (lf 81000834017446539126980612)) (node (lf 95119232770189) (lf 94564040228908) (lf 95119232770189) (lf 95119232770189)) (node (lf 12249124497688531386436) (lf 17046683738) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16443547861) (lf 1044919785341386764) (lf 16443547861) (lf 16443547861))) (node (node (lf 46731190542357) (lf 13825531982) (lf 855787294031331360) (lf 46731190542357)) (node (lf 11363716797751741530132) (lf 9371873826633658515502) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 9002984002601856041108) (lf 124804502634516) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3293449) (lf 84671925567502) (lf 3293449) (lf 3293449))) (node (node (lf 1279039888305586188) (lf 138546787041308) (lf 1153030367398641702) (lf 1279039888305586188)) (node (lf 103916332548268) (lf 954876376337989686) (lf 103916332548268) (lf 103916332548268)) (node (lf 140752254075040) (lf 1022424878559035428) (lf 140752254075040) (lf 140752254075040)) (node (lf 3178809) (lf 7969669061156398088212) (lf 3178809) (lf 3178809)))) (node (node (node (lf 335879) (lf 3473779) (lf 1153009475603660822) (lf 335879)) (node (lf 1384489) (lf 102265185058846) (lf 17181671612) (lf 1384489)) (node (lf 98531217821735768226848774) (lf 7896161339924160348238) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7449927727) (lf 124809065988176) (lf 7449927727) (lf 7449927727))) (node (node (lf 81605370723245044590043142) (lf 963864887183458348) (lf 101165405290552) (lf 81605370723245044590043142)) (node (lf 91276186993368266130636814) (lf 113261241024556) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 100949364644899552838074382) (lf 1022418279878557708) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1007707) (lf 792710505600253964) (lf 1007707) (lf 1007707))) (node (node (lf 84022336846697872777953286) (lf 15301640197) (lf 882793494203629600) (lf 84022336846697872777953286)) (node (lf 9002857885867424759972) (lf 138550143057966) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 118211661586583) (lf 124804636852246) (lf 118211661586583) (lf 118211661586583)) (node (lf 3211543) (lf 990883187016384526) (lf 3211543) (lf 3211543))) (node (node (lf 105014166282395) (lf 963883575726948380) (lf 103365904826416) (lf 105014166282395)) (node (lf 34638576148527) (lf 1144031961552699446) (lf 34638576148527) (lf 34638576148527)) (node (lf 57731139018789) (lf 140752723427366) (lf 57731139018789) (lf 57731139018789)) (node (lf 3195205) (lf 140747824332820) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1384581) (lf 3408255) (lf 990893083158052886) (lf 1384581)) (node (lf 12416524453) (lf 7896161313535881281566) (lf 891820484667686980) (lf 12416524453)) (node (lf 5436416071) (lf 125358150811726) (lf 5436416071) (lf 5436416071)) (node (lf 974931) (lf 6124958620587021942796) (lf 974931) (lf 974931))) (node (node (lf 2214731791) (lf 954862085975212084) (lf 14765211728) (lf 2214731791)) (node (lf 792729753094504590) (lf 9371981911925203976236) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 6107619411) (lf 137999045214222) (lf 6107619411) (lf 6107619411)) (node (lf 9445872513900345000124) (lf 855760900383555596) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 3825410071) (lf 86865042718748) (lf 990888686051000356) (lf 3825410071)) (node (lf 11511025036863824265240) (lf 113261777895476) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 14564384921) (lf 124807858569286) (lf 14564384921) (lf 14564384921)) (node (lf 3244321) (lf 972880883135217678) (lf 3244321) (lf 3244321))) (node (node (lf 10625473221738958618640) (lf 138546787336220) (lf 120958090985520) (lf 10625473221738958618640)) (node (lf 139650796044446) (lf 9298077849736501100602) (lf 139650796044446) (lf 139650796044446)) (node (lf 108203214782563847118798886) (lf 103366441852984) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3211601) (lf 1153018271562596372) (lf 3211601) (lf 3211601)))))) (node (node (node (node (node (lf 155653) (lf 3424597) (lf 1153022669609173012) (lf 155653)) (node (lf 2885984291) (lf 1144040757645852700) (lf 891816092660973624) (lf 2885984291)) (node (lf 4228259873) (lf 9298086856935755857978) (lf 4228259873) (lf 4228259873)) (node (lf 135805189808295) (lf 124806918438968) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1384601) (lf 1089543) (lf 103364159995926) (lf 1384601)) (node (lf 1400875) (lf 963857187716382750) (lf 140752253911108) (lf 1400875)) (node (lf 7047028805) (lf 139651802185806) (lf 7047028805) (lf 7047028805)) (node (lf 111830139851395718072385586) (lf 990869992742436876) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5435957261) (lf 12080021509) (lf 140751985131608) (lf 5435957261)) (node (lf 26941189365801) (lf 7896017207143898185774) (lf 26941189365801) (lf 26941189365801)) (node (lf 14295916691) (lf 1022418280012775438) (lf 14295916691) (lf 14295916691)) (node (lf 14093884496544902529086) (lf 1153025967607234572) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 3825475609) (lf 1035914782559158300) (lf 103365099634724) (lf 3825475609)) (node (lf 12416516248) (lf 963869282344288308) (lf 12416516248) (lf 12416516248)) (node (lf 1558312547588464722) (lf 15234973790) (lf 1558312547588464722) (lf 1558312547588464722)) (node (lf 3227941) (lf 855761999895183374) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1138823) (lf 3162463) (lf 7969876226739257507860) (lf 1138823)) (node (lf 125905424130211) (lf 6862972508620426952734) (lf 7969885253729721565240) (lf 125905424130211)) (node (lf 8338874188302428700867) (lf 139650460008506) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15638241449) (lf 12617277534) (lf 15638241449) (lf 15638241449))) (node (node (lf 13624369291) (lf 229383) (lf 792721505682587680) (lf 13624369291)) (node (lf 24741897609229) (lf 139648580960286) (lf 24741897609229) (lf 24741897609229)) (node (lf 13893214411) (lf 125358687682646) (lf 13893214411) (lf 13893214411)) (node (lf 9224480056518695862450) (lf 1153003977374351372) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12013707411) (lf 12482723845) (lf 7969786161343779700768) (lf 12013707411)) (node (lf 3959840803) (lf 9297996778346138517550) (lf 3959840803) (lf 3959840803)) (node (lf 121510599237781) (lf 1022418280415428628) (lf 121510599237781) (lf 121510599237781)) (node (lf 3326211) (lf 6124994650483552600078) (lf 3326211) (lf 3326211))) (node (node (lf 837756402512576650) (lf 12080021532) (lf 855787294433984550) (lf 837756402512576650)) (node (lf 105015911211163) (lf 963872580610506806) (lf 105015911211163) (lf 105015911211163)) (node (lf 52232641437727) (lf 124809335013408) (lf 52232641437727) (lf 52232641437727)) (node (lf 3178801) (lf 120955809284110) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1613957) (lf 3359083) (lf 120956615049238) (lf 1613957)) (node (lf 88858040197222780681601030) (lf 963857187447685150) (lf 120959433932868) (lf 88858040197222780681601030)) (node (lf 7822338331541218279556) (lf 13690945612) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 2056363) (lf 1022435875822960708) (lf 2056363) (lf 2056363))) (node (node (lf 774698310208405636) (lf 10604290078) (lf 828759098794639408) (lf 774698310208405636)) (node (lf 103915460010125) (lf 7896044227642150830124) (lf 103915460010125) (lf 103915460010125)) (node (lf 121509793800333) (lf 138553901154406) (lf 121509793800333) (lf 121509793800333)) (node (lf 8523800663) (lf 720652911562194956) (lf 8523800663) (lf 8523800663))) (node (node (lf 83418980840616371656237060) (lf 14227767303) (lf 103364831199264) (lf 83418980840616371656237060)) (node (lf 101716973740181) (lf 8486466139891008454702) (lf 101716973740181) (lf 101716973740181)) (node (lf 52232775720983) (lf 1022405086409916438) (lf 52232775720983) (lf 52232775720983)) (node (lf 3162383) (lf 720654011073822734) (lf 3162383) (lf 3162383))) (node (node (lf 34636831121423) (lf 12482723868) (lf 7010591507102250238000) (lf 34636831121423)) (node (lf 1564735) (lf 1135020364117164086) (lf 1564735) (lf 1564735)) (node (lf 827491) (lf 140752723410980) (lf 827491) (lf 827491)) (node (lf 3440955) (lf 720660612706992148) (lf 3440955) (lf 3440955)))) (node (node (node (lf 335897) (lf 3187075) (lf 846767999477399574) (lf 335897)) (node (lf 3288670245) (lf 918821191442595870) (lf 891817185193279550) (lf 3288670245)) (node (lf 118211393151171) (lf 9371900865823608832078) (lf 118211393151171) (lf 118211393151171)) (node (lf 2097384) (lf 124809335472216) (lf 2097384) (lf 2097384))) (node (node (lf 96217938911371) (lf 1135001673023848492) (lf 14765490330) (lf 96217938911371)) (node (lf 97318524510375) (lf 116559775957036) (lf 97318524510375) (lf 97318524510375)) (node (lf 13893157006) (lf 1022425976460066828) (lf 13893157006) (lf 13893157006)) (node (lf 2072701) (lf 7969822179145682452492) (lf 2072701) (lf 2072701))) (node (node (lf 118207768879251) (lf 15436128358) (lf 87967239110688) (lf 118207768879251)) (node (lf 31339772796967) (lf 1144013269854765108) (lf 31339772796967) (lf 31339772796967)) (node (lf 9076770979996205891734) (lf 137999447965728) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3375389) (lf 990888684574605326) (lf 3375389) (lf 3375389))) (node (node (lf 105014032031895) (lf 1035944469373550620) (lf 140750106263600) (lf 105014032031895)) (node (lf 69823216705567) (lf 139646433181750) (lf 69823216705567) (lf 69823216705567)) (node (lf 134705812644005) (lf 1022421580829409328) (lf 134705812644005) (lf 134705812644005)) (node (lf 3162439) (lf 720657310548230164) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 286727) (lf 3178841) (lf 120958896734228) (lf 286727)) (node (lf 11476983971) (lf 6420241643651337650206) (lf 103366441812024) (lf 11476983971)) (node (lf 175926021652512) (lf 963872580879171642) (lf 175926021652512) (lf 175926021652512)) (node (lf 1108012517094375590) (lf 1044959920468590648) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1138699) (lf 98959536390151) (lf 990896381692985366) (lf 1138699)) (node (lf 3959775267) (lf 1026907583170691102) (lf 972886377472131142) (lf 3959775267)) (node (lf 13490512069) (lf 1035944469373599828) (lf 13490512069) (lf 13490512069)) (node (lf 2007251) (lf 6789068428839538032652) (lf 2007251) (lf 2007251))) (node (node (lf 9731956877) (lf 1144013269854748677) (lf 17181130846) (lf 9731956877)) (node (lf 97318524526761) (lf 927837185984872494) (lf 97318524526761) (lf 97318524526761)) (node (lf 1744981) (lf 1022424877082640398) (lf 1744981) (lf 1744981)) (node (lf 141304358953151) (lf 76972122832908) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 10805780631) (lf 954857684640038940) (lf 140748494979108) (lf 10805780631)) (node (lf 1414197357364863026) (lf 1135006070466101300) (lf 1414197357364863026) (lf 1414197357364863026)) (node (lf 14832804045) (lf 17181925530) (lf 14832804045) (lf 14832804045)) (node (lf 3162407) (lf 7305793436785970806798) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1597579) (lf 3514795) (lf 891794096388620308) (lf 1597579)) (node (lf 99517413531813) (lf 783713202621235230) (lf 140749837041720) (lf 99517413531813)) (node (lf 55531042086981) (lf 8486430127586663841868) (lf 55531042086981) (lf 55531042086981)) (node (lf 893003) (lf 127558584074344) (lf 893003) (lf 893003))) (node (node (lf 42333143932939) (lf 783713205641134110) (lf 882793498230161440) (lf 42333143932939)) (node (lf 11068532859376786292748) (lf 95669054717996) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 13893197963) (lf 139652339056726) (lf 13893197963) (lf 13893197963)) (node (lf 8389566517) (lf 828747003227209740) (lf 8389566517) (lf 8389566517))) (node (node (lf 14161207443) (lf 13690830853) (lf 846777895753285664) (lf 14161207443)) (node (lf 12148170899) (lf 112161863598126) (lf 12148170899) (lf 12148170899)) (node (lf 134705007206597) (lf 1022424877485293588) (lf 134705007206597) (lf 134705007206597)) (node (lf 3514795) (lf 990874390923231246) (lf 3514795) (lf 3514795))) (node (node (lf 102264984453258) (lf 113254932594716) (lf 120958896881702) (lf 102264984453258)) (node (lf 9224227824150619963546) (lf 1144016568389681206) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 12913288357382309134366) (lf 140752723378208) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3424565) (lf 1153049057485979662) (lf 3424565) (lf 3424565)))) (node (node (node (lf 581639) (lf 3506539) (lf 6493974572352735019030) (lf 581639)) (node (lf 127005338443943) (lf 1134993975837900830) (lf 118759872987216) (lf 127005338443943)) (node (lf 8412670172896167501956) (lf 9371972922318135263308) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 7315693645) (lf 140752723673156) (lf 7315693645) (lf 7315693645))) (node (node (lf 918828891648401540) (lf 1144001175226662917) (lf 96767358779440) (lf 918828891648401540)) (node (lf 846771849111306380) (lf 9371783753541599313964) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 120960037978252) (lf 16845865059) (lf 120960037978252) (lf 120960037978252)) (node (lf 7986667575) (lf 846766899294666764) (lf 7986667575) (lf 7986667575))) (node (node (lf 810731505810817156) (lf 14362386518) (lf 7969849211738563002400) (lf 810731505810817156)) (node (lf 103916265447573) (lf 1035923578652672046) (lf 103916265447573) (lf 103916265447573)) (node (lf 65427317907479) (lf 124807187447830) (lf 65427317907479) (lf 65427317907479)) (node (lf 3178773) (lf 1153009475066789902) (lf 3178773) (lf 3178773))) (node (node (lf 52228882882575) (lf 963882476215304220) (lf 990893084902883376) (lf 52228882882575)) (node (lf 8523341883) (lf 14227767350) (lf 8523341883) (lf 8523341883)) (node (lf 1876195) (lf 124807187578918) (lf 1876195) (lf 1876195)) (node (lf 3350935) (lf 103364428988436) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1106053) (lf 3416479) (lf 846773497035620374) (lf 1106053)) (node (lf 7046832169) (lf 9371864810638310735902) (lf 140750239694910) (lf 7046832169)) (node (lf 7896134315035445444742) (lf 117661569302606) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 17181769904) (lf 15235514462) (lf 17181769904) (lf 17181769904))) (node (node (lf 6420178585566483398790) (lf 95666437537838) (lf 120959031001150) (lf 6420178585566483398790)) (node (lf 97318524477583) (lf 9298122878036193493036) (lf 97318524477583) (lf 97318524477583)) (node (lf 12396576851988690042896) (lf 138003474382860) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 208915598884972) (lf 855787292689154060) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 7895918115861830975622) (lf 16912449541) (lf 140752253616160) (lf 7895918115861830975622)) (node (lf 65424767508519) (lf 9371783757939645825076) (lf 65424767508519) (lf 65424767508519)) (node (lf 12691760790363645214744) (lf 124806919045176) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3490077) (lf 7305739393590442262542) (lf 3490077) (lf 3490077))) (node (node (lf 855771900802187414) (lf 1026938369496236060) (lf 855780692532379696) (lf 855771900802187414)) (node (lf 69823216607263) (lf 16912449590) (lf 69823216607263) (lf 69823216607263)) (node (lf 1099005867797004452) (lf 124809335144496) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3342663) (lf 1153011674492731412) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 548875) (lf 3293529) (lf 855765298430066708) (lf 548875)) (node (lf 55528894275619) (lf 7822194193255813709854) (lf 990896383974686776) (lf 55528894275619)) (node (lf 4765294659) (lf 1026922976333479994) (lf 4765294659) (lf 4765294659)) (node (lf 13282128667113555558440) (lf 107764756799556) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 9597722763) (lf 113258757996572) (lf 120956346040342) (lf 9597722763)) (node (lf 12550774955) (lf 1144001175227154462) (lf 1044953867785797712) (lf 12550774955)) (node (lf 15638012101) (lf 126458065109076) (lf 15638012101) (lf 15638012101)) (node (lf 2023635) (lf 666609716033650700) (lf 2023635) (lf 2023635))) (node (node (lf 11879456909) (lf 116557158711350) (lf 846766900636844064) (lf 11879456909)) (node (lf 11879702673) (lf 1035923578652377134) (lf 11879702673) (lf 11879702673)) (node (lf 12544308436063486623764) (lf 124804099981326) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 140754603163838) (lf 140752253452300) (lf 140754603163838) (lf 140754603163838))) (node (node (lf 12416393365) (lf 11543085084) (lf 8560081975002093977638) (lf 12416393365)) (node (lf 105016045559987) (lf 126455917625396) (lf 105016045559987) (lf 105016045559987)) (node (lf 138553297895628) (lf 1022418281220735008) (lf 138553297895628) (lf 138553297895628)) (node (lf 3375405) (lf 7969885230639977381902) (lf 3375405) (lf 3375405)))) (node (node (node (lf 7158066364012550996100) (lf 3506533) (lf 990910675210141716) (lf 7158066364012550996100)) (node (lf 6641602578041397330052) (lf 9371729702649489375262) (lf 120958627856440) (lf 6641602578041397330052)) (node (lf 97926681115943860034904068) (lf 954875277229064268) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 909355) (lf 17181925564) (lf 909355) (lf 909355))) (node (node (lf 42334217805837) (lf 954849991347306526) (lf 87971265757216) (lf 42334217805837)) (node (lf 103915728511147) (lf 9371756731943835041836) (lf 103915728511147) (lf 103915728511147)) (node (lf 42336231399437) (lf 15435874394) (lf 42336231399437) (lf 42336231399437)) (node (lf 16980549861) (lf 972862191303327756) (lf 16980549861) (lf 16980549861))) (node (node (lf 1220629) (lf 963883579015348302) (lf 990893083829141536) (lf 1220629)) (node (lf 31339638464533) (lf 927837186790375470) (lf 31339638464533) (lf 31339638464533)) (node (lf 9003002018649834406084) (lf 1022435872601735188) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3211529) (lf 720660612304338958) (lf 3211529) (lf 3211529))) (node (node (lf 156132798865428) (lf 125351036895260) (lf 990896382766727206) (lf 156132798865428)) (node (lf 139100906021045) (lf 13690830902) (lf 139100906021045) (lf 139100906021045)) (node (lf 17248755873) (lf 103365099675684) (lf 17248755873) (lf 17248755873)) (node (lf 3424567) (lf 846759203250028564) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1630343) (lf 3359091) (lf 7969714098252183502870) (lf 1630343)) (node (lf 1035920284480454790) (lf 7896044219945569435678) (lf 118759873036376) (lf 1035920284480454790)) (node (lf 98530627489893313900199942) (lf 138552156323916) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7315497005) (lf 124807858077766) (lf 7315497005) (lf 7315497005))) (node (node (lf 81604190059559036492267526) (lf 94566925910060) (lf 101165405175864) (lf 81604190059559036492267526)) (node (lf 26941189316623) (lf 9371864818334892130348) (lf 26941189316623) (lf 26941189316623)) (node (lf 61029271347279) (lf 124804905664524) (lf 61029271347279) (lf 61029271347279)) (node (lf 139654554501334) (lf 7010510422517748121612) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 954862087250813060) (lf 737285) (lf 1153025968949411872) (lf 954862087250813060)) (node (lf 103915996881045) (lf 9371972905825460846638) (lf 103915996881045) (lf 103915996881045)) (node (lf 135804250415303) (lf 124804636737558) (lf 135804250415303) (lf 135804250415303)) (node (lf 3293461) (lf 846767998940528654) (lf 3293461) (lf 3293461))) (node (node (lf 10551960982613844549654) (lf 1135019264605519900) (lf 855787295105073200) (lf 10551960982613844549654)) (node (lf 4228243487) (lf 1035945568885194806) (lf 4228243487) (lf 4228243487)) (node (lf 1876069) (lf 124805710479398) (lf 1876069) (lf 1876069)) (node (lf 3547567) (lf 120956615032852) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1646727) (lf 3539325) (lf 7010591492808599076886) (lf 1646727)) (node (lf 12416524455) (lf 113260301500446) (lf 140752253861950) (lf 12416524455)) (node (lf 8486466157489704943750) (lf 13825163342) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 958515) (lf 17181728862) (lf 958515) (lf 958515))) (node (node (lf 7600842271574514024582) (lf 1144009971790233646) (lf 140750642954308) (lf 7600842271574514024582)) (node (lf 105015105904783) (lf 1144008871808548908) (lf 105015105904783) (lf 105015105904783)) (node (lf 1728595) (lf 1022398488803180558) (lf 1728595) (lf 1728595)) (node (lf 139104664395965) (lf 103363489021964) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1253401) (lf 17046683653) (lf 6789194542823244169252) (lf 1253401)) (node (lf 1515577) (lf 7822347327737772490804) (lf 1515577) (lf 1515577)) (node (lf 14564384981) (lf 124807321698366) (lf 14564384981) (lf 14564384981)) (node (lf 3522847) (lf 1153022669206519822) (lf 3522847) (lf 3522847))) (node (node (lf 1318945) (lf 125351037190172) (lf 120958090870832) (lf 1318945)) (node (lf 140200551768223) (lf 7896125300132025040954) (lf 140200551768223) (lf 140200551768223)) (node (lf 1892455) (lf 140752723509296) (lf 1892455) (lf 1892455)) (node (lf 3490125) (lf 6789194534027151147028) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1138821) (lf 3440987) (lf 8560145015501272629268) (lf 1138821)) (node (lf 88253503491431971867082756) (lf 9297933719155262193694) (lf 990899682509619256) (lf 88253503491431971867082756)) (node (lf 14161584323) (lf 125356808634426) (lf 14161584323) (lf 14161584323)) (node (lf 128108608659625) (lf 15235252304) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 10403045515) (lf 125353386082332) (lf 140752253534230) (lf 10403045515)) (node (lf 11745452171) (lf 126454441230366) (lf 140751984640088) (lf 11745452171)) (node (lf 5302231115) (lf 1026938369496268886) (lf 5302231115) (lf 5302231115)) (node (lf 2056371) (lf 846759202713157644) (lf 2056371) (lf 2056371))) (node (node (lf 1543675923) (lf 442375) (lf 846768000148488224) (lf 1543675923)) (node (lf 1466419) (lf 7600896323561772761134) (lf 1466419) (lf 1466419)) (node (lf 121510330785989) (lf 1022399588717477908) (lf 121510330785989) (lf 121510330785989)) (node (lf 2105599) (lf 990873291411587086) (lf 2105599) (lf 2105599))) (node (node (lf 14564139161) (lf 1035923578652311580) (lf 7231952430489609371686) (lf 14564139161)) (node (lf 103916399648923) (lf 9372080995515052818484) (lf 103916399648923) (lf 103916399648923)) (node (lf 69825364451407) (lf 1022424878290599968) (lf 69825364451407) (lf 69825364451407)) (node (lf 3522861) (lf 120955809169422) (lf 3522861) (lf 3522861)))) (node (node (node (lf 565253) (lf 3457383) (lf 720660612841209878) (lf 565253)) (node (lf 8412526040113757855876) (lf 9371756724247253647390) (lf 104466221875262) (lf 8412526040113757855876)) (node (lf 117111747322053) (lf 117661435084876) (lf 117111747322053) (lf 117111747322053)) (node (lf 109412288176133264657432618) (lf 138003474792510) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 81000834017453136398098436) (lf 1026907583170199557) (lf 828753601236500518) (lf 81000834017453136398098436)) (node (lf 103915460059277) (lf 11543167020) (lf 103915460059277) (lf 103915460059277)) (node (lf 12249124496039062568972) (lf 1144052852273938522) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16443547829) (lf 140747824267276) (lf 16443547829) (lf 16443547829))) (node (node (lf 46732801187861) (lf 963886877416013908) (lf 882808891795603488) (lf 46732801187861)) (node (lf 11363716796102272647188) (lf 954858784554647598) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 9003002017000365523092) (lf 1044959918052671508) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3326217) (lf 140747824283662) (lf 3326217) (lf 3326217))) (node (node (lf 1302559) (lf 139646432886812) (lf 91265773994022) (lf 1302559)) (node (lf 138551150198964) (lf 963883575726948406) (lf 138551150198964) (lf 138551150198964)) (node (lf 17181671584) (lf 124805576261668) (lf 17181671584) (lf 17181671584)) (node (lf 3277113) (lf 990874391325884436) (lf 3277113) (lf 3277113)))) (node (node (node (lf 598023) (lf 3506547) (lf 6125057705276382412822) (lf 598023)) (node (lf 2751782949) (lf 9297996769550045495326) (lf 17181409374) (lf 2751782949)) (node (lf 118210990497987) (lf 954876376740692046) (lf 118210990497987) (lf 118210990497987)) (node (lf 8523735119) (lf 15235514448) (lf 8523735119) (lf 8523735119))) (node (node (lf 87420906365067) (lf 1026915281966759980) (lf 140749837647928) (lf 87420906365067)) (node (lf 91277957943850287122169894) (lf 9298086849239174463532) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 113813078204559) (lf 103363489062924) (lf 113813078204559) (lf 113813078204559)) (node (lf 1007675) (lf 990888684440387596) (lf 1007675) (lf 1007675))) (node (node (lf 84023517438318590189256710) (lf 15301910628) (lf 1153029267484344352) (lf 84023517438318590189256710)) (node (lf 9002857885867424759956) (lf 139649654702126) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804116066455) (lf 137998776385558) (lf 135804116066455) (lf 135804116066455)) (node (lf 3227927) (lf 747675609777618958) (lf 3227927) (lf 3227927))) (node (node (lf 88521357582479) (lf 113255738097692) (lf 972880885416919088) (lf 88521357582479)) (node (lf 34638576148511) (lf 125351037190198) (lf 34638576148511) (lf 34638576148511)) (node (lf 107598678076773038304280644) (lf 1022418282294476848) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3227973) (lf 6789122476433113088020) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1646725) (lf 3441023) (lf 828744801116946454) (lf 1646725)) (node (lf 15637749925) (lf 954849988461625374) (lf 972885277557784644) (lf 15637749925)) (node (lf 5973286983) (lf 9371972923417646891086) (lf 5973286983) (lf 5973286983)) (node (lf 974899) (lf 6493893502061884063756) (lf 974899) (lf 974899))) (node (node (lf 3288473615) (lf 954862082686615559) (lf 10335535184) (lf 3288473615)) (node (lf 855780697969082510) (lf 138550008840236) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 6107586627) (lf 1022405085873045518) (lf 6107586627) (lf 6107586627)) (node (lf 1153060609606779068) (lf 7969849200743446724620) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 5972893719) (lf 837756396002066460) (lf 846777896021721124) (lf 5972893719)) (node (lf 101716906541208) (lf 9371873829932193398836) (lf 101716906541208) (lf 101716906541208)) (node (lf 14564368585) (lf 15234973776) (lf 14564368585) (lf 14564368585)) (node (lf 3277089) (lf 120958896685070) (lf 3277089) (lf 3277089))) (node (node (lf 10805829785) (lf 139646433181724) (lf 140752253747248) (lf 10805829785)) (node (lf 1144019321196232862) (lf 9371864826031473524794) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 108203214782563297027211302) (lf 124807187726392) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3244369) (lf 846777894947979284) (lf 3244369) (lf 3244369)))))) (node (node (node (node (node (lf 548869) (lf 3473749) (lf 855787293226024980) (lf 548869)) (node (lf 11208532131) (lf 16912449564) (lf 103366441697336) (lf 11208532131)) (node (lf 3825606689) (lf 7896161328929044070458) (lf 3825606689) (lf 3825606689)) (node (lf 1108013067185963206) (lf 1022435875017654328) (lf 1108013067185963206) (lf 1108013067185963206))) (node (node (lf 1646745) (lf 86870478536732) (lf 972880883672088598) (lf 1646745)) (node (lf 3154485291) (lf 117658348077086) (lf 140750642462788) (lf 3154485291)) (node (lf 5973352521) (lf 9372081009808703979598) (lf 5973352521) (lf 5973352521)) (node (lf 2023669) (lf 693635715870916620) (lf 2023669) (lf 2023669))) (node (node (lf 3288604689) (lf 12080685108) (lf 14765211742) (lf 3288604689)) (node (lf 3288719405) (lf 98967723868206) (lf 3288719405) (lf 3288719405)) (node (lf 14430134467) (lf 103363623280654) (lf 14430134467) (lf 14430134467)) (node (lf 14093884496544902398014) (lf 990899679556829196) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 5972959257) (lf 10603446300) (lf 140750106165284) (lf 5972959257)) (node (lf 101716906541208) (lf 117659824472116) (lf 101716906541208) (lf 101716906541208)) (node (lf 1558312547588464714) (lf 16845586526) (lf 1558312547588464714) (lf 1558312547588464714)) (node (lf 3260709) (lf 990896381156114446) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1204359) (lf 3277151) (lf 990899680093700116) (lf 1204359)) (node (lf 99517413499043) (lf 7527055295275178770462) (lf 891813887597920312) (lf 99517413499043)) (node (lf 1613893) (lf 9372080998813587701818) (lf 1613893) (lf 1613893)) (node (lf 1049465172316979368) (lf 15235252318) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 7453250302387237781643) (lf 1105948) (lf 828750302701617184) (lf 7453250302387237781643)) (node (lf 26941055082509) (lf 9372080983420424912926) (lf 26941055082509) (lf 26941055082509)) (node (lf 13758980291) (lf 9371972927815693402198) (lf 13758980291) (lf 13758980291)) (node (lf 2007157) (lf 720660612170121228) (lf 2007157) (lf 2007157))) (node (node (lf 14161191059) (lf 12483338298) (lf 990888685782564896) (lf 14161191059)) (node (lf 3959840787) (lf 9371783754641110941742) (lf 3959840787) (lf 3959840787)) (node (lf 134704738771141) (lf 103364025933844) (lf 134704738771141) (lf 134704738771141)) (node (lf 3416479) (lf 6789077437138304417806) (lf 3416479) (lf 3416479))) (node (node (lf 86871821664394) (lf 1144013269854748700) (lf 891816091453014054) (lf 86871821664394)) (node (lf 102816351084699) (lf 102260621656118) (lf 102816351084699) (lf 102816351084699)) (node (lf 69825364418591) (lf 138003474546720) (lf 69825364418591) (lf 69825364418591)) (node (lf 3244337) (lf 140752253468686) (lf 3244337) (lf 3244337)))) (node (node (node (lf 122887) (lf 3391851) (lf 84672462438422) (lf 122887)) (node (lf 88859811084653856798556166) (lf 86867458834462) (lf 107764756758596) (lf 88859811084653856798556166)) (node (lf 8412634141899923931268) (lf 1135019264605634636) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1663147) (lf 124809335308356) (lf 1663147) (lf 1663147))) (node (node (lf 918813498284261508) (lf 10603446279) (lf 103365905432624) (lf 918813498284261508)) (node (lf 846773498580123812) (lf 837764094731173932) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 120960038027460) (lf 139653412798566) (lf 120960038027460) (lf 120960038027460)) (node (lf 8523800631) (lf 990879888347234316) (lf 8523800631) (lf 8523800631))) (node (node (lf 99516071190675) (lf 1144030862041055239) (lf 1044938478381236256) (lf 99516071190675)) (node (lf 103915996995749) (lf 117659421818926) (lf 103915996995749) (lf 103915996995749)) (node (lf 48934106488855) (lf 1022408384944848918) (lf 48934106488855) (lf 48934106488855)) (node (lf 3211535) (lf 7969714093854136991758) (lf 3211535) (lf 3211535))) (node (node (lf 52229017165839) (lf 1135009369000722460) (lf 7231952435987167510576) (lf 52229017165839)) (node (lf 4228341815) (lf 1144027563506122806) (lf 4228341815) (lf 4228341815)) (node (lf 843875) (lf 1022413883576811558) (lf 843875) (lf 843875)) (node (lf 3473723) (lf 747682210471264276) (lf 3473723) (lf 3473723)))) (node (node (node (lf 598041) (lf 3219847) (lf 7305658333195195957270) (lf 598041)) (node (lf 3825541157) (lf 8486421095098641645598) (lf 891817186132803646) (lf 3825541157)) (node (lf 127007486173379) (lf 963883575995449422) (lf 127007486173379) (lf 127007486173379)) (node (lf 17181769904) (lf 124809066037336) (lf 17181769904) (lf 17181769904))) (node (node (lf 113810124955787) (lf 1144008872278605868) (lf 12617728094) (lf 113810124955787)) (node (lf 105015240155307) (lf 9371900847131911159852) (lf 105015240155307) (lf 105015240155307)) (node (lf 113813011087502) (lf 124803965648908) (lf 113813011087502) (lf 113813011087502)) (node (lf 1711436586065756268) (lf 990893082486964236) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 118208171548823) (lf 15435874311) (lf 140748226428960) (lf 118208171548823)) (node (lf 34638441930791) (lf 7600896326860307644468) (lf 34638441930791) (lf 34638441930791)) (node (lf 1108004270018969750) (lf 124805576867876) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3391773) (lf 1153018271159943182) (lf 3391773) (lf 3391773))) (node (node (lf 105014032031887) (lf 14227767324) (lf 855780691592855600) (lf 105014032031887)) (node (lf 34638307647519) (lf 15301640246) (lf 34638307647519) (lf 34638307647519)) (node (lf 128108474179749) (lf 1022424879364341808) (lf 128108474179749) (lf 128108474179749)) (node (lf 3211591) (lf 846766899831537684) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 548871) (lf 3211609) (lf 103364025892884) (lf 548871)) (node (lf 12013854883) (lf 774706000950558750) (lf 140750106329144) (lf 12013854883)) (node (lf 175926021586976) (lf 8412679170193105797178) (lf 175926021586976) (lf 175926021586976)) (node (lf 1908841) (lf 140752723574840) (lf 1908841) (lf 1908841))) (node (node (lf 1006739467) (lf 98965106622492) (lf 855766398881218582) (lf 1006739467)) (node (lf 3959775243) (lf 1035914782559649822) (lf 120959567380550) (lf 3959775243)) (node (lf 14564270279) (lf 14227816532) (lf 14564270279) (lf 14564270279)) (node (lf 2007219) (lf 846758103201513484) (lf 2007219) (lf 2007219))) (node (node (lf 10805715087) (lf 1144013270325116980) (lf 140753058873448) (lf 10805715087)) (node (lf 97318524526737) (lf 954858784151748654) (lf 97318524526737) (lf 97318524526737)) (node (lf 46734814781461) (lf 124804099866638) (lf 46734814781461) (lf 46734814781461)) (node (lf 140754603163894) (lf 140746884251660) (lf 140754603163894) (lf 140754603163894))) (node (node (lf 12416393367) (lf 963864884028997660) (lf 6789194543922755797030) (lf 12416393367)) (node (lf 1414197357364863018) (lf 1144013269855060020) (lf 1414197357364863018) (lf 1414197357364863018)) (node (lf 16980353237) (lf 1022407286104293408) (lf 16980353237) (lf 16980353237)) (node (lf 3227943) (lf 882783597659455502) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1335443) (lf 3375461) (lf 1153030366190682132) (lf 1335443)) (node (lf 125905692598437) (lf 8486285987109820284958) (lf 990910677626060856) (lf 125905692598437)) (node (lf 97926090784102505085681668) (lf 113263388508236) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 892971) (lf 17181409379) (lf 892971) (lf 892971))) (node (node (lf 24740957921293) (lf 86870478733342) (lf 87971265642528) (lf 24740957921293)) (node (lf 11068532857727317475340) (lf 9297942734051098345516) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 927853687049044106) (lf 9372081014206750490710) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7852564565) (lf 103364428922892) (lf 7852564565) (lf 7852564565))) (node (node (lf 12013756563) (lf 13691297868) (lf 7010591498306157215776) (lf 12013756563)) (node (lf 12550824099) (lf 9298077843139431333934) (lf 12550824099) (lf 12550824099)) (node (lf 121510330671253) (lf 1130511268542185492) (lf 121510330671253) (lf 121510330671253)) (node (lf 3547567) (lf 675618015739559950) (lf 3547567) (lf 3547567))) (node (node (lf 837756402512576650) (lf 116553870131228) (lf 103365233852454) (lf 837756402512576650)) (node (lf 9224218816401005428890) (lf 927853678659469366) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 17248788697) (lf 1022408385884373028) (lf 17248788697) (lf 17248788697)) (node (lf 3473717) (lf 5903633724897170210836) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1171591) (lf 3539307) (lf 6789122477532624715798) (lf 1171591)) (node (lf 127005338427555) (lf 1144001175226859550) (lf 14765490256) (lf 127005338427555)) (node (lf 1630279) (lf 126457528238156) (lf 1630279) (lf 1630279)) (node (lf 7315693613) (lf 124807857963078) (lf 7315693613) (lf 7315693613))) (node (node (lf 1171471) (lf 1144001175697211422) (lf 140749300777008) (lf 1171471)) (node (lf 846773498580074636) (lf 918828888023990316) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1695823) (lf 124807724097604) (lf 1695823) (lf 1695823)) (node (lf 17114783975) (lf 7231862344203410636812) (lf 17114783975) (lf 17114783975))) (node (node (lf 954846693886673028) (lf 14362402902) (lf 990896382364074016) (lf 954846693886673028)) (node (lf 101716973625493) (lf 11677679662) (lf 101716973625493) (lf 101716973625493)) (node (lf 103367511432038939215151174) (lf 1022421579084578838) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3195157) (lf 738668410522861582) (lf 3195157) (lf 3195157))) (node (node (lf 52231030431767) (lf 112156226453532) (lf 828759094768107568) (lf 52231030431767)) (node (lf 4228309039) (lf 1144030862041055286) (lf 4228309039) (lf 4228309039)) (node (lf 1892579) (lf 1022421580158320678) (lf 1892579) (lf 1892579)) (node (lf 3375425) (lf 855768601528352788) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1187975) (lf 3441021) (lf 990888685111476246) (lf 1187975)) (node (lf 7046897705) (lf 7822347315643144585246) (lf 990910678028714046) (lf 7046897705)) (node (lf 8486430125394151096454) (lf 9298122896727891165262) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 974965) (lf 16846127198) (lf 974965) (lf 974965))) (node (node (lf 7600770206283894702214) (lf 837765197128482862) (lf 104463940173886) (lf 7600770206283894702214)) (node (lf 105015240155279) (lf 9371909854331165917228) (lf 105015240155279) (lf 105015240155279)) (node (lf 1513254010252525584) (lf 124803965763596) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 1711436586065756268) (lf 103363488907276) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 963853893275631750) (lf 16912523388) (lf 1044923081460269088) (lf 963853893275631750)) (node (lf 34638307581975) (lf 918833286070501428) (lf 34638307581975) (lf 34638307581975)) (node (lf 12691760790363645214744) (lf 12617728099) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3522845) (lf 828740402130911246) (lf 3522845) (lf 3522845))) (node (node (lf 855771900802187406) (lf 14362001436) (lf 1153025970023153712) (lf 855771900802187406)) (node (lf 105015911243935) (lf 17046683702) (lf 105015911243935) (lf 105015911243935)) (node (lf 1044961022799544484) (lf 138003474677808) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3375437) (lf 6494001592850987663380) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 286739) (lf 3342681) (lf 7969849205141493235732) (lf 286739)) (node (lf 55528357437477) (lf 774706003366477854) (lf 855785090578890808) (lf 55528357437477)) (node (lf 97322144410151951708749891) (lf 12482986042) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1621353597059530792) (lf 124807724630084) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 10403029131) (lf 116557292929052) (lf 990910675344359446) (lf 10403029131)) (node (lf 11611234443) (lf 125354929586206) (lf 14764720208) (lf 11611234443)) (node (lf 15638143177) (lf 138552693194836) (lf 15638143177) (lf 15638143177)) (node (lf 2023603) (lf 990873291277369356) (lf 2023603) (lf 2023603))) (node (node (lf 11879587985) (lf 125353251864630) (lf 738678306127511584) (lf 11879587985)) (node (lf 11879686313) (lf 11677384750) (lf 11879686313) (lf 11879686313)) (node (lf 12544308434414017740820) (lf 1044959917650018318) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 140204511772862) (lf 140746884366348) (lf 140204511772862) (lf 140204511772862))) (node (node (lf 14563877013) (lf 1135001672419213340) (lf 1153018272770555942) (lf 14563877013)) (node (lf 105016045559979) (lf 9371981916323250487348) (lf 105016045559979) (lf 105016045559979)) (node (lf 52232909938767) (lf 103364831240224) (lf 52232909938767) (lf 52232909938767)) (node (lf 3391789) (lf 990900779202691086) (lf 3391789) (lf 3391789)))) (node (node (node (lf 106501) (lf 3539301) (lf 120956211937300) (lf 106501)) (node (lf 8412490009117514285188) (lf 810734797969588254) (lf 140752253812792) (lf 8412490009117514285188)) (node (lf 117111747289283) (lf 116561923440716) (lf 117111747289283) (lf 117111747289283)) (node (lf 811083) (lf 1022424880303865918) (lf 811083) (lf 811083))) (node (node (lf 80999653353768227677749252) (lf 954849991481524254) (lf 1044923084815794208) (lf 80999653353768227677749252)) (node (lf 97318390292621) (lf 927836086473244716) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535388872717) (lf 1135033558256894042) (lf 44535388872717) (lf 44535388872717)) (node (lf 16980549845) (lf 120956614967308) (lf 16980549845) (lf 16980549845))) (node (node (lf 29139004465171) (lf 13825064965) (lf 828750298675085344) (lf 29139004465171)) (node (lf 64325255864341) (lf 113261375242286) (lf 64325255864341) (lf 64325255864341)) (node (lf 8117540287063797563540) (lf 124809334915092) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 3227913) (lf 855768601125699598) (lf 3227913) (lf 3227913))) (node (node (lf 156132798865420) (lf 126450682740764) (lf 1153025969352065062) (lf 156132798865420)) (node (lf 139100906021037) (lf 1135019264605519926) (lf 139100906021037) (lf 139100906021037)) (node (lf 17181671640) (lf 124807187562532) (lf 17181671640) (lf 17181671640)) (node (lf 3473719) (lf 7010438369321756573716) (lf 3473719) (lf 3473719)))) (node (node (node (lf 139271) (lf 3391859) (lf 990879889018322966) (lf 139271)) (node (lf 1035923583082487942) (lf 837756398149779486) (lf 140751985410136) (lf 1035923583082487942)) (node (lf 98531217785703672605851654) (lf 139651667968076) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8523735143) (lf 1044959921408114758) (lf 8523735143) (lf 8523735143))) (node (node (lf 81605370651179753903570950) (lf 837764097616855084) (lf 972878684917268536) (lf 81605370651179753903570950)) (node (lf 34637904994319) (lf 7896134299634698403884) (lf 34637904994319) (lf 34637904994319)) (node (lf 52232238784527) (lf 1022405085738827788) (lf 52232238784527) (lf 52232238784527)) (node (lf 1024123) (lf 6789194529629104635916) (lf 1024123) (lf 1024123))) (node (node (lf 1237015) (lf 1089626) (lf 882793493264105504) (lf 1237015)) (node (lf 134702322458773) (lf 126455514972206) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311441649815) (lf 1022435872735952918) (lf 119311441649815) (lf 119311441649815)) (node (lf 3326229) (lf 7305658328797149446158) (lf 3326229) (lf 3326229))) (node (node (lf 88521357615255) (lf 1144026463994478620) (lf 882808892869345328) (lf 88521357615255)) (node (lf 8523341871) (lf 14362001462) (lf 8523341871) (lf 8523341871)) (node (lf 59930430971941) (lf 124809335062566) (lf 59930430971941) (lf 59930430971941)) (node (lf 3424579) (lf 84672328220692) (lf 3424579) (lf 3424579)))) (node (node (node (lf 1187973) (lf 3359103) (lf 7305739397988488773654) (lf 1187973)) (node (lf 15637749927) (lf 9298086841542593069086) (lf 140750239809598) (lf 15637749927)) (node (lf 1646665) (lf 1135020364117262414) (lf 1646665) (lf 1646665)) (node (lf 1007735) (lf 140753059471464) (lf 1007735) (lf 1007735))) (node (node (lf 1187857) (lf 1144009971924451374) (lf 120959567872070) (lf 1187857)) (node (lf 105015105872015) (lf 125355869110316) (lf 105015105872015) (lf 105015105872015)) (node (lf 5839167571) (lf 1022399588314824718) (lf 5839167571) (lf 5839167571)) (node (lf 1153060609606975708) (lf 1044938477039058956) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1677910037) (lf 17046741118) (lf 846773497975144484) (lf 1677910037)) (node (lf 3825655861) (lf 7896134304032744914996) (lf 3825655861) (lf 3825655861)) (node (lf 119311441764553) (lf 138001461231678) (lf 119311441764553) (lf 119311441764553)) (node (lf 3178785) (lf 855787292823371790) (lf 3178785) (lf 3178785))) (node (node (lf 18144022470673) (lf 126450683035676) (lf 140749300170800) (lf 18144022470673)) (node (lf 105015844126878) (lf 918836584605384762) (lf 105015844126878) (lf 105015844126878)) (node (lf 57731273252903) (lf 140749300523056) (lf 57731273252903) (lf 57731273252903)) (node (lf 3457359) (lf 846773496901402644) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1204357) (lf 3473755) (lf 1153025968144105492) (lf 1204357)) (node (lf 88255274414891845003001860) (lf 9371720695450234617886) (lf 882806688343162936) (lf 88255274414891845003001860)) (node (lf 13624729795) (lf 9371972912422530613306) (lf 13624729795) (lf 13624729795)) (node (lf 15638257865) (lf 118759873077336) (lf 15638257865) (lf 15638257865))) (node (node (lf 11476787339) (lf 126450682527751) (lf 1044917583902130198) (lf 11476787339)) (node (lf 12550758563) (lf 9298194927933650157598) (lf 17181671518) (lf 12550758563)) (node (lf 6107537483) (lf 14362034262) (lf 6107537483) (lf 6107537483)) (node (lf 1859795) (lf 675616915288408076) (lf 1859795) (lf 1859795))) (node (node (lf 5570224147) (lf 1105974) (lf 1153012774809681952) (lf 5570224147)) (node (lf 3691421747) (lf 7822257252446690033710) (lf 3691421747) (lf 3691421747)) (node (lf 121510330785941) (lf 124804905730068) (lf 121510330785941) (lf 121510330785941)) (node (lf 2105597) (lf 666610816484802574) (lf 2105597) (lf 2105597))) (node (node (lf 7969822190145161576596) (lf 11677319196) (lf 828753596270444582) (lf 7969822190145161576596)) (node (lf 103916399583387) (lf 918836583665713206) (lf 103916399583387) (lf 103916399583387)) (node (lf 52232909873183) (lf 1022425977802244128) (lf 52232909873183) (lf 52232909873183)) (node (lf 3408175) (lf 140747018469390) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1155205) (lf 3539303) (lf 828747003898298390) (lf 1155205)) (node (lf 1368103) (lf 837756396002263070) (lf 140750240579646) (lf 1368103)) (node (lf 125907840344261) (lf 9298122895628379537484) (lf 125907840344261) (lf 125907840344261)) (node (lf 1859787) (lf 1044959920871243838) (lf 1859787) (lf 1859787))) (node (node (lf 95117487743115) (lf 1035914782559158279) (lf 103365234343974) (lf 95117487743115)) (node (lf 103915728511141) (lf 1135001672419295276) (lf 103915728511141) (lf 103915728511141)) (node (lf 121509793849541) (lf 138553766936676) (lf 121509793849541) (lf 121509793849541)) (node (lf 16443416757) (lf 6493974566855176880140) (lf 16443416757) (lf 16443416757))) (node (node (lf 83417800140907063963435012) (lf 1035944469373550599) (lf 103364831084576) (lf 83417800140907063963435012)) (node (lf 11363716797751741415444) (lf 116559910174766) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 9003002018649834291348) (lf 140752723279892) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3195149) (lf 6493974567954688507918) (lf 3195149) (lf 3195149))) (node (node (lf 18144022421519) (lf 918836583665713180) (lf 140752253665318) (lf 18144022421519)) (node (lf 138551150198956) (lf 113255738097718) (lf 138551150198956) (lf 138551150198956)) (node (lf 17181638816) (lf 1022435873675477028) (lf 17181638816) (lf 17181638816)) (node (lf 3309881) (lf 675621314274443284) (lf 3309881) (lf 3309881)))) (node (node (node (lf 204817) (lf 3539315) (lf 846766899965755414) (lf 204817)) (node (lf 3288670247) (lf 9371783745845017919518) (lf 140753059151976) (lf 3288670247)) (node (lf 118211393167559) (lf 8412670173988967317582) (lf 118211393167559) (lf 118211393167559)) (node (lf 8523735087) (lf 15234482256) (lf 8523735087) (lf 8523735087))) (node (node (lf 96217938927759) (lf 1035922481221517356) (lf 104466222366782) (lf 96217938927759)) (node (lf 91277957943850287122169870) (lf 9371873825534146887724) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 13893189830) (lf 124807187365900) (lf 13893189830) (lf 13893189830)) (node (lf 2072827) (lf 1153018271025725452) (lf 2072827) (lf 2072827))) (node (node (lf 84023517546404981246148614) (lf 15301640199) (lf 891800692518862880) (lf 84023517546404981246148614)) (node (lf 9002839869819446395028) (lf 9372080992216517935150) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1108004270019068102) (lf 1044959918186889238) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3277079) (lf 1153012773601722382) (lf 3277079) (lf 3277079))) (node (node (lf 105014166282391) (lf 13825064988) (lf 120958896963632) (lf 105014166282391)) (node (lf 69823216705591) (lf 126450683035702) (lf 69823216705591) (lf 69823216705591)) (node (lf 107598678076773038304280612) (lf 103365904982064) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3260741) (lf 846764700808249364) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1253521) (lf 3473791) (lf 1153022669743390742) (lf 1253521)) (node (lf 12416589993) (lf 116558836432926) (lf 107758448410692) (lf 12416589993)) (node (lf 7047028807) (lf 126457662455886) (lf 7047028807) (lf 7047028807)) (node (lf 811091) (lf 6789041407241773760524) (lf 811091) (lf 811091))) (node (node (lf 5435957263) (lf 98964972716084) (lf 17181130832) (lf 5435957263)) (node (lf 855780697969049742) (lf 139649520484396) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 6107586579) (lf 1022407284896333838) (lf 6107586579) (lf 6107586579)) (node (lf 1139548161054572732) (lf 990896381021896716) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 2214797333) (lf 927828389891653660) (lf 7231952429390097743908) (lf 2214797333)) (node (lf 12416614568) (lf 954862083089530932) (lf 12416614568) (lf 12416614568)) (node (lf 14564368537) (lf 124809066528856) (lf 14564368537) (lf 14564368537)) (node (lf 3326241) (lf 103363623239694) (lf 3326241) (lf 3326241))) (node (node (lf 10805829777) (lf 15301640220) (lf 140749300285488) (lf 10805829777)) (node (lf 139650795946142) (lf 7822347331036307374138) (lf 139650795946142) (lf 139650795946142)) (node (lf 135805324288199) (lf 1022421581366280248) (lf 135805324288199) (lf 135805324288199)) (node (lf 3260753) (lf 7010591491709087449108) (lf 3260753) (lf 3260753)))))) (node (node (node (node (node (lf 90119) (lf 3490133) (lf 103364025778196) (lf 90119)) (node (lf 11476967587) (lf 17046683676) (lf 972880885953790008) (lf 11476967587)) (node (lf 1441185969377509408) (lf 116560715481146) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 1108013067185963174) (lf 124809335210040) (lf 1108013067185963174) (lf 1108013067185963174))) (node (node (lf 1646761) (lf 95666437472284) (lf 103364160110614) (lf 1646761)) (node (lf 3959791659) (lf 9298122870339612098590) (lf 120959567265862) (lf 3959791659)) (node (lf 7047094345) (lf 963886874530332756) (lf 7047094345) (lf 7047094345)) (node (lf 2056437) (lf 5903624713299868942348) (lf 2056437) (lf 2056437))) (node (node (lf 5436088337) (lf 12080021511) (lf 127558114033768) (lf 5436088337)) (node (lf 3288703017) (lf 9371756733043346669614) (lf 3288703017) (lf 3288703017)) (node (lf 14430134419) (lf 124807187382286) (lf 14430134419) (lf 14430134419)) (node (lf 14093884496544365527102) (lf 1153029266142167052) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 5973155865) (lf 1144001175226662940) (lf 990896382632509476) (lf 5973155865)) (node (lf 1531963) (lf 9371909858729212428340) (lf 1531963) (lf 1531963)) (node (lf 1558312547387064394) (lf 127558583795816) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 3309861) (lf 855762000834707470) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1204363) (lf 3318163) (lf 882786897133862932) (lf 1204363)) (node (lf 125905692565667) (lf 7600842271570151194654) (lf 120958627741752) (lf 125905692565667)) (node (lf 55530505150531) (lf 7822347340931912024140) (lf 55530505150531) (lf 55530505150531)) (node (lf 909421) (lf 16845865054) (lf 909421) (lf 909421))) (node (node (lf 1155085) (lf 139646432673799) (lf 103364831690784) (lf 1155085)) (node (lf 11068262641749675245580) (lf 783720896786710572) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 13758980235) (lf 126458199326806) (lf 13758980235) (lf 13758980235)) (node (lf 8389566565) (lf 747682209934393356) (lf 8389566565) (lf 8389566565))) (node (node (lf 10403111059) (lf 12482723847) (lf 792721501656055840) (lf 10403111059)) (node (lf 12550840499) (lf 7600977388355065577518) (lf 12550840499) (lf 12550840499)) (node (lf 119311307415701) (lf 124807187431444) (lf 119311307415701) (lf 119311307415701)) (node (lf 3449251) (lf 846759202847375374) (lf 3449251) (lf 3449251))) (node (node (lf 102265185853586) (lf 102258474139676) (lf 103365233737766) (lf 102265185853586)) (node (lf 9224227824150620029098) (lf 12482723894) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 69825364353055) (lf 124805307940896) (lf 69825364353055) (lf 69825364353055)) (node (lf 3309873) (lf 1044913185855619086) (lf 3309873) (lf 3309873)))) (node (node (node (lf 188423) (lf 3441003) (lf 140747824349206) (lf 188423)) (node (lf 88859811120682653817520134) (lf 1035914782559354910) (lf 140750643232836) (lf 88859811120682653817520134)) (node (lf 8412670170696942895236) (lf 1144026463994593356) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 137454121730218) (lf 124807723860036) (lf 137454121730218) (lf 137454121730218))) (node (node (lf 7527046280383705464964) (lf 10604306462) (lf 855780696558911536) (lf 7527046280383705464964)) (node (lf 792728653582860428) (lf 102266124582956) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 112713499443340) (lf 9372081023002843512934) (lf 112713499443340) (lf 112713499443340)) (node (lf 7986798679) (lf 720652912501719052) (lf 7986798679) (lf 7986798679))) (node (node (lf 117110136283283) (lf 1035945571099918422) (lf 140750106132512) (lf 117110136283283)) (node (lf 103915996995733) (lf 9298122879135705120814) (lf 103915996995733) (lf 103915996995733)) (node (lf 52232641470487) (lf 1022418280549646358) (lf 52232641470487) (lf 52232641470487)) (node (lf 3244303) (lf 990879888481452046) (lf 3244303) (lf 3244303))) (node (node (lf 52231030448159) (lf 1144016568389681180) (lf 828759093828583472) (lf 52231030448159)) (node (lf 4228341807) (lf 963886874261880886) (lf 4228341807) (lf 4228341807)) (node (lf 811075) (lf 1022418281623388198) (lf 811075) (lf 811075)) (node (lf 3506491) (lf 792718206745051156) (lf 3506491) (lf 3506491)))) (node (node (node (lf 598057) (lf 3375485) (lf 747680007824130070) (lf 598057)) (node (lf 7046766629) (lf 112160789856286) (lf 120959030394942) (lf 7046766629)) (node (lf 127008023044291) (lf 8412679181188222074958) (lf 127008023044291) (lf 127008023044291)) (node (lf 1900720) (lf 1044959922616074328) (lf 1900720) (lf 1900720))) (node (node (lf 113811198697611) (lf 1144008872412823596) (lf 17181409434) (lf 113811198697611)) (node (lf 97318524510351) (lf 963864884297777196) (lf 97318524510351) (lf 97318524510351)) (node (lf 1513254010252525640) (lf 1022435872064864268) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 1711436586065756268) (lf 828739303558807564) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 118208171532435) (lf 1144040758115811430) (lf 972865486751203360) (lf 118208171532435)) (node (lf 34638441930775) (lf 7896044232040197341236) (lf 34638441930775) (lf 34638441930775)) (node (lf 1108003719927611542) (lf 124805711085606) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3440925) (lf 846777894545326094) (lf 3440925) (lf 3440925))) (node (node (lf 105014031999119) (lf 1144030862041055260) (lf 7969849220534656024624) (lf 105014031999119)) (node (lf 69823216672815) (lf 15435874358) (lf 69823216672815) (lf 69823216672815)) (node (lf 134705543946405) (lf 1022425978875985968) (lf 134705543946405) (lf 134705543946405)) (node (lf 3227975) (lf 7231862348601457147924) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 155659) (lf 3227993) (lf 1044938477575929876) (lf 155659)) (node (lf 8338730055520019054755) (lf 6862963501421172195358) (lf 855785089639366712) (lf 8338730055520019054755)) (node (lf 175925618933792) (lf 117660227125306) (lf 175925618933792) (lf 175925618933792)) (node (lf 57731273498697) (lf 104466221916222) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 2885787659) (lf 9060139036) (lf 1153025968278323222) (lf 2885787659)) (node (lf 11745468587) (lf 10603937822) (lf 140750776680518) (lf 11745468587)) (node (lf 15638012103) (lf 125358553464916) (lf 15638012103) (lf 15638012103)) (node (lf 2056439) (lf 7010429357724455305228) (lf 2056439) (lf 2056439))) (node (node (lf 11879456911) (lf 1144013269854748679) (lf 6125057710773940551712) (lf 11879456911)) (node (lf 11879702701) (lf 963865983540707374) (lf 11879702701) (lf 11879702701)) (node (lf 48933972254741) (lf 1022435872199081998) (lf 48933972254741) (lf 48933972254741)) (node (lf 1153061709118619838) (lf 972854491634925580) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 14563877015) (lf 94564040146972) (lf 846773498109362214) (lf 14563877015)) (node (lf 1414197357163462698) (lf 125356405981236) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 16980353229) (lf 1022408385615937568) (lf 16980353229) (lf 16980353229)) (node (lf 3260711) (lf 882783598598979598) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1597587) (lf 3424613) (lf 81370169344020) (lf 1597587)) (node (lf 125906229469349) (lf 95668115193886) (lf 972878680890736696) (lf 125906229469349)) (node (lf 97926681079912863791333380) (lf 9298086866831360507980) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 909411) (lf 17181728956) (lf 909411) (lf 909411))) (node (node (lf 42333143965709) (lf 918821194462494750) (lf 972865490777735200) (lf 42333143965709)) (node (lf 11068532859376786243596) (lf 9371729710346070769708) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1679437) (lf 15301640282) (lf 1679437) (lf 1679437)) (node (lf 7852564533) (lf 855768600991481868) (lf 7852564533) (lf 7852564533))) (node (node (lf 14161240211) (lf 13690830855) (lf 828750297735561248) (lf 14161240211)) (node (lf 12550824083) (lf 7822347324439237607470) (lf 12550824083) (lf 12550824083)) (node (lf 134705007206549) (lf 1022425976996937748) (lf 134705007206549) (lf 134705007206549)) (node (lf 3383707) (lf 8559964868217642598414) (lf 3383707) (lf 3383707))) (node (node (lf 18143888187405) (lf 117653515976732) (lf 1044938478783889446) (lf 18143888187405)) (node (lf 9224227823600260169882) (lf 112156226453558) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14832836769) (lf 1022413883442593828) (lf 14832836769) (lf 14832836769)) (node (lf 3522869) (lf 6124994653782087483412) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1237127) (lf 3285391) (lf 846764700942467094) (lf 1237127)) (node (lf 783718705347707014) (lf 7527109338470707314718) (lf 17181409360) (lf 783718705347707014)) (node (lf 47834058006599) (lf 9298194953222417596492) (lf 47834058006599) (lf 47834058006599)) (node (lf 8389501005) (lf 1022435875957178438) (lf 8389501005) (lf 8389501005))) (node (node (lf 43432789811215) (lf 1144001175226662919) (lf 103366442303544) (lf 43432789811215)) (node (lf 1433647) (lf 112161729380396) (lf 1433647) (lf 1433647)) (node (lf 52232238784583) (lf 1022398488668962828) (lf 52232238784583) (lf 52232238784583)) (node (lf 17114783959) (lf 738667311011233804) (lf 17114783959) (lf 17114783959))) (node (node (lf 7822230218758660702340) (lf 1144031962157006934) (lf 855771896439357472) (lf 7822230218758660702340)) (node (lf 134702591025317) (lf 1135002771931217966) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311441748167) (lf 1022424877619511318) (lf 119311441748167) (lf 119311441748167)) (node (lf 3227925) (lf 1153011674090078222) (lf 3227925) (lf 3227925))) (node (node (lf 52231030431759) (lf 1035940071326973980) (lf 8560118009296671146032) (lf 52231030431759)) (node (lf 4228309023) (lf 117653784674358) (lf 4228309023) (lf 4228309023)) (node (lf 1859779) (lf 1022424878693253158) (lf 1859779) (lf 1859779)) (node (lf 3408193) (lf 84672328106004) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1253511) (lf 3473789) (lf 1153018271696814102) (lf 1253511)) (node (lf 11342766245) (lf 7896134291938117009438) (lf 1153040264614051902) (lf 11342766245)) (node (lf 8486466154191170060422) (lf 9371909873022863589454) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 958563) (lf 127558584336488) (lf 958563) (lf 958563))) (node (node (lf 7600842263877932630150) (lf 1026916381478387758) (lf 140750240301118) (lf 7600842263877932630150)) (node (lf 105015105904807) (lf 11543461932) (lf 105015105904807) (lf 105015105904807)) (node (lf 1513254010252492816) (lf 1044959917515800588) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 208915598835820) (lf 972880883000999948) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 963857191877664902) (lf 16912449543) (lf 140748226543648) (lf 963857191877664902)) (node (lf 93696104730989123407855654) (lf 112162266251316) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1549287205854838808) (lf 15235252378) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 3359007) (lf 990893082621181966) (lf 3359007) (lf 3359007))) (node (node (lf 855771900802154638) (lf 1135024762163740700) (lf 1153029268558086192) (lf 855771900802154638)) (node (lf 140200551866543) (lf 1144052852273938486) (lf 140200551866543) (lf 140200551866543)) (node (lf 9003056068993060733092) (lf 1044959919931719728) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3440973) (lf 6789149498030877360148) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 548899) (lf 3359067) (lf 990896381558767636) (lf 548899)) (node (lf 55528894308389) (lf 8486276979910565527582) (lf 1153025970560024632) (lf 55528894308389)) (node (lf 13356277955) (lf 1135009369000984634) (lf 13356277955) (lf 13356277955)) (node (lf 1621353596925313064) (lf 108864268427334) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 11476770955) (lf 8926216220) (lf 972859989193064470) (lf 11476770955)) (node (lf 11745452195) (lf 9298185920734395400222) (lf 17180639312) (lf 11745452195)) (node (lf 1044953874296258756) (lf 139652204838996) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 2056419) (lf 693636815382560780) (lf 2056419) (lf 2056419))) (node (node (lf 792721505079378060) (lf 442373) (lf 1153011675298037792) (lf 792721505079378060)) (node (lf 11879686289) (lf 1135002771930923054) (lf 11879686289) (lf 11879686289)) (node (lf 119311307530437) (lf 140752723230734) (lf 119311307530437) (lf 119311307530437)) (node (lf 17249067261) (lf 6789068429939049660430) (lf 17249067261) (lf 17249067261))) (node (node (lf 12416458905) (lf 1144008871808172060) (lf 846777896155938854) (lf 12416458905)) (node (lf 105016045559963) (lf 138550545711156) (lf 105016045559963) (lf 105016045559963)) (node (lf 69825364451415) (lf 124807187529760) (lf 69825364451415) (lf 69825364451415)) (node (lf 3440941) (lf 891790797853736974) (lf 3440941) (lf 3440941)))) (node (node (node (lf 172037) (lf 3408231) (lf 140752253517844) (lf 172037)) (node (lf 8412526037914533249156) (lf 810734800385507358) (lf 140749837156408) (lf 8412526037914533249156)) (node (lf 125907840311491) (lf 9371900864724097204300) (lf 125907840311491) (lf 125907840311491)) (node (lf 811051) (lf 124807321092158) (lf 811051) (lf 811051))) (node (node (lf 81000833945388945089052676) (lf 963857190736281630) (lf 140748227035168) (lf 81000833945388945089052676)) (node (lf 103915460059301) (lf 963864884029079596) (lf 103915460059301) (lf 103915460059301)) (node (lf 59928820162573) (lf 16912449626) (lf 59928820162573) (lf 59928820162573)) (node (lf 16980549813) (lf 84671791349772) (lf 16980549813) (lf 16980549813))) (node (node (lf 29139004497941) (lf 13825515598) (lf 1153022670414479392) (lf 29139004497941)) (node (lf 11363716797751741530148) (lf 9298086850338686091310) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 9003002018649834406036) (lf 138003474448404) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3260681) (lf 120956614983694) (lf 3260681) (lf 3260681))) (node (node (lf 156132597465100) (lf 442396) (lf 891803991993270310) (lf 156132597465100)) (node (lf 139100905971885) (lf 1144026463994478646) (lf 139100905971885) (lf 139100905971885)) (node (lf 14765719712) (lf 1022421580024102948) (lf 14765719712) (lf 14765719712)) (node (lf 3522871) (lf 675621313334919188) (lf 3522871) (lf 3522871)))) (node (node (node (lf 204807) (lf 3424627) (lf 8560009908611962896406) (lf 204807)) (node (lf 1035923583015338118) (lf 8412553054010376405022) (lf 14765490270) (lf 1035923583015338118)) (node (lf 98531217821732469624815622) (lf 9372081008709192351820) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449927759) (lf 140752723689542) (lf 7449927759) (lf 7449927759))) (node (node (lf 81605370723237347941498886) (lf 954857687928700972) (lf 120958628347960) (lf 81605370723237347941498886)) (node (lf 34637770711055) (lf 8486430109994477797420) (lf 34637770711055) (lf 34637770711055)) (node (lf 52232104501263) (lf 1022407284762116108) (lf 52232104501263) (lf 52232104501263)) (node (lf 1040507) (lf 846773496364531724) (lf 1040507) (lf 1040507))) (node (node (lf 47832447049751) (lf 138546787336199) (lf 7969876233336327274528) (lf 47832447049751)) (node (lf 6936804533563976614036) (lf 9298194936729743179822) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804250415255) (lf 124809334931478) (lf 135804250415255) (lf 135804250415255)) (node (lf 3162391) (lf 7969741115451901263886) (lf 3162391) (lf 3162391))) (node (node (lf 88521357615247) (lf 954876376337989660) (lf 891816092124102704) (lf 88521357615247)) (node (lf 8523341855) (lf 1135024762163740726) (lf 8523341855) (lf 8523341855)) (node (lf 64328477483045) (lf 1044959919260631078) (lf 64328477483045) (lf 64328477483045)) (node (lf 3178821) (lf 1044919785878257684) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1253509) (lf 3383707) (lf 7969822184643240591382) (lf 1253509)) (node (lf 11879653541) (lf 9371873817837565493278) (lf 891820483728162884) (lf 11879653541)) (node (lf 4899528773) (lf 1144027563506221134) (lf 4899528773) (lf 4899528773)) (node (lf 974947) (lf 5903597691702104670220) (lf 974947) (lf 974947))) (node (node (lf 1140973581) (lf 98964972421172) (lf 108861986684998) (lf 1140973581)) (node (lf 855780697969082534) (lf 126455380754476) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 6107603027) (lf 124804905680910) (lf 6107603027) (lf 6107603027)) (node (lf 1153060609606975676) (lf 140750105968652) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 2214797335) (lf 17046683655) (lf 7010555471708161441828) (lf 2214797335)) (node (lf 31339772813353) (lf 927840485325258804) (lf 31339772813353) (lf 31339772813353)) (node (lf 14564384969) (lf 124807724351556) (lf 14564384969) (lf 14564384969)) (node (lf 3211553) (lf 103363623125006) (lf 3211553) (lf 3211553))) (node (node (lf 2214846493) (lf 737308) (lf 1153040263674527792) (lf 2214846493)) (node (lf 139650796044462) (lf 112162668904506) (lf 139650796044462) (lf 139650796044462)) (node (lf 108203214782563847118798918) (lf 140754334122032) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3178833) (lf 990888684977258516) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1335429) (lf 3490139) (lf 7305793440084505690132) (lf 1335429)) (node (lf 95119098552483) (lf 6641611579735509680158) (lf 1153029269094957112) (lf 95119098552483)) (node (lf 14161600707) (lf 126456320278586) (lf 14161600707) (lf 14161600707)) (node (lf 15638257833) (lf 14765490275) (lf 15638257833) (lf 15638257833))) (node (node (lf 13624270987) (lf 229381) (lf 140747555454998) (lf 13624270987)) (node (lf 12550758539) (lf 9371981904228622581790) (lf 12550758539) (lf 12550758539)) (node (lf 6107553867) (lf 1135024762163773526) (lf 6107553867) (lf 6107553867)) (node (lf 1859763) (lf 990874390789013516) (lf 1859763) (lf 1859763))) (node (node (lf 10134659219) (lf 139647037456438) (lf 846773497706709024) (lf 10134659219)) (node (lf 3959857203) (lf 7896044228741662457902) (lf 3959857203) (lf 3959857203)) (node (lf 117112149942421) (lf 1022405086275698708) (lf 117112149942421) (lf 117112149942421)) (node (lf 3162371) (lf 1153002877996924942) (lf 3162371) (lf 3162371))) (node (node (lf 102815008776339) (lf 98962086723612) (lf 8560118003799113007142) (lf 102815008776339)) (node (lf 105015911276715) (lf 927843783054671926) (lf 105015911276715) (lf 105015911276715)) (node (lf 69825364451359) (lf 124805307826208) (lf 69825364451359) (lf 69825364451359)) (node (lf 3440943) (lf 972855591146553358) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1220741) (lf 3260777) (lf 103364429004822) (lf 1220741)) (node (lf 30239724216359) (lf 918821190502891550) (lf 107764756643908) (lf 30239724216359)) (node (lf 125908377215173) (lf 9371909871923351961676) (lf 125908377215173) (lf 125908377215173)) (node (lf 1859755) (lf 1022425980218163268) (lf 1859755) (lf 1859755))) (node (node (lf 112711552835723) (lf 1035914784774340638) (lf 120957420388390) (lf 112711552835723)) (node (lf 97318390243469) (lf 1144008871808253996) (lf 97318390243469) (lf 97318390243469)) (node (lf 112713566560397) (lf 139653278580836) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023543) (lf 846764700271378444) (lf 2023543) (lf 2023543))) (node (node (lf 83418980732527781374738436) (lf 14227767301) (lf 972880884343177248) (lf 83418980732527781374738436)) (node (lf 103916265447603) (lf 9371900848231422787630) (lf 103916265447603) (lf 103916265447603)) (node (lf 1761367) (lf 124804905746454) (lf 1761367) (lf 1761367)) (node (lf 3244301) (lf 6789122473134578204686) (lf 3244301) (lf 3244301))) (node (node (lf 34636831121431) (lf 954865381221548060) (lf 140748629196838) (lf 34636831121431)) (node (lf 1135011022429913260) (lf 1035941170838618166) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 140752254075040) (lf 124809335046180) (lf 140752254075040) (lf 140752254075040)) (node (lf 3359035) (lf 8559964871516177481748) (lf 3359035) (lf 3359035)))) (node (node (node (lf 335889) (lf 3252619) (lf 738672808569372694) (lf 335889)) (node (lf 3825541159) (lf 7600977379558972555294) (lf 990899682912272446) (lf 3825541159)) (node (lf 127007486189767) (lf 116562057658446) (lf 127007486189767) (lf 127007486189767)) (node (lf 7449731119) (lf 127558583386192) (lf 7449731119) (lf 7449731119))) (node (node (lf 113810124972175) (lf 11543085061) (lf 12617728080) (lf 113810124972175)) (node (lf 91277957943850287122137102) (lf 7896161321232462676012) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 113813011087502) (lf 1022421578413490188) (lf 113813011087502) (lf 113813011087502)) (node (lf 2089211) (lf 846777894411108364) (lf 2089211) (lf 2089211))) (node (node (lf 84023517546408279848181766) (lf 1144039658604183652) (lf 1153030366995988512) (lf 84023517546408279848181766)) (node (lf 9002857884217955877012) (lf 1035926877187260468) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 972895731106496662) (lf 140752723296278) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3293463) (lf 846773496498749454) (lf 3293463) (lf 3293463))) (node (node (lf 105014166282383) (lf 1144027563506122780) (lf 103365904941104) (lf 105014166282383)) (node (lf 34638576082975) (lf 737334) (lf 34638576082975) (lf 34638576082975)) (node (lf 107598678076771388835266596) (lf 124807187660848) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3293509) (lf 720657309608706068) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1384593) (lf 3506559) (lf 855787293360242710) (lf 1384593)) (node (lf 15637815465) (lf 9298113863140357341214) (lf 1044942872669454404) (lf 15637815465)) (node (lf 5436416069) (lf 9298194954321929224270) (lf 5436416069) (lf 5436416069)) (node (lf 811059) (lf 7010402336126691033100) (lf 811059) (lf 811059))) (node (node (lf 2214731789) (lf 1026919680013271092) (lf 120960775831640) (lf 2214731789)) (node (lf 855780147877691534) (lf 9372080991117006307372) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14430150867) (lf 1022408384407977998) (lf 14430150867) (lf 14430150867)) (node (lf 2089087) (lf 855760901323079692) (lf 2089087) (lf 2089087))) (node (node (lf 3825410069) (lf 963857187447488540) (lf 990893084097576996) (lf 3825410069)) (node (lf 12416614552) (lf 116560312827956) (lf 12416614552) (lf 12416614552)) (node (lf 977398781112287384) (lf 15235514522) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3178789) (lf 140750105985038) (lf 3178789) (lf 3178789))) (node (node (lf 88521290481808) (lf 1144039658134208540) (lf 855787295641944120) (lf 88521290481808)) (node (lf 4228325425) (lf 7896134307331279798330) (lf 4228325425) (lf 4228325425)) (node (lf 135805324288167) (lf 1022424879901212728) (lf 135805324288167) (lf 135805324288167)) (node (lf 3342673) (lf 7969822183543728963604) (lf 3342673) (lf 3342673)))))))
set_option maxRecDepth 524288 in
private def p38209 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11a45c984e101d22c145b086550d82171436b83e7274e17ea2b2c7290dc21e841d7936916f24ecc5c283a70c7a128c5c48b6f0b3e28e42b287270aaa4db2393c7290f424da45bc93b3170a2e242cf8a390aca136c0f78b610e52241448486e10f420ebc9b48b791712167c51c819f276a4ecc5c2856509b611740fd81fd01124ee4582863d07a21c9a9dcc24905fd4db62348b930dc207542ad855916c216f42db86a30de21a945cb864f07a21b922b2c6e1075e4ee49b6855f8aca1a4c2af53b99712126436b857316fe13dc2c388190e4a21e427180e9160a2d849dbc65d0dae1b141f38702a6db078427147a192122414196832f0f424ed49b647a1a6da4ecc5c2832f065a242448287a1006620e623184dc8f431ca43d08a3927662e145b0869f121203941e888390e4e2c1241cc32d26ee139417f827108d2094a394c8390e521a54350832d065e2d849db93b317094ede3d08a3907da2c1432e86c507861b5c48489051712166c5bc93b5276e11342348b930b8a09042fdc5fb26ce1c0a9dbc56703ce13929dac4ab095200ca41cd3b3170a20e49b653b38b2e2e2241cc83927631e8451c46e58dae1b949b793aca75f11a426e53ad8dae1b0432a870290730f0c484890503420fb40f2819f160a2d849c387278d8a197436b870310f61c9c41c93a709c611342348b93275317142fd53a7847a09049d48b928e531b841d687a10e5228e23d0c59f17111ca61e183ed160a2d8432e86c526d22de436b870310ea21f4397872910ce1e845c48597170a4e9c5cb83b515620a1418282db047a09045c993ab8b9a4ea623486d10c154e9e37486eb0d4e19443278b8f15622dbc2e593a589464caa9d1c6e90dd61aa432793a196fe162c5b746ef8c9e1aa4377470f87de1c3a9cfc27504de17aa9cec5cd0ba20942421c72f108618ea422c63b05b62114435879ca73718ec433887710854e6699782c5061e0942395c72b103d4e5e32793958b361b5c9c986e510ce1cbc40b887525a94e4e2cd849f0cb61b5c33686710e024b842c0539190d620629c7c4a7094a00ca970d2e110314e3601781a4a7171a8c210c0a3084204bc0195367a6ce21ea9c4c6790e014e1e2e785d100654e1636185a10e014e0e43787f190a21fc29c0c58f0df54dfe0cf81a100654df643c8725103221d439788670dca19c42c0537b8dae1c0a9b0d3610e054de68a9901d035e3c0a9bbc0e926eb0a641f682faa6e70a6417d53718b964caa9b7d35510e94db69b48b78a6d70f445b053698b362e223cfc5f90f3e4d9e4308838a6cb0a2416d536388a217ea9b0d35105b54d7e31d881d10a221229aec3210721153627a854c8e031b5c380535b8b1a1ad437a535990ea21dc3f65357902e4d5643b8866a6a721443d053518f42214443e534f807a4d1c0a54737909e1cda9a6c41708d90d86020826f040a08da1abc3570d1a0d829a5c05104e20ba412740c3807a0b0406153498e9a21943bb5347824a048c3515345864e0e9a9a1c0c301320a6c32353418d2a1a842ae515d88f612148ae533f807e064c044533d8c02123c98e533b8b9a191a99cc6bb06b54cde1028234a66b0d6c1ab86bb04f61892999c35b0d7a1784223533180a61074251846aa65f09c413782c4a65b367423c8d9ea6571b841498646a653066c24a9322a64f128c3235325851e0be2000c0130002143c216510f84ba098c887531d80a24c72991c05104e60222990c12102954c7e090819302954c76129803108dd4c6e0cb81fea633014c2478088a62f1b841fc531585864c22989c34906f54c46090834d02954c3e1629308a61b0e5c0d1530b822207fa984c03d01851e064328780a6070144981530784de01441028252a60b0ba4980530384a6007c044530180a209c412a40078026001c000806908a61cc43f1c8630fc51f063e0886b0ee14bfe36a92fb0b0a0e2c40b867325fb1cbc376c8670dd94bee36a87bf0f8e1cbc3958867103e4be62c185850ce24bde31586eca5eb0e3c979c6810b0d4bc614982cb058a0eb404a811301894b9610c92e4a5df1b7435986f6a5db4bb437688670e5e1efc42983890c6e1a0a976c6290c5a4bae341838925d3215c43087c2a5cf047c0a852e588561ab405985c30bbe20bc39387ef8f2e1fbc95fd2bf0c7212ea425c7f30c761cac42552e390ee1efa970c72510f14b7e2318032a57f194c95f52bb8b861abc32692baa5bb0c9c1af52db83d60bb40f452d98b8610ac35684bb0bbe029c10882ca8bd3172c2f452d78eb6217c3a352d58dae196c24f87010cf21602969c28707191f46440840d0e5b1cb43e852d182ae074a967c43700654b3611892cb8b9611042f852c98d56194437352c78dae4b1a960c6d725814b1e38287070cda189c37352b9871619cc95c52c1a5821cbc43386e90cda19cc382838b258b21e4961c86b0f814b0636b87bf10ea0e2c33d8704a57f02cc15652bd863e0e2295dc2190bbd4ae61c6862d0dcd4ade36b881710321cbc392886710f21b943138700a56b1d0c43187f6a5671b5c38288790e4a206424e8653256619f42c052b38dae1974142870306ff18ec43c886b10890df61bf808306f94ac61968252a55f1b64956c4f70b014aae36c838ca5530c1432e83d508121c0c953c7cd254b21dc43a52a3816606d2950c41d08e54a7e14482871555) (ReplayFast.packedGroup 6 0x53e01f814e82d3013c0b44153807e054a2f5c5cb0bd517be2e585ee8c13173430446078b9a181a302c5cd0c0908ce02082328477010411d4237808208da11cc0410471111602184448887010c221444980861122223c043088d112e021844a874f1b841d343a98dc20ea21d5c6e107550eb637083aca5931b5496445ed8b9617b22f8c5cb0be11bf636e86fc8df71b7437d46f78dba1bda37ac6dd0de9514e36a9452a73b01449ce471f8e3e0062a37c0eb013a51b604f8646a8d711bc2e7841f0d4551a6351813128c5519e31f829f053a1a8ca32c5050a0e00caa31c63f0c7a02949c35461a31e47041b4906aa8bf451c906840523c5517601780270959516e20e846ca8b3027c0765457809a014417c54558c9a086415454538db21b5c65d545180a6157aa27c5d10c7e08dc163544da46e10148b7544b83be16f2a24cf8905a646d2a23c65d0caa2d5aa22c4ff0a71510e77e9017035e4532a20c4ab01ca0292a1fc1af1d6950f60cd837aa877128c2705269a06a06bc788502ba05e3c74268902aa4cb3e1c93484d124c950e6011802503494bf636a92fc8bf3171432c86c90bf150de14493a187c24e822fcc2410bf14e8632e93558daa4d523dfd3a10f7d1bb636a86eca86b1a9c32486e78daa1b9a3ccc8510f3150ce01e8043099546e624f92aea2e30f441ea88ea907b11448dc47b7879a0c741ba85c30cb21b24120917106de18343db85f90fa620f2a18c28927991ba636a86e8a57b0a2495e542f8566191aa16c4f90b2e160a9aac6e710eb4d5443a47f590a21fd28a8c3d5079623b280dc5970e013c0680d8f01035e4542756d0a7035e3ab297ed2fd0f7d50ae439872d0811153e2a786a2906322049d647b58f6a508a3d6c83110a21eb2a14c2872799509e01e8041284b0c3c14782c68f2f20bc4308796a83b0c14a0e5423863a0dd41b75421a6a61f12974d2e90d051e7e32c86c904821e7c16f540384b6375a8cdc2e705da0eba05dc069280602ea8b8c041008645c48cf85d92335507e97187cca83b0a1416d541b90a220c2a0cc6df0dc20bb41fd54178caa17daa0ac6df0dc20bb41fb473590be1cd403454138ffe07e43e5877ca82313bc9f1d3e300d14fb603493ed0435503e417886110d950360c68088a81715540f7540990161d5e4318756a80f20ec40e5405832e4fba42ac86b10aa1a0a9fbc1f927ee1d6a3a6c8650e99500e39e8732a803046c0ad53178dbe4c5a9ffc18f02d14ff643d87b390c21eca42bc86110ae1a0a9fdc747101f217c40753f98eea1d0e4318742a7ef217c3bc53dba7ee4f6c64f53f78b2e168463a53f587960f445d453f38ff21cf6432873ca7e306649f7c11501114fb63c08732a7d74b0c3d853e98ae21cde034873710214f9e03484f127c74f8c39a53e5901e4f8e42f87faa7c3013417f53df8e8e1e0e42f8782a7bb4a9c204481f833602220d4c6c30b2e13e42c1881f10561f1c43f838d0c661c220d3c1a9004e069a9edc59b18d94f6618782faa5ef4abc35492f68b130e343e485888a7b098c10d45358a6a1a2c29e53d78ca21baa9eac32f065a4e3a387c6df0e1d1f263e487d310414d6e36e935a9013218440452f58db64bd29e9c7d30f911ed63da883b90a220ea9aec6db07ba4d729e8c30505b90e2636d832107b60e2243ac8750f7e1c0e36b87030cf60e229e7d2e310cd4f3636d83c526b94bce36d83c9279a0e2c31c92f2a79b0f2495553cb8dc21bdc34683a6a6c717149b153c98d82195438053c7860210329e2c4510bed4da65c99368a78709f41c253a3860a10329c4c4a309894ab624980889563183433148698e6e01a23dec8270f791cbe2b993888acb159439788692539205e37083ef0e251cbe5588b9717121b642b293a310ce1cbc40b92aca77f180431253a18e5e1e4a96ccb930e014ab636c85850b0612749d04ab1971221a42b293bf0b1e163495689a316de2dfc40b849d0e5e1fb441693c325de2e3c325842b097602cc558829325b14f0e2b28b89277e4ab440b872f0fda1e4c2c68b7f0b1e2dbc24e89a310d20ed43798ab10166194c25d842508562e3c2e585f104220abc9e0c3010cd12126424863aa77f21a42b2929ca77b1b3c38649098daa1b0c382486992122e22392c72510d14ab636c858f0b1a2dbc5bf849d25594df636c849d0c9e4df29ddc2990c8d4ece38d8b98a74313dc9d053b181d213829d3c44109894e2627f8560a6db1b8414c83ef074e1a5438a49098e3624229b5c877102d24262b2871d172e2e4c36c8b9926d2205c39788671212189c37553698db216142c18631271124262b289088e0f1b5c38353618cb61c1a97cc6d50ca20c14375840d256721a443587cea17b1b143824b938daa21d443c872f0e4a219c40c92f8960b049c0d24909a6d61c1a3d0c3d525651ca62808503006515962b28b888bf7037c18c45658bf62e642cb8b850b362de42b2829315620a64582830507aa197436b863f05062d8436293a726c11c9e13f83188bf7159414c8b05053a191431f86e112122e2439383a3072a0fc45b08a390b3216745c28b79275e4e9c12b90bc8acb17ec5c2856517321b845c4859914720fc4393c71b0e2517ee2b28b990d9e1b8438d870c8acb4ec49b48b790aca137437087290f420ebc9d98b8526d22de42b281a1033e24144849387089a)) (q (ReplayFast.packedGroup 6 0x1612a9ad3b50c8d523e35d948eaa67519c1d653af89464ebaa98c6bb0bd154be0498032aa5b1aac373552b8ca20aa2a94c18902d1549e19383acaa4b08c42f5552384820b6aa90c5c50d92215aa8fc327075154765c98704a687197c9a1551b853e0eaa966c6b92599546635586e887130a1c1c455178e76219aa8ac4170a71544e190838aa5f74bec1c55511831e05baa87c773104154363d78682aa1709cc12a5509810211129c5c70b27164caaa83c305081154162b9950389fe14daa80c6bd06b553fe0cb8382a9fb10d429954fb864e0d6aa7cc397034d534e2d394d2a12f425c0de8f9ea9ef062c0b454f5846217c2a79c31f071d53c61cb83f8a9df0a4c1d354ed864e1a8aa75c29907f94f8e9f184eaa99f533c42954e98e5621fc38254e78e4a1b9aa72c6a70dcd538e04e80f2a9c30a4c9a254df812e4c22a6ec2250589536e27b94c8a9b312d4a6bc87129ab1dac0da54d387ae4d8220dc41b08855346366870ca56f4adc2c0862b0c621b9c9b78700a99f1cac43f94cea9931aa495c92b70b0221e4a6454cf87ae1c12a66c7d30ff5532e9528581299318c438054c7a6de1b9a104c20904655316373880710e1530e20b846aa9831b9ca5fd3cf071552f62c786f4a97713fc29954b984ea093aa5bc19306f552d60598ec6a96710b43f08068a9631acc37a54af8b16131221ec43d0bd152b642a8878a9570a6417f53d788564f5aa54c09b01d5529e13c8382a94b049ca51c18d02d15286017846ca93f1ccc3c88242a93b163429b549b8326052aa4cc299074d525ea378584a92b026c0795493a68e052aa26d44d23f94e663259398a7af4f5c98854918b1e16eaa47c23106b1523643c93912621522e32886e6a50710ac94152b9a7221c9495c54898e421d12a43c15d290b1d5c39154838b16110427f85730d7214ca9d3c4a30b164e9aa40c09b01d951fe25184dca8fb193c373547b8d7211042f45479a6ae1ba2a3bc64f282e51be9ab86e6a89f4f3c1c647f58fea2072a16c5910de9505e27c9405893a1602a00c49f0b014f5e288880310354f160938168a77312742c253998856176a9a7c10f01e14d0e142882ea667105c23753138a4215fa988c49d255d02ee01a80ba8b131b6c2c4530d80864cca97bc27907014bc637092f0a5eb1b5497652d5809a51ba969c5cb289d4af624e92f483531b6c0d452b98daa4bda954c0512731466e0c8934ea17b00f49a148778daa4ae2435c6d725511e7e2e2879e90cb1b1c9e248638b364b52430c6e12335217e36d92bc90bb011ca00485b8b8a505a42cc27d2809214e36b942c90a31b6c969453d807214f2427c6d527ad213614b93b890931b5c85e400189020002420c193262120fe13c931290570254986438d8db60e322edc5c30bb504f601b813c8bef17142fb421d8072087210dc039043510be01d842e885b00ec2164431807610c205cc035017102d601a80b4816f00d405b415d808e05720adc04702b50586023816082bf011c0af4159808e05620a0c0370281034e02280d281af011406b40d5808a035206cc04501b109160248244848f012412342438092090a0a1c037028510ce01d8432827f00dc09f44558096115222bc04b08ad114e025845288b3012c22c47058dae1c123cac86b0f291d9643587648e7721dc39d476f90ee1dba3eec84f0fb91e3e427878e8f0b213c3c24741909e1d023fec84f107d1d2642787488fd3213c3fe47e7909e1fa23edc85f0fb51e3642f878c8eb7217c3ad474f90be1d3a3e9c85f0fcd1ebe3e987ae8f371f4c3cd47738fa61dca3b6c7d30ed9201e41588068fe720ac3f9476b90561daa417c8511091105643084148f5721843d5480390c2200a414c861105d1f2e3e588288fc31f2c3f048158f9620523ffc7cb0ffd1fae3e587ea904f209c42047a7904e1e9a3c8c8270f211e1e41387868e43219439047d990ca1f6238fc8630e3d208e43188228f17218c3c5468390ba1a0a423c85b0d051f5642c86828e77214c341463b909a18ea39cc8470c7510563ea841480d31cec03447338e7201a2398c73300d11c8e398806880331c8c00c47218e420062a3ac42b0c961ab425d80a7059608442ef54738b3e0f8c1c586810dae0e3431c867b0c6651c6384881990f221ac40c8580a6c31b5c9b043918db60e421c5c6db07150e3e36d838e8dd71b5437547098dae1c222c2c6d90b09160636c85808b071b642c145878db2161a2eec5c30bb9177e2e185dea5cb194c972545b80a6516aa2cc04d28b14ffe02793fea7b30a3c9ec53bd8dbe4ef2061c11301854e7e2e5939ea69b014c9a653818dba4e029c2c65b27094d163709344a66f09bc99b531f807e4c7a99ec27526794c8601f9320849f0144127425180a20942129c05104a5095e028825688df014c237447380a611ca236c05308d911ae029846a88e3014c23852a180a64a82388c6df0e211c4e36f87128e1b1b7c38647158dbe1c5212ac05104a908d60208234a563014495843af8dc20eba37cc6dd0df1032601e80c8818b00f4062420f8ba2083a211c5cf0845054601f8150829b00fc0a6414b807e052a077c04d01dd03ce02680f28c17173430552e7807e4b9a0b5c04f02d505b6027816c82e3013c0b8416f809e05ba078c04d01e103ae02680ea81db013407640c7807a031a065c03d0195) (q (ReplayFast.packedGroup 6 0x3e4408f89431e3d5b0eb608fa12d8605b40c585bcad87107c017811f1e3e179c35d84471f22250e28789428bcf107c0248f5d2c6e3dcc4a189070a1e0ccc7c88f4f0bce111ab60c04b1f32063cb5fc48d0afd5af60b6802f2ca6180c23753ef8c06094a441c18b03ba05bc0b481290ab117be0248f5d00963e6468c8d170bde094c016820d0ab205b22f7c0491eba012c7cc804f1a32345c301965302da220c2308088883f107c7a5818b00923d740258f99009e346468b96bd0c06594c0b6816908c207747c485ef29fe3dcc1ff8f6511064fbab5ec0491eba012c7cc8d191a2e5af4017802d0252094c2ac808708dd5af60c580491eba012c7cc8d191a2e05b40b4855903ba08347c482530bdf09c41398f6507fe3dca20fc0491eba012c7cc8d191a2e5aec2ac85ef0c06594c20f86a28ab315642ad86a2ad7701247ae96bb041a5af4ad68f72ad7b10142008f6526963e22b5dc27104e65ae67b284051ee517be0248f5d00963e649998f91260e4cf47a785ef1f565ade2ec895ca63b0214041931cad6b09cc12956b3823e06240b656b18312063478f83331ee55abe1028232a85b1ad4a1656ad82264c22b55c32d053a0e9ab54c19102955a9e30594b90c095a962f8827b0bd15a8e3118666ad430654990569f8226131ab4ec11109915a6e08694a8ad33013c02681f0ad2f065c1c254c989ee166ca6456958b9a1b44ab256938a72130c29b556589fe5592b48c5810e5621fc9c2550d84325432b47c6c3256d21962e28864ad1b4d5c2c3568b863a1b2c39d512fa24245241ff912ead1311a4368855ca0371b0c80d56878b9a4c9ab42d3d311024dea965c6b925955a0e38b86f6ad030f449bd567fa6f618cc1c8567d8c32198ab3dc1fb0af216f2b3cc8430f2559de41787d4aceb07f42de550dab9e0c74a865673a83620723f9c7f3106559c6249844aacdf124c222566d8e3a52f2b35d41f081159a638b92eeaccf0a1c1c8499987a22662b32c71926b5598e0c6966185020e0a3e8c1f707ae1f449bd565f864e4b741ac81930299597634a83acacb7179429c5659a54a4dea0b1c02d004e058c9b356578666086a998d3310c8d59560b69653825604a435156518126042c98480c52bba03acb27c4a32a8d593601681db29ed592e08681d703fd5926291963cac8f58d439156458a1e590e08d8140ac8313043235413820e504c274563f865a0a741d6563d83220532b1dc4810666587c10d87870fbd58e62fa8244ac6f06341398380ac6b1d5c3c58159048606ec16780eaac6700d40818722ac6317f42a9846eac5f03fc01a804702361cc43a69628ac5b00b401481aaac57065c08692acac5306bc09f56278be21892b12c5ad0cd1588e35d85f0ac431fac3b0561f8a1e104c216561d80fa0312848c04b008e42423d3c7330f4e0c22b0dc3d52c330f1c1e68baaac2f056400a8242ac2b1a143498536ac270fcc38956118fc21d5241fc197107d583e0cd8382ac1b049c9ff560b88fa1cd2b04c6450589581e35b86fcac0b060408d854502b9580e02e805f06f1580602e805f0a4b1ef41bc45178a2e149435155ff825a02541cd81aaabfb0cac1c055fb8bca111aafcc12d0d4557de08d813eabeb09ec016934706aa57ce2f18236abe309bc12755ef8aaa05b2af6c5fd0c4957ae090814cabd3025406255e781420692af2c3690402091a3a2c08d01aa02dc39e8744abc7118c22140d7811a035aaf0c5230299577e2f08525088d5776049810b01d91c0e95292e30e05576e36d95d9105e1f1443e8702abb319dc33f95d7a6f657569628390a5bf51949b3855d02ce4b7aae9c277046d574613c8234ab9f0c741ba8336ab9b080410e82470ba617cc31252ad80864ab2ae5c485020e5042696c037007634b2ae4c3f701d20fe2ae3c6ad0d5e2dfaae2c6bd0e5214e2ae1c62726f55706974885eab7f03ec07c9120ab7b064c1a5838489db041c07e8f3c89cf139c03084ecab770bd41fe55b98cba0a249aa55b7890a397aadac19306bd506608782ed28324b5230bc733104e185aad9cd530a863972ad8c085010e0e0aad4c07f2b5156be03f807d070956b60c68382a6cf51942b0485b8d824eb49b3885aab571a543508560ab5301f41c155a7810a0e0a999c48b26655696100821aab470afc11a55a185da043c18c559f808600f4263559d864e53ae1d694eb0751565e14995972ae1566e0ca8152ab330a4c1d555978d1a0eb2acad36f0dd506e605981b8ab274dbc37455918222032aac7c18b02dd56363a68758ab1702540d2558981360692ac3c65d0e1156163d58338ab071adc1d986f6ab031ac4abfc375063a55f609d8338aaf7099c43455798d52522aa9ec64b2a79142618f838a883f107c2845577893a12eaabac13b0a2955ce9b58762aae30ed437b556f87ae4b1a9f9d3f3017155b632786eaaad7049c0b552c790fe21c4963556985121622ab3c0b3036d559635e86a2aaaf208439593d310fe555aab1c07d0299558605984baaabf04cc1b9835aaabb1b442348604aab70fa442455598c720e42aabc3e32aab1c1c38286330cf60e42aa9c3eb2aa31974383554f8d521ba2aa6c6b70ded552e14782c8aa930a3c17d5547851e191aaa2c219066d550e35c86a2aa8313dc2c1553f87de1c52a9ec42b0bbd54ee118835eaa730e6c3515537a5c2) (ReplayFast.packedGroup 6 0x4f400780b6aea3130c2908442ae9f012c20994b286870a04312414f829e0d0c1a886a2ae9b0704b6b531f86964c7aba5c0970132191aba4c5e508895d1e26a81c501a957ee24995faad5f09bcb57574589a20352b88c0372e215d0e01b8181090a5c42ba0c1e529515cfe04684b501711be62c686b50df15cf60c7956a930325f44c0859b130d5cee0859308a7e700f4088808889d711fc07e84b5011a4fcc27547e58fb21f9242fc3c710bd1c0e1e582870e054f7636283d106ea4f749bd5607876e581ab9cc4db0c8d0b9e1738646ae6f11d404087d72c3e12bc06257358a8a056a157c2a501710a9e153862d055d5cce247860128b55cbe2f183608f0f08043c887872e5d5cc610080490e621ccc3c087912e5f086c1828242ae5b00c411b557b807205ec02384892af55cae973813eabc30654af05729805203aab93c25b04020872b92c07d010215fab91c7e710d200142295721813a0b9c077534983f24d2409f571f80761204434571d8d6e1acc11b571b858a0b2c08980c49abb15146ae571981364e1a693cd271bf55c5e07c8d0cae2b148cb8256ff9a3e06046d0540382ea046c0ac4dc1adfe392423f8e5e9b5b36b4a018dc0ae2706140be8d32ae2321a43a8813eae1f042c04980eaae1b09dc333570b808200f416557099bf610146ef55d38b961744ae95707821203ec68657058312047c0a64d279a4e0ccc6da55a78b9a172c14095a70c495c0e209805aab6b0df4ada83829b5b099c1308dacae0300ec01c8db8adff121c2418e40a7db08049f64ca38d12328c38e86f6adfb03fc0838ce4adf714b42618448adf3143c64456f7806e00ec69556f599ba06bc69356bb804601b40624d898d221a742ae863d09ba347c6cf8d9d1b425aec6c48da6ade70d347d056f183265bbe13e838299ff01240228cfeaddb024c07756eba65e094a6e2cdc51bde09746eb4dc584d609846e24e698eba056a6d5c0851b55328e1db837d194536ae04383849b13133c2a08c5899471a246d58ca30b6616bc37a4ca39b560ed41db86890e3a52f49ad8e692dce36240d381d51ce6328c6af56e983165ac60ee81fe99471a4434e81550ac2150c2e585cf089227b46448ca3170a5ac461d56e78322054ab72c38b03661dac3e356e382b650242b5405b8a82016a6d5cdab2dba3832b70c12102a136ae6d5963b8e3a198a2f3c1890bcd36ae38e963b0b961734312827f1b5558ee249848f092a021c04283b72d8617342e882a10e3a19a49ad82c1061e054c1288e4b1b8633c47348e571cc234f46ec8265096a0804b1d56df88f21cc2b6ec6f11c0d5b6e2e585cd0502189404283849f43172c2e88fa0adb3009c0624d659ad635941998d1cadaf05dc0ad56d58fba1d72b69c04b008e3542b68c4950c495b3e06f84e0ad9b17342e88252ad9710146f456c9871e5b1e31c8586ad87172c2e8827b046d5b0613d82c6ad7b392c2878e68ad77366c2878da0ad6304ec2158d2aac6f0c5c33455ef8b96173c2908446911b209c39947b585a61e9a2fcc6c9079a17e412087b4911322244468088aa4b2e241ba8bde92ef00fc4bb541f8326054a9fec87925860e2a9dfcce9035e34d298ece0b080a37ba7d5cda31c0e10146f54fa184f208da7c8c6af0bb20cda6f9cd931b1a0ccc68f4dab9b5638342028df29f130c3c1fb4f4f9ca639942a28d589e3f0c3c3324d1985020dea4bbc121012a4e1a4a1c5232b35241e41093d3071523ee38b870c91070f14a1487fda83e103239bc6bb2a4917be24793be80af011c02b8f3086ab1cdc2b5405b890a133c22994cd09d101662b687e71021015e02b85d300923d7468b8d1900963e64441860306aa594c3008fab0be6016c02c86130ffa20442f788fb02d9015e02b80491eba58dc7b98d171a32012c7cc88830c060d54b2983611e9e241cb58833302963c7a1aac04b1f3201247ae88830c023eac02b83550d7258dc1b08f7312863d3a441c0491eba012c7cc8d191a2e220c129802d041a25dc2ac931d02d925de0258f9900923d7444193071e9e015c1aa86b92c6e3dcc4a18fab091e18924a1c6b92d6e3e44483853106663c7a493c18f2bdd220e0248f5d260e3d3c0248f5d04e63dcc0418057120e0ccc78f85e7823e052a02bc3550092012c7cc81551a32345c35e80570ab20c6c19385e7277a246c493897712ca1b141ee837127fa4eb22f3c04b1f32015ca688d171a320d5435e85592d763d2c4418f8912360f444bb405786aa0cc4285800900ae179c0a488fb1e3e20343a681408bcf179c1aa86bd00923d740258f991a32345cb5e48fb86aa142c02b805b031e15c47d045ef86aa142c0258f9900ae016c29f85550ada3e822f3c355010e021404086bd0bdd107e0c785552d7d0d5620f804b1f32250c2aa8fa12d860d5478f88fb1f22105cb6286bb0bcd23ee1aa8f1f00963e644a185551f4214fc0248f5d0a1e5b1c47d96c10ba60d847a783332c6e3dcab63c50f0a7e002402b805b06620504973c755102a15aa1aad6c300963e6420f80491eba4b9c1aa86bb1e9e5b147c896b71f564efe13a93bead8b105c22356c380963e644a185551f4214fc0248f5d010e1184247848b260e094c7d58f911e9e00b42ec96c10a1e3c7cb1e85bcad83003402b805b0ad610c43ee88109287012c7cc96c11f425b0c042848b02da)))) (q (q (ReplayFast.packedGroup 6 0xdc09280271bbe3784bb484330fb2203439897a705720314998853f0ad95e9ebb08ed6aed3009c25780c52ed15e7e2878175008e00dc09280f527d15da676b84b523b15d8eaf685e30ba63fd46f08ddf25ce475ca1e91d50a1e05d40238037024a009c00e8331065608c4b22835b0ea21f74434843301ea12bc98c80c7032e3b5c07f911eabdb37846ef92e723ae50f48ea848f1fea05d40238155006e049408c802d046e0cc419596450e961d443ab88692bda4cd4300946127de0572af6c01d01ea4c640cb95f4ab8b009c012801d005a5712a1ec48f004e009400e802d005e57ec2f28729046e0cac35e95ed0d454b9e7fa8175008e00dc0928119004e009400e802d005e4b9ca1e91db019e475424995fb0bca5d242858729046e0cc435e81412d261d4476b88692ec3040c8ec40cf8a8a05d40238037024a0464013802d0826143cb9b9645066208dc2e984310fae1f643f18757019e1cc2b9bc545008e049408c80270e961d443f1875710d2033e229973501ea133406796d583765e32b2dc155004a007401680f50112066c0cc91c128c2447c1b3824f01f25da2973c47b08ee476c97391d4ac4315248ef55fd833257d688f930d820e476222bd62108ad4b9e24a802d005e57ec2f28237065657f4986435182ea011c0928027092647648ea96332e6e3b5a092c02d04b2019cbc2906b024a4704132826d22ea47841a8848f092a124c8eb91db23aa57d47fa92e706620ddc11b85d32c3957d609291c104da4784132917504be463c12c802d1bbe3784afa4351824a470413691e104ca45d412f918f04b200b46ef8de106a257d6bcf95f486a304948e0825f231e0964016835104a5587628784132c0a5b542184351824a4704132917504da478412f918f005a09641a885ff2be6377c6f097a7025a4312a80c19927e50d460178125238209948ba826d23c20d44afd91d51fea097c8c7978520d60cc419593350c02475c97391db287b58948ee4351824a0d44195950086a3009400e802d004e1ca409291c104da4784132917504b208dcaf985e5262614e2092c35123c2099c8ba802d04b250f4119823704c2463c127828f05920494a3d80272c3a0deaa1ec259005a0d448f08261231e094c1339175004a007401381250e52142c03181191bbe37841988147069e3fd4301814123ae1d5440a943d2626476aa1ed78520d6019c031976086a3009400e802d004e04943948259005e377c6f097631fea0d448eb848f2f42463c12d9175287a1af41a785fd2c62596c312543da87a08dcaf9965aaec7051ca5b435186a20cc41be435182660494285978520d6019c0318259023205043aa881506a24754afe91db2ec315142b555fd892600bc6f0819b2f32577ca1e95fd06be5a549a3c5e50c490d4608c8063024a142c0a087510fba5e14835806704b2378420992e70862476c2e9819b2f321254a1e86252bfa5a52092d78520d60964017934723ae0df4198832b2ec604947fa976106be57ec1a85761824a3fd4bb1837d06624d1c8eb978520d6096401786bb2f3a0d468ea92e72f510496bb1837d065609640168ddf1bc204941a897610d465eae8c7979f8bfe094a973c54500ce018cb22850f25cd5d8ebc2906b268e475c1be8331005a4784133917504b209848c7824f069a3fd4bb182352f3e476c14782c929fe447cb9e978520d6018c08c802f1bbe3784b9a875923ba1d34b20964508924752bd2c1d72ca15d8e01693472f4a1a14bb185e8af53583c8ed5763a3c2099c8ba837d046209641c1802d268e09648f08261231e094c2f9837d2f0a099c8ba834d1fea0cc48eb906b00ce018c02f8119005e021403e819b032e110c8ed911f095e1514bd48ed7035e04f43a587510fc61d04bb18456af53009c98447e588ae1f9421857a584b24784130918f0c0a094abd0c60104a54d1e12c802d1bbe3784bcf91db2f424d1c7fa837d06620cac1af97a523c209848c782530c065e9e351812f21895e96bc2906b00ce018c01795fb23aa143cb228755102a15acbc2906b27df150c8ef534784b200b46ef8de103264d1c1c0976127de463abd0d7a106f95e8e127918eaf431a2c3428ddf1bc20d3c35d917504b6099c8c785ef23c15e7e12c960eaf3b124c223579b891e11babccd3132f295e5e26180c4af2b066cbc9c4950afd5e4608880c4aed35da47af578f82224c22bc6c0ed1ebd5e2e129918eaf1306f4bc3d06b2f0b049c86257838a16143c22191d4af03105c2458442aeff1b3c38a577d88f2114a3a2c0f7096a13543a2577983aa55aabbac08d01ee0352bb4c2f523a54c4e98991deae7b377c6f081bb037a59447af5313aed25d9488f857b0ae615f4b9e91dd0b5a148c989858b1fea47648ea97752ef23b5abbdc12702d95de686295e92eef01fc1c1945eaee7024cbb9577588fe12d40d789cd282616544e5577382160312bb8c54908a55dbeaee83ed2dd95db613d9318ae7b06ec0e0973caed713a43fd87f70fb61d0c216801301a95da6bb2911f0ae615f40be81771fea41acbb3c11f02d95cf6835973d21895d962d991e2aec7004c05b576184be096c8e0834d22e95d7e04a930eaebb0484af0560b8096582abadc01d004a0222bacc01b00460222babd34702990d3e1a783410d455d5623c84cf09d15d4e20c84448e9f1fec3fc874f0e7a) (q (ReplayFast.packedGroup 6 0x33e8358047002e47841a891db091202b47fa8037024a00b412391d70a8a11dc88f80cf23aa0bbc07a8111021a582c3918ed71ebe47643a387e309a2035c22c82cf0bea5e8a067c35123b6005c8f08489015a3fd401b8413019e5cdc8ba97992c890bbe8ec801723c20d448ed80ad1fea009c2f082ef1dae15b6bcb91dc85df005c8f0835123b6065c8e08085008e12240568ff5006e049408c802d005e377c6f081032c6621a48ee8757102205742b695ed06ce5e0c12791d3097a0bbc32345e1808e1224092802723ba5e5c76b96330eae21740dd81fe88ef47848ed8489004e06bc2f08ed723ba125c0409796848f41ac00b91e106a2476c24480ad1fea049423b848b23b2475428793ef008e00dc6ef8de10ad60d54405810301fa1d5c12345e1806e049401781af1dae477498696d506a911de83585e108ee477c0dd835123b602b408c8025003a150c0e081cb039a057488f90c51ebe474c08694a905ea57b404445e1802e47841a891db015a1d8440a91df0a8612242b74477a0d60d448ed80ad02324fbc0ad4351815a005c8f08ff5006e049408c802d005e377c6f09765223e0d448eb848d23b2041c24384772f0a06bc8358ed7008e5cf439187430eae056c0ac853f08d613342f0824f059e03647af80e92ca11786a30819b262511de00b91e123b2121cbb2911f015a3fd4bc38037024a477c08380470382113e434877b03f10d468ec804b024a005c8f0847d015a3fd401b9765223e041c39187572c161de4bc2906b06a207dcb10885c86a3447c0fc834f8382477a123ced710ba3d7c0dd9650815b3fd40be81812bfa447a00bcff5004a0d4400b817d0302447ca8091da802f0d44056834f22ea3fd4012801d002e476c24a9501223e091c044931301ea042c29f8f5f2f124fdc42e9786848f0094a80911f092a4b9c01b8125023200b40c7819b20d64704199813d0e961d443a187570f161e14bb1840123ae474c12384772cb6093c43482cf05ea3d7cbc480d9089e217223bc119027a1d2c3ab911f2e7a0562123d18f28c2573200bc35125ce02b47fa8125023200740178477027e1d2c3a8878b0fba178499c84af2eee4754240971f2c3e10cc21691d70ba6005c24793190bde18948c785f3048e57d4af6c18b032e518299ccff5015a4b9c1a8802f08ee5b642f0c12502324ce223bc50b0a1e47548ee84930986110a1a8cff5015a4b9c76b83510bc211dc8ed8119024a5d84ba1533981ea5d0a23bd2e7024a0464012801d005e1254aef91d52f0a41ac0ba813f0e961d5c23b808901ea4ce4b88447782ea04940cc9769223e475c23b962ea6274c4c2bf45e19fea377c6f085e102ea06040bf906b23b64704af696528bc33b5cbb08ff5015a3b5c1a892e702320494b888475005e377c6f090c5025e04b435197a723b658c42f057a782320494ba1d74323b15e7e2fe846c86a34b9c7fa8037024a00bc285835123b6060428791d50926110c25791d9020612149f3574f8ff613c21a8c50b015a0d3c8ba8ff523ba5e1c0ba8037023216bc88f80ff06a204f4198833323825d360cd8d1886a3011c24a812502321d2c3a8875710d20d44bb485e1a3ae11e48ec43518b5e447c2bf853f02735d348ef40ad869e45d47fa80ad027204ecba7979f1dae43148ee8127025e04b483597a906a2011c2858037024a00b40178ddf1bc2143c8ea844723b2174c2f08103090a1a8c39887812e4e5eaabcfc027004a0444062950123b6143c8ea977789864772a80c4952a015d3e09c850b006e049408c802f223e06bc8628ed723ba049c986906b008e0d44b9e96d523b65d448ea91d908fe21a43ae96d70a7e5e542d6945eadab143cbc184c323a902b61a791751fea5b54bc2906b015a447c0d78ed723ba5d3c8ed930d2f3e05d40238037024a0464434875102820cc4199837d23815d3e88f8175006e0494013802f2ea24754bd391d72e9e031403e9776af5b14fcb6b574f88ee12bc986974eaf4f05d408c97772ed2066c3ac91c10e9a0ccc0a05777aeb616b4bbb40ad9fea5b54bc2906b069e45d48ee80ad2eb65e9cbd4c5af23b55e9e8ec80f502ea011c01b812502321214434875102825e6619883332d2e4702056cff5069e5b54bc2906b2f323b5c0ba804722ea00dc0928119005a06640cb91db23820ccc0a087510f0a02b410d95a5002e463cbd397a123ad5e9e23d9736815b049405688692f3f12148ec579982ea45d40928119004e009401693f302224c240cb930f05424704147833302821d443c295a52f455b56bc38351892a476c0c0849323aa123c8eb841323b211d40408119004e15141a887e30eae5df4b9a84cd09a25b521a7c34f2f0d57f6bb291daabdb155cbcc52e7805a4b9aa1ec48f0c0211ba973c04b0092475cbd0918e869f377c6f092e723ae50f48ea834f267311fc8ec434f9bc2377c97391d7287a47542478ff502ea011c01b8125004a00b401795ed2c6257f403e80f50e461cd43ab873f069e5d8c88f93f3021a3b5c8ec8f5f2e7e0a84119823506564ce21a7c027004a00740168ddf1bc25e64a32834f070157f60ba8047006e049400e93192ed21d74afe8868aed3066488f819b2ec704648ef815503825d340ac853f267a5182af6cde11bbe4b9c8eb943d23aa3fd401691db2bda5d8c119979f0ba6143c2478175008e) (ReplayFast.packedGroup 6 0x2a02be9c18d02d55f46be883cb078a2f32be8cc0907a22e82be7c29926895f3606f84e2af97047c0b557c98d8a4a94971937b0c664f32be3c38d0cf618cc9bd57c58d8a2f2abe1c3010cd55f0632486a70bb9570eae186e6af770c3cbdd57bf808201e401f807707060d5aadad5b506b15ef6112820eaf775edc10885dd2f73183433353698b3e4da2bdbc29305895ed6bd4963eaf670c141429454af630a24a1a93cf27995ebe373886725c60f2c36293cd0c66531abb4c8670c665da2bd5c59f0e0e1c1431986310cf21622bd4c029005a0692a4bc49d292d3b2e0598ecaa7970a4c9e554c7a98e4deab33c31f2ccd54ce370953286ff1b5c1bf529183864a423c3c2650f0d4d260be9348829f064c0a7572380965c8aae5c1852b95519e3709466a8d7014ca3556858d8a5a12b18c4852c6158862449620abfb11ecafe561d88f658720b1c07702c558be0bb962eaa53047ca9455d98c5e57629ebc6ad27ad5e2e190978aabf31224afc55ed82fe57b2157c101055d5d1607e9744ae8f03f4ba3573582f65cd2b9fc0fd2e7d58a60be9628ac570a04b15561f88f6587ab22c17b2c8958e61309638acaf0994b2b44158b8e10523d8c18f0f6114c613d8530ae23123cb88565b84f6596aaf9c27b2be53fd62538ff4ab8b051cae2576f82165dbaba4c4932e915e8613a97a0aea31244ba855a584b65692432c65710c9565e1da959681af03dc06b55a384ee568aadfc0fd2b7d13b608484ec90bb05d442e4841807e2102bd3c71d26b55cee049973aaf470644af54057808a015ab62c48b2d895bb608596ecabdf1244af757998d9a1c52a7ac6bb29e9530e24594c2a69b122c9a6533780824cdabc6c0e905fd5a161ee968526b95e2e14383dd07210dfe2e2837f27595e260de81c11ee154061959500af0f06bc7fd57858f8e1cac2c35783aa8e12fc163572b83025caabbbc3c72cd6217aaa5c30f2a955da69718390887b188421e440b83ee102aaa6c3b72a995d962cd8584aec70f2cb42838caec31f241c75743a5c21c22aebc6270c5a575a40fc27d103d5cf613b82328f63155c0b6436f90aa1ec41b757378bd6111a9a3c48502121c8a298c493268d147e28f85310d4501662a080590a82133c2295721808e05ec39a5531846654c411a546d821e03bcb90946cae23180423656d589aa072c06c565b8bca08dab18c4d509d158861369605830e1cd2afec5410add57e60c38570abef044c83555f5821e52a295ac0f7011a1354ba392b509d157c632284e4abdb0ccc0a155df85e6191a050c0a30142191aae6c0a309594e7e9cf8252aa030ca401954ed806208d2a40c2052be14fae327849d09710dc6190837127d60e42a30c6e129d94fde251943b27df0b9c99cc10f25a94c4e24d84b8a61b54b418e951694ef4c345448a770b2a2a4a986d30d18de1674650530d8b46166463b52e7832207fa948c0f90e8e0f5406c528b8a6a14cc35e9320a3c31d0c3ab80d5001e056233ac6770cea18ea8ebc5cf0b96111a8eac10d2901463e088906b812a4c227fac0bf1ebf0a540524ed79f3e4a44268928a9bc311fc20984cf2ee1377e0ba95f68c2f0534b4a814a8be721a4408856e848f110cbc0841909b902b61508238802f5e1c0568017010e14fc04182472626476a2f0c60708dd04be09795f8848f4fbc0564125811a03dc05b40ad815a447c8ec812502f657f2092c125048e3fd22b6c2b90c8d11de209977c86a3133cbbe4125806e011c00b8125023200bc23b87850ada0d4417788690eb24754243874d23c209d413d8281231e45d48e08201066608740a085d30a165e722b6c0ad223e377c6f0810301fa3b5c7af97a5218911de3ae835190ba06ec056911f002e04e6041807f03fd02b60238125023200bc0bb90c5025e04b40908ff5006e476408380ad10d21d7409c434f8402090a177c03b08fe21a200bc017048f048486240cf891a0222056c475090e11e48f091d71bbe378423f848523aa476caef96310d45005ebc2801723c20d448ed80ad1fea046483580cf048e475428793ef027e1d5440a84890ad5091e067906b002e47841a891db015a3fd408c93ef048e447c177813f0e961d5c1a7885c85df12242b6847705dd15b69f78047006e049408c91d9020e1c8c43487570ea2057409e8375066236ac8e04477a3ba122401b8125005e5e0cb6a84af1dae476407f960b2e9d0bbe8ee93ef005e475c24596d505de3b5a1bdc4af09d1091e01382471dae04442b64247848e033c835801723c20d448ed80ad1fea0bbe8eb848b091200dc0928119005e5cac28584470ba6476402381030c2d091e067906b008e005c8f0835123b612240568ff5024a009c12382ef2c0a1d5c8ee97971dae58cc8ec42ef9fea005c8f080ad06a2476c8358047091200dc092802d08ee0bbc76b837b1ebe476426880fd08b21fac034437b805a005c8f08477019e41ac1a891db091202b47fa81190bc2463ca3095ed06da474c1bd81df0662577409e84cd0e961f8c22c45e1a0d600b412782f523a60d9ca7f91c085df00b400b91e108ee033c835835123b602b47fa9761008e091c2448037024a009c39187e30eae116442e84cd03760bbcbc644778be617d4bc542ef8396477a123c489006e049408c802f010203d4088810d2c165c4476b8f5f0e7e5e0c04684af016d))) (q (ReplayFast.packedGroup 6 0x4dacc0b82990e36488c1be98910d521ba443687ab0dc213dc25786d5134a55fcb2797e71c0e261c2d881f71b25128638d922306fa624435486e910ce4dac4368803095e1b8c27383c1241260dc90285ad020e481c24284f10ff21cf425090c7b02e320a250d205020e13dc25784a328765cec2638edf084a14540d78587094202da273d8910d521ba4433936b302e0a4c38d922306fa624435486e910e61cb443687ab0dc213dc25786d50a162694273957f09464c9cb4384dd28764dc4acf85cf0ba21a446fd8e0700a60394b6285ad098e4b7c7fec0c32f36199a273c6a92fe6102c4c3443db1221aa438d98c70dd21b8421e983309ce0a64433936b09ee142c2c3981709324b3a273c71b2ff6624435486e910ce4dac27b85870932567cc0b983310da200c19383310dc21c6c2859335190616c4bf084dd2876172c35d80532e765ce4263829d053e109421b80330a221454099818109ce037c3a793330c32199cbfe83188e9f014ca3285590261139e099943b095e1c6c1fe93f701d643a48548eaf218e03d4ad484e7080a3ff43a7443db1221aa427b86e910ce4dac370871b0a16161cc0b84992abe10f414c92cf8c8e172cbf08c82887b1c6c28598cf087a06840cf959f0dc21c6c99a85b12ffe4e1c64197e128764c9c35d973b073a4b3cb2f84c70c3214c299ad7db190510f619386e119065f8426e943b0b964fdc21e9739013603ac333839d2bce56a430c81212669557e35486e910ce4dac27b8587093218acc0b88730e5a21c43b5886f28360c9c370850b29c20ec41e198cf07da0c3caa397832f761a244ff955f1531633e1fe81e52876320ac66c285060a612ac65d74b01916326bc085e8b18f624438d8c551972631635486e9318761e443352ed8daa0f1419086cb25d962ae19086a93155630624485f2b17f0a4c1e04be3a5c618e49e698bf17c62edcc53849f078e2f14c0d8b18b17f18e424e93cd17c562f631b867f072162ae27a98aab1770ebc1d58327078162d6c4491ca930f62d44c358b98bb210ba5a8cbe3079a2d42c5bc1f725a154862438734934b54844d2557f978a55fc5bd58b5949a55fc51d58b3890e13a2a90c9bb13aa277c18e96872a42280aaafc40b2abe626ac58c3272fbd62be43386e8b15b4f3ca4558ab8d964bd2c54c2110551629e971936b09ee61d2979d2e326d64bcac52c05100a6182ac51c645058d1e3e121878f0eb962860438250b13f21b4374589d81d2138ac44d88923d1626e0fb81b2b1334a542d89162b12f0ffc202914cb12b00dc01d8514b1271fec3ed842eb1231c6c38e8cc8b0bf1714c2f588f880206cac46c07d2db1622e14d829700652fbec408beeb11310048925887878e0a241c6443d8d7610f2c42c64d0bb5620e143984b0166214420181b4b1030f14a8947f38fe655dac3fc3c705124aaac3ec7c9071961ee2bc819cb0f34dacc135877a7224b0cc3ac58730e718e41c65871812a06aab64d36b25c65b22c37c027029961b60ec81feb0d704bc0d558698f320aaac33d8272ae606dabb0d761304d59aeb359666b0cb4dac2c358638f86161c31a8856b0c35b84b8281eab0bf1b1c42b578586525e12c2ec6cd0c0d616e141882eb0b31b6c40d882110ae4f4c31b8390b0af12442215847aa262faac0bc4f7093e161abdec49d308d3d268b68f490396415abc2c2912f795e0e1479785051e172ca7a82312f055e162e594f5302e615aaefc4a32bbe1382166c041007a0b32955c4f7093a5e149555855ac4661542f55857a9ea1cdcc2ac4930885614e25184c8aa771aeca9d5851a44e12d4772584f838a44b2c26d3270b965f82c25c0b30ca60aaac24c08300fa0c62c23d35f304d61168058ef1035e4502c21c653105d610613e83189e8b414c0e58f44b07f3d0482781cb228560f620c84acb0773d1c82a81cb22d160e6c1c9087038a3c9ac1cc1c1037a3df2bc4d789226a41340e58f3eaf135e2483d81c51e4960de89585b1241160d60c995eab0670a4c19383b107593ff67fe9213035e16c489654e187625382c18c4f70b3a5002c17cb9706ea2faac16d31b00fe53fac15c07f2b5960a625f8646b03b1ab4215981d304f13dcc115825a8361fc4a3a5823893a161ac10d74b0189607eae789baae375c6c04a82cab03b59cc2ef581b89464ec2c0cc50b0b25605e20c8646b02b044c065581388321122967c5e9259e17aac08c22900655fc6bf497f108854e36015938cb01f1064221580d87da5f3ac05c48527c56026040922f810a07fa911cb9906ea2fb2233c05308ce00ca8e4c11503fd448e8e483ff0802448a83bd22f20ee15249115807814602542645805a45a4004287921aa39347242019130b00713dc2c3580185925dccaa457ff809e01340f757fd8c3609dc2f557fb96b65fe61e68becafef32e4641859519555fd619697a9075d5fcebf983d3079e2c62bf9ca33079a2932bf8d7e9010e124c11985eaae6f00bcb9b57ef8db213dc42a57ed87060d72bf5c08304e605341ae52cf84524b3abf4c5f12d4a08cabf3c30f26ed5f963618c88afc70f5c2d28908afc3128ca1d84dd2e765b1426357df85320fb41d757dd87ae167c38257db894650ecb9d84c8afb30f5c2cf87068c77127431d882f27a6207495e4819a03613e42cb8818afaf025406454dd85225372beacbcd07b6) (q (ReplayFast.packedGroup 6 0x4dec3189803195d634636298d0b3230f1419094be89431284a4548758cba0a241f088752a9d663e43c998d8e4a553a65ec6bb0d6e32f2962d475258a621acc5c65b0b361c02446c5972e86214a388c3f10e210a8e15184ba8c2b223430a5989a62259cca9e5593ab265f8acc3c48d08dd06b604d81acb30b169c9b0598383ee42cacc0c1a7221165fe2cf910ab2fb3ea40de909eb2f7127440c59798b2e51dacbbc49f0cb62062cbac6b90bd5215618e86b110a965ce18082dca5731c1c95c8878ad031b14b4059718abe076c271596f8e4a1baacb6c45d09c565ae38c94bc85c709c410582e3049d585e1eb89c6a7db096c9f6478d8eb61e34b0b5969811a034acb3c2c12bed65962579780b2c71244021804d021e207acb0d1f71ff2143c8f7595f879e28eacaec1912641656e19783aeb2b3100c90b59578aa6138acaad39908561fca3f7c0b30ca61fbaca9c43d2979654603e814a80b311ec02c53d5afbe1a7c9ea93bab20b4b2410c990510d9653e27c859528016406147830f32011816147830f0c0a0b22ca6c1df05f1000eb71800306a96406c8082f8b2971c74aa658adb15a50a2ca4c49d105d4bb627c92ecaf570f8cbd558e58d3e63929ddc6e127755fd614e97f4ac6303f4b1856d581fa5b520b1c06f02c56436361990caa7b1ab4a9e58ed8d8263b2ca3c6cf0e214e663569398a7970ed49e5562b809a58aabc1d3190112013427156478092591a9c5c6e127154c36355930cae6300e4b98547b8c3251ea934d8bf021e07ba8b4d26922d12db61879782959b2b34aa68b6c87b70f6c51959458d0a23ea97ec4f725f918de26484cb094a5e74331438f9036208442b93d30c6e0e3aca1c4910afd0e263288388b283082c12b593f8d6e52f2174c2e930d164f627b84f5194164ee30c85ecb27303a4272484b8936212a9e7d3cf286164de38d93bca5fb0f6c97e593585120e42a5fd4bf0dd12e36579954d17196276234989cb2670c3c3335931882e1112aacd2c327225562c97c0df022d610e32d9842adc705ecb7159298d7a14cc29b843b32515566aac8580b25b0814b2d53d78dba4f5ac95c3f703d95236a468708abb3643c2cd95d8b25305240445927884a14eaa9bd90f0b3654dabd5d473258a5eaa64fc5a5193d64969bd93ad0cb631fac91c28f061e0bda440d3d311021f1c39584f90b2e1c24c90c6310b01647e2b0991d8da24d32c8dc4ff0ae6157c2b086850da264669a68538b22f15cc2dc591189fe6442c84c4ff0ae66422c8ac0e905f1644e38e8668b22315ccb445561893a194cab0590f8cb6166c384590d8cb6168438458d186420f74c6854d5a9aa1f1a302d77305f10ac6158864688c3187436884610c09642e2b485bc945b289cc2d8a2c886f4e3c21b8032b2131b442b04437886e1312a27d44f0dd1641e1498318a2771aec89d5863abae531aae1c4f72b85616636886190c094dbe9b79434ad8f1b841d6869f264d4bf619086d930b2618cb634389a5fa0e22975c59925d5570eae186290c5e531ac82c7ab066d545e2e195172869640e2318422b1931864c645585ab0a21b2c64d8c90c116406bb982c6b1ff06340b6465f8512197ab63d6c7072163f636d82873087126cc2158fb84ea0952975c3db06421b6c27b98590b0218e431a92eaab871b5442a885710f221b4ae1585987b60c84c2c58f98cba214c970901ab1ef02840d558f5812a5e42be1d41b0f324e64c25860d2f8563ce07493b10c8a0beab3bc6d70b8a1954b3b465f8cbe126c42158f181d207bac77c86d1006144ac76c65527514e861438651274163ae4389518b1d351bc8dc58e7863e545ca9658e58d12172c99b8358b1c7605433458e18e061e4cc2558df8d9e1a8ac6ed2d701a9576e32983cb050e576a908d123242144ee967913aaa470a141829522b1b74a943c955db8cb6126caed58d98ca25eba250d2b309415f2e0c497cab0b711a436896a6a8eb0f54c6348458b8a19641208844864b1fc4a0d85c30c96616ca3a4323864a0c8c38f877f0435555e2cf95570b0559c6b388662b1af09f4a7f5801851e0c3cc0058d5a5c2634e2cd91b88d071b5c34158d1abae5ebabf9c6db25865fcac67c59729b5631e32e937a9fd73fac3788fe8abb34b84a004683abb21a0c42b93d310f659faaecc6372bb162fe0f781eb013603bac48c65d07aa564c9bd588ba4aa491c2879010b0d71944a63586984e20c629fbd3f70cd1597e2b0855f0d321a74283850500a6597ac2ac6df277561368b59037035e3c4ac1bd25b1efe072c8445811b17e0ebabfdc39d0c8d5fcec5e8854af771864333568787920e32b2fd88b0c8d579e3e49540a29b3e1484581bd2299567e25184c6a90b52140ad557f814261aaaafc81d10421e643b693d33105541e1f79498a7af328caa353138922112a425c84b26254cd636790e8a5570a1c1e492aaa59f010c02085f0a2776044c2a50e987e61c52863c4f727ad3afe75f913d096a44ea80ad883157d3bee77d914b035e40525f1c65129160c14142986910dd10f638d8cb931221c6c21e86a90dd2269643389a526d62f8cc0149a5a5e62a8a21ec71b087a32e24c3c6e90f5e21ca250c3cd2a0d10f638d8c23318e10f425044e7880a433a250d8910d521c6c374886726d61b8428584a10532139cc2690c689cf624435486e910ce) (ReplayFast.packedGroup 6 0x5fae34086790ce25da61e595d730c65da437357d983d6026c0f757c58162010401f835caf7b02c403c8041007e01dcbf6426f84de5faaba1c04927d959de5fe994f1809579e3408580ab73522c95993a2aaa3123c236465f8db6197aa65c2b52d59523632284c4a8e31a2c342857902ca15828eac1d723a94dbe1f48b0883eb07d405781b4a6c3164c2dd52eba54a4eda53dd2eb14f6165c53c52eb8b3e169464352c783ee4a8a957d36f26f546e69b594caa3574b84cc550c787ae0f445224cbd87a2212248dc3d52aa1245e2ce98e8905347747bd82d323551af60d395e90d770a4c16446b78b2616d224dcb1507ba2c82151c7f109360a8cc2146158c720a8a192c1132bd102c665e80b126de1adc0588325105232f432486bd0c2a301cc678c0f272a300435d8a5907ae167cbec8631122d1aee35d8b2101d2138c5d3846910970f44402d3ad183d1aee9db8ba68c2b1adc0588325197a1aec35e8689100a431c30a859f14fa50d4433936b109629f4bf098c314cd185619286b7100a02c435e861514fa536c3628a488c2b02c419293c90d6e20148638cbd0d7a1a94bf197dd2fb2556c3198614922f4abc39592c68c2b5f1448d891717ce2f5430a93af1765431e0588cbd0c921af435290c7237229ccaad8bc0a373534cc748a7ca18f167c2cd8a72900b1adc192880507aa51d432e93b7275a1c1c361859b17821a2c48c8be723722f52402c6b701620c9465e86490d7a20145e59395318a664c5e048058d6e0c9436283d11092643c9d6937b0b2e18c405886bd218e32245a28c6b3036631440250c7816232f435e868b218e23c459a8b5523735a24234955d0af215dcbe6861f2f05431ea1a886726d6600c62f989d19251ade058832510521a9460a86b7217b31cc32d86e910ce4a94ccb999526f51ade4fb86bd191a02c465e86bb0d6e1a9434686890d0e1ba4437886728364a9485e8b4d05324c9c621859308564e6430690c7151e5f9cbef93b115de5f5cc0980b31e09431e1eb97e3275a3274aae8cb2a17b4edc5ef49a58d8651d2192c415197210544148c2301621af420a8c97197a192435d86a50d121b9c433936b31863154c0b83251905212e9958499300520a620a8cbd0162192435e86a51052325c65c89a50dcd20a60588cbd0c921a941e597af2b722c540588cbd286a219c952936b0c920f2c35286e52f5e1af45ef8bcb17ce633cbd58bd51492218cc4e8bc0900b310cc678c3a8e731b2c97540b18d6e02c466484158d0a0c8e38d870c81631adc1918b5901620f9c5f54325a74a5f82058c6b7196e32f435e8c95064a0c8c5ac865d082a30844258689190242f42e186d7218e2bec05886bb2fc102c635b86bd192a13dc1918b590cba0c9436b896f12d632f42e186a518a610ac24e882f0e72210c40288290fda1454288953d273255dc25c8181091208540589410a18f4e9486350bd8c96193462993a515f5212e27b859b093e42f45f5451589ee10ac28a45dd8d161a142b344158d6e2fac35b832316b21af464a8cbd0d4a4edc19086c50b8621e4bf78cb686471adc35e8c950bba30841918cb719020f2c9b0432386461adc2ee8c210d7a325465b981b1542167caf3947286471adc1918aa128e2167c65b43238d6e314c8dc8cbd0c961af464a842b0bba308419286d712de25ac2e183310d4a51c4a468c810cb6126c4218739105e20b43f687c50bbe4e645028267109612ec1c884cf016602ac340841506455236a388cbd0d6e314c32586bd192a177461083250d4a03a465b84f7093a165c6548beb09c61b1419084692cee330aa38c6b718a632f435e8c95064a25bc4b586a50c2a32da8dcc6b727ea177635b98af0bb9431ebde8c528bbb1adc19286bd197a1aec35285dd196e3254629842b12de25ac30a859f0b362a8464083ed01d2138cb62859324bd185624e84f70c9610ac36b85c333124c44863881d1036506c3f8882f10064e6425d84b90caa145413384870206060430a45dd85320c9436b86b70d7a325465e85c30d121a1c9938c81196e166c32d849f09ee51c48dc94e1103a2bec326882e864b1adc35e8c950d121a1c1418633196e0c9457d8a050bba02cc62993271902166c8dc872b10fe1c1c35b98ae8bbb1adcc5786b7064a2bec1428b59050e308414186330c7232dc35e8c9509ee1774344868728e23bf42c98587264e1cac640887f0b361c1aa38c3ed17d62a84362859f28e142f62c086c52e85177635b832515f60a145ac828718421af464a8cb709ee18cc14186890d0e5cec85e831305f62fac1e183ed0d8a2a84aec859f19025234ccd43258d6e1af464a8cb709ee18e419283b118420f2c2c3882127a6611a192c6b7064a2d6418786870d121af464a8cb709ee18e43168283197a1a9416282c90422029c3f98c53264e3204333859b0c1a1604b3985dc8fe710ac3f9953c864b1adc5f586c505123084a7083c307621af464a8cb709ee18e431982830dae32f434486870b0e576440e83251902666e9938c52a6bb1fc43b447858f0a1eea974c6d706424ba49ae5999a98e19eca60599787a22f7accac6c517bd633e36198ceb3272eccc0d8b14a6c3166c9b088792722605ac57c3d117d532f635d8be50d7a1aec6478685197a1bfc21e870c997b1aec65e86a5197e62bc36283d10d7a1aec647936b254a))))) (q (q (q (ReplayFast.packedGroup 6 0x19a42e58cbf0c9a18f41809a130556612c24980a7098e31526a5cd4b19462bf26a5c5cb1946395c2e882391a9636c447a8b991a9a37f450189671ad236d41808d6707da59ac60e4db59cae5b743324d698b96174465182391cae18fc5ca8d6933ce67e26b4ce573401359e72b83f9072e35aa6a6cb5304322aba6a5c37517312e562e685d115f309d41294a039cae37ec7088af914061a246518e570c7e1a7c1fc83f724460d64c729a11329a5c22501ce571bf6280c9114af99cae37ec5ca83751cae2e64501c69f0c7e0eb46fd8af90b9a1a24be2835906b6526c9838a02972b2e546a583f903c635ba5cacb951cae37ec31f869f0b9617342e8868906d2372c129930704ea4cbc1ac8db51c562acc5c88b9b16d6175cc564b959cae0dd46fd4af9809e0144d0e4a9f9ace34fc1b48d6a940754a4d0e48f58b9a1744167825711ea0fdcd068dcc91eb23d42e682cf3419259e1ba82191b6123d6d1385cd0ba20b3c12b88f51b9a0e5c6e548f595f20b3c72b85cd11ea09044b3949b07fa2a7c5018dfd03ee0da46cc8d4d0316472257cc2cf1cae1734d1488f50482259c57c949b07fa674c6f1969b05a6342257ccd690b9a090472b830515f260cc5ca9a2b86ea35aad14c5cd0ba20b3c12b8dcd1b960e5cd13c5cd0ba20b3c12b8d66b43b352c1b48dcab41b33145f6824116b5395e72b9a0d2b62475ad06c37d2b4e395c021869d0b96173cad49a1d341a0e0c042806f088a162cc945a258b96173c344935b297a112273ace751b3956deadb8489090e3962adbd5b71ccd688e72f85f51ba539d66c785f51b5125a64b48e74b443120c2448e42b43f36e4b938dcead6b17342e896b49caf687cad3869d0d12688421e8c970a72064c72b5a21b43e569c34e86890cca5bbc0c985391a7a325ad0fd5a7343b066c72bd6ef0ccd25a66ec85f51cad247ea4d97de91eb247c4b4824111e9686e1a5941ea937067c0d09386a6ff054ca4d858b2db128ce58c83cf146523ce31f869f0ba2173c4798b1911ea0f14592937f075d686624a9a12b42f3584d0ac1af1a39684e13f999ab423172c2e899dab41f1c94a1a5a0d84fa199ab5ec5cb0b9a0a04b5e5693ad261112d05c43d192d682666e8e15096a386ab5ec4930c4934f6b5e8d3cb40f33546c882a51b1968166b48d6b080a3582d01cd3f19ee06f46b05a018cc23832cffc271273967f603c8075063167ee21e8c98b3f3376c6d882a519b136be13282691b5d36de21285389a5336dc6fe83331a514e6e24f939ab3ef17342e7855508dd67d629399e0b3e7062c0ff59f18d3a172c2e78689278636ac0cd81930a7214dccf7c58b088950aea1594349983330410c8afeb3db0ccc6de59eb81ca1382cf4ce4d1c7e12d467159e7ae760be2cf2c5431a8d678e348869d0d3e1a5c34481dd03b251a2aa8c5cd0b9e5542cf0c49123ad4c7698e8da8b3bf1a7c344835d1b86383469e833317315c26b848d96b3bb172c2e882bd33b709dc11a59d99b7e176472259d78c7a1a742e585cf0d121244264853708915c660939718b3ab155426e59d39bfa378c2028d98a93b13fc2b986b5293967465cd8a0902763262ce7c0b128e20e12ce6c11530813bae7758878a22f445c76482a52251672e287925e8f2b1e543ce5811b0220ea2ce4c493048d5616ac286e6b1ab1a1434599baa51b6354cc55289a52a3e8c268928c9f3b3e7426b9288b38f4a5c94784d11f516716029804d0946137ace1c6cd314917ee9d885fab383123426e59bf861e19a2bb6c0412ed966f624689270aaa00bc23553d1850a4f42a11c6c507a2508aacac65107aa5654c6359bb809e014c2b359b990ce4a94cdbc3d1275955f63549890930f1aac4c3957ca913522406a59b588925b14c29973b09c566ce2a08545213d66c6201923c819f014c06759af84821b1c41b92c32861535605994d510a1501ea0386c6a017490c805850f24a166b61e596668f7f217c3df97b285bf04ecc4d42d985be18cc16c436f863a1ac41ba836e85b7196416d59ab8cba4d521bfc655050e194c1bf59a983e65242cd3d87710f15f1e358957caab35f1c1c552c187c64b023fac7252a31136624f994f0fea1362775d3912ec922060d78eea8e13165c27c88812ab20e4443c86330e116696433936b3045668e27c9400a6c719cc37346c78d8e4d8acd0c4f50d861a0accfc6c10e11667625580e509c961ce1e585970d8613e42c0888130e54e6e2ce85848cff170c324939b286919f633e866f0cee19fc97a599b8b9a172c31252eba5d6219a377c6ef281e54f2ccbc6a72f5d57561e59355a6aa665c33995d4b32f4dec3369354acff0f24284555590fe1f1c19086c52cfd539632594e4a8431cac43f882127a60f2caaa42db87b250c4120942105b5665613d8234b3270cb414e83aeb3135d2c061592190f21c9442756598cba4e8cadc87cd0cda5962ab9c49d2ae5535ea6b92c8b21f1dac43858e9ad564eeca4c84190d1a5fa2c57c0b106be0d6c13c94feb0c742240de8f7eb08f0a141828844b0874dac95285850b0618c433c8708aae71614ab992a2a0374a949b584f90b2e648480d53638cae4d8ab47c4f90b2e5a3abb2c49f2ec960d6358813b0675604e327952caa7704ec7ee548f876260cc193953b291e4b34c1a57ef812a00caa74d4e90b095fb632e83d50e11) (q (ReplayFast.packedGroup 6 0x150c2a48e43330e38fa151c2a31a16043c17697411aed0a8e0e58e4680bb34ac7088dcf0d3e1734344837300ba28cc1208db906ba0ccc4d0424580ba045412283691a9e062c0ff81dd03b638d44668d0a848b392c12288f31c92017412f804905465c046dc85cb0b9a2f9c5f2860f0bae0c547208abb04320de43dd886902062f8c38e8bea8547091447985c11c9236e4100811500ba0b3c12f831905421e1419885b1123a1a742e6868917ce24642fa80891c7e1234151853302a51e161bc878504350a8e6dc83730d3e1a2415145c19b720dcc34f868903220a8e695835d06662d82122c25f0092172c2e895a32ba6338419883790f76392c01a86611c823704081886880bb392c02e8183030e366c2d98e4280bb017412282a304be24341b5c0491b725c04100949e848b09141b483651a9e38d4a9481e31aed0a8e72586611b8109166608d9b06e628cc3dc83691a9e0dac1b18d2b1b720ccc100817f2dee097c11e8049199a170402e8e4b1a9a1cc439a872300d24fb43c087fb0f162054d0f82450cc2193472485f50bae38fc6af848d1c82390c2b895cb0be613c427a843d05461f526afc5cd0b9e11bccfb853f0be6390a6a6c47d0cc2392223ec475344211f4694d9f71c7d33061b98a330f720d9471a83691a9e0454b744a338d3e1a24cee835b2ba51ee6695817f04be36e4100833304861e2c3dc837891e71984725405d84be03d46608db904021dfc6f28a3300ba366c3c588f30486353c1b2818b2d6238d23bfc1091c8101763dc8cc11b72017412f8a331b361dfc68580f719c234a4b5680271a9a0de419883332d5234aa6a6c36906ca353c71a818b03ba05a2694c2c11c291dfe5198d9b0efe33046dc820101ea18fc34f804d1a520a8465195a52cae0cc46958e1503220efc6a5c3bb03fe077c1d74d29809a28cc6cd87b9198236e402e825f0c7e1a7c6948e3506ca0de470a8331066634ac1df83af077134a6ad0827f0cc616c47224cc1921a379407d81011a16338470a8b6b85865cea519c0f901fe259e70a8d0b19c2257e04980c2921b677470a48f5811a5d1c72048f384be0da412148e5880a366a466c5cd0ba20b3c16b82571b9d06b647a81ad172a384469441ad835a0f0c31f890d11ca28cc17f88f311ea2fb472b869f079e239c4668a3b075e0dd4b8c8d4706da371a479c63f009a014417f48e5835a2fb447988f511ca395c1e28b6b06ea0eec6fd48f3921a06b41e188f311ea239431f869f074e247ca1383c0921b2fb41e681ac91eb2fb40d683cd11ea06b41e188f3146523d60d683c30c7e173447a930705ee0c3cd0848f59cae06b41e1863f121a0c3c17b8b952f7223d2486ce570d3e1a241ae835911ca06b41e1863f121a014470882fb077e0ebc1de490d9cae1a7c344835d06b223940d683c30c7e0bdc17f804d1981239e1e783c514b923966a58ca31abe23941d98c2291cb328c4728bed035a0f346a648e59a962fb40d68e570d3e23944868b6b123e657a472c5d11946172c11c8d4b1aca18fc34f81ad07860ebc5f68e57079e257c4b388e7143a2394a4d495f8b96257c48f8a989acb2fb472b85cb183a259c5654d5f97da06b41e18e570c7e1a7c2e585d1074e307456583cd164a357c11c896716d5357e31f869f0d1263941ac9a1105ed352e0d683c517d933061df8a0390c20ef247ace0b07fe37ba0d6cbed1ace280c6a588f51aca06b247accc1035a384450199dd11ea395c70699df1bb200fc1b48b5b1abe247ca944cc1835a280c1808d4b11ea395c6b48b5b25a637f420483ed0f9e1c9472b99dd1b6210f42e5830f15fa325c71e8b992592330271ed9dd1cae1a7c344835d0292472471e8d92a5a7172c47a8d4b035a35a45ad83011cae1a7c1ba890d123e38f420687cf0e4a3324a1a8cbe9c7b2a8c0fb8a069c2317342e88de384e2094a48fc91f00a218fc1f693e1123d35a647a8b5b140606b46a58d65861e0ef20d6ce570c7e359cbdc8d69035a0fe46b282f903ca077cd024d65972a199a0d6ca031ace5ee46b483970c7e515c34f8e57035a243448f85cb0ba21a245cc83b11bc64c74cca835d140e2a8c57e81f71ac9378e50181ad17320ec46b397b91ad20e5c31f94570d3e395c486891f03e6395c34f85cb0ba21a2457e8d6506ba66546c3491f8d3e247a486d7c5121935961a98d652e76681c6e6c10d25cd359631f85cd0ba20be4129807f010607fcd024d299cae488cbdc8e0a835b0cc431f8d6728ae352c5018e570b9a06b46b282f705f635cc98383bf1a5135961f683ba835b0cc431f8d6728ae395c2e685d1035a179c6b282f904a6020c9909a2a9acb0efc6b982f5153d0efe01f85d10b9e026c0908032835b0cc46b38d4b1406172c2e883bf035a020c11b8de2877f0cc472b863f0b9a0bec17c93071b9906b631f8d6728ae352c5018e57035a38441df41ad8b9a05a40d68041260e4e1c04d8a9e835b34a46b2839703590efeaee83310c7e172c2e685d1003a009c076807f04a608dc96982f71aca0e5c1df4e118662359c6a58a030c7e17340708de3260e0bdc72b83bb03fe0e5cd024de38662352c5018e571a5237366b28db5872e0eea6b4c63f05ee2e5471e4d6791ea2d6a6a6caaf0b962d4c72b85d10472259c5834d4b8e3a280c6a583b31946308c57e8a07050e50a43e287990cc6) (ReplayFast.packedGroup 6 0x6648eb891d088924c6270934c923b64a434e8689087614dc0c8975b029518462e684cd269a017209fc0cd001218f42e6813f0c2213849a6805d0d222474445869d0b9a002431e80cd09c24d342b388e5008624c47358e510a92355a498c63d019a138434889331a6a39ac72d8d5703962174537875d03b2526c3a487151c722ffcb6a83e103592476004863d0b96173c48e99d70992111248ec0cd001218f42e684e1269a247402ec05d1cba1344729491d801257bc2e6934d0d3a1a442ae88f311ea176e00485b1344a176a47acf4f11ea15042a18d5091eb393c2a48d5491e7062cbbc45db8b96319c63686490d4e1b9c437941b1562176a308c13f008a033400486910c7a1a742e585cd1b4e347c01b84e11b3e4d3407e84d51b3a4cb46d195ef1b4215740c0854118ce31a42de8d970de231b432486a7286a21bca0d85db0c225042472c5cb0b9e025426195092f2d222e027812719991eee34e85cb0b9e1a2424996932f3909162e585cd18fa31e430893e2827f002409f8121047e14b4735413f801218f4090823f0a5a03342e684e1269a017409f423fa3ae02140a6413fb3ea1a7434885cd269a157409080430b9617442e78e631ca215046348933270e601c2228087092639bc2fa82531ba9017626a84d71c9900260048e44802b1234cfb4009802a00246958d772eba390c48e8e41001234ac6bb975d1c860dac6858121048a391c09f805d1a9e013cb8289770a1633842b593fb11e901760048d2b06d6342c72384d500ba18f42708e43024204fc07c86910d3a17342e781550ac211cc4988e3f2bfa01142e685d1101620443a1875710d2057c0ad8259001e094c069823f1b9d1ee625784f0848b00241228d2a8f4f1a4434e804f00a6158a3c5c04d2a5d1d2e16383c08b83047c9c343bfb0de4c221bcc52334350dae02683be848b05dc0c28d4f2e2a390a09fce47001234ac01f863d0b9a173c29f85c10a82353c71f804f2f9611cccf5938680bb0024695803f038207146a78d0b009e5c62004c13f1bfe00246f288f311c900563c58d9a80130054004813f1bfe05fc2e685d106d633840d78d9b048a378c6e74015827e37fc099826904ca37945198db8801304fc6ff817f0012353c08d805d19c20de409e87b900290de609f8dff0b96174419883331b723854161823880bb00246a7811b1c8204fc6ff817f0266040c00a813d06620ccc6dc8a332d86199a00ac11b008e390409f8dff02fe00dc2e685cf0e961d443ab886908ea370423c8e3f08de14fc0ae8369172a373a004ce41027e37fc0bf8133006e013c4b3888b0f761d4466080091a16011439887810f4e36e4199813d1aee046400a821b199a33841528de500ba0de2666c5d10b9e00f4bf747a79c82330401b8967027e37fc0bf80091a160114398873d11161d4402781330b9617442e7804114661e9c198813d0232003c0198d77012a338405a82a1332a199a3d3c13f026628cc6f280451bfe05fc01b85cb0ba20d8411c8dcf05421ed2004c04f001236e402097191aed002644587510f4e37947208cc112ce013c09f8dff02fe00dc199813d1aee002400a97190e6200f43c08ce1054a086a3d3c04f027e37fc0bf8133146636e4199813d1aee04643d39718998304fc6ff817f01ea042407e8103020e37946858ce11b36091404981db1b9e0bac075488b8f72222a4d0c27105d64e72445c0371c82259c09f8dff02fe21a40248dcf027e37fc2e589a106c236e4199888a934304cc34f85cd0d124c1c1ae496788ea121423c8d291c851e9e03b81e102d11dfe17697408547065c9e1413f9aee04fc6f296b51b9e00dc02487b904ba23cc6cd817d1c821dfc2018e3505460b4c68582cf0e6a1fec0f29495099a13ba151c77f0c7a1e9c15082a31c9638546708d772fae0e5c262890d8de20ef2479ce450f1716c4725460f8222175e0cb986c88fb043498d42a38b96174415082a52ba236e209fc13f1b360454151819730da35da151c13f1b365ad472285b10c1e198a09fc13f1a160dac67096b51b9e1ee4024877f006e05f448681af1b72096c39a877903f2070c71a81bb0546353ca528d7686d73854cb38d76827f175cb5a8dcf08fa1ee44b3877f11e6366c0be874d0e7a18f467084c7035e0dac1508ca3016a003c7229819027d0dae6dc825b021e09f418c95a1059e38d41b5836d0f16353a4b3cfa106923852479c8cd03ae35da466c19723911ee6720810901fa040c4b38de48baf257c70a447dad6a00dc6e7804908fa353c0ba85d70efe1cc47208109020e3794c6b8d9a8eff11d42e585cd119911f623e878b1bc911f66e78049006e18fc2e685cf0602097423e82f90efe1ee404080e1021a11b46cd8e411c7e05f4b6f47b9831a1ee471a863f060211f417c81e702d2009c076816f0efe373c12e8049006e23cc72181810e6224762428e4091e718f4cea447d8f7238d423e80f50202041407d8ce11b36342c04981dd01d511f66e7825d30561ee471a8dcf009200dc2e585cd11e61cc423a847d06863922479c18d02fa5ac46cd48cd868637023dcc3c30f16183c333478b831a5bba3c2c1030e61183e7238e350d22392c6e7863d0d3a18fc2e585cd06861984720848f092a379417b8e3f09ba157472182d10a82133c59845d784ba09846f288f31c91170629f85cd0b9e))) (q (ReplayFast.packedGroup 6 0xdc285848b1caa012c1aa843b1116361a2b1c0090f0e08fc056813f123a56dc2e585cf0ac6142c29686111c0a380c66c8d23020e130c01b84450916380402583550a8a351c4458d6a8c2300243c385630a5a1d4411f80ad027e2474adb87b90f0e142c09f8611020e1d4c2c5977319c91d463a88a330ccd1ee62b18787027e172c2e6895d12ca162c2c6892f12de198c38d864b0d4e06b420086e48c231e1c0048069102a57e467388e51af9158e0048787047e02b409f891d2b6e172c2e784492d8a12bc2618ce319ca012c08385632e0a333c01b93e68ac7338c0258ce70d221a742b18cd10a8a25242f9423f8c7e172c2e685d104b208fc135826d04ce09846ed8db11b8e08d4cee96ea847f09642e685d11c16097c1298dd6815b04fc07f8035123a1e1cadb80ad1cce397c11f88a31c1604fc07f80350012172c2e784492d8a12bc72a804b19c25d3a11fc13f001206bc69d823f1b0d02b63c3813f001202b430881af1a4635ac11fc52d024208fa308c0090f0e02b47018e05027e03fc01a891d2b6e02ec700960b0ff6228c2e585cf0f721122056c13f123a00243c395b7015a1844699852d23ae02146a7d5eb1af9184609f80ff006a00242e585cf0c22353c285852d27d2012c6974d4f8b96173c8eb8449010a12bc6a593e700965b4cb828d2e9a9734c4af58d7a815b04fc07f8035123a00243c395b70b9617342e781af017602b445184490b1e28044fe8a050cc61c6c0d684011981228e28588a327d102b60568e4e8177172c2e78610815b09b409f81af01fe00d400485cb0ba2012cb0587310e7e1d3405d850b2c52050caf6800f066236f405680b4817700d4398874d0b9617442e791d70892021c25780b70176003c150813d046a67b2685c28125591e1e731813f1cb600242e585cf1a1618f42648445091611d4224850b0bb606143c3856b1022352c0838ce9006a3944025886904da099c70396f31b7d352e00485cb0b9e18f42648445092639ba3c3c13f1cb600242e585cf1a1618f426484450916124c23a8087010a112428585db1cde1e1c1368e070b9a1744b7982531b59335e66b96f319b11e1e29f8d4f0b9617446a580350f0e08dc1a98cdc9a9f5d9cb694d4b830a041c9f44d2b93c2278c22889d69a17342c6bf8e2132ce199a2e0c04f0b81348624284e927ca15aa68fce01080a379a685c13f0012124c0f9999b050209fc7d54d09ad96380a681c07133352a7e0c281771aa9259e02580491ba124760c287bb830638123c3c039006a335a3a9c1072e2d1d4601b80391a4110ee7338d5d1ca904fe0048d0b08761d4409f8753123a0434348869d0b9a07fc0ed81d70b66158499988f50cce2684b778a9f17a91d4e21d85b11a1504fe09f8d0b087616c468847518876342c09f80090b96173c249979d088a1d443a9852d1a561e1c0c881ff03b233da3c3c6611a025af468183ff1a111d4e004813f1a1610ec3a887532bde34423a8cd0b087616cc0048d0b08761d443a9c5cb0b9e5e7434e86890b6214da3a8c10d009a124c33085cb0b9e1114bce80430c7a18fc34f85d103220dac29692ad09925cec13d809319460b1401981471a9510ee685813f001233ec21d86612d7a002409f8cfb12ce10ec249999b1b2636441348d9f0212347c0bf80370b9e172cbce850b0926111402680430c7a174413a827b1b1e36346f980490f763684af784c9012600cc08c81410ea21d4c4348787265a0da4cfb8d428f7701246c881091a3e00dc2b484850f76353c9f649678b9e172c21d8d612f3910ee33389671b3e172c2e7843b02063354b7d8da2887735946c689a11b1e0804087896733ea36846d48d9f090e099c01c804d008617442e7843b19aa024c0198119023e350c0bd964706d25bc46c9443b9b1e01246d48d9f090e363413380390b96173c21d87330f2235a46c98d67014e363c6d482670c7a172c264852d2d8a5c1473a95e51a8535a66d484871b1a099c6c78049007210ec3998791014e080431f827d267e122c6ce9639059e56f41658318887767d46d0818702f6364c6a1827d267e35a421d97049ad3172c2e78d67889235862968da292cf36a46cf84871a3e259c66a81030cce35840bf81811b26658c6d04d619aca36344d08d8f040236a41338039008635844d08d8f021e01342e885cf01365c640198d430232591c1b6877f1b31259e4b397729acb199ccee8d969abf0a0499f4d5186a65b0a6a7c5cb0ba20a84cca9a069a17002468586629a9b172c2e7849333de5e72695c63d2d3934a62e885cf009a024c019869d0d3e076c0eb81309a17124c4a34611891667bcb62413f827e184400449698cc6251ed098668926725a44a3413f827e24ca4b3c4c31b4524ce00480cd0c7a24cc4b34ce188f65812666c52d2f45259e26f89dc8bb71a742e585cf0d12112422284910a6d091608892e6827f002409f85db048a259c6d14cc18c921a9c37249678b96173caf796fb09861eec22280811b2e032c1608666848b0114066863d0b96173c66a8035342e03dccfa8da31b2e3684499852d343645746cf84df1b3a1124bce8d9309a212bc6d481870489176e09f8009019a176c499c63d0b9a24c22edcd7f1af603346bc84d11af218f400484df2bde35f4348869d0aba360c2a085da923b010c34e85cb0b9e0214041806f00fa) (q (ReplayFast.packedGroup 6 0xfc02180b12f8a1a8429d492fb07260fa387c70f2a7e244e01f80430d0a1a4c29d49078b5a14e2387c3ef007e010c483868d0e1e1a8429c470f8d2a16b438749078532007400d81a5075d239648385828e731ce44ba48b383063ffa39cc8e50e72007400d81aa8e73239438d8739122601dc00e93bd2c2605b449d88b302ae411a39cc92512324ef4b09894b11861b2c39c896d0d524bf44aa47399022256c4aa86ad0e712476a1388e091cb25d41f787130e2e509ca9f936d0d2a5ef41e0478f876a1e3a421c5c310861e4ca2a48a388564aea413c03f008615cc29a478b87961e2a408c6b3259d1e3e147970a8f17663c9bd478780a2013432282fe85e3122cc98409d808a3cb402490672122356c6ac809d021e1e2c17880e10f0d1e2e0228f2d013a043c03f804920ce424412a86010ccd02760228f2d0092419c8488d5b1ab21e2c04e97390416093c848804920ce1e3c30087b984e2199a3c7d0910092419c3c58d5b008a3cb404e8d5932825ce204ec0ef005600a404e809f26766284236478b808a3cb402490672122356c6ac82f105d65ce43c3c6472e66199a3bfc19f065e5f7a3bcc3d707922c923a9d59b01625d5a294c083010e054c0a680b12e6d146636e86e10775116628c85290d45115e15a94de887710ec93e84d124f110ee26b84d524ed08fe6f580fb1a2104fe11f813f01ea10ec3a98457032e116401e8d2926351166b7784588ea7001c212863d098a5dcc72d80fd1a21115e21d823f000e109434e868908ae16bc29c4457847e04fc22b95910ea3328c2c94457887608fc09f8007084a1a7c2e585d10d12115cad1835d0b1e16bc2d886131a4e34f45bf461385820f022edc007084a34f222bc43b047e04fc01e80f508b2024c69495dd01d61a4431e85cd0b9e16bcb2f84dd245e11ba21dc23f027e03d400384250c7a1a7c344843b08ae009c0629309098a176cb73861306b20b043084613827e08fc21d845701ea009c31e8007084a031426285cb0ba2568c308c5b10cd1176e31e8007084a03d422b8027295e031222bc191000e109431e869f0b96174434481432c7a052c22c95a306b20b04a579814887708fc09f863f0d3e10ec307809502424c7c1d381aa887704fc21d814308ad1166b838d0101fa37a222bccf701fa35ea21dc23f0c7a001c21280f5027e009c06284c50c7e5bcc21d98d7261d10ee2c59a1a847f04fc0308d9f01fa042467d8d9112be365a0a1c03d0ba2173c3c5413f827e050c08180611b3e16cc73041438d221a742b0813f01ee040c00384250d3a1a246a98d0d1cb239742a18d7b06d614e4b7c8d30827f018466a8cf10b6233a2030c0612df902de22b885c80c308fc083875312be386a02fc06100be209c30940ad87ba1b14190870880131e3c0ac4007815a199c00496bd087604fc05b817d006e002400395ef0922172c2e6862504b209d40a1934d12ce116439a85db08f2396a2edc009000e57bc7284459887604fc0568009000e57bccfa85db095e1fec22c84f108f2347a22cc13f015a342221dc0ad027e08fe08381051bd1050e31e84dd0012001ccf085cd0ae64cca056c009000e57bc05699f50bb618f426440b78012001ccfa95ef1a6902b605699670012001caf78e20815b002400395ef1afd001e00487871a9a001c05b8261015a5ad46e296b51b5a67746e540b7800e02b405b8fa1069238aa05dc10f0efd02deb5a8dac800f02b40048787000e02dc29681931a9d02de00380bb1c9e02b422c813f00121e1c72c81071cce56dc2e585cf2e2634cc01b960b0e621cfc3a681430a16112425784c3016e339a0a1c00700121e1c6be814311ca339a0a1c007027e56dcb898d331cb2041c05680bb08b200dc398874d1cce393cb058779035e58bcb1481f91aaa04640dd94a2800f02b400487872b6e02ec22c813f030a0dcc2e585cf000e12bc224850b0a5a08fc21d861106aa050c69785411a71050e22c81850a160dcc30887310e9a0d540c28143035e338c2a08cec8287142c0a18667066267c221dc787001256dc05680bb0b9e172c00384af0892142c296823f08761114042808108b204fc0c288e52ee60314013808b1a3a00dc39a83551af233dc3a3853f0a8a5d1469f81bb02d5158e3ff84ee8877116409f81850ac634c401b8354847f04fc3a997732df9001e0048787027e10ec3c380092b6e02b405d800708b204fc0c28373047e1d4430880690ffe1ee4296819309e2352a3dcc4f11a611d4600485cb0b9e5bec2618d311a5e1344bb98cf2847f1e1c00495b7015a02ec22c813f030a172c2e780370e6201a439e874d0ffe02dc11f84c30892142c1aa84f10ac508fe2788ce4816f02b409f8009035e02dc0079629027a142c1988dab23ad001e22c813f030a0dcc00480430b96173c11f850b23ae1124039808509865bf4308873100d21cf43ff84e91c9a33946a58d7b035e02dc09280071a1a1514b8c8d528c2300dc01c803519ae333a22cd6b512cd08fe09f8185047e11642b184e90ae31fec40785708ac739342a08e5c88b3002409f843b81ea1d4cb7e80932f2d08fe0c2856b10161f8c11f8107020a1d4c7268de908b22684d11423f8ad6204469097231c9902ee00480bb0f0d02b600487872b6e04fc2e585cf123a08fc05685631cce397c67781072df6130c69d8449088a) (ReplayFast.packedGroup 6 0x222608d97348e6700d40818732910f07140fc486b806a03dc391485f895e1044221482b824e078c41548578dc20c9cb4a484381d20fb4a55460b80361b44234860b3272667412693b528ca059c2b348278d8232ca408c6a919191efe2d085a715051ede16a82d323651e3e7b18f5905a23e1239cc503034919fe1c38c91043219fc3d492e32fa2599a33fcc910d5e573c5e6463ba02206bc77b462f805600bc0d5461d8c3a454c1ff91368c3b1014cac45f9890210b22f6c17b02f248b214dc17b02b5039e14d80e7014914363e393d30e5621cc2c3862b0dd512cea8982cb8f92608a128c41d2f3501ee00d804f281901e61b3940280eb1aa4a379802808718743314041807612d423f94b280370b2c00d8043008223ba021c0790596006c47688eb0642010c31d86490d4e5302021c0790596006c47683c511d5006e00d80791249006e03a8043003653d44ad863b2f62246203ac079003601d44ae40418082010cb11801a80f328cc00d40778c8a131a00fcf6905a6466200dc9050036007c4ba403d89f2161a00fc041008600f42f6807900ee0e1401e84b312c6007c165825111e2256c3db8918807b01e403b83850c76183403d895b129200f203dc2cb11e214344b185f9123100f616588f1007a010403c807b0ba618bc31288e1286a219c971885f124a0a4c163866129a118ee03a896c8c5f0b2c02082a1060a0864cfe91728b2306bc75444b38596007c03c824f30b90b6e14482da88771abcaa243b784821b1a166c43b1f1a3e3c2678f8a80eb1c74408801b00f201ec4ba88fb0d9a01ae3128662807f1b6431d402181624b7200dc03f112e00841ea801b118651d443c92c312da2414bdf83b310a2249201fc02105420b2ccfe8897060a0f54142865d00361b5c020803f0d8225b436e881112b6258c32687bf04321734421892522ea45dc24c83950c8d00fe44b8021003651d443e87992f6624744b64021804200fc470970b0526249201fc8e100420b34bdf89050602225c01097bf12925dda010c01b12da23841da8925112e19741449685123100761f0882680370edc00d89671281006e00d803f0b220b2c00e88e911a223bc10c82cb11a21b8c01e8041110e0f04765401d807e007446d943510ce4a949db88d2803b006c1db801d0c5e4b2443392a5276e245200ec2850cba164436b807700ea01e403d94350cfe21bca0d801d016612cc95d8888803b50d443392a5276e21bc3cc8591050a193c156821911ed006e01f8591095e0b2c00d8857003a1ce4468401d807e1644257801b10ae193c32e801d11b62484142878e803b00fc2c884af0036215c32786a7003a50dc46a401d8d4e4e84a1a8867254a4edc488401b80d6007400d802112ce44ea42bc897064e5f141b9859110ae236c44c886b016619b45f1485787aa197419397c506e61b842c8864f076e1a9c660942b298e0c1436188d711ba5a5446c403f807e010442b80b111420ec496e48a190ae010ca7a85910c9e0b2c45088ed124219741ea86a7298e1b1448848a1808653d42c8864f0596454441388ef332e23aa42bc3b71142225c32e88570b22193ca6388c38d8a2462450c6a70d5618ba44bc2cb11e1215e16591708b230edc2c84827851266aa3c7c3e126a91ce647788ed11d61a9cc6c4591807a010c4a08591125918be47c896711fd0ede1db89188a1b0104021993a876f0edc28688fd06ea0c744c388968a1b0f4436286a90596570c18e989111d10ede36286a905960edc519989111d90ede35498d087134a943d443398d4e51da165c38905961ce44a086a9284e2384a4588730e5a21b43d586510dae01dc03c891907061b14bd783d1124a61ac519862f120a252418e83390812215c180850d12950b2e39c8389007a0104461882711421b744a0892d11c20a3c1658ca30f1e25541db964f124a13dc482893707960c7c2cd88e49143209ca1388e2904f25b448e8cd104321ce401f80411282209c450813b1fd533462e187390712250448286ad2f7e0ecc492828712aa13dc48c86c525d125be058966c923b20444ad4827928200fc02088271fc9230e4b6881112b62474461842b00f201dc1c18041008625bc4a48905043245f24b7c919118610ac356803f007a01040218a3306ae2494a14828711421f1405997c30de23c124a5c03d0082010c8be8ee1054a4712461c7391281209e09d88a08e731ce41c486d7007e010c413858d12aa25b424e93970c9e24dc4b7894b09fe15ccc88853912c61a1435285c50caa1b942ae947d078611344378867107620bc9b598ed05064da411e978d118525be36184f90b2e4adc353896e904f25bc41397a712d9209e39c882712960e24353997912a91ce639c892c999f011ca434a33864e5ef24b7c96712b51646acf859112da0104965895b126e19249ca89548b2300f4021859109951ce62c5943287131ce41c4897492cf010402186b90be1259610c8eca92270f3cc5b49078c9e65ba1c4c389118600fc021961321d21a143498907122525761de97be92771a1429c470f8c9e525a1c4c93b071206ec38797bf284e0ef249dc58d12750e2649d81bb0e1e249448289190b1a25b43558389123925264828375123124ee03c8077070624ec0dd89130e1a00fc02185350e1e00f438c85b309960eec01e8043125a22840fb8ebe9277)))) (q (q (ReplayFast.packedGroup 6 0x13a2158c20500a2124c2f2933705623384ba94e2b824e5f4a70ac6d531cd235e18f86ab11ad003e8dc8867001d3836a1098729c0b32949728c3e9c071b2c4dd4e0184ea083a4e7d4bd139d37fe7e690a9035e3aba6fec597262137ce09d82191fd1083610682529bdf672c80b4de98d8a1b043618bd29bcf5f346944de5821e02226f1cde31d26041c7434de3820603fc7ef4dd180a209d404446ad8d5a1ac45c84dcf9302167c2d389da9b97165c2cd89d89103220489c4dc59de640340d791428f5b4914806850f24a510ee21d87ad257519fe5c08ae50cfe302251ac1cd208d287e50f8b0107d628d250fc3e707d2287a6dec03b007200d47664db987be2eac1f58a3c964b2c941eb8a2287b70f741ed43df87c20f641ef8a4c9b575ca41274da9a602083a6cdd7592eb606aa6ccd045037a3ce26c6c2870ca600fa6bcc0b330cd1bf605883b30df935968c091ff06664012440c8812009357699b835c9ab30f2c9d64d4f8d4614cc2128006991f1c74ac14b8f8b3e0f5c16f98430ec525ce197819f075125be8068333230525ae1e886c5064223acaeb88670dd52576358831f3341256614395d486e30dc42a493a892a74cdc3d193068f4b09ec140835c8f4718642f4453dab8e2e3c3588c8e81a70d2c2f3401181f61e943d187830e8614f400880d2927f1c5c331493582f615bca04829a92570eb4b1f869f065e348a3cdc4c12e965e423c6c59f0b0519d6142849d319a194c3cd86748cf35f1c09d988e8cdb19b433c895c801f1bac37486270cda4b62004c25d0f1a1d1c069800f00220022491c4d501b1240e1f095868d0309dc1ac438b8d020e2a46fc655333d230ec3e9816913f50ecb8798528fe71274b46947c8fdf621c9e9850d10e635623cbd2d72ee9031eba580c68ecf17fc98347038ca61e643f880b3257d19ce36c994888471294211464d8192032c01395628b8300d401c803b006e3fa474484c31fcd11061e5937b10f24b0c3928876854f0a9c4a985c11256353c49f858b088235344ac444180761ae42208d65248517063278035007617044a942ad87e21c4a153c96b054e5e9c49f42a792c225ac4a982a711be0ab438e864c855b25844b58953054e237c01a803912561fcc4ac82ad0e3a4bba326d381055b0ed432642a792a60ab421e8973006a00e401d86731256163cca986630cd252c4352860d06022564c428797054d19ce01a80390fe62564b3487670c9b227c3398922855b19544a98035007200ec38e82ad1256194c3f9957712b21fb497787030ece248a156c71d0b1e64fca58890312b20ab43268d67124620b4461936b31a624d23b3c039007600dc1d98903113e1ac46ae87ee855b0ab44b789028ce700d401b86730ece06da6bbc3d12bb135ae1e8990c9ad307ec0fe808892831b244a047c38d5665e2156c287063e00d401c8037335a0f2c3e287c30f321eac156833b0cda575a6b3c03900761abc2ef47678ece13dc40198948ce719cc3388035006e06dcb6487629acb00d401d803708824b2c782902505860d4cbf48029005a654498a4d618dd64d5cca74d5d90061eacc4a86810675356e14983b1306608c4a47971a9ab319c43744d4d8c9250d4a078d4c9a9f1aa427b98951006627a6a6c03900761a9c2ef45c1893a1bac9c184ba8037006c2e04d4b80365c6248fc01b123d351e00d949a9a7f006ccf140cf8036033a69dc01b27a934ce00d99289a53006cbc14d23803654d221bc01b086d1d3e00d874e9a3f006cb2f44678036119a68ec01b2a01207e00d881e9a13006c96f4d01803654ca67dc01b26cd33de00d946499e3006c9c54cef8036519a676c01b28d1339e00d94628843006c2104ce580364fc242cc01b10b1338e00d93b499c3006c9c7472980361ca266fc01b270d336600d932299af006c9944cd180364c62519c01b25e100ce00d80328113006c04449878dc2069a446c65d1119126e24d83e707c22e9a4bac69d324e001a4b6c6df31bd259e00d869b065e0cb4149953492c7182c9d880e90c8a0bec17f84e306220c4c22e930303f605940f7495da8f2160a4adc3c32a3914a6b8e86f682b305e40ac422f8a52020c043814d02a600bc117844692ab1aa4a274753832a1d4a26cc59509b11c263618708929700e4ba149178d52245a30ac62d0c292236361888c92931aacc8249418d524bf2478c6a711e109be058826e926f1924ccb48e787a2239a496c3dd2aa914563568514924b192ccaa47f38c961fca490c64b303904f60ba813c81cf12ac073434f84b60d3a282c505320524762c79388923303dccb44915816253ea488c0b128c10d66058835886bf02c41af435b81620d6a04ec047013924160eb969a91ff02c4af948fd8d5a5f0a47cc6d5261923de131973091e31b54a8b48ef8d52570a476d897311123ae1e897c891d3006c24a827f27e1221eba393f9110d238e0ea9528827b046c09e48e181625cba46ec2bf2bed236e0e58175023615242298e6891b34baca3e48d78d865da246ad3112ce64e62469c30f2e752346331866904fe128c26e93f7091e666a461c6630cd209fc2519853098a044c2128007274a4eec18c48a1856e5ce244cc3bd07820e6c1aec0b106b9225e0038cdf096a38da3f3c61f0cc90b9e08794a901da128c1734459832a11643a944538e921f9c06a801308a5) (q (ReplayFast.packedGroup 6 0x2d6a89ac2c3262a01fc11a5127a24e473490a84032269372e9818dcb13b616844f4530393e227ec2ca89dea2934524bfb52fd884a001c1799828a29345242cd859718d5452663985a1193908b61169974861b045c8a4430b861a0c2c0444f5fa902095c1948358895712ac7af4ceb835e33aa978c02904164c3a975d0b1220a07048214f199e3242da943d6d92c793d0e7a192869e6307140e08f309f3b25f4744ce891f3a671a974c3bd07760b0c1ae4f4981fa04247b24f2f9e5e3d227a5d05922de072c7a55145a28a1c4a8b2c101020647d231dc63b228d4246848819b06b542461ad94a706bd414e0ef91809f8342dc8488fd89d473a8c0d78fc09c87133c7214fcf98fe127c65a4e77a0a639da7a1c4d71f353c6682381c122153ac67e78eb121593a0678c8f43035e3a028a4d6c101113a76c3191469d033a740de8e80a06306bc76e4ef99df24522786d1651e1a06bc818511da26e41641b4911ca5bf149cca1517f817e45fc851c2bb0c8d16462c890a2a5bb44a420091d0a0a704148295091835e3aea276c4ed212146be1b68369242d41a6847906906ca41f28c8c25f235d4516176934e81db009c07651418d2a04c277ac2c1302936ae17a8daa8f6f3bd4858478f8f6e1e3c8c891e8868b62ec1de4209868a0822897d7a928723f7e0d28ce31fbd404e82a81c91e8d3be677c81af20254036b9d84e1287612ac0644fa7880a4502797d00d1f4e3cba6c7c1791b1d4146cf086469e3744bc78d9050841b4c1c106835ca24b5f640d581ea9faf0a04b074edb9db6449266accd522893ae67eb81af1d713ac60d78eb09fef0a7c0774edb9db606bc7fb511f8c7a1312782c3ff223d25ceb5589731e094b4e14f8032a59f0e5c1de519185ae46428ebc6df025e475cabf517f8d3e1a748bf52bf9a3a0d6a73ad60909c13676b5580329b1f0da40044bd38b9a369c6c98d9d1a86363c73a854906d22f4a95bc1952bd5464ece091929f4f07047d34fc9810e3f2293ec32906b9403e7cc90650e693f26041857e9f8f100c9094ef5a87e3f4a2c8c5911f8d3aae75581af1f91335677a81af201d334ed0b8cd5342a334a8e3c459068e471a93cc27f1bc9491625197729f773a7c0d78fbaa44309dc6f247b78f6e1e3a907c353058d47ae097839731ed479615a8646a3af0fc40d24f61898a031279ecf611e79473e2468470a38f0654a4951c586ea2f0278dc4050806483a741cf1b035e3a0a8dcd77b03dd449e89383ff080a453a893d1eb0802449a8cfc8e7147a0f2c5264fdba0e247fc1b691969eab063cbbd4ec3809601240228f549d2300dc01d80351d2139ee73d8ec29e7b3cf47d681791fb5466612c82551f31464e23784dca09301240239048a31b01248304e7b820a39ea761ce7b021204047615121808e44828c1c1bf20314606271848d22f93f7e04d84e092eb1a244ba4f439fbe3d0a810c037007640828bfc13119bd40960858093204a577215cc2b9043e348a791c0471e453c860e28f20a2fb13848bcc4e3095211ba832c04720c945de26b922089db04142765091a12213b28bac1bf038243b27b0c17d1ec145ce1c986a2a12304248485171883200ca8aec86b0e86035a832c04b00924192791c049008a3c8a8a8c05104e2022282ed0710666417289dcf69037e3c92890c0451e5522ce71f88b29d93040c0838ec89e7b05fc0be8175209937960268de49db303d407c804d01110f6e1ed8b189d7b09dc13e83569cf739ec07f81071db139ee75e8103224139de73d8f3d01ee3af207cc0f92276040c07e8e76a2773b0c07b8f4281f303fc08380f91d0141468e3840123c93f7e82881cb22c53d860c181771f6113b6adf84ed1ec13ede13b827d06b939ee07f80f91cf53c667ef8fb7037a3c6284ed22b080a4592802c17d2009424607d8f42a0cf014c2458088a0a703ec0808e7682bb046c0ae5025a1d203ba806c1c5037a4272802c18102ea414a7dcc177030a3ee21f0c85d2b1a377a1eec3dd07c22c427f5c63d098d3fa60f395289fcf061c4a54fab9f56472c131917e9f57099413491789f333e647d5826b04ba467a7d5cf99231a09848e74f9984be09b413491929f1b08149a54f8b831e033a7b1c26d2a413d661758f4f84e2093a782d51b00653bce7798a3f07ce2892779c3eb26dd3b864c280b314313b3605995769d5b3ab47e5400985a6002246dc4d711b53b2e799903b039642ca757c479099e236a754c25d04d24182744d9c709aa133c7cc497988ca5a9a447d94b1d123a1c194832b0d2a0c6c34697a70e3a52f4757888f131226a44d68287072226c43e392ab0e5625e419189bb31a63aa44d54eaf8d1a3a2438e94bd2f4e3a1c194832b0d2a0c8c50388a50d8a264c4e889e513ee13dc95595d9130a2774754d9130cc6338cb6784dd2762612413f8cd09d2719549bd4e89864e270a743c3271d12269c7438695079a0f444ce90e9138d3a261e289b69d0f3a1c1e483c512f13a1e193897b079e269a734c2870ca24d8c1c84e618d6255d272fcce1265539761da93809caf13e42cc85829cab172c3234e53aa824d5cabc4e4f850e4d52725c4ff0aea14e2724c1212b15391e38b954c9c8b122413685f29c8711e4bb84e418572081c1194e3f830206140c38fda9c7b0accb9c4e398bca53b4ba44e37898657a271ac47f3126) (ReplayFast.packedGroup 6 0x2c2a63fcc1518e61b1e5a68bdf335e32ca1b8cbc1166a31f4a1882890cb209041b8465f98fe1b1c32f8cac8d8f32dc65a8c11180613e46bb8ba889b311442e284f9280213649af881d019a0a0c41d86c705fd32d665b93db196a31b432d849f0e0f5084af38706996b4f6c7064c7f98fe308c60a8cb50b2e65dc9f88b9e98ff31fc9ab8cab09f21434abad88117d94d5e65c8c7f98fe21debf583cb0a1a21dc9ab838a98ff31cc63f8c9c9f9f50d46574cb590c62ffa484cb9312110f761ee8b1131562cea01fc64f007d1b6e36d831f0d62570263fc6c32af12cde58b8b4f166e55d4c404b5798fe3f3c65a8b572ad313e42ca9568ab0f2f545f79880a80f0904a0355858a1a62025f7d3d310e61baa32fcc85184a32ecca7882127a62fba1e3d2e3078e62f432f4c17a722653c60b55798cb61102abac7c9329d558e1e68794aaab0f3432c8794aa8b0c3c9ec99232a8e5dcc98398a2aa7f567c999947e87170e2cc3a48f989f2165447c9400aa73051c09848f98e5663aa31ac6ab0dce23e4433863530c94d7e24f935f329d53f628094fca5c34b84a025535a4aa42242a1925a8f2b63343ca9522a8c313d4a30553389f2214c1c7c6db071d54be27c9822a4231a4490846c7847a1b1a1b8c7c510760dc270ac6ab1c293aae75590a4aa4313e4259551b81964c24b2098290132131272ace55046d545e14c9906aa17093467154618d625182a76c3bb21c51e863db86f11d5919d633a87a0a7fb03a4a76424b84960bda33cc31f0cf21422383c3cb27fa1c1aa84d37710860144a075501afda636cc6654fb862a366aa76c30b2a9153061e595d8a7270c54a058de5272552cece296baa95f44142918e78a95b57dc08995e9338a502a4b7c96f241552ae1339410a94f0eec1de8329044a0d728efd76f25d1450e8ef9142a05f3c2c81781af22c552962919258a37346e40f6549f853a0cb4107515d808a45726c7c0fb1b1d526e32084e0a3bf482c20291dea07742a40e6903aa92f3ee48028fe09b6f1a2434e8db7000d3fae00384251fd5523e1ba8a489d1b00dc01a8e8ca4231a2434f869d1a9d08b6178822d20cd479e31186210111452eb1f839f053e04c4019441bb0a6106a7d8d48f216536e60bd8181030e3ec21f2c3e51b713ed60bd81811f69448e9089123229610148f351ada3be3df416991ac9e7343b40e18f38a91f45d48229041838e4102782d1391e0a44aa862d9b123c5139e27390c4818f044c8f280c682b30d9c0ac5487a4ea06fc84f508d8e5253f40194f879f0e42340de914ea307150c8a6c11b2dc5404e8c19013229911262258449010e5cb2a3cc17b28f151f6b168234a8f3061c8265115a3ca5cea82fc49f2d213d367a6905f037a4452a37c2f12f764ccaa34c6930a652c9636186c5135d0f6e1ed8b24a8cf5d2cb5643e987c60fa45d45465816214daa31d66f0ccd518618f97f2a8b319544acc65112b139a696187251cd1515613b9530a65f0a4401942b5a64e614c15a8668a0ab067cb8d82251a45137e26f86689fab5cec064809909c13eee81c8f15035e45ba7a3cfbb20a93b4e67196ce9d073a0c7a34e7f851e0be41638667040a5e841b09859260d39e67ea90b285a339fc16882d51cf139fe7698e7e9fab3f540d78eb69f8f655c99748ed91da3f1c89952d38262664c96983aea89f0bc4bdd934c9f8f23b47e398b4a307460c0df81bd1f09460e84581c31e553ef68c18fbca893092417c4885804a008c026804f034a334cd01888489bf4fbc26f543f87a23302477c6c507a20c744775437809a014c2715433a8160f02a15c32f0732348aa13c49d06fd503e1888313011150361de940b862a0c5c044540987e2651a48bc649122d288e1e583d51445241e48388789aef1b146bb53fb83de0e5c0f453f98dae1b04a5693c881bb0374aa453f788c651fa9c9c04f03d1218e9c986e910ce4dac9528862a7e32e4c65e53edab223c4a9f3c35d07813a8e7519058a06340c480153e188c600ca9eac4a701dd45ce28c917307754ed617286468ef360ec3bc9099037a3e8a9d0d44905a20b547ae537f865a0ca41dc40b788f202da818c1af1dd13c868188ff89d97338c26e4d999d9636640e08f20a6ab128ca2c502dae7641ac0f850299e0e06bc8144f09a05a06bc78451c7a816138a7a5d3551ac53cc67a58f3132f911668e3845892cf1a7c4b34887820e221a69fc1df1a7d064e0c9937ea38f1a348e34f5faa163d7a459c17d11654e7605181aa924703f4491486b808a21aa3dfc59b0f7d4e561ea9658a71f05d4b21528782224a1a0aec17502b93ee60be8fb89c7309ec71c479b8c821e6a6a5c04d1a951416254850499e30e84678400382f6000a3a7c02d0e9d4e2e2e598e8a70f0f8cccc4041820601029b7c6ab2b094d9e1e69846a6c701fc12953559b0a071c6ba47798382071479543d387a61de298ad74b26294d2e1e49616a67f07bcbff8127006547ce082810723e54cee37586a931dd4b7687c84d51e6d462e81c918b246d40de1cb92e88f2f3c4c81b8fa521361e5c42e461d8c3a4b748f6532f89c6153c996c63d09c14ca62ab81eea6471b84a9c531d8dc20e6c6a386a29da70b4c769518b8666462a98cc6910d1e4c568519308a61b19141078ce2a38f1a6c34f91c6a60749d491b83ff23f9473624d96190936))) (q (ReplayFast.packedGroup 6 0xc44128848f1ad217f42de85bb0ea63e2c96d957f0de630542cb8dc48d8f1c7401f467982064f8a15acc0f0e3a3054611935b06e24d6c65186dd0cc60ad42cb982133924a5c78a8bf7096a4a12056c36f007e02b433bc38f0b131c64b0997a70a9b644c33183710e4d0e3e38c870d0d0a1a4434986950e26534436e96650dee644c3319437260a0af4a178251261a138c0f2944b03ce04c40ca9792815b0dbc01f838f19561c740568601121102b638e9913035a1b7418780ad056b163c15a44b3850e612c3c9936b25c64af21ecd881176d0e3e01f836f07b219dc28584f70e3a644c331827f06e20e3c2a6860106324ec424c8587103a208461d87990eda4f4c1e584b331062ada2a6d9130e3a55341878b85168a0f2c18f813b30fe5b94cd48c3a871f142c38e991306e2198c13f943709ee1b0c2cb885310361cac1c7880910fe240c2c4831901d2138c226848f0a9a35a4c854589aa9a0c3c2c44677807e0dbc1ec97a70a2e3222300d93f07724e021ecccb907b2142c36e871d3226198ca1b827f0cee0dc418c80e930364ec4271932d1faa1914128845f0bfa18046b4978d0b7616f43a9863b1f821bcc8f546778e3a553464e83cb12ba2e221ecd7a719190edeb7095e90c750dc6b92967486df00fc1b883d90e32584ca688c1f0b8a305436c88fb0e265e9c34286bf078665ac33b84f70cf2195c1db8b1f17462fcc120836f0f2a2d9c7238ac28cf3171458d8b9f17e21964120836f0f2a2d947238ac08cef30145fe8b1d1742501cb3b43b7b29e207441d8b21076e2e9a1ecc37118460dc46078371182a65dc600438d893e12745f84371807e0e3438c96132f4e0dc41ec867709ee605c41093d311f61c4c35f83c3071e2144461951305122c047238aa68cef1c64a6886788b4359e4c6643d9a9a219dc38983c307b2544c3e3872b329e32221ecc49f161a55a45e343718e325344b0986c718e613dc2d08321166a31f463583d90d920dc447245a198e6168447d86852cd91b1e5978c5918b62ee41ec88fb09f212cc342996b184d19e63638c9c8cef2cec6438bc9335e322a2d0cb0b30fe2eb21c6c03f108a19e41c6871d2a9a64fc2d08c971972605c40e88210f321db49e99881202a31522d0cc6f18ee2b74618955f2a5d0e3633c838d191231ac32d871d2a9a64fc33b893715ce576c61c438d8cf21b0c581838d09ea530438e954d0cb60f2cc86887d10f24b0cc5e85a131fa2bba2d0c3cb321a21e4961871d327e0cc4566438d8b42196c198871d327e0f2cc86887d10f24e4496199a3317a0e34c7e8c3296070f2c0d48c72959b2b34bc58bae926f13dca6047098e3a1bd233cc709192e320c65c9817103620843d5876d27a619e458147098e1231ac49b8c9d302e2e14570c82127a61db440d87ab0cf124de32d8ae0871f0c7c358838e8e131b0c384893709ea2e24a608b2a926f2dcc5be87078cb61c1a384c31f0e121ac459b8c730d860f2c49b990c966f1b0ca994709863e1c246464b2b8a2e2dda581d88116c52b863838c86926f518443c48758b8a4fe2422d7a7007d1c1e24f859b0e0d19de33b8c9d18763634574467d8d8a2f522c4cb030a2f0f2c0d4438d96fa553457042cb95ba633461840ad859632aa01fc03f184202b42c486df0a2e211438d83230cfa1a441c685928a2f162405688450e361c4c28b81df10cb138427182510cc5145e38d8713286e19f428b85bd0af615f48c085232ee60794756940d0cd1211638d94d0815b00fc05647efb0425dcca4d40ad999202b465b470987961c223cfd30726490f761e284b2815b32a40568bea807f16241ee86df0e360c8cb0994d10d220e3433e8593007e1c6ca688c1f0e260f0c36f86d5174e2fdc5908c150c9e1274334866306021834422879f05060334323825109c519f638d94d10e2616d482985ba871b51fc251943b264e19a4999911500ed00fe38d871307865344b09851710ca19f401f87ef0ce20e3459584b316990e361449431071a4f4c62188732ad91fbe97686e9279e2d3201fcbb317be2c5401f8be68a2f1b7ca1d858b28fe50dc0729389084a10d499980070d9a5e640ef81e50b6e145c68e94ec87bb0f7461183dd0b121fbc6558875303624223f7c7ef303632ac484cbed197231541e295208fdf1fbc5f68cb9239a0b2c19086cb09f24e9c97a86a7197d1fbe5a487ef19410b2e62a8cb916b6621c27c82ca90eb2fb464b91cd31550f761ee8c0f10ea0f445d34875906e30521eec589126e24241ee8b4116890f761e581a907ba204443a98d1179124264848937b03624dc61d864f2b0d24de1e5883712d62f7a484c909166e4e9c5a282890cba0074b42864917a124261e5890903524e9c6578649126e00745884909879620dc48482890cba0074b42864f175d2d06144865d10ea5f94bb14b37966e21dc5a04b37803a193c61d4909969a0f2c41bc5971211197e3618597001f13e4007403f8512196401f438d89f214341c645898cbe1c6c19196130e26534435f8589166e30446018b231752307c32b845104824ea460b8836966f32a41e18b57166e3204cd78bea8b131c6cb098589181e219664e87ef1689162638d871307860c8c35f94d12c2631fc2c48c1f1802653c40e883b156221922c4c4f9196a127c2ca92ff0c5a162265accb506420dc497d4cb58fde) (q (ReplayFast.packedGroup 6 0xb2c01f8373106f03a442184e3267a198a1b9cb5b007e0b2c20794370cde1b1c1b9993d0d522bf43288be3106e5fe4adc483783e606bc2de856926751b1e01f840f01620b2c36394370cde20dc48f877f26ee210cc0d93b10cc21264671824d040a1b4c2f5891109e618a45ef8cb3287e32ba41bc03f0596103c36394370cde19f441b865f168a56545744837a86e19bc5a6867d2b2a2bba337d8331a8e19ba363c03f081e0b2c0d6843d286e19bc1b9877f1086606c9d8849919c60934369891109e632e4314d68d10110dce5ad803f035a50dc3378cb9106e2bf4427886f0f320dcc1e686c70c522f321b9c285060a1944427886f0f320aa410888730e5a219c9b59353035a0c9c37092f9081207cc1b9835906ba5acc0f581ef073a033499393d1108a18c401e4837807e06b4a1b866f064e1b841e18afd0ca20c14142884f10de21cc3cc872d319a0aa4204821106e60d641ca932718a919be3708293076260cc9d29054881f103c165803f0cde19f446c8ca9305e0df45ac88371c12165c65b4837b05e0df465b84f90b2e51d443c9391241616044ae83c08cdf103c6644629a876162c9d2973b30a5103e31482cb007e103c33788d90cbe20da46cd4370efe210c47c89368cdf0df4a92920d07825f9c41b97e70cdd19f6361867c881f2e6401f86290dc25464439872d081d1fd6270932b0bf5103e0d6837d2446483491a8669060266242078ee903e606bc2de8943200518d6cd298128c5318d4165803f126e18a43fa8de90cbe1e54374989110ce2c3c5a192a507a23a4a3facb89126e2524a1b88d90fea242434f8d47302125261ea83d11621236649b94370dc20f0c3fa943b28fe54fc48480e503ca173c31f8ffd12551fd635588d90fea4eb246ccc4117ba23645a5493787da5f9c9bb884307820c4495894988c5300fc1658635035a242465c8cab1732546443686ab09f21b54314985f063a2fb2314cbe918a212743144909a87654fc9d2973a8c6b0b2c01f94370c6a1dfc42188f9aa164ec231ac03f059618d465588378cfa1e54c488b448f2b1aac5c246358c6a197c337c7950cde2694588466fa76e2d3231ac37d286e488c65c86350782482c90485ad240e150c2a0907124061194867819f0342078c6ce46358b9a1b84149864709322fb45cc86298d9613e436a831d0c521cac01e45838a9a00fa165c03f059615361f883638e361c4a165c2cb19920b2c2a685830a9a0b2c9ed84f920be0d8a2c1c58318d913661e88b168597153401f866f0596242465583272fbe06841f694e10162247c6418595329e1cac438943515fa194472984d9197e331464b87a328f624da165c03f0cde0fb43bf82990a9a20dc16598bb07820684a4c96ab063618d45c3894f15da2f64019837512924e2c6524635a9320c6c36c84f90c6a653c395887111f221c431492c90d962afa31ac4f916f62b745e286510d9618d2165c2cb337e19ba47cc84f156520de01f866f0a9a0b2c41b83c110c60fb432f8bbb07a248f241bc863007e0fb432f8b752a3221b43d98bbb284608f4c91466f8a9a0b2c01f88f9106e2b0c6558c830b2a653c395887115fa19bc5ad4ac3807e320c24f83b11ab62b0c652943510ce4dac8a485849587165492d4903879a1964a9148378cbe218c41b466f893e1b64328948b0cde19c440e9400906f2cc441b890315a923ee8d5976491f3153447d8cab173223e464148fb8a9a197c4318b7516621aac47d98908c5321c4355952d0c52211a337d48b0cde4d0a49bd83d277523c657e8b5b319a3152422cb49187e633457646c7957e2c64c668bb6859715341658845199113662ca86d90cae13622c1ceeb27b632f45eb44a187aa4e8a1b1cc6d09f24f6c2c1872b10fe32f45e142cb8a9a00fc363893715860b2c6558d610ca22bf2165c1ad15ba31bc427886726d60b2c01e849927750b2e56e884f10ce4dac43793530f3213e43008b39050a0c14165952b04224b2c63d86a7178a1b2c1e684a111e20d8c01e863128392b0e21e83b11ab62b0c65585951ac2495c32786491896162c6484ac3835a31bc63d943510ce4dac01e895d89324caa49bc54d1213218c32f8c6a9207565447dc6c5177520de43194e11ab60f0c1f688371662319c5dd865d11f5153665b8cb90a9a31cc64e938510f21c944278aee9013213cab68ace8a9b1b1c01f94e11ab60f0c1f6854d0cb620245e78c9b11f71b149574809a70a21e43928fce8a9b31945998c710cba1924353854c8d8f202466486c7108b4f6c640884517ae23967758cbc908b127c27c969090131b1c404884516f62e1cca7872b10e209443744845aa32219c9b58c83329e32aa404c6c710c62de436388630d565a3c63547f58fea21e2363ccb718e632e4363879590f21c94364d51917111b1e9c28c9c8c0310f4631454d8d86531a15ac5e7264201f4c5f425197321aac664403f807e0dbc33b80ad815a0dbc01f82b50d8e18042a6803f06de02b415a86c70c0209445618bf301665e9cc898663180a183413f837118160c6449280e927621b24606454d9832153460482b515962fec05999130cc6183413f8371124a0c6460e80e927621b26b3e862122f1153615a8acb0b1a50b45fd80b31faa3c4a128c6c7007e0dbc05682b50dba1804bd3854d01d23f54c89866309c650dc9d8932d0626) (ReplayFast.packedGroup 6 0x31de720962698e30e946774c6fac7e0fda636ceab17b239e2633d0e518c72f648674c5d8d1e191a620cc410ccd15b6370856d2f6d0bf617e99232e75316e6db85390d0e5d2a628c0fb02123dda620d4b929024bc22b6d6c30ad91706b7b85c11a5a15b2619ced11fe206bc88d4c2d8abe1584368846c984f1b84bfd4b479f722d1a12dd10f2232096c8884c178bce5b840f44c1189aa50425e3cbc721413036283832f0261302eb4c89730756118caf84c03a86e4f842714bfd8abe014c67d429188c60394b9c829117452fce342868b0ac1131667084c48957157c231845d00a607c425583f717460a3c185944897db664c5d14be9a0863cdc8648d8f217d24d6566833d0a7e06ec5ec9295206a4a6484c811b090a24d25f3c3b926fe0e64a208d089087210c5bf4be397c6441247dc6c117cd000e0238002888f549491188fb16f1088e02997810916105c833934d088e10dc30d822297c7435c5eccbd92a49088e11185ea97b70d9c667454f8aa6153a5ebcbd71e852f665bc859b24452de68e28b7897af133c26a8f94968f4014a4b817b1f592cce0b3987089072d1c5999293090649ea5e8c4ff12761cba5e7cea1035e3efa5e4cfd1035e3aca5e3cfc5035e3a9a5e2c80f0e6a15ac02480451ead2ee65dc9161090245525dcc48508fe455a5dbc4e9168f12145a34b63916626945ae804506aa253c240921896bb39f478b81af1e7d22ce4598e3f16b91e0e9a68b63098e0204a2d400b89d24f8c3fd8049008e002c3c1905b1f5e595c8304ba399ee34248a0803297430424082913c970f1cbc0b14b7dadc60d54024906296ef00dc01c8fe496eb0614a3c4b73806200b4236808502952d9e39786d1323611b4042932096172c2c8274b658a0a00ca5b1d59f27aa131a595c09516552d765a4913096af36a41634b4982fe060c7f04b4788fe121c9404b439686012c0228f9296871cd49f187fb1dae5d5426a8f92968317ccc60848124fd2cee23d848124ed2ce69b99480966f2cdc59c8ff304be3fb259cc85d1d3206bc8254b3784d23aa412e885d1fdd2cce240848924fd242624284e927ca242255fcabf23b52cc601b803b204d2cbe240923e95bb2b7489f4b2bac5a33ec0b381aa8847067cbff96ab267e33dc2338422961b057c7934b07808e01147934aeb867a058c1fb81eb03da059406f80e52e7634241488b0d219e437424d961b15d62c1a58fd6ed32552c3e5878fdd030244fa58ec48508fe490258dc049008a3d4a587c18502fa4022586d3c325ee4c3a56ad2052106476456a8f7696173ecc0d78e9a957f481c8428f791b1e46a255acabd156a2afc4318ab8960713dc6bb4b0184f608ca575c4012a765f4256ed009035e3bba56acd8f234d2b36c9b833c958704ec4214aad8bce250c2b049a5a2623ffc0d78ee292bb46648918f1b1c7e253e2428354923f01240228f5082c7054c0a8959b02c52426242856e88cb0ffc864433d88ca239419e44578226115cb2047118d0a1c42472c2ad007d119619e871908c9236686490d707fe43aa43dc18b2ca92126c14853490870dd45e548378e925dd2363c37517a912861ea84a1254e631a1dbc0290c4a02040624389b38a0a4c9d28d471fd60b04b6343718d8e2bca19ec4652f4e119441b88d9296200fc1b883b710920cf41c488430e121a944ae8c6b09ee1b5c3618c7916f2170ca868bc090870e24a5887090d4a210c2cd997711c9210ebf286d716e6316462e84f90b8654345dc4389929e2b6219ed4b115de323463988f9297a1a34352863710865f7ca928949193a643443d87ab171204ec1c4833d04322f6a47ccaef191a2e2465792e51885212601f846506e220dc46c94b1076e32e4424863710860df491190d69093242457e8c9711f22122484cc7b16f630c456e92e518c5236623283710b1e163446c8909123e2576cbb895c91cb23945e3495d991213dc6bb8bd4929f65dc574491f991a32745c4838917bd242646c8cb9192e32ac47cd94f10361eac5cc958117d923666418c7318be31ac6168dfd10361eac5bc958117810e26ac083891ad521267028b86908741acb9285b4906f1c7423247f5a00244cc0d78ee486e3119401f8c8f007e119438e83b7106e0dc40fe8727b22619f6393866286e300fc232871d106e00fc23283b70e3a5e9cc8986630b7a0dc4c24827f092a34a21dbc71d076a4f2cacb8e5d0df207641b883b68cdf3b7cbc3912a8b4316dcacd84f38f6e0e5ca21446fad56338a232c5830361103ea298aff1976331c62b8b5d06e71274142c6530b8a0a1432c85a085970f54c639351283906c601f82cb081e0dcc05894370cde403423287f5199219f4424891f0efe03a49bb884306224ec427184a919c60934369846f1222021427991b92dde07cc106813315f6314c05981b10ec64dacc118cb690932d1c58b8aad165a2d3c1e880b30b2e3bfa3fac0b1286e19bc23283c307da332433e8b47162e2cb45a7859709f24b844244465a01a128ca3f97db2a7e567c7f584650b16117c22397bb2ffa1fd233ec65d11b219f462988f92a01236646c8af091f332dc2cb8ca891b32baccbd8ad08d8f02cc6234373881e0b2c01f86c706e619f4a1b866f106e236447c8b4d0cbe2d1247cd4752b2a21e4d078af491b3172c331967d0c46188433487f5309249e48bc43738d8e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x89c9d586248de3111c00583bb30e2005c1be83bb1f4e4822303cbf32a051416a5c8666888f002c5668505088e0f041be86f10c0e013c0ee981112ce2f8a111c0bf04461312303c6f103fa07ec2d98505088e0f04149833d0abe181c16388a1aeda199a303c33d0a0a002c370844707820a4c37885b303f607f43038c0d0abe014c16188a112ce117433398111ba2077c98684e09143111c1e0833d00161bc42d985050dc20a4c0fd81fd0c0e0df449a90d68c0f2fcc2af96e7170e052c27f85332422181c3688027269a4c9c06246f186fa111c1e0850500162b3419e88a1009e059c88290d717b2259c2db9811124e1bc2450c00b067a07a40f583c3114216862db85730b41228602686e12ee65dbc9c493f70946199c2db937122fe149cbce47ad8ac22fcc3508d008f072fa486b46078bce13fc2af8bf300a62e1c29986d1269a614c17891e70ccd141600594ec888f002c871430d97b2482215ad3d929be0bea0a8c40523a5002e38e800a808312d4690400b82a2002c19e85930b6216b41be878300820ad4a1b9911325e0c340b3816503c2078c33384e109c663ccbb698fb273a338c196930c861b157c5e8819d20ce5a8c17842b580820cf4566800b02a21e0c1be85ad0b62164cc8d804f02ca07840f184e707820eec1ce91271cfe0b1c5ec8b39056a1b44230830d0c0d0ad615a891f022e39ec285853f088e4d34bb6919916c5111e73d84ff0a1614fc2ae86850a7214c44ae42b5806e00d47454041801616c419e81510f0639ec1be85930a1616b42f39321024214b45c3855f010601bc0b9868f0d2a1a443688041099a1414c7b81a1126e00cc12a829d041e0ad41e088a127f50ad619e853f03765aac0f28abf15aa08ce242856b27ca13ba020c33d0016179c5c386d10d7e1a5434781512642020c04285ad0abe164c2968acd0f060df428585b116ce516c5b98447082218bc129804107820e7472a82c680834c840b980830bce0104a4c82b4808307941d18f23059208cc8bd8edf240248148e0826300811e0e2c984ff0b5a16c4beb96bb2ee657a4060808100fe01f49908db70f06199cc888de709c2189435c85390a6258241dd839b0ab24fea3c1d5e900fa4c846db96bb0182025427f991b02ce61c414986472b9a1074c1e893b0ab91816911844705a31b1447d41518b62199c168943702a20cf4c97860502ca179c3d08ead07820eec1498967058e6044bb686f183ce138a302c1510cce39ec168800b0e3a07a456681eb2b921b8407280e9286e0cf429f81bb0b2616b4c88872f0a1613fc1be855f17e663ec348848f08c6136cb9c932b072a452c14e852d2fd22c0401990e10c4a36f408c8b7504b22df458e8b2e85a3199c0a885b1159a0cf43028e7906fa0b42302c5e7128607a40f5855f091e55442b685610b8313fc0b1456d8d1e1b44a2d846d0c8e00ac01782f332a203ba256c5e712865aa4a50855e85a32f64755415185a21bc41dd833d159a002c28c97730b6207b41f6839327f6179c0b385ad07820b0cb5d85931b6e199cba590a302a26444c7d930c82a336dc27f8151095a10742ae42d18b620cf4005977303d2179c6b7816703da16b438e96bb159a164c33382d13222138c7ea87ef1cea123c03f8ed3044e1892168c4ff02a21574247944f18b614e406280c90d7201fc2f786250c0a31bc23341518d0a1a3c29c98cb2e9660f4995954707ed002e566833d037612bc333815100163fac2b6804f02ce05942f381e103c6075468c8e7728761c7427383c107760e7472f830d058e081423a912717b22d7478d84f109aa1fdc3a189232eea0b4476a44e789ce37122b6c66700163fac0a884af159a0cf429f81bb0ada1bc41e08db507764cac9d284bd0b1616c42d6837d2dc239ec5a3855f1d225ccc78d85c117b2269424284f10ff61d6c59b87352e4246322e0c37d224d15b6333800b02a2162c2d885ad2dc20cf42af80531b8a2b341be819d09ce64bcacf91e72d89139e1be8bd90cdd002e0a88667095e2b3419e84c1098602542c585b10b5a5b84005804f02ce07840f1888b06fa61c4276943b184e4cacb55842320d600cc040807f082218942e9825b241648147b3920109aa38d212dc84317b21eb2005c5ad067a1c7426081510cce2fcc2af80530182096c00583bb1a8e4c52005c151067a199c2d68bf30abe014c060825b20d6162cb7085b109861304566800a81831b843478b2a80170df40ce848f00a6025425782a1018215b42e0976d01123744c38862f261e096430f8017051e11b42668ba106fa2d1c2739205163a002a273c3f72446126c202913884b7130c040807f00da666cb208c770da231c4abf41518cce162c2d885ad15d63fac38e8acd06fa05442f38ead1d5639e41e083bb274a2f620a8c37d1fd61c7419e8acd03d2157c026815107820eec69d93a50f061b445c38c6c82a30cf42af848f06fa39ec2578ead170e05440a986d1005e00b4041817308da2be431284cd2b3e179487084e704b6444c01c9049301644f2575c5ad0b62162c38e86670982130c566833d18ba013c0b38aeb0a320f0485180bf19bd2bae19e8acd18ba179c027837d1ade433c42187ad17b2606ca3f900d274a156c5754c5d83d207ac02680932e76042c62e856d26565dbc98c85d11a1131762af83f72b920a3c68f955118b9) (ReplayFast.packedGroup 6 0x2411184bf0de2068422b83c127f60c3c18b80ef07124d8222bc0090b7612fc19e8009126a247c11193bd0b26115c27383890bf5115e25f833d001224d411185930b7a15dc4b486e108ad18163028ad48de30cf425f8009126a247c11193bd0de23ab473c87b71d56164c5ec8389078112fe00484bf0b752bae583886928221d7426a8b0c897f24d425f833d0012088c2c9967b0b7a15dc5808aeb0bf75f84251943b0cc6188c2fd4aeb87760cf40048935123e12fcb3d85bd0aee2bac9de84e696030c5ca7d4aeb822653ecafb44bf87760cf4004891f044607a4a768ead097e024c2c9967b2d5a51fc22e939295ab436c49d996724192b365ec929c955b442c86d8bd92882300a4b9c50f129d257600492588f43495480892470a1e210a1d3c7a103b20684b5583a70d2a2ff23d0c55f00a61e824a1c00921cd24ee8189136926f059c02794090b7a15cc4938bd909c6164c0f380930986664c5b24935801219a248fc223102514ce2998fdb20fe0da48d148378b5620dc41248d3a00e3bb40d7913c9143002419e88131f8244242c78ef521cd204eb3d81528fcf13fc5f995150abd17ce34684ff32324d022d0c4ff17e6157c2b08539082e1a54969451982f22f6a275cbc9215d125e75c90b488df5d2c851841d00650b7632e82dc85732aec5638aab05b62bda159d3a123da465416b8f64844715cc2de40c1a39a48f202ac24f0fce095a005d09b237a48d48fd8d8f1f4900261be833d0012002c2d9805503aa157c02982b30182088c0cf81a10736351c1ce8c27083a00cc38e83c103f60c3c15e943308c22d5a111c71d0775030619e800b0b6601540ea80c10566657411142b38012002c2d9805503aa657406081d7022a57dcaf482c1287624d490440c18b62002e060805500120cf4159800b0e3a16dc6da85770af25ffca1942b3818201540048acd067a57dc16085b70aee15e4a56891e81830cf415c816502ce013c2d6871d01820154004866108de14641dd943307820af415981a10736351c230830f26562d5c691803319c260f420e849688df015415c81e303c2179c19e8167009e0304566866f1102139c4b184e108de14ea15cc5ad067a157c38e805500120ae40ce84eb00a614641dd943307824fec6a3845d061e51b2275c5ad0572067479e833d0abe014c060805500121984566853f037619bc66a84e704da557422e940f26023a3456e8c33091201242b785f31026202c6f18ed901f21d5c13b81e510ba41fc82e85332c010ae62d6833d0abe1c7406080550012198429f96e1264204842e0850b0a5a0214041807d02e61a3c34886d1054e120cc7b95170c8e516c26689372e720c6412a80f927f60a8479182b909d60d54a08924a89d709b48c842b9a40a3d9c90084eb1dbd030602a8009067a16b415c804f1116030418642b980aa002408995e9067a2b34afb83150b165b842d682c10abe014c0ce80c101120c34230845d0c0a37ea02ac0090b420cf402a8acd0572013c0b281db03ba441486b871d17b2138c22e846312c650cc4b9853b21b90ae645080090b4216cc19e80550cc22b342af80530e3a07ec15c910521ae181c5ec884330a61174123943320150ae65f9855f022a2e1cb73868f0d2a52ec15c906730a609dc2f582f08b430cf402a8009159a228487187b70bce4b6c0f583c30b420fda450c05500122b3488290e321ae3bd416097db17b101562d880548f5b545c3d0d65d0f59015602a8009159a0cf44508ead1cf21e846698eab0a320f041dd942f061e16b4469804f02ce0594a198461127607b4c08896728d924ee15e8393260a4c345ec48d383d2157c71e946c91430024566833d0de2013c0b288a103da12fcb9d977328161174a3f48a180121c7445086e1061a184c6b748a180122b341fb83bb061e35bc867900d28ce2f64713430d82260c32378d2db03d61bc40f445c18b822ab202ac33d159a00242f392db03d607a4378810f009a250c2af86610a7e06eca0a83f7170e1a44368946d2e724c1426680e508c60e5414e82932a2e00ccc24973d04b20464870815316ea142c29684831b7a2df4b7180552106572c82746f1897e5cecbb9838907ed14ee24d92228a673f6c1b3836520c512fe46996ec888f00ec01c9188861b115cc1040098e3a002215cc4ff1a9e14ccc8e855e843f13fc29d4017897e60f2005c0173089002619e84470012087c0ea800b07820eec1ce82c70b6607ec0fe88a10abd002e223821f03aa6574004800b067a16cc1be82238c0e157c90489351086614c22e95e32015087e004844700162b3419e801722d2611428c83c11b6a0eec1ce82c72ffe067c6a3837d0fea2f6469185b7325e199c10f85790aee34a200bd6a10b6d0026223800b067a0ae4cae81d703aa463cc7a8111287616cc0fd991b0abe2fcc029800907760e6c1ce82c3033e088c018820f2e22199a004c4470572075419e81d731ea50ec2d9855f00a62fcccae991b03f604448c781d9001600240cf96ab0445002622382b9231e07540eb98f5287604440ec93d918820df4cae85b3001606ecc388017126a2afc8cb8c511fb63d9c8388db900110ae6223800b057236d41be88ec85730cf40058447159a1bc415c837d061a450a48fc37d061a495a15cc19f0dc252cc80693771a8e0a4cbdb85b70cce348ca4082b90aee)) (q (ReplayFast.packedGroup 6 0x51c8b894ba802300441844837877a0d1419397df1fed204eb2296112c3d1eb605886f48f4356349c74423a0d20d9c2114797890a2cea37cc7290a6d1bce34d812d31ed1bc6a478a388c2729243628aa28c175bd46cb46058cce23fc16345fba77e368a2eed6e1309915b623c84550a77533427745338052008c01382951a45139eb1b982089bf46d48d7908e897f00240d3420b84160152256c8bb1a9a2322255d59f09464ccc26f44579dc2299a1c4c97510910cf65e79056852340640d7914e80130df4004425bb226198cb3d943704fe096c0fe88e919a265c212dd9130cc609fca1b967b277a16f42bb8de51bce503c8e3855508d20fdc31293fb25dd092e5e683cd167d058ea079624818340a48ad40098182002419e853f0376058c12581fd05225b9c1c481d503b2075c8c7994704b6115c26687970b5e50dc2718bf308ba1bdc6b483b9033e0684601884d0e4d115e5ec84bf213e49d41b38b608713092c19e800901820a44b738389277a436c88485af286e12ac877845703b60394074855f0a76118c5f644578012092c0608163067a0a441c484572dce436c42191090b5e12ac2ed943709c607c425686f321cd12b62ad86dd0ab22f9c37b44ab801203040b1824b067a44242d781fd03ba2fcc37b83b907da1c9a22bd78f2b2200aca5e858f123a1acccda4389867a00249de84ac8523163422b424b867a0024060816304960e24b7084ab0c760ee4a0484e70522037c07487268523092c0b18009067a03041c496e1095618ec1dc81a105225ffc0cf8cdf2812139cc2686f307361b749fd85098ab2138a255d4912fad0e262c6991684970024060816304960e247e090db221644245ec858f1fa90e2619e80090182204c48f949c85230e5c1dc425ba46e400c83e8f731dd248ac42e84d5011a03f4c6e424b80120cf4a04825a82c70304004833d02c6651c9e5935b04965b9c0fd83890522075425586f531aa2fcc2bb93fd0a1248d2255c1d7099a07ec9ad93cb328e14fc0dd858f0b5e63d4a1b84e308ba5e049fe84ab246e485c7b98ee9093620da148c0c10012058c1c4824b26b65b9c19e82912211142629d927285235a640fd935b2796651c65186dd0a7e163c2d7829103b6015c271845d2f0235a49fe82590956400c7b9921f245648c401b818101fa25ca255c8430a764074937850f24c10a46b4c81f10522157a1c4c0090182058c9e583890496075c19e994727b212ac91b92171ee648ac24d84d5190512ae5ec853b24e90e26004833d02c6651c256424b867a0024060935b02c64f2c65186dd30c212ac125816731ed092e0608009049652440b1935b30c20cf49e5994703de63c4bb9838926f1092e00480c102c64f2c9ad9861095618bc19e994709ce2ccc0f7810b2ee65bb49c094bd051e0b04a3885dd17e61234067824b08d9139e7dd8bd9127512ae0f68fc12212163cbb943898a762b5430e4163801203040b181d92b2e077c0ee8ca30dba0cf40fd935b03fa054c1c493bd07ee577cc1091090b5e157c255943708ba02221c4c009067a4ef4004816303b212b20b1c0c10012058c72e83b52b2e0e24192945e82c70304004935b0786328c36e833d02c64ef4a4895c907ee305c14784e721b62b5449d962d322a515cc10860b26c5139e060800926b64f5c24c833d277a328c36e95252446210c27384f731ee161c01288210e56182c9e9887f275a307c496850916bd058e004833d277a058a273c0c1001222848668405216d058e060800926b6328c19e853f03760fdc16784e717b244dc0b190db15aa400c0f181e523a241f4b5c885d0eba42743a496d482c7179cacd8153182e058c2af80850ad9139e060800926b6328c36e833d289a204c92d99891f7512fe91b8ac32071108e1b691a0871318ec37c96e084b70ee487340c1867a002412d94090182059c49a838903aa076c0ee98113326108c3098399155912b686d8bd92215108e12d80c1071207740ed81d5067a0024a048c0b18cd0e2649a838907820b0419e800904b6502406085e715aa3f047dd8db503c22f648e380090b790e26060825b067a0024a0485e7126a18ec92c8113071206840f181e12bd238dc2de91c7084618121c4c935001203042f3863b04b6496456a833d126e442a12dc0090182096c0ea83bb21cd096e19e80090182059c2f383bb21ce61c431d4223a49a13547bd40c1926a002419e822303f6045406083c1062a096c331943719a223a42af425b926a03041e08315067a088c08a8009277a096c566923484b707ec2d7855f19a2198a060c95d126a088c19e80090b5e157c02980c108ba0e246b440c1867a088c2d7855f0182646c12d847509160cf406080090a7e06ec3d0920720e23fec900811b0a1e5b8a12dc33d044616bc4a181d903ae0304c8d855f00a62fcc49a811503f600249de853f037635a4a05915104b209fc13b918f0a6617ac5bb96c50906096c9038edf241648147b38db901ee2baa060c935044607ec19e80092dce052c2b980250abe115c0609433091e198a22bc5730b69030611181fb0296009419e96e70ae6657449a8115001203043d6838984fe198a060c2232dce0cf42b9855f03f6052c08c8025170e1b4400493bd126a06ec1c4845d281e0fdc0604389adce142ccae853f095a11d463192532dc6421a111c33d126a) (q (ReplayFast.packedGroup 6 0x1a7c33491c91a7e076c1d78ce702ce00fa02cc6910d121bdc65195910d3a1a7c34b8ced021a19a4cee80590cc60ee413f88610631034e00d80a58e3a16f202cc69f11420d7200dc05901a6038c09888e3003618f431f80a5027f076ca9440e380b216c4069813103221a7434885610e1a18f431f869f0cd247240d880e327624cb448281df075e2d02098cb3b01a7034c02c85b11c5d038e348870d1135034e02c81110b6218fc09880d31116038c0c581ff03ba0d12098c1110b620644599858b077e038e160866881a7034ccb3866881a71a7434885610e1a06b458680070d3e17342e7813102864cb423988f501a601743df8d0f19ea33cc0d8811b0a1e5caa069cdb7000e109469e8c5880b32c3406980e300b235bc6a58007084a365c70d8cdd3412341c95a8e2480b3038c7f580d3000e1094348869d0b9617342e789730ac204fc6b7836b265a11cc47a8381139627644f599e900ba109c2158d0f1a1a016468943818702173c2e6869d0d22158409f80d31ade0dac996847311ea0dac38d81ad03621d421c0c0d31c5d064eb778358827f2cec071c0d301c625dc6b740e381a6038c4458d6e81c72c1c0698b0d000e00ec31f85cb0b9a174409f819301c60e0433095a3064a57dc25782a10c9a349cb758943165601a43ff84f11ba6252c6dd464d8d3e172c2e895a306be0df21c0c0d30cce569cb8440e38b96174433495a32bee198c150869f06be04fc5838b0d0c7e17342e880e32552349c56a419381a635ba071c947010a09fc1c040d38b7a064c326874b2e0a006c06985e70a16022c1a980e306d603e438a86612d6614fc3be8e111b591df63dd8b0d000e00ec3be889506aa20546d04895800e172c02296b719f92056586800700761c8c1aa874315591df6003803b1cce345402283548e2b0d4c31f82c71219038e00d86910c7a18fc34f80a52a52079c0718715075e06b424d8d728e9716f434e86910ac225cc32681931fd62c342e685d10b9e1d2c090836b263e00cc996808b08e623d43be86611c222f4c595981915851df62e885cf0e960484019808b1fd6164c28586670b9e173434e86910ac20dac996847311ea5b4c98f8973027e2c34003803b1aa22a7c1aa8b95158636823a5cfeb161a164c285874b0cc22cfc708894316561df46c34813896a13c23bec973027e001c01d8069102a35f46c183552bf267923a5cb0d0e96199c34e86910ac225cc09f8007007617342e78d512f362a7cb6988f506aa35f2326cb3b032716f43be897703263bd44af858b2e0a204a0c9c1930f762c7454f864d2e0a006c2c58093265a225458695290376199c34e8691000e00ec5ca95510e3633fc2ae89751b96113c6d3464d963a064c54f88950c9a162c34e86910ac2204c44e90252bba06c45758666913b12bc34e86910ac225cc34f86970b9a173c34484cd28fe5e6ca3580872d9a2572409c69d0d2215842e685cf12fd193634e86910ac225cc5868007007617342e797730c9a4cb40f48d990a1611ccb6988f506aa29bc02e8d0e8efb16f434f877d33ba659c16083c111762d0a3becdb70b7a1df44098593095e1a7c4458b071b6e2c3431f85cd25d20ebc1e186670e36183449a81ad05860ec454f893723be079c266947f089a216c53d890112a222f444e8b8f127929ee54f889516ad24de44a8b07161a001c01d8b9519fe01a43ff84f11af5204e3be88950b7a1a4431e869d0d3e172c2e685d10b9e1a242b08813012a44d454f8b2f095e199c38d92e9206e5e6c0d6931d09ba577434e86910ac22c1c6db8b0d0b9a173c99681ef08e629ec49b4813968616f23bec895160e36dc2de8b0d000e1094348869d0b9617342e78b5d111615845af84af0cce1c6c1a196db2f3602041988d89102641ac27883b10ffe069c3be81bb036207e25afd5a92bd12d765a196630ccd2d5e003803b27c635ea5a1c69f0d3a1a446db85cd0b9e04c42b0814312ff07a46cc932d08e623d44bf8a790ea210f25a0cfeb13a2473444b4b3f84fa56f23a5c34b0e952cee7f58b2e966f02144b44b339dea19a20c9c34b2b5e064a597cdb70b252cae595826d04c2371a595ce0b04be375a448c0070b96224258ec5cb0ba20b0c1a982389137372c739474b8c7e3e843a5489580c2367c0848d909123226c44a842b11212b566e1894b1bb12a7e56a8daf04c636c24b9ca9f12e52bae34e863d0d2217342e785612f3613746e58d828f772bac3dd8da0961b001c23f84811cb12c1eb8996fe960309ec1ac490daa52351c4864aeb830e06146c947518b9e173499684730f7e1d445378c650b3e369a56acdaf1bb52b361eb919e8ea307dc537464d8ea219323dfc05d0f7e344a53dc69d0d2215840038047013a346c6aa850f14f525766d6894312b92b0e67f8007007601845e283550e8e2ab67328e592e8e343a4bac1ad0d3a1a442ae81b12f96366447a8a8714de2a0c9cb8a6092e736840bd8d4292bb04fc00384251b8200ec9f18e592b662d024a1c049008e351249bc007007624dc5a18e58926f001c01d8069102a4fa42878d392bfa34ba49ac69f0b961744cca93e69027001c6a98e4d1cb2204c698492d880a381a48fc02500de053248ed7bb28c52326044846104a522ee7db95ad06b92286ad88968909b01cc681484995fa02cc62a424fa90249f412743098162) (ReplayFast.packedGroup 6 0x223428181212b8a049c29c86b9060e0274bb983252bd2138c33395af0bde4c941fe9126813b1a940d382932f523714302809d29f20c3c14883d5146228943878a2a860f2a8c04e9773064a57a449795af29f2449a04ec007013a2d1c59881a70526261cbd484cd1b8a40bc30294f9057a0c3c3309339067a120c07c94ab1e99085610a81a7077a43948a483bd034e133480690df1d5a4384be585cb060e145c404886726d618f42cb8543142a173c531463d94a65fac31e430794ba2a4c5358a1d1196233c75f84b3060e572a10ac23904291c061f58a7684730fac11c45a5950e165c54843eb86e22a141f2c597151d0dc62cf85a5193908e61b88cad19761664552421584720f943dd83eb10f21c9440482152ee60324065802700fa05ac6cc85fb94ea196c2fd42158f760fac43c872510121d949c88e79026614bc28e82150cb617ec3a58c4515e207dc0dc43eb87d65dcc06480cb004e0a7c03e98bb02d60f0c6cc84730e090fae0038e7921ca14bc28e83c1042a244432d86bf0e010f9611c84cd201a39e4297851d042b001c73c97cb013a43941e0834706a60d2c48885f11b7a1afc1f28853042a0fac6228af103ee52d210aca1b152e29a40598ec71d9e3c3c78582152b950fae04e8d9907d6218486c90b321f6440486582692b950f9673c97cb1012219c95283710e021c1432e83c33176162414c8a2e84731b84beb823922925f5c44581a50143001c0504239af521b843e9888d02425714093888b078208e43df83e5102a182c2cb8a8687cb2024433936b07ca4da42d28c3919362b9c4b28b82911b5ea47ef488b824257141e08dc48f7f0dc45528cad197616643df43719012219c438936b0ed62a8c0fb81b506e2395c57692a3187d1f4e00397a90d725fa405087d286730ce4547488595222a1cc7c8a308a2f2a44543851714b50ce654a8a6706722a12429c7bf15491eee5518c5519721eec57e43eb96b20fac4468ca88f7f1efc62b484d8b0a214c24e8c3c902b31146588b8b12ca2bc23e9d5c503491efe65d8aff0f7707dcab943e7948a0f9c51547a78b2e27b23becbc1310230023a8c599282e51dc39586ab0d4e21c44d189fd109e53d44c9474b9cae4e6c2c2849d18511c566648c530b3e12742c2870d8e5621fcaad8bea8d8f2ef4b448bdc835b048409381ac8b831a3434a85c128891a7e0c3894e8d3b3ec4336895a8d2f26c42cb89ae8d231a444f8859913f51a462cf85a513d11a261e792d08c6b2a4c535863514751936bb98ef509c650f417c463f8796295231eca6130462a0a305c59f193d17ee5488a8732f629a22edc5db0beb3d140e281c11e51176e84b91668ba32a149c28a728b9f02cc74d456d8ada371219ecf01067a07340df916c8b9b0f2c4d3450587f214122e5d0a7038240fa2c4cfb1207645d4820456d838e073c7a045059d5a5dcc21e44f19f7a3f8a239c6c3150910f621e8473038e073c79944739e7242ca21ec43d2152071479a443d9e72453a1f2c37d0de2482c90092071ff64814838847f0a1e460a1c0c49b087a092a1b5d34b079625ea148c2911dfd0d0e1fe8344859710f44f3416faee605bc6cc423f887a2a020b7c16f311a05c2116c6c7170901567a7805484173d3c28241ad8ae62f420a1d9370b1104c632e82ca81c708b4bc040dda86e3b2a02cc4bd00b10366171820a81a706ec1f24061861e037200bc099002d01760c38b4880b31484828401b8dc224aa00ac6511c9d001e00d8007084a01847378015223e017200ac0150b66016202ec0070036017467480d901a6006c34b9211002a5b9c00384250b9638841a999d91891036600d8e630d2e48440038d350a1e30d4069c4b51cb5018600d8007084a034c88f806081a700542d9849512d1018600d80071cc6120402e8ce91cb612d408184f10ff6006c0038e6309021a5c908801500760184b1e96e7023e355cb908e2134360d4c70382651b7d018600d8e63000e34d428786970036484461a405d80365dcc68880451cc6005434b9211250e34d40c080070a1e5644240803b1c423bd41618deb047e36fc13193e8802b006c0038425223e01742e685cf1b46396c03080d30b7639ac06c9987091a005423685731aae133499681770382038c0fc97731afe4adc2fd40e3800e11fc030877b0fd213ba06cc01b1cd639bc0038e5b08fe394420984cf0e36199c277856d035a1fec3fb85f50fa61d0c6ea835133fe26842d282cf01b23442069c01b0b961734d0c84951bd60d0c496405d803616da02cce71003701642d78059003616c43d3884d00a6014402785cd00b9016600d806f00da008c038807300b21634651858f123e4c24448860b110a334c00483b31b35017647a893280b3006c029869d0d2266ec02780590b5a23d44a640598036013431e805309ca1a7434899bb00de0094039870d0b7a15fcaf0858b1a2e5aec02e88850362224a00dc01b0b5a5894d0c866280371a4434e8689003616342c780d30b621bdc3868669022a2cdc8e4805902a65c141d98561015a198c13f8cd111ea27b202cc6890dee328cac886910e1a19a459b91c9000e109434e85cd0b9e01640ea931d03ae176c2b080ad265a27242398d2b33d10166348870d035a328cac8863f0d3e01640c580e30cd2472469f85db075e27244df83cb112d038e0c595910c7e)))) (q (q (ReplayFast.packedGroup 6 0x11ccae693bb03764e34ae697d7292a001c0dd83fd0a03309c2b6888088e7001c0dd86e10b7a2234097812708e60a6427686d303764e3448e86610a02145c26d82eb0c11145e271860305fd14060dd94f9017624ba276c0070c8d11ce0dd888d024e1334beb938d08e616f2256c799108911ce369891d08b706ec33098492bea3cbcb7780f90bb63a04244978909de4f94afc42f38c160bca205c43d2ee637fa001c00307b31c6c2de41c3838641ca1dbca711482289caaa8a108673001c36f830d0cd105aebeb816a8007000c502833900060f641db43e5938625ac4db43d98b2613fc06dc9d101b626dcb4483d11402241c9d643b78006281a19cc003076e28244e989f913de13e424e859706710ede0018a0706ff0dfc3d389f686ff27444fb937d197a26da19cc5810e5621fc65e89b8835b27444fb89ed0ea2261206dc9d113ee4e5c4ee40bd91be280202ed54f2ada30d2001c05d0012164c05881b1288a0524ae284ff0006036c05e81ad2d12308465b81b78e0e32020d6cc53035a53d40db832596b20c945d488fb25890c969db8879258650c461041ada7ea308465b849d19860dfc57d40bd80ba06c42c984ff0012571405894450292000c06d81ad0da211843d1855d017a06c427f96890012571405894450292036c10a880910ce4b8c95296810cb61df20d6c009035a53d40db849b042a0a464b58c1f1982306a0d6c80910ce4a940d681b5064a218c43b8290864b2f7455c945917490a4660f8b9f275a0f0c4b1421597be21dc5d341b592d6212a0d6c80910ce4a9424d93ad183e08544b588fa81b706c46648133001206b4a7a8251036a1b44230855d017b502c333861f0bde0224bc2846701b602f408b41b5836e06d2128d56d18a906d643392e3036a2c64c438baa836f0c3c0e8828f0cce5dcc17c8275076e2be20dac86725c6620461141ad90122bf4433887125c61dacab383d917f5000e003805d001202c40d88593288a04cc27f81b51222215c35f8003035a332412883ed12c60c943b181b718a602cc1484325a6d64a94c9283d117c25d945e1429195e22af456d849d07a254da128d447052221f4128935315a2313c596890317690a46a3a9681162d094643e879915f663345ac41ad800e00240d884ff12221afc42b81331012219c43892a50ed606b4a3a825107860f441488963156a06dc0598bad10c62eba148c3d11629094640488710ed6219c95293ad26f6196c10a83ed12c62b5cab38c2a842b202443392a528ea2d52001c857016251140a495c50a1614fc0dd83b129c253d4c198a33301a3d7c0f181a103ca08ac112834d0abe2c6c019845b281618942768f99157e120c0018b7506aa00ec84041ad82662024438876b109206da0b7ca9b0caa5a04524405d835a2a8402e81ad042a514c2c984ff14ce2a3c327956d093a4e5c437886714e64a94b44816f1536171432a86c1275a110441783c314b20a0c0da83ae842b06b455141b5864e17020d6c1ad00ba164c0da8715196d06d60da8809286a55b4a8c8c4929ea2dba0dac3d709fe219c9b592a526d2534c9d68c732d1232ca0d6ccb90b2601740da821518ae32140fb859d216645648b181ad034a12d404a8ec6842b3154ab6886726d64e6c64141b5800e01742c984ff2d1205bc10a8c5703ee358c85390ad215612d40da8ea50ec65dcc3f78ef525e6138c21e8d990cce020403f8c250726156caa18624842b07dc85690ab18aa5364ab6416f835a223202ec05d0b2505aebb980c901963664013807d02d502765508a7d2afa28ba02ec09d229216f410a809d02de0174148832515461694128859714aa235c51b4325800e0a44266829312ce4cacc08801b09522a8c2d28325061e0df437886670c9a39ec86a90c31d56001c378837d21a614bc28e97cb22e61b4c2fe86190bfe419425690bb16ea1e5c12e9410864b0f942398a290f2a6242148d833154616941f2825194a621dc54141d1851e0c3c907954a80bb13340e88251077601741e1980107a5094600380b12b8a094429c86990d42140429980332f0a08941ae98ff1b3256ec2c44251af96172c6cc83530b120fec17a990083a31334c19896730220f0c02ec37105e6094414886e9006e04cc433887110e61dbc3b5872d03ee102c2068269060207445dc805d064a029c0da43259d6239eca0841d1808e01140e842f3995a166465d416fa292001c0d38293130e4e34bd4850b0a66348c39c81212b8a049c29c86a502de0bcc23985a5064a0c3c333860511fe1934bdb43258dd262444338a29203628aa179ca89154a2a4c27c863482df069c1498987099a5ea40b797732bd256bcbc495250b3e488a0b7c007168e181418786612672120c2fa80f91d0215c4277409d842a0274192833d02de2a8c28b82f306710cf6c199983154617ec19cc33d0ba10c9600381a7271a0c1eae6932a813b08542de809d060e05bc551851705e60eec87242f3a9ea0ce20b7c16f000e39e487297cb077636647d8835328320fec17982c6860f001c370896705264cacc1983af075a12a418383251cf23bd4333864d07f90c9600383c30a5e1474be586a30d7e1c1443c9391064a0cf45348a87282e2a4219ec8790e4a2e4c364432587861c1443c872527220c944268cb6864b1a743644307b3062a8a148c2510dd221c43b5989a813b) (q (ReplayFast.packedGroup 6 0x662c63e86552d022f0203bc2f3054e000c2c593af094601dc003882719663234abe8655169a11049dd8c1480ef0a9c17980030b16027443c872510fa20ec9d785bd04a251fc226807700f60024c0d82910d8219542fb860d0cce0c04a1a8381036a1cdc10a429190ee307a10ac29117c906d642782b8813b09449d78077036a085203bc00728fe11749fb84a3275e1b8416893bb274a191c04e97e1201a0a7414f807700125b3c68e80330162067c3a7814523ce08bc04443078e5655ba181c3e312aa1aa43168633270d0bce001858b341616f2153c0030b1606c42de9a0b054e32dc55082f319521b0ca6742a7854e094454298cf14f909462cf8250854f2a3c4089593193909461eb866d2a39036ea87868880070f64001859280430f544cc40038006146c0108251140e036c5024251940e2c941bf89d313f227bc24e859729d20f444dc42339306167c4fa411d8d8a26da010c3d9004103b60e6904c8043164c07680030a36008408e81b1046632dc66493f518421c1c5f58c8131025a249e98831198508ce119825104f32f7c4b58c1484a306c443b8ba717ee218c32786eb1802219cb4492a5036908ce128886725c655d4611411d95422a8c03dca5910ee2a3a010c0030a5a142c076802100f600240d88327306653841d8835f033e06840f182250fce00ca03dcaa100f6109408e886f10da21cc3f887b30e5a067429f8aa306fa22cc3788a67118a230451c8a8f1492193c9f5957707a2508c0538103081209744a789a4833b2a8c5338a39151e1f0c542411daada299a03dc3273066356c1d8835b271a56c42224021800614b40768021078200241be86f1219e5f5c3374021800e000c295851b0a5a03b448886bf00f606c442b8425004262c40ce8233054e511c9bd8afb10fa314c3cc87f10ca663347668b4e804306c442b853f0a161094beb8021259e04740ce823304f20a9e1ea84d884f3511c77d8ef926f621f457d8c530f321fc405986530e063a3c7608ecd007218540c08107169e255cc258303129d08ce404886f10ce1fc4952823304f225243288ecd28ea0f445844279a8ea0f44553423390ce4a9443787f1318e4eb49bd8b4b15522ca43138ecc833b103c404886f0f3223c208ec0070342258cc1e8c26822f10e411a407b800e2444285811d10ae1afc212811700f6067408b880910de219c3f892a504f20f0cc5d829904660f9cab08ef284f34eb454d407b884a045c29f97d700424b3c03d819d952229a450d8a4b153a1274059865307a212ec9ac93ac80f7001c1ce938d2f521afc3708425101221bc43387f1254a01ec24582f108da13349cf9739184e0bfc24c819d1de6193c25d80b3046751d4505419db18e4eb4516407b800e157c09381a50146309a010cb0f004224544698e8d15ba38e413c93072b6256a4242856b19aa30cc03d880b009209845858757129e21746f1411d800e1b842858425023a045c1f598cb1cf1045e5358aa51526094450e864f022d047600389112f524e34beb811d259e001c0ce839d0d7e1b843698233091611ac301973905fe221411cc80910ce4a94a3a8a2e84670c9c119966f088a1824ad88d5c8467001c30c97bb184e18247ac84e32b9906765358aa515262a2424e84f90c51047648a88d315ba371471584851616150cb718a8314c22a1c08e849d0c51063652185971489045e05993832aed03e631d83b106fa1bc449d40ed8b2606ec001852d01da069c07c8117061e199c0c6977307f210f20c6c0070926045c187828f03763ab416383bb04625d4c1fc8f4b2a8d045e0dd83fb07a6102a07cc1bb077a1412076c007000614ac28d852d0dc20674076829301f2045c18795470cce106400b9749058d045e14981bb022e0ff421e83af269e513c9a041178376452419e40f9800e60cc14986e10376259c32386a3302212a41fe830f0cce518cbdd97490da60b1c1a197730a1103b600386e10b7a06ec1198239060e646cc6580070a7e0a64c5d86e10a163ab475884eb07820e4c24288570ab203e443082f50b2239ec5e3804904ba045cad480ed2945045e27588b3031903e62758eb1090a03e408b866106224c1424b95ad178e3b0c4598261031b0a9c1aa4117822e0be4983835d2b62063466c4239800e0a64c5d86e1201a39e475683c1072608e41a1855909c6137407088610952518c333843f1c72188c03d835c8687001c6cc97390abd08e60dd8238846706ec11983fd087a538cc5d4307837605ac3808e788467001c37081bb201a39e475683c1064e08cc1fe83430b4219142ac84dc846706ec17983eb04a232e4437859909590676001852b0a5a06ec9c6845b0526067418786672e920b1c162977329f20bea0cec007000614b4295845b03764e342858307000e0a4c0dd938d2f521b844468967025e049c1fe819d29c253bc119837d05865dccbc495252446167c7c384f11e9a0ccc50f419d84160ff436994e106fa067423986090c3259ba239c48b281651ba22dc00703764e34370850b2fae11cc22d8299046657349dd4233800e14fc0dd84cd111a049c2af8b472e7203e4119445b800e142c23997d703764e342de83fd08b65734a4a850088b7001c29f97d70dc206ec266888d024e157c5a3845b1cf6145c1ce97390467176c1198e808a2f371444081cd161511ce00381bb271a) (ReplayFast.packedGroup 6 0x72c8fe469d899a47547b284d523f91a1e8fe97a30a1647d4337847f0cda3d947a481cb09aa5daa337c4af096a63d476e466d8242075cac446478f62191a326c64d20de07048fe46539bee54a41538f208c9b07cc326804f014a47ea326c18f03764f1486646478aa201da31ec5431a410a061408cd08c6f18dc7b8922909a2489231bc6371ed6133c7b6463789aa45da04ec09d20ed18d60c38e448c276514b41460ba81e19a22dfc2f907f916e6251866906aa1404b56440ba1c6102c3344003800616fa166c2cd2056143c76b456d801216c42d7855f007e2394ac181b08ab3239405642e185c24ffa2a7c0a50b71151672e85288a6f0ed438e93810a51148e3d0885c89e3013ca2840ad815a06c2204c3750d564f74204862729ce1f3a229c0a50b6d0f7e24c84ec876f0764c1940f3a9c6182c0794339af4e1b74b3693810b1e19a4359840b0c6d0bb68e690dc852b2c9470189f0815b002437e80ac847306440c58606838b1a1c34c8536835b128c27086df0e3613c4334419d852a4cba07ccf372162071488240f181fa1344229409f83d207ac1f980ee813b15142a1922480b3029404f80f10dbe3f24a688669000e0c8c342871301f21b8c2c988d10cc615b410a91cf092a18940ca8f9d0dc6164ca6886df1f92583cb92809d102e545c18c80591ab617c437882bd0cdd02760d38e79013a2a3a07cc6690e26544410a8f3081e303c44c286e301e2029404f8fc92c1e5c942c980f9032a15b207cc0f90dc223443808fbb246e442c83586f10762245207cc1a70c6903c6052809f2e4a544437185931e323cc41ef81a726aa0f6204fc2ed014a148c2c580f1033a534440b8339013e46048e78e8912fa297c07c83b6833b03c417680a50b1606b41fe8aa3047253840ce42398c2608e20d6c57b0afa058a078c2ed014a54440788713102e027c6cc94f9125d027ea68809f02d7043c33440f1814a148c290858b2a2203c41fe81ad1e625dcc2a740f181e2029429185210b165444cdf816b0ab206b2078c0f101490bb605281a70af615f417686350e26058c1fa463587f2467c87742ed834e54442c48d9907ea0bb4b12456d8afe125433140f1aa223c6204fc0f101d600ac04f919287bf15b478c43dba4ea454c0e0908e81a70f6c1ef80d314b918ce4e383c5137518a605895b483276124ced81928ae3479c33145078c5229b42ca8a78813b02742b8424d99c620e401940dd8a0e093406e409d8b32167404e46298b32167462c460b813e13b2304c4f92bb118161c1891489cf139cc7140db9cae166406d45ff8e32205a2fed2ab132d17de0fb85f6814b029400145fba71a5ea4bf845f583ee609c410876d254617d22fbc3c929a914a61da97b50526565cb8d852900fe09dc35e45f585be2aca2edcaef2a9a2e222e8c99d0b9f28044db89c313ba66bc4f645c1a1ee41142a291008b4b4e34ae645a1978231f41208b348b230eec0e883bc8ae329cc2ca8a848adb52a4798455b87a229222acc54f29e218ea2a7cfbb1d4607349bc45338b3e0c362cd8a74800f001c186452f800e1bca255c0070955139e00384e688df001c237452b800e153a28fc00710f5146e00387ee8a2f001ca494509800e546a282c0072a89031e00380c68a03001c8f24459800e1162278c007222913ae003942a89b3001c9da44ad800e4c5224bc0072645124e003982088e7001c8eb446b800e55fa22dc0071cbd0ac600382b08883001c3cd42e7800e0b9a21ec007305110e600397a48833001c4b6440f800e1d4a205c00733110fae00393ee87cf001c69143e3800e4e921ecc00727750f4e00398548727001cb274381800e147a1bfc007264d0d7e003891086ab001cba5412f800e04ba1a1c0072ead0cf60039738829f001c0a74325800e1562179c0072ac90b860039652854f001cb284291800e4cc2141c0072a8d08560039418836f001c67841b5800e4b520a2c007233504c6003932a80ef001c351400380ee27dc1ec8077140a01dc00182f3028a06d4098821513ba196c0db413189ee04c4c67943b28fe033422689ed275e2614c0d82830d822802141c6a90522307c141899a852319544ce83d528ea1b9442d887d0c5a18349a999730ccd0a0e32e878a836f536c95c86c50b9906d6001807705e605140da81b7042b166c4ee41b7823a536a0dac007319e1b8435484a328764c9c9dd932b019a0a0c4ce865d036a4ebc1ea82d128ea61ac43e899126a60b841208988836b1974592898d07aa61aa0a2c58b13c904c6aab89c280ef0f6403b409d98d22eec62c894117fd01de03b8cb700ee0bcc15380030b1602740988145036e30820a2d3af028a606c192414594fe296c0da84f70796669a098c131192a32045818bea8263001c37093af094651fc9fb932705a24e9414e829f2fc24034019959f02620024b67819f02ce2e8c0a2906723ce08ba098c007274a128c9dd8a9d1462286c5258241026102762c581bb0b3e07dc04e81a7216502760fb83d70b3e0854386809c842b001c37090b3229e0e8c99341b594b6356454e409da7365504630407780060bcc04e858b102201dc85e409d80060a9c17980770b16027443188771801027612881b5001202c4193886318be553c43392a5000e1b8404e86d119de191c24c84bd0f4631e43248074836b218c539409d85a2))) (q (ReplayFast.packedGroup 6 0x102e452993700a60134271871b0e2614041b7c3f106dd0e164b8802500460e1429581a308165e9c2c78929114a01b403781ff0d9622e445a88af09ee608cc3f881d104222ac3cc876d27a61a74c4188a88d9701340278d98881700941c280230a56068c036806f03fe1b74452871d2f4e247c20587b68a57229400480b10a561c22364c04f009a07a2295c04d00da01bc038838500e6366c02781e9114a014c027856c870b22941c28c8f00110e161c283b301625a0c0128023034a14aa35ec48528210e1603680230e3a0ce4062943900e201bc1c28025114a052c03681ff009a013c7558d990de1169e026804f0b4d1a9694d99b3251d1a8e026804f03d23664458469d851e0c3ca2b43d387de0f4a343d1b106d2483232cc241107912de0bc84b687a71e1c1e945a783d2366445b44f18ae613c2280c06f00da07fa206c65b12b10076328801d13390fceb0a95030a6a157435c82f087232f5c944438f8b4e167465d42758e325342070c6d127565574c528275092a15e4044832309c65f34070810d021e5894b0783fd11d9050eb0981430a9a06b4343838f133a274450289c30c9e2fbca18438fa77a160a0a1c1430e2e4ef41c742db8c3261720d6d937035a1c6ca68953e82871c6c0a142b986ea036a0a1c14329a214020a1c143326e19642a683910d0e0fcc38d94d1253e0ae49e693d310e6213c5ac82db19850fce3438659078a0e4487483f30d9a1a740f98883159e2bec20692b32ad91a7607491b9010a45f232cc6590daa15341c88687158e2fdc60a8651093a1a74bbf933507862c84404936710de307c9a993ab08d208f416c80cd09c51a762a68583138519662a68bf915921c6c343854d29a2584c60f8b230cb2558c4e2439186c6153434383c307e61a743528ac706424a7c35183908d4b0c1434e83f30a9a1a1c59094290d474f4c43988088d3b0fcc0a1869d060a2d6234ec14315f51406a1d84a30dbe198c3898669277a09fcad085012a7d1a2627b86da8d0f0c8c3678583136d14361e283210a1a620233cc0b11a3a01da162c30f264a081416240db8cde28e406d8b970d0e1a7437a86b516fe2e2427b86890f8e1cacaa0878d0cf22e62344c5650d122da234ec56516d2036c5cb868717124d6c2c78b7f16de609c41093d30d1362045b046798d0e16649de8b8481b7268c06d86791731036e5c489a3001228e40fb993716c2036c5c246798cf22e22343d3b30e3a2e245cb89a30cf300241288a388cdf00244d1450da97e19c42864653896a19e2326c55f17e613fcc8f94ba8c7b0f5c1e48bfa8b571c7419c45a98d6a1c222a5c3d71755039e1aa80e68a8f07dcc4087c10d1114ae1d9959c85c30b842ab951086e71b641b9416d83160774a94816906560d6a02bc11f00ae05b226dc68528d113062429632896f097c1b48cce8963373c4c089fb0b3a277a216c34d2d5d107617a820529710d462a1815e85230d1c03b419b801226720a7c2052f4103c61988008812325245a840578aae15440a74013a3f6004c8378df7012247dc2d79715225247f48fa8ff90c9a041c01b817d083a0a448668f2106a2049c04a91e300ae3d9441584d5033647b42ab85510aaa47c423c80f1104a16ac30e92910e6a57fc0d28259339e01da1a8c1e10ca50a4620e809123ee16bc894801320de5c547fc817d23ea041c32691fd03f21dd43bd87e30fd20a442b985770aaa47c4267847706a25d5442f91ee883b14fc148c09123ee066e009906f031e5dec86640d5807e06c4ac180088123004c837804f0ad20294866803d824e0754a7b4013a3ea00f400991fb0b7a5d74866403d802644a408391fb02ee19346fa8df11ff2046c01e8edd1e4207e49a487750eee1dec3a187570e7a1d343f496d7280604f427a86cb063a1ac439d87d5100202447b2804d014a15a4288847f1025024609289192eea023425884b7268602d201ecff9083a47dc00991fb23fa44a46fb90cd01aa14fc2a491f1007a0a9cbb981e50b1647b420091d103365afa01ec01323fa433406a854b0a8e046c894810702ee19346fa8df11eca135414881f92692221c3ba877701221d0c41191e10e9a248c09e831d10aa1ac442388790e564edc01e85a88523004c8fe80d50a9247c4246853f225237dc8f1842d073a0e5c8f68401052257a4beb83b12b5e4742216c03f034d035600991fb23fa44a408381770c9a37dc42e875d0ec21d5c3f487490f961dd40fc91e301aa47c42168f6509aa248c2d583d523da57fca7c8397001200fc058852a885b5dcc08584c10959035675780d52ea91076c85801380264332123c02b083a3d8206acf65095e5dca009d1fb048e3d9406a801323de47d42d78ccd23fa47dc7fc81cb0a8612148a64247a3f647d412391f108f2075c08692e71ff2046c06a85af034e47f48fb85492dc607348f1839723d9091e0eb890523aa136c1ec81a681ab142c8fd97a31ff2004c8f791f50b5e47f48fb8543090a03547b28f490396236c42e91f10eba5e043f484af2c6103568fe97a31ff247d46fb810d03ae10e48ea8edd099a459406a84af245e091a06ac54302ea2422009c4250d0e004ccb085af23f5004e3438ff902ea47d43378df70d3a004c21c8edd22ca47ec2d791fd0c7a47da009d1f50d3a19bc23f8f651e9213a43fd87f70fb61d0c216801301aa) (q (ReplayFast.packedGroup 6 0xf46a4817502f234946fc97a30426142c3c487e102f610c470e85271c25084e2e485c332ba2104198821d1b65080e91d907f03963dd20fad21503963da209bc695068e145a09ac35f07f100e601c89fe816b55c43888544811f15f42bd84ab0ccd00e64fd80038006281c00481a70032023c1dd8d7121c61a7401c88d1016a3f2a047c5ab0031000e50380190b56174c00c80032fc20f040478039202202d60048c970276674451d891716f5000e370801905260dfc64b80090ba61ab429b808f19921924373886726d6000c51d983116f5000e32486e710e21dac436880309ee04ec2898569000607cc0d9408f8012023c64b40afaf6a08da047d9fb047e245c3004039ab365b9c0014019807230d400c8c090432086c1018bcd063a0f6464c864b093a1abc1ba936f29ca21bc43688730fe21eac39683371f22084425d80a705260b1c180830f0496279c0d784068073023c21584f70032080c01c89c709a6398201cc08f0856127410c8203052602d440e881b0e56200c438803929ca02bc50440b5b04e023a057c3b53049023e27b80190432080c5fd86e1052627540048a6b011e0f7c2c3408f90421db416f40198436080c09a85d9026e200400c8c3713aa00e627b8e60803304dc40087ed043604d42ec8203042e084c2ea8039063e086415086af093a006427b95771cc2145428884b90206122445387310e7a02d40479760803312744a289e7001255dc0578a81097202ac243967f0f8e1cacc11939b09f613f42b18018826f04dc101987925c64dac61b94f30c72600a09ac5f50c7204d49b581f5300630da0fac135124204de971936b13ce0024bea838a826b17d4145828d0c5a080c18f821b0d5e20b43b187a90ce6177c6b3953d0852109c4f3894500122a0419d8337026e04d4136871f03ea1c8a2fac5f509ee325a2fac5f5040619ccc1187c929e519ce3d4831f186e60d44ea45f584064b8ca79421998aa174c339867f040617d410c89208beb19cc10185d30cfe17d44cb467384061abc33989e713aa265c10c88a3106a1ebcc0f46738012080c62a85f515ca0f6454080b3193207dca6b45f580124b942fa8a1c8487090c3c887328c2b0384b44421b992e315410193991066201c21584f71cc2281a101cb711702080c9cc98791059080e5b88b8104062074c1342038c1a174c5c086ad0c9610ac24e890b121e506c3f8953d097255dc1338103090e086c10187810e621454269d8791001086e5c0842b0c961fc4abb849d0972040c10d85d30d5a242c48785c30ce6134ca08963b1736531428ac4f7085614540c0851084372e0498888d50e561834438963b286a2e6a101c2030c2a086a2d2d73b2f1e07a215cc2b9136d0f666478339867200244f2433993ca1c343838c8d0e3a14dc1be88430cea0f6419c98e3186a1694331922933923b9c25a921c8b4b169486c46758e3a19d419c8c348ceb2cf4571865d0ce91c363838c8d0b3e166c2cb8a7d0e3a00244f0825b13ad1c1e64b86130e2e0df442189e5055a1b7419c84e7076a0c8c40b87130d0a0e5c38486d51d5619a4381d84923911bf625183d88df311fc32946d58daa5b9c05245c18b32170227cc71b09f11bce10a866889f31bcc5d3961314b230542cc84f90ee21be227ccc1509f24e44a0246f99226270a379d3bd181d1b8e27c859710e91b6e2798e83039e45a236ad7a72b351b2e2f38b868b0b55042c2849d18691b260fb968707921ff2351c57313c9038623480e08d3b16c42d684528cf35384c1980b10dbe0284239405380a60a0a011c0230cf1153e011854e8007008c00144538046114a305c0230c150676011819c849b008c1264571804615c20b1c02302c501660118058814b008c052430980460c2232cc0231191181601186f888df008c23744c5804613122dcc0231ad1169e01191e68a57008c84644eb804613aa280c023281d13c601192d28957008ca05430b80460c2a22dc023261910de01192be8843008c22d401b8046006a205c0231a150f9e011896287a7008c47443858046357a1b7c0231a650c5e01183e685b7008c21b4229804634720dbc023103d068e01193f28327008c9564089804633da039c023036d01c6011842080df008c672406d80462162035c02319c5014e0118ce080a3008c3944033804600ca027c0230111013638d804d076219a4331827f009e045440b8318809f4ef4027804d07621c4c33184950cd20fbcc24857f0b1616ea027c0232b06000a026c669064e541c026963f30660eb402a984903261914b7782db06b209dc18c969f0a62198a026c71301621b7c050804d0d9a11ca026c0230dbe0e8c27684a501420c9ca838f5f009a5e1422d8315062e048495f960f0bae153a026c02330925bbc1ad8359024209dc01983190452020403540258b7212aa011c02500de01b40ff802500460e1437188a500a6013402781b10abe138c2d98e89127100960129439004a008c1c286e3114a01bc036804d009e01c40398009036213c448f8d9b27f61812012c6c90d96231a011d9c3114a014c026804f326e1c6c271871306de102c01183d3004a0e5c798805300a222b445f88b7116222ac2288241234900960298051009a013c6cc85a70d4622b445f86591155008e20588a5326e014c02684e30e361c4c1b780250046013c0d18d99118d) (ReplayFast.packedGroup 6 0x19c9a481f90a161dd43bb87570e9a2174a01813d0a7e13d4358831d06ee5a2c90687a92f2a0cdc133925c80cf019c055924880cf0424020925b249e18ec067806702f6451c036804b2112404408d8175099e1524757815b1efe1d74bb987e906f502ae020810921ce18ec067848d029e237408981b7015646120a7c0cf002609741358263236249740a79184819f04248a3806d00964224020901102ea00dc023817d1efe493c0678c1124b505f60be924f019f05ec084914700da012c84480412022046c0ba8479090e11fc924925d248e105c0c2934903f2142c3ba875710ba500c29f80ce830b0424020863b2ea249620bec17b0212451c036804b211201048088175006e011c22787230c76439c08287572e7600240f2885d29c214fc01f417b8212451c02590890382496a082c0411c660a9c31d4041a49e439c92c804b21120414090964924aa05ecbd1852d248e142c336858b24b654d47bf98f51dee03dc26a804082b3101400941058a9e0414a52854e820b4adc87340cf80964224bca933d0d0d012e067925500963d5487340cf819e642a025c53f020a033c8a3924f0b7a041c2aa85732492012c23c8159202200dc0be818527c601a425787eb035d061606785bd0aee063c12c804f030a033c2de960d21cd0616067914702b240440be85bd0aaa49242b9924f0a7e06ec0c290e70c76078c08990c4830b11e408280cf228e0614a098775095e1f8c0d7c4772efa491c208985682b3033c2de85730aae38cc2074105819e133492d924f0b7a133c0824117901e15ba084c5af24b10416cde9248819f00f487340b9ab5a01fc98d400da41a09940069184816f029492c40ab84ca4832036c107249d00369068e3304be09a413691b123c64974158802f015500069278ef70206065c08a800124ba0a0420583d32492491c92a84b52e06496a000c7dd249e3bdc081806d04fa00048c280b724aa55ecad6908880033bdc927806d04fa003405c8000801b003492440b9869a52da006c749249e3bdc0cb90e7001a47240dd81d72eea3dfa006c4cd09a247547bf40018fba1d04081901108ea12342459255248e622c0c084b5000210cc2fc80b90ba60034150971f266e09848d840b788ea12342489249248e104c25a98b8815764b4afd82b10656051c1ad40a9830200dc2428784802b26d44dd89890caa0052045c207056e665203cc55705e5019613b806e80c700c408b405789fe0fca028c0511c26332c2e280651c3a124402b803712c234940ca8527081e017e368857e80af386410e8d95020e019470e80511c26092c6a480570b8e01e466d808b1c46017c692811b035e4d240fc850b0eea1ddc3bd87e30eae1e043f48e432dae385c29f806280bf017c6b6408b8496352410e8d950382388a03ccd6d00f20144709810b1c6e387a031c41729865e0426684af282662cc0338e292bf65e5403140799ada08746ca8e190496352468281bd00be349408d8079011a336c70f80651c3a38640288e130496352429084c32f02385c04585491c45017e032805f1c39022e2e385c5016d0196032821d1b2901e607e80511c26092c6a4804700ae17242e3872100f21d6426684d102b6385c29f94c280f317242e3948880cb15a40f9821880a3171c2e18051047e38742408213085e10c469284af0a16387c70c84b519b64a1c05240639bf2085c6d940518156018c70e80511a4a35b402fd75d1c3d014601d87e100be365405480631c3a1f5c3ab87e30496352402380570b92171c2e2811b0e3e022c42e853f00ca01a406780511a0a37740468cdb022601e46fc81b71c32123470b84d108a901e61258d4904ca097c03c8db31b923e34707406580be01946ca40cf84963524054885d0a7e011c02b806900a237740678e0f017635b2067c10f04963524a01811b02b20db46fc8dc905d6335ca408e2904ce36ca028cccb04d2097413582631bf237247148db32e9a081447097950ece0d0402880768153092c6a4804700ae06f40df8d6d1a0a383c05d8ddd020a01a412e826b04c63724714841d1b65018e10d805f815602a4285805f1c3a143c69281912bd635b202fc0ab0fb61cfc3f087d70076092c6a4804700ae17242e38e1900be03d408a810d022201a46ee8d0519b6018c13482632e7e02346e48df91b660a8438f842d0236349202fce19033202ac3eb87e30076092c6a4805f1c2e3784711405f8fc21f7c1258d49008e015c2e285c3091a033c12c806901fa04246828ddd24f2017c71440ab88fe3862054c7e10eaa1f643fc87d70076092c6a480470b92171c1458d250236377c38f8d6d051a336c04680ab015234148ea84cd09d23862146c28b0fc21d541258d491a4a377c01d8047271e0cc40048d6d00ae332c21c918f1a0a4c2c0cb8df9066636cc15f8ddd04d203ec034428b851604846b6428b85163874b248e1e8517388c3ec880d0496352402b85430ad5092e125803d1ad9092e10c823f9c3e16b4716421d9c3e16c4716421b8ad208660528e1e8427120410942178b92170c199821c832709fc0c942138b8e170c2878430830b041c0fc4065820e3862031c25d04c237741e98e2880af018c6ca81771a9205f4692811f030637e40c28e1d00ca05cc66585c70b8a170cb598057124e14fc28585271c2e1f94709406380ca018c2e385c31ada))))) (q (q (q (ReplayFast.packedGroup 6 0x3fc864977f020e043409f81df21d602e48218047015a47347ac951f076660cc85f835306960c6441b90b921ae096413f80e5049a08040bc90f9220e0464b1a84872c65041e086813f03be43ac05c853f208606ec16780e905d642fc082963d023205843af8791069e438c1a990b8820b15cc32640ff80ce01a40ef90eb01d6002205cd04303220d9c1b690d7017242fa075c3ff21c60d2c86b406980ce3734034806721c604241a590d721621014864810f05d603ac0148f5880d3019c87181090696435c1a990b906623ad48588d812a52410c0bb8047217e041487f84590226133487c806908f211fc87a90f10aa6041a034c26501fe00d4034894b0ffe02cc27441138402410c1b48265216203fc0bb804721f2044c23c847f21ea43c42a994c2820b410c85f836904ca0412089c24311ee0b3c9a790c8820b3ad4858904302ee011c01a90f9220a4bac08283508213019ca9492eb0b6e019cacd852721e23ad487c84cb096a299a083c19525bd0416242875d0eae21a426081071d89040634786990ac1033e3ab84c0816f1bc486b40ad83b600b4cc9963d239a15cc074864c814f1a4c27f8342811b12546e8406d8b0602b2033c7b7021a3ad47e9806703fe076c821808d015243fa033c7b71d6a019c0cb90d721c602dc053806c80cf1edc0cc90ff0316019c82140a7810609a412f826504da432485f90b9220e238405340b7820643e2036c1730f6e062c8218fd31d6a01b408d819921fe00d4667848521f1029e15e820930921c24501408d8266029c3db810d0376077c00490eb220a150c0fd833100da500c3ac874d2c8a43c43af87bd0eba011c0c090e3006e02dc04690d6816f0ffc8648193220e09b4b0198c0811b0d2420590b9220e55ec080811680db04cc05387b700da043404690eb016e410c1b3836d21ae42fc0cb80b9ab62336205bc133014e01b43db80ab821a076ccf940a98b664422046c7b703be033a036c0b70266029c3db8f37020a01b40549043011a044a054c1dd0171023603680b70e8e1d6c42e853f011a019c87f408d8266029c3db95a902124c6a036c133014e1edc0828f37016e435c03696e9208602a405587470eb6023442e90ff0a7e04262d985588157441479b80b725ba5dd2054c0a70266435c3db810500da5ba48218f37016e07fc0cc90ff011a1d1c092408d86d242fc07b8045016e00dc3ad962110ba2224055406d814e04cc86b817f0f6e438c79b808d01ee011405b8037022a432487c81fd00da042485f878305a6563c48c853f0e8e02a439a90ff08f2155487a41098266029c871806d21f205fc79b80f7008a02dc01b81250e8e1d0c39a8f6302124d1c23c9107208643fc87a85552679049679b8113aeea4b74882410982fe03dc02280b7006e1d6c39a8f6310ba11e4055c0ab220d041679b8105014e04cc87580b721c61edc0cb811303fe002419883492172042408bd6ef2191042607b82d50211044e05387b701ee0454ad790c906620d2416a90b90213098c1528010820b029c09990eb1e6e1edc86b8105022a1192082c133014e1edc86b83672086062c1b290bf02fe02dc0ff800907fe43248a8827108ea093c16798b1123200fc3a3853f0aee203c2b790fe816f041479b80f7016d04160dd8133014e033e3db810d027207fc98d818b21ae410c1b48367217e36ac87540b78376360409980a70f6e3cdc05b90ff220a072c96e90430172563c2aa82e121ae138c0588b78816f04cc0538f37011a01143db80b7037602a4025c04b208502a609980a70f6e60240c08037031602e40b491c921ae00bc87c90c904d26304054894f220e1cf4285850f21e2110cafd84af055e42e205bc53f0376055cac790428097012c79b40aba1ea14fc99e406d8f6e09a413190d7107e42e2033c5432209012e0e59104808312540db400dab5e07fa000c001001a01b48a3400d800200347bf80fd249d0036719800d0872439a006c0011dee040c9274001815602dc0339255009642240209011023605d4067800d022e0964000856b2dc620343a6814106620414b4b8e9c820b06ec08981048003045c12c800d016e033c08487fb00ce495402590890082404408d850b31164964092829b0eba02940cb925b249e04f47bf810d0002419c2b6413d80ce495402090110096422446d963132ca4922000ce332c560a9c92e800104d6004a092c04b0376044c0828e9c8227012c0899088822f0034067806724aa012c84480412022046c0ba8037008e1c8c3ab925905360294089d25b306e073408690e70bae48f2006c0cf00ce495402590890082404408d8175006e011c90684b72362003439185190eae48f492c829b014a60dc08682f52e82439a006d20d00ce49540259089008240440ba800d248e622c2b5880b101a1d5c3a6815d06ee5912067c067019e4952084c06724aa033c08940b780ce49540259089008240440ba80ab016e492423d81170ff6493c0339255016e492423d925b099e13ba05bc06724aa0104055810924b2622c2859781095e130c9278ef7090a02dc87381130e7e1fec09284e91efe13348ea411380ce49540259089008240440ba8116816f019c05b410980ce495402590890082404408d972b019f121492740ab80ce012ca9a4067809642240209011023605d471880510212451c036817b019e) (q (ReplayFast.packedGroup 6 0x1c740048a1914fa036ca58815f152a04e411d8df2816f0024b70941f016d046e0048a670e3a055a07fca5915c2609a07ac3f50e2500360cb800c81e3234434e889e81af148c07883e080cf13542678f8080b70024a7c81a7279617ea022c17f001216c40df81ff301204e40d1800d2392011491981f3001262642d885b3253212140c38f1123f209a40868fa310d61d0c882925729e249c416a8919039200f484c4045801216c42d981ff021a03d400691c9008a2364cae8067007a016a033c00923920034c048139034607fc07a810d0b6616c402288d932ba046c01e853f0246019c3789001244e3b948e5885d0eba1d247b784d505aa035a033d07920da3a7c7959093212a019c13482d501fd046e004956b00b6046c091c1cf039a3caa08dc1232002489c7b78ee5245a41e426a97750236150c96b829a82470024378405ba242405c845926d24263e149338fb523d200dc08d81cb0a8612141349484808b00242d885b3037e07fc08680f5301204e40d1800d23920714083812321ae4324033826916f216c487c85b321fe138cc29805b28de121409b80451d22504202dd0ff090a04dc022853f00ae5e0474890f1129e194c02d4123801216c42d981bf03fe0434c048139034647242f3814b02a6048c01681e703ea0fe41fe825305320be20fac5b10272138432283f90b520eb41e097bb046e0b1a0f3c64d0e01071600485b10b660434cae94f10446482407a80671d1a47749268f7b24a209a402286bc837f1c6c0bf41af899a11b41c84185a9a24ef48be417f8012472433441458b62000207fc48509aa4572033c18702fe40ca02dc50f1d290036004800c801749c40e58f84800b001402d818507da077c07f81dd306606ecbdb85af0b66019ca40800a81ff0a4c00283ad065e58fc210829300b606140ee83a7000a60cc00483f10d76044407f851b1b9503fe0c2805b03be0fb400298332f6e520400491ad133902bea9284e30c6e31ca033c19725ed016e1498005075a0cbcb1f84210d7604441498005075a1a3434a81ff0332016c2d8959708821a84c0486e1306605140628593005614e49b8844480b7001409c98332c7e016c11b97b680b70a4c00283ad0d761b84088832f2c7e124c05f82da800b061435d811103b200141fe86e108720a4cbaf860f1c9224540888067015e5eec9834005830a076435d80010b624e3408881ff033205cc3078e49122a6024c7a84af2dd20a4cbaf86e108720254150936d07c61c2ca40843d01fe11cc79180af0bc62fcc2e985e100b606bc00291f8835f3c747968f9f1f1e3d6c7b88f9706d2587202dc189300a06b2002c0fb035e00dc01d800516624084811805b203d06be07d84831f32403c3fd87b5035e2edc26884d5236d06be8dd8189233906b62838c8c83131bc45bc859d2a49061635d811105261b84acc94e129de025421c975f065e552459c81a50012267415986bb2b321b8421c811105265d7caa494e1012a53bc19781a50012267459c85b10f1d02be09c80ae8307372c8a14181a41641c40e58f6682fb26cc4dc89ad0dde26a20bdc121225d05de48a81a680330064625417583ea41ca0b4c4510b4643da0b2c4ab0cc9016602c85ba801f1b0c007416187860f9a0afd1090df639743d6839702be659c83595af0c39057e3d685dc82af055c37d83b50f5a0024cc04157895e057c0ab81f3309a44243d696e10d6a1bd20afd7d72211055e884916b02ae057c3d68009016612bcbd394b13012112c57a92830671057e3d684be82af12bc9f6916a813b055404e414f8dbe139a0a0c6ff06d504fe2799844827b1a6c275413780a63cda056c6b90159029e34580a6824b1a3409b40e78142039a08bc3d10811044e01889788217066411c410987ae288a083c05325b903fe0e2838881d7026c17340ad887e169c2f440938846137a03cd4df0a1101b61e985b480d307340e78f2680cf4c94a6f82f880a7019c0298d81054d014e033973b21c60b0405680ab01fe014c6d284031bd9014e03680672e76438c00480ad00d203fc03c94e12c0e024cbb9816502ce041c02981090d4203ac0444053ac0e1a5436791cd01d6014a084c06721c6002405680692e7602ac16080b100ee0cfc47641078162087ca8184ff086a155c0114079ae760024a7080b10126042cbb9811f03125c141a396b3014e01e420c836f0a564734124978481ff01a487540ad80d202b487540eb805a5e140a6826f07064ba2056c0ad00d207ac033973b21c60b040fd80eb070609cc17e40eb80ce042c049800921c65cec160806d01fe2dac1ae80eb219103fe34a86a10452041c2b340ad80d2019cb9d800929c25bb407f80ad00d903fe03481eb00ce5cec87182bb1c760cf407f4107882e091a07fc06d0abe02e62d99272815b5dfc8e6409f810e15d41b7406980ce024c08597731b020a9c0ef81e700d206b404f406980ce360415381df2162079c8218177008e5cec004983303765dcc1fb92db05ea4bf486491f3217e5e1487884c521f2097408c82ef00da1d74bd6406780ce01a40dd8009015a42c48718353069642e486b818301723fa4821806d080a4324087853f04ca0cc407f815f0a4a1d7a07fc369217e0ba498283b10da20c8c7c440b9815a42c403380690012438c1a590d7080243aa056c06900ce077c0048eb500da) (ReplayFast.packedGroup 6 0x1c74aa6820726b6323403b854513ee054c09d80da82a7069c7ec410b8e3a27dc0ab8c4280db16ec334806d0cc50426c28921a80ef32e402d871d00ee323c004899f13e65e9c64689b1063a0dd4084898f1cba0ed41499597139a5c6c1be842b0892487a084d7a7191a10ec21585ab139901de38e8109047e01dc143871d02121eb42c68c8d327e016c6218caf02161f14bc58bde821723f44fb4109801227da03bc0770012270203bc05b0e3a1eb4ca5993f0b1a27045628bf501663234609842b0e3a638cb388f0680b71c74a58858f00b6652cac180772cfa042c0c38c1f0caa1b040848ac517ea06a452a803f2cf6054c5a69555174906a69e087d08213042c38e805b2b060424566871d00b6560c08481a707f21c748774109821213dc085871d296259f402d9583030e307c36086d700ee652c2c7803f2cf6054c24d825b164257641c68ac1050a2fc20c3c18702161c74b3e810900ee016cac1994b079606a427b987710f2555c117803f04b62b6416895d8845f4eb450b41a9830e1c7411f805a830f042c38e94b12cfa01dc02d95830662163c0c380d3035200fcb3d8153047106a60698287278206a432a86c9151906a614398e0830f042c38e94b10212016cca583310b1e310c1e582870e3a52c4b3e858f0ba613dc0d48851314e230cc3b8c3b0f8e1e4c3ce88790e561e34c01862b093218c40c3822f275a2992117c71d2962163cb3d8153164e5b3c393418787960a1c18282dd26ca0aac154977527be5c9a085c71d2962163c62a871d00ee016cac1810b007e59ec0a9994b15fa59f40c380d31971061e60c8c1f06e62c820a9c71d02a60c4c334410b8e3a01dc02d958332960cc40858b8d159628741e492f303ee1f349e3866882171c7402d9583021201dc0858141828230642fb8a92828313dcc1180d3104229743b692c682171c74a58805b2b0604242c786b326b629ac5fd8c470c7a0a1c97988c310a21e4c61887c73226198c39583013392600c2f8862b3151042603b871d00b6560cca594b10b1e4d6c61a8c8d021230240698ae482132b8cb3e849d0db2034c60f86550d820a1459081871032294460286690cc659ec18985a681a74f0425940778e3a016cac1994b2962163c9ad807713ce30d44df8c8d13160f2cb3e942713c501de38e805b2b06652ca5886b326b61b740698985111e04244ce899307ee0c141239849021607f4087854f237207bc2a8855700ed042ec2483190b4e5a941178fb681bf1c7436e87272cea037c7e3972482131c7402d80d3130a560c35986dd2cfa198c31186210cd216e4305854f2cf6063c369846b25b5034e38e805b2b06652ca58858f01a6271c05e89d481a71c74a58858f00b6560c06989bd2f562732069c1bb0e3a05044fb859f2622208439593d310fe51cc46f967d183d02f62fe89fa80b702f4069871d0d664d6cb3e805b1346042c4ce83d513ee28044e189e50b8a1b04344405b8e3a1acca58858f26b64bbc02d8009017a034c103810b02120fec06d8fcd21da04ec646859f14f902f606980bd01b600241328263151d099638e935b29620f6409d82650d66163c977805b076a081c0fb8b8f04ce02cc57742679f86564474242658e3a52c42c78c4304c71c749ad83d904c3159411dcb8f016d02f638e94b12cfa163c35989a3017a273c334865506024f744d440bd93ee1c74b3e935b07b213dc24e823b130a0f5c2cf85810e5621fc05e423b8e3a59f4168849d26b60f6450086550e3a4a3440c89dd04b627b2069c71d26b6281c00480db192e04ec06983870e3a52c42c78c55197235e411d40d38e3a1acca5882070b1e4bbc9ad800900b604ec08583fb01a63f3212ec3d70c7d094e2ce859f0c01092e125838f18ea14cc642424b95220c3455242478d3a004a121c3b1000108fe19885da84772bf42a28c22847332cc5a68bdf0bb6555462142258a765df2111c55706bd087e10f948722dd087e0e681c720b10706839912d0382485210ed1cd26f1086e01e960d0a9d06e60dc935d2ac108661949785044a0d641398628842f002415c409d813a41dc83d854120e9070e78291ff080647020ded13b037a070a109c327315d0826a9481272b1604fa0fccd9903f1081e2c686d483f307a44c2411f823e07e2100c0b1052107e632396b283eb070474b41e78afe02920e2d16f2b223c520dfc0890ab9068e60e8c91189661fc27b982316a6207441099bf0f321db49e9988315e9061e1eb859f29d1038623480e130b6138c2af964d08a505fe178837f269901fe043807f0f4a013c1c28b0080c7018c019416f82be545a031c0632a61057e13e8680829715cc95b40ff829603fa0a9c71d0ae1052e1be83c31d0e065c01097cf0696052c7db83828297065c1be83c300425f3c1d994e105320d14b2582fa82370ef4000410b8dee66fc1dc40ff8c660f442e64021933a00841e689ba816f002406d80b715421aac37488630cbe219c5398a85254a03fc9d7816e81ff002405b8aa10cbe2a144318a7301b6299c07f810b023629f42b98452823723bc524410b8012011408598c514f903fe0048aa114ce193c06d86ab0b26644454d855b0dc902de06d8009016e163434e858f14fa299c09d80ff0a52115cc3340b781b60024bd38a7d027602dc0d38fd32b365b9c2db40b7801214dc08d97a7016e))) (q (ReplayFast.packedGroup 6 0xc664415580062bfa0a9c003185d05460018a68829f000c622414980062bc20a0c003143504ee0018592825f3a940fa8eb68237000c1dd410b9bde49b2061c0030b2615cc05240978006030c1608097068903d633480972995037e885869d2209015e00183c08073000cc17400f80062aec007857300721a74052858b109e02f400081f310ce0f049ca92a510ae015c06f89b1133a26d42cd859f275a26ac0b0898481bf213c438876b10ce4a949ca80df275a0f0c1eb92a3147e2ebc584886307ce2eb206fd2a31761015e55d81c5279226d40598bb0807326dc0018abb001e015c06f8573001202c4a818149028e2f7c4318b9324ae39b448d93c9077a049430b8b1300722efa06fc00f01be09445ef40df948a218c5c98a4127926444523405780062aec00785730ca2037c5ef886310ee1bac2cf8a41147a219cc8892a5148e1b049d695950786288414c98bb2fb605ec02b40df81be166c5ef40df9576003c2b984ff01be2ef436386c10caa56544ac8b1100722e9206fcbc11576003c2b989b7001202c4a5d84250ca21bac43787f12ac221dca81814932222aecbed82d1173a16dcaca80c12a122c22007c0030dfe003c06f81b10d2d037e1b8818c801f2f5400186c30dfe213c0078867254a1c144d881b1218d037630a93ab08d20372069c71b0001020e38d80bc80ff020c188807f0ccd03062bb845d32da076c2af40bd8006046a05bc71b337e03d205ac0030776000204ac09520d656a421b408b9e0a070c200815080ef239c8cf83c90a9501ce0ce94de80cf49940338f8309ae498a032ca730c2a2a6a02dc04f0c3e0592020c0b129c201ccc19403f8936201200cc1bd209a3cfc0e4912c8007000cc9b803f010e021404080410032000c38e87130cd258ec24a8cd1014a07fcb74961300ee553418c403f80061c7401f871300b61bcc0c2405b8cee000a01fc0b70d661c749778003008209d4238858d0b1e006436e871300b6022c33489850de653e405a89ed07ea00fc26c945d301e05c42f881f906a601944ee85a302d20b344f140b580821634001871d016a17fc05e40b7800601042c6871d0e2619a404580b707ea02d405ec7033092079a05bc00304ea1c7433483110c4a24fa045c0030e3a09d400c9613055a174203bc21706fa02744f640418082000a02dc0030e3a053a00cc0030032010620a870880330064004871d000616ac0a79937040e1c4c13a86130de653e4432837d007e02d42ff86690e0639e40c48eaa807f0ee41fa9425061e1e7a00cc71d000616ac0a799372f4e1eb4aa68c8f007e069c389827507861bcc1fa88650032016c5398c6b0b320104a87858480b700fc00c805b186a06b49dc8eb7104202cc3b98a1300822b7a02dc4f7007e016c61d8a8509f24aac1ee8ab680b713dc01f994f0b2a20843b993d30082299c27c885107ba2832020c1f703a642cc0aa98090b5e11c42e04019951e327463985a3151e00645fa8547175d006654781f709f2151ca6a8ab8800716ac001871d0001000ebd38003008201dc00c805b13ca02dc0a08c0680b7010400c805b2f4e14f4001807709ee02f44d189c307960c7c04589c2817b01dc02080030476036a00cc01913a201dcbd383d900060104130401980ee5e9c1ec80030082098402d801913f900e61f683e680330104bd380db07b20ed42158019103a506c95d899280335e9c03b982707b1000e020807700b65e9c0018c9700722e440048a9905be1d8c2d5936b304e0062045c11d0d05010638e87ad0b1a652c058807700b602f40698c8f0dee030444780df0cc619a41898311008202940fd808b19a227b42cb86a511e6442a020c311062616bc020849502c606540c7835d28fa4b6a06fc71d0182223cca58c8f01a602f43d6858d016201dc4ce849b0216153c06f89dd025e1a8c27b98d32bb2208433d93d3326a270a085c71d021602f2097c9ed052a1822060c71d01621bdc64780bd0f5a163402d803f01820294097808bacf6198c33485010622010c247855f26825c140ee80ab2dde0d74106808b05fd04be05e871d0f5a0304052810b83fa652c39340c18e3a02f43d68c8f007e59ec05886f701a615dc0b1849b021601dc0698c8f0e3a02f43d6803f2cf615dc0b1993f00b6163498985af0a7e652cc7186dd256e04bc7868fbb018204ec764859b08fe104c112412f8162107c2a9812f07ee449209dcf0922bd042e1d983f721dd034e50380d3191e308a069c71d327e315403b871d3296034c57e40bd80ee1c743d6858d2b06069cc9f994b00b602f4085813b32fe283c52b8a4f14a202cc5588924827701dc38e993f0f5a1634ac1994b017a042c36e83cb0282054cbb28157186a04ec52f415781a6609c509415390421cac9e9887f2ab105062cf94730f921612085c9850b3e161441093d328e6270a05ec71d0f5a1634ac1993f3296042c4c289c713aa02f44f3410b8e3a652c3d6858d00ee560cc9f805b0346042c5728ad3143a2b2c979882d15624e62085c0770e3a1eb42c69583327e1b740858bfb186a29ac14383c910a2230c3e38c310e5604eec89980309320fac270410b81a6050460440778e3a01dc085813b0f5a64fc2c68c8d2b06054c57989fb0282311a0a9c71d027601dcac1825d034e0fe4877413b8216016c4fb97a70b5623e2085c5ab0216) (q (ReplayFast.packedGroup 6 0x656a70819a831f5aaca77832f084102de04180b6830f1a74334409f83ae069a040c081013d0096012867882fb1c6c1654097b2ce025a0b8c297058904f6196813c81af140c12e40ad8376035a042c0850159029e34c80a682d7160c0d84169893a127c618406580ca06120a8c32706b1053e6b283571345052605d86ba82874c1c10286d108ce06fa069c16b01a501ae3bf806b276105062dc85770361039e0738aba816702cc0a040f18222146a032caa300f62a8c03280590cbe2a3a032ca8f09fe218c43b8a7300ca29640788a4914ce241ccdb412f8c9e0f1c3764125857a0d7203dc03f1309002e005908a80eb087c1ed405d81362c1201fc6ff00ba01ec0d8827900ea553c43392a500f6218c43b8c01007e630c5fb403fa75e606c01f4075991a21dc603405d824a197c4318059025e01d443c87252a9e213c02e8c5f07c6039203ac14300ea2f2cc628bb3275e606c1689475162901d6cdb96810c4e18c406e80751925050e62f8bc12d02189c3188074825f218c53e8a7301e21aa427b87f314cd049637f8c8d151e553c43392a50362044e5ef99b72d024edc659865b169a627463940ff84a203fc02c83d7191a553c43392a5330a4eb463980dd196503febf1865f10f26634646407b81fe044c03d82510606305207fc0ff034e1bfc884813b024a07dc1e58170824b069c05e8d8b21de0fec1c9820d2215044e646887704a2294207fc1a70dfe1a7403bc3f900ee43aa079c24b08a5039606a80e515f9035657780e501aa1a7405980f310c62b64bed80dd10122bdc4338655254a5a0455d40f38362197c4c640d58002068c55d80e515fa1b141e880b301e62aac32e947515de21e439292d92a9e2b8ca1a8af50b2e035402c40f387da2bbc93a85970b3601641f38ad881cf0f341e88aae81cb02cc068c71b326e0ab42c18014816702cc50c80d115750356a41880881a32bf43628aef0b3e2e4cbee40b38e3602f4041c025064501fe004801480a306c400ac0150319007638d8a06802b00541f28a06802b005400e871b2c2602da00ec01d326e007438d94d106c626741fa81430b9d0076503899d13860a2432e9685136d005604189930ca202cc0dd80bd1386068c028869d140e0f2cbf5840d003a39a443c80d100fe04744ee8e150e0a572480689a309c2526c27180e70952008c4b5924d1ef63bc400a800f0e8a117c20d924281a31a7491c40b39386261405989972f56263a059c98513864d2c7348879140e5eac20697e3275a27b44ed80dd13e901fe35f86950d0a270c50397eb0786068c028899307ee0fe4328840d1c2a27744d1981b2b9201fc271862912d6084400a800f02fa180cc6440af83fa02bc13098b101a502be0fd80b3015e1c4ccc986e10526092cacc83af0cde1a3418d8695065e049428f81f101a2372c07280e9006600840899217203a0dd419a89bb135e26c437189b481a3462c15e930281671c4c06a40af8e26035438980ff21dd027605882e080b327b402c809d0a9a06c204ecc9d17aa061c2868c0e80b3016454280af00df0d8c38d8323004a00040d199bf07e901660378cab013a0164635818710c6327204ecb4500de32ac5428187013a554a037c06f06c60c8c01283f480df0d8c1e1818704c6303c5ea832125f6327202cca8500b201bc13180af86e232aa04ecb93193901be02c826319562a140c386fd1876327418393b880b32a14607805919561c6c05b80bc80b30dc49608186809b0e5c000402586c60fc438d86cf00de01640c686cd0e360d8c1f783f10d9e01bc02c86df009a0994012809d201a16ec2a7951101a200041cb812f027652bc2cc814f0166052204ec09d130901361b183f10e361b3c03780590a9e544436691cf015e01341be80392f1218dc0ce404d86c60fc4367871b00de153ca8883ef0d9a01340008397076207e46cc809c815f4514334409d82d206540c781512aaa0502037c36307e20fbc38d80d10d9a1b3c34a958f0272602405794ff00de0e5c482866922fa045423892e71d120274c578b7881a719f433440af86c60fc436783ef0e3603443668139301201bca7f958f0cd20854381917d306611c404e86f10b8202ba037c06f0cd1034636780d30e3603441f7961315d22f5454294e1079e08b2068c6cf168a1b3c38d836307e2099c36f86cd01a62ba40798131254209ac12080d11eb909067448c6904822eea135d8fb26021992133c6df0d9e1b3438d836307e2034c5748265ac6e06d4432422d86fa08b490b40d1950a2d140688c6a81a71b34367826301a6013461d8bd5168a27b4aaa8ca681a70a8402b80d284c71c6c40b426180ae0002078c6e10dfa03c2070cf1f0179037606e80e084bb0caca9c425ba2d207347a3424b876e5382123c643058e068a11fc34b001908ee82381cb1e75038e83382f1269a186c07142398532538a117c48f2f3d08962e590e48007000c64a420d8006092a0bec00302f9081e001859083ef000c1f441b1800606c20fac003294d079e00192e883b7000c1a241d380064b3a0e2c0033021070e0018db4837b000c44c41ad80061ada0d4c0033175068e00183bc833b000c53a4195800628c20c7c003149506360018a048313000c6404187800632a20c2c003154105ee001899482e3000c52d416980062a720b2c00317d505860018b5882af) (ReplayFast.packedGroup 6 0x7e0dd801381be007c0328025002600dcc9b958f047500de0098025003e04e4022806529fe00dca94818b29ee47240178027025204ac79d90db0cd6073c01c90ef02da0d7401183f9072a1d9c2df40378026009411d80648027009400f8045054e04340558dcd08fa07fc0b98199006e019402e804b042a004a025c065208e017486d836907fa0bd486040378de60d8a012c045003e16cc34e871b004a0a9c0558dcd08fa012c2af8607089a14fc38d869d00ca014c7e990d721f2410c87f8eb5096205f401b8047039a040c06e82330c6a216a025c06500a61a42012c065004a1a7402540258d3a007c2d980452a52563ca7b8129004a02c4a81832500c10096a7b81290e3601fc01294ea80c31c6c03284e304a6083407f8cb88027440c00990471d76436c87e8fd90a86011c0ae8269019d017651a90ee808b4c5c6c2801f00ca35d40e681cf1a8202ac67c401f80ca007c37086df07f23d2a00fc045003e019405280f8808b007c03280450b5a03e2022c065003e366404e807f00ca007c6cc809d000a098200fc065003e54a4030401f854e007c02280a50f6e0052022c05d003e01fc04e805b326e0fe200fc05d000a020c229809d008a155402b801f0759020e032806188a63c642d692ea80bb019402e808300c20892041d51108a50186012807e80bb01742db805d0162019417092ea80bb1a740328f19013a0292022c68d05c100960028056803f191426e8238803701fc002c005008a00242a6801f0042006c012401f803e006c9ec401f811a01142a6801b000a00241be801f0156017401080e900c1017600d8005004b0df40cd808b242d007e06680450a9a0014004801b06fa066c02e81eb033e020c0b08021242e009400e839b023a631c43e801f02624d4c1809269057a116c11e82d881070234022854d00360014004837d31e201866e58061061e007a030c54f0aee15e4185861c80bb0234022854d000a002400d837d03360a4c0eb9599075e017401080e91b9656ac2d985af2469017604680450a9a0014004801b06fa066c90b813d0b6656ac6e54045803600141be819b011a0a4c370806500c20174022810d010602cc045c69d2425020e0cd837d00ca011415381cd207a24148ea8393284a648c28299330c320d8202ec293011a00140cd837d0036018403280ab0106071c02e90a481070a4c046800503360df400d806101564344b06845280c3019403080830116613c7b4408b839e071c79f4083807a656ca7b406182ea073c0e68f24808b07040e380ec8037006c002837d0336436c34e90d68037006c0f28060803700140e1801b008a0004012c54d000a268c00e80250cc2022a00dc0050386020c1fe808f0d3a0c3c0b8801a808b0014004837d0336011434e90db011f0194002837d03360234030821b1ee6072c83e4045800a002403283c306fa066c046808f1ede072c83c80450412435a047c00500120df40cd806121ad0236002819b06fa48cc34e9236811706344db81170602199a030c3970dc20a9c0a44041a37e49d416b8fa8803f0014004869d03360df4333801f3326022ca4f804126ee4dd403081d708a602342bc8dcb224d0106004804081170a4c10282f700830084909401f800a0df40cd8009004a04c434e829300820b1c00f93750efe1084bb9401fa972065401091c3003e4914b76404186fa066c161965b099604244e8402585260b2401280410756063cc7a808a80830a4c16497b70dc2199c30682110d3a006c113820500820a9c2df40418786001400483ed02c2281c08e98c710fa506c0c697c113f9006e14982c92f6e199c13d8005046e5eec02083ad00364ac4bb782f90b7e20a40b04041af6e199c13d8005046e5eec47f804107da07940b0939f1051010614982c90dc20a9c9cf85be804b0df4002c2930dc260cc1d893450486023c16497b729ba010400282a70262199c0388025026a1d9c17c400584860ec404794dd00821a74bdb822b000a0a4c9a298330dc2078c0cf80f3062e583c48a92b7020a05ac0c1408f84860ec4c1983150cc20c3c01280f32c1e023c95b8914804b0a4c1d89345004a0ff2002c3b10496001405ac8cd2392064448a40b38dc266fc0da405b8b1207ac03240438086016a005c00b02463e8c0e4909880d3080c034908703923df203fc07f034e046c000869d21c501160c5804480f715cca5d84db0a6a02c4365406580ca01ec52c40658106019203dc06500f60e1c05a407b837e02cc05b81f701b6061403d8a4c81b7061406d999083ef036c10b81bf016607dc9668185147e55b4433936b25c6291443b81f9149907de06d81f7042f0c841e294bf030907de0fb818517ca50d4433936b25c607e6522838b07860d8a0fbc0db03ee0614a1a886725c607e4c408a4c83f306144758877148907de0c28be531a22a6206dc1850d5229f40c286a70ce2036c5f295851515036e06d8671037e02cc9668a49151e0f7453340db81b606120dfc0650e360a841c380bc833b02142d3804f2e1a65d20cdc0390e360004041811a807300e491182170de20944a9240db8d56036a05ac71b016905862a68b5b03361bfc4ce8009064e05840dd86e11556194458a81b1007e5a5437599b916a9066e37f899d001205840dd86e105260654121983307621a740cf81e304320c5c0d88105007d)))) (q (q (ReplayFast.packedGroup 6 0x19aa00ec001004a5cec00880570346004c9fd845302d615441114011802605ac0238007002e549c000801121c63ab434e80a52e7659ec2bb81633255004600b8013000262bc19481fb03fa001ca93816b008e004487185af2b56077405582fb05fe3af432c40178012004a00ac00107ee47346ff401187ee0bb2003c6450c8600440038015002e00740fe8012803b000400e805703460e6414c8027053a005c00981fb00521e943334029a9fe013c333835d0c426652013cfb70631007600b90e3003a0454308401d8026005c0008009315e1a8434a869d030e05ac2d781fb1d7a198c668855c802f00440008017003a3ab4b9d81ed0025007600b80110002068c02b8399053a0a7c00e835d004e032404b91350cce03d42f2869d2919009e00080258f6e1a747e0401d802e068c14c86450c860004ad49841095a061c3db40178022001c3228643002b001414180472399004600080470022005414c839f07fa002410990e32122029200ac04700220fdc172818721c500461ca83f7051e068a003c0070d3a43aa003d0eb0c8a190c0008187000e198c0098dff04fe00240b581fb03fa16e405881931c96131c09d40018022011c34e801302d659ec00a801701ea19a406c96ef000200948e6801c804b19a4331827f000a545c069811503d9000602383f7072a000200ec53f24d646d490b801d1e06012412f97052e2a00d4081850b0d3e49ba00bc01500221a74023801700470fdc8e690ee802f004400b80a50026002412581a903ba15b40ef8327075a0d4c11f816b0d3a59ec053835f0da2005437081fd0a7e02c4011808d06323c8c13f85eb02fe00ea011c1870021005e00a8011002605ac34e80090b5e5784b8a80c3005a009c0f48055002e1b84002800106fe16941bc835301de043c86d81590049005e00880130b5e5c540f58015008e0fda00ac0110d3a66fc0098009316202f2008c0150322011c02e81b1014e00240088111002e03c49439773019603142b9807b020a092c014809901c607742ae93d90d1e082c8e680c700ce1e3c59a4017802a0644023805d0362029c0048011022201b42d980730c82129425184a7002e008c03c807b04965c142af806b045e64ca039c01500da16cc0c8804700ba06c4053800901620044088808f028e0204a7e836f00e602a4bed973b020a07740d481db21ba473428082b481530024058824b017e14acbc28249013b0fdc048d1cd21d5023e00a805d008e06c4004801102220644b8283bf0202092c141806a80bb005412280118022005600980150011004600980090022614c0c884cb099205ac0fe86410c8a129425380a700da08a401185b30da24d342af970506120dbc110820f00ba1ee2008c0130012004400ad0e3068e360402980b103d2047c2294011a1c602a4029819102d607f4008808d002a002419880b1008e0d4c1a3834b011e1b8412580a706be058418c827f0122077489085eb04b2021c368853f0376157c178807b1b7a120cb1e802f023206bc82185ed02b652143ae87491d6a5dd40818f9a812305ac36886bf00120d1c02381f3016204cc0f881db2e0a047c192864509b613942128391013a024407381b902a65654618409d8b4246ca047c1a307ee473403582a1095638ec7c292131dfa46cc8c3811f08ea03dc7f3926c802b0054004408d85c64544230930526024f640ed401180120d2c1a38353032205ac053804700a602c40dd8fab011a0804368801103465f7c0b0808f03b607743c198fb04aa095c2f58087006200b4222807b0299023e1ca99410f1d0046004833103760a8412581d1058e0fdc8e69941230e3e148f4878f01f60042046c6e1048d007e00f84e2811715cc30340838aee114a01dd10321fa3cec86d90f3221a03f401d863480d70fdc8e6801c80d315cc27f8c2c8007325c01f800280b3014c0f440518db6611200ad8b1040d003e0c689f700a2003c32f8058801f27dc00a8051000a047406a8069001e6484cdb998b00d62802034c06900a204744f28a01299201ae06e89dc80d30054002805101aa19444db89e507a21aa43724051808e281a010c0510546020c028807f011600f4197802100ca5624034402180a201fc041808b074a5aaccae81d700420014b9e402183f619bc004836300fe5aac08a814f12de0084035831105fe19646e5408b80fe5aaccae949929de6734381973d008e0024010814e80a3020c08a8051064e05bc9a24051811607ecb77808b01060d8c028808d0b660002046c08b03aa07ec08a95ab0abe0d6c0af90672f46029c0a2928a811702d40d34083822a175c0ec92e702ee020a044c19b2411020e0ec8065022a5ba42eb80bb03360602037c19123910186072815480bb09ec700405b9f6e1e94335404b824a62ba023c0d100dd01160d380128073482c8ff81cd20e100de5f28b1517822e9c0b28bb30d4e04ba012d11d222e2aea00ec05b003a16c4877401f833a0bc200ed271003e01940f8805b03e60d8c01281b1002a02bc6e580e902c20a54002801d094203540bd4025803e01940f8802500a60052012c05b003e01940f8810d000a40b40d4829f053203bcc2980b900b6007c03281f1021a07ec07780c1009e096426699930112157cad584630752071412684f101ae0d4c1a59781088e484c8458efd24ce497c0bc80470df1) (q (ReplayFast.packedGroup 5 0x188c2f540118002001c01e807f008a06c40ec81fb03fa075cad598af0346010c9ec91cd036214fc2af901d24de423c056850b0a1e49cc930813b097a24c2003c0470002001c34e801100ca086c0098074802b015c1be819b0071004e003801100021a74a7c8013017619a2009c00700221a74000821b125e0192008c0070d3a0004008804d0022001c0b5869d2cf602942bb816307ed0046003816b00221a74b3d80a50aee058c00480012eba4ca40f781270aa20d7cc38821c8023000400380a52eba026c34e800902d659ec2bb8011035604b402d8de5030d0046000975d064e016c6f28668800f0004003801102d6052c2db40118002001c0909589000e54a43bc8064800f001cad495b1002206dc2db401188a63f5c3334007800e001400880b1000224540de81d30026005c09f8019002a05ac00081e130f60ffc76d8083244100660038017027e000403280190136096c5828000803301440324017800e001400889150002074c058973b20d601f400a8065278a404a00ac00102d6067c0f785b70f62154424b401380020e743fa99672e7641ac59c82fb00fa004c3c781608027000403293c5003100461be819b00ae4822003c001034e0004317801100fe02c40b595050b6e15dc2bc8006802301fc00081a3012a6112003c00100fe12ac333852f000e3f5c1ad8da51a6e079c6754007895601fc05880010cce14bc2358fd70f4a017c1ae82312da100060008011008e005400b9833000e004c34e90e30f6e0274c99801b02d601642db81671fae07d46c083550065006e009869d002e0044c19804700ed004e0088013061e061c8844013802e00440039833008e007433440078022005cc198015008e0004009816b03f607f4003869d0b5e010ccdf806b0156059c00d930109565bbcbc280c1009600cc2f98ff50275006e0c38007802605ac0088017306602c4023800700025414029801b07ee07747c482f9337e16cc080855f32662db42f7401b8022005cc19804700a64f6404840158022006c02380113066008c009816b004a1a7406199bf27ee0052012c011004600bc009816b037660cc0588031008e001c00090e30f6e441404e95051b02014c18b99bf08de682c5eb80248047004c0089833008e00a434e99bf004500a60b5802b00a64414018802f020e300c0dd80b1006200ac0238001221216cc3028c83004b00fc0c44015963e005200ec0111f1200548e6809721b9004600881a300ae0c9c00381db003a000400981bb02d65f7c0ee81df03fa30340b08027004a022c864813705a600a413790be80530004a7f824f0f0500960fd81fd000216c42b6805b19a2) (ReplayFast.packedGroup 4 0xe7411a97bb273e0bdc482800a802f004400180010012075c9ba8161064e1a741ae8b390f1d004e0cb96610ccd0046000812103220534b2580110026000401e816b03fa041403d943b003d004e001801100020644b25995d064e04840a6803d0d3a005c322934506a605ac2c58013321265b4a84826b08b5005e0008121032205342c580010322592c270801383e60004099995d0022000c2a681b30ec64a94009816b29c2005c00c859b022500660c481b3321e202200bc1f300c232e40b481b30ec61db49b588730b0e19c4a45815680270004bae995d0006004401e816b0abe11340908191029a64242a681fd0a3a0d7c35f869d2c96538409981f30cd2004c14c82ff047a06cc3b4876310764dac00b93a931da195c641401799664ee4626401380060584c348040802300040c8964b0242053401e806f0272602402394ff034a4e3405184e100d21c04008869d260500460008191007a592c00580648007011c00380030b6616bc03640038002001c00181912c965e8c090803d008a06c4317962d035607640fe855f0e5e028c2708069045e193404395b1010a1a742c586590002001c01e809301c200da001c001000e00f403f80b100221a74022809f036206ec0ec81fb03fa157cad59503315e000c0d193d9239a042cb6290670462))) (q (ReplayFast.packedGroup 3 0x1b8400097f5046a59f49cf84ed0cc614c417f80710a724d540d64013801a000402b8020801b0024334400b80120044001800d064e016ca7f40098026635c00080030dc202842d981150022002c004824b033e075c2a68327122a009c1ae839d05fe050c0d8400b802e19840088001007a000c370806523926024002869d309200549c697cf2fea06f4a2a844301d6002a00bc00100061b8405086610b66004401e801700ca001439c869d28ca005200bc1150022000c00080090496067c0eb8327122a009c1ae8fb7073a0bfc10280628027004c0088001007a000c00b80650272001434e801501620c9c48a97f506ba) (q (ReplayFast.packedGroup 2 0x14001400d800200240ec8003305a0e5c13085b10111002e001800100120e5c0104009801a045400580090022000c0008047000a004c1938915004e0d7402d839d002a06840cf81d702d605040a182fe802b000c0008011001600140098915073a0024193805b06ba003408a8027016247240cc8003000a) (ReplayFast.packedGroup 1 0x3c00380030dc2000400481d9072e0e841d1982d008e002c002800d016224540a88121032205346e686670b7e1d9c1c08952800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38209 : (runProg 6 (evenMask 217) (s38209,get4 s38209 0) p38209).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z726 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4111 := (m.poolC true [14, 59] [2] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4357 := (m.poolC true [26, 59] [1] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [2] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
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
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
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
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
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
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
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
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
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
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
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
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h13 h30 h32 h46 h60 h64 h78 h91 h96 h104 h109 h111 h112 h118 h119 h120 h124
  have u13 := negOk (f:=f) (i:=13) (fun eq => h13 ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s38209 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3707,(R Z7124 u46 46),(R u1 Z4 1)⟩,⟨(R u1 Z814 1),(R (R (R Z4895 u60 60) u78 78) u124 124),(R Z7689 u30 30),(R u1 Z814 1)⟩,⟨(R u32 Z1612 32),(R (R Z5539 u60 60) u124 124),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2649,Z6506,Z2649,Z2649⟩⟩,⟨⟨(R u68 Z170 68),Z3886,(R Z7249 u30 30),(R u68 Z170 68)⟩,⟨(R u68 Z1016 68),Z5020,Z7810,(R u68 Z1016 68)⟩,⟨(R u4 Z1833 4),(R (R Z5750 u60 60) u124 124),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u57 Z2928 57),(R Z6725 u104 104),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z346 4),Z4295,(R (R Z7389 u13 13) u111 111),(R u4 Z346 4)⟩,⟨Z1182,(R Z5193 u91 91),Z1182,Z1182⟩,⟨(R u121 Z2117 121),Z6054,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z3232 u64 64),Z6854,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4743 u78 78) u109 109),(R Z7522 u30 30),(R u4 Z561 4)⟩,⟨(R (R Z1444 u91 91) u124 124),Z5381,(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R Z2316 u46 46),(R (R Z6280 u13 13) u46 46),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3489,Z7002,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3741,(R Z7146 u104 104),(R u65 Z23 65)⟩,⟨Z892,(R Z4922 u91 91),(R Z7712 u104 104),Z892⟩,⟨(R u65 Z1703 65),(R (R Z5584 u60 60) u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u120 Z2704 120),(R (R Z6554 u30 30) u46 46),(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨(R u65 Z218 65),(R (R (R Z4038 u60 60) u78 78) u124 124),(R Z7294 u13 13),(R u65 Z218 65)⟩,⟨Z1076,(R (R Z5054 u60 60) u124 124),Z1076,Z1076⟩,⟨(R u53 Z1891 53),(R Z5795 u109 109),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u121 Z2944 121),Z6762,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4398,(R Z7428 u104 104),(R u65 Z418 65)⟩,⟨(R u57 Z1248 57),(R (R Z5232 u60 60) u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2173,Z6114,Z2173,Z2173⟩,⟨Z3319,(R Z6901 u13 13),Z3319,Z3319⟩⟩,⟨⟨Z639,(R Z4794 u78 78),(R Z7587 u64 64),Z639⟩,⟨Z1485,(R Z5421 u91 91),Z1485,Z1485⟩,⟨Z2418,Z6330,Z2418,Z2418⟩,⟨Z3540,(R Z7030 u64 64),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3799,(R Z7179 u13 13),(R u68 (R u65 Z64 65) 68)⟩,⟨Z935,(R Z4955 u91 91),(R Z7743 u30 30),Z935⟩,⟨Z1755,(R Z5682 u109 109),Z1755,Z1755⟩,⟨(R u117 Z2749 117),(R Z6606 u104 104),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z270,(R (R Z4109 u60 60) u124 124),(R (R Z7331 u13 13) u64 64),Z270⟩,⟨Z1116,Z5104,Z1116,Z1116⟩,⟨Z1959,Z5862,Z1959,Z1959⟩,⟨(R u57 Z3010 57),Z6784,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z464,(R (R Z4578 u60 60) u124 124),(R (R Z7449 u30 30) u46 46),Z464⟩,⟨Z1316,(R Z5277 u109 109),Z1316,Z1316⟩,⟨Z2194,(R Z6172 u13 13),Z2194,Z2194⟩,⟨Z3376,(R Z6936 u30 30),Z3376,Z3376⟩⟩,⟨⟨Z712,(R (R Z4818 u78 78) u109 109),(R Z7633 u30 30),Z712⟩,⟨(R (R Z1552 u78 78) u96 96),(R (R (R Z5461 u60 60) u91 91) u124 124),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2507,Z6394,Z2507,Z2507⟩,⟨Z3591,(R Z7052 u64 64),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3861,Z7216,(R u4 Z154 4)⟩,⟨(R u4 Z980 4),Z4993,(R Z7775 u64 64),(R u4 Z980 4)⟩,⟨Z1799,Z5715,Z1799,Z1799⟩,⟨(R u120 Z2903 120),(R (R Z6670 u64 64) u104 104),(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨Z317,(R (R Z4178 u60 60) u124 124),(R (R Z7357 u13 13) u30 30),Z317⟩,⟨Z1155,(R Z5149 u109 109),Z1155,Z1155⟩,⟨(R (R (R Z2027 u104 104) u111 111) u119 119),Z5998,(R (R (R Z2027 u104 104) u111 111) u119 119),(R (R (R Z2027 u104 104) u111 111) u119 119)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6831,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z519,(R (R Z4697 u60 60) u124 124),(R Z7474 u104 104),Z519⟩,⟨Z1340,(R (R (R Z5324 u60 60) u91 91) u124 124),Z1340,Z1340⟩,⟨(R Z2238 u111 111),(R Z6234 u13 13),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3430,(R Z6976 u104 104),Z3430,Z3430⟩⟩,⟨⟨Z742,(R Z4859 u78 78),(R Z7650 u30 30),Z742⟩,⟨Z1568,(R (R Z5486 u91 91) u109 109),Z1568,Z1568⟩,⟨Z2600,(R Z6456 u30 30),Z2600,Z2600⟩,⟨Z3641,Z7077,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3719,(R Z7132 u30 30),(R u1 Z9 1)⟩,⟨(R u65 Z845 65),(R Z4903 u78 78),(R (R Z7693 u30 30) u46 46),(R u65 Z845 65)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),Z5550,(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨(R Z2662 u119 119),(R Z6522 u111 111),(R Z2662 u119 119),(R Z2662 u119 119)⟩⟩,⟨⟨(R u68 Z174 68),(R Z3986 u78 78),(R (R Z7256 u30 30) u64 64),(R u68 Z174 68)⟩,⟨(R u53 Z1038 53),Z5028,(R (R Z7822 u64 64) u104 104),(R u53 Z1038 53)⟩,⟨(R u4 Z1838 4),(R (R Z5758 u60 60) u124 124),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u121 Z2932 121),Z6734,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4304 u60 60) u124 124),(R (R (R Z7394 u13 13) u46 46) u64 64),(R u4 Z353 4)⟩,⟨(R Z1205 u56 56),(R Z5210 u91 91),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2131 u109 109),Z6066,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨Z3237,(R Z6868 u64 64),Z3237,Z3237⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4753 u78 78) u91 91),(R Z7542 u46 46),(R u68 Z574 68)⟩,⟨(R Z1469 u30 30),(R (R (R Z5394 u60 60) u109 109) u124 124),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2321 u13 13),(R (R Z6290 u13 13) u64 64),(R Z2321 u13 13),(R Z2321 u13 13)⟩,⟨Z3496,(R Z7008 u64 64),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3757,(R Z7151 u64 64),(R u65 Z29 65)⟩,⟨Z899,Z4928,(R (R Z7720 u104 104) u111 111),Z899⟩,⟨Z1724,Z5654,Z1724,Z1724⟩,⟨(R u53 Z2722 53),(R Z6561 u30 30),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z230,Z4052,(R Z7298 u13 13),Z230⟩,⟨(R Z1098 u30 30),Z5068,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u117 Z1909 117),(R (R Z5814 u60 60) u124 124),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u57 Z2952 57),(R Z6767 u13 13),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4412 u60 60) u124 124),(R Z7433 u64 64),(R u65 Z427 65)⟩,⟨(R u121 Z1270 121),Z5253,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2178,Z6134,Z2178,Z2178⟩,⟨Z3335,Z6912,Z3335,Z3335⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R (R Z4801 u78 78) u91 91),(R Z7592 u30 30),(R (R Z649 u78 78) u109 109)⟩,⟨Z1496,(R Z5429 u91 91),Z1496,Z1496⟩,⟨(R Z2425 u48 48),Z6342,(R Z2425 u48 48),(R Z2425 u48 48)⟩,⟨Z3563,(R (R Z7035 u64 64) u111 111),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3806,Z7189,(R u4 (R u1 Z91 1) 4)⟩,⟨Z944,(R (R (R Z4963 u60 60) u91 91) u124 124),(R (R Z7753 u30 30) u64 64),Z944⟩,⟨Z1763,(R (R Z5695 u60 60) u124 124),Z1763,Z1763⟩,⟨(R u53 Z2758 53),Z6622,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z279 u78 78),Z4113,(R (R Z7339 u13 13) u46 46),(R Z279 u78 78)⟩,⟨(R Z1126 u118 118),Z5113,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R (R Z1974 u104 104) u118 118),(R (R Z5872 u60 60) u124 124),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u57 Z3014 57),(R Z6792 u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z482,(R (R Z4609 u60 60) u124 124),(R Z7455 u104 104),Z482⟩,⟨Z1325,Z5284,Z1325,Z1325⟩,⟨Z2207,(R Z6193 u30 30),Z2207,Z2207⟩,⟨Z3386,Z6944,Z3386,Z3386⟩⟩,⟨⟨Z722,(R Z4839 u78 78),Z7638,Z722⟩,⟨(R u32 Z1556 32),(R (R Z5465 u91 91) u109 109),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6409 u30 30),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3596,(R Z7057 u13 13),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3874,(R Z7226 u64 64),(R u4 Z158 4)⟩,⟨(R u4 Z987 4),Z5000,(R (R Z7784 u104 104) u111 111),(R u4 Z987 4)⟩,⟨Z1808,Z5720,Z1808,Z1808⟩,⟨(R u120 (R (R (R Z2909 u104 104) u118 118) u119 119) 120),(R Z6686 u64 64),(R u120 (R (R (R Z2909 u104 104) u118 118) u119 119) 120),(R u120 (R (R (R Z2909 u104 104) u118 118) u119 119) 120)⟩⟩,⟨⟨Z327,Z4190,(R (R Z7364 u13 13) u104 104),Z327⟩,⟨Z1160,(R (R Z5162 u60 60) u124 124),Z1160,Z1160⟩,⟨(R Z2052 u48 48),(R Z6014 u46 46),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),(R Z6838 u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R Z540 u91 91),Z4708,(R (R Z7483 u46 46) u111 111),(R Z540 u91 91)⟩,⟨Z1349,(R (R Z5337 u60 60) u124 124),Z1349,Z1349⟩,⟨Z2242,(R Z6246 u13 13),Z2242,Z2242⟩,⟨Z3455,Z6983,Z3455,Z3455⟩⟩,⟨⟨(R Z753 u111 111),(R (R Z4868 u78 78) u109 109),(R Z7656 u46 46),(R Z753 u111 111)⟩,⟨Z1572,(R Z5502 u91 91),Z1572,Z1572⟩,⟨(R Z2607 u118 118),(R Z6470 u104 104),(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3647,(R Z7091 u46 46),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3729,(R (R Z7136 u30 30) u64 64),(R u1 Z13 1)⟩,⟨Z864,Z4910,Z7700,Z864⟩,⟨Z1659,Z5557,Z1659,Z1659⟩,⟨Z2670,(R Z6534 u30 30),Z2670,Z2670⟩⟩,⟨⟨(R u1 Z188 1),(R Z4004 u78 78),(R Z7275 u111 111),(R u1 Z188 1)⟩,⟨(R u117 Z1056 117),(R Z5034 u109 109),(R (R Z7834 u104 104) u111 111),(R u117 Z1056 117)⟩,⟨(R u68 Z1859 68),Z5778,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u121 Z2936 121),Z6740,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4314 u91 91),Z7399,(R u68 Z371 68)⟩,⟨(R u120 Z1215 120),(R (R Z5214 u91 91) u109 109),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨(R Z2157 u46 46),(R Z6086 u46 46),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R Z3260 u111 111),(R (R Z6878 u46 46) u111 111),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4763 u78 78),(R Z7574 u46 46),(R u68 Z583 68)⟩,⟨(R Z1473 u13 13),Z5407,(R Z1473 u13 13),(R Z1473 u13 13)⟩,⟨Z2391,Z6302,Z2391,Z2391⟩,⟨Z3505,(R Z7015 u64 64),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3780,(R (R Z7162 u64 64) u104 104),(R u65 Z33 65)⟩,⟨Z908,Z4935,(R Z7726 u64 64),Z908⟩,⟨Z1736,Z5662,Z1736,Z1736⟩,⟨(R u53 Z2728 53),(R (R Z6567 u30 30) u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z244,Z4080,(R (R Z7303 u13 13) u46 46),Z244⟩,⟨Z1103,(R (R Z5085 u60 60) u124 124),Z1103,Z1103⟩,⟨Z1928,(R Z5826 u109 109),Z1928,Z1928⟩,⟨(R u57 Z2956 57),(R (R Z6773 u13 13) u104 104),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z436,Z4517,Z7439,Z436⟩,⟨Z1288,Z5259,Z1288,Z1288⟩,⟨Z2182,(R Z6146 u104 104),Z2182,Z2182⟩,⟨Z3351,(R Z6916 u64 64),Z3351,Z3351⟩⟩,⟨⟨(R (R Z673 u13 13) u30 30),(R (R (R Z4805 u78 78) u91 91) u109 109),(R (R Z7596 u30 30) u64 64),(R (R Z673 u13 13) u30 30)⟩,⟨Z1531,(R Z5449 u91 91),Z1531,Z1531⟩,⟨(R u112 Z2496 112),Z6358,(R u112 Z2496 112),(R u112 Z2496 112)⟩,⟨Z3574,Z7042,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3830,(R Z7196 u104 104),(R u68 (R u65 Z117 65) 68)⟩,⟨Z966,Z4969,(R (R Z7759 u30 30) u46 46),Z966⟩,⟨Z1782,Z5701,Z1782,Z1782⟩,⟨(R u53 Z2762 53),(R Z6638 u46 46),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z301,Z4122,(R Z7344 u13 13),Z301⟩,⟨Z1134,Z5136,Z1134,Z1134⟩,⟨Z1984,Z5962,Z1984,Z1984⟩,⟨(R u121 Z3039 121),(R Z6808 u30 30),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R Z491 u78 78),(R Z4631 u109 109),Z7459,(R Z491 u78 78)⟩,⟨Z1330,(R Z5291 u109 109),Z1330,Z1330⟩,⟨Z2219,Z6206,Z2219,Z2219⟩,⟨Z3417,Z6960,Z3417,Z3417⟩⟩,⟨⟨(R Z726 u13 13),(R (R (R Z4846 u60 60) u78 78) u124 124),(R Z7642 u64 64),(R Z726 u13 13)⟩,⟨(R u32 Z1560 32),(R Z5475 u91 91),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6422,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3619,(R Z7063 u13 13),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3878,(R Z7238 u30 30),(R u68 Z162 68)⟩,⟨(R u68 Z1002 68),Z5007,(R (R Z7791 u46 46) u111 111),(R u68 Z1002 68)⟩,⟨Z1816,(R Z5726 u109 109),Z1816,Z1816⟩,⟨(R u57 Z2917 57),(R (R Z6698 u46 46) u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z332,(R (R Z4242 u60 60) u124 124),(R (R Z7373 u13 13) u46 46),Z332⟩,⟨Z1167,(R Z5170 u109 109),Z1167,Z1167⟩,⟨(R (R Z2056 u48 48) u56 56),(R Z6026 u64 64),(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,⟨Z3200,(R (R Z6844 u30 30) u46 46),Z3200,Z3200⟩⟩,⟨⟨(R Z545 u91 91),(R (R Z4724 u60 60) u124 124),Z7490,(R Z545 u91 91)⟩,⟨Z1367,Z5362,Z1367,Z1367⟩,⟨(R (R Z2268 u48 48) u60 60),(R (R Z6256 u13 13) u30 30),(R (R Z2268 u48 48) u60 60),(R (R Z2268 u48 48) u60 60)⟩,⟨Z3462,(R Z6989 u111 111),Z3462,Z3462⟩⟩,⟨⟨(R Z757 u111 111),(R Z4875 u78 78),(R Z7672 u64 64),(R Z757 u111 111)⟩,⟨Z1595,Z5521,Z1595,Z1595⟩,⟨(R Z2611 u118 118),(R Z6489 u64 64),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3675,(R Z7097 u30 30),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3735,(R Z7142 u111 111),(R u1 Z18 1)⟩,⟨Z882,(R (R Z4918 u60 60) u124 124),(R Z7706 u104 104),Z882⟩,⟨(R u65 Z1692 65),(R Z5565 u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u120 Z2693 120),(R (R Z6545 u30 30) u104 104),(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4026 u78 78),(R (R Z7287 u46 46) u111 111),(R u65 Z208 65)⟩,⟨(R u117 Z1064 117),Z5046,(R (R Z7843 u46 46) u111 111),(R u117 Z1064 117)⟩,⟨Z1871,Z5788,Z1871,Z1871⟩,⟨(R u121 Z2940 121),Z6752,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z387,(R (R (R Z4358 u60 60) u91 91) u124 124),Z7411,Z387⟩,⟨(R Z1229 u96 96),(R Z5221 u91 91),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2166,(R Z6100 u64 64),Z2166,Z2166⟩,⟨(R u112 Z3293 112),(R Z6895 u104 104),(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4769 u78 78) u91 91),Z7579,(R u68 Z590 68)⟩,⟨Z1478,(R (R Z5416 u60 60) u124 124),Z1478,Z1478⟩,⟨Z2414,Z6314,Z2414,Z2414⟩,⟨Z3531,(R Z7021 u64 64),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3787,(R (R Z7171 u64 64) u111 111),(R u4 (R u1 Z38 1) 4)⟩,⟨Z915,(R (R Z4949 u60 60) u124 124),(R (R Z7737 u30 30) u46 46),Z915⟩,⟨Z1746,(R Z5672 u109 109),Z1746,Z1746⟩,⟨(R u53 Z2735 53),(R Z6586 u46 46),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z251,(R Z4092 u109 109),(R (R Z7316 u13 13) u46 46),Z251⟩,⟨Z1108,(R (R Z5094 u91 91) u109 109),Z1108,Z1108⟩,⟨(R Z1945 u46 46),(R (R (R Z5836 u60 60) u109 109) u124 124),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u121 Z2980 121),(R Z6777 u13 13),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z453,(R (R Z4544 u60 60) u124 124),(R Z7444 u30 30),Z453⟩,⟨(R Z1311 u30 30),Z5267,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2186,(R Z6158 u111 111),Z2186,Z2186⟩,⟨Z3357,(R (R Z6929 u13 13) u111 111),Z3357,Z3357⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z4811 u78 78) u91 91),(R Z7617 u64 64),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z5454 u91 91),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u112 (R Z2503 u111 111) 112),Z6370,(R u112 (R Z2503 u111 111) 112),(R u112 (R Z2503 u111 111) 112)⟩,⟨Z3581,Z7048,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3839,(R Z7201 u64 64),(R u4 Z146 4)⟩,⟨Z970,(R (R Z4976 u60 60) u124 124),(R (R (R Z7765 u30 30) u46 46) u64 64),Z970⟩,⟨Z1790,Z5708,Z1790,Z1790⟩,⟨(R u53 Z2819 53),(R Z6654 u104 104),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z306,Z4154,(R (R Z7350 u13 13) u111 111),Z306⟩,⟨Z1150,(R (R Z5145 u60 60) u124 124),Z1150,Z1150⟩,⟨Z2003,Z5986,Z2003,Z2003⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z6823 u104 104),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z514,(R (R Z4681 u60 60) u124 124),(R Z7465 u111 111),Z514⟩,⟨Z1336,(R (R Z5310 u60 60) u124 124),Z1336,Z1336⟩,⟨Z2230,(R Z6222 u111 111),Z2230,Z2230⟩,⟨Z3424,(R Z6967 u46 46),Z3424,Z3424⟩⟩,⟨⟨Z734,(R Z4850 u78 78),(R (R Z7646 u30 30) u104 104),Z734⟩,⟨Z1564,(R Z5480 u91 91),Z1564,Z1564⟩,⟨Z2576,(R Z6446 u64 64),Z2576,Z2576⟩,⟨Z3633,(R (R Z7067 u13 13) u64 64),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3882,(R Z7244 u46 46),(R u68 Z166 68)⟩,⟨(R u68 Z1010 68),Z5012,(R Z7800 u111 111),(R u68 Z1010 68)⟩,⟨(R u4 Z1825 4),(R (R Z5740 u60 60) u124 124),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u57 Z2921 57),Z6718,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z339 4),Z4274,(R (R (R Z7384 u13 13) u46 46) u104 104),(R u4 Z339 4)⟩,⟨(R Z1178 u119 119),Z5186,(R Z1178 u119 119),(R Z1178 u119 119)⟩,⟨(R u57 Z2095 57),(R Z6040 u13 13),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3207,(R Z6850 u104 104),Z3207,Z3207⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4736 u78 78) u91 91),(R Z7508 u46 46),(R u4 Z554 4)⟩,⟨(R Z1418 u60 60),(R (R Z5370 u60 60) u124 124),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R u112 Z2275 112),(R Z6266 u13 13),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3471,(R Z6996 u30 30),Z3471,Z3471⟩⟩,⟨⟨(R Z780 u48 48),(R (R Z4881 u78 78) u109 109),(R (R Z7682 u46 46) u111 111),(R Z780 u48 48)⟩,⟨(R (R Z1602 u91 91) u96 96),Z5530,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2635,(R Z6493 u30 30),Z2635,Z2635⟩,⟨Z3690,(R Z7117 u64 64),Z3690,Z3690⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3710,(R Z7127 u64 64),(R u1 Z5 1)⟩,⟨(R u1 Z817 1),(R Z4897 u78 78),(R Z7690 u30 30),(R u1 Z817 1)⟩,⟨(R u32 Z1614 32),Z5540,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2659,(R Z6510 u104 104),Z2659,Z2659⟩⟩,⟨⟨(R u68 Z171 68),(R (R Z3963 u60 60) u124 124),(R (R Z7251 u30 30) u104 104),(R u68 Z171 68)⟩,⟨Z1023,(R Z5021 u109 109),(R (R Z7814 u46 46) u64 64),Z1023⟩,⟨(R u4 Z1834 4),(R (R Z5751 u60 60) u124 124),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u57 Z2929 57),(R Z6727 u46 46),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4301 u60 60) u124 124),(R (R Z7391 u13 13) u64 64),(R u4 Z347 4)⟩,⟨Z1183,Z5199,Z1183,Z1183⟩,⟨(R u121 Z2119 121),Z6058,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3233 u64 64),(R Z6855 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4746 u78 78),(R (R Z7528 u30 30) u111 111),(R u4 Z563 4)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R Z5382 u109 109),(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨(R (R Z2318 u13 13) u46 46),(R (R Z6282 u13 13) u111 111),(R (R Z2318 u13 13) u46 46),(R (R Z2318 u13 13) u46 46)⟩,⟨Z3491,(R Z7003 u104 104),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3750,Z7147,(R u65 Z24 65)⟩,⟨Z894,Z4923,Z7713,Z894⟩,⟨Z1706,(R (R Z5585 u60 60) u124 124),Z1706,Z1706⟩,⟨(R u120 Z2705 120),(R (R Z6557 u30 30) u111 111),(R u120 Z2705 120),(R u120 Z2705 120)⟩⟩,⟨⟨(R u65 Z219 65),(R (R (R Z4039 u60 60) u78 78) u124 124),(R Z7295 u13 13),(R u65 Z219 65)⟩,⟨Z1082,(R (R Z5055 u60 60) u124 124),Z1082,Z1082⟩,⟨(R u117 Z1900 117),(R (R Z5804 u60 60) u124 124),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u121 Z2945 121),(R Z6763 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4409 u60 60) u124 124),Z7429,(R u65 Z421 65)⟩,⟨(R u57 Z1253 57),Z5233,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2175,Z6126,Z2175,Z2175⟩,⟨Z3327,Z6904,Z3327,Z3327⟩⟩,⟨⟨(R Z646 u78 78),(R (R (R Z4796 u60 60) u78 78) u124 124),(R Z7588 u30 30),(R Z646 u78 78)⟩,⟨Z1487,(R Z5422 u91 91),Z1487,Z1487⟩,⟨Z2419,(R Z6334 u46 46),Z2419,Z2419⟩,⟨Z3545,(R (R Z7031 u46 46) u111 111),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3801,(R (R Z7184 u13 13) u46 46),(R u68 (R u65 Z65 65) 68)⟩,⟨Z938,(R Z4957 u91 91),(R (R Z7744 u30 30) u46 46),Z938⟩,⟨Z1760,(R (R (R Z5684 u60 60) u109 109) u124 124),Z1760,Z1760⟩,⟨(R u117 Z2750 117),Z6610,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R Z275 u78 78),(R (R Z4110 u60 60) u124 124),(R Z7332 u13 13),(R Z275 u78 78)⟩,⟨Z1119,Z5106,Z1119,Z1119⟩,⟨Z1968,(R (R Z5866 u60 60) u124 124),Z1968,Z1968⟩,⟨(R u57 Z3011 57),(R Z6787 u104 104),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z466,(R (R Z4579 u60 60) u124 124),(R (R Z7450 u30 30) u111 111),Z466⟩,⟨Z1317,Z5280,Z1317,Z1317⟩,⟨Z2196,Z6174,Z2196,Z2196⟩,⟨Z3382,(R Z6940 u104 104),Z3382,Z3382⟩⟩,⟨⟨Z713,(R (R (R Z4823 u60 60) u78 78) u124 124),Z7634,Z713⟩,⟨Z1553,(R Z5462 u91 91),Z1553,Z1553⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6398 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3593,(R Z7053 u13 13),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3866,(R Z7217 u30 30),(R u4 Z155 4)⟩,⟨(R u4 Z982 4),(R Z4994 u109 109),(R Z7776 u104 104),(R u4 Z982 4)⟩,⟨Z1802,Z5716,Z1802,Z1802⟩,⟨(R u120 (R (R (R Z2906 u104 104) u118 118) u119 119) 120),(R Z6674 u46 46),(R u120 (R (R (R Z2906 u104 104) u118 118) u119 119) 120),(R u120 (R (R (R Z2906 u104 104) u118 118) u119 119) 120)⟩⟩,⟨⟨Z321,Z4182,(R (R (R Z7358 u13 13) u30 30) u46 46),Z321⟩,⟨Z1156,(R (R Z5154 u60 60) u124 124),Z1156,Z1156⟩,⟨(R (R (R Z2028 u104 104) u111 111) u119 119),Z6002,(R (R (R Z2028 u104 104) u111 111) u119 119),(R (R (R Z2028 u104 104) u111 111) u119 119)⟩,⟨Z3158,Z6834,Z3158,Z3158⟩⟩,⟨⟨Z523,(R (R Z4698 u60 60) u124 124),(R (R Z7476 u104 104) u111 111),Z523⟩,⟨Z1343,(R Z5326 u91 91),Z1343,Z1343⟩,⟨Z2239,(R Z6236 u13 13),Z2239,Z2239⟩,⟨Z3451,(R Z6978 u46 46),Z3451,Z3451⟩⟩,⟨⟨Z743,(R Z4863 u78 78),(R (R Z7651 u30 30) u64 64),Z743⟩,⟨Z1569,(R (R Z5487 u91 91) u109 109),Z1569,Z1569⟩,⟨Z2601,Z6458,Z2601,Z2601⟩,⟨Z3642,(R Z7079 u111 111),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3725,(R (R Z7133 u30 30) u46 46),(R u1 Z10 1)⟩,⟨(R u65 Z849 65),Z4904,(R (R Z7694 u30 30) u111 111),(R u65 Z849 65)⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),(R Z5551 u109 109),(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨(R Z2665 u119 119),Z6526,(R Z2665 u119 119),(R Z2665 u119 119)⟩⟩,⟨⟨Z175,(R Z3987 u78 78),(R Z7261 u46 46),Z175⟩,⟨(R u53 Z1041 53),(R Z5030 u109 109),(R Z7824 u111 111),(R u53 Z1041 53)⟩,⟨(R u68 Z1848 68),(R Z5763 u109 109),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u121 Z2933 121),Z6737,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z361 68),Z4309,(R (R (R Z7396 u13 13) u64 64) u111 111),(R u68 Z361 68)⟩,⟨Z1209,(R Z5211 u91 91),Z1209,Z1209⟩,⟨Z2136,Z6070,Z2136,Z2136⟩,⟨Z3244,(R (R Z6871 u104 104) u111 111),Z3244,Z3244⟩⟩,⟨⟨(R u68 Z577 68),(R Z4758 u78 78),(R (R Z7565 u64 64) u111 111),(R u68 Z577 68)⟩,⟨(R (R Z1470 u13 13) u30 30),(R Z5395 u109 109),(R (R Z1470 u13 13) u30 30),(R (R Z1470 u13 13) u30 30)⟩,⟨(R u112 Z2385 112),(R (R Z6292 u13 13) u64 64),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3498,Z7009,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3763,(R Z7155 u111 111),(R u65 Z30 65)⟩,⟨Z901,(R Z4929 u109 109),(R (R Z7722 u64 64) u104 104),Z901⟩,⟨Z1729,Z5658,Z1729,Z1729⟩,⟨(R u53 Z2724 53),(R Z6562 u30 30),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z237,Z4056,(R Z7299 u13 13),Z237⟩,⟨(R Z1100 u30 30),(R (R Z5070 u60 60) u124 124),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u117 Z1913 117),(R (R Z5815 u60 60) u124 124),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u57 Z2953 57),(R Z6768 u13 13),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4501 u60 60) u124 124),(R Z7434 u30 30),(R u65 Z428 65)⟩,⟨(R u121 Z1271 121),(R (R Z5255 u60 60) u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2179,Z6138,Z2179,Z2179⟩,⟨Z3337,(R Z6913 u46 46),Z3337,Z3337⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R Z4802 u78 78) u91 91),(R (R Z7593 u30 30) u46 46),(R (R Z650 u78 78) u109 109)⟩,⟨Z1497,(R Z5430 u91 91),Z1497,Z1497⟩,⟨(R Z2426 u48 48),(R Z6346 u64 64),(R Z2426 u48 48),(R Z2426 u48 48)⟩,⟨Z3566,(R Z7036 u64 64),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3808,Z7190,(R u4 (R u1 Z92 1) 4)⟩,⟨Z950,(R Z4964 u91 91),(R (R Z7754 u30 30) u104 104),Z950⟩,⟨Z1764,Z5697,Z1764,Z1764⟩,⟨(R u53 Z2759 53),(R Z6626 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z280 u78 78),Z4117,(R (R Z7340 u13 13) u111 111),(R Z280 u78 78)⟩,⟨(R Z1127 u118 118),Z5114,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R (R Z1976 u104 104) u118 118),(R Z5914 u30 30),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u57 Z3015 57),(R Z6796 u30 30),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4610 u60 60) u124 124),Z7456,(R Z487 u78 78)⟩,⟨Z1326,(R Z5287 u109 109),Z1326,Z1326⟩,⟨Z2208,(R Z6194 u30 30),Z2208,Z2208⟩,⟨Z3412,(R Z6945 u64 64),Z3412,Z3412⟩⟩,⟨⟨Z723,(R Z4840 u78 78),(R Z7639 u46 46),Z723⟩,⟨(R u32 Z1557 32),(R (R (R Z5470 u60 60) u91 91) u124 124),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6410 u30 30),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3613,(R (R Z7058 u13 13) u30 30),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3875,(R Z7228 u30 30),(R u68 Z159 68)⟩,⟨(R u4 Z989 4),Z5001,(R (R Z7786 u64 64) u104 104),(R u4 Z989 4)⟩,⟨Z1813,(R (R Z5722 u60 60) u124 124),Z1813,Z1813⟩,⟨(R u120 (R (R Z2910 u104 104) u119 119) 120),(R (R Z6690 u46 46) u111 111),(R u120 (R (R Z2910 u104 104) u119 119) 120),(R u120 (R (R Z2910 u104 104) u119 119) 120)⟩⟩,⟨⟨Z328,(R Z4194 u91 91),(R (R Z7366 u13 13) u46 46),Z328⟩,⟨Z1161,Z5163,Z1161,Z1161⟩,⟨(R Z2053 u56 56),(R Z6016 u46 46),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),(R Z6839 u30 30),(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨Z541,(R (R Z4721 u60 60) u124 124),(R (R Z7485 u46 46) u64 64),Z541⟩,⟨Z1350,Z5339,Z1350,Z1350⟩,⟨(R Z2264 u48 48),(R Z6250 u13 13),(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3456,Z6985,Z3456,Z3456⟩⟩,⟨⟨(R Z754 u111 111),(R Z4870 u78 78),(R Z7657 u111 111),(R Z754 u111 111)⟩,⟨Z1573,(R (R (R Z5506 u60 60) u91 91) u124 124),Z1573,Z1573⟩,⟨(R Z2608 u118 118),(R Z6478 u46 46),(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3651,(R Z7094 u64 64),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3730,(R Z7139 u104 104),(R u1 Z14 1)⟩,⟨Z873,Z4911,(R Z7701 u46 46),Z873⟩,⟨(R u1 Z1663 1),(R Z5560 u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2690 u60 60),(R Z6537 u30 30),(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4008 u78 78),(R (R Z7279 u46 46) u104 104),(R u65 Z202 65)⟩,⟨(R u117 Z1058 117),(R Z5035 u109 109),(R Z7835 u104 104),(R u117 Z1058 117)⟩,⟨(R u68 Z1860 68),(R (R Z5780 u60 60) u124 124),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u121 Z2937 121),(R Z6742 u104 104),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4330 u91 91),(R Z7401 u30 30),(R u68 Z372 68)⟩,⟨(R u120 Z1218 120),(R Z5217 u91 91),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨(R Z2159 u46 46),(R Z6090 u111 111),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R (R Z3261 u111 111) u119 119),(R (R Z6880 u46 46) u64 64),(R (R Z3261 u111 111) u119 119),(R (R Z3261 u111 111) u119 119)⟩⟩,⟨⟨(R u68 Z586 68),(R (R (R Z4765 u60 60) u78 78) u124 124),Z7576,(R u68 Z586 68)⟩,⟨Z1474,(R (R Z5409 u60 60) u124 124),Z1474,Z1474⟩,⟨(R (R Z2399 u78 78) u109 109),Z6306,(R (R Z2399 u78 78) u109 109),(R (R Z2399 u78 78) u109 109)⟩,⟨Z3527,Z7017,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3782,(R Z7163 u46 46),(R u65 Z34 65)⟩,⟨Z911,Z4936,(R (R Z7727 u46 46) u111 111),Z911⟩,⟨Z1738,(R Z5664 u109 109),Z1738,Z1738⟩,⟨(R u53 Z2729 53),(R (R Z6568 u30 30) u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z248,Z4082,(R (R Z7304 u13 13) u111 111),Z248⟩,⟨Z1104,Z5087,Z1104,Z1104⟩,⟨Z1931,(R (R (R Z5829 u60 60) u109 109) u124 124),Z1931,Z1931⟩,⟨(R u121 Z2977 121),(R Z6774 u13 13),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z440,Z4520,(R Z7440 u46 46),Z440⟩,⟨Z1302,(R Z5260 u109 109),Z1302,Z1302⟩,⟨Z2183,Z6150,Z2183,Z2183⟩,⟨Z3352,(R Z6917 u13 13),Z3352,Z3352⟩⟩,⟨⟨(R (R (R Z675 u13 13) u30 30) u46 46),(R (R Z4807 u78 78) u91 91),(R Z7601 u46 46),(R (R (R Z675 u13 13) u30 30) u46 46)⟩,⟨Z1533,(R (R (R Z5451 u60 60) u91 91) u124 124),Z1533,Z1533⟩,⟨(R u112 Z2499 112),(R Z6361 u30 30),(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨Z3575,(R Z7043 u30 30),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3833,Z7197,(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z967 u91 91),Z4970,(R (R Z7760 u30 30) u111 111),(R Z967 u91 91)⟩,⟨Z1787,(R (R Z5705 u60 60) u124 124),Z1787,Z1787⟩,⟨(R u53 Z2763 53),(R Z6642 u111 111),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z302,(R Z4130 u91 91),(R (R Z7347 u13 13) u104 104),Z302⟩,⟨Z1135,Z5137,Z1135,Z1135⟩,⟨Z1985,(R Z5966 u13 13),Z1985,Z1985⟩,⟨(R (R Z3050 u91 91) u124 124),Z6809,(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨(R Z492 u78 78),(R (R (R Z4637 u60 60) u109 109) u124 124),(R Z7460 u64 64),(R Z492 u78 78)⟩,⟨Z1331,Z5302,Z1331,Z1331⟩,⟨Z2223,(R Z6210 u104 104),Z2223,Z2223⟩,⟨Z3418,(R Z6961 u30 30),Z3418,Z3418⟩⟩,⟨⟨(R Z728 u13 13),(R Z4847 u78 78),(R Z7643 u30 30),(R Z728 u13 13)⟩,⟨(R u32 Z1561 32),(R Z5476 u91 91),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨Z2560,(R Z6426 u104 104),Z2560,Z2560⟩,⟨Z3620,(R (R Z7064 u13 13) u46 46),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3879,Z7239,(R u68 Z163 68)⟩,⟨(R u68 Z1004 68),(R (R Z5009 u60 60) u124 124),(R (R Z7793 u46 46) u64 64),(R u68 Z1004 68)⟩,⟨Z1817,(R (R (R Z5729 u60 60) u109 109) u124 124),Z1817,Z1817⟩,⟨(R u57 Z2918 57),(R (R Z6706 u64 64) u111 111),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z333,Z4250,(R (R Z7376 u13 13) u64 64),Z333⟩,⟨Z1169,(R Z5171 u109 109),Z1169,Z1169⟩,⟨Z2083,Z6030,Z2083,Z2083⟩,⟨Z3203,(R (R Z6845 u30 30) u111 111),Z3203,Z3203⟩⟩,⟨⟨Z546,(R (R Z4725 u60 60) u124 124),Z7501,Z546⟩,⟨Z1394,Z5363,Z1394,Z1394⟩,⟨(R u112 Z2269 112),(R Z6258 u13 13),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3467,(R Z6991 u64 64),Z3467,Z3467⟩⟩,⟨⟨Z758,(R (R Z4877 u78 78) u109 109),(R (R Z7674 u46 46) u104 104),Z758⟩,⟨Z1599,Z5523,Z1599,Z1599⟩,⟨Z2613,(R Z6490 u64 64),Z2613,Z2613⟩,⟨Z3677,Z7107,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3737,Z7143,(R u65 Z20 65)⟩,⟨Z885,Z4919,(R Z7708 u46 46),Z885⟩,⟨(R u65 Z1694 65),(R (R Z5574 u60 60) u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2696,(R (R Z6546 u30 30) u104 104),Z2696,Z2696⟩⟩,⟨⟨(R u65 Z212 65),(R Z4028 u78 78),(R (R Z7289 u46 46) u64 64),(R u65 Z212 65)⟩,⟨(R u117 Z1065 117),(R (R Z5048 u60 60) u124 124),(R (R Z7847 u64 64) u111 111),(R u117 Z1065 117)⟩,⟨(R u53 Z1874 53),(R Z5790 u109 109),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u121 Z2941 121),(R Z6754 u30 30),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4359 u60 60) u91 91) u124 124),(R Z7413 u30 30),(R u1 Z389 1)⟩,⟨Z1235,Z5224,Z1235,Z1235⟩,⟨Z2167,Z6102,Z2167,Z2167⟩,⟨(R u120 (R u112 Z3298 112) 120),(R Z6897 u46 46),(R u120 (R u112 Z3298 112) 120),(R u120 (R u112 Z3298 112) 120)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4779 u78 78),Z7580,(R u68 Z592 68)⟩,⟨Z1479,Z5417,Z1479,Z1479⟩,⟨Z2415,Z6318,Z2415,Z2415⟩,⟨Z3534,(R (R Z7023 u46 46) u104 104),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3789,(R Z7173 u13 13),(R u4 (R u1 Z39 1) 4)⟩,⟨Z916,Z4951,(R (R Z7738 u30 30) u111 111),Z916⟩,⟨Z1749,(R (R Z5677 u60 60) u124 124),Z1749,Z1749⟩,⟨(R u53 Z2736 53),(R Z6588 u46 46),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z254,Z4097,(R Z7321 u13 13),Z254⟩,⟨Z1110,(R (R (R Z5099 u60 60) u91 91) u124 124),Z1110,Z1110⟩,⟨(R Z1949 u46 46),(R Z5837 u109 109),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u121 Z2981 121),(R (R Z6778 u13 13) u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z459,Z4554,(R Z7445 u30 30),Z459⟩,⟨(R Z1313 u30 30),(R Z5269 u109 109),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2187,Z6162,Z2187,Z2187⟩,⟨Z3359,(R (R Z6931 u13 13) u64 64),Z3359,Z3359⟩⟩,⟨⟨Z705,(R (R Z4812 u78 78) u91 91),(R (R Z7620 u104 104) u111 111),Z705⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5455 u91 91),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u112 (R (R Z2504 u104 104) u111 111) 112),(R Z6378 u104 104),(R u112 (R (R Z2504 u104 104) u111 111) 112),(R u112 (R (R Z2504 u104 104) u111 111) 112)⟩,⟨Z3585,(R Z7049 u46 46),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3840,Z7202,(R u4 Z147 4)⟩,⟨(R u4 Z973 4),Z4977,(R (R (R Z7767 u30 30) u64 64) u111 111),(R u4 Z973 4)⟩,⟨Z1793,(R Z5709 u109 109),Z1793,Z1793⟩,⟨(R u53 Z2820 53),(R (R Z6658 u46 46) u104 104),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z309,Z4166,(R (R Z7352 u13 13) u64 64),Z309⟩,⟨Z1151,Z5146,Z1151,Z1151⟩,⟨Z2016,(R Z5989 u30 30),Z2016,Z2016⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z6825 u46 46),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z515,(R (R Z4682 u60 60) u124 124),(R Z7467 u64 64),Z515⟩,⟨Z1337,(R (R Z5311 u60 60) u124 124),Z1337,Z1337⟩,⟨Z2235,(R Z6224 u111 111),Z2235,Z2235⟩,⟨Z3425,(R Z6968 u111 111),Z3425,Z3425⟩⟩,⟨⟨Z736,(R (R Z4851 u78 78) u109 109),(R Z7647 u30 30),Z736⟩,⟨Z1565,(R (R Z5482 u91 91) u109 109),Z1565,Z1565⟩,⟨Z2581,Z6450,Z2581,Z2581⟩,⟨Z3635,Z7071,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3883,(R Z7245 u111 111),(R u68 Z167 68)⟩,⟨(R u68 Z1012 68),(R Z5013 u109 109),(R Z7803 u104 104),(R u68 Z1012 68)⟩,⟨(R u4 Z1827 4),Z5742,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u57 Z2922 57),Z6719,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z340 4),Z4275,(R (R (R Z7385 u13 13) u104 104) u111 111),(R u4 Z340 4)⟩,⟨(R Z1179 u119 119),(R (R Z5190 u60 60) u124 124),(R Z1179 u119 119),(R Z1179 u119 119)⟩,⟨(R u57 Z2100 57),Z6042,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R Z3208 u118 118),Z6851,(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4737 u78 78),(R Z7512 u30 30),(R u4 Z555 4)⟩,⟨(R (R Z1441 u91 91) u96 96),Z5372,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u112 Z2279 112),(R (R Z6270 u13 13) u104 104),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3472,(R (R Z6997 u30 30) u46 46),Z3472,Z3472⟩⟩,⟨⟨(R u112 Z791 112),(R (R Z4882 u78 78) u109 109),(R (R Z7684 u46 46) u64 64),(R u112 Z791 112)⟩,⟨(R Z1603 u96 96),Z5531,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2639,(R Z6494 u30 30),Z2639,Z2639⟩,⟨Z3691,(R Z7118 u30 30),Z3691,Z3691⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3712,(R Z7128 u30 30),(R u1 Z7 1)⟩,⟨(R u65 Z840 65),(R (R (R Z4901 u60 60) u78 78) u124 124),(R (R Z7691 u30 30) u104 104),(R u65 Z840 65)⟩,⟨(R u32 Z1623 32),Z5542,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R Z2660 u119 119),Z6514,(R Z2660 u119 119),(R Z2660 u119 119)⟩⟩,⟨⟨(R u68 Z172 68),(R Z3976 u78 78),(R Z7252 u30 30),(R u68 Z172 68)⟩,⟨(R u53 Z1027 53),(R (R Z5026 u60 60) u124 124),(R (R Z7816 u64 64) u111 111),(R u53 Z1027 53)⟩,⟨(R u4 Z1836 4),Z5752,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u121 Z2930 121),(R Z6732 u13 13),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4302 u60 60) u124 124),(R (R (R Z7392 u13 13) u46 46) u111 111),(R u4 Z351 4)⟩,⟨(R u32 Z1184 32),(R (R Z5205 u60 60) u124 124),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u121 Z2123 121),(R Z6061 u30 30),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z3234 u64 64),(R Z6859 u46 46),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u4 Z564 4),(R (R (R Z4748 u60 60) u78 78) u124 124),(R (R Z7530 u30 30) u64 64),(R u4 Z564 4)⟩,⟨(R (R Z1446 u96 96) u124 124),(R (R Z5387 u60 60) u124 124),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R (R Z2319 u13 13) u46 46),(R (R Z6284 u13 13) u111 111),(R (R Z2319 u13 13) u46 46),(R (R Z2319 u13 13) u46 46)⟩,⟨Z3493,(R Z7005 u46 46),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3754,(R Z7148 u46 46),(R u65 Z25 65)⟩,⟨Z895,Z4925,(R Z7715 u111 111),Z895⟩,⟨Z1712,Z5586,Z1712,Z1712⟩,⟨(R Z2716 u124 124),(R (R Z6558 u30 30) u111 111),(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨Z225,(R (R (R Z4040 u60 60) u78 78) u124 124),(R Z7296 u13 13),Z225⟩,⟨Z1088,Z5056,Z1088,Z1088⟩,⟨(R u117 Z1903 117),Z5806,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2946,(R Z6764 u13 13),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4410 u60 60) u124 124),(R Z7430 u46 46),(R u65 Z422 65)⟩,⟨(R u57 Z1254 57),Z5234,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2176,(R Z6129 u30 30),Z2176,Z2176⟩,⟨Z3331,Z6906,Z3331,Z3331⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R Z4798 u78 78),(R Z7590 u30 30),(R (R Z647 u78 78) u109 109)⟩,⟨Z1490,(R (R Z5423 u91 91) u109 109),Z1490,Z1490⟩,⟨Z2420,(R Z6336 u46 46),Z2420,Z2420⟩,⟨Z3547,(R (R Z7033 u46 46) u64 64),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3803,(R (R Z7185 u13 13) u111 111),(R u4 (R u1 Z89 1) 4)⟩,⟨Z940,(R (R Z4958 u91 91) u109 109),(R (R Z7745 u30 30) u111 111),Z940⟩,⟨Z1761,(R Z5685 u109 109),Z1761,Z1761⟩,⟨(R u117 Z2751 117),(R Z6614 u46 46),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z276 u78 78),(R (R Z4111 u60 60) u124 124),(R (R Z7333 u13 13) u30 30),(R Z276 u78 78)⟩,⟨(R Z1124 u118 118),(R Z5107 u109 109),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R (R Z1971 u104 104) u118 118),(R (R Z5867 u60 60) u124 124),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u57 Z3012 57),(R Z6789 u46 46),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z469,Z4587,(R Z7451 u30 30),Z469⟩,⟨Z1319,(R (R Z5282 u60 60) u124 124),Z1319,Z1319⟩,⟨Z2198,Z6182,Z2198,Z2198⟩,⟨Z3384,Z6941,Z3384,Z3384⟩⟩,⟨⟨Z714,(R Z4824 u78 78),Z7635,Z714⟩,⟨(R u32 Z1554 32),(R Z5463 u91 91),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6402,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3594,(R Z7055 u13 13),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3868,Z7220,(R u4 Z156 4)⟩,⟨(R u4 Z984 4),Z4997,(R Z7779 u111 111),(R u4 Z984 4)⟩,⟨Z1803,(R Z5717 u109 109),Z1803,Z1803⟩,⟨(R u120 (R (R Z2907 u118 118) u119 119) 120),(R Z6678 u111 111),(R u120 (R (R Z2907 u118 118) u119 119) 120),(R u120 (R (R Z2907 u118 118) u119 119) 120)⟩⟩,⟨⟨Z322,Z4186,(R (R (R Z7359 u13 13) u30 30) u111 111),Z322⟩,⟨Z1157,Z5156,Z1157,Z1157⟩,⟨(R (R Z2029 u111 111) u119 119),(R Z6006 u104 104),(R (R Z2029 u111 111) u119 119),(R (R Z2029 u111 111) u119 119)⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z6835 u46 46),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z526,(R (R Z4699 u60 60) u124 124),(R (R Z7478 u64 64) u104 104),Z526⟩,⟨Z1346,Z5329,Z1346,Z1346⟩,⟨(R Z2240 u111 111),(R Z6238 u13 13),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3452,(R Z6981 u64 64),Z3452,Z3452⟩⟩,⟨⟨Z745,(R (R (R Z4865 u60 60) u78 78) u124 124),(R Z7654 u104 104),Z745⟩,⟨Z1570,(R (R (R Z5496 u60 60) u91 91) u124 124),Z1570,Z1570⟩,⟨Z2602,Z6462,Z2602,Z2602⟩,⟨Z3644,(R Z7085 u30 30),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3726,(R (R Z7134 u30 30) u111 111),(R u1 Z11 1)⟩,⟨(R u65 Z851 65),(R Z4906 u91 91),(R (R Z7696 u30 30) u64 64),(R u65 Z851 65)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z5553,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨Z2666,(R Z6530 u64 64),Z2666,Z2666⟩⟩,⟨⟨(R u1 Z176 1),(R Z3988 u78 78),(R Z7262 u111 111),(R u1 Z176 1)⟩,⟨(R u53 Z1043 53),(R Z5031 u109 109),(R (R Z7827 u46 46) u111 111),(R u53 Z1043 53)⟩,⟨(R u68 Z1853 68),(R (R (R Z5765 u60 60) u109 109) u124 124),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u121 Z2934 121),(R Z6738 u30 30),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z365 68),Z4310,(R (R Z7397 u13 13) u64 64),(R u68 Z365 68)⟩,⟨Z1211,(R Z5212 u91 91),Z1211,Z1211⟩,⟨Z2145,(R Z6078 u104 104),Z2145,Z2145⟩,⟨(R (R Z3258 u111 111) u119 119),(R (R Z6873 u64 64) u104 104),(R (R Z3258 u111 111) u119 119),(R (R Z3258 u111 111) u119 119)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4759 u78 78),Z7567,(R u68 Z580 68)⟩,⟨(R (R Z1471 u13 13) u30 30),(R Z5396 u109 109),(R (R Z1471 u13 13) u30 30),(R (R Z1471 u13 13) u30 30)⟩,⟨(R u112 Z2386 112),Z6294,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3501,(R Z7010 u104 104),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3775,(R Z7157 u64 64),(R u65 Z31 65)⟩,⟨Z903,Z4932,(R Z7723 u46 46),Z903⟩,⟨Z1734,(R (R Z5660 u60 60) u124 124),Z1734,Z1734⟩,⟨(R u53 Z2725 53),(R (R Z6565 u30 30) u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z242,(R Z4064 u91 91),(R (R Z7301 u13 13) u104 104),Z242⟩,⟨(R Z1101 u30 30),Z5071,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z1919 u109 109),Z5816,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u57 Z2954 57),(R (R Z6769 u13 13) u30 30),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4502 u60 60) u124 124),Z7435,(R u65 Z430 65)⟩,⟨(R u121 Z1279 121),Z5256,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2180,Z6140,Z2180,Z2180⟩,⟨Z3339,(R Z6914 u111 111),Z3339,Z3339⟩⟩,⟨⟨(R Z651 u109 109),(R (R Z4803 u78 78) u91 91),(R (R Z7594 u30 30) u111 111),(R Z651 u109 109)⟩,⟨Z1498,(R Z5443 u91 91),Z1498,Z1498⟩,⟨(R u112 Z2492 112),Z6350,(R u112 Z2492 112),(R u112 Z2492 112)⟩,⟨Z3568,Z7038,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3809,Z7191,(R u68 (R u65 Z115 65) 68)⟩,⟨Z956,(R Z4965 u91 91),(R (R (R Z7755 u30 30) u46 46) u104 104),Z956⟩,⟨Z1765,(R (R Z5699 u60 60) u124 124),Z1765,Z1765⟩,⟨(R u53 Z2760 53),(R Z6630 u104 104),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z281,Z4118,(R (R Z7342 u13 13) u64 64),Z281⟩,⟨(R Z1128 u118 118),(R Z5130 u109 109),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z1977,Z5923,Z1977,Z1977⟩,⟨(R u121 Z3036 121),Z6798,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R Z488 u78 78),(R (R Z4612 u60 60) u124 124),(R Z7457 u46 46),(R Z488 u78 78)⟩,⟨Z1328,(R (R (R Z5289 u60 60) u109 109) u124 124),Z1328,Z1328⟩,⟨Z2210,Z6198,Z2210,Z2210⟩,⟨Z3413,(R Z6956 u111 111),Z3413,Z3413⟩⟩,⟨⟨Z724,(R (R Z4841 u78 78) u109 109),(R Z7640 u111 111),Z724⟩,⟨(R u32 Z1558 32),(R Z5472 u91 91),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6414,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3614,(R Z7059 u13 13),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3876,(R Z7234 u46 46),(R u68 Z160 68)⟩,⟨(R u4 Z990 4),Z5002,(R Z7787 u46 46),(R u4 Z990 4)⟩,⟨Z1814,Z5723,Z1814,Z1814⟩,⟨(R u57 Z2914 57),(R (R Z6692 u46 46) u111 111),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z329,Z4198,(R (R Z7367 u13 13) u111 111),Z329⟩,⟨Z1163,Z5164,Z1163,Z1163⟩,⟨(R (R Z2054 u48 48) u56 56),(R Z6018 u111 111),(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,⟨(R (R Z3183 u30 30) u46 46),(R (R Z6842 u30 30) u104 104),(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4722 u60 60) u124 124),(R Z7486 u111 111),(R Z543 u91 91)⟩,⟨Z1358,(R Z5355 u109 109),Z1358,Z1358⟩,⟨(R Z2266 u60 60),(R (R Z6253 u13 13) u30 30),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3458,(R Z6986 u104 104),Z3458,Z3458⟩⟩,⟨⟨(R Z755 u111 111),(R (R (R Z4873 u60 60) u78 78) u124 124),(R Z7659 u64 64),(R Z755 u111 111)⟩,⟨Z1593,(R (R (R Z5507 u60 60) u91 91) u124 124),Z1593,Z1593⟩,⟨(R Z2609 u118 118),(R Z6480 u46 46),(R Z2609 u118 118),(R Z2609 u118 118)⟩,⟨Z3671,Z7095,Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3732,Z7140,(R u1 Z15 1)⟩,⟨Z877,(R Z4913 u109 109),(R Z7702 u111 111),Z877⟩,⟨Z1680,(R (R (R Z5563 u60 60) u109 109) u124 124),Z1680,Z1680⟩,⟨(R (R Z2691 u56 56) u60 60),(R Z6538 u30 30),(R (R Z2691 u56 56) u60 60),(R (R Z2691 u56 56) u60 60)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4012 u78 78),(R Z7283 u46 46),(R u65 Z206 65)⟩,⟨(R u117 Z1059 117),(R (R Z5044 u60 60) u124 124),(R (R (R Z7837 u46 46) u104 104) u111 111),(R u117 Z1059 117)⟩,⟨(R u68 Z1864 68),(R (R Z5786 u60 60) u124 124),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u121 Z2938 121),(R Z6744 u46 46),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4346 u91 91),(R Z7408 u111 111),(R u68 Z377 68)⟩,⟨(R u120 Z1221 120),(R (R (R Z5219 u60 60) u91 91) u124 124),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨(R Z2161 u46 46),Z6094,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R (R Z3263 u111 111) u119 119),(R (R Z6882 u64 64) u111 111),(R (R Z3263 u111 111) u119 119),(R (R Z3263 u111 111) u119 119)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4766 u78 78),(R Z7577 u64 64),(R u68 Z587 68)⟩,⟨Z1475,Z5411,Z1475,Z1475⟩,⟨Z2412,(R Z6309 u30 30),Z2412,Z2412⟩,⟨Z3528,(R Z7018 u46 46),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3783,(R (R Z7167 u46 46) u111 111),(R u4 (R u1 Z36 1) 4)⟩,⟨Z913,(R Z4937 u91 91),(R (R Z7729 u46 46) u64 64),Z913⟩,⟨Z1743,(R (R Z5669 u60 60) u124 124),Z1743,Z1743⟩,⟨(R u53 Z2731 53),Z6570,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z249,Z4084,(R Z7305 u13 13),Z249⟩,⟨Z1105,(R Z5091 u91 91),Z1105,Z1105⟩,⟨Z1937,(R Z5830 u109 109),Z1937,Z1937⟩,⟨(R u121 Z2978 121),(R (R Z6775 u13 13) u46 46),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z446,(R (R Z4541 u60 60) u124 124),(R Z7441 u111 111),Z446⟩,⟨Z1304,(R (R Z5265 u60 60) u124 124),Z1304,Z1304⟩,⟨Z2184,(R Z6154 u46 46),Z2184,Z2184⟩,⟨Z3353,(R Z6923 u13 13),Z3353,Z3353⟩⟩,⟨⟨(R (R (R Z676 u13 13) u30 30) u46 46),(R (R Z4808 u78 78) u91 91),(R Z7604 u64 64),(R (R (R Z676 u13 13) u30 30) u46 46)⟩,⟨Z1535,(R Z5452 u91 91),Z1535,Z1535⟩,⟨(R u112 (R (R Z2501 u104 104) u111 111) 112),(R Z6362 u30 30),(R u112 (R (R Z2501 u104 104) u111 111) 112),(R u112 (R (R Z2501 u104 104) u111 111) 112)⟩,⟨Z3577,Z7044,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3835,(R Z7198 u46 46),(R u4 Z144 4)⟩,⟨(R Z968 u91 91),(R Z4971 u109 109),(R (R Z7762 u30 30) u64 64),(R Z968 u91 91)⟩,⟨Z1788,(R (R Z5706 u60 60) u124 124),Z1788,Z1788⟩,⟨(R u53 Z2817 53),Z6646,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z303,Z4134,(R Z7348 u13 13),Z303⟩,⟨Z1137,Z5139,Z1137,Z1137⟩,⟨Z1986,Z5970,Z1986,Z1986⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6818,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z493,(R (R (R Z4638 u60 60) u109 109) u124 124),(R Z7462 u104 104),Z493⟩,⟨Z1334,(R (R Z5304 u60 60) u124 124),Z1334,Z1334⟩,⟨Z2224,Z6214,Z2224,Z2224⟩,⟨Z3420,Z6964,Z3420,Z3420⟩⟩,⟨⟨Z732,(R Z4848 u78 78),(R Z7644 u30 30),Z732⟩,⟨(R u32 Z1562 32),(R (R (R Z5478 u60 60) u91 91) u124 124),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2573,(R Z6434 u46 46),Z2573,Z2573⟩,⟨Z3625,(R (R Z7065 u13 13) u111 111),Z3625,Z3625⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3880,Z7241,(R u68 Z164 68)⟩,⟨(R u68 Z1006 68),Z5010,(R (R Z7795 u64 64) u111 111),(R u68 Z1006 68)⟩,⟨Z1818,(R Z5730 u109 109),Z1818,Z1818⟩,⟨(R u57 Z2919 57),(R Z6710 u64 64),(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨Z334,Z4252,(R (R Z7379 u13 13) u46 46),Z334⟩,⟨Z1172,(R (R Z5180 u60 60) u124 124),Z1172,Z1172⟩,⟨(R u57 Z2086 57),Z6034,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z3205 u118 118),(R Z6846 u30 30),(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4726 u60 60) u124 124),(R Z7502 u30 30),(R u4 Z548 4)⟩,⟨(R u32 Z1395 32),Z5364,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2270,(R Z6260 u13 13),Z2270,Z2270⟩,⟨Z3469,(R Z6992 u30 30),Z3469,Z3469⟩⟩,⟨⟨Z760,(R (R Z4878 u78 78) u109 109),(R (R Z7677 u64 64) u104 104),Z760⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z5524 u109 109),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2623,(R Z6491 u64 64),Z2623,Z2623⟩,⟨Z3684,(R Z7108 u30 30),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3738,(R Z7144 u64 64),(R u65 Z21 65)⟩,⟨Z888,Z4920,(R Z7709 u111 111),Z888⟩,⟨(R u65 Z1698 65),Z5576,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u120 Z2698 120),(R Z6549 u30 30),(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4031 u78 78),(R Z7290 u111 111),(R u65 Z213 65)⟩,⟨(R u117 Z1067 117),Z5049,(R (R (R Z7850 u46 46) u64 64) u111 111),(R u117 Z1067 117)⟩,⟨(R u53 Z1879 53),(R (R (R Z5793 u60 60) u109 109) u124 124),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u121 Z2942 121),(R Z6758 u104 104),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u1 Z402 1),(R (R (R Z4360 u60 60) u91 91) u124 124),(R Z7422 u64 64),(R u1 Z402 1)⟩,⟨(R u57 Z1239 57),Z5225,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2169,(R Z6106 u13 13),Z2169,Z2169⟩,⟨(R u120 (R u112 Z3304 112) 120),(R Z6898 u111 111),(R u120 (R u112 Z3304 112) 120),(R u120 (R u112 Z3304 112) 120)⟩⟩,⟨⟨Z595,(R (R (R Z4781 u60 60) u78 78) u124 124),(R Z7582 u104 104),Z595⟩,⟨Z1481,(R Z5419 u91 91),Z1481,Z1481⟩,⟨Z2416,Z6322,Z2416,Z2416⟩,⟨Z3538,(R (R Z7026 u64 64) u104 104),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3792,(R Z7177 u13 13),(R u68 (R u65 Z62 65) 68)⟩,⟨Z917,(R Z4952 u91 91),(R (R Z7740 u30 30) u64 64),Z917⟩,⟨Z1750,Z5678,Z1750,Z1750⟩,⟨(R u117 Z2747 117),Z6594,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z257,Z4103,(R (R Z7322 u13 13) u30 30),Z257⟩,⟨Z1113,(R Z5100 u91 91),Z1113,Z1113⟩,⟨Z1955,(R (R Z5860 u60 60) u124 124),Z1955,Z1955⟩,⟨(R u121 Z2982 121),Z6781,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z461,Z4571,(R (R Z7447 u30 30) u104 104),Z461⟩,⟨(R Z1314 u30 30),(R (R Z5274 u60 60) u124 124),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨Z2188,(R Z6166 u64 64),Z2188,Z2188⟩,⟨Z3373,Z6934,Z3373,Z3373⟩⟩,⟨⟨Z710,(R Z4814 u78 78),(R (R Z7629 u46 46) u64 64),Z710⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R Z5456 u91 91) u109 109),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u112 (R (R Z2505 u104 104) u111 111) 112),Z6382,(R u112 (R (R Z2505 u104 104) u111 111) 112),(R u112 (R (R Z2505 u104 104) u111 111) 112)⟩,⟨Z3586,(R Z7050 u111 111),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3841,(R Z7205 u30 30),(R u4 Z152 4)⟩,⟨(R u4 Z976 4),Z4978,(R (R Z7768 u30 30) u64 64),(R u4 Z976 4)⟩,⟨Z1796,Z5711,Z1796,Z1796⟩,⟨(R u53 Z2821 53),(R (R Z6662 u104 104) u111 111),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z315,Z4170,(R (R Z7353 u13 13) u30 30),Z315⟩,⟨Z1153,Z5147,Z1153,Z1153⟩,⟨(R (R (R Z2024 u104 104) u111 111) u119 119),(R Z5990 u30 30),(R (R (R Z2024 u104 104) u111 111) u119 119),(R (R (R Z2024 u104 104) u111 111) u119 119)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z6828 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z517,(R (R Z4683 u60 60) u124 124),(R Z7468 u104 104),Z517⟩,⟨Z1338,Z5312,Z1338,Z1338⟩,⟨(R Z2236 u111 111),Z6226,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3427,(R Z6970 u64 64),Z3427,Z3427⟩⟩,⟨⟨Z737,(R (R (R Z4856 u60 60) u78 78) u124 124),(R (R Z7648 u30 30) u46 46),Z737⟩,⟨Z1566,(R (R Z5483 u91 91) u109 109),Z1566,Z1566⟩,⟨Z2582,(R Z6453 u30 30),Z2582,Z2582⟩,⟨Z3637,(R Z7072 u30 30),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3884,(R Z7247 u64 64),(R u68 Z168 68)⟩,⟨(R u68 Z1013 68),(R (R Z5018 u60 60) u124 124),(R (R Z7805 u104 104) u111 111),(R u68 Z1013 68)⟩,⟨(R u4 Z1828 4),(R (R Z5744 u60 60) u124 124),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u57 Z2926 57),Z6720,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4282 u109 109),(R (R (R Z7387 u13 13) u64 64) u104 104),(R u4 Z341 4)⟩,⟨(R Z1180 u119 119),(R (R Z5191 u60 60) u124 124),(R Z1180 u119 119),(R Z1180 u119 119)⟩,⟨(R u57 Z2102 57),Z6046,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R Z3209 u118 118),(R Z6852 u46 46),(R Z3209 u118 118),(R Z3209 u118 118)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4740 u78 78),Z7514,(R u4 Z557 4)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R Z5374 u109 109),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨(R u112 Z2281 112),(R Z6274 u13 13),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3475,(R (R Z6998 u30 30) u111 111),Z3475,Z3475⟩⟩,⟨⟨(R u112 Z793 112),(R (R (R Z4891 u60 60) u78 78) u124 124),(R (R Z7686 u64 64) u111 111),(R u112 Z793 112)⟩,⟨(R (R Z1604 u91 91) u96 96),Z5532,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2647,Z6498,Z2647,Z2647⟩,⟨Z3692,Z7119,Z3692,Z3692⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3713,(R (R Z7131 u30 30) u104 104),(R u1 Z8 1)⟩,⟨(R u65 Z843 65),(R (R (R Z4902 u60 60) u78 78) u124 124),(R Z7692 u30 30),(R u65 Z843 65)⟩,⟨(R u32 (R Z1627 u30 30) 32),(R (R Z5548 u60 60) u124 124),(R u32 (R Z1627 u30 30) 32),(R u32 (R Z1627 u30 30) 32)⟩,⟨(R Z2661 u119 119),(R Z6518 u46 46),(R Z2661 u119 119),(R Z2661 u119 119)⟩⟩,⟨⟨(R u68 Z173 68),(R Z3982 u78 78),(R (R Z7254 u30 30) u111 111),(R u68 Z173 68)⟩,⟨(R u53 Z1032 53),Z5027,(R (R Z7819 u46 46) u104 104),(R u53 Z1032 53)⟩,⟨(R u4 Z1837 4),(R Z5753 u109 109),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u121 Z2931 121),Z6733,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4303 u60 60) u124 124),(R (R Z7393 u13 13) u46 46),(R u4 Z352 4)⟩,⟨(R u32 Z1193 32),Z5207,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u121 Z2125 121),(R Z6062 u30 30),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z3235 u64 64),(R Z6862 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4750 u78 78),(R Z7535 u46 46),(R u4 Z566 4)⟩,⟨Z1447,Z5389,Z1447,Z1447⟩,⟨(R (R Z2320 u13 13) u46 46),(R Z6286 u13 13),(R (R Z2320 u13 13) u46 46),(R (R Z2320 u13 13) u46 46)⟩,⟨Z3495,(R Z7006 u111 111),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3756,(R Z7149 u111 111),(R u65 Z28 65)⟩,⟨Z897,Z4926,(R (R Z7719 u46 46) u104 104),Z897⟩,⟨Z1718,Z5653,Z1718,Z1718⟩,⟨(R u53 Z2721 53),(R (R Z6560 u30 30) u111 111),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z228,(R Z4047 u78 78),(R (R Z7297 u13 13) u30 30),Z228⟩,⟨(R Z1097 u30 30),(R Z5058 u91 91),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u117 Z1907 117),(R (R Z5808 u60 60) u124 124),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u57 Z2951 57),(R Z6766 u13 13),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4411 u60 60) u124 124),(R Z7431 u111 111),(R u65 Z424 65)⟩,⟨(R u121 Z1268 121),Z5247,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2177,(R Z6130 u30 30),Z2177,Z2177⟩,⟨Z3333,(R Z6907 u30 30),Z3333,Z3333⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R (R Z4799 u78 78) u91 91),(R (R Z7591 u30 30) u104 104),(R (R Z648 u78 78) u109 109)⟩,⟨Z1495,(R (R (R Z5428 u60 60) u91 91) u124 124),Z1495,Z1495⟩,⟨Z2421,(R Z6338 u111 111),Z2421,Z2421⟩,⟨Z3550,(R Z7034 u111 111),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3805,(R (R Z7187 u13 13) u64 64),(R u4 (R u1 Z90 1) 4)⟩,⟨Z941,(R Z4961 u91 91),(R (R Z7747 u30 30) u64 64),Z941⟩,⟨Z1762,(R Z5686 u109 109),Z1762,Z1762⟩,⟨(R (R (R u117 Z2752 117) u118 118) u119 119),(R Z6618 u111 111),(R (R (R u117 Z2752 117) u118 118) u119 119),(R (R (R u117 Z2752 117) u118 118) u119 119)⟩⟩,⟨⟨Z277,(R (R Z4112 u60 60) u124 124),(R Z7334 u13 13),Z277⟩,⟨(R Z1125 u118 118),(R (R Z5112 u60 60) u124 124),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R (R Z1973 u104 104) u118 118),Z5868,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u57 Z3013 57),(R Z6790 u111 111),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z476,Z4604,(R (R Z7452 u30 30) u64 64),Z476⟩,⟨Z1320,Z5283,Z1320,Z1320⟩,⟨Z2202,Z6190,Z2202,Z2202⟩,⟨Z3385,(R Z6942 u46 46),Z3385,Z3385⟩⟩,⟨⟨Z715,(R Z4825 u78 78),(R Z7637 u104 104),Z715⟩,⟨(R u32 Z1555 32),(R Z5464 u91 91),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6406,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3595,(R Z7056 u13 13),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3873,(R Z7224 u111 111),(R u4 Z157 4)⟩,⟨(R u4 Z986 4),(R (R Z4999 u60 60) u124 124),(R (R Z7783 u46 46) u104 104),(R u4 Z986 4)⟩,⟨Z1805,Z5719,Z1805,Z1805⟩,⟨(R u120 (R (R (R Z2908 u104 104) u118 118) u119 119) 120),Z6682,(R u120 (R (R (R Z2908 u104 104) u118 118) u119 119) 120),(R u120 (R (R (R Z2908 u104 104) u118 118) u119 119) 120)⟩⟩,⟨⟨Z323,Z4188,(R (R (R Z7361 u13 13) u30 30) u64 64),Z323⟩,⟨Z1158,(R Z5157 u109 109),Z1158,Z1158⟩,⟨(R (R Z2051 u48 48) u56 56),Z6010,(R (R Z2051 u48 48) u56 56),(R (R Z2051 u48 48) u56 56)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z6836 u111 111),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z532,Z4706,(R Z7480 u111 111),Z532⟩,⟨Z1347,Z5331,Z1347,Z1347⟩,⟨(R Z2241 u111 111),(R Z6242 u13 13),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3454,(R Z6982 u30 30),Z3454,Z3454⟩⟩,⟨⟨Z748,(R Z4867 u78 78),Z7655,Z748⟩,⟨Z1571,(R (R (R Z5500 u60 60) u91 91) u124 124),Z1571,Z1571⟩,⟨Z2606,Z6466,Z2606,Z2606⟩,⟨Z3645,Z7087,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3727,(R Z7135 u30 30),(R u1 Z12 1)⟩,⟨Z859,Z4907,(R Z7699 u104 104),Z859⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R Z5556 u60 60) u124 124),(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨Z2669,(R Z6533 u30 30),Z2669,Z2669⟩⟩,⟨⟨(R u1 Z181 1),(R (R Z3992 u78 78) u91 91),(R Z7264 u64 64),(R u1 Z181 1)⟩,⟨(R u117 Z1053 117),(R (R (R Z5033 u60 60) u109 109) u124 124),(R (R Z7831 u64 64) u111 111),(R u117 Z1053 117)⟩,⟨(R u68 Z1854 68),(R (R Z5776 u60 60) u124 124),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u121 Z2935 121),Z6739,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z366 68),Z4311,Z7398,(R u68 Z366 68)⟩,⟨(R u120 Z1212 120),(R Z5213 u91 91),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2151,Z6082,Z2151,Z2151⟩,⟨(R Z3259 u119 119),(R Z6875 u111 111),(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4760 u78 78) u109 109),(R Z7568 u30 30),(R u68 Z581 68)⟩,⟨(R (R Z1472 u13 13) u30 30),(R (R Z5405 u60 60) u124 124),(R (R Z1472 u13 13) u30 30),(R (R Z1472 u13 13) u30 30)⟩,⟨(R u112 Z2388 112),Z6298,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3503,(R Z7013 u111 111),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3778,(R (R Z7160 u104 104) u111 111),(R u65 Z32 65)⟩,⟨Z905,(R (R Z4934 u60 60) u124 124),(R Z7724 u111 111),Z905⟩,⟨Z1735,Z5661,Z1735,Z1735⟩,⟨(R u53 Z2726 53),(R (R Z6566 u30 30) u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z243,Z4076,(R Z7302 u13 13),Z243⟩,⟨(R Z1102 u30 30),Z5072,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1924,(R (R (R Z5825 u60 60) u109 109) u124 124),Z1924,Z1924⟩,⟨(R u57 Z2955 57),(R Z6770 u13 13),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4503 u60 60) u124 124),(R Z7438 u104 104),(R u65 Z431 65)⟩,⟨(R u121 Z1280 121),Z5258,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2181,Z6142,Z2181,Z2181⟩,⟨Z3341,Z6915,Z3341,Z3341⟩⟩,⟨⟨Z663,(R (R Z4804 u78 78) u91 91),(R Z7595 u30 30),Z663⟩,⟨Z1499,(R (R Z5446 u91 91) u109 109),Z1499,Z1499⟩,⟨(R u112 Z2493 112),Z6354,(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨Z3570,Z7040,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3823,(R Z7192 u30 30),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z964 u91 91),Z4967,(R (R (R Z7758 u30 30) u64 64) u104 104),(R Z964 u91 91)⟩,⟨Z1770,Z5700,Z1770,Z1770⟩,⟨(R u53 Z2761 53),Z6634,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z290,Z4119,(R (R Z7343 u13 13) u30 30),Z290⟩,⟨Z1129,(R (R Z5135 u60 60) u124 124),Z1129,Z1129⟩,⟨Z1982,Z5958,Z1982,Z1982⟩,⟨(R u121 Z3037 121),(R Z6803 u111 111),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z490,Z4620,(R Z7458 u111 111),Z490⟩,⟨Z1329,(R Z5290 u109 109),Z1329,Z1329⟩,⟨Z2217,Z6202,Z2217,Z2217⟩,⟨Z3415,(R Z6958 u64 64),Z3415,Z3415⟩⟩,⟨⟨Z725,(R Z4844 u78 78),Z7641,Z725⟩,⟨(R u32 Z1559 32),(R (R Z5473 u91 91) u109 109),(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6418,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3615,(R (R Z7062 u13 13) u104 104),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3877,(R Z7237 u64 64),(R u68 Z161 68)⟩,⟨(R u68 Z999 68),Z5003,(R Z7790 u64 64),(R u68 Z999 68)⟩,⟨Z1815,Z5724,Z1815,Z1815⟩,⟨(R u57 Z2916 57),(R Z6694 u46 46),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z330,Z4230,(R (R Z7369 u13 13) u64 64),Z330⟩,⟨Z1166,(R (R (R Z5169 u60 60) u109 109) u124 124),Z1166,Z1166⟩,⟨(R (R Z2055 u48 48) u56 56),Z6022,(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨(R (R (R Z3184 u30 30) u46 46) u64 64),(R Z6843 u30 30),(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R (R Z3184 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R Z544 u91 91),(R (R Z4723 u60 60) u124 124),(R (R Z7487 u64 64) u111 111),(R Z544 u91 91)⟩,⟨Z1363,(R (R Z5360 u60 60) u124 124),Z1363,Z1363⟩,⟨(R (R Z2267 u48 48) u60 60),(R (R Z6254 u13 13) u30 30),(R (R Z2267 u48 48) u60 60),(R (R Z2267 u48 48) u60 60)⟩,⟨Z3460,(R Z6988 u46 46),Z3460,Z3460⟩⟩,⟨⟨(R Z756 u111 111),(R Z4874 u78 78),(R Z7666 u64 64),(R Z756 u111 111)⟩,⟨Z1594,(R Z5508 u91 91),Z1594,Z1594⟩,⟨Z2610,Z6486,Z2610,Z2610⟩,⟨Z3674,Z7096,Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3733,(R Z7141 u46 46),(R u1 Z17 1)⟩,⟨Z879,Z4916,(R Z7704 u64 64),Z879⟩,⟨(R u65 Z1689 65),(R Z5564 u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2692 u56 56) u60 60),(R Z6541 u30 30),(R (R Z2692 u56 56) u60 60),(R (R Z2692 u56 56) u60 60)⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z4018 u78 78) u109 109),(R Z7284 u111 111),(R u65 Z207 65)⟩,⟨(R u117 Z1062 117),Z5045,(R (R (R Z7841 u64 64) u104 104) u111 111),(R u117 Z1062 117)⟩,⟨(R Z1865 u104 104),(R (R Z5787 u60 60) u124 124),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u121 Z2939 121),(R Z6748 u13 13),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z384 u104 104),(R (R (R Z4357 u60 60) u91 91) u124 124),(R Z7410 u64 64),(R Z384 u104 104)⟩,⟨(R u120 Z1224 120),(R Z5220 u91 91),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2164,(R Z6098 u64 64),Z2164,Z2164⟩,⟨(R u120 Z3292 120),Z6890,(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4767 u78 78),(R Z7578 u30 30),(R u68 Z589 68)⟩,⟨Z1476,(R (R Z5415 u60 60) u124 124),Z1476,Z1476⟩,⟨Z2413,(R Z6310 u30 30),Z2413,Z2413⟩,⟨Z3530,(R Z7019 u111 111),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3786,(R (R Z7169 u46 46) u64 64),(R u4 (R u1 Z37 1) 4)⟩,⟨Z914,(R Z4944 u109 109),(R (R Z7731 u64 64) u111 111),Z914⟩,⟨Z1744,Z5671,Z1744,Z1744⟩,⟨(R u53 Z2732 53),(R Z6578 u104 104),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z250,Z4088,(R (R Z7306 u13 13) u64 64),Z250⟩,⟨Z1107,(R Z5093 u91 91),Z1107,Z1107⟩,⟨Z1940,(R (R (R Z5835 u60 60) u109 109) u124 124),Z1940,Z1940⟩,⟨(R u121 Z2979 121),(R (R Z6776 u13 13) u111 111),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z452,(R (R Z4542 u60 60) u124 124),(R Z7443 u64 64),Z452⟩,⟨(R Z1310 u30 30),Z5266,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2185,(R Z6156 u46 46),Z2185,Z2185⟩,⟨Z3355,(R (R Z6928 u13 13) u46 46),Z3355,Z3355⟩⟩,⟨⟨(R (R (R Z677 u13 13) u30 30) u46 46),(R (R (R (R Z4810 u60 60) u78 78) u91 91) u124 124),(R Z7615 u111 111),(R (R (R Z677 u13 13) u30 30) u46 46)⟩,⟨Z1544,(R Z5453 u91 91),Z1544,Z1544⟩,⟨(R u112 (R (R Z2502 u104 104) u111 111) 112),Z6366,(R u112 (R (R Z2502 u104 104) u111 111) 112),(R u112 (R (R Z2502 u104 104) u111 111) 112)⟩,⟨Z3579,(R Z7047 u104 104),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3837,Z7200,(R u4 Z145 4)⟩,⟨(R Z969 u91 91),Z4973,(R (R (R Z7763 u30 30) u46 46) u111 111),(R Z969 u91 91)⟩,⟨Z1789,Z5707,Z1789,Z1789⟩,⟨(R u53 Z2818 53),(R Z6650 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z304,Z4150,(R (R Z7349 u13 13) u46 46),Z304⟩,⟨Z1146,Z5143,Z1146,Z1146⟩,⟨Z1995,Z5974,Z1995,Z1995⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6819 u30 30),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z512,(R Z4643 u109 109),Z7463,Z512⟩,⟨Z1335,Z5305,Z1335,Z1335⟩,⟨Z2225,(R Z6218 u46 46),Z2225,Z2225⟩,⟨Z3422,Z6966,Z3422,Z3422⟩⟩,⟨⟨Z733,(R Z4849 u78 78),(R Z7645 u30 30),Z733⟩,⟨(R u32 Z1563 32),(R Z5479 u91 91),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2575,Z6442,Z2575,Z2575⟩,⟨Z3632,(R Z7066 u13 13),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3881,Z7243,(R u68 Z165 68)⟩,⟨(R u68 Z1008 68),Z5011,(R Z7797 u104 104),(R u68 Z1008 68)⟩,⟨(R u4 Z1822 4),(R Z5731 u109 109),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u57 Z2920 57),Z6716,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4254 u91 91),(R (R Z7380 u13 13) u111 111),(R u4 Z335 4)⟩,⟨(R Z1177 u119 119),(R (R Z5184 u60 60) u124 124),(R Z1177 u119 119),(R Z1177 u119 119)⟩,⟨(R u57 Z2089 57),(R Z6038 u13 13),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z3206 u118 118),(R (R Z6847 u30 30) u64 64),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4727 u60 60) u124 124),Z7503,(R u4 Z551 4)⟩,⟨Z1396,(R Z5365 u109 109),Z1396,Z1396⟩,⟨(R u112 Z2273 112),(R Z6262 u13 13),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3470,(R (R Z6995 u30 30) u104 104),Z3470,Z3470⟩⟩,⟨⟨(R u32 Z761 32),(R (R (R (R Z4880 u60 60) u78 78) u109 109) u124 124),(R Z7681 u64 64),(R u32 Z761 32)⟩,⟨(R (R Z1601 u91 91) u96 96),(R (R Z5529 u60 60) u124 124),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2634,(R Z6492 u64 64),Z2634,Z2634⟩,⟨Z3689,(R Z7114 u46 46),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3739,Z7145,(R u65 Z22 65)⟩,⟨Z891,Z4921,(R Z7711 u64 64),Z891⟩,⟨(R u65 Z1700 65),(R (R Z5578 u60 60) u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u120 Z2699 120),(R (R Z6553 u30 30) u46 46),(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩,⟨⟨(R u65 Z214 65),(R (R (R Z4037 u60 60) u78 78) u124 124),(R (R Z7291 u64 64) u111 111),(R u65 Z214 65)⟩,⟨(R u117 Z1069 117),Z5050,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u53 Z1885 53),(R Z5794 u109 109),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u121 Z2943 121),(R Z6760 u46 46),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4368 u91 91),(R Z7424 u30 30),(R u65 Z415 65)⟩,⟨(R u57 Z1242 57),Z5226,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2171,Z6110,Z2171,Z2171⟩,⟨Z3317,(R Z6900 u64 64),Z3317,Z3317⟩⟩,⟨⟨Z637,(R (R Z4791 u78 78) u109 109),Z7586,Z637⟩,⟨Z1484,(R Z5420 u91 91),Z1484,Z1484⟩,⟨Z2417,(R Z6326 u104 104),Z2417,Z2417⟩,⟨Z3539,(R Z7028 u111 111),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3797,(R (R Z7178 u13 13) u30 30),(R u68 (R u65 Z63 65) 68)⟩,⟨Z922,(R Z4954 u91 91),(R (R Z7742 u30 30) u104 104),Z922⟩,⟨Z1752,Z5679,Z1752,Z1752⟩,⟨(R u117 Z2748 117),Z6602,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z264,Z4104,(R (R Z7328 u13 13) u46 46),Z264⟩,⟨Z1114,(R Z5101 u91 91),Z1114,Z1114⟩,⟨Z1957,(R (R Z5861 u60 60) u124 124),Z1957,Z1957⟩,⟨Z2999,(R Z6783 u30 30),Z2999,Z2999⟩⟩,⟨⟨Z462,(R (R Z4577 u60 60) u124 124),(R Z7448 u30 30),Z462⟩,⟨Z1315,Z5276,Z1315,Z1315⟩,⟨Z2189,(R Z6170 u13 13),Z2189,Z2189⟩,⟨Z3375,Z6935,Z3375,Z3375⟩⟩,⟨⟨Z711,(R Z4816 u78 78),(R (R Z7631 u64 64) u111 111),Z711⟩,⟨(R Z1551 u78 78),(R Z5459 u91 91),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u112 (R Z2506 u104 104) 112),(R Z6386 u46 46),(R u112 (R Z2506 u104 104) 112),(R u112 (R Z2506 u104 104) 112)⟩,⟨Z3589,Z7051,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3854,(R Z7212 u111 111),(R u4 Z153 4)⟩,⟨(R u4 Z978 4),Z4991,(R Z7772 u46 46),(R u4 Z978 4)⟩,⟨Z1797,(R (R Z5714 u60 60) u124 124),Z1797,Z1797⟩,⟨(R u53 Z2822 53),(R Z6666 u104 104),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z316,(R (R Z4177 u60 60) u124 124),(R (R (R Z7356 u13 13) u30 30) u104 104),Z316⟩,⟨Z1154,Z5148,Z1154,Z1154⟩,⟨(R (R Z2026 u104 104) u119 119),Z5994,(R (R Z2026 u104 104) u119 119),(R (R Z2026 u104 104) u119 119)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z6829 u30 30),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z518,Z4690,(R Z7473 u64 64),Z518⟩,⟨Z1339,(R Z5322 u91 91),Z1339,Z1339⟩,⟨(R Z2237 u111 111),(R Z6230 u64 64),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3428,(R Z6972 u30 30),Z3428,Z3428⟩⟩,⟨⟨Z739,(R Z4858 u78 78),(R (R Z7649 u30 30) u111 111),Z739⟩,⟨Z1567,(R (R (R (R Z5485 u60 60) u91 91) u109 109) u124 124),Z1567,Z1567⟩,⟨Z2585,(R Z6454 u30 30),Z2585,Z2585⟩,⟨Z3639,(R Z7076 u104 104),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3885,(R Z7248 u30 30),(R u68 Z169 68)⟩,⟨(R u68 Z1015 68),Z5019,(R Z7806 u104 104),(R u68 Z1015 68)⟩,⟨(R u4 Z1831 4),Z5745,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u57 Z2927 57),Z6722,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z345 4),Z4290,(R (R Z7388 u13 13) u46 46),(R u4 Z345 4)⟩,⟨(R Z1181 u119 119),Z5192,(R Z1181 u119 119),(R Z1181 u119 119)⟩,⟨(R u121 Z2112 121),Z6050,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3211,(R Z6853 u111 111),Z3211,Z3211⟩⟩,⟨⟨(R u4 Z560 4),(R Z4742 u78 78),(R Z7518 u46 46),(R u4 Z560 4)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R Z5379 u60 60) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨(R Z2292 u124 124),(R (R Z6278 u13 13) u46 46),(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3488,(R (R Z7000 u30 30) u64 64),Z3488,Z3488⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R Z4893 u78 78),(R Z7688 u30 30),(R (R Z805 u78 78) u96 96)⟩,⟨(R u32 Z1611 32),Z5533,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2648,Z6502,Z2648,Z2648⟩,⟨Z3696,Z7123,Z3696,Z3696⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38209 ok38209)
