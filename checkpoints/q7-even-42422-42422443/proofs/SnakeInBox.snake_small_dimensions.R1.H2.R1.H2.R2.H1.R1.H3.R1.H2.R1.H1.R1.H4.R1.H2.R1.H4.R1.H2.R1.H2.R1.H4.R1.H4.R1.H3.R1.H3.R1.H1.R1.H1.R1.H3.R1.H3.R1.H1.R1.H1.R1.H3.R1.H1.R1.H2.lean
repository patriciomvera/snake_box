import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s33535 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3219847) (lf 90119) (lf 90119)) (node (lf 12416524453) (lf 139646433181724) (lf 12416524453) (lf 12416524453)) (node (lf 12249124497688531386436) (lf 9372081009808703979598) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1958091) (lf 855771900465889306) (lf 1958091) (lf 1958091))) (node (node (lf 10403045515) (lf 94564040146951) (lf 10403045515) (lf 10403045515)) (node (lf 3288703017) (lf 1026915279752134700) (lf 3288703017) (lf 3288703017)) (node (lf 62128917192781) (lf 140752723214348) (lf 62128917192781) (lf 62128917192781)) (node (lf 8523800663) (lf 1044943975939375174) (lf 8523800663) (lf 8523800663))) (node (node (lf 83417800140907063963435012) (lf 1135023663256404052) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11585104751532957843482) (lf 1026932871938015286) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 999917878962077846) (lf 127558584074344) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 3244301) (lf 1153043564356943952) (lf 3244301) (lf 3244301))) (node (node (lf 6375858199) (lf 1026919677798285340) (lf 6375858199) (lf 6375858199)) (node (lf 117111747322053) (lf 102262098313274) (lf 117111747322053) (lf 117111747322053)) (node (lf 1876195) (lf 7305658328797149446158) (lf 1876195) (lf 1876195)) (lf 3391821))) (node (node (node (lf 1597587) (lf 94566925828124) (lf 1597587) (lf 1597587)) (node (lf 1400971) (lf 7896017206044386557996) (lf 1400971) (lf 1400971)) (node (lf 130306155323533) (lf 9371972926716181774420) (lf 130306155323533) (lf 130306155323533)) (node (lf 7315497005) (lf 120957286219812) (lf 7315497005) (lf 7315497005))) (node (node (lf 112711552868493) (lf 98964972765236) (lf 112711552868493) (lf 112711552868493)) (node (lf 12550840499) (lf 1135006070465806388) (lf 12550840499) (lf 12550840499)) (node (lf 6107619411) (lf 1022431474689376278) (lf 6107619411) (lf 6107619411)) (node (lf 1040507) (lf 7231952429390097743908) (lf 1040507) (lf 1040507))) (node (node (lf 84023517546404981246148614) (lf 8926396506) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 139100906021045) (lf 1026938369496236086) (lf 139100906021045) (lf 139100906021045)) (node (lf 12765696389844703002650) (lf 1044959922616074328) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3490079)) (node (node (lf 12013838499) (lf 918836583665713180) (lf 12013838499) (lf 12013838499)) (node (lf 98531217821735768226848774) (lf 7822347340931912024140) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1062977070778040484) (lf 103364831641620) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3178841))) (node (node (node (lf 1237127) (lf 117656670355484) (lf 1237127) (lf 1237127)) (node (lf 97318390243469) (lf 7822257251347178405932) (lf 97318390243469) (lf 97318390243469)) (node (lf 43435743043599) (lf 138546787385434) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040911055) (lf 999895885037682736) (lf 16040911055) (lf 16040911055))) (node (node (lf 5436219409) (lf 126452763508790) (lf 5436219409) (lf 5436219409)) (node (lf 103915996995733) (lf 8412670159695316156468) (lf 103915996995733) (lf 103915996995733)) (node (lf 121510330785941) (lf 124809066578008) (lf 121510330785941) (lf 121510330785941)) (node (lf 139104060407996) (lf 7674728336952530599984) (lf 139104060407996) (lf 139104060407996))) (node (node (lf 10805780629) (lf 1144039658604183652) (lf 10805780629) (lf 10805780629)) (node (lf 8523341883) (lf 1144039658134208566) (lf 8523341883) (lf 8523341883)) (node (lf 53332690001999) (lf 855771899526365196) (lf 53332690001999) (lf 53332690001999)) (lf 3375413)) (node (node (lf 125906229469349) (lf 1026932871938015260) (lf 125906229469349) (lf 125906229469349)) (node (lf 7047028807) (lf 9371909871923351961676) (lf 7047028807) (lf 7047028807)) (node (lf 1071983720075411622) (lf 990899680093700116) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3473761))) (node (node (node (lf 1384593) (lf 9060614172) (lf 1384593) (lf 1384593)) (node (lf 11879669903) (lf 927836088755142700) (lf 11879669903) (lf 11879669903)) (node (lf 131406606491847) (lf 1144039658134306916) (lf 131406606491847) (lf 131406606491847)) (node (lf 974931) (lf 127555966599272) (lf 974931) (lf 974931))) (node (node (lf 10403094675) (lf 963882479369502796) (lf 10403094675) (lf 10403094675)) (node (lf 93696104730989123407855654) (lf 9372080995515052818484) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103367511432038939215151174) (lf 1044959919260631078) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17249059068) (lf 1044939579771912254) (lf 17249059068) (lf 17249059068))) (node (node (lf 12483518610) (lf 963864884028997660) (lf 12483518610) (lf 12483518610)) (node (lf 13624729795) (lf 8486430117691059191866) (lf 13624729795) (lf 13624729795)) (node (lf 139652943757518) (lf 8559964868217642598414) (lf 139652943757518) (lf 139652943757518)) (lf 3408193)) (node (node (lf 1384489) (lf 1026937269984591900) (lf 1384489) (lf 1384489)) (node (lf 15638143177) (lf 8486466157483194499150) (lf 15638143177) (lf 15638143177)) (node (lf 893027) (lf 999887088273571862) (lf 893027) (lf 893027)) (lf 3285391)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3441021) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15637881001) (lf 138546787385372) (lf 15637881001) (lf 15637881001)) (node (lf 12249124496039062568972) (lf 9371909876321398472788) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1663147) (lf 972865490777735194) (lf 1663147) (lf 1663147))) (node (node (lf 13624369291) (lf 94566926385196) (lf 13624369291) (lf 13624369291)) (node (lf 7583703057) (lf 9298185928430976794668) (lf 7583703057) (lf 7583703057)) (node (lf 62128917192721) (lf 1022439170734014478) (lf 62128917192721) (lf 62128917192721)) (node (lf 7986667575) (lf 1044949473497514064) (lf 7986667575) (lf 7986667575))) (node (node (lf 117108257235091) (lf 117656670388310) (lf 117108257235091) (lf 117108257235091)) (node (lf 105016045559979) (lf 113255738097718) (lf 105016045559979) (lf 105016045559979)) (node (lf 53332287348809) (lf 140752723673156) (lf 53332287348809) (lf 53332287348809)) (lf 3244303)) (node (node (lf 1288081174635429902) (lf 1144013269854748700) (lf 1288081174635429902) (lf 1288081174635429902)) (node (lf 8412634141899923931268) (lf 1035930175722487866) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876069) (lf 1153030365788028942) (lf 1876069) (lf 1876069)) (lf 3408207))) (node (node (node (lf 172037) (lf 98965106622492) (lf 172037) (lf 172037)) (node (lf 26941055131661) (lf 837764092583657516) (lf 26941055131661) (lf 26941055131661)) (node (lf 130306960629901) (lf 9372081013107238862932) (lf 130306960629901) (lf 130306960629901)) (node (lf 16980484301) (lf 828753601639153702) (lf 16980484301) (lf 16980484301))) (node (node (lf 918828891648401540) (lf 1135006071070359604) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12550824083) (lf 837768494254080052) (lf 12550824083) (lf 12550824083)) (node (lf 14430134467) (lf 124805308432410) (lf 14430134467) (lf 14430134467)) (node (lf 1711436586065756268) (lf 1153035864822644772) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 117657945956486) (lf 139646903238746) (lf 117657945956486) (lf 117657945956486)) (node (lf 138551150198964) (lf 6443188278) (lf 138551150198964) (lf 138551150198964)) (node (lf 139103053717709) (lf 1044959923018727518) (lf 139103053717709) (lf 139103053717709)) (lf 3178789)) (node (node (lf 1351717) (lf 102260621656092) (lf 1351717) (lf 1351717)) (node (lf 118211393151171) (lf 9298086866831360507980) (lf 118211393151171) (lf 118211393151171)) (node (lf 65427989127207) (lf 936836693356052500) (lf 65427989127207) (lf 65427989127207)) (lf 3293529))) (node (node (node (lf 335889) (lf 8926216220) (lf 335889) (lf 335889)) (node (lf 130304007577741) (lf 8412553061706957799468) (lf 130304007577741) (lf 130304007577741)) (node (lf 100949364644900102929465358) (lf 126451354222682) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1958095) (lf 855785095008075832) (lf 1958095) (lf 1958095))) (node (node (lf 14026940559) (lf 139646432886791) (lf 14026940559) (lf 14026940559)) (node (lf 101716973625493) (lf 9371909858729212428340) (lf 101716973625493) (lf 101716973625493)) (node (lf 121510330671253) (lf 17181728928) (lf 121510330671253) (lf 121510330671253)) (node (lf 14093884496544902398014) (lf 140752253747248) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 14563942553) (lf 138547525812336) (lf 14563942553) (lf 14563942553)) (node (lf 4228325425) (lf 139646433361974) (lf 4228325425) (lf 4228325425)) (node (lf 6510338127) (lf 972865489838211084) (lf 6510338127) (lf 6510338127)) (lf 3408183)) (node (node (lf 8412526037914533249156) (lf 954876376337989660) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5973352521) (lf 1026932871938179148) (lf 5973352521) (lf 5973352521)) (node (lf 62129454243913) (lf 8191048005539336503318) (lf 62129454243913) (lf 62129454243913)) (lf 3391845))) (node (node (node (lf 1646761) (lf 139646903238684) (lf 1646761) (lf 1646761)) (node (lf 16040583345) (lf 8412670155297269645356) (lf 16040583345) (lf 16040583345)) (node (lf 8781650092566125297862) (lf 1144052852273938544) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 111830139851395718072385586) (lf 972881983854805054) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12013723795) (lf 112159112429644) (lf 12013723795) (lf 12013723795)) (node (lf 3825655861) (lf 102260621656118) (lf 3825655861) (lf 3825655861)) (node (lf 119311441748167) (lf 1022424879364341808) (lf 119311441748167) (lf 119311441748167)) (node (lf 3416479) (lf 8191327250706466537534) (lf 3416479) (lf 3416479))) (node (node (lf 15944730714125) (lf 1035922479140667420) (lf 15944730714125) (lf 15944730714125)) (node (lf 1613893) (lf 954865382027067450) (lf 1613893) (lf 1613893)) (node (lf 139652943757518) (lf 747685508603494414) (lf 139652943757518) (lf 139652943757518)) (lf 3359043)) (node (node (lf 7046766631) (lf 117653784674332) (lf 7046766631) (lf 7046766631)) (node (lf 6107553867) (lf 113256140849230) (lf 6107553867) (lf 6107553867)) (node (lf 1007727) (lf 990893083158052886) (lf 1007727) (lf 1007727)) (lf 3457393)))) (node (node (node (node (lf 1138823) (lf 3359103) (lf 1138823) (lf 1138823)) (node (lf 3959775267) (lf 1135032458745249820) (lf 3959775267) (lf 3959775267)) (node (lf 121509793849541) (lf 116555749474388) (lf 121509793849541) (lf 121509793849541)) (node (lf 8389533805) (lf 140748227035162) (lf 8389533805) (lf 8389533805))) (node (node (lf 42333143965709) (lf 1144008872278605868) (lf 42333143965709) (lf 42333143965709)) (node (lf 97318323159184) (lf 1144008871808729132) (lf 97318323159184) (lf 97318323159184)) (node (lf 114912791199944) (lf 124807187431444) (lf 114912791199944) (lf 114912791199944)) (node (lf 17248755897) (lf 122060555944030) (lf 17248755897) (lf 17248755897))) (node (node (lf 954846693886673028) (lf 1035945570965700694) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 103916399583387) (lf 1135020364117164086) (lf 103916399583387) (lf 103916399583387)) (node (lf 12691792317210438467608) (lf 1022439174492110918) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3293461)) (node (node (lf 1319064) (lf 117653515976732) (lf 1319064) (lf 1319064)) (node (lf 1630279) (lf 8486529196882861523002) (lf 1630279) (lf 1630279)) (node (lf 59930162274341) (lf 720658413683654676) (lf 59930162274341) (lf 59930162274341)) (lf 3244369))) (node (node (node (lf 1220741) (lf 102263641554972) (lf 1220741) (lf 1220741)) (node (lf 11068532857727317475340) (lf 963864884029079596) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 8707854109071898132620) (lf 117655261151318) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1957999) (lf 1044926383753330726) (lf 1957999) (lf 1957999))) (node (node (lf 13892706443) (lf 113258623778870) (lf 13892706443) (lf 13892706443)) (node (lf 31339638464533) (lf 918833286473154612) (lf 31339638464533) (lf 31339638464533)) (node (lf 46734814781461) (lf 124806382223408) (lf 46734814781461) (lf 46734814781461)) (node (lf 1711436586065756268) (lf 8560118003799113007142) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 5972893719) (lf 138547391594592) (lf 5972893719) (lf 5972893719)) (node (lf 4228341815) (lf 138546787336246) (lf 4228341815) (lf 4228341815)) (node (lf 16913244364) (lf 720657313635139596) (lf 16913244364) (lf 16913244364)) (lf 3326245)) (node (node (lf 88253503491431971867082756) (lf 102262098051100) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7896134315035445444742) (lf 954875277631717452) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 108202919607636519910162470) (lf 1044923084413141012) (lf 108202919607636519910162470) (lf 108202919607636519910162470)) (lf 3440987))) (node (node (node (lf 1253511) (lf 9060483100) (lf 1253511) (lf 1253511)) (node (lf 130304812884109) (lf 7896125292435443646508) (lf 130304812884109) (lf 130304812884109)) (node (lf 131405666967751) (lf 125351842578528) (lf 131405666967751) (lf 131405666967751)) (node (lf 13577312605488510992464) (lf 1044936279357980728) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 11879587985) (lf 102263507599418) (lf 11879587985) (lf 11879587985)) (node (lf 828761849185206420) (lf 1026919677798645812) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 990909030104334484) (lf 1022425978070679588) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 141304358887615) (lf 1044938479991849016) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 6107144219) (lf 139647037456496) (lf 6107144219) (lf 6107144219)) (node (lf 21475344432) (lf 7896125300132025040954) (lf 21475344432) (lf 21475344432)) (node (lf 6376087639) (lf 140748226920460) (lf 6376087639) (lf 6376087639)) (lf 3359035)) (node (node (lf 56628540153895) (lf 1026933971449659420) (lf 56628540153895) (lf 56628540153895)) (node (lf 14027399367) (lf 9371981929517390020684) (lf 14027399367) (lf 14027399367)) (node (lf 13282160193960348811304) (lf 792721505414152214) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3539301))) (node (node (node (lf 1812045835) (lf 94566925910060) (lf 1812045835) (lf 1812045835)) (node (lf 12819161231) (lf 8412679162496524402732) (lf 12819161231) (lf 12819161231)) (node (lf 8781650092566125265038) (lf 1022413881831981068) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 15168323762) (lf 140750240350270) (lf 15168323762) (lf 15168323762))) (node (node (lf 7748434236364146507923) (lf 963883579015348302) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3825639449) (lf 102262098051126) (lf 3825639449) (lf 3825639449)) (node (lf 119311441649815) (lf 124809335144496) (lf 119311441649815) (lf 119311441649815)) (node (lf 3178761) (lf 990900782826569796) (lf 3178761) (lf 3178761))) (node (node (lf 1812127759) (lf 98959670804508) (lf 1812127759) (lf 1812127759)) (node (lf 55531042086981) (lf 963872580879171642) (lf 55531042086981) (lf 55531042086981)) (node (lf 193520556818520) (lf 855771899660582926) (lf 193520556818520) (lf 193520556818520)) (lf 3293509)) (node (node (lf 3825606697) (lf 117655261069340) (lf 3825606697) (lf 3825606697)) (node (lf 13758980291) (lf 113257214640206) (lf 13758980291) (lf 13758980291)) (node (lf 811051) (lf 990900779739562006) (lf 811051) (lf 811051)) (lf 3391859)))) (node (node (node (node (lf 1204363) (lf 3473791) (lf 1204363) (lf 1204363)) (node (lf 12550774955) (lf 1144040757645852700) (lf 12550774955) (lf 12550774955)) (node (lf 130306155323589) (lf 1035944469373648980) (lf 130306155323589) (lf 130306155323589)) (node (lf 7315693645) (lf 747687708834709540) (lf 7315693645) (lf 7315693645))) (node (node (lf 81000834017446539126980612) (lf 918833288956182580) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3557187619) (lf 98962086740020) (lf 3557187619) (lf 3557187619)) (node (lf 114912656949392) (lf 124805308399638) (lf 114912656949392) (lf 114912656949392)) (node (lf 17181638840) (lf 140753058922600) (lf 17181638840) (lf 17181638840))) (node (node (lf 1237015) (lf 8926265434) (lf 1237015) (lf 1237015)) (node (lf 855787295844155546) (lf 1026937269984591926) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 14564368585) (lf 1022439175163199568) (lf 14564368585) (lf 14564368585)) (lf 3490077)) (node (node (lf 2617548835) (lf 126450682740764) (lf 2617548835) (lf 2617548835)) (node (lf 56630687948871) (lf 9298194943326812946490) (lf 56630687948871) (lf 56630687948871)) (node (lf 107598678076771388835266596) (lf 738678309751390228) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3473749))) (node (node (node (lf 188423) (lf 113254932381703) (lf 188423) (lf 188423)) (node (lf 103915460059301) (lf 94565516623916) (lf 103915460059301) (lf 103915460059301)) (node (lf 52232238784583) (lf 1135024762163953750) (lf 52232238784583) (lf 52232238784583)) (node (lf 8523735143) (lf 855780696961564720) (lf 8523735143) (lf 8523735143))) (node (node (lf 3288473615) (lf 8926265398) (lf 3288473615) (lf 3288473615)) (node (lf 103916265447603) (lf 927840486801653812) (lf 103916265447603) (lf 103916265447603)) (node (lf 121510599237843) (lf 124807321747518) (lf 121510599237843) (lf 121510599237843)) (node (lf 139104127525053) (lf 7969849220534656024624) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 10268893333) (lf 1035953267547095140) (lf 10268893333) (lf 10268893333)) (node (lf 8523341879) (lf 138546787385398) (lf 8523341879) (lf 8523341879)) (node (lf 53332690034775) (lf 747685508469276684) (lf 53332690034775) (lf 53332690034775)) (lf 3375405)) (node (node (lf 125905692565667) (lf 954875276826345500) (lf 125905692565667) (lf 125905692565667)) (node (lf 8486466157489704943750) (lf 963882476483821644) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131407143297191) (lf 8191183112428646236180) (lf 131407143297191) (lf 131407143297191)) (lf 3318163))) (node (node (node (lf 1253509) (lf 126452897726492) (lf 1253509) (lf 1253509)) (node (lf 8707709976289488486540) (lf 9371864818334892130348) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 131405666967695) (lf 138546787516512) (lf 131405666967695) (lf 131405666967695)) (node (lf 974965) (lf 114361827065936) (lf 974965) (lf 974965))) (node (node (lf 1204243) (lf 102263507779642) (lf 1204243) (lf 1204243)) (node (lf 65425170178103) (lf 9371972909123995729972) (lf 65425170178103) (lf 65425170178103)) (node (lf 65427317923927) (lf 140752723410980) (lf 65427317923927) (lf 65427317923927)) (node (lf 140754603065534) (lf 999920075904106552) (lf 140754603065534) (lf 140754603065534))) (node (node (lf 50031738707987) (lf 837764092583575580) (lf 50031738707987) (lf 50031738707987)) (node (lf 97322144410151951708749891) (lf 918836586081779770) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 69825364418639) (lf 8191183108030599725068) (lf 69825364418639) (lf 69825364418639)) (lf 3506491)) (node (node (lf 88859811120682653817520134) (lf 1144027563506122780) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14564270277) (lf 954876378217087054) (lf 14564270277) (lf 14564270277)) (node (lf 15638241481) (lf 882793497961725974) (lf 15638241481) (lf 15638241481)) (lf 3359083))) (node (node (node (lf 9597722763) (lf 918828890909671468) (lf 9597722763) (lf 9597722763)) (node (lf 1071953479747289230) (lf 1026915279752085548) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 62127843434573) (lf 1022425976460066828) (lf 62127843434573) (lf 62127843434573)) (node (lf 7852564565) (lf 1044942876427747396) (lf 7852564565) (lf 7852564565))) (node (node (lf 29139004497941) (lf 1144027563976278094) (lf 29139004497941) (lf 29139004497941)) (node (lf 101716906541208) (lf 954875276826345526) (lf 101716906541208) (lf 101716906541208)) (node (lf 122609976533143) (lf 1022431476971077688) (lf 122609976533143) (lf 122609976533143)) (node (lf 3293449) (lf 140752253927494) (lf 3293449) (lf 3293449))) (node (node (lf 6375563279) (lf 954862082686615580) (lf 6375563279) (lf 6375563279)) (node (lf 97926681115943860034904068) (lf 9371909862027747311674) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 827491) (lf 120957017636878) (lf 827491) (lf 827491)) (lf 3227975)) (node (node (lf 11879653543) (lf 125351037190172) (lf 11879653543) (lf 11879653543)) (node (lf 927853687049044106) (lf 1035941171509903438) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1941731) (lf 738678310154043418) (lf 1941731) (lf 1941731)) (lf 3252619))))) (node (node (node (node (node (lf 548871) (lf 3375485) (lf 548871) (lf 548871)) (node (lf 15637749925) (lf 125351037239324) (lf 15637749925) (lf 15637749925)) (node (lf 12248998395249496195084) (lf 963886874530332756) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1958059) (lf 882793498230161434) (lf 1958059) (lf 1958059))) (node (node (lf 11476787339) (lf 94566926254124) (lf 11476787339) (lf 11476787339)) (node (lf 3288702993) (lf 94565516967980) (lf 3288702993) (lf 3288702993)) (node (lf 53331750395921) (lf 124805308334094) (lf 53331750395921) (lf 53331750395921)) (node (lf 8523800631) (lf 140750777221190) (lf 8523800631) (lf 8523800631))) (node (node (lf 83418980732527781374738436) (lf 1144030862041055237) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11585104749883086422042) (lf 112157702848566) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 999917328870719638) (lf 17181728956) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3260685) (lf 1153049061915164752) (lf 3260685) (lf 3260685))) (node (node (lf 6375858191) (lf 1035926877187244060) (lf 6375858191) (lf 6375858191)) (node (lf 125907840344261) (lf 1135009369000984634) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892579) (lf 1153012773601722382) (lf 1892579) (lf 1892579)) (lf 3457357))) (node (node (node (lf 1597603) (lf 94560953008135) (lf 1597603) (lf 1597603)) (node (lf 12550758563) (lf 810742496966901804) (lf 12550758563) (lf 12550758563)) (node (lf 130306960629957) (lf 9371981933915436531796) (lf 130306960629957) (lf 130306960629957)) (node (lf 16980484325) (lf 1044925284241702948) (lf 16980484325) (lf 16980484325))) (node (node (lf 774698310208405636) (lf 1026919680013271092) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12148170915) (lf 1144013269854765108) (lf 12148170915) (lf 12148170915)) (node (lf 14430150867) (lf 1022435872735952918) (lf 14430150867) (lf 14430150867)) (node (lf 1007707) (lf 990893084097576996) (lf 1007707) (lf 1007707))) (node (node (lf 118207768879251) (lf 7516930055) (lf 118207768879251) (lf 118207768879251)) (node (lf 139100906021037) (lf 1035945568885194806) (lf 139100906021037) (lf 139100906021037)) (node (lf 12765696389844702937114) (lf 124809469722718) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3522847)) (node (node (lf 12013854883) (lf 927843783054671900) (lf 12013854883) (lf 12013854883)) (node (lf 118211393167559) (lf 927853679867445324) (lf 118211393167559) (lf 118211393167559)) (node (lf 1044961022799544484) (lf 855771900063236116) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3211609))) (node (node (node (lf 1368199) (lf 117653515763719) (lf 1368199) (lf 1368199)) (node (lf 130304007577765) (lf 7896044227642150830124) (lf 130304007577765) (lf 130304007577765)) (node (lf 52232104501263) (lf 139646433230938) (lf 52232104501263) (lf 52232104501263)) (node (lf 1958119) (lf 1044931881311469616) (lf 1958119) (lf 1958119))) (node (node (lf 9731956877) (lf 8926396470) (lf 9731956877) (lf 9731956877)) (node (lf 99517816152213) (lf 954862084565925940) (lf 99517816152213) (lf 99517816152213)) (node (lf 121510599237829) (lf 15235514528) (lf 121510599237829) (lf 121510599237829)) (node (lf 2089087) (lf 990899681972748336) (lf 2089087) (lf 2089087))) (node (node (lf 12416393365) (lf 126452763590758) (lf 12416393365) (lf 12416393365)) (node (lf 8523341879) (lf 126451354222646) (lf 8523341879) (lf 8523341879)) (node (lf 69825498701911) (lf 882793497290637324) (lf 69825498701911) (lf 69825498701911)) (lf 3424565)) (node (node (lf 125906229502117) (lf 1035940071326973980) (lf 125906229502117) (lf 125906229502117)) (node (lf 5436416069) (lf 112156629221452) (lf 5436416069) (lf 5436416069)) (node (lf 1908841) (lf 1044956069761974292) (lf 1908841) (lf 1908841)) (lf 3490145))) (node (node (node (lf 1646737) (lf 138547391594524) (lf 1646737) (lf 1646737)) (node (lf 12819243175) (lf 9371873825534146887724) (lf 12819243175) (lf 12819243175)) (node (lf 122609439662223) (lf 1135033558256975974) (lf 122609439662223) (lf 122609439662223)) (node (lf 974899) (lf 17181409440) (lf 974899) (lf 974899))) (node (node (lf 12013707411) (lf 112159112249420) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730989123407855638) (lf 927843783054671926) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511432038939215151126) (lf 140752723427366) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3162371) (lf 120960239239248) (lf 3162371) (lf 3162371))) (node (node (lf 12483518602) (lf 94564040146972) (lf 12483518602) (lf 12483518602)) (node (lf 14161600707) (lf 927843785336537146) (lf 14161600707) (lf 14161600707)) (node (lf 14967029966) (lf 1153003977508569102) (lf 14967029966) (lf 14967029966)) (lf 3473729)) (node (node (lf 2751782949) (lf 116555749425180) (lf 2751782949) (lf 2751782949)) (node (lf 1663051) (lf 963883577471844430) (lf 1663051) (lf 1663051)) (node (lf 893003) (lf 1044923084547358742) (lf 893003) (lf 893003)) (lf 3375473)))) (node (node (node (node (lf 1138821) (lf 3473789) (lf 1138821) (lf 1138821)) (node (lf 1400875) (lf 139646433230876) (lf 1400875) (lf 1400875)) (node (lf 12249124497688531337228) (lf 116554675732564) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1071986468854513834) (lf 120957017735194) (lf 1071986468854513834) (lf 1071986468854513834))) (node (node (lf 7453250302387237781643) (lf 94565516541959) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11216124826914660876304) (lf 9371972904725949218860) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 101553901283135817486237712) (lf 140752723230734) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 13798732086115580952630) (lf 140751448309840) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 117110136283283) (lf 117656670437462) (lf 117110136283283) (lf 117110136283283)) (node (lf 105016045559963) (lf 113256140750902) (lf 105016045559963) (lf 105016045559963)) (node (lf 53332287348761) (lf 1022431477910601798) (lf 53332287348761) (lf 53332287348761)) (lf 3195157)) (node (node (lf 1288081174635397134) (lf 102258474139676) (lf 1288081174635397134) (lf 1288081174635397134)) (node (lf 8412670170696942895236) (lf 102262098362426) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 59930430971941) (lf 1153035863346249742) (lf 59930430971941) (lf 59930430971941)) (lf 3440975))) (node (node (node (lf 303109) (lf 8925921308) (lf 303109) (lf 303109)) (node (lf 26941055082509) (lf 918828887084285996) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707854109071898132676) (lf 117654187360342) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16980484269) (lf 103365234393126) (lf 16980484269) (lf 16980484269))) (node (node (lf 1171471) (lf 1144013270325116980) (lf 1171471) (lf 1171471)) (node (lf 837768498751226002) (lf 9371783757939645825076) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 14430134419) (lf 1022413882771505178) (lf 14430134419) (lf 14430134419)) (node (lf 1711436586065756268) (lf 1044956070835716132) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 117657878806662) (lf 125353251864672) (lf 117657878806662) (lf 117657878806662)) (node (lf 138551150198956) (lf 125351037190198) (lf 138551150198956) (lf 138551150198956)) (node (lf 138553297895628) (lf 140752723886174) (lf 138553297895628) (lf 138553297895628)) (lf 3195173)) (node (node (lf 55528894275619) (lf 102261024309276) (lf 55528894275619) (lf 55528894275619)) (node (lf 127007486173379) (lf 9371873843126332932172) (lf 127007486173379) (lf 127007486173379)) (node (lf 57731273252903) (lf 972865490375082004) (lf 57731273252903) (lf 57731273252903)) (lf 3342681))) (node (node (node (lf 598033) (lf 6040027143) (lf 598033) (lf 598033)) (node (lf 103915460010125) (lf 837764096207568940) (lf 103915460010125) (lf 103915460010125)) (node (lf 122609573945547) (lf 1144040757645852762) (lf 122609573945547) (lf 122609573945547)) (node (lf 62129856913489) (lf 936849888300892216) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10805715085) (lf 927843786745823290) (lf 10805715085) (lf 10805715085)) (node (lf 103915996881045) (lf 98962489688116) (lf 103915996881045) (lf 103915996881045)) (node (lf 990910679573217476) (lf 1022408385884373028) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 14093884496544365527102) (lf 855787295641944120) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 14564139161) (lf 139646433361925) (lf 14564139161) (lf 14564139161)) (node (lf 175926021652528) (lf 1144052852273938486) (lf 175926021652528) (lf 175926021652528)) (node (lf 8523620447) (lf 120957017620492) (lf 8523620447) (lf 8523620447)) (lf 3424567)) (node (node (lf 8412526040113556504708) (lf 963883575726948380) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7047094345) (lf 112157703012428) (lf 7047094345) (lf 7047094345)) (node (lf 62129454227529) (lf 1153006177068728342) (lf 62129454227529) (lf 62129454227529)) (lf 3424613))) (node (node (node (lf 7379454317793767374980) (lf 139646432673799) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 16040468623) (lf 9371900847131911159852) (lf 16040468623) (lf 16040468623)) (node (lf 8191291231262545068174) (lf 1022398488668962828) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1859795) (lf 120959031050302) (lf 1859795) (lf 1859795))) (node (node (lf 14161207443) (lf 1144026463994478597) (lf 14161207443) (lf 14161207443)) (node (lf 31339772813353) (lf 102261024309302) (lf 31339772813353) (lf 31339772813353)) (node (lf 119311441748119) (lf 1022425978875985968) (lf 119311441748119) (lf 119311441748119)) (node (lf 3514795) (lf 999920076306759742) (lf 3514795) (lf 3514795))) (node (node (lf 156132597514260) (lf 94565516541980) (lf 156132597514260) (lf 156132597514260)) (node (lf 55530505150531) (lf 8486457139288823463994) (lf 55530505150531) (lf 55530505150531)) (node (lf 53332690018385) (lf 792721504877281294) (lf 53332690018385) (lf 53332690018385)) (lf 3490115)) (node (node (lf 3288670245) (lf 117654187327516) (lf 3288670245) (lf 3288670245)) (node (lf 6107521091) (lf 113257214591054) (lf 6107521091) (lf 6107521091)) (node (lf 909387) (lf 140750106050582) (lf 909387) (lf 909387)) (lf 3482023)))) (node (node (node (node (lf 1204359) (lf 3383707) (lf 1204359) (lf 1204359)) (node (lf 3959775243) (lf 1144039658134208540) (lf 3959775243) (lf 3959775243)) (node (lf 112713566560397) (lf 1135023662652145748) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584194637) (lf 8191102050933888303130) (lf 7584194637) (lf 7584194637))) (node (node (lf 42334217805837) (lf 1144008871808172039) (lf 42334217805837) (lf 42334217805837)) (node (lf 1466419) (lf 9372080991117006307372) (lf 1466419) (lf 1466419)) (node (lf 941365585509941392) (lf 1022425976996937748) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 15638143161) (lf 127558114082920) (lf 15638143161) (lf 15638143161))) (node (node (lf 7822230218758660702340) (lf 117656670568534) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 105015911276699) (lf 1144027563506122806) (lf 105015911276699) (lf 105015911276699)) (node (lf 14564384981) (lf 140752723689542) (lf 14564384981) (lf 14564384981)) (lf 3326231)) (node (node (lf 1319056) (lf 6040240156) (lf 1319056) (lf 1319056)) (node (lf 47834058006599) (lf 1026922977138868282) (lf 47834058006599) (lf 47834058006599)) (node (lf 107598678076773038304280644) (lf 720660612706942996) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3260753))) (node (node (node (lf 1351813) (lf 112159112134684) (lf 1351813) (lf 1351813)) (node (lf 97318390292645) (lf 94564040228908) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707854107422429315212) (lf 1144031961552781398) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584211047) (lf 140748629737510) (lf 7584211047) (lf 7584211047))) (node (node (lf 927820697673220230) (lf 116557158711350) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 11363716797751741530148) (lf 9371864822732938641460) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 48933972254741) (lf 124806919094328) (lf 48933972254741) (lf 48933972254741)) (node (lf 141304224653533) (lf 8560118009296671146032) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 3825410069) (lf 138546787385351) (lf 3825410069) (lf 3825410069)) (node (lf 516155) (lf 139646433181750) (lf 516155) (lf 516155)) (node (lf 138553297895628) (lf 7231790286609372577804) (lf 138553297895628) (lf 138553297895628)) (lf 3162407)) (node (node (lf 88255274378863047984037892) (lf 1135009369000722460) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8486430125394151096454) (lf 954875278705459276) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 108203214782563297027211302) (lf 140748226986004) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3473755))) (node (node (node (lf 1384583) (lf 125353251864604) (lf 1384583) (lf 1384583)) (node (lf 6936768500368374268044) (lf 918828888023990316) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912858267791) (lf 1144039658134208608) (lf 114912858267791) (lf 114912858267791)) (node (lf 13577312605488510992432) (lf 140749837697080) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14027071633) (lf 102263507648570) (lf 14027071633) (lf 14027071633)) (node (lf 846776247694688404) (lf 98963563479092) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 990910679573102740) (lf 1022431475628900388) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 141304358756543) (lf 7674728341350577111096) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 50031738724379) (lf 1144052852743716988) (lf 50031738724379) (lf 50031738724379)) (node (lf 175926021652528) (lf 918836584605384762) (lf 175926021652528) (lf 175926021652528)) (node (lf 69825364451407) (lf 7231862344203410636812) (lf 69825364451407) (lf 69825364451407)) (lf 3391803)) (node (node (lf 56628540137507) (lf 1035941170838618140) (lf 56628540137507) (lf 56628540137507)) (node (lf 14564270279) (lf 1144026463994773580) (lf 14564270279) (lf 14564270279)) (node (lf 15638257893) (lf 828750302433181718) (lf 15638257893) (lf 15638257893)) (lf 3424615))) (node (node (node (lf 2885787659) (lf 837764092583575557) (lf 2885787659) (lf 2885787659)) (node (lf 16040386703) (lf 963864885774172204) (lf 16040386703) (lf 16040386703)) (node (lf 8781650092016033906830) (lf 1022418279878557708) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8389566565) (lf 891820489096872004) (lf 8389566565) (lf 8389566565))) (node (node (lf 1220629) (lf 113258623877198) (lf 1220629) (lf 1220629)) (node (lf 11511025036863824265240) (lf 1135009369000722486) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 122609976631495) (lf 1044959919931719728) (lf 122609976631495) (lf 122609976631495)) (node (lf 3211529) (lf 990906280384790596) (lf 3211529) (lf 3211529))) (node (node (lf 4228079639) (lf 837768490630152220) (lf 4228079639) (lf 4228079639)) (node (lf 97926090784102505085681668) (lf 963872581281824826) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 193520556818512) (lf 882793497424855054) (lf 193520556818512) (lf 193520556818512)) (lf 3342661)) (node (node (lf 7046832169) (lf 1135024762163740700) (lf 7046832169) (lf 7046832169)) (node (lf 13758980235) (lf 1135020364117311566) (lf 13758980235) (lf 13758980235)) (node (lf 614443) (lf 1153035863883120662) (lf 614443) (lf 614443)) (lf 3424627)))) (node (node (node (node (lf 1335435) (lf 3506559) (lf 1335435) (lf 1335435)) (node (lf 11611234443) (lf 138546787516444) (lf 11611234443) (lf 11611234443)) (node (lf 114912724033677) (lf 116555749523540) (lf 114912724033677) (lf 114912724033677)) (node (lf 7315693613) (lf 792723705108496420) (lf 7315693613) (lf 7315693613))) (node (node (lf 81000834017453136398098436) (lf 927840488210939956) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 3959873587) (lf 98962489393204) (lf 3959873587) (lf 3959873587)) (node (lf 1728595) (lf 1022408384944848918) (lf 1728595) (lf 1728595)) (node (lf 15571026104) (lf 846773497975144484) (lf 15571026104) (lf 15571026104))) (node (node (lf 3691192343) (lf 125353251864666) (lf 3691192343) (lf 3691192343)) (node (lf 846779546229620890) (lf 116555749425206) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 14564368537) (lf 1044959922079203408) (lf 14564368537) (lf 14564368537)) (lf 3522845)) (node (node (lf 87650737709102135901454371) (lf 7516635164) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 98530627489893313900199942) (lf 9371981919621785370682) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 130307766132933) (lf 747685509006147604) (lf 130307766132933) (lf 130307766132933)) (lf 3490133))) (node (node (node (lf 319495) (lf 113258757996572) (lf 319495) (lf 319495)) (node (lf 95119232770189) (lf 1135001672419295276) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535523106831) (lf 1144031961552912470) (lf 44535523106831) (lf 44535523106831)) (node (lf 7449927759) (lf 882802294725836848) (lf 7449927759) (lf 7449927759))) (node (node (lf 5435957263) (lf 125351036895237) (lf 5435957263) (lf 5435957263)) (node (lf 101716973740197) (lf 9371873829932193398836) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311307530437) (lf 124807724400708) (lf 119311307530437) (lf 119311307530437)) (node (lf 140754468831452) (lf 990896383437815856) (lf 140754468831452) (lf 140754468831452))) (node (node (lf 10805780631) (lf 1035953267681312868) (lf 10805780631) (lf 10805780631)) (node (lf 1040447) (lf 139646433230902) (lf 1040447) (lf 1040447)) (node (lf 53332690034767) (lf 792721504743063564) (lf 53332690034767) (lf 53332690034767)) (lf 3440941)) (node (node (lf 125906229436579) (lf 963882476215304220) (lf 125906229436579) (lf 125906229436579)) (node (lf 4899528773) (lf 963882476886474828) (lf 4899528773) (lf 4899528773)) (node (lf 1071984270166999238) (lf 1153022669609173012) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 3375457))) (node (node (node (lf 1384581) (lf 7516422149) (lf 1384581) (lf 1384581)) (node (lf 8707709974640019669132) (lf 927836087278747692) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 122609439695047) (lf 139646433362016) (lf 122609439695047) (lf 122609439695047)) (node (lf 958547) (lf 118759873577048) (lf 958547) (lf 958547))) (node (node (lf 1543675923) (lf 102262098051079) (lf 1543675923) (lf 1543675923)) (node (lf 31339772698647) (lf 1035926877858742324) (lf 31339772698647) (lf 31339772698647)) (node (lf 52232775720983) (lf 1022413883576811558) (lf 52232775720983) (lf 52232775720983)) (node (lf 140754602934462) (lf 1044956072177893432) (lf 140754602934462) (lf 140754602934462))) (node (node (lf 50031738707979) (lf 918828887084204060) (lf 50031738707979) (lf 50031738707979)) (node (lf 13356277955) (lf 9371864826031473524794) (lf 13356277955) (lf 13356277955)) (node (lf 8523604055) (lf 720657313769357326) (lf 8523604055) (lf 8523604055)) (lf 3522875)) (node (node (lf 10847144912192706764806) (lf 963886874261880860) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 15638012101) (lf 9371900865823608832078) (lf 15638012101) (lf 15638012101)) (node (lf 15638241449) (lf 936836693490270230) (lf 15638241449) (lf 15638241449)) (lf 3391851))) (node (node (node (lf 10403029131) (lf 954857687928700972) (lf 10403029131) (lf 10403029131)) (node (lf 1071961176731369614) (lf 1035922479141044268) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 62128917192783) (lf 1022431474018287628) (lf 62128917192783) (lf 62128917192783)) (node (lf 7852564533) (lf 140750643003460) (lf 7852564533) (lf 7852564533))) (node (node (lf 46731190542357) (lf 116557158760532) (lf 46731190542357) (lf 46731190542357)) (node (lf 1531963) (lf 963882476215304246) (lf 1531963) (lf 1531963)) (node (lf 999917878962176198) (lf 124809335210040) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 3326217) (lf 1153043563685855302) (lf 3326217) (lf 3326217))) (node (node (lf 6375858203) (lf 963869282075574300) (lf 6375858203) (lf 6375858203)) (node (lf 117111747289283) (lf 102261024571450) (lf 117111747289283) (lf 117111747289283)) (node (lf 843875) (lf 999887087736700942) (lf 843875) (lf 843875)) (lf 3293511)) (node (node (lf 12416524455) (lf 126450683035676) (lf 12416524455) (lf 12416524455)) (node (lf 1679437) (lf 9371981930616901648462) (lf 1679437) (lf 1679437)) (node (lf 1941707) (lf 792721505682587674) (lf 1941707) (lf 1941707)) (lf 3309943))))) (node (node (node (node (node (lf 548875) (lf 3391869) (lf 548875) (lf 548875)) (node (lf 12416589993) (lf 126450683084828) (lf 12416589993) (lf 12416589993)) (node (lf 100344827885064449117683724) (lf 963886874932985940) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1859787) (lf 891800697484918810) (lf 1859787) (lf 1859787))) (node (node (lf 13624270987) (lf 1026915281966759980) (lf 13624270987) (lf 13624270987)) (node (lf 7583703085) (lf 1144008871808598060) (lf 7583703085) (lf 7583703085)) (node (lf 62127843418129) (lf 1022413881966198798) (lf 62127843418129) (lf 62127843418129)) (node (lf 7986798679) (lf 120960239009872) (lf 7986798679) (lf 7986798679))) (node (node (lf 83418980840614172431630340) (lf 1144030862511161428) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 94905178124557991190806554) (lf 1135019264605519926) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1777753) (lf 124809335308356) (lf 1777753) (lf 1777753)) (node (lf 3162383) (lf 1153043564893814872) (lf 3162383) (lf 3162383))) (node (node (lf 1288063580033433614) (lf 98963563118620) (lf 1288063580033433614) (lf 1288063580033433614)) (node (lf 125908377247941) (lf 1144016568389943354) (lf 125908377247941) (lf 125908377247941)) (node (lf 1859779) (lf 7674638246268285353998) (lf 1859779) (lf 1859779)) (lf 3490125))) (node (node (node (lf 7158066364012550996100) (lf 94567060045852) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12550758539) (lf 810742497369554988) (lf 12550758539) (lf 12550758539)) (node (lf 121509793800333) (lf 1135023662652325972) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906676941) (lf 140748495519780) (lf 15906676941) (lf 15906676941))) (node (node (lf 918813498284261508) (lf 1035926879268028468) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12148170899) (lf 837768493180338228) (lf 12148170899) (lf 12148170899)) (node (lf 14295916739) (lf 124809334931478) (lf 14295916739) (lf 14295916739)) (node (lf 1007675) (lf 855787294299766820) (lf 1007675) (lf 1007675))) (node (node (lf 83573018345606) (lf 9060614234) (lf 83573018345606) (lf 83573018345606)) (node (lf 139100905971885) (lf 117655261069366) (lf 139100905971885) (lf 139100905971885)) (node (lf 12765696388194831515674) (lf 127558584336488) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3359011)) (node (node (lf 12013887651) (lf 954865381221548060) (lf 12013887651) (lf 12013887651)) (node (lf 127007486189767) (lf 8412643151291691417676) (lf 127007486189767) (lf 127007486189767)) (node (lf 1062975421309026468) (lf 882793497827508244) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3227993))) (node (node (node (lf 1630343) (lf 117656804573212) (lf 1630343) (lf 1630343)) (node (lf 103915728511117) (lf 837764094731173932) (lf 103915728511117) (lf 103915728511117)) (node (lf 61028197523471) (lf 125351842578522) (lf 61028197523471) (lf 61028197523471)) (node (lf 17114718415) (lf 140749300826160) (lf 17114718415) (lf 17114718415))) (node (node (lf 10805715087) (lf 138547391594550) (lf 10805715087) (lf 10805715087)) (node (lf 103916265447589) (lf 9371900851529957670964) (lf 103916265447589) (lf 103916265447589)) (node (lf 121510599237781) (lf 124809469231198) (lf 121510599237781) (lf 121510599237781)) (node (lf 14093884496544902529118) (lf 990906279042613296) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 14563877013) (lf 1144040758115811430) (lf 14563877013) (lf 14563877013)) (node (lf 17114325179) (lf 1144040757645852726) (lf 17114325179) (lf 17114325179)) (node (lf 6510338135) (lf 891800696545394700) (lf 6510338135) (lf 6510338135)) (lf 3473717)) (node (node (lf 6641602578041397330052) (lf 112157702848540) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5973286981) (lf 112157702963276) (lf 5973286981) (lf 5973286981)) (node (lf 62129454243941) (lf 140752253517844) (lf 62129454243941) (lf 62129454243941)) (lf 3514795))) (node (node (node (lf 1384601) (lf 138547525812252) (lf 1384601) (lf 1384601)) (node (lf 11879637135) (lf 954857685043019820) (lf 11879637135) (lf 11879637135)) (node (lf 131405532684431) (lf 1144040757645934694) (lf 131405532684431) (lf 131405532684431)) (node (lf 811059) (lf 882809991307231294) (lf 811059) (lf 811059))) (node (node (lf 14161191059) (lf 112159112298572) (lf 14161191059) (lf 14161191059)) (node (lf 93696104730988573316399126) (lf 954865381221548086) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 103367511432038389123694614) (lf 1022418282294476848) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3227907) (lf 140751448539216) (lf 3227907) (lf 3227907))) (node (node (lf 102264984453258) (lf 94564442800156) (lf 102264984453258) (lf 102264984453258)) (node (lf 14161633475) (lf 9371873833230728282170) (lf 14161633475) (lf 14161633475)) (node (lf 17047478486) (lf 720660612304289806) (lf 17047478486) (lf 17047478486)) (lf 3522881)) (node (node (lf 3288670247) (lf 1135023662652096540) (lf 3288670247) (lf 3288670247)) (node (lf 5302231115) (lf 9298122896727891165262) (lf 5302231115) (lf 5302231115)) (node (lf 892971) (lf 140748227002390) (lf 892971) (lf 892971)) (lf 3408241)))) (node (node (node (node (lf 1204357) (lf 3506557) (lf 1204357) (lf 1204357)) (node (lf 3020251171) (lf 1035953265466703900) (lf 3020251171) (lf 3020251171)) (node (lf 121510062301387) (lf 1026937269984641108) (lf 121510062301387) (lf 121510062301387)) (node (lf 1941613) (lf 999887088542007322) (lf 1941613) (lf 1941613))) (node (node (lf 1155085) (lf 1135001673023848492) (lf 1155085) (lf 1155085)) (node (lf 11879686313) (lf 1035922479812231212) (lf 11879686313) (lf 11879686313)) (node (lf 101553901350691461298454544) (lf 124805308383252) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 17248887001) (lf 120960775880792) (lf 17248887001) (lf 17248887001))) (node (node (lf 117110136316053) (lf 117656804655190) (lf 117110136316053) (lf 117110136316053)) (node (lf 103916399648939) (lf 1026933971449659446) (lf 103916399648939) (lf 103916399648939)) (node (lf 53332287332377) (lf 1022435875957178438) (lf 53332287332377) (lf 53332287332377)) (lf 3227925)) (node (node (lf 10805772432) (lf 113254932594716) (lf 10805772432) (lf 10805772432)) (node (lf 8412670172895966150788) (lf 1135009369001033786) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 64328477483045) (lf 1153040261392826382) (lf 64328477483045) (lf 64328477483045)) (lf 3457359))) (node (node (node (lf 565253) (lf 9060139036) (lf 565253) (lf 565253)) (node (lf 11068532859376786292772) (lf 927836086473244716) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 8117504253868195217548) (lf 117655261102166) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906480301) (lf 936839992696242214) (lf 15906480301) (lf 15906480301))) (node (node (lf 9961593089371192508422) (lf 102263507337270) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1482805) (lf 7600977391653600460852) (lf 1482805) (lf 1482805)) (node (lf 963886882651390098) (lf 124805576917028) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 208915598884980) (lf 6789194543922755797030) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 1677910037) (lf 8926396512) (lf 1677910037) (lf 1677910037)) (node (lf 138551150149804) (lf 126450683035702) (lf 138551150149804) (lf 138551150149804)) (node (lf 14832795852) (lf 140753059471464) (lf 14832795852) (lf 14832795852)) (lf 3227941)) (node (node (lf 55528894308389) (lf 1026922976333217820) (lf 55528894308389) (lf 55528894308389)) (node (lf 127008023044291) (lf 7896161338824648720460) (lf 127008023044291) (lf 127008023044291)) (node (lf 108203214782563847118798918) (lf 120957017686036) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3359067))) (node (node (node (lf 79791760605869320014184452) (lf 9060433948) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 130304812884133) (lf 9371783753541599313964) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912858300559) (lf 138546787516506) (lf 114912858300559) (lf 114912858300559)) (node (lf 62129856716849) (lf 120958628397112) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 11879456909) (lf 954865384510095418) (lf 11879456909) (lf 11879456909)) (node (lf 846777897163571364) (lf 98963563429940) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 990910679573217428) (lf 1022413883442593828) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 115457101795695841518534718) (lf 120958897029176) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1269787) (lf 139646903238768) (lf 1269787) (lf 1269787)) (node (lf 175926021652528) (lf 7600977394952135344186) (lf 175926021652528) (lf 175926021652528)) (node (lf 52232909938767) (lf 999887087602483212) (lf 52232909938767) (lf 52232909938767)) (lf 3277113)) (node (node (lf 8412526040113757855876) (lf 113255738097692) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 7047159881) (lf 1144026463994642508) (lf 7047159881) (lf 7047159881)) (node (lf 62129454227497) (lf 738678309885607958) (lf 62129454227497) (lf 62129454227497)) (lf 3457381))) (node (node (node (lf 1138699) (lf 139647037456412) (lf 1138699) (lf 1138699)) (node (lf 12819194023) (lf 963864884297777196) (lf 12819194023) (lf 12819194023)) (node (lf 8781587041621250719886) (lf 124805308317708) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1859763) (lf 999903581619077182) (lf 1859763) (lf 1859763))) (node (node (lf 12013756563) (lf 1144026464464650316) (lf 12013756563) (lf 12013756563)) (node (lf 3825655849) (lf 1026922976333217846) (lf 3825655849) (lf 3825655849)) (node (lf 122610110881991) (lf 1022431476434206768) (lf 122610110881991) (lf 122610110881991)) (node (lf 3547567) (lf 1044956072580546622) (lf 3547567) (lf 3547567))) (node (node (lf 156132597514252) (lf 1135001672419213340) (lf 156132597514252) (lf 156132597514252)) (node (lf 55531042021443) (lf 954865383100809274) (lf 55531042021443) (lf 55531042021443)) (node (lf 1585320401457315920) (lf 828750301896310798) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3195205)) (node (node (lf 3825541157) (lf 1026938369496236060) (lf 3825541157) (lf 3825541157)) (node (lf 6107521035) (lf 1144027563506221134) (lf 6107521035) (lf 6107521035)) (node (lf 909355) (lf 990896381692985366) (lf 909355) (lf 909355)) (lf 3506545)))) (node (node (node (node (lf 1335431) (lf 3408255) (lf 1335431) (lf 1335431)) (node (lf 1417387) (lf 126451354222620) (lf 1417387) (lf 1417387)) (node (lf 121509793849485) (lf 1144030862041104468) (lf 121509793849485) (lf 121509793849485)) (node (lf 7584194605) (lf 8191183115727181119514) (lf 7584194605) (lf 7584194605))) (node (node (lf 80999653353768227677749252) (lf 98964972421172) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3691421747) (lf 918833285130797108) (lf 3691421747) (lf 3691421747)) (node (lf 114912791199888) (lf 1022431474555158548) (lf 114912791199888) (lf 114912791199888)) (node (lf 17181769944) (lf 17181671584) (lf 17181769944) (lf 17181769944))) (node (node (lf 954862087049461892) (lf 1135024762768031830) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 855787295844221098) (lf 116554273030198) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 14564384969) (lf 1022435876628267088) (lf 14564384969) (lf 14564384969)) (lf 3375389)) (node (node (lf 10805772432) (lf 6442893340) (lf 10805772432) (lf 10805772432)) (node (lf 56630687899719) (lf 9371972912422530613306) (lf 56630687899719) (lf 56630687899719)) (node (lf 107598678076773038304280612) (lf 990876590349172756) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3375445))) (node (node (node (lf 1613957) (lf 112159246352412) (lf 1613957) (lf 1613957)) (node (lf 103915728511147) (lf 94564442882092) (lf 103915728511147) (lf 103915728511147)) (node (lf 8707854109071898083468) (lf 8486529212276024311894) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8523751535) (lf 828759099197292592) (lf 8523751535) (lf 8523751535))) (node (node (lf 1187857) (lf 117656670355510) (lf 1187857) (lf 1187857)) (node (lf 11363716797751741530132) (lf 927840485325258804) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 12544308436063486623812) (lf 12617777251) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 141304224653501) (lf 120958896963632) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 5972893717) (lf 139646903238752) (lf 5972893717) (lf 5972893717)) (node (lf 8523341883) (lf 125351037239350) (lf 8523341883) (lf 8523341883)) (node (lf 138553297895628) (lf 720658413146783756) (lf 138553297895628) (lf 138553297895628)) (lf 3227943)) (node (node (lf 95119098552483) (lf 1144016568389681180) (lf 95119098552483) (lf 95119098552483)) (node (lf 8486466154191170060422) (lf 9298113888429124780108) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 131407277777095) (lf 6789140490831622602772) (lf 131407277777095) (lf 131407277777095)) (lf 3490139))) (node (node (node (lf 1646727) (lf 125353386082332) (lf 1646727) (lf 1646727)) (node (lf 8707709976289488486564) (lf 918828888426643500) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 131406606508239) (lf 126451354222688) (lf 131406606508239) (lf 131406606508239)) (node (lf 13577312605488510795824) (lf 104466222415934) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14027202705) (lf 1026922978548154426) (lf 14027202705) (lf 14027202705)) (node (lf 846777897163456660) (lf 1135006070466150452) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 1761367) (lf 124809335046180) (lf 1761367) (lf 1761367)) (node (lf 140203773386943) (lf 990899682509619256) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 6107127827) (lf 810742494416699420) (lf 6107127827) (lf 6107127827)) (node (lf 21475295280) (lf 918836585008037946) (lf 21475295280) (lf 21475295280)) (node (lf 6376087631) (lf 990888684440387596) (lf 6376087631) (lf 6376087631)) (lf 3440955)) (node (node (lf 10846928731713944436742) (lf 113257214492700) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 15638012103) (lf 954876376740692046) (lf 15638012103) (lf 15638012103)) (node (lf 15638257865) (lf 103364831658006) (lf 15638257865) (lf 15638257865)) (lf 3457383))) (node (node (node (lf 1812062219) (lf 837764097616855084) (lf 1812062219) (lf 1812062219)) (node (lf 16040583311) (lf 9371909854331165917228) (lf 16040583311) (lf 16040583311)) (node (lf 1712209) (lf 124807187365900) (lf 1712209) (lf 1712209)) (node (lf 8389566549) (lf 936856485370658884) (lf 8389566549) (lf 8389566549))) (node (node (lf 29139004465171) (lf 1026933973664432206) (lf 29139004465171) (lf 29139004465171)) (node (lf 12416622761) (lf 1144016568389681206) (lf 12416622761) (lf 12416622761)) (node (lf 122609976631447) (lf 140752723509296) (lf 122609976631447) (lf 122609976631447)) (node (lf 3227913) (lf 140752253911108) (lf 3227913) (lf 3227913))) (node (node (lf 6375563287) (lf 918833285130780700) (lf 6375563287) (lf 6375563287)) (node (lf 97926681079912863791333380) (lf 8486466146488078221370) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1585320401457315920) (lf 891800696679612430) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3162439)) (node (node (lf 7046897705) (lf 1144031961552699420) (lf 7046897705) (lf 7046897705)) (node (lf 13893198019) (lf 1144027563506270286) (lf 13893198019) (lf 13893198019)) (node (lf 109412288176133264657432618) (lf 140752253534230) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3506547)))) (node (node (node (node (lf 1597579) (lf 3539327) (lf 1597579) (lf 1597579)) (node (lf 1400995) (lf 139646433361948) (lf 1400995) (lf 1400995)) (node (lf 130306960662733) (lf 1135023662652194900) (lf 130306960662733) (lf 130306960662733)) (node (lf 8389501005) (lf 103365100175396) (lf 8389501005) (lf 8389501005))) (node (node (lf 112709673787531) (lf 954862085975212084) (lf 112709673787531) (lf 112709673787531)) (node (lf 3691405347) (lf 1026919677798301748) (lf 3691405347) (lf 3691405347)) (node (lf 5839167571) (lf 1022413882503069718) (lf 5839167571) (lf 5839167571)) (node (lf 140753059381432) (lf 990888686051000356) (lf 140753059381432) (lf 140753059381432))) (node (node (lf 47832447000599) (lf 125353386082394) (lf 47832447000599) (lf 47832447000599)) (node (lf 855786745484361882) (lf 1144030862041055286) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 977398781112287384) (lf 140752723771472) (lf 977398781112287384) (lf 977398781112287384)) (lf 3359007)) (node (node (lf 11208532131) (lf 138546787041308) (lf 11208532131) (lf 11208532131)) (node (lf 98531217785703672605851654) (lf 1135009369001164858) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 128108474179749) (lf 792721505279934484) (lf 128108474179749) (lf 128108474179749)) (lf 3424599))) (node (node (node (lf 581639) (lf 116557158711324) (lf 581639) (lf 581639)) (node (lf 103915460059277) (lf 1144008871808253996) (lf 103915460059277) (lf 103915460059277)) (node (lf 61029271347279) (lf 9372081014206750490710) (lf 61029271347279) (lf 61029271347279)) (node (lf 8523735119) (lf 936845490254381104) (lf 8523735119) (lf 8523735119))) (node (node (lf 3288473613) (lf 125353251864630) (lf 3288473613) (lf 3288473613)) (node (lf 101716973740181) (lf 954862083089530932) (lf 101716973740181) (lf 101716973740181)) (node (lf 119311307530389) (lf 124807858618438) (lf 119311307530389) (lf 119311307530389)) (node (lf 140754468831420) (lf 8191210149419573297200) (lf 140754468831420) (lf 140754468831420))) (node (node (lf 12416393367) (lf 125353251962980) (lf 12416393367) (lf 12416393367)) (node (lf 4228341815) (lf 125351842578486) (lf 4228341815) (lf 4228341815)) (node (lf 69825498701915) (lf 828750301762093068) (lf 69825498701915) (lf 69825498701915)) (lf 3457325)) (node (node (lf 99517413531813) (lf 112156226453532) (lf 99517413531813) (lf 99517413531813)) (node (lf 5436416071) (lf 963882477960216652) (lf 5436416071) (lf 5436416071)) (node (lf 1071984270166999206) (lf 1044938477575929876) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3408225))) (node (node (node (lf 1646725) (lf 8926396444) (lf 1646725) (lf 1646725)) (node (lf 8707709976289488437388) (lf 927836087681400876) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 113813078204559) (lf 1144052852273938528) (lf 113813078204559) (lf 113813078204559)) (node (lf 958515) (lf 14765490336) (lf 958515) (lf 958515))) (node (node (lf 1812111379) (lf 1135009369605242938) (lf 1812111379) (lf 1812111379)) (node (lf 34638307581975) (lf 9371981916323250487348) (lf 34638307581975) (lf 34638307581975)) (node (lf 48934106488855) (lf 1022431475763118118) (lf 48934106488855) (lf 48934106488855)) (node (lf 140203706269886) (lf 140752253812792) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 102264984453258) (lf 927836086473162780) (lf 102264984453258) (lf 102264984453258)) (node (lf 13624713411) (lf 927843783860142138) (lf 13624713411) (lf 13624713411)) (node (lf 8523604047) (lf 720658413281001486) (lf 8523604047) (lf 8523604047)) (lf 3350935)) (node (node (lf 15503515811) (lf 116554273030172) (lf 15503515811) (lf 15503515811)) (node (lf 14564335817) (lf 963883576398102606) (lf 14564335817) (lf 14564335817)) (node (lf 1049465172316979368) (lf 972865490509299734) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3457387))) (node (node (node (lf 11476770955) (lf 94564040146949) (lf 11476770955) (lf 11476770955)) (node (lf 1071961176328683662) (lf 94565516918828) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 62127843434513) (lf 1022435872064864268) (lf 62127843434513) (lf 62127843434513)) (node (lf 7852433461) (lf 936857584882286662) (lf 7852433461) (lf 7852433461))) (node (node (lf 46732801155093) (lf 1026937272199315540) (lf 46732801155093) (lf 46732801155093)) (node (lf 11585104751532957909034) (lf 112156226453558) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 999917878962176150) (lf 140752723574840) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3178765) (lf 999920077514719312) (lf 3178765) (lf 3178765))) (node (node (lf 4228046863) (lf 98962086723612) (lf 4228046863) (lf 4228046863)) (node (lf 125907840311491) (lf 1026922976333479994) (lf 125907840311491) (lf 125907840311491)) (node (lf 811075) (lf 1044923084010487822) (lf 811075) (lf 811075)) (lf 3342663)) (node (node (lf 15637749927) (lf 7516930076) (lf 15637749927) (lf 15637749927)) (node (lf 44535388921869) (lf 1135020364117442638) (lf 44535388921869) (lf 44535388921869)) (node (lf 1941675) (lf 828750302701617178) (lf 1941675) (lf 1941675)) (lf 3449251))))) (node (node (node (node (node (lf 286739) (lf 3416479) (lf 286739) (lf 286739)) (node (lf 15637815465) (lf 7516979228) (lf 15637815465) (lf 15637815465)) (node (lf 12249124497688531386380) (lf 8412679184486756958292) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1859755) (lf 936836693758705690) (lf 1859755) (lf 1859755))) (node (node (lf 11476885643) (lf 1035922481221517356) (lf 11476885643) (lf 11476885643)) (node (lf 7583703081) (lf 1026915280557473836) (lf 7583703081) (lf 7583703081)) (node (lf 62128917192777) (lf 1022431474152505358) (lf 62128917192777) (lf 62128917192777)) (node (lf 7986798647) (lf 999913477223727184) (lf 7986798647) (lf 7986798647))) (node (node (lf 83418980840616371656237060) (lf 1144030862041055239) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 105016045559987) (lf 1144026463994478646) (lf 105016045559987) (lf 105016045559987)) (node (lf 53332287348821) (lf 1044959921273897028) (lf 53332287348821) (lf 53332287348821)) (node (lf 3211535) (lf 140753059414120) (lf 3211535) (lf 3211535))) (node (node (lf 1288081174635429910) (lf 1135006070465789980) (lf 1288081174635429910) (lf 1288081174635429910)) (node (lf 7822338331541218279556) (lf 1026922976333529146) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1859747) (lf 990893082621181966) (lf 1859747) (lf 1859747)) (lf 3359055))) (node (node (node (lf 106501) (lf 98964972404764) (lf 106501) (lf 106501)) (node (lf 1417261) (lf 9371756731943835041836) (lf 1417261) (lf 1417261)) (node (lf 130305886822541) (lf 1144030862041284692) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906676909) (lf 792724804620124198) (lf 15906676909) (lf 15906676909))) (node (node (lf 918828891447050372) (lf 98964972896308) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12550824099) (lf 8486340042399976734772) (lf 12550824099) (lf 12550824099)) (node (lf 14295916691) (lf 1022439171270885398) (lf 14295916691) (lf 14295916691)) (node (lf 2072701) (lf 1044938478649671716) (lf 2072701) (lf 2072701))) (node (node (lf 963853893275631750) (lf 138547391594586) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 103916332548268) (lf 1144031961552699446) (lf 103916332548268) (lf 103916332548268)) (node (lf 104576584825607806998102042) (lf 17181728988) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3424547)) (node (node (lf 8338730055520019054755) (lf 963872580610506780) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 127008023060679) (lf 927853680941187148) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892455) (lf 891800697082265620) (lf 1892455) (lf 1892455)) (lf 3277145))) (node (node (node (lf 204817) (lf 6040027141) (lf 204817) (lf 204817)) (node (lf 130304812916909) (lf 837764095133827116) (lf 130304812916909) (lf 130304812916909)) (node (lf 100949364644900102929465414) (lf 1144039658134208602) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2089199) (lf 103366442352696) (lf 2089199) (lf 2089199))) (node (node (lf 11879456911) (lf 139646903238710) (lf 11879456911) (lf 11879456911)) (node (lf 103916265447573) (lf 963869283820683316) (lf 103916265447573) (lf 103916265447573)) (node (lf 119311307415701) (lf 127558583844968) (lf 119311307415701) (lf 119311307415701)) (node (lf 14093884496544902529086) (lf 999920075367235632) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12416458905) (lf 138547391594608) (lf 12416458905) (lf 12416458905)) (node (lf 17047216314) (lf 138546787516470) (lf 17047216314) (lf 17047216314)) (node (lf 69825498701903) (lf 936836692819181580) (lf 69825498701903) (lf 69825498701903)) (lf 3522869)) (node (node (lf 8412490009117514285188) (lf 1144026463994478620) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 7047028805) (lf 1144026463994593356) (lf 7047028805) (lf 7047028805)) (node (lf 57731273498665) (lf 720660612841160726) (lf 57731273498665) (lf 57731273498665)) (lf 3375461))) (node (node (node (lf 1646745) (lf 139646432673797) (lf 1646745) (lf 1646745)) (node (lf 12819243151) (lf 954857685445673004) (lf 12819243151) (lf 12819243151)) (node (lf 131406606491791) (lf 9372081023002843512934) (lf 131406606491791) (lf 131406606491791)) (node (lf 679987) (lf 936853186835775550) (lf 679987) (lf 679987))) (node (node (lf 10403111059) (lf 1026932874152804428) (lf 10403111059) (lf 10403111059)) (node (lf 1515577) (lf 963872580610506806) (lf 1515577) (lf 1515577)) (node (lf 122610110882003) (lf 124807187660848) (lf 122610110882003) (lf 122610110882003)) (node (lf 3260675) (lf 990906279982137406) (lf 3260675) (lf 3260675))) (node (node (lf 102264984453258) (lf 1026915279751708700) (lf 102264984453258) (lf 102264984453258)) (node (lf 8338874188302428700867) (lf 954865381624414266) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 17047478478) (lf 738678309348737038) (lf 17047478478) (lf 17047478478)) (lf 3547567)) (node (node (lf 3825541159) (lf 1144030862041055260) (lf 3825541159) (lf 3825541159)) (node (lf 6107537483) (lf 9371909873022863589454) (lf 6107537483) (lf 6107537483)) (node (lf 909411) (lf 7305658333195195957270) (lf 909411) (lf 909411)) (lf 3441009)))) (node (node (node (node (lf 1335429) (lf 3539325) (lf 1335429) (lf 1335429)) (node (lf 3959791659) (lf 125351842578460) (lf 3959791659) (lf 3959791659)) (node (lf 114912724082829) (lf 1035944469373599828) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584194661) (lf 1044923084815794202) (lf 7584194661) (lf 7584194661))) (node (node (lf 42333143932939) (lf 1144008871808172037) (lf 42333143932939) (lf 42333143932939)) (node (lf 11879686289) (lf 9371981911925203976236) (lf 11879686289) (lf 11879686289)) (node (lf 114912858316945) (lf 1022413882368851988) (lf 114912858316945) (lf 114912858316945)) (node (lf 17248886969) (lf 140751985180760) (lf 17248886969) (lf 17248886969))) (node (node (lf 810731505810817156) (lf 1026938371710943318) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 103916399648923) (lf 113257214492726) (lf 103916399648923) (lf 103916399648923)) (node (lf 12691760790363645214744) (lf 124809335324742) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3277077)) (node (node (lf 10805772432) (lf 116553870131228) (lf 10805772432) (lf 10805772432)) (node (lf 8412670172896167501956) (lf 1144016568389992506) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 57731139018789) (lf 1153043559927758862) (lf 57731139018789) (lf 57731139018789)) (lf 3490127))) (node (node (node (lf 1155205) (lf 102263507337244) (lf 1155205) (lf 1155205)) (node (lf 11068532859376786292748) (lf 954857684640120876) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 8707800064226900869260) (lf 1144031961552732246) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1135037413527748780) (lf 120957420437542) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 13892722831) (lf 112159112134710) (lf 13892722831) (lf 13892722831)) (node (lf 29140480991253) (lf 7896125296833490157620) (lf 29140480991253) (lf 29140480991253)) (node (lf 1744981) (lf 124805711134758) (lf 1744981) (lf 1744981)) (node (lf 208915598884972) (lf 8560081975002093977638) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 3825410071) (lf 138546787385349) (lf 3825410071) (lf 3825410071)) (node (lf 1564735) (lf 7516930102) (lf 1564735) (lf 1564735)) (node (lf 16913244372) (lf 720654015100207116) (lf 16913244372) (lf 16913244372)) (lf 3309861)) (node (node (lf 55528894341157) (lf 1035930175722176540) (lf 55528894341157) (lf 55528894341157)) (node (lf 127008023109831) (lf 954875277229064268) (lf 127008023109831) (lf 127008023109831)) (node (lf 108203214782563847118798886) (lf 999887088139354132) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3391835))) (node (node (node (lf 1187975) (lf 8926265372) (lf 1187975) (lf 1187975)) (node (lf 130303739076749) (lf 7822338316140471222316) (lf 130303739076749) (lf 130303739076749)) (node (lf 122609573945543) (lf 139646433362010) (lf 122609573945543) (lf 122609573945543)) (node (lf 62129454063665) (lf 999900283084193848) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14026940557) (lf 963872583764852794) (lf 14026940557) (lf 14026940557)) (node (lf 846777897163571348) (lf 1144013269855060020) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 972894631594852500) (lf 124807187562532) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 141304358887647) (lf 999902483718062136) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 3959660571) (lf 139646433361927) (lf 3959660571) (lf 3959660571)) (node (lf 21475344440) (lf 7822338323837052616762) (lf 21475344440) (lf 21475344440)) (node (lf 69825364451415) (lf 1044923083876270092) (lf 69825364451415) (lf 69825364451415)) (lf 3309881)) (node (node (lf 1368103) (lf 113256140750876) (lf 1368103) (lf 1368103)) (node (lf 13490512069) (lf 9371972922318135263308) (lf 13490512069) (lf 13490512069)) (node (lf 13282128667113555558440) (lf 747685509140365334) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3506533))) (node (node (node (lf 1006739467) (lf 810742499852582956) (lf 1006739467) (lf 1006739467)) (node (lf 12819193999) (lf 963864884700430380) (lf 12819193999) (lf 12819193999)) (node (lf 8781650092566125297806) (lf 1022407284762116108) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1728691) (lf 1044939577892864062) (lf 1728691) (lf 1728691))) (node (node (lf 14161240211) (lf 1144026463994478599) (lf 14161240211) (lf 14161240211)) (node (lf 3825655833) (lf 1035930175722176566) (lf 3825655833) (lf 3825655833)) (node (lf 122610110881943) (lf 1022435874480783408) (lf 122610110881943) (lf 122610110881943)) (node (lf 3383707) (lf 1153043563148984382) (lf 3383707) (lf 3383707))) (node (node (lf 156132597465100) (lf 1144008871808172060) (lf 156132597465100) (lf 156132597465100)) (node (lf 55530505183301) (lf 9371900854828492554298) (lf 55530505183301) (lf 55530505183301)) (node (lf 1585320401457315920) (lf 103364831592462) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3227973)) (node (node (lf 7046766629) (lf 1035945568885194780) (lf 7046766629) (lf 7046766629)) (node (lf 13893214411) (lf 1026933971449806926) (lf 13893214411) (lf 13893214411)) (node (lf 811083) (lf 1153029266813255702) (lf 811083) (lf 811083)) (lf 3359091)))) (node (node (node (node (lf 1597575) (lf 3441023) (lf 1597575) (lf 1597575)) (node (lf 11611234467) (lf 1135033558256893980) (lf 11611234467) (lf 11611234467)) (node (lf 121510062301381) (lf 1026937269984690260) (lf 121510062301381) (lf 121510062301381)) (node (lf 8389501029) (lf 1153035864151556122) (lf 8389501029) (lf 8389501029))) (node (node (lf 81000833945388945089052676) (lf 837768495663366196) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3959857203) (lf 954862082686631988) (lf 3959857203) (lf 3959857203)) (node (lf 114912791167120) (lf 1044959918052671508) (lf 114912791167120) (lf 114912791167120)) (node (lf 17181769912) (lf 140752387833950) (lf 17181769912) (lf 17181769912))) (node (node (lf 954862087250813060) (lf 1144031962022789206) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 855787295844221082) (lf 116554675683382) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 14564384921) (lf 124809335406672) (lf 14564384921) (lf 14564384921)) (lf 3391773)) (node (node (lf 10805772432) (lf 125351036895260) (lf 10805772432) (lf 10805772432)) (node (lf 56630687883331) (lf 1035930176393625658) (lf 56630687883331) (lf 56630687883331)) (node (lf 107598382910851810972958756) (lf 1153006176934510612) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (lf 3424597))) (node (node (node (lf 122887) (lf 113254932381701) (lf 122887) (lf 122887)) (node (lf 97318390292621) (lf 1026915279751790636) (lf 97318390292621) (lf 97318390292621)) (node (lf 1695823) (lf 9371972927815693402198) (lf 1695823) (lf 1695823)) (node (lf 7584211023) (lf 103365905481776) (lf 7584211023) (lf 7584211023))) (node (node (lf 1140973581) (lf 8926216246) (lf 1140973581) (lf 1140973581)) (node (lf 11363716796102272647188) (lf 927840485727911988) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 12544308434414017740820) (lf 15235252384) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 141304224522429) (lf 140750106263600) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 5973155865) (lf 139646433230855) (lf 5973155865) (lf 5973155865)) (node (lf 516151) (lf 7516979254) (lf 516151) (lf 516151)) (node (lf 1826911) (lf 1153003977374351372) (lf 1826911) (lf 1826911)) (lf 3309863)) (node (node (lf 99517413499043) (lf 927853678659469340) (lf 99517413499043) (lf 99517413499043)) (node (lf 8486466157489772093574) (lf 9371900864724097204300) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 128108608413863) (lf 990893083023835156) (lf 128108608413863) (lf 128108608413863)) (lf 3539291))) (node (node (node (lf 1187973) (lf 126452763508764) (lf 1187973) (lf 1187973)) (node (lf 8707655931444491223180) (lf 8412634126500250615852) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 122609573945487) (lf 1144040757645852768) (lf 122609573945487) (lf 122609573945487)) (node (lf 13577312604388730732592) (lf 107764757299268) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 7674638256168252850316) (lf 102262098051077) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 34638441930775) (lf 1144013269855109172) (lf 34638441930775) (lf 34638441930775)) (node (lf 52232775721031) (lf 1044959919126413348) (lf 52232775721031) (lf 52232775721031)) (node (lf 140754603065566) (lf 990910677626060856) (lf 140754603065566) (lf 140754603065566))) (node (node (lf 6107389979) (lf 94561624227868) (lf 6107389979) (lf 6107389979)) (node (lf 4765294659) (lf 8486421110491804434490) (lf 4765294659) (lf 4765294659)) (node (lf 8523604059) (lf 7231952416195958210572) (lf 8523604059) (lf 8523604059)) (lf 3473723)) (node (node (lf 10847144904496058220550) (lf 1135020364117164060) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14027399365) (lf 954876377143345230) (lf 14027399365) (lf 14027399365)) (node (lf 15638257833) (lf 855771900197453846) (lf 15638257833) (lf 15638257833)) (lf 3309929))) (node (node (node (lf 2885902347) (lf 837764092583575559) (lf 2885902347) (lf 2885902347)) (node (lf 1071961176731369638) (lf 94564443177004) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 53331750412365) (lf 1022424876948422668) (lf 53331750412365) (lf 53331750412365)) (node (lf 8389566517) (lf 120959433703492) (lf 8389566517) (lf 8389566517))) (node (node (lf 46732801122323) (lf 113258624057422) (lf 46732801122323) (lf 46732801122323)) (node (lf 12416622745) (lf 927853678659469366) (lf 12416622745) (lf 12416622745)) (node (lf 118211661586583) (lf 124807187726392) (lf 118211661586583) (lf 118211661586583)) (node (lf 3260681) (lf 1153035867104346182) (lf 3260681) (lf 3260681))) (node (node (lf 4228079631) (lf 927840484519739420) (lf 4228079631) (lf 4228079631)) (node (lf 97926681115941660810297348) (lf 963872582355566650) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 193520556769360) (lf 936836692953399310) (lf 193520556769360) (lf 193520556769360)) (lf 3211591)) (node (node (lf 11342766245) (lf 6443188252) (lf 11342766245) (lf 11342766245)) (node (lf 13893197963) (lf 1026933972255146062) (lf 13893197963) (lf 13893197963)) (node (lf 1958125) (lf 1153043560464629782) (lf 1958125) (lf 1958125)) (lf 3539315)))) (node (node (node (node (lf 1335443) (lf 94560953008133) (lf 1335443) (lf 1335443)) (node (lf 1532075) (lf 1144052852273938460) (lf 1532075) (lf 1532075)) (node (lf 121510062301325) (lf 1144030862041153620) (lf 121510062301325) (lf 121510062301325)) (node (lf 8389500973) (lf 855774099891798052) (lf 8389500973) (lf 8389500973))) (node (node (lf 112711552835723) (lf 98964972716084) (lf 112711552835723) (lf 112711552835723)) (node (lf 3691405331) (lf 98963563135028) (lf 3691405331) (lf 3691405331)) (node (lf 6107603027) (lf 1022425977131155478) (lf 6107603027) (lf 6107603027)) (node (lf 1024123) (lf 1153018272636338212) (lf 1024123) (lf 1024123))) (node (node (lf 5838921751) (lf 7516930053) (lf 5838921751) (lf 5838921751)) (node (lf 103916399665325) (lf 117653784674358) (lf 103916399665325) (lf 103916399665325)) (node (lf 12765696389844703002698) (lf 1022439175700070488) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3408159)) (node (node (lf 11476967587) (lf 139646432886812) (lf 11476967587) (lf 11476967587)) (node (lf 98531217821732469624815622) (lf 1144016568390123578) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1062977070778040516) (lf 828750302298963988) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3490135))) (node (node (node (lf 1171591) (lf 117653515763717) (lf 1171591) (lf 1171591)) (node (lf 103915728511141) (lf 7600896322462261133356) (lf 103915728511141) (lf 103915728511141)) (node (lf 52232238784527) (lf 7516979290) (lf 52232238784527) (lf 52232238784527)) (node (lf 17114718439) (lf 120958091526192) (lf 17114718439) (lf 17114718439))) (node (node (lf 5435957261) (lf 125351036895239) (lf 5435957261) (lf 5435957261)) (node (lf 103915996995749) (lf 954862083492184116) (lf 103915996995749) (lf 103915996995749)) (node (lf 121510330785989) (lf 124808529707088) (lf 121510330785989) (lf 121510330785989)) (node (lf 140754468700348) (lf 8560145030894435418160) (lf 140754468700348) (lf 140754468700348))) (node (node (lf 14563877015) (lf 1135032459349426276) (lf 14563877015) (lf 14563877015)) (node (lf 69823216705591) (lf 1135032458745249846) (lf 69823216705591) (lf 69823216705591)) (node (lf 6510338139) (lf 103364831576076) (lf 6510338139) (lf 6510338139)) (lf 3309873)) (node (node (lf 125905692598437) (lf 112156629106716) (lf 125905692598437) (lf 125905692598437)) (node (lf 5973286983) (lf 9298122895628379537484) (lf 5973286983) (lf 5973286983)) (node (lf 1044962122311188646) (lf 1153025968144105492) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3440993))) (node (node (node (lf 1253521) (lf 7516422151) (lf 1253521) (lf 1253521)) (node (lf 12819243179) (lf 8412643133699505373228) (lf 12819243179) (lf 12819243179)) (node (lf 122609439694991) (lf 9371981942711529554020) (lf 122609439694991) (lf 122609439694991)) (node (lf 974947) (lf 122058408460382) (lf 974947) (lf 974947))) (node (node (lf 10134659219) (lf 1144016568860000314) (lf 10134659219) (lf 10134659219)) (node (lf 65425170161703) (lf 1144013269855240244) (lf 65425170161703) (lf 65425170161703)) (node (lf 52232641372183) (lf 124809335062566) (lf 52232641372183) (lf 52232641372183)) (node (lf 17249067261) (lf 882809993186279486) (lf 17249067261) (lf 17249067261))) (node (node (lf 10403070090) (lf 954857684640038940) (lf 10403070090) (lf 10403070090)) (node (lf 14161584323) (lf 927843784262795322) (lf 14161584323) (lf 14161584323)) (node (lf 140202699579599) (lf 7674521152677973508110) (lf 140202699579599) (lf 140202699579599)) (lf 3375425)) (node (node (lf 1035920284480454790) (lf 116554675683356) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 15638077641) (lf 8412679181188222074958) (lf 15638077641) (lf 15638077641)) (node (lf 909421) (lf 120957017702422) (lf 909421) (lf 909421)) (lf 3539307))) (node (node (node (lf 13624254603) (lf 94566926204972) (lf 13624254603) (lf 13624254603)) (node (lf 1450033) (lf 1144008871808548908) (lf 1450033) (lf 1450033)) (node (lf 53331750395977) (lf 124809334849548) (lf 53331750395977) (lf 53331750395977)) (node (lf 8523800679) (lf 120959567921222) (lf 8523800679) (lf 8523800679))) (node (node (lf 46732801187861) (lf 116557158940756) (lf 46732801187861) (lf 46732801187861)) (node (lf 11585104751532957909018) (lf 112156629106742) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 972895731106496662) (lf 124807724630084) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3195149) (lf 140752254009424) (lf 3195149) (lf 3195149))) (node (node (lf 6375530511) (lf 98962489376796) (lf 6375530511) (lf 6375530511)) (node (lf 125908377182403) (lf 1035930175722438714) (lf 125908377182403) (lf 125908377182403)) (node (lf 811043) (lf 140748226936846) (lf 811043) (lf 811043)) (lf 3375437)) (node (node (lf 11879653541) (lf 138546787336220) (lf 11879653541) (lf 11879653541)) (node (lf 44535388872717) (lf 1144027563506401358) (lf 44535388872717) (lf 44535388872717)) (node (lf 1958115) (lf 103364831690778) (lf 1958115) (lf 1958115)) (lf 3187075))))))
set_option maxRecDepth 524288 in
private def p33535 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ac678b86750d61414e180875b0a4d414615482a71fc93c363238f0ca09f1a8c14d81571e3a14843adc75b0ece1eda826c63f0db1412e352833f1eb93d167a287ac8f3b1ff43ce478f8f8a1e3a824c0d500d5411e3b3875a8fab1fac3ea4f058a0e3c127dac6a5067e3ed2363c6a10d8e198c17e50458f7a15c2821cf491005410635283311f693d6e352833302ae40e417f85f31eb540fe25085390a3d40f635281570a7e148a81dc0d5093201a4148503986663c5281bc66d0c1540d60c88cc8a067201c3de503190061e1e4098786a05f19fc31c86c4a05b031c059502b873216b27edc7c31fb540a61f7842a8def1bdc026474f8f721d3a813c4a109c51bbe37787389023204436250258c6a1b123eec7dd0be9408e1cc8efa8dd31ba44024fb788f21952408c6a31022205437786e910061ebc7db85e30d5d3f2635183e70c3a3f22810c21f0c15407e1c2842aa03b0d1480dc6470db940663af8350a02f0b9c1aa501590261eb27edc6a30a4614842f58fdaa0271adc74b46cb8d421b2a808c06300ce063a807c63d0d9540360c88e96a0170d44804c805100e1d82803cf450f0d3d7634186c88f871a7c40888150dde1ba440187af1eb91bae37587c2a00b039c09550038c6a3d52800c7ad0dde3ffe3dd85729ffb141c2714fef8c3e3fbc3624ffb894a129c0124ff98c3a1aa27fbc3f707ea0092354c6a10d523ebc7fac6a10cfe18e436345b38af616ca7f9c5830c820ebc2e04ff187de3f327f7cfaf0d5d3c361a286d88fb31bbc3ec85f48f6b1ed47868f549fdb1bac3da4feb8c3a3fa62a986a11fd21aa440186ef0f5a20447914fe98aa60fa431e86a10cb2196c36284950a3d3f9e40387ae9fcb0fcc1f88024892b12543d74fe38042057a7f0c67106cb02241b280ef00493f7e191862b04a93f7614286529f733ee440b4fdb8cc21b127ecc5850b0e00927ebc6810ab21b127eac80b0f071fac3c14fd38ca63f4640288070fc93f3e78887e29f9b18b47c54fcb87ce1a847e4c8150dd21ebc40886ef10061aa432d851e9f8f18d47e2c6a10d8d3f0e14286549f8318943054fbf8b02188c2d04fbd843e09ea7ddc5810c4e3e2a7d7cfaf10213ee63fe87d28fb71f6c2fa4fb78d46147c32d86ac9f6b0a6c17e46c58d421b127d9c7ad10261dfa7d8c7ad1f5f204c40146f78fc21bda7d6c35b07653eae01981f7033a07227d4c0d1032d028e017824501453e9e07280e30ce13e9615083149f4719bc27d4fa189ce19c27cfcf9f1c6a07d47214f9f83e207cc7284f9d879a0f247444f9b8062050c0354f998b6e0f547bf45b98b0616e43054f97833a071a7cac04506c20fbc1d84f938b0216141c44f8d9f1a39e41e18e889f2332f41de8cbe9ce739cc74083bb1cf139ce1e083c71ce53e3e22d836107613e361e583c71ce90ee622d83b89f1708643054f898c82388e1f7860a9c33386471881e31c4538660f481ef1c313dfe0218f7e9c3707cc0f78e1a9f0f010c0fd806a9f0b03840874f838c8e0d1a7c0c0e10286043a7bfc1df00460ed27bec3d1089e125a7bdc04507aa01aa7bcce990c9e3a2a7bbc24505213dd62c186709ee7092c7b34f71858a0be27b7c0e10592043a7b6cf67014a18b412a4f6b861605727b4c0cb03193d9e01780a28e5720043954f6383ee3d8a7b2c14703293d8e021819d03bd3d86744868f1d151dd63ff87748ea71d4c403871e9ebf1a7c3a887590dde1bac40187b51ebb1484291865b0d63178c3584f5b8cce14927acc21904b6095418d807b019a02927abc6230d793d56350868306861b327a9c3df00d53d463f987fd0ea93d3e06f81149e9b017c28e4f4b8c9211ca7a4c8130ea13d1e79a856c9e8b204c3dd44958dd22052248c49100c612527a1c4770ae53c962bc867b0c363c927a0c2e9069d3cfe15082d29e7b16042cf4f3786323c9e2fe86c09e471a8431e83e90d8a198428f4765903a0d44376c6ed0ec93c861ec86949e3b055c1824a1598ca152c50a87af0dd2205478e8f26942b3194791854b0d42285424d86610cce064419d8cb70d92204440a86ef0dd21d7c3a9834f1e422e5c33882a116860ba456d4f359e221eea50aca1518ca152c3508f37172e053c79a4f379e46319419d854b1e4e2044377875f18ca1a841a7821f16860ba479b4f3b8322397279cc11f030d3cde56d82a10636053479ac52118913c8679082fe9e67070c798c581070a1692797c6770c3e1aaa791cc651e3a31943508f23172e3cbc377875f10063cc463186ad0d5e19dc30f8adb063e2a32798c32115b60d3c1748b429e5f2044632854b1e4f1a84364868316853c8e7918c631e4e2852796c6a10d921b2c32c85df0d553c7e17f865d1e3d3c9e2a586a1029e3c9c37788030d5a196432e86c905fe3cae40a8f29900e1d4a793c6a10ea2204417f86630d913c8e3508f230ea61d6437486eb102a1ed42a586a10d921b2c33085eb142a053c2938c489e4b06bc2cc4f239e420c0417f820f052e2a341928ada9e43053c50a4f1f860217943554f1d86862d0a78dc6a10f5a1ebc37786e91006205435485df0d893c6610f83148fb7201c3ed4f178d46127c28f4f158d46055c1804f138ebe3c4640988109e1f187c3574f0d8dd6206a0c9c09302d906460c8805f03250ee61b083b89e1715041f28399088d3c2602f80650521) (ReplayFast.packedGroup 6 0x16042cf48018d0a40aa3ffc6111f951ff62a98f228ff71a9478e47f98c763c2a3fbc40d21dd1fd62bd90ec8fdf15ec84147eb8d423b823f4c6a520ad1f86351903e8fbf1a7c78747dd8d423d723ebc1431edd1f2e1008f708f9301ec7b547c5819a3dda2d8c57b0b610c0635283008b2715e42c94101805204022d6c57b0b5906ce01581b2836300ac0d84375805a0dd21b9c02d06e50dde01683768133009c04c4095804e025204bc027012d026e013809a824300e40904105805204120ebc03b03ad076601d81d883ab00ec0ea41078052041a1bcc02d06f1076e01d81da820700a4081439d807a0e721cfc03d073d0e6e01e839a874300f41d046c98d421b222d7c57b0b5d1c5e40387168f03201c3c04793900e1f22392c8130e491bee40986fa8df3204c37c471d90261c72004c7e100111c0e3f087028ef31f843c946e58ff21b923b7c7f90edd1cd63fc87348e1b1fe438647678ff21de23a3c7670e8d1c8e3b387228e371d9c38d43598f8a0d623cfc7c50f3d1e6e3e2879a8f0b1f143c247218f8a1c8238cc7c50e311ee63f587dc8f571fac3f4419b8ffa066a3a1c7fd0e851e5e3fe87968ee71ff43e5475d8eba1dca3bec75d0f551db63ae877c8d171ee4345476b8f721f5a39fc7b90e7d1cde3dc87368e5f1ee4397476990021db2371c7ff0dc51cce3ff87328d171fec34546698fee19a2393c7f50cd11c963f786688beb1f7c2fa43598ed60d6237dc76906b1066e393819a8df31c940cd404d8df60132379c6f900991bc6379804c8dcf1bc402640098dce0022372c6e5001144061b886190cf21024046825b035216623d7c5570682055c17f86670d420c042f986630bda1b3440a88070f5e149a807c6a1201d0bf635282fc860b1a9418242ff8d4a0bfa181c6a506051abe34f86ae8d9b1a8436645238d46148a293c6a30a4d147e351851e8a431a8c29045258d4614922cac5790b29165e2bc85968b3315e42cc50e7807e439a83bc04120ed40b601f902c814703340514fad808a3eb27efc2191fbd401602090049faf18f47eb43b9808a0ee27c7c0451f1d3e5e0fb8f969f0300c47c04f9983fa3e627c2c0311f09077e02181de876b01141da43b3808a0eca1d8c04507610ede02283b6838f00cc0e340a7805e029a052c02f0149069e2c381a686cf16141b3411580620452088c0310221043e018810e8b83160c2e04f4f80623d3a093c041024d04ae020812a8253010409440b3807e02ca054c02f0151044e0188112824b010409241178062045a2d0c5810b41168e2c085a28b7f160c2df45bd8b0616f22ddc5830b75071601981c4839b00cc0e641c9806607220e5c03303950e2601a8388870f00d41c3438d806a0e321c5c03507150e3e01a838e9e5f1a7c79745a58b021692875c03f21d5432e01990ca9f2700d47c950ff82ae3d7c78a50fd83223912371c6e3001143ee1da858506c619c287ccd351b2205a46e350f78ce203c487850f58c0e0894111867121e712a42558024a1e3181c302808b1fb143be2258492a1db18e42d750eb8192113487350e9842a032406782791ec6095a1b0c66d0cde0aa4153860b09fe3fdc1b083b2a1cf021405950e58c3606bc11650e38b0e181c0e48256a1c3146c34c459f9e42167a86fc5130d31437673b858f1c4141d600e83f720e9436e25184cea1b305240cb50d7827e04f434c50d58a2e13fa869c6950d2e052c17c50d1897e19c2867c3ef08dd433628b85009b4f36a46ad843b1b4d432e0298015039143266b28d2f02d2356a863cd731bb205c470150c59c16377c0b88d78a0670044009815e900b146434a4751a0662012377c6ef0ea1430e33986170d571a7c35550c186720cd445650bf86761aa285ec2b3045a42ee3a2873d8fd61cf285cc33910e142de3a58808a16b0fa478b50b382d232a2858c03100663cfa857cf13069d1ab634f86aca15b36cc0b48d50a15708d430550a99b6635440b48e109dc312842a785209dbf3b7c770478d8fd61e3276fc58f1dbd429e2a786c4a14b34fc0b48dfe9b4b00c401780351b4a350c0b48e02a147203c376834ca14313a4338509f839e09da84bc1af212d427602c909b80ae065a84cc2ab0ce1425e30d85790cf60a541748595212b0acc3e6c7cd0fd61d12849c20f208142463e587fd0e75423e14a82e905c13d467a88668a11b06bc667508b83c6338283dd07b009942267a4875e8f5b1eb440987bb0ad91f4e7d984008f171f4c3fe878aa10f144c27d50858fd61f32056c0370159420e31c85ac8deb1fe437a804ca0bf417c0265069809a41a40d850818ce6185c2bc82d103521654355907f8f961ff4404507d8faa1eca3f8c8070fe219a2478c43b09ba23c2385c8010e1541ee37f86f297cf41ec29c853b0a7a2f9a83dd07b17ea1534619507b8a9e154c5ee507997d215646155077827e049283ac3b508e541ce33f868716951d2e3fe874aa0e319ec3f9c7fd0fe619a23d2c7f90f491c163ff8704a0df19fc31c84ff09fa14dc1c886cd1f7216b237fc8010dfd41b61ee8694923b247448d806aa0d701340d990698e561bca833cf290e9141960698196a0bf417c37a506381a23d92830c7a520bf1fe43c8472d8ff21cb282ec0c900d5416e789834ca0b3052c03541638a2614ba0b0c1630032058282bc20f06014156097813709c5)) (q (ReplayFast.packedGroup 6 0x165451c862b0d7a0c940b582af153d46068878b03133605440c98a390c561af419182ff15e145fe31185d30d761a542618f3ca2fb170c1c885baa2f7174c8ba514187de18a4305914113361d640a891799fda14828bbcfaf0d5545d632185baa2e706840e2517186b60ec2886d11f08ee4434406516f8d5645b682182fea2d70dc425a840122d31e0c3cc51658c7e0f4c1f085baa2b3128c265514b860e0d1a88bc38909950e9e2cf85670ac618fc88b83a70baa16ea88bc5670ac62c3c2cf904d065e2cdc59783e90b06445c8ac8b470d2a1a642e982e722ca2c6c2518671225a0eb48a551658a6e43fc3db86ed069d456629b859f22ca13cc8ac5167901a1aaa8acc6a30b061a5434c86710b86175c2e9915905262cf42bc86170ce61aac4058809100642143f990150b26127c81e836916362bc426782a102860be28b2c59f0c7e14dc2c185bb0ba62cf430b86730d56200c80a90ff0a3e2c6c24d912d21bd445e2cf863f09da16ec3499116a297443c1c484cf028645267d39143857a043a896c67109fe03a47b050399fce147a782c675223d167e59b8fcb0b3e3c140338063031e3a5a7bdc3730eba01325a1c8151fce42d2402c6230d75167e5a1859f168e3c1459b806702522c9429b806900c6230c597914b20722c6c28c8804968714dc7828b431ef6157c5a48b2f205e20547f388c3204644b27bdcf050b3e2d1c46190231636145434a85d9167a19e42e185370ace43fc3d990851ef61834314859306e22c0a7bdcb2f229601a403380630d7a065466491488b3f3c14033859f164a04a48a18b1b0a3201a40338063118620164028f7b032a458e7478e8309ba37928a1cb370b3e450c592459f8a6e3c145a188c320462c6c33a859f0d56200c80a8f1121fe40bc5a4459f8c1a185c59e85d90b3d408e28a806900ce018c25188051ef60f6c81143838c4a0e0c79e51618fe220528afc21f04f91c9e7f68726a2bb188c79e5039894201a4033850722ba0be4190832515e228e40ab820f0a421d6c81c515d9eae1af459e86290cf22c0c841c3712105452e34b83e10d31408e26784ff01be04927b0c13d02493c1659b8fcb1ec23c1489b90231691448610485dc9ec33c147b08b490a6e408e5a1902f103a1bb4173833b069d3d867b08b25166e14dc78282e70ac6191436c832f22662d1c8908065028e052c17b90d30bba3a3c283834f16361d847f39022a2432cdc7b08b250ac644cc5a38b430d0a04a48a591210a3944e628390449ec33c1459b915d168e157c58791391636144c887869509222c0c2e1847703223d8289ccb371e0a14dc2af8b0f165e45745a390ff202a1eec2b9857108ee141458186950c5208242ee86bd0b0245244cd819102860bdc89c8db2a2bb2cbc2af9131961e0fa429b913122b73fb480a880d0f761f7c2b98a3908ee2c0c31686ad0cee19d43398a9f16363ccc59e51598cc2196488c851ea2af3c248aac20505f1454e37981d58e6e07528a8c79d0f61453e0a1810ea29b444c291514b964a04a47828b2f0d2a08242ee8f570c461f2c2d282f91fde0c8457881610322055c6e38e0509ba3822890d10f1606141459b85370c8a2cbc36c84a122760cbc3d887b7202a1e7438d87230f7613841c8856f08ea3c345788157031202ac23685fb22414526587853707d20be419082b9064a2bc43388a390666055c107849b1eb9451e7d3810ea0a718648295083a1063dc289fc1c30599438630f86aa9e0b44fc5928b371f963c148708b2f163612848a2c507133643b60a890eca2872cbc2838fcb208b4114358cfe70dd21ac28a0c32f04160c2478a8af0a27f3c1489ec5170d3144e607f8a9ea03f189480f512f8c521aea816c0812059446e04080b2a103141434e50238c46420435d4f05a2362cdc7e58b432046413c5a4902f102a3f9c8978b2522722d1c782910f16062cbc89dc3e70fc13c165928b37163614747825139966e2cbc7e5902b0f8544be7e5904f225d408e7e58b43204644bc89bc6470dad408e5878b43164a0edc811511ba2362c9459b8fcb165e15942508f0d15e21a640ab850521db43b429051358a0e15c2899c6491f963c345978af10db212840ab832f0a423d7c7d88806a237446c59b8fcb1686157c897cb49165e40bc40a8fe7225d44c68158522a25f3f2c86f912d9636127c895d02b0a4144a62c99127896a44963cd87cea24714b435d5121965e443c5818af102ae1aec4cd819102c2130c0b683ff218d446e88d8566a23f1874355511d8c4a0e1479e511b8ac6445e59b8fcb222d44667d886aca22f437c58d90ff202a1eec2b891158a0a1a623fcc4770ff13f2e29b854b0a923f2a889cfb10d55444631486bca21f18a429486baa21b1bac2b6510b903644263758572a20f1284882c3e70a3d440e294838aa1ff157c58790b5165d43be85a90eda02a1eec2b850e9840e1772871c3e90a3d420e25a87970f614206294899b165e2c0c83ac15120df0f9c29150578cf2414e1b885929f973f2c5a4504f8c8a1b5a81fc79d09c140ae0a8899a88d718042354fef86b60ed27e5c6d70c8a2c3a7bbc6e30dcd3dc61f38f169edf1a848374f6d8d3e42027aec6a520a53c8e34f8fee9e3f083c87f4f1d851e43a2787c58121c53c2e00890749dc30cf482746b18d3e1ac2409c02f1ed9201e34f8f1e8b3f) (ReplayFast.packedGroup 6 0xba414a82e292930e9c19b8fed246a490c29790150f76491c62c85710a0a25244a386e10da61b3c3db87230e3606442988a1b197205440c3811f1872128c338821f23bd491e7f6923524861b843699247074e0cdc925c19123d249260b08e00a4030cdc0ab9200a48f3fb491a91e0a48b206c4068f2ca4873fb440687b7208e490c6349245173e201e0ab8333100d49168f08c68a4873c34920d1e9247548fe19991cca47b2d8c23b8b58a47706440b08e10a47318ac35e52378a0a460a911c7b71fda411c40d9222a46b206c919d225074d458635189e322c22612918c5210a3e05441f389c4a45f2f4c83a8a1ca3f7309c24f91faa45b19041d785baa30b1edc38d8a9117a6461450e512d8946460428990df0d2a44b4915c3d5224148a607f8a1ca44f06bc33d8594a44b0d0c3ee51d7a3ea199c32d91e91fb628748eb8b9ea4470d0436586c90bda198c18252218cea1ab25d3cba70a4614a41f48bfca43f085412c521d842a09ea90dc2150c1548660ab8302a42f06bc15952158c2e187c543521382a2484624f8520a41f0dc42cc520b83860b4a8f0c3a722b60cdc3708a1d032205449054ba7a3c2148c2af8ba6a3ab0a8487a8fa4a2b70e9c78686cf0da614bc2988337032247540a6815110ba218465c920f22b60c72907ccb910c2217415090511f9a0cb472a51d583224754290849b241d47560c887b71fda1c8c40692110ac60fbc3ef8cb9030e3f348ea52118946483e65c8e011caa48361878670a4134824738520b9ce238441858e62a4130c2c708520787ce40f2902cff70c15480e3558faf0d91480614d91cca3ff43d418d51d782a63d7c18191d70d5947f62f7851ea3f714840a88a1ca3f318745e551f780f200928fad1e90a4147ce33b86aaa3db054450d5023827204927b7c2a10635318e28984a3128e437c81186952302170c7b78c628f6b055c77085210bda1ed28b0c49f0d060a5433e91ed22c2147a8f8c1c30b4147be297838523b616940e18acc9edf44842bd8f6f0b0213e489651618bd617bc8b08f54a3db1a0c3d88fed0fe6206c2f38f54a3d715ec34387f2a0c3122c830850ea3d3055c0a889b0a3cf05448f2c7c30d91478e02e9022a3c3148c29083e709422ef25d3c3e907ce2e9a8efd1df01e605aa8efc66d20a2133c211860aa3a347445b151dd82ae0c142f9903ca3b719dc35651d98e4a200a8ebc8030be6405429151d5823e29ca7fec11f0d1212747fe51d38c120962813c11f0d12409a8e8c55f16ed473e14d82fea39b3d7c17f51cb827e04a28e4c4a10abe30e28e3c0cb085d47163a38668a3870fbc2b151c180c201940c751a78bee1b621d3c3a7166e14fc5974a9f80c60e221d3c3a7153e064474843a7a34e2a7c1d386b7237f064472f4fe18da23f847c551bd80c606528ddc5f30a4d46e625184cca36f3ec429151a7874e469c37051b580be12628d9c14f05fd46c615082cea34f2a7c8d38b37165e14fc54f899b032246be0a88e5f1cda38348d6c30b02c1403e2ae900ea357093430551a9827604928d3c32f203546960e191a38c4e16928d0c6250715467e19086c0a33b0a5c181519b8c92182a8ccc6810a0e3cd63648f350ae143fe1858346a0bf086418a502b854219c27e5c6ad16371d442b84b03a0be122a54fc537153e15942b38b2f21fe2cdc5818fcb1636128c1f38b490a260cec81585230f6e3fb4391881b030e40bc08c8a1522630ebc27f4fcb96923dc43d98fed210a206c8178a15075e19047e585baa1ff2cbc8988b1b23322d1c31485290d82128c87f5199966e40ac5a48fdb0f863fb4817880d142a45148618b3ca32f19cc355513187de2d2459b849f20560cec29087b71fda4054391881b0f76062481786cb0ae602ac50a863108ea0ebc2364a9f874e2a7c36f8b46a1ff2cbc4cd819102a2330c70590578ce20c3c0b04a9f874e2cbc59b905716361b3c29b90ff0abe2c948988a9f1606465689d91938c3a46467f6880d0d5d44ae10c8fa4953f12841f78a9f22561ab28c7c223231b08947fd4a9f8cee19cc54f8b3d0b020e1431285a5086610ac30581c3019e45fe03e8f66a2b7088c1128ffb0ce144c659784a1166e1a9c29883ef1336054429087b71fda405438d880d0f7605b435686af0ae60234339860d08ea10bc1c28b3ca1ff2cdc8988b2ea0af14dc89c8b250abe43fc8ad8b0e8b3f127c2cf500d901a1c640b64fcb8ba6415c30c8b3c874f2cdc7e583a7201945162e9911ca01f0cec807514186be0e1a899c63f0dad3c6e33e87f28b3f19d43588f1b0a3e20548a243a7a2822cdc2cf83a7165e44cc2b291810b3d44ce2af8b2522662d1c8878b0322761ecc3db90850e36411c8bf51338abe44cc5925141a2822c6a8c5c7bd0f761ba478886ab0bbe1b128c3cf110a3e45162f586c4a283167c1d38641166e2cbc8a28565075e16ec2e18b49093e14dc2e98b3d0cf2461c5a3833b22822c0c7b883710c321ecc8428592a283167c1d386410a6e160c31486bd228246260c88e70a30f19e424f86170d5644ae40190152255451624f85370abe451459250578b86174c82b8b3ca307170c34a51818b060ebc25190df0a2644b28bfd04d065e443c581917f167a46041498f75230e19748c151878d7618ac51c899b230b05440c95183a21e2c0c30c84b913361a540a885c30326))) (q (q (ReplayFast.packedGroup 6 0x184c2408650a5af083c17e518d8cde1dc48c6831a9e6718b479952d586f60d9a969c3431e714b4608f8de4a57f170c7e28285257e2062967c2cb09a54b3619d87651f894b2e1508f3f059a050c08852c98c221aba963c7930fc94b160a490648fff18d429e87ff0d894b0e312842b08663cf406785db0bb201aa960c25d04b206dc10d8024a57f1eac32952bd9f9e1b1295dc38509a147c631391f0a57319d43554c55942a315295bc491093203242394123803e00640919160a56b0ac40d852b3827a4ac609380eb81d603a433852af80f2030c7b380a524b64ab61f7864925314aae06d8104a55317dc300842e886b17042ee442d886a17ec21652a7885210543054771854e088c18d472f8e5e1dc2139c2732531075e2d581d69c470e2c1c386251c454a9601380bf0dcd10662cd8419071141ae2fe860908611cfe1ef84988e271bfc3b4809906f2089c2c481cc88e31db4389446b88d611c2394c63f0db90a2e379873f0515172e01d802b033241ac0eb87330e521b9c2e581b2a0db0f7c83652a381aa1262950c0cf092d4a7e9408498a53b0f541db50cf8c8a433a94dc5f70c0210c294cc62d24354a5e7a492958ebe0d3a835c02b0b921714835529380d2018424b52918b8a0dd2947c0e720ed4a3606590d8a5171314944cfa7022149463089250a50f3d0480492858c2247ca941c62b0d814a0620784210c1549fe25d8670a4fb03b403d830f02c949ee3868708a4f303b4338527781b6040a93ac1a1039149ce161810ea4e318942d0526f89aa1472936c0e1022149ae06e8169020549a603d80a4a4cf021c0af52658e5e1c42931c2db03320762930c35b1fde174c1c5525f80de02b292ec4c50221496e03c80c301651b1e7888f490d8d49663b0875f1e523c4436352578d4a197c3dc875710321b1a32fc65f0cca49567e28f2b05f9494e0ff81c8a4a33f4c35543619fee0d82927c201038d493614a924b85d20aca923c53d23c9490e7fd84cea483177c7e2523f8cc60bf291ac0b91c79481605d8d6a9e3f14fc78f5161a1e613f27f7c3cf1fdd44b60cc81b0a0c3442c3655037843e192481b831a924b0a84491c21f0635247e0a281168f233ebc35745b385520c6a245c0cb01510d86320860a82370d848968c3f22c2159c2b290610d6e1acc62783a7244a206440d87d50e421bac2b88573189e2494490821f0c92046c33682a9054e481208dc3c90a0a0e9c341834309aa249448f8923124247fc0a681870312046408d80ab0176122c29684af0946143c7ba84ff0f4e31241c886f70c7207442d9448b88ea10dc48f892307f60fbc245860b08da1e442c1858107221bd46248c450b8e1fba919c07b02bd48c6040815ea25b41841b09161189e064419d912d103a1bb41d38e63069e0c841748acca0c30d848b0906110063c44896522f82e235c2907c743056945868b083a7066e064478686b70da63952904c7430cfa47ee174829501fe0ad28f6c33723d947be14a91eaa3a3047c6eb5161a3a2158c3228361187e0644830852f101a203c37586ed0ae214148f786d3185a0e9c19b811f22c2375c253812aa3df1b6434c832f23d30b9c1a751d186c20644830852f101e128c3768f0d0da645841d3518583de1bda8b0c3371e8232e48158acca25b48cc6275061989a14c43ef86af218629f430691ef18893d6633a90e097971864907494f8e061c3a4a4c29705fd0d861b08949129e0cec1998b9e929f0d1c9254949929e25224a8c337074d253e36f83612481252e10f831c90bf0f9c20443a381fe12da1b0d1d10ace10dc2b284d5129244b435b9161095e14a41b09231245e1984333833b0d92205c40d881d0e961c8437586ed074605340a88a0710c2217442d885f138a15cc2b891ff08fe120c15083a7130a0ba4847835305c6079409887d78dee47a21d1c5230312061c1f38bcb0ae615c41e480bb026241821b0d1d11fda206c1b08151246628721b0c3a7202a1eec7f6881b0f6e1c8c38d91d10aca44b44a485670d661adc8b08513094614a4257819109aa0cdc9128187129a25444a5894f18b628745e98119023615cc2b8819309fe11fc241850f1522116c23083af07461e9c10c860b1f260d8437b831b099e3d6417687d71965458621b852d07f646148fd833b074e1354912881b0e421bac904814d02a24584430885d054247fa904c5210312061c24f811b183615cc2b883c9017641828c2d0150f763fb440d87b70dda1c8c21b83a7066e48944a5894f18b6287461385730ae205441e4850d031202ec24587910dea0bb41a7512d832247444a483a7066e44b41908323246a14a48c2922f241205444c282e9215f42bc9125185874e3fb440d9225230948d61908337032248d40a89208a46b458450e512da3a2159c2b289491eae47d435e85f9225947d6888852c895b03bc256801d02bd47b608f868923bd47a63d3850ea3c343d418a51d78c560c8c35e51d19292472636f8f0ca2b7055c91f4c638c3a1aba5d3c0e7024d25268ad894918d20cec37085670aca318c2974949a2b6252429791ed0a4247245d3515b9292456c8eb915b129247a48fa85230cce12841f4923f23a1456e1d391e122b61a0c1a185670dc21f748f2881502a21ba432487df032214c44b58cc91fe125267f692352486491c4a48b9d06661b84369924aa3bf) (ReplayFast.packedGroup 6 0x508614290e1283f3f4432a541d87a20ecaa0dc57b0c661f62a0cc6230d814b4e9698723103a3d52a05d40b0855504e2ad9412a343468421854178b0a16041c55415818a446aa09d22525a61c8440d541180f63d9aa07c09f281b086c045540b8c5a3d9c2165277825a49da2e7c76b0b9d50261d893cb0769501e03794069e6318947985407816e025aa02c23b0c15500e1ab93e6a803004c006814507ba01aa9ffc3d300d54ff60a09064a7db1bdc3d38510a72b1db40265279832238da921c0cf272941ee0b48071017e41ec9f6425d81de49e2129c2530bfa0972238c0190026003400f924282430484238839ea7f700647b353eb82d24faa9fcc3db07154fde1ea83b4a7eb07146c681c8a7e7109405253f181963d9a9f7c35b079e0e1a9f6c0bf07fe025a9f5c071012d4fa62af93baa7cf0ef41cd53e5841201aa9f1c079018602929f0c0df024d4976070925ca7bf0a847d053dd801a004c03553db83420aaa9ecc00b002201aa15dc2bb0ce14f5e02f806105720be29eac0eb27594f4e1ae8388a7a300f41ab8f7aa79f0aec0e453cd86b63fbc1d893cb8c8216f29e4c2c71f0101f603e807f0c154f1e1ee813f09de1472999c1f726654f160328128820700a408153c3827e2e9a9e0c0c31ecd4efe01780cb00d5113622684590c154ef61ee84988eef0eec1ab839b06e61da43bb53bb8c8a1b729dcc55f20391b1e19a820f0d8d4ede2af904ea76b1a0c19c82e920b63f129d9c32525054ec61af838c88cb1174232860a82030984135860a81bb03741588100a75f08ac04c53ad827e13bc09341d5833207520ecc73703b1439e22f90e6a4bb051492e53ab88c60ec27a6c0631e994ea6231911aa737128c28984ce9ea703547a9539184aa096c06680a4a68b02047ec509d99c24d1267bc607275532466488cf6a13718ac84e86070cda4ea484d939127360b3a84dc6072746426a9d5c25b24a609629d4d09d196d4e9e3278cbea74b0f74951508b8f561eca665cccb2116335a081c6f70e1e040a9d1c033005e096a9d0c0710129494e2c0858724a54e7e0cb8cb2a207440c1c4539d8272037c088539ba72e05047d48258a73305040cb4c9199220ac4667539782823da29cac41f0149332e0f781e919954e4e0cc9068a723051c0cb80d101960962679c4c9084a0e32670c011009e0292164c2c926ad336e66d8cf303ca338266dc1f303d2336a9adc3d326b54e3e6608cc50ad632fa9c6cd172717193c6784f0f80ae3c3a9c4c2ff02d61c643ac538781c2045299dc13926754d5e2c0858726ad4e167a48740a707114c1d953818b1e32ea9bfc03d0072327a9bec66b0b06161427f84fd089e0eca9bdc5830b0e077a9bcc5f30a494dde2c0858704060722894c61906e244a29b9ccbb096633029a6c539094214827c9c5810b0a0e2c8878f92a13b4d3435b83250c564dcc84e53758b021614261838aa6e7015c7878cc8a13b18ac192934d0d6e4274664476b8ed61bca9adc5830b0a13b41da509da13a4d6a9b8c4cf0a59209e413882900d54dbe20b83d707114d1e0189346a69b4d3402b8059032e330a9a6c62b064a4d329b6c143022d4dae026875d06f14da62c08583130a260c2e28980a6cf0f5c067841b09314d962c0858318424d8e61385c518454d7640a8f2905fd426e84d935ca69b4d34661935d9e1e4d749b0c19726bf4d0c34d535d9e1e43629a6ccc321374d340a3909aa6b74d349acd0d90d31124e0678492a6af08040e45355883e4d4e0678498a0f319ec2c782b297cf1b0c5f39078a6a316042c19120a69f32cc65682b11919347e2c085830bb9329e6888d1f09ba329a9a6cf0f1ec94d2e0a88b7aa693082417c534781c24d1603d8fd8a68716042c1806700ca1772787c06101a2032c7875341898a247a99fc6b719914cf63db904705fd4ace1f48522a1030f7c6c1c0d5092d358e198909321120d4227bc03909ee358a645c5f70bfa09ea27bcc8b007a00ec6c48d8309ee16dc34a869709e24aca7bfcfab266636363138f3c89ef00ec6c1803d1b12322c6c681df003e068c27b8f7f024d363601e8d8900d201948408d8d09e20ed40108126a10300ec6c181fb03fa420299dc0df021d4ce61ad838a89ef13dc3384f7f80ce01947bf533783f6077a99ac0df0272049a999c19d03894cc60668f66a65f0a9c1118314a65b16941018f3ca65718b412d5329819a035421751c781a6471a993c0d121b14c962508526a6470dc497753218d063f1298fc4cf084a133298ec3210d794c6e2518670a633128498b48018af6200298bc6ab1f62438a98ad0e11fa23f72989d1ef0f614c4623d91098c221aac884880c8b9707bc2e5530f9c7a399c986c3491c954c2e08f8de0a6130e4423a8468a60f04f40945305875e13ea853c681214d4c0e23a85c30ca14c0629486c09f13160c7c452ff8322379297ed047103a3f1297dc3391f894be62e286331fb94bde29f8570a5eb3f142f682fca5e70a141164fdd8c2a3f728e2d24d052a4712978d0850f654bbe2c9840125db1e143e74f21871e0f6c79052eb84060732974d14f0d314b9e1ed8388a5cb18d419a9256a5c7174c34d52e187323f5c2ac88190f1a111a8c8d19121c54b7e7d88520a22b197432c865b0e961e7417184e305ce445296ec1571c211fb63c287eca5b70a141a652d98c6a)) (q (ReplayFast.packedGroup 6 0xcc2d25537866e0d4aa9ac34528e954ce19b834eaa6314ec85a50838b8648b272bc49f210534fe69f8e5907fe395aa97c14f02d954b610c832caa57054c2925529829e53da332c5f10cca0bf2a93c157029e2802a57c5c3295d549618e831905420cb2a91c625085d0dd62c78374aa435474735551f82d2352aa8ec30b1cb9546e07f88aaa3f747ec46355198b860da479e5517878a4fb2a8aca8b0b8a2a3a7adcf49202a3d6aa89c043008a1702a88c60904ad543e2aa90b4aa1b0a84a61550b82a205aa96dd0e120124b6aa84c3491cd5541e014802d096d54162e1869aaa07055ca6355018c6e194aa7fcfa7022953cea79924ca9fb1d6c4a450998042008c84c54fb88f2508a3f6c7ed080144968928598a96b19e430994b520a51ee61b886790af20f9c30990850f061ee4829864b080153e62598e8ca9ef0cc48e754f5a5da217aa79c7cd0b3153c680a94c086fb008c1be9484a9df14942f98300a9cb18dca7254ed871610b2a75c153298153a600c8110a9cf1c6c0b554e588f21942a28d451298151ae151946aa9c718fc2de546b842e51aaa70c46f29bf17ec304825aa8c30854a3094aca9b30a146b154618c5a08542c091a503865182a56c5810c4e4694a5694d8a9bb0a141a85297a52e473aa6dc14f02ae27fa1fec3fd0ca9535e1af94d6a9b346948f894d787b60e1aa6ac3ef0861534e12e8166a9a335bc6ea817f1cbd533e1ae83f8a99b35e46ef817f1d21532e0a1926ca9930864150831f063544ae18f912aa98f127c2aa83e90a4d3ede31b8fb6a98b0d1410f8318884f104c213860aa9870d144a554b18cf20dc4a5894c1893e52fa880d0850f064402a5fc3e70a4952f603e80a4a97749344cf54b98e0a511aa5bd39100f6096aa5ad2c70ca552ce39287c6a9634bc42cc54af85ce1a6aa56c35d0c1552ae06680a8a95317dc300842aa94f51f418d54a587b20e2a793cf270635528e2e985bca91b5214a4683869fc700747f154a182a2382aa4fc5d322f616842d183cf06b618941c345cf8796173a089c145022552767cb8277293709f4a4cc1ff290d525e30785c525f24b1c9135495840e0a42975c64303ba069c97585bc9daf09740af4db79dae36dc2598ed4a927127c292549181aa0a42914d22915bd523e153946306395236a42806907b607142d0422f8c2a08baa45c42d086200d47f254898d46127c3f85487818e0a42a42c5a5265a0712a41c3392641520619d85570d9151fe19d85570d9540e685384a10a9e40e440a547da8c6493aa3dc07b014d493e150947b01c23cfc92782cea8f70a8496581c700ca080408882cea8f302240af4ae595ca0cd4a3bc33116392b965b7833915c951d610f8fa4a8e74c1c0948139059d51c63418f111e923f142f69040a8df185c3398594a8db18b421951b787ce46dc861546b836e069aa34c55702a23f6a3b8d4630ee1519e31a82852769519635588031e920cd434190410bda45da7aec55702ae1b2c36485ed0bd619847ae54638036007c0af514d87ce45328bbd1771f8951762ab8c10a8af0a5c8d952d7852e4b5a94fc0cf253d0d862c18360a8ab1844a2a41d583da07529e8c3bb27a1464629d9190a333150c8cc50fb808a43ea97ec68325f950863089420a5a7156c969412380b2048a811c0df20454b8631e92e0a6231524988465f8bce197a89cc53922711ed62ab87b4a10719e484154378536515a990c635264150a6099943681bb04cc06e53af817a4eba9e6c3cf27994276017909c83af07a40eb52b583da4ad2930c3db24c1046e29b811a8df7152c912457d8afa1bea0cdc57f03351be62bf86f886b315f41ac4241819a090220cc3df0831503e1ea9428a79f0fcca074471821611c2896c201279d3c3e0f1912c99ef17e478748018bf233da31dc63b1001497e05b925ea46b02ec91a52058182481290ac61124291fd633f87f48fdf19fc3f747c5840a1f129e0c079278113de01b84f6a6730f3c99c537587b24dd2980c629260145c61e791709f5b0f3c7d64f9780663e5a97ec33f25fa3ed2a2bc20f067e0bf2a13c2a5284d51568bb9320a8a7306c30a861114ce3074a2a8b6923ae1b7c60f945318361854533945516d2184c5d88c0b0c1e305c2a98bd707de19247dd54538bbe307ca2b94531f8a20547f38c0b13be178c0a88522a8a7514c60f54559816277c2f185df0bca054ca2e8c1f066a5154180866128bf1d647f68524a8bb306c3088c1d13be302c0a985e30bca517c18087591fda517436f8537226d518694c841304ad517e1988b16a8bb302ca2dc1530a45516619286bca8af0ce458b5455866a054c97e8300a8a71a0c58b54518eb60c0aa27c4950d9949562ef85e524a941661029058848307fc1208290a89b07fc0e2544b82864a22a24c38724e20e2aa23c3c901821b9a397c0cf01510de61e3858f014a3d9c1fd822706f21cbc0d95445807204c437a54439e7a071aa20c06900c60a420d9c1e90b1e06640d9543f800a02b2a1ec0c908ae446aa1dc64908d90dce09b86f4800700b43b786f500060dcaa08c0cd282150e6301860908e550de1588106a86b017c24b5433819e107c934543184de182aa00c14528020442a17c01707113d4e1038f52a85b0224043860aa857034c24c54298b6a11441d9542785460092a12c2a3054a3fdaa11c3e50801) (q (ReplayFast.packedGroup 6 0x2440b656118dda54caafed07f1e09461e11880bd04592a9e80a9186892b54c424a8aa6ab974214829557f9f5e1b2a976d2ed2b9515be0b584b30add55e62aa9580aacf3c5c7f69244a47f1b2c36485ed247d1176304845d04f9456e290866722b555960c894f58a7e3832a27c49d289d3b7e24f8371096d3a9676f8ea4a89f141c25a4fb586e253d45e54f518d420a6c7a88fb49eb3183c1b88f591e091f4e307837107ce3dc424087d2a0971a0c82552b98d025592876c6350d953f562a891069eb33f54a7d4f35aafe4ae25cdc5c52b8d2e6634195669713184495c4b7fa9823ec47824b6baaf23d625b0c7d50b592bbe2a58b7e954f18f42a986c48fd7153ca2787ea8ed73f3c7e245d18ed617424d7cb8916c22e6cb0a8aef135e2a9c5b588151fce58425bfc33b1e692d865b08b7e96eb12447454b6196c22dd45538b6b1712141c24e961521d92e5e7b892f117952d865c48b7f17322d84b0a8aa716d654c480a87bb2bfa2e5c2b955fdac2657f25ccd6131732585e36f93b6a1db43b44d75615971214fc5bf4b97a76e2d8423d8b96ac272a9c5b58b890cea26bc3568803202a58465bf92138a7e484ab07c64508d12bbe9128aeeac1b11a4afcc3d30769491e2a29134954f2a9c5bf5011a02250aa8b3c36909953f6e30e86610cb2444c8824b578f7a1eec7f38f112b5219843644aa7972e2a9c5ab8b8909020f9c29f85730f7a3f9cafc85229723144c2b14aa7935e05445c481610a7e3f6c55381911c1638347088529173237fc1958f331722430c401901528d2148c2908b9b07d212843698b6127d22dd27edc9af02a2058415681911bfe382c2948328929f253c93b47c38f863f6c92386cb1fda19642ef9166a59b18d414292ccac1719cc87053e587be4f92827c6df209d3ede1428fb6ac13150c3409024ac0f11ec308856d0ea21aaa0d2c60b034a0aaa2cfc53d0b3d581614a867d0fe1580e297842aa5f71a0c97d56018946144c27e55ff8dbe44daafec6df173157ee29e8523092a1f72afcc151135d4e4e19d89b483c7078c9c955f7848a5042afac0eb024957ce1ec8035007e031c82c55f19cf63a3c2598db2abdf033414855ed83f209f2af5d05306e253d2af4c2a1043e0c6caf3d42d02bd5796053947b044a0c6aaf1c01900be043a393c6a322761284393519b843e466aaf0c4a10a9a438aaefd46f20fe430aaeec153256714ec95955db8f8215b2967cf31070a4b3aaecc0db0205575e7df93330b791ebe1a087ae86eb0f1c1ba437d8c4a0df2a47c223291d048e0288122979719e45e550538cf2414a913c61b244d44b60d0912ca2a700ec8a950958c36489c0d79094abab1864ae555d388ea10c2ae8c5c32b9145a636b8f830db510268b48408ab9f188ca9c55cb86e2572aae6c6ef05f9572e23b9422ab9318dc23d8650ab8f18cc32855c58fce1942ae1c3690b8645727dbc6131f6d45b68b686acab8341fc35555bf86b60e22adec70d24ed56ee23d8654ab7312043098654ab6f18d43284f438a8e3d0a901c53d240556d601d803905c954663289519080956c626584cd070256c2ad9c3690b31412e14d86a50a7a127c8254ba588f612045d24aad89022ab2ad0c3d909a14bd6ad0855325e956c6086806aab5f0da426854598c5651627aec64924391ebe3d78f2b1eb956b67d684ceab57182413c55a98a7a4412ad3c153239d52fe0a994beab4b0ebc28155a38a8e11ec2b6559d841e5672ad0c63d0aa61b32ab3c29b067e559aacfc21504f1567631a92fcab37190c2de457f8466090c305429d8afe0a7439255998a5a529a2f0c49f0bc1565e8d28a46a483192490d517786d2508a074c0e90255178692085e10bce45daa2ac63528a956567ac81512afd564e30886aaa5970a8416980e1259547662bc91d9218556461d48366a41f483c40453e79e7a4fbc8ba5395a72a4f9aac7c20f25f955a607f87252b1d45f61f2865122fa111a9bcc0eb02550c160a993790609412e8259569102e179c3f9558f8e820ad2920c69f0fe21fcc40a8809248156363f58495214d475619091d4ab1750b40b255698d461b1440b956910294e1614b820f035e0c0c9c282b6ab131fcc3d8851eab0f1b6436d95858c8a158a81fd03f102d560e3018258a48349043555581a22642d2abfcfb124212ade55b8ab0aafb06843384ab795a611e455b557b8d8e1ce2abcd0430fd155de199833b171d55d601a80311b6d1f6e15f86708ccb3ca433287daaae73d2496b557182ae155c911d2230a4155be2ad8c2aaadb3fb47b8556b8aa642d2ab4c7f323fb3f9c8fe46698d4219a2ab3d25528c94a5e198814f252d55962a7859eaac72824ab0d0c314054bd624a90e28cbf1d5432f46698be219a43f990470cbf205c97a45f18be2197aaafc6b71bfd1576aaf855d0aae2fa2aafcc430aaa2fd2aaec6472041556e0a88e10aab3053c7085009a0120d3aa96d52d0639555e188860aaaab39ac19b8b28aaa70ccc17e430186660c02aa8c75b2421553e1f7842eaa9b055ca60554b829e37fa877c53b21dd54d61909534aa933c247d454d3a85a534aaa3c53f21d95516191905ea94f0c84a0c93b306420a8436085fd294d550e1a28f18aa8318fc2dd553f8a7e4bdc0ab87bd1fce484290dc62b2136486a1c7c3d9071d54f63d587c0aa77188c2d25539806a) (ReplayFast.packedGroup 6 0x9562c08b4101a2181c33685f904aa0b3451e908da11a2a8a9b2c6050bf24ca421793d90145473606890978b02160cb3b869698ef160c2c381f903bd31866308c76a0db14bc6615035ad261a6a7c9d63311553bde06293989ac732640b88c829a7f0c741944d138062161c2c2808101c20092674c30b065131960ab853f239931866748c610642426c068866d0b02160c2c38d3f18ca077c7b18d1300d20184168869b2d2643646638cb11f0e59d41428a8a98cb17fc3038c649a7f0c8484d80d10cda59f41688d0704fe426c06885810d365a4c9938d3f1ac63e1c5454d3f8b023e1c5ca4cfd84fe17fc3038d1318c933ee068869698c333a463080d119fa034435b8cfa9a0f5a1ca4a4c6198c2064465c4c6199d2160c63082e915b9318684d858105d2341c185819118c232a40a88ace9a27160c2c38d0983fa077a683caab144e2b64849875715be1eac97c4ce9832232da673c6330ca531961a3827698bf019c03482f881a333a406896a30cd616042c28d072136317c1e793391f260e24881930118ca34fc3488cad198e1334b3d8ce72a2a0a141028cb098cb160499c8585079e344a630c99f0b0231844b78989212e284a62fcd0701a2338cb51866b0b0216146328f93282e0e24881930118be33d46848d3f828e0be40308f6498bf03442c0909b06d2160c5a28c5f151e186c69f8add0cf606bca794d3f81a2505c2c085851a270e2498091031f2619ac684c2c70d221332632cd072136034467196a30b06018c03483d705223d9467a93a718c933d667a8cbc9a0f034468393750dc2349a683d6a31a071b8434a4cff8b0216149b74cf5995e16ac6634ccf999e34b2674cce926ae0b146814ce98402161c2c081c721361b82673c1431ded338e2c18587266d333e67185ab1a2503462c3858101a208040e3909b18ef1b8481a4c61ad1a28725e7c2052921034667a86e119ea341c63b8c6119d2160484d93012a2a0a146678cff19ce163c102829101aa52ac5e780d11a7d341e67a8c6119d21a449b286e1213654541428d0719ce081414880d1196d341e84d8c752d16081414880d126e63232674ccf50dc25a8c66bcd010d6e349263bcc77192f1adc3704c778cd61a442654c75858e4db2630ccf52d461604370909b0d2231d46308c2719ae341c690967b09660bd417b8c971dee3402630c58118c23414b51858118c23e1c67a86e10d6e33d4370909b152216046308f6501a2032c6678c7719d131d684d8a910b02318433584cb099e1adc2948bd3143a024c63a93971f0d33666968d090b1e336267accf52d461a540a596909f0f4e046634cf5ad4617fc30385810bf2160c2c28d2d1a12336467a858f1282318462f864f050a1a5468e8a8b029641b478e8f8719c609e42d593831a255a2eb458ceeacf73184b3d8adead4b04f49ee8f60ad471a3c664935100c63d92b50d3d91ecd31de2c78c76ad3f4c7c1c4569d98da32c41158cacad37071c1628258a16742cc646569986d2133ab26c3e92c9933a6666858f19d15a5e20d8388ad2b160c2c284f107695a4e2639682ad233ea46644c77845631da851d0a321854e069c08cacad1f0f8421a568d8b02160c50c85c514255706ae08592ad17323c2598ce8a7174e2c6924c8199b233d41158c80ad13065c65856878b02160cb38c0632ce15a16319931487ab160c2c283d4aa2b16042c19514ad070f64a0b56818c9e33d2b3fc6e10d2d59f62c08587047e07fc0e3538da71a34929d3ccc7274e32c2b3dc1af1521341666a858f1a0959e6302866b0b0217e42c283d707b210c4266838cacef1a641f090e8a68b039c9a256758b0231843368cad0b1e32eca0b84c705a24d3c56f567387c21772b38c0610bb959be1ee8496aa37546c4345229a452309ab36c52f1d2941761ee905cacd718447f456699c4a35441158e4498472b146118a6b184e525c610552daa5a0c5a907ce6b0d6e3952780d20f0d553bee28986949def0b1c17c478b8ff21e2c31d4d8b9b16110c77b4d8f9e023bec21d8d8eaccf19141f78472accb013c02a8498acc73f9c37491050cb6447a970c3e525c1423e3418339211d598602080450a053fe647f867511d23fe44a1565f8322375a9ffc04527fd59761f7837b2b21596e19a92d6acb303fca85543f809a1bd43b68709287e0e72ab4c6a3093e19f4ab456578c560c8c36056559bc21b4c6f2565387a20ed2b28c6810ab61b32b27c49d0d0219a278dc49f1e3546760a9919cac9b155429155cd8c2a5734979564b90061aba205c0cf0e7d100e20585e308055926782907f1795591e3399464a6430cfc99054578666515a8cbc619232d591619a923eac87080c0e35641854e088c18e563f80fa028a806d00d1e5d58f61bf84d0ac77405478885230a4217ac33086cc8a4f126c29356398cfa03fc15b45b3822a4e1c2d95637866e4a1aa65c3371e81482e3a1924ca27f0c7ca6482a1241644fc79994caac6b01ec0125633806600c41685631859a512c169562f8076078a8adc15722b558b60a789deac57055c90c86670a41410e3f49043218558a684990892a65589e29f96259cd6588e74a86d31d210f561ea83b2a5db18649769052ab03185cac055fdabfa414ab10c6e301221b9ab0fc60908555876b0c857297db15245f6561b87225502b0cc751218558560a889b8ac27))))) (q (q (q (ReplayFast.packedGroup 6 0x16042c382272c865a7227cccbb0e0e1e941ed84f88f4b1a54383c14920ca4dd4b498d0d0c0a17e494684308b8f416434b44f9a6a21a621b9ccbb0b8e0dcc0c884f88dfb10dc2a38be689f3160c21b8fad0b02161465e843b088632fc66283d719fe2a7ca0b838918da12bc1fd94070e021c343d284f92d2633041df902319321374098850e89f312bc3358c8d099a49dc64c84ef0ac50dce2e38cbb06e6064465e86fd0b0216141e783892672160c7f78fad015617fc302846f09f232643838c6b884a330a383c3fb095e18142fc8c6d0862501c26487012b7a323237ec581197a0f3c99c85831f5a19ac67f844f198a05fc64c9695204613321b9c5c7015632ec2ff86050b02160c1c88d190dfa0dcc383846d1a36274c68889d097bf04b4aec437387220f6c1b980b701722f7c54f88f118e10dce2c0858507b60e241fd839106e61c04a03870717bf16042c283db071202ac2ff860508da31ec2128bdf10764efc1038ca686e70e440558d2906e601bc653870799fe034c652437381560e4469485810b0a0f6c1c483fb006e02b438386ff012e329c54f870d0b0a16049fc84af07b6160c2ee912103c2080c6398c6f005650a41b98c6b2d2631f2653c5810b0a0f6c1c485ff0c0a181c2368c7b084a20ec5ef8ca7277d34a61ed88f086e70efc1b946fd8b02161465f83d7153e0e2463683fb00de02dc04b86fd1a471c140564d2183ea1bd268cc3910b8e02ac2ff860508ea11b40c88cbb198616042c289d11a32170c1ed910309b6275a68cc58313a616044e88cc71a2317144ea44b7893a12da686c66b0b0216141c6838907b21332685c6d30acd329e0fe8278994b2f7c0c645c79976171c0c88ca519862a7c65f80bb006e16042c2937519e61094660877d191a0e247ce8135198e00a40318cb70152089c12582451962386c9d3828a994b16042c28c6d21665a4c6618cb7099231d49fc869a97cb34b4b408d1c97bf00d433585810b0a019c032805100be0524a0b83892b6219ac1c084cd02824f740874a9f8b0216141eb96968b8f3da42e38f6d17be2fe465d8a9f17c9328e6918d0f09be32925f2cd2302fe32925efccbb0c0a19ac2c085f90b0a2f7cb3c941707121334962843097bf02ac65d85ff0c0a160c67f846f1f5a2f7c5f0cd0b1a3210ec6884bdf99764dd42c18fad0cd613ec9f984d70b022f7c5f08bdd17ca17145f14be599764dd433585831f5a13ec2c08bdf19fe161465183db22062f9426dc67309b5328e6948d1b0ad6348226dc6172b81135e6538ca309ae136c64f4ca39a1a137c65153f382762e9a7b6c5c7015632ec2ff86050cd6160c6628bf708de32fc7d6843f197a330c9ba8cc1271e13ec26b8bdc953f16042c2807b084a2a7c9f94bf98082039c7b64bf799fe330a2e3cf69197619ac2e383d719fe505c26692c51985171e0c885c691e316042c190e88b8f32ec2e393751985171e0558cbb0bfe18142c185c708da3fbc27c8c9902c232dc185817d1971171e65f8cc11ed223c465d866b0b063eb465e843b0b8e3db407384ff193213745f0877d19ea338c34d477d8cd616042c283db2d3e4fe22e3c58319763eb465e8cc11ed216042c28cb7198653a4a0b8389095e0fec65f83c9191a04d405d80290b8e323401485810b0643a42ee912103fa080c6578cad269e5a74b1745c7997e10ec1e480bb006e331c2e393a72cfa32b40f7804d0efa143c26a85628b8f16042c18bf717f2171c58154e9a9d20e0466495158d6e14baa74ccc9237b1adc2984f6999760384a8a84c92c6a3da466148f1997e330405585ff0c0a010402294e9193211b44788cbc9ed30384a8a84c90c0a16042fc8585028246f41c48f69086146f60a091bcac6b0384a8a84c927fa330aa8ad41700ce0442685c43f0886342aa79c3c90a2153a6335946f8082011427f51f7807e47da9cfc0df1fb14e5ea748f66a7070ab499d5373883e1cba9b7d1c7032d4bbe067841f0152426c2984d13807e344a8e6c5830b0a594a846c6ff27413db62c38585005e58d2683c61925dd33f60628f6499f7031c102829099cf00ec0f486f099af19b4b3e82cf24a532ee0c88cba814701e40514c618bfe2a8e303827d18ee09ea12ac7651fe905be01f804304f903460b7833701a2095437040d1a39a034212ac0d12136341c12a8cd71a5909562c18b450b024dcc5a040d18bfe160c0b78587065e181c13b81df00ca0184b4480d102de160c2ff832f0c0e09dc2c381df00ca01841a4939e82df03440b78cc904aa1a64b4390d884ab33ec0b7c58318c22d142c08b4126de170c12a8b4b0c2e430c40587ab02de09fc6738b4882df2a8c0798c61133e181c2fc8581168209545a5936f0b86430c405908528de06a467e8257011a203438c816e954731844cf86070bf216045a0825516964dbc2e190c310164214a3781a919fa095c046880f0dda203438c80d10cda3db4551834f056205ba67ec58118c22d0412a8b4b26de170c51e86730b062d14b428b4884ab4dbc84d8d070b02161cb218c61147a095435b8b4119aa33c40d78aa3064233f212ad36f18c216045a080d10cda161c12a8b4b213628f4b2182cd211909562e18583168a16045a086732bbe06a412a827f169218cc928536f8b0631845a2858116824dbc9b9c5c516914dbe630936f19ae2d2a9b7c6a70dc1) (ReplayFast.packedGroup 6 0x251443488d0888b00c401a88908457212402c8057032e00c4017800d0016017428e815f045614bc220cdad2a3e382a115cda50c8e016402b8031005e002c01986df2b9e3c3489b86d9276e246c45b88d109da0cbc05988f30af20a6c352814f0456432417f8df91c0a21fc82385910882111410785f4912339dca7c8dac90d3053c2598da48efb24143be88ed2a3622ac44881b3064621a449448df832e36b2434c8df10d200c4006800b02a605946ca86b71b2d22ae482951b2b9e2504455805900ae00c401981af032e36624a9c153270923b64768868929b18b412b48ed8efa24144a988ab244220243a1867d23f51df6482877d11da1b8247cd0dd1d2523b6463805900ae00bc01a805d2b9e25044a6819711da18a447c86b716c310cc2168a9f87de125a47cc03100663cfc0d988df29b22242476c94d126a015c01a805d11da12641b884811ce91df63be89290a7e24d23bec8c7120a1df44a99459112224a447c88df152f0c8485848f9893e424c3ac8fed0a42054c434477d918e241433a877d1282430c40190151e9223e415088df208217cc78b892891f3231c1568f9305ce24a433a80d1216a484478b8f7111f205342f988ed0c92410446f894d043e3fc418e8891065e4b6a4a2c00d00160592259ce090966364a488c8d52b9e2372478c8bd2b9e2312445c32303651e9618f90b08efb00cc01a95cf293e254c4a689452a72168c31986270b864c54448477b921e153c48d475d8cf244a239bc3b30a051cc644d8553113d1cb645588a10a7a227a387c3711e491aa65b0880a86eb1844354422b806206cc1928849031a227c0a780ff1b2506ce10a862b2745026605e822b03661cc4396875d0e020dd4002809887370d5c02693d10eda12bc937839a879f0f3cadf4707a56a499406e46f7897a19c22e8c59f1351137611b917e85bb1a0c4c541d98abe4c12090c2b11b79028e2a99580809718649914047808e02d486c80b500964d840234091a13614ba025c047016a3d92023c0470096028c0488ca9008e01246b140a3808e04840518cbe8243011c05d80c1190632c40248d130f49028ea198cc28123011c00c92431985012e65f80bb0182320c65880a3196d012601785870b0a47da023c5d1017a1bdc38383d1239a011c6758c9d017a33bc26e8cb1016a4e6405e80b7190a02d406f83690cd6133c647968b13b605a40488cab0eee10dc88d40478ba202dc05a870f008e31dc7b28c9919060b7465740478e1e174405b80b5008e09947b28c82808f1c3c38384f90dee0f448e680470096012405a80df0e6e3d946608caf19ea32f41ab84dd073e04843bd800703b11cde38780b51eca3262387c70709f21bdc34d43d18cd60f4427f47078dee174405e80b7017e02d406f83690cd619b465f8ca1190e33b468a826519ba3d9467c82db032a05042678c9519ae0b442598cd305622a5a37bc5d10dee02fc65f80bd264e33b237bc0b521b20f742e880bd016e02d46418cb10dee115c24b46f788a613e41328cf5198e32f401f8c9907ba02d406f83690cd616042c18cc50a06137c61a8911270241640ff8cd7028a41721e8c3d126f917460c88c6c88a7114c2c18585283913e61ef88f086e70d5c1cd41e383c207cc0fa81ef03c633920fbc68d1991078e30385810bf2161c666969b26ad075e020939e83ab2db43d78c1081bf064427c83731976320c06f83db11e21a3c5fb8cbb06e6320c0eb858101be0f6c2c185dd196632c40f88cbf0182323409980290b0a16049fc84af07b60e2401f80350c0a17e42c381fd040632bc656934f0076078c6609375086201e401280d9020a1c3c38886f703aa3e4416d96951931078e01d8cb101823234014850507921df438381e283af16142c080df11164fe206fcbf7198e07dc65681ef005600fc01a85830b0e32fc1e585d12d2633040eb8cb118e2030439b872d288a326406f8fd900f25a7499b8caf27063c3a39bcd1319521c0466185810b0a1324679838d18da0fec03893ae83af17442c28cbf03ae02fc636858119e6330a0ebc1f7195a09946578199018e1744b498cc1198e32fc1e581ef005600fc01a85870b0a075c6368079004a037c64c8131153d075e657803b198e32fc1e58cad03de00ac2c0858518de1bcc39b81d7196631ac0468caf198e07bc30285810bf210c42649339273a33d49318c9883af331c1e58cad03de32bc01d802b18de1bcc39b8199040a3e6c1e781d7197931beb498cc1026e04c46598c99040a3e6c6378381273931be2c0858518d70e34445c4c9198517466638cbf079632342e88c6d017e222c6358133026a32ccaf98cc098d707dc6568265195e066401d8cc703de00ac01a85810b0a1bc437f870b18de32a49f58c6b24d531be1328caf007e4d1464c8a9fa2a60b7616e82671971222e65f85d118da02fc6468cc7079607dc65681ef005600fc01a86070bf232c49d3969d04ae222c54f9345193204b41454c6b895e0fec1c64a9f98da42cc4b547a58cd619b407895f7196d174663593e283ef331c01f86050bf22fdc3d28cb303ea2a7c6378c8d19ae343401481330862030c6388cc12d060f6465f8cb101824e9c66383cb006a160c289851b1fde01ac65e81f7007a33d42e84c718a0a1a6a637c7a520692a7e3d293750d351e969ab82c5196d13e627c8cc88e0f)) (q (ReplayFast.packedGroup 6 0x210442981972cd1210602b802f006a0174216843310823b1a429c05900ae1adc0cb8e369067229c3bd8057006a01741fd8371114212642408ec08feb0dd4453877b0cf243844018f110016520c44a43758ef6002c019803506ea228cae785a3106622a445385c310de19d431a931486eb002c01780330fea0dd4442893d042a18d4429893f0c56095c13f93b51179214e0058b6125090dd63bd867d001600cc01a95cf0b46174c41988cd110e223485c83748feb002c3fa88532b9e251ca3388c490a71fd449f800b11ea1f94794965b11aa3f9c113889d11fe239c3bd805900ae00c4017819710a603fc0498d3091ff18a448548f58fea089c3bd800b00b2015c02d805d11c624fc48088ff11ce2474495853d1212235444e890b1fda206c81789391f1223d424a86831179242e02c805d00b6015c48e877b1256002c29e849f044e00bc01980352a62484428f88f5029a0f8c32490370866182c14886b719012426005877b0cfa412c45e48ff8fea238c31088fe9203183431488e711ff002c49e8635050a1954240892a91c7002c01980352b9e168c4a385c310f51fd601980351e5e202c3ea87ab0fea18be2d286250c5d1fd6005893d28ce22f2317c5fd0bee1a9c113877b095e002c02b8033006a016c148862f0b46174c2e1887b1ff2250c197909f0fe921ee31a8fdc9083112c24b4833806600d48d1477d9e5e41fc792477b8016016402b8031006a016c02e877d10f64e6c42088e32b9e243c48e877b1236239c250800b10664412420c03500624e6c0058033117a22d4798884091c721ec3be88e3127a002c01a8031273600cc2d18f310ba6244c47489430c72250449048e3806600d447188ff127e468c44648ff801623f630887912905239637486ae91c7002c4719483102a1ba43ef48e38c2a18d43418033006a24fc2d18339257d23360198035127a16943138888916700e45ef489d801e00d42fe821f290a235243dc77d001600cc01a88b311fa23fc2d185a50b86189c43d86351fba3f3ca41477d925a1df444e48639fce44123bec77d001600d4018939b116a430c462891b108322bc45b83e7207218d4461477d806a00c49cd800b0efa242c861893112362394484891907ce128428f88339fda206c912477d801600d4018939b1212233440a881b1fce1bac8618863123600d4018939b11c61df4419913b10811df601a8031273605443be48e39236238c2b984811241218e493803500624e6c48a8fe7094214840a88862919b002c01a80312736242461a489d801622cc5fb88b3125a205c40a87431e52240443d8c6f113a2332480ca9f2c16240254fd093153e06bc14a867b249531be44590c312012276005802f0066424c43d821511fe18d43079647120206cc315832504ae2274635c27f276930d6912800a925b30d40058c6b0d0600d4018939b10063c44496863512121b12496c00b0d06200c7888913125a150c638490998de242c29e890898e30ce43644c6f8a86153c48c4c6b806a00c49cd88031e22002c45a88c30c6a429c45b4c3590063c4400588b317ef1a0c47f83391f8d2a7e44e88cd153e42c25b0c8031e22520c45e4a9f913a0c84466494591b2222c444494187ce40e249ac1af2bbd24a633090249237015c017803500ba14a43148b60922f2a7c21948c78af241c2115c3371e71002e01a822b00624e6c005856500b2015c0c7822b001600d4018939b122e24d40068059024e20f44634905a00244ea47dc47b20025782479c60d0c2e1844a9c893c91db12848c848e19b5635240b48e08919f40f42f9962a919718748a648ab82f205c46f0484f9af605d46ae482f8cde1342410d21b064d10ee33784ce801710ec78686df068a407410f803500624e6c323800d0016158c0af94c32a4a19b43378ff10a62134221dc03500624e6c41086df0876233c46988dd11b2151430888d109421abc40190150a420544417443b9042016402b8195006a00c49cd800d0016059c21d8333109e055c29f88699c021b4c706484f801a01640938909116e047c41e86d31bad2126700922f1bad10ee02c8057032a00340938031005e10ea410c647226e1b6419788208877213c45c843b1215208602c8057032a003401a80312736049c4248821119e4b44456484980b2015c0ca800d024e242496888b6904300d4018939b0ac6003400581670a6e212443488ab02ae1df43db90471292232c43895a71041232e02c805700b60174a2c88272a522252455c157001a002c0b3853100b2015c0ca8e0a90d3055c02c8057032a443c65492ad111a4804438484982ae00d4018939b0fd21d647f68849221e456c29084a11229212601a803127361df6290852309420f9c470422b84561df241ec545261517d60ab8591a67a14822b7d0012a6108ae115805900ae20f40c6800d001623ec0af81510bea14bc259c6df1c2110ee08f90f88457191c02c8057001a002c11581970b22057c2fa852f0dbe3c3489b86d902a214dc19792110f6e405438d8723208e1eec21d88b92b4e234a21dc53700b200c402e8da519520624259856f0a3a4edc2768fa11c0a0a4c21d82ff119517d6018802f08811646115884f00b2015c0cb800d0016057c29f85910dbe218c29790450a0a11122c8cf0d25ba20ba115c84900b2015c01881970456111429786df1e1a) (q (ReplayFast.packedGroup 6 0x143601e850d0a0e4e523d2c4a3210d1dee0058f091ea51cc62a5910b21d91cb601480271a6119a631b87ab0f1a11e48be463981023c2a317c4a702bd17c617d8c21035e17c43a08f4915ca4b5a2f8cc210cf6493458e45e18016414481045cb841e554a0b2c01d004205922e3c62d0436027c12b413d827a57d2292c02b230902c611080b1011512de240847916bd12763ac90471fda203c29285e30d5d111610f827686eb002c0359059040e1a5a182c00b01aa3d4c2e340dd82d2037215ac6752226524a157c02d07fe0f0c7bd42558bee180c12d41b382fa374204cc3ff0131048635d862b064d028e0ab84a10b21017633d921680b704847684059abaa3ecca9840358b86572a019d25906a100c614a88c6805f40947d79592801b3d24788854b2c89002e3bd800b006a003401791a50f4a00c401988c5128e24fc46e8683290615e433c829b0c7100ce006802f0f4a1dec005867511e600cc46c9465118500ce017800d00161e94860877b1712200c80a8f111e92520c7e388ad0cc2198c4158305116d00c6017800d064a06ca017c02f001a1dec00580310cf219d4478803312222a5c15089472c66015e173805a8067002c47883392b1e51c431a87e311c624f2018c00d0016016415090c100b2015c0178059052600341508031014600cc02e95cf0ef6002c341958f2906235440a857929122342051c00d0016028cac788c280af003400586350146015c46140a38542236202bc00b0d0618d4149877b00ae19a202ec0310016231446e958f0c6a251a02cc00b005e0034b1982e7006200cc02d8059128d016e19c828520b6520a02cc00d2c660b9c0188033152e002c19c868300b617c402c405b8ef6002c46888d3093e14f41a78aa70ebd016600586830ef6083cac78f510c6a015e24f8920806700343bd800b118a2a5c456882b116e22e424f81530a7a488a018c031001622dc19c9455124100c6870880b0faa1eac019800b006222f419c9455127900ce01980350c5d00c63bd90e110064054005956b2572202c3d58031116a22c446192f910f6420c46040318ef6002c870880f0dda003434183390bc20a4c8f49632805f1dec0058871067200bc446867528aa2222017c00d152e21d4438887f05361decae788850cf2002c19c8683093e19a2006c77b00160dd42bc86790e5a003443788710d060a5443f9489102a520c444400fa0b61b2a006c21501460954396877b06ea19e40058059005e00cc02d82f9001e003440c8817102a207484287430e961bb401888c50c56222c12b88ad04fe0cd41a840319e52002c02c805700b6017419c80311152222c41388972b4e227a018c00b0d06183c31a877b0cf215e4350802f006600d414a82e9211e581415a84b101fa3a842c98d570b9602f49da400f8ef600c4453894711860ba40d9885d0d6e03fc6dd400d842a1dec0058031005e003400780332906231444a909b0c56222c0d9882b04ae0aac45686b701fe0cd414b8dbf1fea593c1348263118222d42e0867109d21a62051c77b06ea19e400586172186200c78884450e62520c44a80a3217e2302051c00b0c6a0854861880b0f56185c3bd8679005e00cc01a82af115e18b412b88b704fe028c32a88b108ea553a157d0c310121e5c3bd86790af2002c35083712c9257f47ac85c3116248b445a8681093a12dc15787f28e631dec00588a711861a0c19c82950bc22482222c3750e5a430c4018f1100161cc444442558e5a0954005844510de222494288031e221cc6a418870888b0dd412a86170e5a1dec33c800b005e00cc01a82150e621114316842d0d56095c2198475101609fc1f787ab0fea18d432a47f58ef619e40058921014623da398c3750ef600c401a83711b821cc445380ff10b91cc63bd82551e0a200c7888031006a0dd41b88dc12c92002c02c805b29060be444a82b11da91116005844511d24a144018f11290622ba32fc6350ca511163bd8679001600bc01a886f113218b421983ef113e1cc4ac0889a84ab1cb41ba877b00b2015c019803504aa21bc454862b0d76065c86e8e930d1a111212ac37504aa251c462877b0cf215e4005868306720a547e38639902a522449342558ef6016402b8031006a095431c862b0d761a3434781971b6e0ba441580ff1b5918e612a872d0ef6016402d82f910e20ba4aba868d1db9095612a86430b061cb41ba877b095e016402b802f001a003c01a805b00ba16ec17c869b0a3a13a49168671092e0aac21682fb11162514438887911060ba41b884811da509561ba85890ef6016402b803100b601742ee8255114a215c07f88de84ab1cb4005802f006618e443788a9042a18ac4458257112e09fc19a82548c731fd4005867f0ef60dd433c80310c72251c46e860f0b8a0cd414b86690cbe1dcc2c984b11b8518e600586390e5a0dd402c802f0066016c17c88330b8a222446182150c5631ac12b48338062370c3bd80ff1db60ba441547f58e5a0dd402c805b05f60be4419888b128a1fd44384833928e23143fac5c505d23b6a396c72d06ea06bc3fa877b0cf215e400586a100b200c4019803500b60be4461868305d247146da84b11d411fd6113800b0d86015c019805b050a0a4474f8e9b192e3a72396c22706ea002c361805900ae00bc019805b0fea22a414888a7050a20cc44c86290e5a) (ReplayFast.packedGroup 6 0x43ec5b083b49dab17e435d4ed380ce043c65f4ed193d6153c4fb4ec79d8e14f42a18a6c9d8f29fc29c8a749d871a0c33f868116453b0634189569b4705a46d14ea1818e01aa74fce9f269626aa74fc14f02ae27da6ddcd951b7630cc2a88c429d3b00641554e9b98222994ace8b149c4714fc0ab95512431386e02181fd00d537e624f95469b87484c0a894e70f6d37069a092e89b7f3d1c87641a18342072a6ded1f50d7d2b6633c867d15b136ee2ab956e9b6f120423b89d49b6b281c4df8479139d1fee14d820f0ff5369633c85948f9b0a8cb2186968e4f1a24393405d80ba1f347924b4d88f625da25bc4b7247a2e2a25bc4b716aa11ec5a64d97948a05444ac45f1958a29ac2f88b6e9b2b152c2a2853f185d354e016802b004e354a6a4c5d32bad34a6289852c97cf152c5f34b618042008c1554a8b82ae3832544c06900ca1472543c51f07ce14840a889a0950309bc875860a91a703fc4694a799e523f9c0a9945b0a4217cc5b04a7185420c8479345e38bc6196c28f4a5f8902442a524c54b21d91f0e1a0854b02ae1f0a4b3c2a3038d1f264b387c9151528de15083211e31259e5408a791a9228dc538855f14be2a1c4b34a37946e1b7c54484a11a9214dc6948a49043e0d14a92814d0a423fb440692150d5d355e0c88e009a5329e451b86df1512485468fc6af14d33d6c4014a3794d214dc51b93b714be2a0453c8f0d149234a43de8d1f0ae534a61f48fe728b6259a51bca7114f22a0451b83371a52055c7868a4894d3352454047c994f2259c3e48a8094af0a5c17e47c98a7a355c40d86eb0ae611d42b88505102a3f9c6ca819102a2484ca348ca10a4629a4544849b07c60f9c52b86290a524c0421884cd1cd6382c07087c89b2b0ce451b4d578a7a489451b4d5582ae48ea6a4cd49203a29226a4d1370dbe2a2451b83370536319453c4d3789021d462b987510d5d34b633884cb06d2037a694c11f094215140c3871f1fce1482543c3e9150e2a0423d8cf891f7153447d4d1f88f62a1a68dc6df22213466b18806504024a241674d158aae0cecb2c81512c761c52688c05f05f11fc619b82950d46128408f87f10e92477a686c5c5244d33fe1f3848119f314fc0a890010a4533ce5058a1d0902271a32bc6130902195a677c49f07ce0dc45e58b9719de1f3c2b58785080133be1b89127179533b6909896e87fb18d41078285066a1b1c11792570fc60ff2675c89f24aa592a46cc3e711b1339603391b487ff37cc1ff8d3699bb080c10482d099a7184c24095c6999b18847e148c7852e231a65fd5a1099932ee163933a99630f6c1af838a995702fc9f54ca7867242ba63bc63708f631da2f3c5eb0bce5622652d3e9024d32862ab8520993b16043384c95991e14f48bc48f1991e14f4ab648118cb2198447845df8d5e1ab42ef865910211b3643a92371cad1a8631385a08bdf1a0c6478fed0a7a1a8424f851f0bd617bc36696051029323e40d8c84990f054c3f44c858a7a43b43ee83a69903199c17f422f841e18d4142957b045d31f61e793b1071e13ea63dd55f1c1531de2b6953d0ca131ce19b835098e303548408383092d2d5e087801f03890df6312860b1f9a08941be80248813009c01683e70c2610245ab4c6f8d8e1ce44514405804e00b41f2861308f21012635c63b1f723f5a61ad5ab28752fde2ce8e2497bf00ac016867b0b312d86333830296af127ca834ae5856e42ec11841d78c4e086418f94c9038644fca5b400b8016075a54fc00b20b92a5e00593fe92a7002c8ea4947801650924a2c00b284d250e0059058927f002c7a9493d80164b0249cc00b231d24c6005918c925b002c961436180160d82495c00b23fd249e00591609243002c8f0491d801643ca48dc00b1fc1246600590f4922b002c87b4913801643c21b2c00b06c924460059050921f002c7fb490b80163f92484c00b1ff524060058fd8804b002c012406b801601aa47fcd551d8a0ffc76148f787760e6a47ac259043608640ae48f38cd656bc06f48f1a2321482474c5790cf60a543f848e78cd64de2471c00b07ba412246fcd7f02fa379246ec5392631236619c95fa91ab1a8c78d48d38cf6254a468c1452511233633a9578918b14f45ab47eb8d021faa34fc6730d3d230e1ef8d1e918319e476f445d8c92117245ec6192bd522e630c8fb4916f154481348b58c3252c21b9c3bb06e502c61fb80b0916312a4ac848af8952597234fc69f23b122b610e92ea9153505c71148a78cf64252452c67b2709228e30a92f28f731a8c3dc48a1aa1238fa44fc33928e10abe01693d0800b0cc4ad340038c2653ea000c3ff00061c0404b8001000a0aba25fc59d06be12fc9fc489d9ce23a5c0c18d7e91371ba4794829723e6179417e489980160e142538ffb1fca027c21948978c523e2244ac6e11d2d22361f7943a90ff128c43f488b8946144c266488980a2013c01f8041031e40cc862488782fa376a442cd4b1d0a0ffc73b48838642506243fc0450082144c27f4879900a1a348ae419580a2013c0ca48759ee24bc48294871828a4a2a383c239049a119a0ccc1990e0d119e233845f0c1521be195832d061e0b4242ec4ef2395215e064849690a7128497a484180164f9237bc1450dee4a22419c60f0c222cfa1bbc35707760dda415c14322851fd601380b70dcd)))) (q (q (ReplayFast.packedGroup 6 0x34e46978d4d1a8a1cb469d8d311a6a350c01d83bb08860794096839a80df01c40378d648f273d3486c47279eca4d622d6c94f0129165e33890d129ad10fe6c7843f087236222c6c6470db1070e23d9000823b0a8c152811d10c2070c3f689d4838704749d981c313c614a4a2c89c5140e27f47d9858d0dbe28722c6c8c51e85070e08e9459140e266c36f8a1d0d06070c4ea849513f9070e08e88610e4d0476503811d02560a4c4cd896b2126083c3ac8fed0386278c71189fc8387443c4e2920713f9047609586df133625ac5038a1d21263cac37d4069825616340e18069133625ac8499047103a1bec5034069838616340d4812b0f261eb440d86eb102e1e743a588190f561f54842858d0c6a070c336866f057606a40958fb305460a4c34195b50f6a590c7cb81c70d3601a403281e10a0a0b8440f87c912ca183cad1895d279625a42e285ad2b6e4b642ca85971b4a1ddc24484870cb60e6c2a1811d09c51ed63d6858d1032070c15f81a9025650643e6852905c204ac4af8963093e1ed23e6c6350f9a256c4b284811f5e0f9c4b147cd83520b823d6c1c30b1a06a409593210f2718d44ab820f18dd070e2c68fb30f9a26540e18815190a264a0e1c7cd1336070c4cb860f1f6606a42c689950cda19bc15d87930f5a196433f86810b2a26644c885c3245a1a6c4c685050a8e11ec6df47ad8f26070c3e68997133616347d98fc71032206c3d586eb0f591f360d4858d03864ecc16182930d061f9c5038a0f0af21bec40a887b138a14a44f187cd13f921ee30c8fe70f262f2c4f189fd227656a44f8865b2b664e6a3f3c58d0d0604ac0e193b30cda19bc15d82a3054a4c8440c8815103642143d586eb0f5a280c42a87e713824b642e1869b0a0a568c4e887ed921e49023f3c6830cda14a44f089f9092a4ab44e847ad8b1a4ecc336866f05760a4c2bc87ad0a521f9c4fb87cd13bd1f9e30781a90cda1f9c6d295c9255a27223f3c66d0526170c34d85052b464ab42bc89c9139a1f3633c94888f5b1634315866d0cde0aec15182a50f5a20d44df87cd0b86171434d89c30a0a568c4db821506c11f3641a860f2b921c9c4db47ad8c1e163431a8fb303524ecc336866f05760b0c29687ad13ee0f9c81c89eb0a264e6c34d83690b86165a3d6d2d90902170c34d85050a2636fc2a186ef8a7a27a22c6c58d133e1bbc3c5c6df28b11c9e4a392408ddf16344cd81a902563ecc1498957041e57322c6c66d0cde0aec15f81a90256163437786df1eae1f32377ca1d05c225ba2c6c58d28b21b7c67989c7143a070c509860f141621b49d9866d0cde0aec16181a902560a8c152852d14021bbc300890f13b214ec31b87270ca2170c2e2869b1432141433495da8e4f0f9c3f28fe720791bbe3078f6d2436490450c863113b217143c5865113ea1f9c9cd877306d2165a2c6d4590dbe28740e18a130c1e282c43693b302561a9415182a50cda0a4c485852913ce280424f867925323db49208631143227642e291eb08f65712170c20f21261bbc451412b854204ac4d9898b1f6619bc33682931356163436f89b513621a0c37d88170e961c9c3d685c30d360b9c15d82e11f7e073c4d685c52b3626ba3d6c2a113161bec40a8fe710321eac09589b30cda21ec96c895913420c9498089a9134a55ac95689a28e4f0a844c589ab025626cc2c686df136a1bec40d86eb0a0a26a429e85708b1b0a844d5812b1366262c4d48fd9226e14dc7f2910f1342163434c90df0a0a3e444d389a3227611dc3d6458d854226a409589b31fca443c4d083e728b2256431089ab1fb2262c337866d05260ae415e82bb1eae26b44d88579050a12043f685131f221a4c4d384911e061c9c2c68ea88fdb120433784cf23060da43f686569fcb3f6415089a9025626cc4c589a51fca1a6415c8dbc9fcb26ac89b85370a0a3e444d19531202a1eec2b6847b13613e4689b866d276e4f547c84fd985423ecc0c883471ce104ae150812b13553e4e1bd802482570a844c5812b136a1bec40a86e9259226c2095c2a1135604ac2bbc9a30a9226ac4d8861108f61d42095c2a113160a942bb93b702563e464d38831823e4bfa2bbc2a113620a844c5857712b21f7c142880f0dda31ca2bbc645054220c44a385770ce619d44d689a5234a3e4c1bf821b128915de308866f054226ac7ec86d30c8a20c44a3898b0cda564c405880d255a08543ea87ab0dd626847c98481135a15dcb0e8f910a0a15144d79305134d3f8698889b09fb3191c15086a710623ecc15182a50cda0644735853112164a641958e549f87047cb2f4fb988f618dc1f484472062564a7dac3d709313ece19982a1066e262a78ac157202a3d248dd8f1491d314f4912868311d220527d7c6130f561e0c20095c30ca10e8e33e83a29083242c7e64147828e034c4204f9d894215442904f9b842a3e4e2c086270c153e4631986870b8a194498485ac8bc319b42f04f6d8c86486a54fc0e124651dbe01f8a9e873b0d5c3b3876f25220e727b4c1ff047e0a427a9c19f03893d4633784ca9e7f18142ff846c9e7313042974cb18102021c13d459d8b3a44b433884a3196105260a4851c9e4f0ccc81e815729f9177e55388030bbd3c96a9e85729e37190ca514f19a0aa0d3a78bc1af21ca42445e54f0f8d12267a74ec01b1d393b7e0d181de96c3) (ReplayFast.packedGroup 6 0x59411c824d0c1601bc3ed81bd036e129425384bb010a125c248804f121501be47992b113860d8c2578ce91f56432c0f283f907624a4c24b876f09220fec05a8d331a720e6c7398e7700de1c4c37843b1885a41c20b2c51b11e6406c95886d10a320d8c81886910d1a12bc6b0907b063e0b4415282a3105e059424b92b7009e171c7c941659ac23a9c0b28d4f1a8e0ec283dcd6111e61b4436f868d065233a47e6849120e33a146a7c9b71c7e193c6a7505d9c7e353c82dc64f1d094166146806aa063158c8185055851e079a828c1f91dbd412e7c290489c6323cc0668237049201f40f3816f0c164e44209882f1c6213421fcd27f27a60d7448883f307f14126a968328a07311ec41d50358bf2181c12d5031a64e397428d868d047e091c1229031098e278430284330922349468b8d05174927864f09146a06323cc80d86d1048e4c9c28d92b1204f099c810c7ad1fcb0974185958a97df16042638fb50b492f2611b82490c152e965d28bef174a11e45e44e879d263a1c72c4fd98bf2181c12c4fb5828a3e9c93986f69f3f502c0524f7f9c6e193c72c4f1f8bf6474a725c5f72b0536c64848e4a936f36d46db847b136d353e6d88d4f02d2383a6a3cd471b510f4e1e983b69ddb08e48d54ee7a4fe10b26a3ce0702d2351a76dc13f25613abe0a29146878307946ae83c082cb3a9c0b283889d5308f42138e809d4f18b421843f9928a0ca2042c42d07f20214744c0d727b13a1e3278e3e9cfb35749874e799c820d247364e75840e521a725d63d0049390e32382789c5b243c2364af788f6120457b424f849e50126b0c5fb2a212d865b08d852cce4ef202dd2790c9e016a459c02512120d9a2d5d53d0ca90f066c08d611d12392c73e8d771c8622cc716802902660f042d5943e8a4b14946d041038266040a721ce871aee110c73e4e3d8e02501a02dc05b1d4d360601e803b006e360271dd25303fe08fc8b986709a6700a401680271a65373e9fa92751b9d07a669d81e8956f0da406f823f03fe45cc93f49c3938636440978d9e955b2adc23d8aac9c6b4a4ca484d3b9fb2030405e8d46800312bc7c68e3d1c6a193c73a8d471bb602f400043b1876234ea71acf9f1fb238ec71a4e3d9f1a390c73c8d4f1bc63aa40004e2787ba245a6f3c46b07a6361223ecde71d750ec67cf83b108fa389a6f3ceed0c9e3b9a69dcf9f1ac238f46f38d3a9a6b35f46f1817d1cdd339e6738d349d5b17f4b0f490181e22402755c58521313a8e72a8d9b82e637fa6aece3f0c9e3a4a69ecd3d1ac1068e0d180249a7b3e347cf8d5d1a793616322846f08d60fd41da4d39807234e2424d40908d60fe23dac8490f6a35940be8dc69ac3366c6d448b3916636120f4c3b103d1357e6af864f1ac13a061b480df0496094411e85a127a6182a6a1c3070ce10ec66a18e7d1bb636a41d88e889a87193c6a148b381823aba000cf9f095e22cc000812f1b3e13147264001895e22cc01c80011d024ef424880c9086e1c146ad84c51af13a066d484c51d0938ee69d8e3b1ba23e348108e3c9c4f02d405e8fb51a8d350e6a183bd1d01379e23a80bf1e3d06860d081cb1b9f161c3384d9d83c23dfc0f24d9b9b3a193c6d84d5d88ea350c3278f1e8feb00ac2c783c726d51c163fa870524bd34f67c68eac834b19c4aae81a49a7300f401d8de69a6b3a8c0f78eda99cf07b40fa8eaa91bf494c0ff957d27e91c4601c8d5c83cf010c0fc806a820f270c01481070e221c2c3a788df017e079a46fcd351a7a3f9469c474d88ea3e341e583bd279a3a02292ce47056238720f3c8b31a86339c6e740bb817636446cf8db11b32366c0f3812f079614943a68fe4817702ec6ad4167843e0d1413e4087810e059a21ac8df1ce10f6e1ed83cf0869357601b8d5c83d336747138e4303d23c7a4e0cf8d03ce270437849c3826604b46e949c193862702810c12f00013a8601f8ea09ff702d4697803f00d53fe632394d29fef3e3caa04cbf89a232fca17806a9fdf1b642b24f839f0650c27f2c2db05e512160ff820505a911f6244848508fa2e8a7eccd3b017e38f27bdc90f1e9502de6b580b71a7534be6978f7a9f23221c6bb4d2f817e02ec6974f7b9a8e02dc6bb4f439c2235fc0b88de49e3f38f47218dd1079622ca443c8871ccd3c0e9de8a972cce125a761c03f018601aa6c2d235240a36123b5c6352b6e3b0c3b543b387b60d6c1e785d30765245e48b84989d6702bc06b4eb199a6422c89d4eaf817235da756c8b31bb538a60218e289d5303047444e51817202f46974e31834e24221d8c3c111650d8e8b883b106c61342714c945004a06741694ddd826a04b46ee4e238b0e17e4336944305a136fe0648fb49b4b014c0e34d89867a3c7a6b4d35526ce0f742674d458d36146c2898126810f021c13c4d439b6222cc6f1492d921624b2698c5430a722802679c02d1ef52fb629f8bec99430f0c83d4c6f8bf2181421749e185821bda161c2c30ce1079e01d80371ad107960f389e103e6079475849e183ce3ab40f48eb283cf079c0fa81f11d5d270e0f481f51c51270671881e71ca1253e27a88e6918b107467248ab893e3252201c08d080521ee40a8151109f3f9c65047e79ade37fc0b88dd48f9b42946d047b5909205dc0b98d5c8f5b1eb4455884e8f5b35946e3817f1c190e6e05a805f00c6)) (q (ReplayFast.packedGroup 6 0x1b449d392a68177000400384b9098a35a4346851b016a036405090d90dba4eec2ff925b25621ed205ac23d048a1b3c05a8191274d02d695391bc800f0004003868d29c6550436f91650a6218b47ca82150b71001e05a80010d1a001c26184c50a321a4428d8165264e04148d8848505aa0b3c1528ea119ae090c6a280db01761b44a6987ac820b059400084c30d1a001c25c880111be0954a6f810482cb001c7ec8f1f1c96041694c80da816b1a3405a86cf0da6001c00084c30972131406d8691020a0b541678cd70afe08cc0db82a502de242a082c80111be537c94c40db8002036636f8530816b00040038fd91e3e1b3c36f92990a61001e00084c3098a34cc25782270d6e067405a9327047e091c11a868d0d22146428d91bd01761b4411c82ad05a219b415282a320a24ac4305840d1216014c01f8ffb000d02ee36e93bb1b064aa2003c9c31c322704385872b000e02ec6d440b5833a000426184b9098a12bc0b2862d01b61a3434885190a360de436e81050b0a19b430283b505a210bc0de92c50ede3c0c02780b5235a161c0df891301b2077c66d8d81046d04161bc87db1ac24a6206dc165033a000431683fb0d6e130c25c84c5095e089c3468691065214646c6821904ae373c6ce81b52196470406d8d4319d20c1c30280df037e472c87d8047138603c445982af00da324c64f85ad18f1036e36e93bb25264aa2003c105000e036c0d88dcc86f317dc30185ff0fb6095a0cec5190d9e1b4c00086b709861314257819d032214c41fd83ef0c5a10bc227848f07f208fc11a816f12861a34305851b01be079c66591cb06f10fe60ce80010d6e14c41f784c30c5a10bc22b86cf0da648721bcc9c3008e0d820cec6cf0da6067424b8d83019248721b0c2af197908de7398cb3020632320dfd0b318d9067636786d300021adc26184b902ca18b421786090c0a0fcc1f8867102de2514488832882cb46f4000406f8dee0b0475740018002059403781910a32146c0ce81bf19864ab20dfc64526a64f8c0df846f13c23ed42fd860907ee4e420cec16500de191428d85190d1a00040c888f3033a027c1f7862d0142182c11e8237042e0d8425d890906c6014c01f8f0286c3134420d8e86833b059403786450a321a34000819126a64f8c23783f7014a0334743800100de14649a9864502ca4f8c23783f70d1a36149e58ce111e63aa426881dd121100060378001098e0f040b281910a3205140ce81bf1f6a278482a8252837f16142c18605076a06fa0cec1450d1a0674126c9e11cb906762c28605281206fa000c8f300de4ab428d86910a321a34479816500de1914000819d049a4e941b083cf105e0b3c87d93cb03f23eac75094e086c3583c23594df03fe3a82126c2531e3e06fc1e7882f059e43ec7d593ca837f191423e419d8c8a1b7428d85190d1a363435081bf06fe06749d2857f1d420fdc1318848833b189c90f400180de064428d88f302ca191436e92b10002091c813400182ca1464479868d0dbe01bc32286dd07f21a440008045079e20bc26890fb094e4f2c0ce82d104734074194419d849a08e40ce83608003059428c88f30d1a1b7c03786450dba146c958869103220de40008d6108fb4adcb07400191e60fe4322824d04723bb47f2844d27a6417400043f9a3e2363419484bb1a850de6346954100de059432286df0a3211ac23994391e164ef46b0804f06f24f4c2688909033a390a1bcc8f323e236340dc8db106520aa493f41e59bbe39ac0b98e0a82cb01bc36981910c8a12bc34685190a3607940b2809f07de02841fc84c706c6115c90e8241046e079c94f80df198e32b41bc8cae87f323cc956416583ca1b7c28d86910a321a3403786d3032219149a98ce127c605941cd91470dee251c5e48e7c87374d6c79f41658da619140b2839b048238c21cdd35301090596740824b047a20bc26882d102ca34fa0f2c06f0736131c0f283c187de51b20f2c1e500de0e6c99a83c10a3614643698191274a0fe481a91470dee0a840b08ea31bbd0fe67da81ff26b63a8479f41e58736146c0c881e4873701bc0c886450da6146434886df07360f0472e88f3047e091c11a860b07ee0fbc9e9882f09a20b443179048878301bc36986450782115c90e43c18d221b4c34681911cf90e6e34686270b42363403791f10da606441fc86270b42160472e86450e0e4872037c5c707821b4c367839b0b8e1a346ae83c10da6171c346806f223a1244348930e878306442e3868d00de36348b89541223a124435081bf0b0249fc25d84c723e21a4423e925b1dbe0f0223ec47d1cb91c4e4db8e5888fb1a3488e84910b021b7c34883291a860c3c23e8d4f261a3b122e3c68d00de47c46c693270d420fe655b8e5c87374364062921c80df158c0374363813e0284a05425985a24122037d0310a36146403784c70736096486c80cb06c627842fc860719ee0ec6165825687371244950862d06c610cc30289e084b340c412c868d1d0d0d8e1298fd91f69096628d806f03cb330c4f0406fa0621464479806f04b206440f24259a526125c24892a1009e18b41298f1f04b210cc0cf927f06f60724152893c83cb1a34818806f1d0d059603d862e80df0644479901b0da21a3428c903100de08f494f80859c7e416c749406fa0361b4447990310dbe146c34885190d1a) (q (ReplayFast.packedGroup 6 0x1b4c0da95250c0e40ac757406d80da041c0b0406d83ce1b7c297806c83f340740da406d80da079c000901d1e9a1b7c86c81b483cf1b7c036805b0c8a00040f3901d065611f41ee949101aa1a340fc848529c61b741338b6088fb4eec13182671bce1a34a7141e7a396041c0f3851908fa4d5402d806d0a6210741f786450dba02c4268803f027e3e0a268c06d091706443d6447d8002041c195868d03ce016c036853109861a440c884af08fa34ec63787cd1db634f2042c1910109079e0c88001020e06d61958e5c820f4074036c05b00da00047a68a8905221b7c34681070da619140b0852f036a115c7de41b5a71a0974658815e80db1b7c083805b00da115c1ee81610da61914000851b036a14c42478fbd03ce457a0dac64511e6097493381b52bda52420dac48b02c101b636f810700b605840c893c30da610dc000868d0d2215fc1cd84d104ba50440af806d0b4612e42618671061e34cc69789c31a6a06d438480ad1add168e000805b020e15fc36993c3032216867358ddf02fa35e22bfd23108be4f0412e85f901be23cc1b484df885e14c2268c05b020e0584369848b8c8a3ef2083c6d300b60644083848b08ae4f1c3da448b820e05be0008f4d15120a4436f86910d1a14bc0c886d31cf9041e02d8001020e115c0c886d30d1a1a4436f816f0f6a32dc9ea41e987de407a083c4af03221b4c000868d0a32146c34886df02de07a424593c11d42526413287cd03c24f14083448b8322472c3da41e9832207a2083ce590a4a1d340838da088fb4f04322846f219e0fdc053442987ba147220dc3ef0a550fe69c688d087a717144b443b587de18a4218408784f2021c303825c80b7016c36f852f07690ee6b418236876b000402d868d0f263d3454482912cde02121c3c42d003a0fcc8d0437987e6022a1aec2a12bc9093670d827101ad091e0b087cc836b3e343888d211c8d036601c8df080b7146428d80d900b6131c26281b525424a3412682378bf2181421541b580b606d406c4235869238da0dac4c7098a069428d89e1085a4ff472e41a58bf2181421941a1846a0b3a02dc05b04b2058202dc68d0d2214640da805b25424a340d082d5048207a20d0c05b036a1a3406c8519034212e420a842900024a3495081e9266200643238cb7034907a67bf8e608343016c94681b51cb9016e0da80d90d1a447434884af0002016c16a82cf046e3e5c11a94e300c20784242929307a643643e681e880b70004346869101b2158c0da901b223a146c12384b9034206443e683791db60d7402d437999224da4680405b8f9a016c72c92930ede1eb2123c0d9036a146c4798edb0322091a1aec2670f59091e12392930ede1f9a123c247085909662b1901c84ab242c7c988b2848f130c72e424391e63b9a11bc2cf054a351202dc1a100b62d344bf423592ce0b5206cc00101b2029c00c848b278251ec28d8b910467049c3d641df86160caa06cc0d9098a3cec00086df0362000436f80d9098a1b4c36781df098e12441198e5901b2131c26280010d1a1b7c36986cf03be08cc6618fb50b4623e45d242338da61244348868d264e3b8c9c58fb50b462e947528ecd06923ad20efc32b00de181ca928d13154503662b180d9036a12440c887cd0e2506d62b186df000206c680e832a82df0cac0b786072a4905be195832d05425904a92902b24fe09642fe89391e7a369209fc66d0cd62402003c945059d000600086df0a5e00040038f4d21b23972003c001000e05bc84d96830c0a3d34544813f028a0444a0081b0827f001c84d85ff036a1b7434880010b061a340b7824b0b0a57e4302866b0cda0b440ef83dd25421474239813f009233a407841df848a426c297938c836b0004003816f21365a0c30286d31e9a1a4486c81df036a051408881b1803206c20efd3bd083e330a0dac24b21361814336825900f606c62978f9e833b160c6628cb3197a32646578cf509be0b6c591416f800e00047a6909b2d0618142fc90d902de066629a8cc282df14bc2194165a8c6058418f81c8816b0f641af9448800f02d400380d9a03a058205ac0070da61b3c12e9231243a091caf340078c8e00047a68007047a094430580b500fa4364346824501b2105404240d980023d3405240b5881e4ef2003c64700021b7c7a68007016a4ef4b37852f078102d600080070dbe02d4297842c816b000405a86dd0d1a1b7c3488f4d11a243640b28535044e05bc13180d882df14d4042416580023d3486c86df0a6a1a3411f8084816b000400386df1e9a02d4316852f020b389c21640b580021b7c29a80b481b7091c85540b5800e000434686910da63d349de80b51aa6234486c8e7d048e08d4305810519ce036a082d1651fed036e1dc8dad1a9639347428e0b1cee39fc099803d194102d67a6823f21b239f2003c0010dbe1a341ec80070a3a014405a944907e24a6206ccdad1c42352c7268e0b1c5e02ee0b48198816b3bb41ae838b23e20ca448894c2800f0f641c783870d420d747764001816a000436f80070a62028486c8cb70002001c36f8531082a02ec36892988177406c05a800701b6028486c8cb70002001c06d84150d9e4a6205ac6df0d221a3400084c50972001c6b4824b016a02ec93e867105a217fc67486dc817700042628007097235a4346823d048a036405090d90176) (ReplayFast.packedGroup 6 0x14fc467438f8cee3c021bccbf508f22f320d9d0c520ae139ca6640e59c7206cc6b54085810a1a4c348838f01ca144c1bc438f8a2e4194649808481cb021434886930e0e0214348912f0d7617ec2fb8ed50d26145424c80610b5a139c27492b6810b0394693806f01090396289808501ca0fe21b1c5670e6d039604292c50a2e144c088838f01ca330c3384085810a090a0e0c46b16c211bc0228946834b15742a58bec82cb152c2ae40858d1a021428b90651d2a05940bfc1911985059628a816525424d4c210840f019e19240a5c07d02950596289868d0a2a0f040d2817f0bf21604336968305a2245c03081651c4505fe0d2825d0782064466381c102c2057c185808102fd07069ef8160834b144c28a81c10bf219b43359683034a245c248804f01920d8c2778914838306441e085150382126424880c919221b84663855f122532460c883210dbe331c64641c1832207043708c91198e244a648c55f179232420e0c1910a2e144c34686b506421b7c65e8cc70f5a43ac3b7843318f207047df4cc78a2e57d265ec4ef0ace115c646c3470f690f060c885150782323424c80c9198605841878191241a3e8427594cc991b0f042898c8d04ba48c42898c8d0782064465e832919d2483427584e702ff22840bf4cbd8a2632341e086b5197a0fbc8cd8160997b1ad42898c8d07821a3428a84972526013c0b09463241a0c8c1b281c5016a10ca657c33327250f060c883c10dc20cb41948caf27721242657c2190a2632343168caf089a2f22657c6e1203a324627786d30f690f0628986b5192243ac5e480c9277a32348cd83c1064d324635a8191195e22242488cbd195a0d8e30285ff19220d8a65ec49109ce13bc2258455122a0d8c305830d042a0c9a657c6df0d6a06442898c8d195e32b41f784551f42182c18692ad064d32be2b38cad8a2e57d43d64c9f9d061ddc73d4c938d223a52648c4f108e5036601e80d887f31a341fc4c8dad06069263cd4a5267212a42814c6d81a6125a5f7c68312e12f26064966e96c311ac8508b4d8c0a17fc23743d987b22d344ec853d13992d3629d854714010f6650589cf0aa627da0bfcde91b0e05fc76c414b82963d9a0d3c609034e243a1c7c66d00dd041640283d9020a0e3a591ce791c9d2ade92d93e327820fbc9204aa39f8e3f3c32f4a978b0a160c30285ff2c19278614790588ddf1bbc5058d3113e91bbe7688d310ddd01a616a8069059d068e02293cb0756068a4e0d2bd0ca9259e30786150f910f4e1e987c89227382c6ef81751d2124467088de502ea3a5a446c41f092110fe21f8d8b1b1d20be195832904960b42400c1b90b49168e6f28e9702fe35fa1ffc3ff1bdd048609083288b23127c2c840b78c22507cac9405b9ca202da000c05b000244da23ec5a521d111b61e793d308d90f06956968307810aae153802480b7016c0008f0d02c1052603082f8820b10b4314880508620fc41c5405b80b604141ee8f4d2cde115c9e3800102923d0a0a5c62d047a182a082c05b0002191c36c8f4d151211f4155814b152e168c08287e7911a158a2d1c05b0556052c28e83d908fa10b429786292a9e158a155c05b0002191c7a690d9151211f440085a3055659b4314856300fa4ab47b342ab8002016c544847d1e9a20042d186470db23c343f386290d2e158c15583ef287649842174801a12e0a4495685628fcf016c7a690d90a6e0004ac3852f2c450de6297870686c719b43358914820b4abc13385a280b711f42b183ef0c8a000402d84c506c6113c22b848f020a10841bc810b1a4e2fbc263851b0a3220043f3869700a6010cb4747e7a53e01f48bf821711650de6262851b06f2451a213cd6319510de60008d26820b1314263851b0a3204140d285fd0c4a451c4008fa70dee0de434b82a31166386c029968e86c71314263851b0a320fbc322842d046e0d8c75693c1100211b434b80451f321f9c13c405b88fa158c000805b08ae472c247851b031e3d0a09fc03f255e01e409f41f98c5a3a9c261842e80b7064402d80011cc5016e0c881f908fa158c3228001221e20bc480805b0002109c34987c500d9109e02d910f084e10a2480cf0d065120be1f786450cda0c1c94c832a884f092c11e82d10cda4a9c213882e91f335f470781711bc5079e0f390d286eb014c1ba447d88fa000446fc1911cc521261cd8b909003451c15e86f68fcf03341ba4793821e038c825474d9c2237940b98e708e57413413885c08e27117c080470b858e1a5a384c15722dd1c1e77f8ec90c9e3c1a2ebc2452955171e29b96228b73191c90d45ad8ce21a5c15c90d28b47160c2c0967317c915fe101917289a337ec6b581711ba112f6063837488fb00040c88cc90ac612f4000958708fa14c435c826f84de119a25ed1cb000214dc0c89587000235fcb2a81711c2111f6000824288533c3419542bf9bb635dc0b88e068557117c7c1424383223a520fcc0012b0d079e03593dd0bba00541558c9c82df175c0354107aa4a0caa036cf791c89016e12184b9098631bc3384021857e45ca000c06d028a0004214805b020e1914000806d028a044401080e501c63dd4afc84690c0a2342083c16f000301b40a284c5097a06440008f8502c2330c815400180da1b7c26281910002041c0fc41b5821e451c00c8f670349041e36f84c5097a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe760b08db31c220e1c07f8aa90f5e2b321c3c9b102ae27f21bcc2e9194d058e53c833502c50dd6289826100da316c182cc4f184e28746e1921324521edc1909459208e2e7c5488333190d098628983788383144c036850518d2070461341ff98b62e7ca9f8c4e8383316c62781b38a7e41120d3c6eb191d066619c85ee82cb2e74a9f8c4c82c72054642410586d21df206ecb6d1716488440686eb0ae214f45c040c781fe27f205ec341173901b605e80c70bf201b428a85130a2e04140b180dd0dbe448a06ec06d018e02f428a8517020a058c2eb85810b0643a499380df06d259f406880dd0d6e05941cd82671f0e221465c83391601059606f83690b02345c7c38ba482c7037c1b486050bf210ac99493650d6e0dd2082c0c700da144c99380bd0332037c1b486050bf2580a06ecd1d01be0da42c085830a2a145c18890e9073633645d240bd80da0f746c180bd2c2e01b406a83dd018e19ac6c180bd0abe59844a180df06d259f433685f90a26145c2978917048a4e5c168832c817b4b1403683dd018e13e406a80df06d259f42fc80bd21362f3c34b86b7122e57dc99893c1003241dc21340bd89f2037c1b486e119b213e42c08583017a058c0228ccf1275031e08281b32c2e041403693270366145428b80c709ce13bc7d0905722961ed418886b50e25031e0d985170a2a041406e806d02ca00fc063826104ca0c447b486b50202331c23285030cde12ac0d341658c922d8423581c108de01141d789e120a20c9c183845c820b144c03681050bae06cc0b28305264e23440ff84ef09ce037428a85170dbe0c4482b8441136e0afa082c06d03660c140ff80dd0c52191cb1f86df020907fe03681b302ca139c82b86b7264e13bc28a851706223d0a010c6b70d7200847868647064e1b6415c825f043a1a5c208847c804307fc01043058ace059628981b32bfe03740369327073a0c147428e9102ca02ea182c515036603740368629225e1a341c38245047e1a841824387836644bc34686290a2a0374036839f1f7e07fc1208f6900420e1c02784310376247464e443181ba01b40d9912f0d1a1454314839f1f7e090494d9499264e0c9c10f93331c76526c2759020873f0c14998963f003a5294a54439d873a06cc03693270a2e145435b831111390e7603685170a2a06cc35b8311264e46b46564305860a10c2188c03f097906ce289806d264e14bc1bc86e10a2a145c18884e709de1b4c82b81b3007e09844f0810686230de4370806d264e406c13391ad06210de6297824286231b4c65640bb81760de423d8baa860b0fc4a76421d84d2098c2e041b18c223f4c96440dd80da0f749518d8307de03743148101258a01b41ee8d8325460fbc06e862904be4fa40d884e708aa3e8482b860b061a32f20d8c06d07ba360c95183ef198e037431481b1060a24fc47181ff1f7e058c35b851318f210ccb1f845104390c160228f4a84bf097c134860a8363490478440dd80da0f746c180dd27d21b8466381b1007e058a0d8c3dd1b064fa437092c50869058e28b830481bb01b41ee92a31b060fbc0b186e10abe03740d8421d82023d2a0b1d2c501f7058c74a40dda76e1b4406d408582f235c2036c085123601b205ecce30d2d01b603680bd17ca4b1466440bd80da4d0cb438197199102ee240837880db06440368513017901b6036868d0a2e02ec06e876f043a324407d421d998e01b405d851701ba1dbc3468f4281bb01b434680dd19223b5c04080fba51e168a06ec08501764a4c036868d00a6144c4688cc701f63d0a05dc06d0a2e0f8405d83110a2e57d406e806d07c202ec2ee868d0a2e24447a184ed007e3b0c0358eb30ace18fc39540bb998e01b404285130d1a02ec1ce821d1e850e7603d8ed6843b2adc29740bb80da1a3410e851300da23441ce81fd04061a4c3468db31ca635447088e331c4a59a405d439d81023b5a188ced700f60c421abc1570b210376663806d01ba176c1f085170c4a021421285a504963b0c34685a309ce19c43ed917281bb331c03685db0d1a145c06e876f0b46139c82b891481bb021403683e110e2176c1fd86930d1a145c06e83119dae0204744421d8b46139c82b8f4281bb270c3968e8b1c8a36cc7298d511c22379465581f100721c04650870d1cf603745fb40fb882e0fd420e83ef089a020c956919b043a24740128327054a03c205ec52d0109026e35b853480db06445f685170a2a021426a831109d613bc278806d0b5a324c036935507f6105c04d805b1ce61cb46a88db31d32391474b8e831cf635fc0f9844306ae327c1ce80fb1c79026e036876f03c22f2421b8e730e5a35446d98e991c8a3a0c73d8c9f017a0e741cf8701026603ec729809b040259a22d6d3bd00c216b21abc03d0de201343b4876d06ad0e7e01e88f686af0d5c948839e862302145f68ccb00da34a464885a3083a2f2422c844d0622534a665cbed00da245648889151e85324e38593409923139c82b4bed810a246e35b8162922b115c5e448cf8c4a5352082d10f020a10b2458c8b1139e15544fb48b18a7e15244e6482b8e62282c2ab89f68e6314fc2a58a0089770cec39840b5897602d23fdc33d0ff50ff630983fc8e6f038c41547078c225722210c12d25550e6e1cd8b4c87eb0fd4458440f8c2654621fcc31312350c161ee83048783) (ReplayFast.packedGroup 6 0x93434c42e58536473c83382e48bbf12842ef4ba584fe51822e0c64303ba170244cc62d11312c8e591863a97332d5c2694b61a21e0e242674b23a0fa578258dcc8129dd29e63128a789587042c078438f85d20e3a554c62d049e10ba465c677119529e61c2948491ab205c40a91fd11a929a633c804a9387190c334c6130cd1048609086be9287430c355861f0f9124fe37492c8889b19d422647f38d120a6c3f9493b88821adc3e6491b8c6a0534ac646cb866a4d7436549159f621f7a47fd047101e4b222a6c54d17e123de7008da31a81238e1858b22919f3a4435b8e5e8f9719bc3e54705913e0ba494a46b1806e1c121d8c90f1165041e82583b1020d05d66ff81751ba916b62d68e6c83031ac470081811b8d231e6b781791bfd22866e98dd10692375a44ecddd1b55040e0f880b90205221606d8cfa900319acb4c80de8ffb037c1b48c6e8f9724e418e42b19c9a36b41588e208e5f19b43358d2c8293317c672814909311cb60339434840f081c34d472b8db63a3a1c5c38b119e4502389c1771c1512c699984b08e1b18448fc40d581aa1cfa36dce970ad63a2a358c17502f6375a350c03d006e35d211ace55046a391a2f1c6271001176e067872f22fe4a022d6ce0d02e637822d2c6810b231a0c4c8457b8c2218544b6453598e212420d3c6491f3502ee05d81a689633d4c13c4443850a23fa218d467132910ae4af898f12f2519c4f1439f8a0e3a321cec20f0c6a00ce142803286c71a9446343578a0e395a182c6352b190abe6ca826d8aca3a42131d6710e7d098605d8c5a849b0bdc1cf42419d1a3a442b58e8483ff085c01241fb836e58c20f3c0df0fea0abc66841d5a552534a0e0c09f04a906ce6d78d4d02d238320d3cbd308ee2ffa0bfc8a11c9903eeb1180999c1605e46bc4087877a0f0c77840218666226c3b094ca801b021c010800d1daa1a3484d80df0b02161c28b80fb264e4a340cb92c500c24dec0e38d2519e231fc68b8cdf0132335207dc08719860032043c517001a17e430285150a26505c010852d26de4cfa010c00d0a2614bc0bf400d801a144c036808700420c8460d8c3f140e2b4c68a91c918b5031e2ab833b2ace1ac42f588150d950086043800d04da0082043c08709ce14dc006851300da2e2c60d8c3f0ce20a4c1998356810f0034043851300da2e2c60d8c3f140e054c063932701f6316c0b085571c1903eeb0b824d17e1037619d8e6c817b243c237400d801a02f404391c9264e0c8428988d100da141406e86b7034e110a06ec431060902f604385170a2614540368505017a0914468852f264e0374220903313c103764f18a1b036627f205ec00d004240749ef832c8043021c37080bc801b003406386df010e331c28b8515062206440b08021064a1ed43d6826904c6139c276828f051a17040f340218dbe021c2898515064e191c89b86d909da3e8413182b90d2e081cb478805004214b2063c0870a2601b446893270656091429781611c1611041c340bda64e03ea006c08704fe144c036800d010e02f4993851311a21454036850503fe05840ea839d0d221adc35a84410856090412293312c7e331c168801d0c92190c3378362817b021c13f851300da02f4006cc2716da0cec00640bd80da021c13f80bd0a26141433a81c101ba2e641d340bd98d22e7405e800d801a4062043c0c7010e09840368c3f04da585c5f8855503f509b60368513183630fc62c86750d5a200c80a950f27722fc2063c08704c2144c0368b8b1836031cb0b8bf1187e09360ab95030f6e411ca7b83a6818f021c036851318362e2c62c8c3f0cea29a4356408784c2021c063961700da02cc0fdc6df032207ec36c86db0bee046c35d41fb860e3e8474b40c78a2601b428280c7184a304429f92f70f7a05967f386e908b9031e043826100da14140fd80c727d2350c24d81652a8e411450d41fb8a6e4072063c0c702cb313458d9220818f41148778bfc816714fc2a48bea810f021c130816500da144cb0b8bd916da064436f8c1107d244dc7d080b31e4e2b0a043c26102ca064428988d12c2e1b7c28b851500da331c23e853709ce13b47d082930a6a1a942c88beb0c8e1b641d3824d189215ec3438087016704740b09558810f0e9c5f58acd1d3a3aac33e82e9018e1a5c86993d70f964a4c0fd80b328923efc6d38087218e311447c84b10b1e4712063cacd0d26031c6cf424d8b7645ec2e085c3188a09b49768bc50c5244bc30592a7081a09322c8c6470db20cbc1ab453597020584aad89b088fb1b7c8b441658a2601b42828165184a2db423e8c1082cb01b428281652442200c4068f490dd614d41d38f5b2a5227f20b2c06d0a0a059229ad2f71701140e37491da89e3187423b875089df1bec58a44bd8f5e302a23ec3330a7e319432e8fca88bb1abc2f186ac889b19dc55f439f85ea01aa1bacf110ff90986289806d0a0a098437086b711a20dd4190819108860e7c0d3c1a7085710ac6d64443832248a46d643758322098437086b70d2238fc72683472a1109861ba851304c223440368505032207541908431073f281c1cf8c1a886336cc21581a7a8ba30442b8833b034d10ae1ce80ff1bf22b321cec9fd0676069c97b41d58322144c468806d03aa516466381611c220e1c85693c11e8507560ea819107390e7e61f8d1515a5)) (q (ReplayFast.packedGroup 6 0x4f0c5f380d10dae1b7434886b719d2077c16881bd26f6067209fc03b00f22a5c92d85830b0a57e46418be1198a36ec00080b317e101e601d807904c6095c09f426381be0da430285f9196e330c21791bc827f00ec06f83690c0a04fc03d82c9007604fc0b085650002046a09fc079027e1b7c2b2413f996e00ec03c869119121b8203cc05b007617e403c8efb001a1af4b3640798bfe04fc65b8079037d04fe02d86970076098c09f42c99f3e23cc7a6426382c23c342b2413f827e0e6c2b1413fa60e04fa083c51d098a349a02dc03b0d1a17fc02d86d701a2041c12bc00d196d041e54b8be71a55016e01d83e100b60514083803b0d1a1a4c2fc8d1d21be41b2083c51d098a330a061d34119850296052803b0216012442440a58076037c1b49341123e2e4411b93e30735016e01d868d0bfe016c65b81bf001a01e68d68fee80b700ec349866d0b02161c64d803b0d1a1a4c2fc805b1a3a437c052852f0771016e9bb803b0d1a0f84303805b0a36029488785630aca0e6c18880c300f2240440940a580764f8cb439269014a00649d6842680b700ec2c08583151259ca01dc191001720042ff85830b0e161402d800b01c2344c01d869b020e230c1ef80532526009431c902307a1041e335938f169a0f5427d933509ae2f745f08c828077200400593c9196d002e083805b100218143358607198a33046618cb704c61adc298852f0ffa12bc12b869b118607840fe803b0016022c22984fb266900ee06f83c50cd6160c2c284fd008e00ec9fb84d70639095e30385f902860b24163825684c720042ff86d70d320b1c0918dba820f016c40085ff0c0a19ac0838d13268e2fe402a80452cc2356426b84730e5e2434249938e820f016c40081070d36098c2058cc284c719ac131800b266a01e427d8b4d07a9098e2ff86050cd6160c2c284fd27ee11a411cd25b0f59041e66192ef020e016c9c786070cda32a2083ccc30cd6016c40080df06d232ec63a82c71a66490c9c781070d2a1adc11c86e0820f19ac27e85ff0c0a160c2c2868f27ee1b5c23484d701a2496c37e8bdc80b720043368107153e357434d805b19860d8429887fd11864d0c101826286c319b42c085872136590c9a18263859a3e1202dcd5d0d36200434c8107153e344c07080df06d216042fc858309be0f7c27c88c32d0e4d0c7be849704c6016c0f0891724da0fec29491ad095e1b846528cb306c1137e6ae869b10021a640838a9f01c2037c1b486050bf210bc8de872f2686044218ec0df005a32643eb41079aba1a6418e8cc3196e1adc34d88010c0e19b42fc84df09f24d0c37086d3020d137e6ae831d19861a6465b86b709bd0c766618d5d0d361a64400866d0b02161c18e909b0d6e590c1668116863b0c7465b440b883e102a18ecd5d0d3220042ff8607063a14bc085804919ba1b4c103827a99bb35743708698863b357434c86070cda0ca466e831c9abb200430385f902860b246648cc31aba32dc16386b704af0cb48aa82569abb332440085ff0c0e160c2c38d5d21361adc9e0811705ea4cdcaf782789abb33244008cb7028619b4163904b19bb1b4c64b4ca986363a7c65448018322200264dccdd05a2326c1674801998633244009515196d326e12581c69913181c33686d3063a20ba37ecbe10dfa322264cc131193100ee01d8039193530d63248c349ab3004c02881109aa705849338fa489bf037c1b486050bf2137a659ccb3025e3262210d27b0841312627a902a822f3124980811684a7392c1298f1f1f7607226a8c1911e8505c66fe8d6d02e2374a20ec41d081a555a6a7ce551b3637526a6c1912151350e8878d428927107c2494d43900a445a6a0c531038214ba69fc06d000134f64848d109a7718b424794d50992553a0e6cf531f82073269cc531099934ce00c914f099d34c648c831c9a5b105ca078f3c9a534e6c1d987a49a43128c887939b076643520b4cd591c2a05a46dc4d1d8d7a345e00686989a2b437c34c800d1b7934461c284ce9a031cb40874cfb894656b47d14cf78cd6128ca7f4cf19892443c08b47f5819a1fd265eccf1197933d627f83cf09951fd626e94bc83df07bc3fa4117822e045402f93fa8827104ca674123a67658040914cf18946048a673c66f09fd338625184fe9973396c65c8e5e91c315ac470423d847a094430549278a02011449340bb896e0cd405d4cdf88f62f52103c2450f8a081caf74cdb8c5618a4a3d4029805200ac6cc489d9bba22740988d9099af145c28a806a99ab174c79e416f8baa05ba668c3cf09fd09869b68117123e4d7ca7f4217842e247205dc0bb04c1332e29d8fb8998f128cad684fa997b4cec9a084fc8247045c08a891f024532e62b58e5889bb033426e92a6995b133420884ce9957018468842b186520cb4a9696410cda0aa4420423f82fe08fc1584ca788ea090435b8e5f0ad6396a650c50b0ae1327e2f987e0920b14e4240890497ef0c8c5fb45ab850a18542d54c93a05e28521bac47b0ae61ef43dd8fe706e932462408ffe8b5716ac2b94c7f8b86363263cc5c30e0d31c688e930303d131be2c186412a263e2418689390ce10e0e2ec83829893029caf180a8984b006c00c8a7902292ff6220830b1cd52fde920932f121d00c6344803097db170c8ba4be58ba64f9a5ecd2e50caa02341f195d29793) (ReplayFast.packedGroup 6 0x1d6439087191fda053c1978bb90a7e5774909950b2a5e061c0c4842124bd1c5e4dd8a890db21b745de86df0a6e2efc9648611100640545dc91bd02a2347c705852116a2126c394413397760cec0998a51177a1ac6524816b9e265372099c19106762eec4dd8bbd1492205437492c9177e04cc5a8816b23ad179e324825d0bcd05ae5dd854b0676292440d86eb0ae2141425d86c30aca329a099c33b14922074376881b0e42205438b84bb08f6121c2a5814f2a5e245c1a7818902d60a1c09986b09553483c73841638a7a058a54bc6df23ad2a2654081911ca92a0619b8afa944f06dc4084a178946144c445840b09fe0b0499d4a0d8666355a4fdc6df2b0d237630888dc923f0cd45e3491786a21d843af8f291e2248fa486c4c10815240633784c1059d23ce15e840a8a9f1a04853854f094240fa46ac8d513f923a6a9389b491ab28743d789b091a34384142900a83ff086c0ff48c39b5e356c0bc8d929143549c4da81511709221612e815e90e312b43974853a9062ba2424c55710833dc47f6881b21d9204e0708698902324742c348019eae0b14a9d441d9fc6518ca46419382a253043db871b032610723fec9a11ee22692336c0ff1b411076b2c8a2684eb09d4336400b80161072137c00b04dd1fd60058c48839b002c0e647f18016555a3edc00b2141137600584dc8f27002c3fa423d801608f23c3c00b15511dde00588848587002c161476980164de20fdc00b03f5176e00585da83ab002c0ea406f801601ba12fc00b04bd052e005814a8e5f002c82b472980164832385c00b2979036e00580da8dfb002c7f2424f8016093a37bc00b1d5d1a860058ff88d2f002c420468580161f6a2cbc00b0b2d19c60058f828cdb002c540459d80161672335c00b1a310df6005837c88cf002c23346398016466a305c00b0ded181e00588708c0b002c46845ff801658fa2fcc00b2c6117a600595f48bcf002caf445af8016534a2d6c00b1fe11696005942c8b23002caae4587801640aa03ec00b00f9040600581008b0b002c8a3425d80160972232c00b08c90aee00582ba8b07002c944458180164c6a286c00b255d09ce005827289f3002c94c40eb801603aa26fc00b254d0fe600583f889af002c868449380163e9a229c00b1f99109e0058f8a8827002c305440b801619c21eec6112b6d0f560a8964c827b002c86f813d2c010f468118d28878b184446643bb867e26721dcd64d1fda2034964439b854234c21bbc2a128fa248a1b0cf5b16dd0c7640891e485a3002c95642c991aa3d5213cc3e5000611e43bf87870891098e2d286c484af1964ac942498e524fa466340bd8c8a02f211cc39913f508de26082d08403155c8d741f7a16e47b20f3c1531635078e31a957f2591077e65e90da83a305447ce41bf8016050c8a48670837b002c8159146836b07442d7419d9c5251aa0c1cfc72ca216420c0c33723a105eeb1b8b1c828b06042d6413f8016512a093cfd129c90216042812702f6060c6b24127810a38340bb8d7a810b39b40428e00820f0924a5540e1801604f206ec54b01b9037e074947281a3028469d40c38a8a3ff203fc07f082502967e48fdb204902461de850c80f31a8c4744061acaa228202dc6890fe101262f485e6808f19e4677403b8d0a214a005c191001632da00cca890521002e6618cc90d6e002c01d800d08ea011c02480190002281c4f8853913f9012623a800d0d6e011c00c86ee808f141400c8581008e03440008a07141e286cb0c856c808f16040238583205e283450289ef142e15b434086732315011e40a881b0dd21bac2b695628077011c005803b0d2e003435b8505003216040248001140e283c50d89f10c2e19cc861880d0dd6016c54b89fd11ba275202dc5370ae1012601d8047192e1a5a023c1f7001500ee2c1858500160034afc86930d2200ec00c80df06d216046718ccf19b2283201dc0df06d219ac2c08201058a373a00cc01900764c9c2ff860721b20184062937b04f1006665b803b0032051402d83dd001a1474061810b024e037c2c1858500760034afc8019028a016c1ee851d098a012468783bb01860b2c16383690c0a17e421984af005a011c9bf8cb300f21a349d28d2503c6024404dc6f10ed20dda048c0df06d23412024c0190076051402d83dd001a147426284af0b061614afc80df0bfe181402493e125424adc21b83fb1a1e328c3bb4049803200ec0a2805b07ba003428e84c5019e12bc2c185852bf2037c1b480790d221a34024909b278202a4b5083fb036a07841658d25266a011c65986a103cd012601d80790032051402d83dd001a1474048810b009202942b240918aca1b4c3c94079803200ec0a2805b07ba00340834019996e330c00c8079198a06fc01d800d0bfe46b436e8dba80f300640df805b235a50f463040198b06161401d800d2bf2016c2c3924326e6004400c909b1a81016e01d8257196e00ec03c809101be0da430285f9085e016c061809b0e150246048803b00f2038454b93350471038606f836901c2497409f4091812232da052c6d318c1024601d80790122037c1b486050bf210bc664809b9986131404d4091807601e40a280df06d2181405281111e9a00649cb80911f3d04fe11b909c80f300ec12b807900b600ec2ff866d0b061614afc8a97027e32dc66181bf198a))) (q (q (ReplayFast.packedGroup 6 0xc3435b845b832237fa1e7c1910a52003c1c3c347195e3804474837308620e1a1d9c30d0a52128c1d98f570a26437c25e80e119a24e6a1d9c01d061a0c9c35c85290946144c68e8efb097a133c07084ff07660f3c230845b1f3510c624084ba87530dcc6db8e8a86ff01f4058430d86fe0c3431585132372007419382c10b010c3628991b906fe0c342b3801d0b02124c16083a887ef020c23343a990fe0c9c50b84610752116c0ff841286ff144ca0c930106fd0c3618686d3221e2014289837fa372408c1bf430d8dbe130a00ec01d0b020c341fb83070862130e8d386ba88631b7c00e43f79e6e1b4c35f430d803a5314251801d0b0e157c35b8efb21be12f40708d21269100762b3801d0b020aa415383f70d6e0c3435c84a30a2621fc86f890f01c2104c23084fe87ef160415382a9054200742b3887f121e192490d863907ee1acc77d90df23c6460489043f78946188ca429037098651bc487401d8b0229c400e93012832222c81186f706ff128c67a401d86fe08942b383f7003a0aa453884a3142e3b4c23084ed08261ad46a1437f854e0aa42b3837f115e21fc012437f854e0aa4b2b8a710ace128c1bf8431004a0fd41d4888b2046131c27f443180a6013c02881bd197d0dfe15382a90c4652141bf888900490b8e17d8161032255640074049829e54a43a9822a801f003c4f5804913560ccc171897f132a47b43a48f291d3e2522171c049086251644b2800f13560ccc4f58995023e0a6c34490930eaa411c3a5879d103a0b8c173870909c6282ca418a0689c745a434c85370a0a34fc271811d1041012602491c91415012600789eb13ee154421884e7137e18a4887931d00920b92273c00f13ee1b0c2b28431001e27ac2a88995023e139c4bf832101be37da273c00f13d612842a891ed10c61d22007c76d09ce20ac4fb84a30862437c77d82e7037e4e6c2ce8a0714160cec31a800f0f5e09fc14289ab1fbe2592273c2e50eda10c44fb882b1b7a19f474f955109cd19f62188dbd05ca27dc3b6882b14160c84024c97f132a19f424f8683052a01223b6c431276e273c3b682e513ee22c46de849f07d2147c3db90471e1a139e74f89ab0666139a3b6c431276e443c2188db509223c340b08e9f1c2d139e4a487e912fe0c944b244318eda27dc36f8a071416139c35b87af135629c421844e79056282c19d90ed102a3f9c4fb87ed0c524c0427382e51d3e42d44e783ef206d1fb64158a0b067643b440b874b13ee21444df884105ca1fdc74f8771124a2654491897f0d06477c154946723da04644b289eb2c021fb42b347f7867626fc1f390ed102a3f9c291476d93ee053436f8a07141620ac19d90ed102a3f9c3b684e720de26fa273d30109cd1db60b0832108630c8c4bf843112c914ae78485e88a2f0c8449245158f5a408c46143f986421dc4315912b299240cc1fc44e98a260002273d21105c911a619a94dc827b14dc09e8dba88ab0f7c02f87f70e5a231422a841288af0f249524373937a055c4d043118582102a0f0c45710ad04be3419202825b54748624113957a1c5c58a40d98aae061a062c1b3235a397a043c00d0d35013668493370d3500b627584e9095212ac27385150a2e0c44006851309aa10dc23485fb0c120fbc35e88a90a563bfc7648ef91dea37d406c808701820dcc016876d018a0784026812d025e371476e82f50225031601f8cd7018a3a523c9c5a502bd13760759076820f1e4c26e8106897b124c6e0444da1ae04a21e8c51301d60f447b0869a867b0fec1b493ef08020f8c2398dbf08d10bfe24d858685cb0b940518c1f157e2c5c1748c1b2906584440e40a381462da41728abf162e472460e963718350b960518b6905ca299c17f91c9183e2c5c60d868325990bfe4ef8c0b05fe307c60e94530d5e200c80a946885ff028c5b48c1d0542514c1a295430c8e530c36e814d0e5214dc24d8c0b25be1aba172c0a316d22c5c150831f2a86307c34194c9029a102c605849b2902213c40a40a3897a2c5c19e829b183626ec60280010d12047c051869905ce0b8c3a48f292a52277a051d62d0dbe307458b89bb180a047c3448c1b00020cf414d945305fe0b948b787570eaa073c33987ab0e96305c1718f1b05ce191c60c869b014618cc2e18bd71fba113453349bb962e0cf414d962d05fe411c4078a510dbe26ec60e40a39836411c4078917182e1d5c3d580a3157e514c31b8a810b863f74a808ba514cd149e1f4852695032c5c60d80a3157e1d5c82387ab101e430c60b91f114ce0b847db81a924e22ec2528cb17067a0a6c9db8bd71816055c17f87591fda5932384c0df1bd5028e05184bd897a307a051cc1b0e12028c60e9285100644dc29b82c918151c26605815728a60ccc3d78949183e411c40791f30dbe3072051c333052e1c245eb904f2c2e14dc60280a318151c2638487591fda302c0ab964c8e13515c4ef444d8c8a514c10a82d1295a11343848c0a9377514c35742c99e92055c1998c811e29012602482c8922f19ccac948218936102a382c3350e091c5e33b86ad0686203c3768f40884315242b94133977626ec0998bc10c8e06442108aaf17721c5c8e48b5102c23c9caa583e310411c5e4dd8bbb02662f040c88421177205442988e5d1c160ca45409520884326ec32382ad0e2e0d145a88afb2a52) (ReplayFast.packedGroup 6 0x140e1728503100b304c0898b6718224b2440188111e922c548498a648a071b7c68d923918222ebc5328285090213ac75b8bcf1dc9109e19994dc8227044c60a91c91826109c55e8b152c6e3042213c113182a0d14a9a82a128ea530c438804304ba40740c892310fea1682089cb151822044c3b88683259a520c5328819102a207428187ab0dd21bb45d788410c2653240eb814d181a504c60188050112109c31589171825044e34192cd14ca0c8c18f81131825109e21386390c862f5460785c529c9204660886110dee20445ea88298a921d42408c6a705ca304410a8647043620a440786ed10161eac30886f70ea214dc2a28c03162a4fa489b803f065e303c7a0835117362af413f946118191bde240847b175e0b445ea4503962a1bdc2818a9718250fe61fc94588a07204455e88410a061d8237bcc11182a2c5431a82e506720b4466f86f69083532c55e483b905a200c277cf1109de0b9241ac89f162920b660992c9182120a66098c63175d00b61d7802c904f06a445148258c6a11ec8304821850a1dba408c2a1063e550a403c3fb09021004298916683fb128c86f81bf1115004600881fc8edb00443b642178022085a0ffc01103fd201600888108fef004451340bd802202f21cdc01107351fb60088bc8828f00440a347cb802238b23bdc0111a7905be008816e8563004415846c78022335a34bc01117ed0ec600883b08c1700443e541c180220702126c0110499178600889e08ad30044a4540078022001a268c0111165095600882548993004434b4499802224b21bec01106f911a60088898889700442f0444380221dea1c4c01112a50d960088946857f00444a2429180224efa0eec011127906560088938831f0044498415d802224aa087c011124101ae008891c80d3004448c405580220d92029c011121d0146008890a809f0044484402580220092022c01100d5010e2c0852e80834d3429183e7026500fe0088ff3245a0ebc13881dd0d1a13ec2558f7a802b054c30886af100640547a48b1a80270b4419540118fda40cc00883890026046c4444013807e0144027818f00823d0c370801309a2015415f864f11f21a344448c9700220e240228043186a248c03485688027014400a804f031e00fc02087b50022004c02982912cae5324134810f020e24ea02ac0110712013c02a849708965994314863880231fb40ca8013002200fc020815d19190e260ca803f00821fda17cc60b059d0b36191831a845f18d44e041978c1e2e6a0c6c629045d05c6186856482cf3d1c36241119fce4c92072c6190d8d01a6022804119cd005e3f195b8802b0144027819701ca21940b8801524722184416817101ca2194028804f00a6015400b86df10da520c31a881d0dda01a441382e9022209fca9b411190a2039443280150c5605c4021803f00aa487cacf93550c9240e472c406982e2059c072886500a2004c0348111260221fc41a884d128221120b3c015105a03944328051008a010c02982f90f165164436868f10c221448f885bf2906215442c88190c1e17143d595c925b220ec1688834802b20b40b3886d0d0620940b8818d065e2184a4182850c2a519c40e8aa310521bb42e1846902561c24072886500a2004c00a805300d20b3408881c72832188c2648f3c802f03944328861009e004400b805300aa1b04a0c92830c5220947b38291106a0e2424c844282e3063400980111ed62014027805500a2014c413803f008220b417c82e902e120160c680e510ca0c841a380e510ca010401f86df1e85063601f8041032a40cc3da40e580a2013c0098011007e010402987ed10da2184402818d067643b440a86e9250a20a440387b502ba44ac4128291050a0392403c7ed068e40cc43088050fda21b419d90ed102a1ba49428829009e01440c6803f0082014ca64882505220a1426848058fda21b42ab884c8fef40cc3d647ed80a2013c0cb81678fda010c01f864702ce004c008803f008205743da86d30f591fb60098011007e0104786815d1e851dbe31b95ba89d71b7c0c8846b1a7e398a235c6df0d310f8636f8694855711ecaee853b200107f607682ab02b900b601684dd2b4900b691683e11fe607f4320951308d601ac34684eb005a123c3b7942b0b4511ae27590cc805b00b423547af8d661ad472e44e786620a6c002815309cd086e1f7821a85e7295c82082f28edb251420547558b8a29a210dc62d0825085e31684130436085a3a9d22d00021a6a3a4c12b0b011c2617383528def152c83045ab88f618dc2d546c7893e0f9c8b5467da3263f522cec757103248fa27ec53d0f662064494851e89db055c29f8f5f07823fb4406880689cf45b432d849c845f18d430a8285041e1b1c11787e317b1138e1a380dc8987408c37b84fc879f07c40fa8652870f3ca42e5430d861a0644294801d070e0f3c2af834708ce130c5068e01066e131e19d8af488cf0d1c0c88e9f2aee38021e7c3b30946159c1d6c5810a261b7c86f8efb23c6038415c82bd05ea13fc7ab8b61075a17721d4ce670da63a2a1c3c30d001e0644294801d0752157c1c343a9861a003c1d981910a5200742b384910b0204747d989b71cce1b4c1d48e1687670ecc36f830d003a0f3c2638e9f08cd131e1d986df061a14a400e84670987053c0a88b8516a610c45c044678766)) (q (ReplayFast.packedGroup 6 0x2b5c5628ab30fa62b7a02ec20f052e0dc43878f1700ba1f1c1a49572867b127c107829728be0c0a100c4a70552102a0c6cad709022aca0b5c3390eca520a019c0332392309c0c6833b05ca323c38c89e303220544a85820102da03cc08d808d17fa397206cc53f05c900ce06c8a9702d603643158323031a0b94360852d0d7a00cc4f3853d06ea0b444e4416b81b218ac191818d07f244aca6493b305ca0cbc0a692cb0a5a05ac19e8c090fee097404f85a504d223d219ec8fb05ff0b445ed416b85fe325206cd1c901b1043e74890131cbd0366087833d01b21f246108ac128ce2c6206cc16b021e10ac0c6816b01b20b92182c63507ce1afc27e416b82d60b94535810f0c46063420e853f0b56032c5ed416b831a279c0c8815118f63842087c18d06420a84087892302d629ac17283210c4628dc1978615050a53743b187ab0ede179c5ed416b86420b941508517029a05ac197947482d7325424d8c9c821f063419e82a106421f2461082e50a7a043c0a68317065e05ac876410f85ca0a841908305180e161c087849b065e325219ec2e52392087c19e8a6b050a183c2c48b1d07a2308c562867b035e0ba414a924d217a1d142f687ab0ede56e45ed8897176d0f462c4832106ed0cf60c682e5067a207437683d107ff0ceca6e43d181b2257a19ec63528fd09be19082a10bf1032e1f786388147155c2a58c3e8023169400840638146018c06586df1739032e0658481014609bc4d98b8307ce33e2137c6df00c5034e4b989a70e922692065c06301461b7c5c640a3867a034c0658b7307f62e2c13783ff16be12dc31b9421148e11dc05183d12c0111de30e8f051eb2202c5c387830f56000ca72836918fd0ffe1fd806301a6032c5b9833d04de2e2c32386dd15d600fc4d786330d0e0ffc1728b7b1d3e2dfa1ffd6010a261e9407083910d36170c354911e84df1a9c33a80a309465804289826e867b034c0658b730d4e0fec2af84b7092206442988e8484df408c69c40d381a614fc13780d30a7e032c5b880d300c614dc32386dd07fe187401f89af0d5e14fc29b880b0f560cf45c0850319a658042e180e101d6351219ec80b0f561e0c29f85370dba0cbc30e84af0cea0cf45c08cd3173623442e18b7d1b1a29121ffc53f0a922d72069c3fb01a612dc278857307fe2d72069c0cb01a6157c5bb8b7108db12042b983ffacc61ef2069c6470dba0cbc065861d01a6318c3a88803101a203c241847f0902405437586ed11b6235c2b8834f05de0bb43eb8f711701034e30e8d3715e1032e30e80cb232a034c3a8826f89022e02069c545019719f45bd406388ee4edc0318b7103220584aad89a680c709bc23b848715d2047c9db864707f61da46f287270196018c05780d308da0ffa243c477276e1da4243890515d6047c0b08e9f1b95121e23b93b70ed219b2137c6470dae11dc9db86d9065e14dc3b484870b661a542cd85af04de3542243c4870b86143c4d787690fd62ddc5b984811e4a334a3f5c3fb0fd62ba45bd8b81023e12046f290111be51fae35184a10cda3ac48838aeb023e18cc3d987b10f5644548f78fdd2b2e2a92336c83115e116ce282800117162bc45bb8b81116e454489d450f8ba6121e34a915d00022ddc5ce867d170111de1fd8191096e2dd2098c4770ff2401c2b6411382c20c32019c19100660d1c089813115ea053c1999248826300cc19b834703222aa2089c033068e064419d8aa88067064419182192cae4c042d981130c6a00cc098866d159612ec23d82d1156904c624f887b28fd00ce172803301b314f41ba86350676054425d8c8f0fd612242438fed0dd61c84291857101b206241f681310a1e348c3d0411386464c0410c85b30322044c426866d15ae484c29f90150f7615cc23d82d11575213660f8b1d0a7e0cdc72a8e5f05a2342a422c9a92a62268a089c1130cda2b3a1fbc3f7279d21062a58e968cf319e489284b490773394120483580a64902416c53f05ca314c45a8bcc904b120429f85731e8a481a408c6350a7a120483048058f561e0c30984070caa023413f921e8def42343d1420984125a92333c6df247101065d98041176e2be434186670dee4b3452746f78dee2ed4191862b0a5a1b02333caf90cce20547948b4f0a0600144dc4667976601043338bb68def2be45d9804111fa2eda020cbb30dee00040208bb508d6064436f8bad260e4b4457c404180820b921c3c333084e23443b0865d070d010637b8bad0a8a2ecc30885030d5e200c80a961500811bde1728bb30dee2e8423d850307d233e44dc46f7a772157c9f48b4f065e2be414d904f176a31942814667a9062be21a0d5710cce0d048ee46bf87ce12047d74503831a140c41d8c148a070b94402818d93ba044c5b3818d029e06440b084ef9c221adc705418d806613bc609818d250629920c6c4ef182600cc0c68c150dbe1afa0c6c4ef182600cc0898b6718220ff40c68bae89df304428184ef127e1d82281c11306662d9a277c2e50d4e0d441428a651022305437084ee8067140c60a803309df044c5b384ef10063a6c91c882c8067140c37086b30a0630541728c110066299431a811316ce0cd441a827f243e1bdc04684ef0efe2c5497e85e50be6101c5d782d117aa151c412483582262d9c19a8351106a1d7a019c63502262d9c19a820f0065) (q (ReplayFast.packedGroup 6 0x24e31486430896024c45683230ee1024e31486430896102c10f841307e601ac619805b1675023e31b860f07c654c423d853b0f661e343d58447072257448ba4041914201045cf8009006218a403880270b122b640478a4d01262d941f786490826082c0d788a30e761d0c9268af481270104004802700e22e7c0478a4d01261ecca6340938c1e1eac4108b8e811f0b444da8af516ca023ca63403180e201040138031136a03fc6e18b8e806301c4013849f0b122b6401880930c2e0364072815107b24c5a072c15113b1036606c89d901fe370c5fa40d987d20ad2049c03100e230045a58027143e543c047d2090f6100c60388027093e162456c80090af21a8c168808f18d22a4c5a582950062319c6869073296500c61688a93093e1a8c01887b118ba484c50f40318ee600c491390831879023e3518589004e2b6424f80710012023c79788091016421404989350b86036462b8b3b245a00c461940d98d4616240138ad9093e01c4004808f1e5e202440590850126200c80a87430e7a24d42e181af012e482c5a2922d1146327c5934097a49a2d22049cd0d23de2d22047c0cb0c1a0b448f98803150a405467640718082009c0048adf15562b5c03886290a7e032c55d8073838654c2038cad715be009c5708b8910064054909898880bb1d7c213404185f600ae0b081570055009e0138b6f13ce054c0b08b6f00570d1c5064027958a009c0198c2913ce29ac30b91f302a224d440185c3202a3e74b268c0917b648b49b14027806630a430b8ac50012279c8f9880302a24054b2682fe8013009c020802b16de00240c68b1d052a00cc614861907ce0ba48cb880b1012203c3c187430dda41e42008c270c9e0d52013c05d06e2127c015818d004e26d41d188a129e21e52013c05d06e20f9c013818d043201cc3d987b11fda1e5c4068071232e023c50f407380ba3dc403994c0811f0c8c315910080e70544415405d8012170c0c689c702a201cca878f9d17562f04916805c80e71edc38d965880bb2f442e28bd280970fac1f686e2805700240c6804b0b1e01743ca802b176e271c038c49f074500ae02e87950efe0024025858f031a06b42c5802b052e009c113867b07ce01c424f885f07460d2425a8401017e0f3443586f10dfe4e8404a807328a101c64f394570eb23fb49038c1e80bb01c40c6804b00ba4054a60815b02b20a5c33d85790d46127c39294eb1e1e009c435901529823dc429b849f07ce00242c7818d0356162c01582270cf616244fa8c7d0126039425a83cb0f321e0c42f80bf27421c0450e87670dca1714001808e8127170c282869b141614b40a4856b1de501767a49015176e271c8ce85f3012d012e02585f300ba40540498bb7138e025e24f952a8127017402585f30bca063414b8027044e19ec03890150af21a8c24f8371008e22d45e588b9172e53ac39286790f9e13643c2879b08020d2405f86f729e501c67a4901513ce51dc0f3405d8096084410985e5031a0a5c004867b0f8e1c543a0805d0b322f7c5e5836f06d6279c4838153056e0acc07c80f503ea1b8cb0986e6809706342c4804b093e01044f38153233a1d647f6882d20dd012e025818d0f8e01745e589e7297e1d6c8ce405d8e820a5c5db9639138d012e0c68f49233a271c0c68f49233a4054aa689e6804f00240c6867b0b1215e435180270be2127c02588ef11d629645ad861b035e0a5c10788d300e203648729187046207cc049805d012e03f438082b7114a1cd43a2874102b242147a487250b324b5c1b686e50df20b7c0bd40d9852e06bc24f867b0e761ce43a183631e920acc96b82d9160d024e469820f052e06bc30d849f0cf61bd437387010e66024c07b80d904621cec39c87730e860d8c7a482b306064b5c0ad82d902f616640cd836d0dc505ee2d481da81b3234c02e80968127083c14b81af0c3619ec4528ae502b6025a038c49f079a0f1c33c405d80e20fb419e404b8b12009c2f88009031a012c542805914c6017453a8ec706ad01762e1922d151e1714548404b8c3206bc023805d171d009e0c6867b004e279c4e3896f035e1c3c3e887472975009e0c68027032629ac0198093185205448064009801206344e38027976e03fc6e18bcc8013009c43a8551004e06340258008811f0e842be404b8d46127c45e875d0cf60f9c02580bf09020f2482987c7202a53043e7879b11820d241b883a301ee01c423c84090af214443d087a30eea1bfc04a808f0e4a0a5414c80d907420d6446486e281b3414c3e3860f01b1023e82985110f521f1c3078663114e023c34580d98c66506c11494b4811f0bac43593ec804f00240c689e702f630a401980268013063433d8009008218640478c290d56200c80a89e701b241d2047c0090082063401989e7004f2dbc0a982970c32240c483867b06c20ccc3e387152712164c2ca816d01f203d41b7836b035606b4047962080132f4c24f818d0cf615e435183e706e2186445e887520a61d7402587c70f9e0f242b590150f3653044608349074601c407b893700121e9c2a88510801302fc01387790e06123404a843d08721f641ac820d00110d2624f8371118204d425a418d958a0d24559858915b203940c68ade86932acc5628ad700b22aec2c48ad906e20f9c2838ac9069215ac68385c3245a2b742e28ade8693) (ReplayFast.packedGroup 6 0x281c09893b913ee003c1728093140e184446689ce801f02544b2800f0126128c2c3897f02f6059c9cd83690efa280c1c2853082cf024c251858712fe16041498995140e18440b3417b8126128c2c3897f0b020a4c4ca8a070c22222c0b3c0f3071d056e251888b0b0e4cea098c0f5141501962518513111645641008587037a4cec8a783850702019489885dd0d35049e04a896501ea281a04aca070126049c505813122560252098c1271416281c0498095024e282c5038635132a1a0c1978fc5102a1ba404981d72ac1049e1a28995225625fc1748093225625fc33b8219132a281c9428809101e191c3a1874b0dda49340d491ed066e27ac1a693b904fe000c90e8277137e14346b0827281fb4c042948d3f259d026e294838510f1025607e897e800705ec001809b01f2049c0c98095102a3f9c3748f052ad627fa093c003032602544f28feb13b9026e0c9815b012a18dc3098a1f13ce19d47ac8f05024e5084509880b0b8625bc3c1818c8083161c1a3400382f6025431b815b03ce000c28285130082026c4f585591fae4b8440c89c31409026e2a381670cb24432020c613141627d42a08131013631dc50c839117d9000e0f3817b032602540ad800307b2282c1f28613013601044fa81f310161aba0f9c4a30c261e0c403409b87ca18dc309844711ca1e22020c39107322864020880b232e45ec50940418c6e184c3d586510b86340a001c1e7095e02541f2863702b601042ac8fd725c220643c687ab088e0f741c885c3000645d450240038c261564340822f1fae20643d583dd03e60f9431b878d089202e42238393007a1e0c20288150dd2059c8cb80030a16026a020c095041a27ac2a38a5f008108360f384a3041907d6405881903e9083604a819302f63fac1f2861307b227dc4038c910f063c4440581f584ae40920f3c19302f602540ad8a1f0126151c31b899d068641820c6d1771b1905ee0c9815b02f60fec248853111623bf20bdc15b012a064c0bd83fb0922158c29b84e90c6e0fec2518531099a132c77f902306d21b4c13c8191110d05ee0c9817b0319049e30981271e0906360ad83fb092206320edc0f512bd06b68ac8fad19c1064e0c8819307f612440ad8e8483270fec0c98491035a1a9c04a83e50c6e056c04981db0a0a079c2b687c10f761eac7888ccd01f225bc40281910d6e3a2a0f3c19307b1076e0c983d90d4e024c0c9809502b610c4353809303ce1e0c0ed41e78d4e024c309942306d2079c509837113ce28040fa85c30b8a2864321869b0cd21ecc89d89f521b61cdc2c041f58c263c94ae441e787ca1a9c04986371f5e076e3e08572835b06b435c86b302b60fec2488ee4839f25bc2a381c38c6e25bc07c88190f1a1eac22395b70722170c2dd83d2835b18ac3538093030602541ec81ab06ea16ac4b741ab92c6066e07a8a0083071b7c12140958306275c04a89d90327064436f815b07f62dd204ac18313ae056c309863501ea03e44ae8819102e18ac3d5874b0ca2170c04a89d30c863db42de898d07c6073c8478977064a201204ac15b0c2618d40c189d701f220643d586510b86195413f878301ea25743158b9b13a23cf41b481930646268c19a818313ae03d44ae815b01f220643c186130f5618d432a827f0ca2170c3158b9b13a23cf41b481930646268c8f889770b920a24143881d0dda20547948839106e295c2f98213081e025438086f505e20d3a0c9c62b0806487a0c1c15b07f612440c1818d83223a120c1c6a70a6105ee1fd853282b70fec4db40fda50a200c78880f98c6a51fca41899281ef192420940f580ae18d419d83ff0ebe3c440c140978c4a032a02bc6c3050a025c2e1833b00ae3fd440e86ed01ea19fc007835305ce1a6c2828aee81eb1c24b3f4057812e170c02b922d140a039619d86b080af03d402b80e5134503d619d839c81cb015c4e980970b860a1431a9175131a4beca33881d12ee1bb415087db0d360b9ca9b4057a01e20643d582850c2a1dbc04b85c3132a003c02b86c32cfd03661508580812f0cec30a82850cbe1f8c78887e50dd22a8c876865921c2152c049c00f141100260048a12811f27c406c8097134e27cc049808f1321036604b89f5134e1b7c4f589f1000244dc34c82e7132258a44b0856305a204cc41289e8812f00c44f840938c22592a047c33113e627d47a49041212617b4108808f20124b22047c9f30c221abc173800113d61a6c2e18961066227cc308880b011e1eac4f795c919a6272c1688132811f202c3d5908513e61844000883f1086402417382e905da0bbc97189ed0ce61a6c2e186530ca2136c2ca8289078641a2018c03113d50106a418990806300c4047896110361bac020408f80622074376899106865372038c5651d2d01062a584310ae604cc23d82d1139500c62a5863504c5009e1bd81fe8013280400480310082023c31480cb00e2009c2c48ad90af2024c04b849f0d46003c4cf8a19262654c204bc0090062010431480cb00e2009c07f81a50ace06441308dae81272c4c5fd89d9052a0ba43439568811f002401886290082032c0388589004e2b642bc8093011e276407f8dc2811f0024020821f006218a43218413089601c42c4802715b215e404995310a76023c3d8874301b259ec04b40d98c52032caa291d704c248a40c88d0b1b5d))))) (q (q (q (ReplayFast.packedGroup 6 0x26147f6881b01f107d612b898912fa00740fa8976846300744ba8003130907d6b358984803b25f412b8989001e14f400e897b0d02128455387bb03ea44d44bc41f592fa00744bd84a1001e095c4c4853d03ea08c44c3852912ea44147f3881504e508c6148897304ae26244be800f0a7a00744bd84a103ea1a0455388030d4e430c298809713010076007897d04ae262413c82b1003a25cc0b087c3061a261a00ec00f04ae26244be853d003a261c118865b0cc200bc4c24231856207d400e8531115e261c13c800f04ae26244be853d0b02080414982a712e20094341834323ca1a7c0a689810462050a00ec2b104f2003c0fa897d04ae2624294801d12ea053446c89708563095c4c4897d056207d213cc257131225f40fa8279056325e4297852d093e0fbc31495710c7225ca13cc00f04ae26244be853d094607ec4c1902f10321f54b0087a50a260e443f785c301c21a6a0c5c1190156062a0fac00f04ae26245f7898504ae262414889730532261c4be853d03ea1eac05289750c2218d42cf8279005d0a664c28257131203d4b2b89548523261412b898912fa003c07a833512aa2044168897484f319cc4bc8c71130109de3c880f884e748944b8425792fa02f613989850dbe261c308800f04ae25ec05e86451a3e24144b989750b5a255414287df101e1bb46398970817b09cc36f8987001e261413b897904ae25ec4bb80bd11ba578433987b313021eac63c911c84ef09cc007825712f61b7c4c2898717122034375924684e725c412b897b023e06442268de484af261413b8987001e09cc12b8977000611ec89b89750a6e443c4be856f12f109de007825712ee2614131897c84e7003c12b898512fa25dc13186df130d098e23d853b0c221d4212bd61712fa095c4ba8987130a184c68f93b912e5095e9db86df12fa4fa41978987277225cc0ab82d112aa410c5b58981028625e211bc367004908c631683f6845f1a943f9422d8d8632ba114c5a506fd084e19991b2836b1a1c0da40478c32011a106c3f125a907ee016930483e73fcc1d7864104e211ca0f6cf0d0d41040e2fb8d2c806f00dc081414b82961c2a0f3c05106f907867238dd505b638aa0c9c5190a36011205ec00312e9019e286806680df0afc3b6858103f601aa033c19303ce397405e819300de083411481ed03c2019c1eb91590b0507b611484d503ce397410681f31c9a01bc74681370326408c6ef80391d0a08b473f84ff19c21a6467b81cd0596342c0338e21086e084c0f68e7728061dd422b8d4a845b118c6858e948453079c10681f30b8e1592109c35f071508360f381932046244a037c19303ce01bc72e41f782a2053c5c041f383263bdc0c9902303c9079e77b819283af053c6cb41cd8946160a0c9c191088106168fa852e82cf0144a9140d58886035416890808287050c09885290c4a3cc41f7816700ce017c0c281bb049a146c688877b1202064c3228413044a0caa0c9c18502ce019c02f824d0262146c34c85290dc106163128385265a3cc41f78184831b06440d941678c4a0e149968f3107de059c0c2c6490399059e1c28625223a4cb40b3817b87be123c02241678c4a0e14996911d2a9e059c2ec829082cf44742ec83850c4a553c79881bb02864cb488e8045013a1dec027868d0d0a398a0a1c13102863cc488e83df0c4a0e14996848f008a04342bf890c828704c42608625070a4cb4798954f02860b0c5ab414380be04346128f66826318941c2932d223a0fbc2199029019e3d9c1ef96a10036146ca42810d09a5049e0c88cb4817b050c163858481271adc409403f86760cdc59d4021862646b42c08dbc800b003c00280210abe00fc4019015187e0f545f8403f812600fc91082e4807f128c0498005007e161c8ed8ad2807f06440078021000a3a7c0b08e110da600fc5c540218c8e024c002800f203a1b741978b37171654a494b814f00421d6482382e715a61c84407922121860b9462884a30b02144cb0092e3054a0a8c08c90230bd233ec0c28d1119ca02ac05e4093800a316436f8f0d05c62e2a002c191012600140938e9f02c212cc5c64127801e3c3436f8c4102a20d1410f86470322049c59c83371cd614bc251872f1ca9049e1cd83191c160ac42984093800a024c0c886110d4e018c5bd8e9f02c22d543578dff10060cac80a82d12c9a2d7a049c00f068a024c0a6815107362b2c04ad6371651024e1a281910d4e003c04980950a5e555204ac4a31652161cb1b8aca81270ee480e853727724b24401880d202a1c64908906f0a46542c1728ba307c603cc9cd888b08461642002c00f000a064417d8161007e0cbc0078015165223fca94403f829e0ccc7004005800a1b7c1714005801e0ccc499892f0c8e06440a782fb09aa0584620954b1c020ca469f832b1c122ce400287591e923fb43af80930da64a5c1a88e0d05ce07c417782890aaa021c9f6951717e60efc1e48e0305a200fc7028e0706b61cfc20c8f1c81274edc89b869917e614dc15c85270815003e50380930c22592c00789ab1eb627da007c093132a02544b2800f13d6049c4bf81f71e5d049e4ca800f13d6047c04a89650126281c30882a1024e282c00087690b0e1f7c14283371016203c39e87ab0dda0d34173869b0b863f742f6822d068a530c0d48ded046e12b2007c09512ca) (ReplayFast.packedGroup 6 0x2cac08c8b410c22347c80e8aec830f11ec67c899682332cd40c38f110231061e3af833b086212eca6e8b0108f61f241688b0c82330cec52440ab966a064459581ab16820cec2a5815102c6323c4558aed1fda1bac3908033256641d42b981870312144c5868b0108ea04640558ce10c524c042948241218a168423086fc83571b7cb0b8b0d16560fa42a481510a461edc823858d1e1a0cbc5769457190e2a74a2c87c883031824112822309a1056619c899a82630cac46f4077804206446de813d1cbd00867f18f570aca36f486f858100423bec289911100ee4b9c21d412b898206fa07ec30d2372066c09140f78c52346c4fd83090825038e0eb828503ed02de029863880f3028c62d40779f02453c071831680cb01945f5853917c501962a0853b185900c64b5803112de02dc032800f00ee257407e87c901ee0da4095807912d904ae3e4867309b6332c2e1961b07a503de4ae800f016e041407b896d0ce6581c46e850522b2258207ec07712ba003c032803112de02dc0828385223a3cc42e180f907e604ac98080fd00be1cb47b9842c825725b42bd870718ee1f942828fe722b257844b040fd870a18949968f31260203f469f8b9881f344741c28625203e10cc1ef92a080ef00c44b7810507de191403b8625070a06040f44077806225bc00780b7020a1f2407b896d218601dc40185c307a64054aa0922d074a0eac4b08753269a4c1c0a68191218a4eac48940f7806225bc03cc6df221d01de3e4896f001e430c26d880306d240542748f5122b225849a6814d02ae530c4ac4065816e14fc0074031816e00c429e800e806325ac05b803112da15ec03281431fd22572032c7c9006225b4339896b1d8200ba018c96b0c6a1b0c082862902621f2401886590cba19ec36281f5103220548cf87ab1e522564007833505fa082c2f9806512ba0fbc07b406592ce572423d83d30c86070a018c105016e25ac314910f260204c403b87c90af225ac9808629016e041400780f9102e01948cf819b12b200c4250815880cb25ac4b386c3016e04140fa832700f22584032888b142e25740958493229e1a6c2da83e908f6073a03cc7c9016e128403c40778f9218d4282806d001e2584b0484a10a9e1a3440b8077035607d403cc07912ad06ae3e48579233e25640acc22f12ad01de4b09609103a1bb440a8f29102e1e7440c87d507221a0425089670f9218d440f88230cba19ec0fa919f12b20cd436582fd1e3201dc0ac821122ea255c4b483d30ed606d41ca839709123dda098c131228a25a2098d11d0b860e14887810502621a344ae915918d625820cdc5810582222a0c0c5db086502de4fe8963033602dc887842911bd04ae0ad81ac816f258c4fe8105025627340d5863709d21b7c00789ff050a11ec05b86770ce607d44fc83851e6206ec2698471021a1262095c9fd028627e40978a010dbe27fc3398943101e1bb4095412f93fa03d44b1412b8256264a082c529020a27fc4b189930fbe203c37689fd025704bc4b1410584ae04144cf8257020a077c17d81cb025606044b7858113ea1a2425086ef0c3e219c43586a3001e1f7c401880d101e23b480a86eb0dda27643f08ca10286284c339869f053a0a7c02592f72a6631cc2b982ed288d095e0e581df05f604ac0c085870936530c80e814d0a6e14847f6880d04f1072e0c081f50cee072c356880f0dda532c4ab41cb830207d40e58f2f0463203c37694ca8397077c294832d030207d4797880b0f56187c007899b050a1dbc4c6814303221dc44cb81cb046106060ef818103ea14a44b6832d03221dc453c81cb142208c60d78e1c8303077c2948105143e0bec095804303220d144f9899d0ed206020efc00f0462023c29c84a10a52077c4d9896d041e3b844ce42318a52077c4d98105143e003c11889d70abe05840c8853f151508c629481df001e26cc4b6899d07d240f43ad87fa83bf095c0ef800f0462098e4ae826312d509e63ef92c912d5095e0ef800f12b2268c12b808f122a578212bc4af09aa034c33b8fe083bf050c90a81df1a3e25620efc1df1316003c0a182570ce6438440190151e920f0212bc9ad0463083c29f81571ebe0c020efc143001e077c6c489ac83bf430c401880f1e921bb484989b1025f0a146394105801e095c13c8291020a077c4ac861f1fd2268c0a1812f1359077e0828291001e09e40ef823112ba050c90a812f0f9108c6b35896a83bf041413c861f1fd2077c0a180f513a9077e00782790522041430f812f0a7a1a0c0ef823113d9077e251858703ea19dc0178a0e825f19cc1a1812e820b0a44341827904ae1b0c4d48963053214dc1ec86ef0286128c28989f90b0e077c08281f485333c8c31a89fc8523255c07a899a84f314a44b680f51435095e007852904ae27fc4b68279190a20547949437133909e62948257077509ce64288151e52323c7f6834084af095c19f829b0d0633aa12bc00f0f86264a118c6810bbd07d612b898912fa00744bb800f03ea25e45f7849483eb00744bb897d04ae26244c281f52cd6261a0fac985001e00740018975260214a44bb847b03ea25cc12b898912fa154c1f4863d066a323c2ce89710f1e1eac341829b088e49541c895c9142e170c4bd91750076260a0fac23103ea261c1398529053109ce00e897712fa095c4c489792ad6)) (q (ReplayFast.packedGroup 6 0x14142848507006e03f6361801d03b60414076c225138900de0c885651d2e003c1208e5d0d6a46b41a8834f1c1a055413a8d7b006e145205cd2f7001d024e03a801d025d01d603a8a01003a258c1a289a913260a6c16c89fc811306442b28e4080eb01d404484d50aca007403a808912de2874142800f0a7206444cf8e410a5620f2044c6df068a064426a844d02ae4b444c540758942003c29c801d0a421edc8238075011225bc3f489b48113003c29c819102c23834369923a80eb128400785390a421edc39183450456267a00ec191003901c624993db081500ae6dd8e5e803b00ac00e85651b76043a037cdbb00e100ae00e878b152e1b7c0c88121005605842dc9137238614b403785b90dbe44dc3c5802b003a470c3238a9702c2048425e81910c5611ac8548cab0e1501be27481f71c2100ae36f801d005644dc020c2d10ac500ae3c581f5152e003c01589fd138a26c41f38f2680571e2c54b86df0242199c0c8801d0c56000489b85b903da024c2b1845f1e8500a6322821a803b00740148075105600ac19182a9054e46fc41a8566805701d41a3802900ea01040fa8caf011220ac01589b502c20644736830d00de2692044c14f135101d6020802903ea2a5c1088191008200a40078a9702c21b7cb0b847d022638443158d1d05ce055c4d2849f020100a6014816123920074014816101da19bc3948313032201d472f8697034901d600e802902c203b418986970acd00a600e802900ea02240c880ad868e0be472a4089a472064410c82a9054e0c6441a8d0b034a397a03ac6670053010400e866f042e064407e90a9003a0104337821701fa0224002862b0d760c8c0c88ab70496091401481dd1afe13dc71290fd03d601d405c93b7111a07dc745806d08f6024c74780ad113a52e20eec1911c2102261918191044609140448223156e0772111c191068e0be447b421789860c3413040fd8dbe1adc19180410322003407e826112762adc12282cd03bb0d1c7ae4115a8c6057c0738926803b010400e85810dbe102c54b8121095614b423e84f3022a18fc10b85c100a10456020801d022a2a5c2c082610c561b7c68e8667001a064462f83e1024214b40b090a9049610948d19120822b00742c08005008218ac36f840b2c2e347424d82e702032a5c36f81f5116204044d288450f6e1bb41a7832f0b19040614b8223066617d200ec01d0956102a00ec581003901be24f800f0a7a323c2f78c851fda205428f8f290be6295c4c5401d80820454315819100de04040ee852d05fa1aec36082cd003a24ec55b85d71eb900760c8801d11aa32bc1148e0102ae053a17ec06f02020d1a166c1910517159c0d28e9083bb01bc080834705f20b4417f410184320b32044c567034a3a5a037c62b02c2057c044832320be01ec12f88f4808318ac9d9832500821604037840b0a5a12ac254828b00d601440ee8101279e097c6a94041a8b21b7c150866f00820be417e82ff8322159c0d28e6c85fb0a8c152883485170c949d984ab094612a40378025013e14b2037c023003601ba0f8c1f1051500667a6801885730ae434c42fb8c720d1a13cc9f104f227d217cc3370666131a178c3211cb90bae156823505c7513429242df86760ccc55541cf9006073a0b5c28502d602aa16cc5cb2112109a00bc6332836005a148c29105b2472415a806316b10ad636f8227055a0ad216cc227055a346c8e48326856b0a14159d0fd1e124554275429185f61b7c11382ad05210ac631182b127de3352158c5d30b7e4ccc7df41a3834616ea14fc33f286e3cac3ee429d89461cbc18641978b8a414c963819685330584a7a4291864e237a13cc0f512c108be0978a008007000c11241db83b6278a116cf1110a508a64d289b5135226841168848844b271c07a895a81cb12bc11480ff01ca529c0c882252942548419d91c915ad089611480f30322039411794a1242640543dd8e951fc614dc0c884af0dbe4bdc2b985670a0a11d4448825d02be01ec1da82250719095e31480ca845f14fc7484229895e595c11484af04c206446d640e5895e03fcb2b94a715962b3451181911d2a039436f8ace84530c844418376844b595c31188830839053e111819105f6058419983471c02053c45087051325088e0c882fb02c21b7caac82fb04231b7c12195ff0322058415689fd11be0c9c69f85b909d6024c65590e71e8507a65a1900e83bf05448898f9c839f1ab4357865b0cba179424e830283973b3c3698eca8387191c7de41b58572102a0d7c531020a14ba0d6c69105f100c6018895e808f06bc02341ab937a000c4fe4189970a14ec5b2418781f205ec80f41198c9208a2055cb3d00272cac08c8b41002618fc2d381890a6e22ec45f80ab161a157c59a8b21120a2c040c38b3f1066347c57685ad0f920a143ef87511016200c406880f09121eac80a86eb0dda1f8465083550bd60f3c2e781b0830f062408c8b4101562c342af8b21166a241458080010dbe06448878e8f0a0e2c62055cb3507d2061a009c1890a6e04645a08997166a004c36f8b3f10664b243a8880308f64054586855f16560744590401382322d044cb8191166a004c0558b210002113434a86992456458a009c1890a6e04645a08b3f1066398c3a8847b09023c3458680131601062608c8b41226e062436f8b3e8313) (q (ReplayFast.packedGroup 6 0x257412b89588027003c00e800312c6002419d8093102225aa004c003003a25ba001c013001200dc00e800f0006276c2818033134a279c36f96171b7a27241938d170a7606d44c7849b21261d6c87140038006005c14881f48007005c0098037003a27d401a89b500ae004c01b89f5006a26d4251801703ea102c15382a90a26007450e800300a600ec50c91310c72056c35991808077004ca4b8a130c4618e201ac013140200d40074017802600dc00e801713ea00ec082819b260100ee00b8013006e27d401d811d0b0100ee00b8013138e28040078825002e004c01b874913e9005e01b80172a6a023a00bc4a30759004e3618013002e003c07a803a80af0414980803d8946222c3948216807707d429e83791335005e00b800f006e00f404789e906424c04099899111b2053401d403d81ea04742c0801680771b0c0b881910a2e138a00bc00f0012140c019853d134a0a7c4c74009801218a400b803d00764c740fa8291002500ee31486bd006e27a40068d1d095e04fc0c886bb02c200ea01ec009002e003c29f81910c521aec01e931d03ea015c02cc11b1d2d015e0c88629056a3a5c023c0cb0acd00f600480170c521af40c886bb095e00dc0478161001a347409f803b81c218a4af88f430e9a104433840178dbe00243148037003a003c415801304f200ec00b86df001e004c01b801d04f200ec41580090c52015c0f480cb13a900ee657803b00ae09cc4d8403b936a00d602e8a1c802f28742d580cb13b1002600489fd050a002401a803b006e00f4023801716e2585c5c286352b7208b43f14017801200d401d8037007a011c00b9617011d005e1fe8481185e005c62380891665011e0998b532c2e2f1c48f839c807b00240d5403b806e30ac5e18b7b187e1884352820f07fa0a14621961709d60ccc5f482e707ca18dc3328761069500d68e480090025005e0cb8c4b245a170ca5a85eb14d1004e00e822e801300ec00780090c42004c01a80b7007a28741428a19090218841f386a30c661d5400b86550416083c3f28fe70f025304a988407080205340468369008e0c847b74047972a2d94a9d83f5016206ec035876c806b00242579599006900f601b89f4806b00ec310800f0012004c01b803d006a2de45938c3b041e424c3ab80890f7230da01ac03b001e002401e8621002612bc0238a1300b201d45cf8b4917fe424c91680350ead01d61b880590c420f9c24087d314d210042e1877f245a3d240c490931625011e3118be4807b12bc1f3849f0dbe448c89986230a6e147c36687b70156411c8498062802700dc01e8013093e56a47f6881b0f661e0c29e88f1008e1b0c6494013893e56a47f6881b0a7a1f4c8018012808f0cbc1f380b50712011c2e1833510ea01d205ac3391649011e19786c3245a0e2405d8401066a0dc403a403d893e56a47f6881b0a7a1b0c2578623060a40bc5f28a148013003c01d849f095e002429e95a91fda206c0fa8047033202ac817803d133100260fa800905222872004c4af016a0024142801d0dbe0aca05ac0b50c46007414286df0d7a43f469f8f0922aa11aa05ac00f007618841f3828503ea267c05a876305d20d5201dc03b016f12bc296818280bb14fc02e40b58e7a1e0c156801d09023ebc20085ed0c6218cc1b48d49151e209ca9d405d85920172044c20f050a4104170875703521eac7df85c30cad01d600e87c902d62e4a01ec01d056100de03a803709aa00f419781911d2e27ec2b2403d807a01d401b832f001e135400e86df0322159404480dd12de0a1450e40758a8a003a01ec03700ea00f4657801d01721ad405a8e35019640ea05ac075007a0074784803709aa32bc05c86b70d6a02d47d4809b065e003c076948f016d03b626a80330a3a0e7a05bc01d040203b405b800281db007406585690ac24f049198084817332bc00e8f091f520cbca3a932f03ea45542c282e280eb1b7c01ec037065e00f436c84d50dde159403a40b582b2287204dc01d288101d600e8f091f523a5a01ec01d1e123ea401b832f09aa191c3218649288209ac2b08e35076e10fc04289cd13b2246c4ea4037803a00dc11786df017100de08086df001e00dc01d913b1fda323c4828a1c807700740764037801e14e404d86810d9220743768351003a026c007803b0a0e128464783fb0d0214e436480fd00ea00c407a85090a16207437688151e521e7c01e803709aa0a0c14086f30e9e18a41a780b50ac23baa05ac3ef0c92032c20989b104160bca01dc09b0d02040400785390d92207437684a1191e1e7c01e86eb07f600dc26a801d09c20e4405a803101ea01d478c811305060a042ba83bd160610dc01d856118aa3ba4346917482271d9436440b5a332003a04dc101001e14e401b84d5003a28744b782850242026c05a8f091f5239a400cc01d003102d675d8eb90d6e1a447a690d90469026e50e8629003a041498081131d7a3ae42b0868d01363afc50985c5143219049e58c6f0b76225c7cb8327089e0eac8358ead016a01f43b64113803a04140894121803a25bc50e8285001e00dc28389e7020a3aec089cf091f5239aa080c0370172135400785390aca3bba05cc0370b19024e018895a80eb007440f80f510b500f601e803909c900de03a8681001e150c364881d0dda024c6478fed22761bac36184d50172) (ReplayFast.packedGroup 6 0x2ec12140198176064400c810714fe044c168856682273a5c16881a4820b05e47054019820a089c73180191d2a00d400b8092820b089c62782850209041e01b8e94820b552487e407f8a7e316a032c065187e1534618400b81760644005403989fe1f2c2b1400b85ee17a436786d30d221a3c082807f28ea024c305862f010200dc0ca84df001634bc1fd866f09ae12bc163889d058a041c01c8d350e2237340f78dd8807300e40be8d351ace07bc6b941078cde0b1c162889d012600dc25784d7032a182c31783fb0016137c0408d2f1cde39946eb803903de387a03fc07f0da602e417b85e902c2353a082c07f0d22161c20581b5057a00dc049931f048e041203fc691020e17ec304811308160aec0da82a3057a0a941b2825b00a201fc9b841138cde00dc02191c2820f1b3c08381150369041e08386cf022604560498037094e129431681ff0825044e348840b05760af41528093006e133c1bd81ff2655041e3678691047a093c083840b057a043e049931f006d041e33780e505a5040e6a388e1036504060ba8e5e81fb006c00f819c81ef08840454003800606ba021c003008503d6001841a81db000c41740e580063ce2071c0032a590376001886e81af000ca9240cd8006536a05dc0030dc102e6001832a816f000c57940b580062cc2058c00318b102a60018c40814f000c4ff40a58006267204dc0031365025e0018a1a8127000c297408d80062ce2044c00315a901f60018b1080ef000c61c407580062d1a039c00318d101ae0018b9c80d3000c626405780062a8202ac0031751011e0018b04807b000c194403b84e25342014c00f0e6200a44584037800614c201ac003065900ce09685a08057054418e402180ce431200eca35147200ac010801d0322157c4ab8a3302a24ee414c402b9466000c51d8a3d0066200c86187c90f8628a429e802b145a025c51580a5147100ce0018a3b202a51a44ab402b800628ecb358a388043000c5188a3b1472184400e85451466255c67f815114564d3479a8fed145e20340a190c301550076516847b003a20343758420803b000c9648a3a8033000c098401785421604009c1910aca36ec44a80038032004c0018017006614b407240178322005c00982f10026005c1908003006a007401b802b00320d740c8803b1b760084062403b8026036400b4037802600ac00b82a10aca160400c80132b32005a01ac017146e004a015d1c90025008608684c10379006600b80130b0e004c10f801700260a841908019260212b418d4019802e004c150832122220574980801d0c52467c3b8924f0b0e03bc3c984a900d209bc33581ad0032105c08194430d1e46c49ce81cd08aa140200cc01700260a84190911102ba4c0400e8629233e1dc49278383035a0e242c3805504be221403d808104de064421780d7097e093434d40138322058401080130032397430380210026006400e8f090b06008400980190056119c04d9301254605c465c402b802e1b7c0c181850982131447986988033005c001801d0f9a1214af74013803a008478480170006004c12181830032066c2c1893b001a081a00ccdbb04d9004e01080190136005c35b86b908ce44dc002858d0ac6097c00991c31f1e0d9423583e10fda165c10e88012ce100660158021000600d400c824308821ad42ff826905f239aa00cc02b0042000c35b8018806b00ac01080030dbe006600c90a88027026c00e8f09002e003428e85630972004a015c017058e00ac0c1860708d500ae0108017058e00ac35b86070d3100ae00e8f09002e0b0415781cd081500860108e37004243f435b8e3e8043008400e800301c613ba010c01d006a000a00bc0170dbe00da00bc021002e000c0c8801d006e24ec01583270d6e09840b8803d00e900ae00b80030322008401b893b04c2000c00b8191004200dc49d933b02e258040154037848612f40018021002e3532010c02123920582010c021007609740af80370acd008601d856504ba48c40b0819100420c2c68b80e1086900ee0b08191003a00ec7c28f8102463c246dd88e31cbd00ee0c880471d2e011c0b080771b76069409e800d0c9200ec2d28114808f064446781a504ba057c01bc11903221eba00bc01700f6221200bc01d002e029c314806b006e011c02b807300be17a400e93c1091501d66dd8e90802f015c00b81910f5e01f2039c01d01523d9c314807c80d71b7c00b4057802e1b7c00b819100ae192468581a5021d015e00b8603006e0c6435b81910c920a2a01bc003032200741938161022e37fc72e80e31c6e4cc4af7810700360814134864705d60b7c72a40178006064400e8019002e0c9c0b08e37006b038c6ff4017802e00dc2b285630c8a00d400e8cab0152470c07b4037802e00746788191006e0c9c14e800d006600ec35d852d084a57c201dc01d064e00cc0c886230c521ae47908890806f005c6de86bd19b60eca01acd15002e00d400e93c103221594235885d1e9a443ca3d8f42806b00740548f670c5201f468e95850ac9006600e94ab019a5254314910f22221f1434e8d1d0031005e89b801d2782064400b80e10b45005e0c88e631d2e345c6dd401386ca102a004c53f00e5000e00486df0012000c00e89631e1a35544ac40098012000c00e800f12c60cec6478fed002623c4a98827312b6)))) (q (q (ReplayFast.packedGroup 6 0x90a051c30f0b02024c74a40918f9a00ba03fc0a300fe313a025c2db1b9100c67ad81ce805b07ec1d7802d03e6128c2558501024a03d41f791a9107500660b0901d017604f474b4009801200640568a8505ca031c53b401980120064025853f02ca2054018896e809700644b1403186763212004c01900620414004826305ca2a0c1e28a5c80130024018800f12be041489c93b912c1002601881050122184468f8a471482002451f804b0039024652584ed1505012e21b8031020a18449648d1f1016200c406880f148e21dc4398a410faa405437586ed0a7e44e4a998c7302e23cd424f851f25ee15cc52182ef05da1934327815507c60faca2393e90abe07cc048804b135e074c2d8401982ae0062015d4a1235a397200cc019020a00c4015808f83220b940499626805704140a89221100640549098f9d000a29ba00cc019011e0cec53b85570055023e5428019817e06440498e5d017200d404795210676006453592211f62484a05fc0ad017e0cec2a592451fda51a4440887d0182203c40e8f2c8183152c19d92450dd615c42b983c903c61bb41a78351026e03040f840bf815a00640a8853f030a059438d87230dda1ef4a85816d25ee15cc09a83c9017e223c44984af01ba13543eb801d05da54ca06ec0190a7e054453a822b003902b60188a85015a057451240ad806203740c884a30226161c056415d8e2e0072089c173017103760188a85067629bc2ad81e3150500c606e811314de041433e8a55095e2a0c9648803202a0744018411381ba0414257853f09da061437681650f7a1f9497b8573030614141e48a4310ee128433e8ca1022e292c30892c902e211ec4058803147e421480a81430a3e14843e485eb07d619cc0b5815d19e6044ca828592830b1edc407845c8307407406e82590c8a0d140c1801d0ed20cdc0bc8fc31441060e7868201068a51d42c3860b032251e480287f1246200442d040dd820a060c002853f09da292c30880fb25921d4408b880308ea11ec38e8a3f0c8a157c9f483ef01ba5804197818a8307007419b84a30b0e4ee401a8182810f3c248ab85e9010e39d43da4183868a05f47848fa91ca905f6a6283450386505488d8cab046905e611891da82e7161c01a4171891215ca0b5c673050e1734928415d800219ccac386990d2a0cbc17385c3214619442c9828705120f0c6794157866e0072082c157144619dc082880f0dda532c00e415b806a237a0abc01d12c60cdc0ab80b903ae058422d41578542055c3b187610faa1ba48618c6324421f245298503028644748a2858114b6170c53d863b14d9055e150835104fe0d1410f8647298609ec090c25d24610416ac98a7c81f714fc23640dd8abe11ba008c6cf0da617f4008866f062a00dc07280350c4a002ca4e80dc8023024c2c3820108161ca436786d3006e064491880030846322c7849155024a16146ea8e5500224e6c72382d700020e9a066c0670133026474840a78542064404980a7011e0334a61809303221cc474840cd8126064406687f503ca171c069c0bb1d2903362b287690b8e0792047c191011d029e049800f011f019c0108d790e2639ac07081051d221fd42b291cb0da61a62003c0250216001a017c08f017600a4053800f0a7e00bc1998029014e023c0c8815702c221a2047c029005e033491d4029801e034c014802f0c2209dc2768018805300a4017808f2592203c3768093066606440b08f3b1d2a0d3c7358d3f0da60b9c07d824101921cfc34d4029811e024c04d802f03220cccb1282150051023e308809b005e12bc047833309da211c42582150c8e13e4168802907c6273431b847b02421d843c487bd0fca0d3c1a884470aea1c1c1e7828907220efc09b85c30fae16ec11c41218dd2226c86181f51e6627e2047c037005e064479d83332c4a00f42a2819b011d034e01784ed13f9026e007802f09da27f41c3896280c705840668dfe805f003c4d88121005e26d404d8063135a26a429f90c31006405406983e307de1f8428f81170ffa023c24d812d09d207644d740d39352026c03189ad2186200c80a8121005e26d440686eb01a6157c047853f09422a1c322819109f2000c05c8e5c81a7048401789b5135214fc04d816101a6191436e832f032215cc4688e0d09022564168837280c726a4090802f136a034c322809b0a7e564c40488030f2e405403189a50ffa024c1f786250826056c23a8ead29aa0da4286944f219e157c047415b81a6442404d406381a6026cac9880b0f56048401789b50c2219140ad8063022d056e1f78f31223a0e148a281430f0e170c4d784752b8d034e090809b0cee19cc33a81f5135a269406989b11352241408b81599e66050a090c577013500be04d89b10c2200bc4d18fe9135100be04d802f135e19fc4d481210ffe045a017c02f135a18d40ad91450ba626849168159011d00be01789a88243056c04d89a9136200bc4d68625070a33540a189af234a19fc0fa8677024100be04d853d0ce60b74017415b8136269416e85d082b325044d4414f870a178c23484ca8023133c98f837b084600443e64131854a0a8c15f835b04a904be0c880371d0904b62e28cd31fa2465a090c53d005d04761528ac2822f2d4c01b89a102c20644a50411388ea0b9c3479307069e0d540bb81730c9e357c67e8de2820f) (ReplayFast.packedGroup 6 0x1c13e93a5003500a601080112256191c00f86dd00060cdc17492870052064472483a901c211ec2408dd700aa047c2af8132805340440a48e48804b34dc57e40218006008404a80a88043000ca62814d002244ac323801f0db21b7429b8021011a0cdc1748537039632ac7b28e54804319dc94281271196203c57f86ed066e0ba402d834d026609fc9f4817c8023550c15494c502be40747868647298a16940c880111cb9007e997905f0552132200dd32f0d3601342ea8e1b0bc202bc90e4019a59206c440785c30dda405c34d400d894e0472003c3450385000e0068003005200940a8800d00060124003803100560032003c02502a20034003800302c2347c3578803202a07441ea8b7716c6157cab28b8a800f000c00380448007000c05d807f032201641214003804a00341d3801b0006054400c8021000a1abc61888030aa21c741154019804a000c0c883a7003614fc00c83372c49006601281510322046c00c8e0c800700340128191074e003c19b853f02f2007cb1280bd063e000a00dc02500360cdc0474049803600940068b6d09da0b92003c04b00920e9c0128557001a489440a8fc90dd227148618007141d012e1d38683068600942ab91e7001901261d38683068600942ab801b001a479c4f1402b8c3a185c0158116808b00940068b9f1692139c50e402b800e2e4a012cc3f0056009459788031e221bec6278769101e1bb46168545023e54cc63982e704fe06440304025965e006c0068503094601142c38acd0cee0ba40129611101d011601588031e9227f45c09529165d009600d8503001a430c3558c450c3a0092015c01b0a0600348618c63188a00960038bc48043003430b870d000e314200dc01b008a3cea00dc0450036009429f85370322008406689fc8043006c01580250a7e008461680b3235a4fa2022c4af012500ae03f8025801a006c33a86ad101a1bac2b8857308ea00940c8802b0176090c36d811b068d00ae25780250322024cb11402592a212bc0c880931cd5008600d85070a8a15c43df879d01860e9a00dc01b001e12bc61f809303225284015816122562b4c07f8dad270e3d3c010401f9e76046c72f401b801a003c541861f0cea30fcaca81df00f2001461840078c4a3cc488e83850092011400d81b9000e129c0278051013e10bc1ef8c6d092e0324a0685630031001e022804900c6006c0328f310372001c88e8203070a1894267914503264a74050820d003e07e48e393290192012c1008253004a1ca4a06404b805e05842b181b2803f006c798911d04060e1403184cf032602848a280490d26011403281b900a203ac12e8201005e3d8c2b181f7074e05a40258e12803744740248007008a017c3008f310406071400d8f5300c60e14312801f09a6064c03493c1266212c2034c42d0a6a0324258401f80ca007c00184df0f26158c0c6405f9e6244741018007038a007c00d804500c601241c2862501f2000c03294630ac60e0c03493c127e23d9c02f823280d310bc63681b2808b018c798911d04060e143128383028606e4022851b02321dea022c04502f60284aa74063800e3cc488e8203070a189403180692676050c0dc80d1008a0504084806b2a9e092c11d81c1153e01cc01781f71bfd01ce0dc862503ce119423087ac80d7018c312806b01960582035c06302863cc488e820301a2064c0a7841f00d2011408481410372001c1f7838500e616b401781f700d501ce2288459281a0ec2035c03d1bfd01a62ec911c80c7012488e9145253a001c03184931e6206e41c281c11a02059a031d11d228a01242e1806314fa2a345308b2314e5018e003911d228a01242e18063158e2b3456d8b231571018e798911d000e15fc0d480f3001a19dc30f840b1e5e126c4048743056e0a5459b8b0f23222cba003cf3100d2001c26082c2800f3ccc0a18049223a451494e806300d601cc79881bb223a080c1c28075099e083415d8685032602740034075870601a479980631e6206ec027809d049a02e448040739e6206ec1c2862503aa059c15284a701d603c2035c0691e66018c88e862507be107c0ac8c6d00e616bc0354073a23a0f7c0348159092e032420f840d00c63cc403984b90d1a1a1446f40738c063cc40dd877b02c2022a038c6cf0b1901ae05c809080d33cc40dd911d04060e1431280692576134c2538051203e10cc067819280d33cc40dd911d0406042c0868051030d018e8a28049223a3ccc0a1929d1e6206ec1c286250402161c02881810826018c16280f909721a6405d86cf0da2406a031cf3103764514024911d1e66050c94e820104aa0e140c080510b0e0a84312818f062a01ec219816700062404260814700ca158c06240498092036402484a3070a4e6c2c08585024608040df82a7227a079c36780ba8093012425183851e6201c49cd404989460e1479882c3273500b62af802c801b01a404b80b1001a01cc0b1806b01760644121811b1081003605f800d203a064408d9625066e01d2006c09700d601a40a980bf009206440b0807700c6382c006803d0572010a05fc0690a7e02c203bc1911c1a382c369811b141a01aa024c07500ee02c42a28049017e01cc03b811f068a030419b965e818303a480294c2817f01a403b855b012e054411592d30e3e17ac088404980d6012404b40ad8126)) (q (ReplayFast.packedGroup 6 0x4e6c2c0841708220a9400640098016000400290a90a1a3d0c42e894f0012001c00a80208013002c8548001000a00cc004400b8016001400980bb0022064405182f88023004400240138016004a008d0ff0031002e0038160800b064400580051cba04ac09f40058022064400580172046001419b8e5503c200e401d40178d3200a4302400b8022002c79d80070042005c04984e90322091c01b8093021e027c0274017804603f2005cf3b0022001c00e803701260044003802100160b3c169804305ea005c01c86cf0d1e44740e3819f2939005e008800700420b3c983819102c2005a005c011012613a401b8007004219bc688800b05aa1a6c10181a0801700440038021012600dc274843b0846002c003858d0daa03842d78191002d002601a80090171005e0078f430a1a42a200ac2b90815003e00a802f000e003c00f4015805e003c05684a30b0e056c25181fd21be3bec2898587006e12f46568c5f19564d241048d1108a643542da9120801f00ac0174009802e029a002c009000600543088007001e00bc00e85630b02001414986af0036200c5718f490425003e308800f00362b8c68f8b08803b0584000401b8c2211ec41440158006002400380b7016a01f404682ab0149003e5858b29119a0b92004c0030036001c0048aeb16520ccc00a800e8013006c0018007004a4fa4016832f003a2ba459683870c6600241688afd090204b496480ab1016203c0d386270f561bb41f1880519a60d3c03694ae803b03ec276853f02ca045c3b082d129ba0072012c02501f613b49648ae7022e200c80a81d105a2026a012c61115d22c7c1c3854500120b44012401b8006001c05b808d016a0174412801d05a2011a000c00120460644013803d007e00dc0498045003614343b4800521b6105c081401b807e024c01b802700360084000902300921da2022c03f007a006c010800101d6009c0c89023008a3d8402580e901be36ec07681b28097024c01b80210093128c86d8581021e32b407b8130808b00fc0498037007a009c00d802103220004811850d036636ec0d284a321b6160427d84230262020c232403f807a00040c890230882143404c403d803600ba013c4dd0001006e0c8804b0002137400090230036011401b81910092006c02280270a1a06440009023001e00f43b488f7049200fa00dc093003501160c880450126012e00380d2808b012c0004027832200048118027006e024c26e8045001e0124025c4a311cd0126267841700561caa022c02703220214000804511ce00f6049800109ba00dc0c890230079011601380930002137401b8191010a408c251803d807a4c7c0d9403d8126000426e80370322408c267931f195a108c20b8103000e0bec2ae402783220262006c42f004e104a000c0490042064402580450f5a051401e800d2c02000c0178001020202e4316804d062232b4338404d8a1a12940ff8267129a0b2c0db90a908820144368811480970d1c0a240498322001c05d8910808b00dc489403d8322024c48940398da602ea015c007017500860b0803d03220084015403384a2024c01b8415084a02849cd85630aca19140a5403180ce35e43898e6a8057237c0c8802f0056353c99d87cd1caa37fc0bb850d1add00ae0c88e5f0da60d1a014c4e90d3100860178175118e4cec28687cc803f0644037401b800e041a00cc0bb2311004605d88de800f0d1400c80071e120d1400d8fa90042001c0018345002234fc3238029005617ec0188777003d00c600d80071e123ea401b8129006500ae33794c304ba40742b194790c7100a61a281130021007e73a869a800f0d1400f801b000e00dc9f4819103ca03a44a5401f868a00a480e401b8056006c003c121000d006e80e802b0322000c1a280111a7e3c34323801f0062044c01a8f0901de1a6c00d8ba72462002c0194031868a0062015c21f0c8e0d14a6180d70c5a112a00fc0d5068a087c80e8647003e006473a827d1f321f9a014c01f0ac5008680e93e90022008401b902d00661fd401a402180225434043401f8022006408980350736191c00dc66f008612ac36e84f5032248c42d04019a03a0064a47912b0036038c2c686cf04ba132200dc2a900e2132200cc0112256191c01b81911cd60cdc0018019003607940709023047d006e00d81210b41006e07380e128f2036c0bf401980522a6a008c003002244ac323801f003600640108aad025d008600c801b000653140a680112256191c00f86dd0a6e417c154866f04324cbc2af8053034e0004010802b0d36418c018808915962ac48db8ad0806300a419b8e5480532a6402b80fb1529008682f82a90061006600d8003298a00448958647003e1b6482f82a9265e0084014803919561a3c07086911eca011400c8cb1088a068c02640198052004482f82a9000653148958647003e1b6400d8021007203846558f650d221a3c918827f1a6a3e4432584810032011a022c17d205a2bdc7c840398dba417c154866f2256086499780450ac605f4816828d051e09f436390510d364b8c2db816f039200e409d81390a49011600f86dd20be0aa43378219265e000c2af8053034e000434d802b006348c4003402b80a60a34147802b04fa0f6c04093a9046d00ae1328f992875006ea6280112256191c00f86dd043250f40a4849119ca) (q (ReplayFast.packedGroup 1 0x160c8800b001203948118005001a001c05d874d060e102a006c00506220082004c093006e00240058001000a02ec00386cf004202e4019862d0082) (ReplayFast.packedGroup 0 0xf0006002c0008005000e064400486d30061002605d80078486)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33535 : (runProg 6 (evenMask 217) (s33535,get4 s33535 0) p33535).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z726 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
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
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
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
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4019 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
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
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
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
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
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
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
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
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h16 h30 h32 h46 h64 h78 h79 h87 h91 h96 h109 h112 h120 h122 h123 h124 h125
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u23 := (R u87 Z1129 87)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s33535 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3868,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u68 Z1010 68),(R (R Z4882 u78 78) u109 109),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1945 u46 46),Z5752,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2744 117),(R Z7298 u16 16),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4159 u109 109),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u32 Z1193 32),(R Z5172 u112 112),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2044,(R Z6026 u64 64),Z2044,Z2044⟩,⟨(R u57 Z3011 57),(R Z7472 u16 16),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z461,Z4582,Z461,Z461⟩,⟨(R Z1471 u30 30),(R Z5448 u91 91),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2240 u123 123),(R Z6562 u30 30),(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨Z3375,(R Z7841 u64 64),Z3375,Z3375⟩⟩,⟨⟨(R u15 Z724 15),(R Z4793 u78 78),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨Z1749,(R (R Z5562 u109 109) u120 120),Z1749,Z1749⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6964,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3978 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 (R u87 Z1065 87) 117),Z5079,(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨Z1966,Z5778,Z1966,Z1966⟩,⟨(R u53 Z2763 53),(R (R Z7407 u16 16) u46 46),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z270,(R Z4286 u112 112),Z270,Z270⟩,⟨(R u121 Z1268 121),(R Z5325 u91 91),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2095 57),Z6210,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7514,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z517,(R (R Z4634 u109 109) u120 120),Z517,Z517⟩,⟨Z1533,(R Z5475 u91 91),Z1533,Z1533⟩,⟨(R Z2318 u46 46),Z6682,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3465⟩,⟨⟨(R u65 Z845 65),(R Z4814 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1790,Z5653,Z1790,Z1790⟩,⟨(R Z2608 u122 122),(R (R Z7072 u16 16) u30 30),(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3725⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4014 u78 78),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1114,Z5105,Z1114,Z1114⟩,⟨Z1990,(R (R Z5821 u109 109) u112 112),Z1990,Z1990⟩,⟨(R u117 Z2844 117),(R Z7431 u16 16),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4350 u91 91),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1320,Z5376,Z1320,Z1320⟩,⟨Z2169,(R Z6330 u16 16),Z2169,Z2169⟩,⟨(R (R Z3209 u122 122) u125 125),Z7661,(R (R Z3209 u122 122) u125 125),(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨(R u68 Z583 68),Z4690,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u15 Z1569 15),(R Z5498 u91 91),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2406,(R Z6784 u16 16),Z2406,Z2406⟩,Z3563⟩,⟨⟨Z905,(R Z4843 u78 78),Z905,Z905⟩,⟨(R u4 Z1828 4),Z5679,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R Z2665 u123 123),(R Z7148 u46 46),(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z3761⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4036 u78 78) u120 120),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u87 Z1158 87),(R Z5144 u120 120),(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨Z2020,(R Z5859 u120 120),Z2020,Z2020⟩,⟨(R u57 Z2921 57),(R (R Z7451 u16 16) u30 30),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4478,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1363,Z5417,Z1363,Z1363⟩,⟨Z2210,Z6442,Z2210,Z2210⟩,⟨(R (R (R Z3314 u96 96) u112 112) u120 120),(R Z7739 u30 30),(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),(R Z4759 u78 78),(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨(R u65 Z1698 65),Z5537,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2448 u109 109) u112 112),Z6915,(R (R Z2448 u109 109) u112 112),(R (R Z2448 u109 109) u112 112)⟩,Z3615⟩,⟨⟨Z970,(R Z4862 u78 78),Z970,Z970⟩,⟨(R u68 Z1864 68),Z5720,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2722 53),(R Z7199 u16 16),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3876,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1016 68),(R (R Z4887 u78 78) u112 112),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z1949 u46 46),Z5760,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2751 117),(R Z7302 u16 16),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4174 u120 120),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u32 Z1202 32),Z5181,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2050,Z6090,Z2050,Z2050⟩,⟨(R u57 Z3015 57),(R Z7477 u16 16),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z470,(R Z4590 u109 109),Z470,Z470⟩,⟨Z1475,(R (R Z5456 u91 91) u109 109),Z1475,Z1475⟩,⟨Z2247,(R Z6626 u64 64),Z2247,Z2247⟩,Z3385⟩,⟨⟨(R (R u15 Z729 15) u16 16),(R Z4798 u78 78),(R (R u15 Z729 15) u16 16),(R (R u15 Z729 15) u16 16)⟩,⟨Z1761,(R Z5567 u112 112),Z1761,Z1761⟩,⟨Z2560,(R Z7021 u64 64),Z2560,Z2560⟩,Z3682⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z3988 u78 78),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1079,(R Z5088 u91 91),Z1079,Z1079⟩,⟨Z1970,Z5788,Z1970,Z1970⟩,⟨(R u117 Z2787 117),(R Z7412 u16 16),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R Z280 u78 78),Z4306,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R u121 Z1280 121),(R Z5336 u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2123 121),(R Z6234 u16 16),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7556 u64 64),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z4646 u109 109),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨(R (R Z1549 u78 78) u96 96),(R (R (R Z5481 u91 91) u109 109) u112 112),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2391,Z6702,Z2391,Z2391⟩,Z3488⟩,⟨⟨Z864,(R (R Z4818 u78 78) u109 109),Z864,Z864⟩,⟨Z1802,Z5661,Z1802,Z1802⟩,⟨Z2622,(R Z7076 u16 16),Z2622,Z2622⟩,Z3730⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4018 u78 78) u109 109),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1118,Z5109,Z1118,Z1118⟩,⟨Z2001,(R (R Z5828 u109 109) u120 120),Z2001,Z2001⟩,⟨(R u117 (R u87 Z2848 87) 117),(R Z7435 u16 16),(R u117 (R u87 Z2848 87) 117),(R u117 (R u87 Z2848 87) 117)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4367 u91 91),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1328,Z5389,Z1328,Z1328⟩,⟨Z2180,(R (R Z6346 u16 16) u64 64),Z2180,Z2180⟩,⟨(R Z3234 u64 64),(R (R Z7684 u46 46) u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4716 u120 120),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u32 Z1611 32),(R (R Z5505 u91 91) u120 120),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u15 Z2410 15),(R Z6788 u16 16),(R u15 Z2410 15),(R u15 Z2410 15)⟩,Z3574⟩,⟨⟨Z914,(R Z4849 u78 78),Z914,Z914⟩,⟨(R u4 Z1836 4),(R Z5687 u112 112),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2672,Z7185,Z2672,Z2672⟩,Z3776⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4046 u78 78),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u87 Z1164 87),Z5151,(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨Z2024,(R Z5871 u120 120),Z2024,Z2024⟩,⟨(R u57 Z2929 57),(R Z7456 u16 16),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4498 u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u32 Z1395 32),(R (R Z5423 u91 91) u109 109),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2217,Z6462,Z2217,Z2217⟩,⟨Z3331,Z7788,Z3331,Z3331⟩⟩,⟨⟨Z657,(R Z4763 u78 78),Z657,Z657⟩,⟨Z1712,(R Z5544 u112 112),Z1712,Z1712⟩,⟨(R (R Z2452 u79 79) u112 112),(R Z6933 u16 16),(R (R Z2452 u79 79) u112 112),(R (R Z2452 u79 79) u112 112)⟩,Z3621⟩,⟨⟨(R u4 Z980 4),(R (R Z4868 u78 78) u109 109),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u53 Z1885 53),(R (R Z5725 u109 109) u112 112),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2727 53),(R Z7244 u46 46),(R u53 Z2727 53),(R u53 Z2727 53)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3880,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u53 Z1041 53),(R Z4892 u78 78),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1955,(R (R Z5764 u109 109) u120 120),Z1955,Z1955⟩,⟨(R u53 Z2755 53),(R (R Z7306 u16 16) u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z243,Z4186,Z243,Z243⟩,⟨(R (R Z1234 u96 96) u120 120),(R Z5189 u120 120),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨(R (R Z2077 u112 112) u120 120),(R Z6130 u30 30),(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,⟨(R u124 Z3097 124),(R (R Z7483 u16 16) u46 46),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R Z488 u78 78),Z4602,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1481,(R Z5462 u91 91),Z1481,Z1481⟩,⟨(R Z2267 u60 60),Z6642,(R Z2267 u60 60),(R Z2267 u60 60)⟩,Z3418⟩,⟨⟨(R (R (R (R Z807 u78 78) u79 79) u96 96) u112 112),(R (R Z4804 u78 78) u91 91),(R (R (R (R Z807 u78 78) u79 79) u96 96) u112 112),(R (R (R (R Z807 u78 78) u79 79) u96 96) u112 112)⟩,⟨Z1765,Z5572,Z1765,Z1765⟩,⟨Z2579,(R Z7038 u16 16),Z2579,Z2579⟩,Z3691⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z3996 u78 78),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z1101 u30 30),(R Z5093 u91 91),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1974,(R (R Z5798 u112 112) u120 120),Z1974,Z1974⟩,⟨Z2806,(R Z7421 u16 16),Z2806,Z2806⟩⟩,⟨⟨(R u87 Z323 87),(R Z4326 u91 91),(R u87 Z323 87),(R u87 Z323 87)⟩,⟨Z1302,(R Z5356 u112 112),Z1302,Z1302⟩,⟨Z2145,(R Z6302 u16 16),Z2145,Z2145⟩,⟨(R (R Z3183 u30 30) u46 46),Z7586,(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4666 u112 112),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u32 Z1554 32),(R (R Z5486 u91 91) u109 109),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R (R (R Z2398 u78 78) u109 109) u112 112),(R Z6733 u16 16),(R (R (R Z2398 u78 78) u109 109) u112 112),(R (R (R Z2398 u78 78) u109 109) u112 112)⟩,Z3496⟩,⟨⟨Z885,(R (R Z4822 u78 78) u120 120),Z885,Z885⟩,⟨Z1813,(R Z5665 u112 112),Z1813,Z1813⟩,⟨Z2636,(R Z7080 u16 16),Z2636,Z2636⟩,Z3737⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4024 u78 78) u112 112),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1122,Z5129,Z1122,Z1122⟩,⟨Z2009,(R (R Z5839 u112 112) u120 120),Z2009,Z2009⟩,⟨(R Z2880 u64 64),(R Z7442 u16 16),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4390 u109 109),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1338 u122 122),(R Z5397 u112 112),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R Z2187 u122 122),Z6374,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3246,(R Z7695 u30 30),Z3246,Z3246⟩⟩,⟨⟨(R u15 Z603 15),(R Z4720 u120 120),(R u15 Z603 15),(R u15 Z603 15)⟩,⟨(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),Z5523,(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64)⟩,⟨(R u15 Z2414 15),(R (R Z6792 u16 16) u64 64),(R u15 Z2414 15),(R u15 Z2414 15)⟩,Z3589⟩,⟨⟨Z926,(R Z4853 u78 78),Z926,Z926⟩,⟨(R u68 Z1851 68),Z5701,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R Z2691 u60 60),(R Z7190 u16 16),(R Z2691 u60 60),(R Z2691 u60 60)⟩,Z3783⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4130 u91 91),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u87 Z1172 87),Z5159,(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z2028,Z5982,Z2028,Z2028⟩,⟨(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R (R Z7460 u16 16) u64 64),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨Z436,Z4520,Z436,Z436⟩,⟨(R u32 Z1406 32),(R (R Z5427 u91 91) u120 120),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2224,(R Z6478 u46 46),Z2224,Z2224⟩,⟨Z3351,(R Z7799 u46 46),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z716 15),(R (R Z4784 u78 78) u91 91),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1729,(R Z5551 u109 109),Z1729,Z1729⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),(R Z6937 u16 16),(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,Z3639⟩,⟨⟨(R u4 Z987 4),(R (R Z4872 u78 78) u120 120),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1903 117),(R (R Z5734 u112 112) u120 120),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2732 53),(R Z7274 u46 46),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3884,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1058 117),(R Z4897 u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1962,(R Z5769 u112 112),Z1962,Z1962⟩,⟨(R u53 Z2759 53),(R Z7398 u16 16),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z251,Z4266,Z251,Z251⟩,⟨(R u57 Z1244 57),(R (R Z5319 u91 91) u109 109),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R Z2082 u112 112) u120 120),(R Z6174 u16 16),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨(R u124 (R (R Z3101 u122 122) u123 123) 124),(R (R Z7488 u16 16) u64 64),(R u124 (R (R Z3101 u122 122) u123 123) 124),(R u124 (R (R Z3101 u122 122) u123 123) 124)⟩⟩,⟨⟨Z493,(R (R Z4622 u109 109) u112 112),Z493,Z493⟩,⟨(R Z1497 u125 125),(R Z5467 u91 91),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u124 Z2282 124),Z6662,(R u124 Z2282 124),(R u124 Z2282 124)⟩,Z3456⟩,⟨⟨(R u1 Z814 1),(R (R Z4808 u78 78) u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1782,Z5579,Z1782,Z1782⟩,⟨Z2585,(R Z7068 u16 16),Z2585,Z2585⟩,Z3712⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4007 u78 78),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1107,(R (R Z5098 u91 91) u120 120),Z1107,Z1107⟩,⟨Z1982,(R Z5812 u120 120),Z1982,Z1982⟩,⟨(R u53 Z2817 53),(R Z7425 u16 16),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4342 u91 91) u112 112),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1315,(R Z5369 u120 120),Z1315,Z1315⟩,⟨Z2163,(R Z6314 u16 16),Z2163,Z2163⟩,⟨Z3204,Z7655,Z3204,Z3204⟩⟩,⟨⟨(R u68 Z574 68),Z4674,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u32 Z1560 32),(R (R Z5492 u91 91) u112 112),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2402,(R Z6780 u16 16),Z2402,Z2402⟩,Z3527⟩,⟨⟨Z897,(R Z4839 u78 78),Z897,Z897⟩,⟨Z1817,(R Z5672 u109 109),Z1817,Z1817⟩,⟨Z2658,Z7125,Z2658,Z2658⟩,Z3756⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4032 u78 78),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1126,Z5137,Z1126,Z1126⟩,⟨Z2013,(R (R Z5848 u112 112) u120 120),Z2013,Z2013⟩,⟨(R u57 Z2914 57),(R (R Z7447 u16 16) u30 30),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z387,(R Z4406 u120 120),Z387,Z387⟩,⟨Z1348,Z5407,Z1348,Z1348⟩,⟨Z2195,(R Z6398 u64 64),Z2195,Z2195⟩,⟨(R (R Z3259 u123 123) u125 125),(R Z7727 u46 46),(R (R Z3259 u123 123) u125 125),(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨Z618,(R Z4754 u78 78),Z618,Z618⟩,⟨Z1680,(R Z5528 u120 120),Z1680,Z1680⟩,⟨Z2418,Z6836,Z2418,Z2418⟩,Z3595⟩,⟨⟨Z941,(R Z4858 u78 78),Z941,Z941⟩,⟨(R u68 Z1859 68),(R Z5713 u120 120),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u124 Z2706 124),(R Z7194 u16 16),(R u124 Z2706 124),(R u124 Z2706 124)⟩,Z3801⟩⟩,⟨⟨⟨(R u65 Z202 65),Z4142,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u87 Z1178 87),(R Z5166 u109 109),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2033,Z6002,Z2033,Z2033⟩,⟨(R u57 Z2954 57),(R Z7466 u16 16),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z452,Z4550,Z452,Z452⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z5444 u91 91),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2233,Z6510,Z2233,Z2233⟩,⟨Z3357,(R (R Z7829 u46 46) u64 64),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z720 15),(R Z4789 u78 78),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨Z1738,Z5558,Z1738,Z1738⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z6942 u16 16) u46 46),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3645⟩,⟨⟨(R u68 Z1002 68),(R (R Z4877 u78 78) u109 109),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z1919 u109 109),(R Z5743 u120 120),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u117 Z2738 117),(R Z7293 u16 16),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3873,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u68 Z1012 68),(R (R Z4883 u78 78) u112 112),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1946 u46 46),(R Z5753 u109 109),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u117 Z2745 117),(R Z7299 u16 16),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4162 u112 112),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u32 Z1196 32),(R (R Z5174 u112 112) u120 120),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2045,(R Z6042 u16 16),Z2045,Z2045⟩,⟨(R u57 Z3012 57),(R (R Z7473 u16 16) u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z462,Z4585,Z462,Z462⟩,⟨(R Z1472 u30 30),(R (R Z5450 u91 91) u120 120),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2241 u123 123),(R (R Z6566 u30 30) u64 64),(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3376,(R Z7842 u64 64),Z3376,Z3376⟩⟩,⟨⟨(R u15 Z725 15),(R Z4794 u78 78),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨Z1750,(R Z5564 u109 109),Z1750,Z1750⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6970 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3979 u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1067 117),(R Z5080 u109 109),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1967,Z5782,Z1967,Z1967⟩,⟨(R u117 Z2784 117),(R Z7409 u16 16),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R Z275 u78 78),Z4290,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u121 Z1270 121),(R Z5326 u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2112 121),Z6214,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7518 u46 46),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z523,(R (R Z4635 u109 109) u120 120),Z523,Z523⟩,⟨Z1535,(R Z5476 u91 91),Z1535,Z1535⟩,⟨(R Z2319 u46 46),(R Z6690 u46 46),(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3467⟩,⟨⟨(R u65 Z851 65),(R Z4815 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1796,(R Z5656 u112 112),Z1796,Z1796⟩,⟨(R Z2610 u122 122),(R Z7073 u16 16),(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3726⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4015 u78 78),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1115,Z5106,Z1115,Z1115⟩,⟨Z1995,(R (R Z5822 u109 109) u112 112),Z1995,Z1995⟩,⟨(R u117 (R u87 Z2845 87) 117),(R Z7432 u16 16),(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4354 u91 91) u120 120),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1322,(R Z5378 u120 120),Z1322,Z1322⟩,⟨Z2173,(R (R Z6334 u16 16) u46 46),Z2173,Z2173⟩,⟨Z3211,(R Z7663 u46 46),Z3211,Z3211⟩⟩,⟨⟨(R u68 Z586 68),(R Z4694 u120 120),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u15 Z1572 15),(R (R Z5499 u91 91) u120 120),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2407,(R Z6785 u16 16),Z2407,Z2407⟩,Z3566⟩,⟨⟨Z908,(R Z4844 u78 78),Z908,Z908⟩,⟨(R u4 Z1831 4),(R (R Z5680 u109 109) u112 112),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2666,(R Z7168 u46 46),Z2666,Z2666⟩,Z3762⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4042 u78 78),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u87 Z1160 87),Z5147,(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨Z2021,(R Z5864 u120 120),Z2021,Z2021⟩,⟨(R u57 Z2922 57),(R (R (R Z7452 u16 16) u30 30) u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4482 u109 109),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1364,(R Z5420 u91 91),Z1364,Z1364⟩,⟨Z2212,(R Z6446 u64 64),Z2212,Z2212⟩,⟨Z3317,(R (R Z7755 u30 30) u46 46),Z3317,Z3317⟩⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),(R (R Z4760 u78 78) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨(R u65 Z1700 65),(R Z5538 u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R Z2449 u79 79) u109 109) u112 112),(R Z6916 u64 64),(R (R (R Z2449 u79 79) u109 109) u112 112),(R (R (R Z2449 u79 79) u109 109) u112 112)⟩,Z3617⟩,⟨⟨(R u4 Z973 4),(R (R Z4864 u78 78) u120 120),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1871,(R Z5721 u120 120),Z1871,Z1871⟩,⟨(R u53 Z2724 53),(R Z7200 u16 16),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3877,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1023,(R (R Z4888 u78 78) u112 112),Z1023,Z1023⟩,⟨(R Z1950 u46 46),(R (R Z5761 u109 109) u112 112),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R (R u117 Z2752 117) u125 125),(R (R Z7303 u16 16) u46 46),(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨Z225,(R Z4175 u120 120),Z225,Z225⟩,⟨(R Z1205 u23 23),Z5182,(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨Z2053,(R Z6098 u64 64),Z2053,Z2053⟩,⟨(R Z3024 u60 60),(R (R Z7478 u16 16) u64 64),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z476,(R Z4594 u112 112),Z476,Z476⟩,⟨Z1476,(R (R Z5457 u91 91) u112 112),Z1476,Z1476⟩,⟨Z2249,Z6630,Z2249,Z2249⟩,Z3413⟩,⟨⟨(R (R u15 Z730 15) u16 16),(R (R Z4799 u78 78) u91 91),(R (R u15 Z730 15) u16 16),(R (R u15 Z730 15) u16 16)⟩,⟨Z1762,(R (R Z5568 u112 112) u120 120),Z1762,Z1762⟩,⟨Z2573,(R Z7026 u64 64),Z2573,Z2573⟩,Z3683⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z3990 u78 78) u91 91),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1088,(R Z5090 u91 91),Z1088,Z1088⟩,⟨Z1971,(R (R Z5789 u109 109) u112 112),Z1971,Z1971⟩,⟨(R u117 Z2788 117),(R (R Z7413 u16 16) u30 30),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z281,Z4310,Z281,Z281⟩,⟨(R Z1282 u91 91),Z5339,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u121 Z2125 121),Z6246,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7562 u46 46),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z4650 u112 112),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R Z5482 u91 91) u109 109),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R (R Z2395 u109 109) u112 112),(R Z6706 u64 64),(R (R Z2395 u109 109) u112 112),(R (R Z2395 u109 109) u112 112)⟩,Z3489⟩,⟨⟨Z873,(R (R Z4819 u78 78) u112 112),Z873,Z873⟩,⟨Z1803,Z5662,Z1803,Z1803⟩,⟨Z2623,(R Z7077 u16 16),Z2623,Z2623⟩,Z3732⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4019 u78 78) u109 109),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1119,(R Z5111 u120 120),Z1119,Z1119⟩,⟨Z2005,(R Z5831 u109 109),Z2005,Z2005⟩,⟨Z2865,(R Z7438 u16 16),Z2865,Z2865⟩⟩,⟨⟨(R u68 Z371 68),Z4378,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1331,(R (R Z5390 u109 109) u112 112),Z1331,Z1331⟩,⟨(R Z2183 u122 122),Z6350,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R Z3235 u64 64),(R Z7688 u30 30),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4717 u120 120),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u32 (R (R Z1627 u16 16) u30 30) 32),(R Z5508 u91 91),(R u32 (R (R Z1627 u16 16) u30 30) 32),(R u32 (R (R Z1627 u16 16) u30 30) 32)⟩,⟨(R u15 Z2411 15),(R (R Z6789 u16 16) u46 46),(R u15 Z2411 15),(R u15 Z2411 15)⟩,Z3575⟩,⟨⟨Z915,(R Z4850 u78 78),Z915,Z915⟩,⟨(R u4 Z1837 4),(R (R Z5689 u112 112) u120 120),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2678,(R Z7187 u64 64),Z2678,Z2678⟩,Z3778⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4047 u78 78),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u87 Z1165 87),Z5156,(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨Z2025,Z5958,Z2025,Z2025⟩,⟨(R u121 Z2942 121),(R (R Z7457 u16 16) u46 46),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4509,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1396,(R (R Z5424 u91 91) u112 112),Z1396,Z1396⟩,⟨Z2219,Z6466,Z2219,Z2219⟩,⟨Z3337,(R Z7791 u46 46),Z3337,Z3337⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R (R Z4764 u78 78) u120 120),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨Z1718,Z5546,Z1718,Z1718⟩,⟨Z2459,(R Z6934 u16 16),Z2459,Z2459⟩,Z3629⟩,⟨⟨(R u4 Z982 4),(R (R Z4869 u78 78) u112 112),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u53 Z1888 53),(R (R Z5728 u109 109) u120 120),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2728 53),(R (R Z7256 u30 30) u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3881,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u53 Z1043 53),(R Z4893 u78 78),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1957,(R Z5766 u109 109),Z1957,Z1957⟩,⟨(R u53 Z2756 53),Z7329,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z248,Z4187,Z248,Z248⟩,⟨Z1235,Z5192,Z1235,Z1235⟩,⟨(R Z2078 u112 112),Z6142,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u124 Z3098 124),(R (R Z7484 u16 16) u46 46),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z490,(R Z4606 u120 120),Z490,Z490⟩,⟨Z1485,(R Z5463 u91 91),Z1485,Z1485⟩,⟨(R u124 Z2271 124),(R Z6650 u64 64),(R u124 Z2271 124),(R u124 Z2271 124)⟩,Z3430⟩,⟨⟨(R (R (R (R Z808 u78 78) u79 79) u96 96) u112 112),(R (R (R Z4805 u78 78) u91 91) u109 109),(R (R (R (R Z808 u78 78) u79 79) u96 96) u112 112),(R (R (R (R Z808 u78 78) u79 79) u96 96) u112 112)⟩,⟨Z1770,(R Z5573 u120 120),Z1770,Z1770⟩,⟨Z2581,(R Z7053 u16 16),Z2581,Z2581⟩,Z3692⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4002 u78 78),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1103,(R (R Z5094 u91 91) u109 109),Z1103,Z1103⟩,⟨Z1975,(R Z5801 u112 112),Z1975,Z1975⟩,⟨(R u53 Z2807 53),(R (R Z7422 u16 16) u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R Z329 u79 79),(R Z4330 u91 91),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R Z1310 u30 30),Z5362,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2151,(R Z6306 u16 16),Z2151,Z2151⟩,⟨Z3198,Z7641,Z3198,Z3198⟩⟩,⟨⟨(R u4 Z560 4),(R Z4667 u112 112),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u32 (R u15 Z1556 15) 32),(R (R Z5487 u91 91) u109 109),(R u32 (R u15 Z1556 15) 32),(R u32 (R u15 Z1556 15) 32)⟩,⟨(R (R Z2399 u78 78) u109 109),Z6740,(R (R Z2399 u78 78) u109 109),(R (R Z2399 u78 78) u109 109)⟩,Z3498⟩,⟨⟨Z887,(R Z4824 u78 78),Z887,Z887⟩,⟨Z1814,(R Z5668 u120 120),Z1814,Z1814⟩,⟨Z2639,(R (R Z7081 u16 16) u64 64),Z2639,Z2639⟩,Z3738⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4026 u78 78),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1123,(R Z5130 u109 109),Z1123,Z1123⟩,⟨Z2010,(R Z5842 u112 112),Z2010,Z2010⟩,⟨(R Z2881 u64 64),(R (R Z7443 u16 16) u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4394 u112 112),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1339 u122 122),(R (R Z5399 u112 112) u120 120),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R Z2188 u122 122),Z6378,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z3247,Z7706,Z3247,Z3247⟩⟩,⟨⟨Z609,Z4730,Z609,Z609⟩,⟨(R (R u32 (R Z1631 u16 16) 32) u64 64),(R Z5524 u109 109),(R (R u32 (R Z1631 u16 16) 32) u64 64),(R (R u32 (R Z1631 u16 16) 32) u64 64)⟩,⟨Z2415,Z6798,Z2415,Z2415⟩,Z3591⟩,⟨⟨Z932,(R Z4854 u78 78),Z932,Z932⟩,⟨(R u68 Z1853 68),(R Z5704 u120 120),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u124 Z2694 124),(R Z7191 u16 16),(R u124 Z2694 124),(R u124 Z2694 124)⟩,Z3787⟩⟩,⟨⟨⟨(R u1 Z181 1),Z4133,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u87 Z1174 87),(R Z5161 u120 120),(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨Z2029,Z5986,Z2029,Z2029⟩,⟨(R u57 Z2951 57),(R Z7461 u16 16),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z440,(R Z4522 u109 109),Z440,Z440⟩,⟨(R Z1418 u60 60),(R Z5429 u91 91),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2226,Z6486,Z2226,Z2226⟩,⟨Z3352,(R Z7804 u46 46),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z717 15),(R Z4785 u78 78),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1734,(R Z5552 u112 112),Z1734,Z1734⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),(R Z6938 u16 16),(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,Z3641⟩,⟨⟨(R u4 Z989 4),(R Z4874 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1907 117),(R Z5736 u112 112),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2735 53),(R Z7282 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3885,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1059 117),(R (R Z4899 u78 78) u120 120),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1963,(R (R Z5770 u112 112) u120 120),Z1963,Z1963⟩,⟨(R u53 Z2760 53),(R Z7399 u16 16),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z254,Z4270,Z254,Z254⟩,⟨(R u57 Z1248 57),(R (R Z5320 u91 91) u112 112),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2083,Z6182,Z2083,Z2083⟩,⟨(R u124 (R (R Z3102 u122 122) u123 123) 124),(R Z7502 u30 30),(R u124 (R (R Z3102 u122 122) u123 123) 124),(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩⟩,⟨⟨(R u15 Z499 15),(R Z4626 u109 109),(R u15 Z499 15),(R u15 Z499 15)⟩,⟨(R Z1498 u125 125),(R (R Z5469 u91 91) u120 120),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u124 Z2284 124),Z6666,(R u124 Z2284 124),(R u124 Z2284 124)⟩,Z3458⟩,⟨⟨Z833,(R (R (R Z4809 u78 78) u91 91) u120 120),Z833,Z833⟩,⟨Z1787,Z5580,Z1787,Z1787⟩,⟨Z2598,(R Z7069 u16 16),Z2598,Z2598⟩,Z3713⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4008 u78 78),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1108,(R Z5100 u91 91),Z1108,Z1108⟩,⟨Z1984,(R Z5813 u120 120),Z1984,Z1984⟩,⟨(R u53 Z2818 53),(R Z7426 u16 16),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4345 u91 91),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1316,Z5372,Z1316,Z1316⟩,⟨Z2164,(R Z6318 u16 16),Z2164,Z2164⟩,⟨(R (R Z3205 u122 122) u125 125),(R Z7656 u46 46),(R (R Z3205 u122 122) u125 125),(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨(R u68 Z577 68),Z4676,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u32 (R u15 Z1563 15) 32),(R (R Z5493 u91 91) u112 112),(R u32 (R u15 Z1563 15) 32),(R u32 (R u15 Z1563 15) 32)⟩,⟨Z2403,(R Z6781 u16 16),Z2403,Z2403⟩,Z3530⟩,⟨⟨Z899,(R Z4840 u78 78),Z899,Z899⟩,⟨(R u4 Z1822 4),(R Z5673 u112 112),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2660 u123 123),(R Z7127 u64 64),(R Z2660 u123 123),(R Z2660 u123 123)⟩,Z3758⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4033 u78 78) u120 120),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1127,(R Z5140 u109 109),Z1127,Z1127⟩,⟨Z2014,(R (R Z5849 u112 112) u120 120),Z2014,Z2014⟩,⟨(R u57 Z2917 57),(R (R Z7448 u16 16) u30 30),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4407 u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1349,(R Z5408 u120 120),Z1349,Z1349⟩,⟨Z2196,Z6402,Z2196,Z2196⟩,⟨(R (R Z3260 u123 123) u125 125),(R Z7728 u46 46),(R (R Z3260 u123 123) u125 125),(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨Z619,(R Z4756 u78 78),Z619,Z619⟩,⟨(R u65 Z1689 65),Z5531,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u15 Z2420 15),(R Z6886 u16 16),(R u15 Z2420 15),(R u15 Z2420 15)⟩,Z3596⟩,⟨⟨(R Z942 u23 23),(R Z4859 u78 78),(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R u68 Z1860 68),Z5716,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u124 Z2707 124),(R Z7196 u16 16),(R u124 Z2707 124),(R u124 Z2707 124)⟩,Z3803⟩⟩,⟨⟨⟨(R u65 Z206 65),Z4150,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u87 Z1179 87),(R Z5167 u109 109),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2038,Z6006,Z2038,Z2038⟩,⟨(R u57 Z2955 57),(R (R Z7467 u16 16) u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z453,(R Z4558 u109 109),Z453,Z453⟩,⟨Z1447,(R Z5445 u91 91),Z1447,Z1447⟩,⟨(R Z2236 u123 123),(R Z6518 u46 46),(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨Z3359,(R Z7831 u64 64),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z721 15),(R Z4790 u78 78),(R u15 Z721 15),(R u15 Z721 15)⟩,⟨Z1743,(R (R Z5559 u109 109) u112 112),Z1743,Z1743⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6943 u16 16),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3649⟩,⟨⟨(R u68 Z1004 68),(R (R Z4878 u78 78) u109 109),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1924,Z5746,Z1924,Z1924⟩,⟨(R u117 Z2740 117),(R Z7295 u16 16),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3856⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3874,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z1013 68),(R (R Z4884 u78 78) u112 112),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1947,(R Z5754 u112 112),Z1947,Z1947⟩,⟨(R u117 Z2747 117),(R Z7300 u16 16),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z214 65),Z4166,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u32 Z1197 32),(R Z5177 u112 112),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2046,Z6054,Z2046,Z2046⟩,⟨(R u57 Z3013 57),(R (R Z7475 u16 16) u46 46),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z464,Z4586,Z464,Z464⟩,⟨Z1473,(R Z5452 u91 91),Z1473,Z1473⟩,⟨Z2242,(R Z6614 u46 46),Z2242,Z2242⟩,⟨Z3382,(R Z7847 u64 64),Z3382,Z3382⟩⟩,⟨⟨(R (R u15 Z726 15) u16 16),(R (R Z4795 u78 78) u120 120),(R (R u15 Z726 15) u16 16),(R (R u15 Z726 15) u16 16)⟩,⟨Z1755,(R Z5565 u109 109),Z1755,Z1755⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6976,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3980 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1069 117),(R Z5081 u112 112),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1968,(R Z5784 u120 120),Z1968,Z1968⟩,⟨(R u117 Z2785 117),(R (R Z7410 u16 16) u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R Z276 u78 78),Z4294,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u121 Z1271 121),(R Z5333 u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2117 121),(R Z6218 u46 46),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7522 u30 30),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R (R Z4636 u109 109) u120 120),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1544,(R (R Z5477 u91 91) u120 120),Z1544,Z1544⟩,⟨(R Z2320 u46 46),(R Z6694 u46 46),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3477⟩,⟨⟨(R u65 Z854 65),(R Z4816 u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1797,Z5657,Z1797,Z1797⟩,⟨(R Z2611 u122 122),(R Z7074 u16 16),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3727⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4016 u78 78),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1116,(R Z5107 u109 109),Z1116,Z1116⟩,⟨Z1996,(R (R Z5824 u109 109) u120 120),Z1996,Z1996⟩,⟨(R u117 Z2846 117),(R (R Z7433 u16 16) u64 64),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4362 u91 91),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1325,Z5381,Z1325,Z1325⟩,⟨Z2175,(R Z6338 u16 16),Z2175,Z2175⟩,⟨(R Z3232 u64 64),(R Z7674 u46 46),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u68 Z587 68),Z4706,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u87 Z1594 87),(R Z5502 u91 91),(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨(R u15 Z2408 15),(R Z6786 u16 16),(R u15 Z2408 15),(R u15 Z2408 15)⟩,Z3568⟩,⟨⟨Z911,(R (R Z4845 u78 78) u120 120),Z911,Z911⟩,⟨(R u4 Z1833 4),(R (R Z5683 u109 109) u120 120),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2667,(R (R Z7169 u46 46) u64 64),Z2667,Z2667⟩,Z3763⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4044 u78 78),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u87 Z1161 87),(R Z5149 u109 109),(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨Z2022,(R Z5865 u120 120),Z2022,Z2022⟩,⟨(R u57 Z2927 57),(R Z7453 u16 16),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4486 u112 112),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1367,(R Z5421 u91 91),Z1367,Z1367⟩,⟨Z2215,Z6450,Z2215,Z2215⟩,⟨Z3321,(R (R Z7758 u30 30) u64 64),Z3321,Z3321⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R Z4761 u78 78) u112 112),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R u65 Z1703 65),Z5541,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R Z2450 u79 79) u109 109) u112 112),(R Z6917 u16 16),(R (R (R Z2450 u79 79) u109 109) u112 112),(R (R (R Z2450 u79 79) u109 109) u112 112)⟩,Z3619⟩,⟨⟨(R u4 Z976 4),(R Z4866 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u53 Z1874 53),Z5723,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2725 53),(R (R Z7201 u16 16) u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3878,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u53 Z1030 53),(R Z4889 u78 78),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1952,(R Z5762 u109 109),Z1952,Z1952⟩,⟨Z2753,(R Z7304 u16 16),Z2753,Z2753⟩⟩,⟨⟨Z228,Z4182,Z228,Z228⟩,⟨(R u87 Z1209 87),(R Z5183 u120 120),(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨Z2055,(R Z6110 u16 16),Z2055,Z2055⟩,⟨(R u124 Z3095 124),(R (R Z7479 u16 16) u46 46),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z482,(R Z4596 u112 112),Z482,Z482⟩,⟨Z1478,(R Z5458 u91 91),Z1478,Z1478⟩,⟨Z2255,Z6634,Z2255,Z2255⟩,Z3415⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R (R Z4802 u78 78) u91 91),(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨Z1763,(R Z5570 u112 112),Z1763,Z1763⟩,⟨Z2575,(R Z7030 u64 64),Z2575,Z2575⟩,Z3684⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z3992 u78 78) u91 91),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z1098 u30 30),(R Z5091 u91 91),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1972,(R (R Z5792 u109 109) u120 120),Z1972,Z1972⟩,⟨(R u117 Z2789 117),(R Z7417 u16 16),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R Z304 u23 23),(R Z4314 u91 91),(R Z304 u23 23),(R Z304 u23 23)⟩,⟨Z1288,Z5352,Z1288,Z1288⟩,⟨(R Z2131 u109 109),(R Z6294 u16 16),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),Z7567,(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4658 u112 112) u120 120),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R Z1552 u78 78) u96 96),(R (R Z5483 u91 91) u109 109),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R (R (R Z2396 u78 78) u109 109) u112 112),(R Z6710 u64 64),(R (R (R Z2396 u78 78) u109 109) u112 112),(R (R (R Z2396 u78 78) u109 109) u112 112)⟩,Z3491⟩,⟨⟨Z879,(R Z4820 u78 78),Z879,Z879⟩,⟨Z1805,Z5663,Z1805,Z1805⟩,⟨Z2634,(R (R Z7078 u16 16) u46 46),Z2634,Z2634⟩,Z3733⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4020 u78 78) u109 109),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1120,Z5114,Z1120,Z1120⟩,⟨Z2007,(R (R Z5833 u109 109) u120 120),Z2007,Z2007⟩,⟨Z2869,(R (R Z7440 u16 16) u46 46),Z2869,Z2869⟩⟩,⟨⟨(R u68 Z372 68),Z4382,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1336 u122 122),(R (R Z5393 u109 109) u120 120),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R Z2185 u122 122),Z6354,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z3237,(R (R Z7693 u30 30) u46 46),Z3237,Z3237⟩⟩,⟨⟨Z599,(R Z4718 u120 120),Z599,Z599⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),Z5521,(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨Z2412,(R Z6790 u16 16),Z2412,Z2412⟩,Z3585⟩,⟨⟨Z916,(R (R Z4851 u78 78) u109 109),Z916,Z916⟩,⟨(R u4 Z1838 4),(R Z5692 u112 112),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2679,(R Z7188 u16 16),Z2679,Z2679⟩,Z3780⟩⟩,⟨⟨⟨Z175,(R Z4048 u78 78),Z175,Z175⟩,⟨(R u87 Z1166 87),(R Z5157 u109 109),(R u87 Z1166 87),(R u87 Z1166 87)⟩,⟨Z2026,(R Z5970 u16 16),Z2026,Z2026⟩,⟨(R u121 Z2943 121),(R Z7458 u16 16),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4510,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u32 Z1399 32),(R Z5425 u91 91),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2220,Z6470,Z2220,Z2220⟩,⟨Z3339,(R Z7792 u46 46),Z3339,Z3339⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R Z4766 u78 78),(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨Z1720,(R Z5547 u120 120),Z1720,Z1720⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6935 u16 16),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3633⟩,⟨⟨(R u4 Z984 4),(R Z4870 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u53 Z1891 53),(R Z5731 u109 109),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2729 53),(R Z7261 u46 46),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3882,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u117 (R u87 Z1053 87) 117),(R (R Z4894 u78 78) u120 120),(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨Z1959,(R Z5767 u109 109),Z1959,Z1959⟩,⟨(R u53 Z2757 53),Z7350,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z249,(R Z4254 u91 91),Z249,Z249⟩,⟨(R u57 Z1239 57),(R Z5315 u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2080 u112 112) u120 120),Z6146,(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨(R u124 (R (R Z3099 u122 122) u123 123) 124),(R (R (R Z7485 u16 16) u46 46) u64 64),(R u124 (R (R Z3099 u122 122) u123 123) 124),(R u124 (R (R Z3099 u122 122) u123 123) 124)⟩⟩,⟨⟨(R Z491 u78 78),Z4614,(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R Z1495 u125 125),(R (R Z5465 u91 91) u109 109),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u124 Z2276 124),Z6654,(R u124 Z2276 124),(R u124 Z2276 124)⟩,Z3451⟩,⟨⟨(R (R (R Z809 u79 79) u96 96) u112 112),(R (R (R Z4806 u78 78) u91 91) u112 112),(R (R (R Z809 u79 79) u96 96) u112 112),(R (R (R Z809 u79 79) u96 96) u112 112)⟩,⟨Z1773,Z5576,Z1773,Z1773⟩,⟨Z2582,(R Z7064 u46 46),Z2582,Z2582⟩,Z3707⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4004 u78 78),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1104,(R (R Z5095 u91 91) u112 112),Z1104,Z1104⟩,⟨Z1976,Z5802,Z1976,Z1976⟩,⟨(R u53 Z2808 53),(R Z7423 u16 16),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z334,(R Z4334 u91 91),Z334,Z334⟩,⟨(R Z1311 u30 30),(R Z5365 u109 109),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R Z2157 u46 46),(R (R Z6309 u16 16) u30 30),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3199,(R (R Z7648 u30 30) u46 46),Z3199,Z3199⟩⟩,⟨⟨(R u4 Z561 4),(R Z4670 u112 112),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u32 Z1557 32),(R (R Z5488 u91 91) u112 112),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R (R Z2400 u78 78) u112 112),(R Z6749 u16 16),(R (R Z2400 u78 78) u112 112),(R (R Z2400 u78 78) u112 112)⟩,Z3501⟩,⟨⟨Z891,(R Z4825 u78 78),Z891,Z891⟩,⟨Z1815,Z5670,Z1815,Z1815⟩,⟨Z2645,Z7084,Z2645,Z2645⟩,Z3739⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4028 u78 78),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1124,(R Z5131 u112 112),Z1124,Z1124⟩,⟨Z2011,(R (R Z5843 u112 112) u120 120),Z2011,Z2011⟩,⟨(R Z2883 u64 64),(R (R Z7444 u16 16) u30 30),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z379 68),Z4398,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1340 u122 122),(R Z5401 u112 112),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2189,(R Z6386 u46 46),Z2189,Z2189⟩,⟨Z3257,(R Z7708 u46 46),Z3257,Z3257⟩⟩,⟨⟨(R u15 Z612 15),(R Z4752 u78 78),(R u15 Z612 15),(R u15 Z612 15)⟩,⟨(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64),(R Z5525 u112 112),(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64)⟩,⟨(R u15 Z2416 15),(R Z6825 u46 46),(R u15 Z2416 15),(R u15 Z2416 15)⟩,Z3593⟩,⟨⟨(R Z938 u23 23),(R (R Z4855 u78 78) u120 120),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R u68 Z1854 68),(R Z5709 u109 109),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u124 Z2700 124),(R (R Z7192 u16 16) u30 30),(R u124 Z2700 124),(R u124 Z2700 124)⟩,Z3789⟩⟩,⟨⟨⟨(R u1 Z186 1),Z4134,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u87 Z1175 87),Z5164,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2030,(R Z5990 u30 30),Z2030,Z2030⟩,⟨(R u57 Z2952 57),(R Z7462 u16 16),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z446,Z4530,Z446,Z446⟩,⟨(R u124 Z1435 124),(R Z5430 u91 91),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2228,(R Z6490 u64 64),Z2228,Z2228⟩,⟨Z3353,(R (R Z7814 u46 46) u64 64),Z3353,Z3353⟩⟩,⟨⟨(R u15 Z718 15),(R Z4787 u78 78),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨Z1735,Z5554,Z1735,Z1735⟩,⟨(R (R Z2479 u16 16) u64 64),(R Z6939 u16 16),(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,Z3642⟩,⟨⟨(R u4 Z990 4),(R Z4875 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 Z1909 117),(R Z5737 u112 112),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2736 53),(R (R Z7289 u46 46) u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3886,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 (R u87 Z1062 87) 117),(R (R Z4900 u78 78) u120 120),(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨Z1964,(R Z5772 u112 112),Z1964,Z1964⟩,⟨(R u53 Z2761 53),(R (R Z7401 u16 16) u30 30),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z258,Z4274,Z258,Z258⟩,⟨(R u57 Z1250 57),(R Z5321 u91 91),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u57 Z2086 57),Z6186,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u124 (R Z3103 u123 123) 124),(R Z7508 u46 46),(R u124 (R Z3103 u123 123) 124),(R u124 (R Z3103 u123 123) 124)⟩⟩,⟨⟨Z503,(R Z4628 u109 109),Z503,Z503⟩,⟨(R Z1499 u125 125),(R Z5472 u91 91),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2290 u112 112),(R Z6670 u64 64),(R Z2290 u112 112),(R Z2290 u112 112)⟩,Z3460⟩,⟨⟨(R u65 Z840 65),(R (R Z4811 u78 78) u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1788,(R Z5582 u120 120),Z1788,Z1788⟩,⟨Z2602,(R Z7070 u16 16),Z2602,Z2602⟩,Z3719⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4010 u78 78),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1110,(R Z5101 u91 91),Z1110,Z1110⟩,⟨Z1985,Z5816,Z1985,Z1985⟩,⟨(R u53 Z2820 53),(R Z7428 u16 16),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4346 u91 91),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1317,(R Z5374 u109 109),Z1317,Z1317⟩,⟨Z2166,(R Z6322 u16 16),Z2166,Z2166⟩,⟨(R (R Z3206 u122 122) u125 125),Z7657,(R (R Z3206 u122 122) u125 125),(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4678 u120 120),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u15 Z1565 15),(R (R Z5495 u91 91) u120 120),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2404,(R Z6782 u16 16),Z2404,Z2404⟩,Z3531⟩,⟨⟨Z901,(R (R Z4841 u78 78) u109 109),Z901,Z901⟩,⟨(R u4 Z1825 4),(R Z5676 u120 120),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2661 u123 123),(R Z7135 u30 30),(R Z2661 u123 123),(R Z2661 u123 123)⟩,Z3759⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4034 u78 78) u120 120),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1128,(R Z5141 u112 112),Z1128,Z1128⟩,⟨Z2016,(R Z5852 u112 112),Z2016,Z2016⟩,⟨(R u57 Z2918 57),(R (R (R Z7449 u16 16) u30 30) u46 46),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4414,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1358,Z5411,Z1358,Z1358⟩,⟨Z2198,Z6426,Z2198,Z2198⟩,⟨(R (R Z3263 u123 123) u125 125),(R (R Z7729 u46 46) u64 64),(R (R Z3263 u123 123) u125 125),(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4757 u78 78),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u65 Z1692 65),(R Z5534 u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u15 Z2421 15),(R Z6902 u16 16),(R u15 Z2421 15),(R u15 Z2421 15)⟩,Z3613⟩,⟨⟨(R u87 Z956 87),(R (R Z4860 u78 78) u109 109),(R u87 Z956 87),(R u87 Z956 87)⟩,⟨(R u68 Z1862 68),(R Z5718 u112 112),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R Z2715 u120 120),(R Z7197 u16 16),(R Z2715 u120 120),(R Z2715 u120 120)⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z4157 u109 109),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u87 Z1181 87),(R (R Z5168 u109 109) u120 120),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2040,Z6010,Z2040,Z2040⟩,⟨(R u57 Z2956 57),(R Z7468 u16 16),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z456,Z4566,Z456,Z456⟩,⟨(R Z1469 u30 30),(R (R Z5446 u91 91) u109 109),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2238 u123 123),(R Z6530 u64 64),(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨Z3372,(R Z7837 u46 46),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z722 15),(R (R Z4791 u78 78) u109 109),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1744,(R Z5560 u109 109),Z1744,Z1744⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6944 u16 16),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3651⟩,⟨⟨(R u68 Z1006 68),(R (R (R Z4879 u78 78) u109 109) u120 120),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1928,(R Z5748 u120 120),Z1928,Z1928⟩,⟨(R u117 Z2741 117),(R Z7296 u16 16),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3875,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z1015 68),(R (R (R Z4885 u78 78) u112 112) u120 120),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z1948 u46 46),Z5755,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2748 117),(R Z7301 u16 16),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z218 65),Z4170,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u32 Z1200 32),(R Z5179 u120 120),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2047,Z6078,Z2047,Z2047⟩,⟨(R u57 Z3014 57),(R Z7476 u16 16),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z466,Z4587,Z466,Z466⟩,⟨Z1474,(R Z5453 u91 91),Z1474,Z1474⟩,⟨Z2243,Z6622,Z2243,Z2243⟩,⟨Z3384,(R (R Z7851 u46 46) u64 64),Z3384,Z3384⟩⟩,⟨⟨(R (R u15 Z728 15) u16 16),(R Z4797 u78 78),(R (R u15 Z728 15) u16 16),(R (R u15 Z728 15) u16 16)⟩,⟨Z1760,(R Z5566 u112 112),Z1760,Z1760⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6988 u46 46),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3680⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z3986 u78 78),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1076,Z5087,Z1076,Z1076⟩,⟨Z1969,(R Z5785 u120 120),Z1969,Z1969⟩,⟨(R u117 Z2786 117),(R Z7411 u16 16),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R Z279 u78 78),(R Z4298 u120 120),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R u121 Z1279 121),Z5335,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2119 121),Z6222,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3158,(R Z7529 u30 30),Z3158,Z3158⟩⟩,⟨⟨(R Z543 u91 91),(R Z4642 u109 109),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z5480 u91 91),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2321,(R (R Z6698 u46 46) u64 64),Z2321,Z2321⟩,Z3481⟩,⟨⟨Z859,(R Z4817 u78 78),Z859,Z859⟩,⟨Z1799,(R Z5659 u120 120),Z1799,Z1799⟩,⟨Z2613,(R Z7075 u16 16),Z2613,Z2613⟩,Z3729⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4017 u78 78) u109 109),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1117,(R Z5108 u112 112),Z1117,Z1117⟩,⟨Z1998,(R Z5827 u109 109),Z1998,Z1998⟩,⟨(R u117 (R u87 Z2847 87) 117),(R (R Z7434 u16 16) u30 30),(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4366 u91 91),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1326,(R Z5386 u120 120),Z1326,Z1326⟩,⟨Z2177,(R Z6342 u16 16),Z2177,Z2177⟩,⟨(R Z3233 u64 64),(R Z7682 u46 46),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4714 u120 120),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R Z5504 u91 91) u120 120),(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R (R Z1602 u79 79) u91 91) u96 96)⟩,⟨Z2409,(R Z6787 u16 16),Z2409,Z2409⟩,Z3570⟩,⟨⟨Z913,(R Z4848 u78 78),Z913,Z913⟩,⟨(R u4 Z1834 4),(R Z5686 u109 109),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2670,(R Z7173 u16 16),Z2670,Z2670⟩,Z3775⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4045 u78 78),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u87 Z1163 87),(R Z5150 u112 112),(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z2023,Z5868,Z2023,Z2023⟩,⟨(R u57 Z2928 57),(R Z7455 u16 16),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4490,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1394,(R Z5422 u91 91),Z1394,Z1394⟩,⟨Z2216,(R Z6454 u30 30),Z2216,Z2216⟩,⟨Z3323,(R Z7783 u46 46),Z3323,Z3323⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R Z4762 u78 78),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨Z1706,(R Z5543 u109 109),Z1706,Z1706⟩,⟨(R (R (R Z2451 u79 79) u109 109) u112 112),(R Z6932 u16 16),(R (R (R Z2451 u79 79) u109 109) u112 112),(R (R (R Z2451 u79 79) u109 109) u112 112)⟩,Z3620⟩,⟨⟨(R u4 Z978 4),(R Z4867 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u53 Z1879 53),Z5724,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2726 53),Z7220,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3879,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u53 Z1032 53),(R (R Z4890 u78 78) u120 120),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1954,(R Z5763 u109 109),Z1954,Z1954⟩,⟨(R u53 Z2754 53),(R Z7305 u16 16),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z237,Z4185,Z237,Z237⟩,⟨(R u87 Z1211 87),Z5186,(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨Z2060,Z6122,Z2060,Z2060⟩,⟨(R u124 Z3096 124),(R (R Z7482 u16 16) u64 64),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R Z487 u78 78),Z4598,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1479,(R (R Z5460 u91 91) u120 120),Z1479,Z1479⟩,⟨(R Z2266 u60 60),(R Z6638 u46 46),(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3417⟩,⟨⟨(R (R (R Z806 u78 78) u79 79) u112 112),(R (R Z4803 u78 78) u91 91),(R (R (R Z806 u78 78) u79 79) u112 112),(R (R (R Z806 u78 78) u79 79) u112 112)⟩,⟨Z1764,(R Z5571 u112 112),Z1764,Z1764⟩,⟨Z2576,(R Z7035 u64 64),Z2576,Z2576⟩,Z3686⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z3994 u78 78),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1100 u30 30),(R Z5092 u91 91),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1973,(R Z5795 u109 109),Z1973,Z1973⟩,⟨(R Z2805 u120 120),(R (R Z7419 u16 16) u46 46),(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R u87 Z317 87),(R Z4322 u91 91),(R u87 Z317 87),(R u87 Z317 87)⟩,⟨Z1296,Z5354,Z1296,Z1296⟩,⟨Z2136,(R Z6298 u16 16),Z2136,Z2136⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),Z7576,(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4665 u112 112),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1553,(R (R (R Z5484 u91 91) u109 109) u120 120),Z1553,Z1553⟩,⟨(R (R (R Z2397 u78 78) u109 109) u112 112),(R Z6716 u16 16),(R (R (R Z2397 u78 78) u109 109) u112 112),(R (R (R Z2397 u78 78) u109 109) u112 112)⟩,Z3495⟩,⟨⟨Z882,(R Z4821 u78 78),Z882,Z882⟩,⟨Z1808,(R Z5664 u109 109),Z1808,Z1808⟩,⟨Z2635,(R Z7079 u16 16),Z2635,Z2635⟩,Z3735⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4022 u78 78) u112 112),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1121,Z5128,Z1121,Z1121⟩,⟨Z2008,(R (R Z5834 u109 109) u120 120),Z2008,Z2008⟩,⟨Z2878,(R Z7441 u16 16),Z2878,Z2878⟩⟩,⟨⟨(R u68 Z373 68),Z4386,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1337 u122 122),(R Z5396 u109 109),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R Z2186 u122 122),(R Z6362 u30 30),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3245,(R Z7694 u30 30),Z3245,Z3245⟩⟩,⟨⟨(R u15 Z602 15),(R Z4719 u120 120),(R u15 Z602 15),(R u15 Z602 15)⟩,⟨(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64),Z5522,(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64)⟩,⟨Z2413,(R Z6791 u16 16),Z2413,Z2413⟩,Z3586⟩,⟨⟨Z917,(R (R Z4852 u78 78) u112 112),Z917,Z917⟩,⟨(R u68 Z1848 68),Z5697,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R Z2690 u60 60),(R Z7189 u16 16),(R Z2690 u60 60),(R Z2690 u60 60)⟩,Z3782⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4126,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u87 Z1169 87),(R Z5158 u112 112),(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨Z2027,Z5974,Z2027,Z2027⟩,⟨(R u121 Z2944 121),(R Z7459 u16 16),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4511,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u32 Z1400 32),(R Z5426 u91 91),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2222,Z6474,Z2222,Z2222⟩,⟨Z3341,(R Z7795 u64 64),Z3341,Z3341⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R Z4767 u78 78),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨Z1724,Z5550,Z1724,Z1724⟩,⟨(R (R Z2476 u16 16) u46 46),(R (R Z6936 u16 16) u30 30),(R (R Z2476 u16 16) u46 46),(R (R Z2476 u16 16) u46 46)⟩,Z3635⟩,⟨⟨(R u4 Z986 4),(R Z4871 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1900 117),(R Z5732 u112 112),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2731 53),(R Z7271 u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3883,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u117 Z1056 117),(R Z4896 u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1961,(R Z5768 u112 112),Z1961,Z1961⟩,⟨(R u53 Z2758 53),(R Z7387 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z250,Z4258,Z250,Z250⟩,⟨(R u57 Z1242 57),(R Z5317 u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2081 u112 112) u120 120),Z6162,(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨(R u124 (R (R Z3100 u122 122) u123 123) 124),(R (R Z7487 u16 16) u64 64),(R u124 (R (R Z3100 u122 122) u123 123) 124),(R u124 (R (R Z3100 u122 122) u123 123) 124)⟩⟩,⟨⟨(R Z492 u78 78),Z4618,(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R Z1496 u125 125),(R (R Z5466 u91 91) u112 112),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u124 Z2278 124),(R Z6658 u46 46),(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3452⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R (R Z4807 u78 78) u91 91),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨Z1779,(R Z5577 u120 120),Z1779,Z1779⟩,⟨Z2583,(R Z7067 u64 64),Z2583,Z2583⟩,Z3710⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4005 u78 78),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1105,(R Z5096 u91 91),Z1105,Z1105⟩,⟨Z1977,Z5806,Z1977,Z1977⟩,⟨(R u53 Z2809 53),(R (R Z7424 u16 16) u30 30),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4338 u91 91) u109 109),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1313 u30 30),(R Z5366 u112 112),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R Z2161 u46 46),(R (R Z6310 u16 16) u30 30),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3200,(R (R Z7651 u30 30) u64 64),Z3200,Z3200⟩⟩,⟨⟨(R u4 Z566 4),(R Z4671 u112 112),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u32 (R u15 Z1559 15) 32),(R (R (R Z5490 u91 91) u112 112) u120 120),(R u32 (R u15 Z1559 15) 32),(R u32 (R u15 Z1559 15) 32)⟩,⟨Z2401,(R Z6763 u64 64),Z2401,Z2401⟩,Z3505⟩,⟨⟨Z895,(R Z4838 u78 78),Z895,Z895⟩,⟨Z1816,Z5671,Z1816,Z1816⟩,⟨Z2649,(R Z7124 u46 46),Z2649,Z2649⟩,Z3741⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4030 u78 78),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1125,Z5132,Z1125,Z1125⟩,⟨Z2012,(R Z5846 u112 112),Z2012,Z2012⟩,⟨(R Z2885 u64 64),(R (R Z7445 u16 16) u30 30),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z384,(R Z4405 u120 120),Z384,Z384⟩,⟨Z1347,(R Z5402 u112 112),Z1347,Z1347⟩,⟨Z2194,Z6394,Z2194,Z2194⟩,⟨(R (R Z3258 u123 123) u125 125),(R Z7723 u46 46),(R (R Z3258 u123 123) u125 125),(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨(R u15 Z615 15),(R (R Z4753 u78 78) u91 91),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u1 Z1663 1),Z5527,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u15 Z2417 15),Z6831,(R u15 Z2417 15),(R u15 Z2417 15)⟩,Z3594⟩,⟨⟨(R Z940 u23 23),(R Z4857 u78 78),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u68 Z1857 68),(R Z5710 u112 112),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u124 Z2701 124),(R Z7193 u16 16),(R u124 Z2701 124),(R u124 Z2701 124)⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z192 1),Z4135,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨(R u87 Z1177 87),(R (R Z5165 u109 109) u112 112),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2032,Z5998,Z2032,Z2032⟩,⟨(R u57 Z2953 57),(R (R Z7464 u16 16) u46 46),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z450,(R Z4538 u120 120),Z450,Z450⟩,⟨(R u124 Z1436 124),(R Z5443 u91 91),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2230,(R Z6494 u30 30),Z2230,Z2230⟩,⟨Z3355,(R Z7822 u64 64),Z3355,Z3355⟩⟩,⟨⟨(R u15 Z719 15),(R Z4788 u78 78),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z1736,(R Z5555 u120 120),Z1736,Z1736⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),(R Z6940 u16 16),(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,Z3644⟩,⟨⟨(R u68 Z999 68),(R (R (R Z4876 u78 78) u109 109) u112 112),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1913 117),(R Z5739 u120 120),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2737 117),(R Z7291 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3977 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 (R u87 Z1064 87) 117),(R Z4903 u78 78),(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨Z1965,(R Z5773 u112 112),Z1965,Z1965⟩,⟨(R u53 Z2762 53),(R Z7402 u16 16),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z264,(R Z4282 u109 109),Z264,Z264⟩,⟨(R u57 Z1251 57),(R (R Z5323 u91 91) u120 120),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u57 Z2089 57),Z6206,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7511 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u15 Z512 15),(R (R Z4633 u109 109) u120 120),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1531,(R (R Z5473 u91 91) u109 109),Z1531,Z1531⟩,⟨(R Z2316 u46 46),Z6678,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3462⟩,⟨⟨(R u65 Z843 65),(R (R Z4812 u78 78) u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1789,(R Z5583 u120 120),Z1789,Z1789⟩,⟨(R Z2607 u122 122),(R Z7071 u16 16),(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3722⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4013 u78 78),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1113,Z5104,Z1113,Z1113⟩,⟨Z1986,(R (R (R Z5819 u109 109) u112 112) u120 120),Z1986,Z1986⟩,⟨(R u117 Z2843 117),(R (R Z7430 u16 16) u46 46),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4347 u91 91),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1319,(R Z5375 u112 112),Z1319,Z1319⟩,⟨Z2167,(R Z6326 u16 16),Z2167,Z2167⟩,⟨(R (R Z3207 u122 122) u125 125),Z7658,(R (R Z3207 u122 122) u125 125),(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨(R u68 Z581 68),Z4686,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1566,(R Z5497 u91 91),Z1566,Z1566⟩,⟨(R u15 Z2405 15),(R (R Z6783 u16 16) u30 30),(R u15 Z2405 15),(R u15 Z2405 15)⟩,Z3550⟩,⟨⟨Z903,(R (R Z4842 u78 78) u112 112),Z903,Z903⟩,⟨(R u4 Z1827 4),Z5678,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R Z2663 u123 123),(R Z7144 u64 64),(R Z2663 u123 123),(R Z2663 u123 123)⟩,Z3760⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4035 u78 78) u120 120),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u87 Z1157 87),Z5142,(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨Z2018,Z5856,Z2018,Z2018⟩,⟨(R u57 Z2920 57),(R (R Z7450 u16 16) u30 30),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4418,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1359,(R Z5414 u120 120),Z1359,Z1359⟩,⟨Z2207,(R Z6434 u46 46),Z2207,Z2207⟩,⟨(R u124 Z3291 124),(R Z7733 u30 30),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),(R Z4758 u78 78),(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨(R u65 Z1694 65),(R Z5535 u112 112),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2444,Z6911,Z2444,Z2444⟩,Z3614⟩,⟨⟨(R Z967 u91 91),(R (R Z4861 u78 78) u112 112),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u68 Z1863 68),Z5719,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2721 53),(R (R Z7198 u16 16) u46 46),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3809⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z4158 u109 109),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1182,(R Z5171 u109 109),Z1182,Z1182⟩,⟨Z2041,(R Z6014 u46 46),Z2041,Z2041⟩,⟨(R u57 Z3010 57),(R (R Z7470 u16 16) u46 46),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z459,(R Z4574 u120 120),Z459,Z459⟩,⟨(R Z1470 u30 30),(R (R Z5447 u91 91) u112 112),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2239 u123 123),(R Z6538 u30 30),(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨Z3373,(R (R Z7839 u46 46) u64 64),Z3373,Z3373⟩⟩,⟨⟨(R u15 Z723 15),(R (R Z4792 u78 78) u112 112),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨Z1746,(R Z5561 u109 109),Z1746,Z1746⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R Z6945 u16 16) u64 64),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3671⟩,⟨⟨(R u68 Z1008 68),(R (R Z4881 u78 78) u109 109),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1937,(R Z5749 u120 120),Z1937,Z1937⟩,⟨(R u117 Z2742 117),(R (R Z7297 u16 16) u30 30),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3866⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33535 ok33535)
