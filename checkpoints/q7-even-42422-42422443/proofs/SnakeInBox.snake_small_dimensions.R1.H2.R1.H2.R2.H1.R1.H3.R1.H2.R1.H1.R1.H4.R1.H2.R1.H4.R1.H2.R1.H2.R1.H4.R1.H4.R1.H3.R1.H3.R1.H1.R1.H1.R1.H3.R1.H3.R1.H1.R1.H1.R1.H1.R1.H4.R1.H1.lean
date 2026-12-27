import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s28383 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 102263507779642) (lf 90119) (lf 90119)) (node (lf 7046897705) (lf 102261024309294) (lf 7046897705) (lf 7046897705)) (node (lf 62128917192777) (lf 9371981942711529554020) (lf 62128917192777) (lf 62128917192777)) (node (lf 1153060609606910172) (lf 8191291198819703324692) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1812045835) (lf 126450682675228) (lf 1812045835) (lf 1812045835)) (node (lf 97318323159184) (lf 9298086853637220974644) (lf 97318323159184) (lf 97318323159184)) (node (lf 1777753) (lf 1022418281489170468) (lf 1777753) (lf 1777753)) (node (lf 3326245) (lf 936838893184614436) (lf 3326245) (lf 3326245))) (node (node (lf 83417800140907063963435012) (lf 1135023662652096540) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 434205) (lf 963872580610654266) (lf 434205) (lf 434205)) (node (lf 57731273252903) (lf 140753059471464) (lf 57731273252903) (lf 57731273252903)) (node (lf 3490145) (lf 7674638259462424887334) (lf 3490145) (lf 3490145))) (node (node (lf 12819062927) (lf 8486340038001930223660) (lf 12819062927) (lf 12819062927)) (node (lf 5436416071) (lf 138546787385420) (lf 5436416071) (lf 5436416071)) (node (lf 8523735143) (lf 936836692953399310) (lf 8523735143) (lf 8523735143)) (node (lf 7516422149) (lf 8560226103384309628990) (lf 7516422149) (lf 7516422149)))) (node (node (node (lf 1597575) (lf 1135023663256404052) (lf 1597575) (lf 1597575)) (node (lf 11611234467) (lf 1144027563506122798) (lf 11611234467) (lf 11611234467)) (node (lf 14295916691) (lf 1022424876948422668) (lf 14295916691) (lf 14295916691)) (node (lf 9445881521099197104318) (lf 990883187553255446) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 81000834017453136398098436) (lf 1144013269854748700) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 3825639445) (lf 1135006070466150452) (lf 3825639445) (lf 3825639445)) (node (lf 12765696388194831515674) (lf 1022421580829409328) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3522871) (lf 120958091526192) (lf 3522871) (lf 3522871))) (node (node (lf 10256777044238889312262) (lf 7516979228) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 34638576148527) (lf 954865383100809274) (lf 34638576148527) (lf 34638576148527)) (node (lf 62129454227529) (lf 990876589812301836) (lf 62129454227529) (lf 62129454227529)) (node (lf 3408241) (lf 1153040263003439142) (lf 3408241) (lf 3408241))) (node (node (lf 11476967587) (lf 9298086849239174463532) (lf 11476967587) (lf 11476967587)) (node (lf 14564335817) (lf 1144027563506221134) (lf 14564335817) (lf 14564335817)) (node (lf 13577312605488242360368) (lf 7305766415188206534670) (lf 13577312605488242360368) (lf 13577312605488242360368)) (node (lf 94566926385196) (lf 8191327255104513048646) (lf 94566926385196) (lf 94566926385196)))) (node (node (node (lf 122887) (lf 1135033558861054054) (lf 122887) (lf 122887)) (node (lf 95119232770189) (lf 138546787385390) (lf 95119232770189) (lf 95119232770189)) (node (lf 121510599237781) (lf 1022418280415428628) (lf 121510599237781) (lf 121510599237781)) (node (lf 3260681) (lf 140752253534230) (lf 3260681) (lf 3260681))) (node (node (lf 1187857) (lf 963872580610506780) (lf 1187857) (lf 1187857)) (node (lf 31339772698647) (lf 1144016568389681206) (lf 31339772698647) (lf 31339772698647)) (node (lf 69825364451415) (lf 1022431477373730878) (lf 69825364451415) (lf 69825364451415)) (node (lf 3342663) (lf 140750240350270) (lf 3342663) (lf 3342663))) (node (node (lf 12416393365) (lf 963864884029014060) (lf 12416393365) (lf 12416393365)) (node (lf 14161600707) (lf 1035930175722487866) (lf 14161600707) (lf 14161600707)) (node (lf 1958125) (lf 990888684440387596) (lf 1958125) (lf 1958125)) (node (lf 3416479) (lf 1153029268558086192) (lf 3416479) (lf 3416479))) (node (node (lf 99517413531813) (lf 1026915279752134700) (lf 99517413531813) (lf 99517413531813)) (node (lf 12249124497688531386380) (lf 117655261102166) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 137454121795762) (lf 7674539170375017906196) (lf 137454121795762) (lf 137454121795762)) (lf 125353251864622))) (node (node (node (lf 1253511) (lf 94564442800156) (lf 1253511) (lf 1253511)) (node (lf 91276186993368266130636814) (lf 837768493180338228) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 103367511432038939215151126) (lf 124805576917028) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3227925) (lf 1153018271965249562) (lf 3227925) (lf 3227925))) (node (node (lf 14027202705) (lf 139646433067036) (lf 14027202705) (lf 14027202705)) (node (lf 102816351084699) (lf 138546787336246) (lf 102816351084699) (lf 102816351084699)) (node (lf 1892579) (lf 140752723689542) (lf 1892579) (lf 1892579)) (node (lf 3490135) (lf 127558114082920) (lf 3490135) (lf 3490135))) (node (node (lf 1946378253) (lf 810742498443296812) (lf 1946378253) (lf 1946378253)) (node (lf 98530627489893313900199942) (lf 1026933971449659468) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8389533805) (lf 1153043559793541132) (lf 8389533805) (lf 8389533805)) (node (lf 9060073500) (lf 990896383974686776) (lf 9060073500) (lf 9060073500))) (node (node (lf 127004935774371) (lf 98963563118638) (lf 127004935774371) (lf 127004935774371)) (node (lf 113813078204559) (lf 1135032458745249882) (lf 113813078204559) (lf 113813078204559)) (node (lf 15638143161) (lf 6789194534027151147028) (lf 15638143161) (lf 15638143161)) (lf 117656804573238)))) (node (node (node (node (lf 155659) (lf 125353251864652) (lf 155659) (lf 155659)) (node (lf 15637749927) (lf 1135009369000722478) (lf 15637749927) (lf 15637749927)) (node (lf 114912791167120) (lf 1144040757645934694) (lf 114912791167120) (lf 114912791167120)) (node (lf 2089087) (lf 1153049057888632852) (lf 2089087) (lf 2089087))) (node (node (lf 10403029131) (lf 98959670804508) (lf 10403029131) (lf 10403029131)) (node (lf 3959873587) (lf 9298113875234985246772) (lf 3959873587) (lf 3959873587)) (node (lf 103971162662587912732344344) (lf 1022439172210409508) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3260711) (lf 140748495519780) (lf 3260711) (lf 3260711))) (node (node (lf 117110136283283) (lf 1035945568885194780) (lf 117110136283283) (lf 117110136283283)) (node (lf 1024029) (lf 102262098198586) (lf 1024029) (lf 1024029)) (node (lf 131407277777095) (lf 7010402336126691033100) (lf 131407277777095) (lf 131407277777095)) (node (lf 3457381) (lf 7674674288259443916838) (lf 3457381) (lf 3457381))) (node (node (lf 14966841495) (lf 927836086473424940) (lf 14966841495) (lf 14966841495)) (node (lf 5973286981) (lf 1135033558256894028) (lf 5973286981) (lf 5973286981)) (node (lf 8523735087) (lf 1044923084010487822) (lf 8523735087) (lf 8523735087)) (node (lf 139646903238684) (lf 8560289153779092930622) (lf 139646903238684) (lf 139646903238684)))) (node (node (node (lf 1335443) (lf 1035945570965700694) (lf 1335443) (lf 1335443)) (node (lf 12550758539) (lf 117654187327534) (lf 12550758539) (lf 12550758539)) (node (lf 1744981) (lf 124809334849548) (lf 1744981) (lf 1744981)) (node (lf 3162371) (lf 990888685111476246) (lf 3162371) (lf 3162371))) (node (node (lf 94567463469188) (lf 116553870131228) (lf 94567463469188) (lf 94567463469188)) (node (lf 93091568007182266614972436) (lf 9298194940028278063156) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 16913244372) (lf 1022431476434206768) (lf 16913244372) (lf 16913244372)) (node (lf 3391803) (lf 855785095008075832) (lf 3391803) (lf 3391803))) (node (node (lf 963853893275631750) (lf 1135032458745249820) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 17114325179) (lf 963872581281824826) (lf 17114325179) (lf 17114325179)) (node (lf 15638241449) (lf 936836692819181580) (lf 15638241449) (lf 15638241449)) (node (lf 3506545) (lf 7674674293757002055728) (lf 3506545) (lf 3506545))) (node (node (lf 12013887651) (lf 8486457131592242069548) (lf 12013887651) (lf 12013887651)) (node (lf 5302231115) (lf 1144027563506270286) (lf 5302231115) (lf 5302231115)) (node (lf 958547) (lf 1153025967741452302) (lf 958547) (lf 958547)) (node (lf 1144008872278605868) (lf 8191327260602071187536) (lf 1144008872278605868) (lf 1144008872278605868)))) (node (node (node (lf 1171591) (lf 139647037456496) (lf 1171591) (lf 1171591)) (node (lf 130303739076749) (lf 126451354222638) (lf 130303739076749) (lf 130303739076749)) (node (lf 990910679573217428) (lf 124805308399638) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 3195149) (lf 972865490777735194) (lf 3195149) (lf 3195149))) (node (node (lf 3288473613) (lf 1035930175722176540) (lf 3288473613) (lf 3288473613)) (node (lf 93696104730988573316399126) (lf 138546787221558) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14967038159) (lf 1022425980218163268) (lf 14967038159) (lf 14967038159)) (node (lf 3490125) (lf 1044942876427747396) (lf 3490125) (lf 3490125))) (node (node (lf 14564139161) (lf 94565516558380) (lf 14564139161) (lf 14564139161)) (node (lf 97926090784102505085681668) (lf 8486529196882861523002) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1958115) (lf 7674674273965792755724) (lf 1958115) (lf 1958115)) (node (lf 3539325) (lf 7969930285327948841008) (lf 3539325) (lf 3539325))) (node (node (lf 8412490009117514285188) (lf 1026915280557473836) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 52232238784583) (lf 117655261151318) (lf 52232238784583) (lf 52232238784583)) (node (lf 7852564565) (lf 828750302298963988) (lf 7852564565) (lf 7852564565)) (lf 139646903238702))) (node (node (node (lf 1253509) (lf 1135001672419213340) (lf 1253509) (lf 1253509)) (node (lf 1450033) (lf 9297996781644673400884) (lf 1450033) (lf 1450033)) (node (lf 119311441748167) (lf 124807321747518) (lf 119311441748167) (lf 119311441748167)) (node (lf 3211543) (lf 990896381961420826) (lf 3211543) (lf 3211543))) (node (node (lf 1812127763) (lf 113256140750876) (lf 1812127763) (lf 1812127763)) (node (lf 1126002723126591642) (lf 138546787385398) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 64328477483045) (lf 1022439175163199568) (lf 64328477483045) (lf 64328477483045)) (node (lf 3293529) (lf 140753058922600) (lf 3293529) (lf 3293529))) (node (node (lf 10805797007) (lf 954857684640120876) (lf 10805797007) (lf 10805797007)) (node (lf 127007486189767) (lf 117653784674380) (lf 127007486189767) (lf 127007486189767)) (node (lf 7315693645) (lf 7010429358823966933006) (lf 7315693645) (lf 7315693645)) (node (lf 98965106622492) (lf 8191291218610912624696) (lf 98965106622492) (lf 98965106622492))) (node (node (lf 126455112851590) (lf 113254932594734) (lf 126455112851590) (lf 126455112851590)) (node (lf 131406606491791) (lf 138546787516506) (lf 131406606491791) (lf 131406606491791)) (node (lf 15571026104) (lf 8191147083631627206676) (lf 15571026104) (lf 15571026104)) (lf 9060614198)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1026933973798649934) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12416589993) (lf 6443073582) (lf 12416589993) (lf 12416589993)) (node (lf 1728595) (lf 1022395190134030348) (lf 1728595) (lf 1728595)) (node (lf 14093884496544365527102) (lf 936836693490270230) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 11476885643) (lf 954862082686615580) (lf 11476885643) (lf 11476885643)) (node (lf 12148170915) (lf 963869283820683316) (lf 12148170915) (lf 12148170915)) (node (lf 14564384969) (lf 1022424878693253158) (lf 14564384969) (lf 14564384969)) (node (lf 3408175) (lf 120957420437542) (lf 3408175) (lf 3408175))) (node (node (lf 7822230218758660702340) (lf 6443188252) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 8388976669) (lf 927843784262795322) (lf 8388976669) (lf 8388976669)) (node (lf 1071984270166999206) (lf 7010429357724455305228) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3424615) (lf 990896382766727206) (lf 3424615) (lf 3424615))) (node (node (lf 999903581619568790) (lf 94564443062316) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 7047159881) (lf 963883576398102606) (lf 7047159881) (lf 7047159881)) (node (lf 17114718415) (lf 1153012773601722382) (lf 17114718415) (lf 17114718415)) (node (lf 810742499852582956) (lf 7969930296323065118788) (lf 810742499852582956) (lf 810742499852582956)))) (node (node (node (lf 106501) (lf 8926265434) (lf 106501) (lf 106501)) (node (lf 3020251173) (lf 6443188270) (lf 3020251173) (lf 3020251173)) (node (lf 12544308434414017740820) (lf 1022408384407977998) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3416479) (lf 7674701301061115166742) (lf 3416479) (lf 3416479))) (node (node (lf 9961448974183116652550) (lf 125351036895260) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 101716973625493) (lf 9372080995515052818484) (lf 101716973625493) (lf 101716973625493)) (node (lf 1826911) (lf 1044959919931719728) (lf 1826911) (lf 1826911)) (node (lf 3522881) (lf 999900283084193848) (lf 3522881) (lf 3522881))) (node (node (lf 3825410069) (lf 1144040757645852700) (lf 3825410069) (lf 3825410069)) (node (lf 4228325425) (lf 9298122885732774887482) (lf 4228325425) (lf 4228325425)) (node (lf 892971) (lf 1044923083876270092) (lf 892971) (lf 892971)) (node (lf 3424627) (lf 7231979457584931782704) (lf 3424627) (lf 3424627))) (node (node (lf 88253503491431971867082756) (lf 963864884700430380) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 6107521035) (lf 1144027563506401358) (lf 6107521035) (lf 6107521035)) (node (lf 679987) (lf 1153035863346249742) (lf 679987) (lf 679987)) (node (lf 102263507337262) (lf 140752254009424) (lf 102263507337262) (lf 102263507337262)))) (node (node (node (lf 139271) (lf 810742494416699420) (lf 139271) (lf 139271)) (node (lf 1062946280693907596) (lf 1144052852273938478) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1761367) (lf 1022431474689376278) (lf 1761367) (lf 1761367)) (node (lf 3326221) (lf 140748227035162) (lf 3326221) (lf 3326221))) (node (node (lf 10805715087) (lf 113254932774940) (lf 10805715087) (lf 10805715087)) (node (lf 11511025036863824265240) (lf 1135023662652096566) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 53332690018385) (lf 1022439174357893188) (lf 53332690018385) (lf 53332690018385)) (node (lf 3457359) (lf 120960239009872) (lf 3457359) (lf 3457359))) (node (node (lf 50031738724379) (lf 810742496027377708) (lf 50031738724379) (lf 50031738724379)) (node (lf 954873085387358340) (lf 1035930176393625658) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1859787) (lf 8191210129628363997196) (lf 1859787) (lf 1859787)) (node (lf 3441023) (lf 1153035865627951152) (lf 3441023) (lf 3441023))) (node (node (lf 1368103) (lf 9371981911925203976236) (lf 1368103) (lf 1368103)) (node (lf 52232104501263) (lf 9371972927815693402198) (lf 52232104501263) (lf 52232104501263)) (node (lf 8523800663) (lf 120957017686036) (lf 8523800663) (lf 8523800663)) (lf 98964972601396))) (node (node (node (lf 1384593) (lf 102258474074140) (lf 1384593) (lf 1384593)) (node (lf 7583703085) (lf 98962086920244) (lf 7583703085) (lf 7583703085)) (node (lf 119311441649815) (lf 124809066578008) (lf 119311441649815) (lf 119311441649815)) (node (lf 3326231) (lf 990906277566218266) (lf 3326231) (lf 3326231))) (node (node (lf 14161191059) (lf 1135020364117164060) (lf 14161191059) (lf 14161191059)) (node (lf 483357) (lf 126451354222646) (lf 483357) (lf 483357)) (node (lf 107598382910851810972958756) (lf 124809335472216) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3440987) (lf 8191147092427720228900) (lf 3440987) (lf 3440987))) (node (node (lf 12819112087) (lf 1144008871808253996) (lf 12819112087) (lf 12819112087)) (node (lf 127008023109831) (lf 117655261069388) (lf 127008023109831) (lf 127008023109831)) (node (lf 15906676909) (lf 8191029986742780477454) (lf 15906676909) (lf 15906676909)) (node (lf 9060319260) (lf 1153043562746331192) (lf 9060319260) (lf 9060319260))) (node (node (lf 3288670247) (lf 7516635182) (lf 3288670247) (lf 3288670247)) (node (lf 8781650092566125297806) (lf 1144039658134208608) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1007707) (lf 990893083023835156) (lf 1007707) (lf 1007707)) (lf 102263641702458)))) (node (node (node (node (lf 1597573) (lf 1135020364721520718) (lf 1597573) (lf 1597573)) (node (lf 3154485291) (lf 113255738097710) (lf 3154485291) (lf 3154485291)) (node (lf 6107586627) (lf 124805308317708) (lf 6107586627) (lf 6107586627)) (node (lf 141304358756543) (lf 1044923084547358742) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 42334217805837) (lf 1026919677798285340) (lf 42334217805837) (lf 42334217805837)) (node (lf 837768498751226002) (lf 98963563429940) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 977398781112287384) (lf 1022439172344627238) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3309873) (lf 855780696961564720) (lf 3309873) (lf 3309873))) (node (node (lf 47832447000599) (lf 138546787336220) (lf 47832447000599) (lf 47832447000599)) (node (lf 8523341883) (lf 9371873833230728282170) (lf 8523341883) (lf 8523341883)) (node (lf 62129454243941) (lf 720660612170072076) (lf 62129454243941) (lf 62129454243941)) (node (lf 3391851) (lf 1153030367398641702) (lf 3391851) (lf 3391851))) (node (node (lf 10805772432) (lf 1144008871808434220) (lf 10805772432) (lf 10805772432)) (node (lf 15638012103) (lf 9298122896727891165262) (lf 15638012103) (lf 15638012103)) (node (lf 13577312605488510992464) (lf 1153018271159943182) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 927836090298646572) (lf 140752253911108) (lf 927836090298646572) (lf 927836090298646572)))) (node (node (node (lf 1155205) (lf 138547391594592) (lf 1155205) (lf 1155205)) (node (lf 3288702989) (lf 139646433181742) (lf 3288702989) (lf 3288702989)) (node (lf 121510330785989) (lf 1022439170734014478) (lf 121510330785989) (lf 121510330785989)) (node (lf 3383707) (lf 8191246163922941165590) (lf 3383707) (lf 3383707))) (node (node (lf 9961593105863866925062) (lf 139646432886812) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 99517749035156) (lf 102261024309302) (lf 99517749035156) (lf 99517749035156)) (node (lf 53332690001999) (lf 1022439173552586808) (lf 53332690001999) (lf 53332690001999)) (node (lf 3342661) (lf 936853186835775550) (lf 3342661) (lf 3342661))) (node (node (lf 10805780631) (lf 810742494416715820) (lf 10805780631) (lf 10805780631)) (node (lf 13356277955) (lf 102262098313274) (lf 13356277955) (lf 13356277955)) (node (lf 909355) (lf 6789194529629104635916) (lf 909355) (lf 909355)) (node (lf 3187075) (lf 8191210149419573297200) (lf 3187075) (lf 3187075))) (node (node (lf 99517145063587) (lf 94564443177004) (lf 99517145063587) (lf 99517145063587)) (node (lf 44535388921869) (lf 9298194957620464107604) (lf 44535388921869) (lf 44535388921869)) (node (lf 2056371) (lf 720658413683654676) (lf 2056371) (lf 2056371)) (node (lf 117656670355502) (lf 140752388325470) (lf 117656670355502) (lf 117656670355502)))) (node (node (node (lf 598041) (lf 927836086473162780) (lf 598041) (lf 598041)) (node (lf 34637904994343) (lf 1144013269854765108) (lf 34637904994343) (lf 34637904994343)) (node (lf 65426915254343) (lf 124805308432410) (lf 65426915254343) (lf 65426915254343)) (node (lf 3260687) (lf 7010555466210603302938) (lf 3260687) (lf 3260687))) (node (node (lf 11879456909) (lf 125351037075484) (lf 11879456909) (lf 11879456909)) (node (lf 1531963) (lf 117655261069366) (lf 1531963) (lf 1531963)) (node (lf 1859683) (lf 1022435875957178438) (lf 1859683) (lf 1859683)) (node (lf 3424597) (lf 120960775880792) (lf 3424597) (lf 3424597))) (node (node (lf 12550627467) (lf 810742496966901804) (lf 12550627467) (lf 12550627467)) (node (lf 1026937276696404100) (lf 1144016568390123578) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1663147) (lf 8191291194421656813580) (lf 1663147) (lf 1663147)) (node (lf 94560953008133) (lf 140752253747248) (lf 94560953008133) (lf 94560953008133))) (node (node (lf 88858040197222780681601030) (lf 927840484519739438) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 122609573945543) (lf 126450683084890) (lf 122609573945543) (lf 122609573945543)) (node (lf 7986667575) (lf 6493992585651732906004) (lf 7986667575) (lf 7986667575)) (lf 1135006071070359604))) (node (node (node (lf 1646761) (lf 117653515911196) (lf 1646761) (lf 1646761)) (node (lf 11879678120) (lf 1135006070465986612) (lf 11879678120) (lf 11879678120)) (node (lf 999917878962176150) (lf 17181728928) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3195173) (lf 140752253567002) (lf 3195173) (lf 3195173))) (node (node (lf 12013756563) (lf 116554675683356) (lf 12013756563) (lf 12013756563)) (node (lf 3959791645) (lf 139646433361974) (lf 3959791645) (lf 3959791645)) (node (lf 1062977070778040484) (lf 127558584336488) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3318163) (lf 7674701308757696561188) (lf 3318163) (lf 3318163))) (node (node (lf 14966841505) (lf 7896044227642150830124) (lf 14966841505) (lf 14966841505)) (node (lf 8486466157489772093574) (lf 126450683035724) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 7584211047) (lf 990876589946519566) (lf 7584211047) (lf 7584211047)) (node (lf 9060433948) (lf 1153030369009254462) (lf 9060433948) (lf 9060433948))) (node (node (lf 3825541157) (lf 927843783054671918) (lf 3825541157) (lf 3825541157)) (node (lf 53331750412365) (lf 138546787516512) (lf 53331750412365) (lf 53331750412365)) (node (lf 2056379) (lf 8191210134026410508308) (lf 2056379) (lf 2056379)) (lf 963872583899070522))))) (node (node (node (node (node (lf 155655) (lf 102263641997370) (lf 155655) (lf 155655)) (node (lf 11342766245) (lf 1026922976333217838) (lf 11342766245) (lf 11342766245)) (node (lf 62128917192721) (lf 1135032458745348196) (lf 62128917192721) (lf 62128917192721)) (node (lf 140754468946156) (lf 1153035863748902932) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 1812062219) (lf 7516569628) (lf 1812062219) (lf 1812062219)) (node (lf 1466419) (lf 9371873829932193398836) (lf 1466419) (lf 1466419)) (node (lf 53332287348821) (lf 1022424878559035428) (lf 53332287348821) (lf 53332287348821)) (node (lf 3162407) (lf 120957286219812) (lf 3162407) (lf 3162407))) (node (node (lf 83418980732527781374738436) (lf 1144030862041055260) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1024053) (lf 102260621803578) (lf 1024053) (lf 1024053)) (node (lf 108203214782563847118798918) (lf 720654015100207116) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3514795) (lf 990888686185218086) (lf 3514795) (lf 3514795))) (node (node (lf 14966546575) (lf 837764096207568940) (lf 14966546575) (lf 14966546575)) (node (lf 5973286983) (lf 139646433230924) (lf 5973286983) (lf 5973286983)) (node (lf 7449927759) (lf 972865489972428814) (lf 7449927759) (lf 7449927759)) (node (lf 7516422151) (lf 8191327250706466537534) (lf 7516422151) (lf 7516422151)))) (node (node (node (lf 1204363) (lf 117656670388310) (lf 1204363) (lf 1204363)) (node (lf 12550774955) (lf 116555749425198) (lf 12550774955) (lf 12550774955)) (node (lf 14430134467) (lf 1022425976460066828) (lf 14430134467) (lf 14430134467)) (node (lf 1148555359906676926) (lf 1153012774138593302) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 95117487743115) (lf 102258474139676) (lf 95117487743115) (lf 95117487743115)) (node (lf 31339638464533) (lf 1144013269855109172) (lf 31339638464533) (lf 31339638464533)) (node (lf 104576584825607806998102042) (lf 1022424879364341808) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3178809) (lf 999895885037682736) (lf 3178809) (lf 3178809))) (node (node (lf 118207768879251) (lf 138546787385372) (lf 118207768879251) (lf 118207768879251)) (node (lf 69823216705591) (lf 9298113878533520130106) (lf 69823216705591) (lf 69823216705591)) (node (lf 15638257893) (lf 738678309214519308) (lf 15638257893) (lf 15638257893)) (node (lf 3441009) (lf 140752253665318) (lf 3441009) (lf 3441009))) (node (node (lf 12013838499) (lf 7896161321232462676012) (lf 12013838499) (lf 12013838499)) (node (lf 15638077641) (lf 1026933971449806926) (lf 15638077641) (lf 15638077641)) (node (lf 13577312604388730732592) (lf 7674701296663068655630) (lf 13577312604388730732592) (lf 13577312604388730732592)) (node (lf 94565516541959) (lf 140752253927494) (lf 94565516541959) (lf 94565516541959)))) (node (node (node (lf 188423) (lf 1144040758115811430) (lf 188423) (lf 188423)) (node (lf 97318390243469) (lf 139646433230894) (lf 97318390243469) (lf 97318390243469)) (node (lf 119311307415701) (lf 1022424877485293588) (lf 119311307415701) (lf 119311307415701)) (node (lf 3293449) (lf 792721505682587674) (lf 3293449) (lf 3293449))) (node (node (lf 1140973581) (lf 102260621656092) (lf 1140973581) (lf 1140973581)) (node (lf 34638307581975) (lf 113254932774966) (lf 34638307581975) (lf 34638307581975)) (node (lf 69825364451407) (lf 124809335259198) (lf 69825364451407) (lf 69825364451407)) (node (lf 3375437) (lf 936856485370658884) (lf 3375437) (lf 3375437))) (node (node (lf 14563877013) (lf 94564040163372) (lf 14563877013) (lf 14563877013)) (node (lf 8338874188302428700867) (lf 102262098362426) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1941731) (lf 8191147079233580695564) (lf 1941731) (lf 1941731)) (node (lf 3441021) (lf 7674737344151785357360) (lf 3441021) (lf 3441021))) (node (node (lf 125905692598437) (lf 94565516967980) (lf 125905692598437) (lf 125905692598437)) (node (lf 12249124496039062568972) (lf 1144031961552732246) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 8389566565) (lf 990876590349172756) (lf 8389566565) (lf 8389566565)) (lf 8926396462))) (node (node (node (lf 1384583) (lf 1026915279751708700) (lf 1384583) (lf 1384583)) (node (lf 91277957943850287122169894) (lf 8412553066105004310580) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 103367511432038939215052822) (lf 124805711134758) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3277077) (lf 7010591495007622332442) (lf 3277077) (lf 3277077))) (node (node (lf 1204243) (lf 954876376337989660) (lf 1204243) (lf 1204243)) (node (lf 1126004372998078634) (lf 139646433181750) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1859779) (lf 1022435876628267088) (lf 1859779) (lf 1859779)) (node (lf 3178841) (lf 17181671584) (lf 3178841) (lf 3178841))) (node (node (lf 1946329101) (lf 9297969755648862617644) (lf 1946329101) (lf 1946329101)) (node (lf 98531217785703672605851654) (lf 1144027563506122828) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7584194637) (lf 1153049057351761932) (lf 7584194637) (lf 7584194637)) (node (lf 98959536390149) (lf 7674737348549831868472) (lf 98959536390149) (lf 98959536390149))) (node (node (lf 92370185240710) (lf 1135006070465789998) (lf 92370185240710) (lf 92370185240710)) (node (lf 122609439694991) (lf 1144039658134208602) (lf 122609439694991) (lf 122609439694991)) (node (lf 17181769944) (lf 7010555462912068419604) (lf 17181769944) (lf 17181769944)) (lf 8926265398)))) (node (node (node (node (lf 286731) (lf 963883579015348302) (lf 286731) (lf 286731)) (node (lf 11879653541) (lf 1144016568389681198) (lf 11879653541) (lf 11879653541)) (node (lf 14027440272) (lf 9372081023002843512934) (lf 14027440272) (lf 14027440272)) (node (lf 14093884496544902529118) (lf 792721505414152214) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 11476770955) (lf 837768490630152220) (lf 11476770955) (lf 11476770955)) (node (lf 3691405347) (lf 9371900851529957670964) (lf 3691405347) (lf 3691405347)) (node (lf 12691760790363645214744) (lf 1044959919126413348) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3309863) (lf 792724804620124198) (lf 3309863) (lf 3309863))) (node (node (lf 117110136316053) (lf 117655261069340) (lf 117110136316053) (lf 117110136316053)) (node (lf 3557138461) (lf 1135009369000869946) (lf 3557138461) (lf 3557138461)) (node (lf 128108608413863) (lf 990869992742436876) (lf 128108608413863) (lf 128108608413863)) (node (lf 3506533) (lf 990893084231794726) (lf 3506533) (lf 3506533))) (node (node (lf 14966841487) (lf 954857684640301100) (lf 14966841487) (lf 14966841487)) (node (lf 7047028805) (lf 138546787516492) (lf 7047028805) (lf 7047028805)) (node (lf 7449731119) (lf 140748226936846) (lf 7449731119) (lf 7449731119)) (node (lf 139647037456412) (lf 1153043563148984382) (lf 139647037456412) (lf 139647037456412)))) (node (node (node (lf 1597587) (lf 1035945571099918422) (lf 1597587) (lf 1597587)) (node (lf 837764100167843978) (lf 117655261069358) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 48933972254741) (lf 1022439170599796748) (lf 48933972254741) (lf 48933972254741)) (node (lf 3195139) (lf 1153018271696814102) (lf 3195139) (lf 3195139))) (node (node (lf 94567664820356) (lf 117653515976732) (lf 94567664820356) (lf 94567664820356)) (node (lf 101716973740197) (lf 9371981916323250487348) (lf 101716973740197) (lf 101716973740197)) (node (lf 2064605) (lf 1022435874480783408) (lf 2064605) (lf 2064605)) (node (lf 3522875) (lf 936849888300892216) (lf 3522875) (lf 3522875))) (node (node (lf 1677910037) (lf 1144039658134208540) (lf 1677910037) (lf 1677910037)) (node (lf 17047216314) (lf 8412679170193105797178) (lf 17047216314) (lf 17047216314)) (node (lf 1049465172316979368) (lf 972865489838211084) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3539313) (lf 8191183127821809025072) (lf 3539313) (lf 3539313))) (node (node (lf 8338730055520019054755) (lf 954857686519414828) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 6107537483) (lf 9298185947122674466894) (lf 6107537483) (lf 6107537483)) (node (lf 974947) (lf 1153030365788028942) (lf 974947) (lf 974947)) (node (lf 98964972404782) (lf 8560262142076933308496) (lf 98964972404782) (lf 98964972404782)))) (node (node (node (lf 1237127) (lf 1144052852743716988) (lf 1237127) (lf 1237127)) (node (lf 792728653582860428) (lf 1135033558256893998) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 972894631594852500) (lf 1022413882503069718) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3244301) (lf 120957017735194) (lf 3244301) (lf 3244301))) (node (node (lf 5435957261) (lf 102262098051100) (lf 5435957261) (lf 5435957261)) (node (lf 1515577) (lf 1026933971449659446) (lf 1515577) (lf 1515577)) (node (lf 17114587351) (lf 1022431477776384068) (lf 17114587351) (lf 17114587351)) (node (lf 3359055) (lf 936857584882286662) (lf 3359055) (lf 3359055))) (node (node (lf 1269787) (lf 1135001672419229740) (lf 1269787) (lf 1269787)) (node (lf 97926681079912863791333380) (lf 1026922977138868282) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 2056431) (lf 990893082486964236) (lf 2056431) (lf 2056431)) (node (lf 3359103) (lf 990906279042613296) (lf 3359103) (lf 3359103))) (node (node (lf 8412526037914533249156) (lf 9298185928430976794668) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 44535523106831) (lf 1135024762163822678) (lf 44535523106831) (lf 44535523106831)) (node (lf 7852564533) (lf 855771900063236116) (lf 7852564533) (lf 7852564533)) (lf 139647037456430))) (node (node (node (lf 1384581) (lf 1144008871808172060) (lf 1384581) (lf 1384581)) (node (lf 3288719405) (lf 9371783757939645825076) (lf 3288719405) (lf 3288719405)) (node (lf 119311441748119) (lf 124807724400708) (lf 119311441748119) (lf 119311441748119)) (node (lf 3227927) (lf 8191210137324945391642) (lf 3227927) (lf 3227927))) (node (node (lf 10134659219) (lf 1026933971449659420) (lf 10134659219) (lf 10134659219)) (node (lf 9224227823600260169882) (lf 139646433230902) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 57731139018789) (lf 1044959922079203408) (lf 57731139018789) (lf 57731139018789)) (node (lf 3342681) (lf 7674593222366639472676) (lf 3342681) (lf 3342681))) (node (node (lf 12819112091) (lf 94564040228908) (lf 12819112091) (lf 12819112091)) (node (lf 118211393151171) (lf 117654187327564) (lf 118211393151171) (lf 118211393151171)) (node (lf 8389501005) (lf 7674512145478718750734) (lf 8389501005) (lf 8389501005)) (node (lf 8925921308) (lf 999920075904106552) (lf 8925921308) (lf 8925921308))) (node (node (lf 126455045701766) (lf 116553870131246) (lf 126455045701766) (lf 126455045701766)) (node (lf 8781650092566125297862) (lf 139646433362010) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140753059381432) (lf 1153018271562596372) (lf 140753059381432) (lf 140753059381432)) (lf 138547391594550)))) (node (node (node (node (lf 1138821) (lf 1035941173053407310) (lf 1138821) (lf 1138821)) (node (lf 15637815465) (lf 7516815406) (lf 15637815465) (lf 15637815465)) (node (lf 5839167571) (lf 1022398488668962828) (lf 5839167571) (lf 5839167571)) (node (lf 115457101795695841518534718) (lf 972865490509299734) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 13624369291) (lf 963869282075574300) (lf 13624369291) (lf 13624369291)) (node (lf 12148170899) (lf 9298122882434240004148) (lf 12148170899) (lf 12148170899)) (node (lf 14564384921) (lf 1022425978204897318) (lf 14564384921) (lf 14564384921)) (node (lf 3440943) (lf 999890387479543846) (lf 3440943) (lf 3440943))) (node (node (lf 954862087049461892) (lf 125351037190172) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1564735) (lf 8486430117691059191866) (lf 1564735) (lf 1564735)) (node (lf 1044962122311188646) (lf 7231790286609372577804) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 3457383) (lf 8191210143922015158310) (lf 3457383) (lf 3457383))) (node (node (lf 999903581619568782) (lf 1026915279751970860) (lf 999903581619568782) (lf 999903581619568782)) (node (lf 13490512069) (lf 8412679181188222074958) (lf 13490512069) (lf 13490512069)) (node (lf 139654017630414) (lf 7010555459613533536270) (lf 139654017630414) (lf 139654017630414)) (node (lf 94566925910060) (lf 990906280384790596) (lf 94566925910060) (lf 94566925910060)))) (node (node (node (lf 172037) (lf 9060483162) (lf 172037) (lf 172037)) (node (lf 24741897609229) (lf 126450683035694) (lf 24741897609229) (lf 24741897609229)) (node (lf 121510599237843) (lf 1022413881966198798) (lf 121510599237843) (lf 121510599237843)) (node (lf 3449251) (lf 990896381692985366) (lf 3449251) (lf 3449251))) (node (node (lf 9961593089371192508422) (lf 126450682740764) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 101167217918116) (lf 927843783054671926) (lf 101167217918116) (lf 101167217918116)) (node (lf 53332690034775) (lf 140752723509296) (lf 53332690034775) (lf 53332690034775)) (node (lf 3547567) (lf 1044936279357980728) (lf 3547567) (lf 3547567))) (node (node (lf 5972893717) (lf 138546787516444) (lf 5972893717) (lf 5972893717)) (node (lf 466993) (lf 9371909862027747311674) (lf 466993) (lf 466993)) (node (lf 909411) (lf 140748226920460) (lf 909411) (lf 909411)) (node (lf 3506547) (lf 7674701315354766327856) (lf 3506547) (lf 3506547))) (node (node (lf 88255274378863047984037892) (lf 8412679162496524402732) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13893198019) (lf 963886876006727764) (lf 13893198019) (lf 13893198019)) (node (lf 111830139851395718072385586) (lf 8191327224318187470862) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 8926101550) (lf 1153043564356943952) (lf 8926101550) (lf 8926101550)))) (node (node (node (lf 204817) (lf 94561624227868) (lf 204817) (lf 204817)) (node (lf 1062944631225090188) (lf 837768490630168628) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 48934106587207) (lf 1022435872735952918) (lf 48934106587207) (lf 48934106587207)) (node (lf 3162383) (lf 6494001596149522546714) (lf 3162383) (lf 3162383))) (node (node (lf 11879456911) (lf 117653516156956) (lf 11879456911) (lf 11879456911)) (node (lf 12416622761) (lf 117654187327542) (lf 12416622761) (lf 12416622761)) (node (lf 1585320401457315920) (lf 1044959921273897028) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3490127) (lf 999913477223727184) (lf 3490127) (lf 3490127))) (node (node (lf 10404224881745549475850) (lf 7600869300864496861228) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 1026930679425286276) (lf 9298194943326812946490) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1859755) (lf 8560145011103226118156) (lf 1859755) (lf 1859755)) (node (lf 3473791) (lf 990910677089189936) (lf 3473791) (lf 3473791))) (node (node (lf 30239724216359) (lf 1135001672419770412) (lf 30239724216359) (lf 30239724216359)) (node (lf 100949364644900102929465414) (lf 1135024762163953750) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8523800631) (lf 999887088139354132) (lf 8523800631) (lf 8523800631)) (lf 98961147199495))) (node (node (node (lf 1646737) (lf 5100650524) (lf 1646737) (lf 1646737)) (node (lf 7583703057) (lf 98962489573428) (lf 7583703057) (lf 7583703057)) (node (lf 122609976631495) (lf 15235514528) (lf 122609976631495) (lf 122609976631495)) (node (lf 3277083) (lf 8191291202118238208026) (lf 3277083) (lf 3277083))) (node (node (lf 10403111059) (lf 1144027563506122780) (lf 10403111059) (lf 10403111059)) (node (lf 1024059) (lf 1135033558256894006) (lf 1024059) (lf 1024059)) (node (lf 107598678076771388835266596) (lf 1022439175700070488) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3473755) (lf 1153018272636338212) (lf 3473755) (lf 3473755))) (node (node (lf 14966595735) (lf 837764093791649836) (lf 14966595735) (lf 14966595735)) (node (lf 7896134315035445444742) (lf 1135024762163740748) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16980484269) (lf 6125012664882062114830) (lf 16980484269) (lf 16980484269)) (node (lf 113258757996572) (lf 7674728344649111994430) (lf 113258757996572) (lf 113258757996572))) (node (node (lf 3825541159) (lf 138546787041326) (lf 3825541159) (lf 3825541159)) (node (lf 8781650092566125265038) (lf 126451354222688) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1007675) (lf 7674701299961603538964) (lf 1007675) (lf 1007675)) (lf 927843786880041018)))) (node (node (node (node (lf 1138823) (lf 1135020364855738446) (lf 1138823) (lf 1138823)) (node (lf 3959791659) (lf 113256140750894) (lf 3959791659) (lf 3959791659)) (node (lf 6107586579) (lf 1022408384273760268) (lf 6107586579) (lf 6107586579)) (node (lf 1153061709118554334) (lf 140748227002390) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 80999653353768227677749252) (lf 1035926877187244060) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1482805) (lf 1135006070466101300) (lf 1482805) (lf 1482805)) (node (lf 12765696389844703002698) (lf 1044959919260631078) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3424565) (lf 882802294725836848) (lf 3424565) (lf 3424565))) (node (node (lf 10256632912558071889926) (lf 139646433181724) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 4228309039) (lf 7896161328929044070458) (lf 4228309039) (lf 4228309039)) (node (lf 57731273498697) (lf 6789095450437302304780) (lf 57731273498697) (lf 57731273498697)) (node (lf 3457387) (lf 990906278371524646) (lf 3457387) (lf 3457387))) (node (node (lf 1335331) (lf 927836087681400876) (lf 1335331) (lf 1335331)) (node (lf 14027399365) (lf 9371909873022863589454) (lf 14027399365) (lf 14027399365)) (node (lf 13577312605488510992432) (lf 7305739393590442262542) (lf 13577312605488510992432) (lf 13577312605488510992432)) (node (lf 963864887317676076) (lf 8191291226307494019142) (lf 963864887317676076) (lf 963864887317676076)))) (node (node (node (lf 1220741) (lf 139647037456480) (lf 1220741) (lf 1220741)) (node (lf 3020201997) (lf 125351037239342) (lf 3020201997) (lf 3020201997)) (node (lf 121510330785941) (lf 124805308383252) (lf 121510330785941) (lf 121510330785941)) (node (lf 3178761) (lf 990906277297782806) (lf 3178761) (lf 3178761))) (node (node (lf 13892722831) (lf 102259682131996) (lf 13892722831) (lf 13892722831)) (node (lf 101167217803412) (lf 1026922976333217846) (lf 101167217803412) (lf 101167217803412)) (node (lf 69825498701911) (lf 1044959920468590648) (lf 69825498701911) (lf 69825498701911)) (node (lf 3211591) (lf 972881983854805054) (lf 3211591) (lf 3211591))) (node (node (lf 12416393367) (lf 94563100639276) (lf 12416393367) (lf 12416393367)) (node (lf 13624713411) (lf 1135009369000984634) (lf 13624713411) (lf 13624713411)) (node (lf 811083) (lf 7010555458514021908492) (lf 811083) (lf 811083)) (node (lf 3219847) (lf 1153025970023153712) (lf 3219847) (lf 3219847))) (node (node (lf 99517413499043) (lf 1026915279752085548) (lf 99517413499043) (lf 99517413499043)) (node (lf 44535388872717) (lf 1144030862041284692) (lf 44535388872717) (lf 44535388872717)) (node (lf 1859795) (lf 7010438369321756573716) (lf 1859795) (lf 1859795)) (node (lf 117656804573230) (lf 140753059414120) (lf 117656804573230) (lf 117656804573230)))) (node (node (node (lf 598057) (lf 954857684640038940) (lf 598057) (lf 598057)) (node (lf 26941189316623) (lf 7600896326860307644468) (lf 26941189316623) (lf 26941189316623)) (node (lf 48934106488855) (lf 1022413882771505178) (lf 48934106488855) (lf 48934106488855)) (node (lf 3326223) (lf 7674638252865355120666) (lf 3326223) (lf 3326223))) (node (node (lf 14026940557) (lf 126450682920988) (lf 14026940557) (lf 14026940557)) (node (lf 94905178124557991190806554) (lf 6443188278) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 827491) (lf 124809335324742) (lf 827491) (lf 827491)) (node (lf 3473749) (lf 999917875270238296) (lf 3473749) (lf 3473749))) (node (node (lf 102264984453258) (lf 810742497369554988) (lf 102264984453258) (lf 102264984453258)) (node (lf 1630279) (lf 9372080998813587701818) (lf 1630279) (lf 1630279)) (node (lf 9224444023323630321834) (lf 1153035863212032012) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 94566925828124) (lf 1153043562209460272) (lf 94566925828124) (lf 94566925828124))) (node (node (lf 88859811084653856798556166) (lf 963869282075574318) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 131405666967751) (lf 7516979290) (lf 131405666967751) (lf 131405666967751)) (node (lf 17248887001) (lf 7010501419716539875348) (lf 17248887001) (lf 17248887001)) (lf 102263507337270))) (node (node (node (lf 7379454317793767374980) (lf 6040174620) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 97318323159184) (lf 1144013269854945332) (lf 97318323159184) (lf 97318323159184)) (node (lf 972895731106496662) (lf 17181925536) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3227941) (lf 1153043560733065242) (lf 3227941) (lf 3227941))) (node (node (lf 14161240211) (lf 1026937269984591900) (lf 14161240211) (lf 14161240211)) (node (lf 8389091373) (lf 1144052852273938486) (lf 8389091373) (lf 8389091373)) (node (lf 1044961022799544484) (lf 17181728988) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3375457) (lf 1153035864822644772) (lf 3375457) (lf 3375457))) (node (node (lf 10403111055) (lf 837764094731173932) (lf 10403111055) (lf 10403111055)) (node (lf 8486466157489704943750) (lf 138546787336268) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8523751535) (lf 747685508603494414) (lf 8523751535) (lf 8523751535)) (node (lf 9060483100) (lf 7969930293024530235454) (lf 9060483100) (lf 9060483100))) (node (node (lf 7046766629) (lf 954865381221548078) (lf 7046766629) (lf 7046766629)) (node (lf 62127843434573) (lf 139646433362016) (lf 62127843434573) (lf 62127843434573)) (node (lf 2072701) (lf 8560145015501272629268) (lf 2072701) (lf 2072701)) (lf 102263641817146))))) (node (node (node (node (node (lf 286727) (lf 1135009369605242938) (lf 286727) (lf 286727)) (node (lf 11879653543) (lf 1035930175722176558) (lf 11879653543) (lf 11879653543)) (node (lf 101553310987325458780586000) (lf 1144039658134306916) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 140754468946140) (lf 999920073488187412) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 2885902347) (lf 138546786975772) (lf 2885902347) (lf 2885902347)) (node (lf 3691421747) (lf 7896161325630509187124) (lf 3691421747) (lf 3691421747)) (node (lf 53332287348809) (lf 1022431475628900388) (lf 53332287348809) (lf 53332287348809)) (node (lf 3211559) (lf 999889287967916068) (lf 3211559) (lf 3211559))) (node (node (lf 83418980840614172431630340) (lf 117653784674332) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 368669) (lf 102261024456762) (lf 368669) (lf 368669)) (node (lf 108203214782563847118798886) (lf 6124958620587021942796) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3391845) (lf 8560081975002093977638) (lf 3391845) (lf 3391845))) (node (node (lf 14966841499) (lf 9297996777246626889772) (lf 14966841499) (lf 14966841499)) (node (lf 7047028807) (lf 1135032458745249868) (lf 7047028807) (lf 7047028807)) (node (lf 7449927727) (lf 120957017636878) (lf 7449927727) (lf 7449927727)) (node (lf 9060614172) (lf 1153040264614051902) (lf 9060614172) (lf 9060614172)))) (node (node (node (lf 1335435) (lf 117656670437462) (lf 1335435) (lf 1335435)) (node (lf 11611234443) (lf 1135023662652096558) (lf 11611234443) (lf 11611234443)) (node (lf 14430134419) (lf 1022431474018287628) (lf 14430134419) (lf 14430134419)) (node (lf 17249067261) (lf 7010555464011580047382) (lf 17249067261) (lf 17249067261))) (node (node (lf 774698310208405636) (lf 5100716060) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3557072917) (lf 9371972909123995729972) (lf 3557072917) (lf 3557072917)) (node (lf 16913244372) (lf 1022425978875985968) (lf 16913244372) (lf 16913244372)) (node (lf 3277113) (lf 1044931881311469616) (lf 3277113) (lf 3277113))) (node (node (lf 14429659287) (lf 139646433230876) (lf 14429659287) (lf 14429659287)) (node (lf 69823216705583) (lf 9371900854828492554298) (lf 69823216705583) (lf 69823216705583)) (node (lf 15638257865) (lf 792721504743063564) (lf 15638257865) (lf 15638257865)) (node (lf 3457393) (lf 1153043561538371622) (lf 3457393) (lf 3457393))) (node (node (lf 11476983971) (lf 954857685043019820) (lf 11476983971) (lf 11476983971)) (node (lf 15638143177) (lf 113257214640206) (lf 15638143177) (lf 15638143177)) (node (lf 974965) (lf 990896381156114446) (lf 974965) (lf 974965)) (node (lf 94567060602924) (lf 1153043563685855302) (lf 94567060602924) (lf 94567060602924)))) (node (node (node (lf 319495) (lf 1144040758250029158) (lf 319495) (lf 319495)) (node (lf 130304007577765) (lf 1135032458745249838) (lf 130304007577765) (lf 130304007577765)) (node (lf 121510330671253) (lf 124809334915092) (lf 121510330671253) (lf 121510330671253)) (node (lf 3326217) (lf 855771900465889306) (lf 3326217) (lf 3326217))) (node (node (lf 3288473615) (lf 102261024309276) (lf 3288473615) (lf 3288473615)) (node (lf 93696104730989123407855654) (lf 117653516156982) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 69825364418639) (lf 1022439173955239998) (lf 69825364418639) (lf 69825364418639)) (node (lf 3391821) (lf 120959433703492) (lf 3391821) (lf 3391821))) (node (node (lf 12416458905) (lf 94564442816556) (lf 12416458905) (lf 12416458905)) (node (lf 1613893) (lf 1135009369001033786) (lf 1613893) (lf 1613893)) (node (lf 1941707) (lf 1153018271025725452) (lf 1941707) (lf 1941707)) (node (lf 3473789) (lf 990900781484392496) (lf 3473789) (lf 3473789))) (node (node (lf 125906229502117) (lf 1135001672419639340) (lf 125906229502117) (lf 125906229502117)) (node (lf 1695823) (lf 1026938369496318038) (lf 1695823) (lf 1695823)) (node (lf 8389566549) (lf 738678309751390228) (lf 8389566549) (lf 8389566549)) (lf 9060614190))) (node (node (node (lf 1646727) (lf 1035922479140667420) (lf 1646727) (lf 1646727)) (node (lf 91277957943850287122169870) (lf 8486340042399976734772) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 103367511432038389123694614) (lf 124806382223408) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3293461) (lf 990893083426488346) (lf 3293461) (lf 3293461))) (node (node (lf 1543675923) (lf 963883575726948380) (lf 1543675923) (lf 1543675923)) (node (lf 1126004372998078618) (lf 125351037239350) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1859747) (lf 120960238510160) (lf 1859747) (lf 1859747)) (node (lf 3211609) (lf 1044957170078908510) (lf 3211609) (lf 3211609))) (node (node (lf 1279038238836817932) (lf 9371756731943835041836) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 98531217821732469624815622) (lf 963886874261880908) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7584194605) (lf 720657313769357326) (lf 7584194605) (lf 7584194605)) (node (lf 98964972404764) (lf 8191246182614638837816) (lf 98964972404764) (lf 98964972404764))) (node (node (lf 1035920284480454790) (lf 102258474139694) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 122609439662223) (lf 126451354222682) (lf 122609439662223) (lf 122609439662223)) (node (lf 17181769912) (lf 7674638249566820237332) (lf 17181769912) (lf 17181769912)) (lf 9060483126)))) (node (node (node (node (lf 548875) (lf 113258758094926) (lf 548875) (lf 548875)) (node (lf 12416524453) (lf 113254932774958) (lf 12416524453) (lf 12416524453)) (node (lf 114912791167120) (lf 1144052852273938544) (lf 114912791167120) (lf 114912791167120)) (node (lf 14093884496544902529086) (lf 828750302433181718) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 13624254603) (lf 98961147199516) (lf 13624254603) (lf 13624254603)) (node (lf 3691405331) (lf 963869282344288308) (lf 3691405331) (lf 3691405331)) (node (lf 12691792317210438467608) (lf 140752723410980) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3457325) (lf 936839992696242214) (lf 3457325) (lf 3457325))) (node (node (lf 810731505810817156) (lf 1135024762163740700) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 8389042221) (lf 1144016568389828666) (lf 8389042221) (lf 8389042221)) (node (lf 131407143297191) (lf 720657313635139596) (lf 131407143297191) (lf 131407143297191)) (node (lf 3359079) (lf 8560118003799113007142) (lf 3359079) (lf 3359079))) (node (node (lf 855771900466610318) (lf 963864884029259820) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 5973352521) (lf 139646433361996) (lf 5973352521) (lf 5973352521)) (node (lf 17114718439) (lf 7305658328797149446158) (lf 17114718439) (lf 17114718439)) (node (lf 94566925844524) (lf 7674737355146901635140) (lf 94566925844524) (lf 94566925844524)))) (node (node (node (lf 1597603) (lf 117656804786262) (lf 1597603) (lf 1597603)) (node (lf 1417261) (lf 1135024762163740718) (lf 1417261) (lf 1417261)) (node (lf 12544308436063486623812) (lf 1044959917515800588) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3260675) (lf 7674674279463350894614) (lf 3260675) (lf 3260675))) (node (node (lf 1171471) (lf 6040240156) (lf 1171471) (lf 1171471)) (node (lf 101716973740181) (lf 1135006070466281524) (lf 101716973740181) (lf 101716973740181)) (node (lf 16913244372) (lf 124809335144496) (lf 16913244372) (lf 16913244372)) (node (lf 3350935) (lf 972878685319921720) (lf 3350935) (lf 3350935))) (node (node (lf 3825410071) (lf 126451354222620) (lf 3825410071) (lf 3825410071)) (node (lf 516153) (lf 8486466146488078221370) (lf 516153) (lf 516153)) (node (lf 909421) (lf 120957017620492) (lf 909421) (lf 909421)) (node (lf 3359091) (lf 8560118009296671146032) (lf 3359091) (lf 3359091))) (node (node (lf 1351717) (lf 9371900847131911159852) (lf 1351717) (lf 1351717)) (node (lf 6107553867) (lf 9298194954321929224270) (lf 6107553867) (lf 6107553867)) (node (lf 974931) (lf 990906276760911886) (lf 974931) (lf 974931)) (node (lf 8925921326) (lf 999920077514719312) (lf 8925921326) (lf 8925921326)))) (node (node (node (lf 1368199) (lf 1144052852877934716) (lf 1368199) (lf 1368199)) (node (lf 1062946280693907620) (lf 138546787516462) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 990909030104334484) (lf 1022424877619511318) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3260685) (lf 999887088542007322) (lf 3260685) (lf 3260685))) (node (node (lf 5436219409) (lf 1135009369000722460) (lf 5436219409) (lf 5436219409)) (node (lf 3825655861) (lf 113257214492726) (lf 3825655861) (lf 3825655861)) (node (lf 17114587343) (lf 1022435875822960708) (lf 17114587343) (lf 17114587343)) (node (lf 3408207) (lf 999907979665588294) (lf 3408207) (lf 3408207))) (node (node (lf 50029725442067) (lf 1144008871808188460) (lf 50029725442067) (lf 50029725442067)) (node (lf 97926681115941660810297348) (lf 9298185936127558189114) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1958091) (lf 7674701295563557027852) (lf 1958091) (lf 1958091)) (node (lf 3383707) (lf 8191291214212866113584) (lf 3383707) (lf 3383707))) (node (node (lf 8412526040113556504708) (lf 9371972904725949218860) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 52232238784527) (lf 1144031961552781398) (lf 52232238784527) (lf 52232238784527)) (node (lf 7852433461) (lf 936836693356052500) (lf 7852433461) (lf 7852433461)) (lf 98964972421172))) (node (node (node (lf 1646725) (lf 98959536537628) (lf 1646725) (lf 1646725)) (node (lf 62125695688749) (lf 927840484519936052) (lf 62125695688749) (lf 62125695688749)) (node (lf 122610110881991) (lf 124807858618438) (lf 122610110881991) (lf 122610110881991)) (node (lf 3277079) (lf 8560145018799807512602) (lf 3277079) (lf 3277079))) (node (node (lf 10403094675) (lf 1035941170838618140) (lf 10403094675) (lf 10403094675)) (node (lf 483381) (lf 1135032458745249846) (lf 483381) (lf 483381)) (node (lf 107598678076773038304280644) (lf 140751447810128) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3359067) (lf 6789194542823244169252) (lf 3359067) (lf 3359067))) (node (node (lf 14966595739) (lf 1026915279751790636) (lf 14966595739) (lf 14966595739)) (node (lf 127007486173379) (lf 1026938369496236108) (lf 127007486173379) (lf 127007486173379)) (node (lf 7315497005) (lf 990873291411587086) (lf 7315497005) (lf 7315497005)) (node (lf 9060139036) (lf 140752253812792) (lf 9060139036) (lf 9060139036))) (node (node (lf 1384489) (lf 6442893358) (lf 1384489) (lf 1384489)) (node (lf 8191291231262545068174) (lf 1144052852273938522) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1024123) (lf 7010591491709087449108) (lf 1024123) (lf 1024123)) (lf 139646903238710)))) (node (node (node (node (lf 1204357) (lf 113258624057422) (lf 1204357) (lf 1204357)) (node (lf 15637881001) (lf 138546787221550) (lf 15637881001) (lf 15637881001)) (node (lf 6107603027) (lf 1022399588180606988) (lf 6107603027) (lf 6107603027)) (node (lf 141304358887647) (lf 120957017702422) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 7453250302387237781643) (lf 98962086723612) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12550824099) (lf 9371909858729212428340) (lf 12550824099) (lf 12550824099)) (node (lf 14564368585) (lf 1022431475763118118) (lf 14564368585) (lf 14564368585)) (node (lf 3457327) (lf 140748629737510) (lf 3457327) (lf 3457327))) (node (node (lf 954862087250813060) (lf 126450683035676) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 4228341815) (lf 927843785336537146) (lf 4228341815) (lf 4228341815)) (node (lf 1071983720075411622) (lf 7674512144379207122956) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3539303) (lf 1153025969352065062) (lf 3539303) (lf 3539303))) (node (node (lf 999903581619536014) (lf 94565516804140) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 14027399367) (lf 8486466157483194499150) (lf 14027399367) (lf 14027399367)) (node (lf 62129856913489) (lf 7674638246268285353998) (lf 62129856913489) (lf 62129856913489)) (node (lf 837764097616855084) (lf 8560226106682844512324) (lf 837764097616855084) (lf 837764097616855084)))) (node (node (node (lf 303109) (lf 9060614234) (lf 303109) (lf 303109)) (node (lf 3288703013) (lf 7516930094) (lf 3288703013) (lf 3288703013)) (node (lf 119311307530437) (lf 1022424877082640398) (lf 119311307530437) (lf 119311307530437)) (node (lf 3514795) (lf 1153025968278323222) (lf 3514795) (lf 3514795))) (node (node (lf 81605370723237347941498886) (lf 7516635164) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 101167217918100) (lf 963872580610506806) (lf 101167217918100) (lf 101167217918100)) (node (lf 53332690034767) (lf 140754334122032) (lf 53332690034767) (lf 53332690034767)) (node (lf 3195205) (lf 140749837697080) (lf 3195205) (lf 3195205))) (node (node (lf 5973155865) (lf 139646433361948) (lf 5973155865) (lf 5973155865)) (node (lf 175926021652528) (lf 102261024571450) (lf 175926021652528) (lf 175926021652528)) (node (lf 1007727) (lf 8191093036038052151308) (lf 1007727) (lf 1007727)) (node (lf 3252619) (lf 7969849220534656024624) (lf 3252619) (lf 3252619))) (node (node (lf 88255274414891845003001860) (lf 963864885774172204) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13893197963) (lf 1135023662652145748) (lf 13893197963) (lf 13893197963)) (node (lf 2056419) (lf 140752253468686) (lf 2056419) (lf 2056419)) (node (lf 113258757996590) (lf 1153049061915164752) (lf 113258757996590) (lf 113258757996590)))) (node (node (node (lf 335889) (lf 837764092583575580) (lf 335889) (lf 335889)) (node (lf 1062946280693858444) (lf 98961147215924) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 52232775721031) (lf 124809334931478) (lf 52232775721031) (lf 52232775721031)) (node (lf 3211535) (lf 7010510430214329516058) (lf 3211535) (lf 3211535))) (node (node (lf 14026940559) (lf 6040420380) (lf 14026940559) (lf 14026940559)) (node (lf 12416622745) (lf 1026938369496236086) (lf 12416622745) (lf 12416622745)) (node (lf 193520556818520) (lf 140752723673156) (lf 193520556818520) (lf 193520556818520)) (node (lf 3178833) (lf 1044949473497514064) (lf 3178833) (lf 3178833))) (node (node (lf 10404368996933625331722) (lf 7822230229749414133804) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 8412670170696942895236) (lf 9371981919621785370682) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 2056395) (lf 1153025967607234572) (lf 2056395) (lf 2056395)) (node (lf 3506559) (lf 1153040263674527792) (lf 3506559) (lf 3506559))) (node (node (lf 30239724199971) (lf 1144008871808729132) (lf 30239724199971) (lf 30239724199971)) (node (lf 100949364644900102929465358) (lf 1144031961552912470) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7986798679) (lf 1044923084413141012) (lf 7986798679) (lf 7986798679)) (lf 954862085975212084))) (node (node (node (lf 1384601) (lf 113254932529180) (lf 1384601) (lf 1384601)) (node (lf 91882494582086001678942224) (lf 1026919677798481972) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 118211661586583) (lf 124809469231198) (lf 118211661586583) (lf 118211661586583)) (node (lf 3391773) (lf 1153035864151556122) (lf 3391773) (lf 3391773))) (node (node (lf 12013723795) (lf 963886874261880860) (lf 12013723795) (lf 12013723795)) (node (lf 3959857197) (lf 1144040757645852726) (lf 3959857197) (lf 3959857197)) (node (lf 128108474179749) (lf 1044959922616074328) (lf 128108474179749) (lf 128108474179749)) (node (lf 3490139) (lf 7010591500505180471332) (lf 3490139) (lf 3490139))) (node (node (lf 12819112079) (lf 7600896322462261133356) (lf 12819112079) (lf 12819112079)) (node (lf 8486430125394151096454) (lf 1144031961552699468) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 138554371768492) (lf 6493947546356924235790) (lf 138554371768492) (lf 138554371768492)) (node (lf 116557158711324) (lf 7674737351848366751806) (lf 116557158711324) (lf 116557158711324))) (node (node (lf 7046766631) (lf 139646432886830) (lf 7046766631) (lf 7046766631)) (node (lf 8781650092016033906830) (lf 1135033558256894048) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2072827) (lf 7969849205141493235732) (lf 2072827) (lf 2072827)) (lf 954865384510095418)))) (node (node (node (node (lf 1204359) (lf 1144027564110495822) (lf 1204359) (lf 1204359)) (node (lf 3154468899) (lf 113257214492718) (lf 3154468899) (lf 3154468899)) (node (lf 14430150867) (lf 1022413881831981068) (lf 14430150867) (lf 14430150867)) (node (lf 1153061709118554302) (lf 7305658333195195957270) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 81000833945388945089052676) (lf 98963563118620) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3557187605) (lf 1144013269855060020) (lf 3557187605) (lf 3557187605)) (node (lf 12765696389844703002650) (lf 140752723427366) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3424567) (lf 936845490254381104) (lf 3424567) (lf 3424567))) (node (node (lf 10256777027746147745798) (lf 125351037239324) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 8523341879) (lf 954865382027067450) (lf 8523341879) (lf 8523341879)) (node (lf 62129454243913) (lf 7010456379322219577356) (lf 62129454243913) (lf 62129454243913)) (node (lf 3285391) (lf 8191291208715307974694) (lf 3285391) (lf 3285391))) (node (node (lf 2617548835) (lf 8412643133699505373228) (lf 2617548835) (lf 2617548835)) (node (lf 14564270277) (lf 113256140849230) (lf 14564270277) (lf 14564270277)) (node (lf 111225344864161882050265136) (lf 7674674275065304383502) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (node (lf 1026915281966759980) (lf 8560226107782356140102) (lf 1026915281966759980) (lf 1026915281966759980)))) (node (node (node (lf 1351813) (lf 1135032459349426276) (lf 1351813) (lf 1351813)) (node (lf 90673421184014633310388236) (lf 126450683084846) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 117112149942421) (lf 1022407285298987028) (lf 117112149942421) (lf 117112149942421)) (node (lf 3211529) (lf 8191291199919214952470) (lf 3211529) (lf 3211529))) (node (node (lf 13892706443) (lf 927843783054671900) (lf 13892706443) (lf 13892706443)) (node (lf 34638441930791) (lf 1035930175722176566) (lf 34638441930791) (lf 34638441930791)) (node (lf 69825498701903) (lf 1022424880303865918) (lf 69825498701903) (lf 69825498701903)) (node (lf 3227975) (lf 120959031050302) (lf 3227975) (lf 3227975))) (node (node (lf 14563877015) (lf 927836086473179180) (lf 14563877015) (lf 14563877015)) (node (lf 14161584323) (lf 1144016568389943354) (lf 14161584323) (lf 14161584323)) (node (lf 614443) (lf 7231916387398939181068) (lf 614443) (lf 614443)) (node (lf 3375485) (lf 7674728336952530599984) (lf 3375485) (lf 3375485))) (node (node (lf 125905692565667) (lf 94565516918828) (lf 125905692565667) (lf 125905692565667)) (node (lf 12249124497688531386436) (lf 117654187360342) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1859763) (lf 720660612706942996) (lf 1859763) (lf 1859763)) (node (lf 8926216238) (lf 1153049062854688862) (lf 8926216238) (lf 8926216238)))) (node (node (node (lf 79791760605869320014184452) (lf 963864884028997660) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 34637904994319) (lf 7822257255745224917044) (lf 34637904994319) (lf 34637904994319)) (node (lf 52232641372183) (lf 1022424877887946778) (lf 52232641372183) (lf 52232641372183)) (node (lf 3178773) (lf 990888685379911706) (lf 3178773) (lf 3178773))) (node (node (lf 11879587985) (lf 7516815388) (lf 11879587985) (lf 11879587985)) (node (lf 105015911276699) (lf 125351037190198) (lf 105015911276699) (lf 105015911276699)) (node (lf 843875) (lf 1022439174492110918) (lf 843875) (lf 843875)) (node (lf 3490133) (lf 140751985180760) (lf 3490133) (lf 3490133))) (node (node (lf 15944730714125) (lf 8412526040109193527340) (lf 15944730714125) (lf 15944730714125)) (node (lf 47834058006599) (lf 963883575726948428) (lf 47834058006599) (lf 47834058006599)) (node (lf 1941613) (lf 999920072951316492) (lf 1941613) (lf 1941613)) (node (lf 94567060045852) (lf 1153049059767681072) (lf 94567060045852) (lf 94567060045852))) (node (node (lf 88859811120682653817520134) (lf 98962086723630) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 114912858267791) (lf 138546787385434) (lf 114912858267791) (lf 114912858267791)) (node (lf 17248886969) (lf 7674584206371291693076) (lf 17248886969) (lf 17248886969)) (lf 113258757996598))) (node (node (node (lf 1138699) (lf 6442827804) (lf 1138699) (lf 1138699)) (node (lf 11879678096) (lf 927840485727911988) (lf 11879678096) (lf 11879678096)) (node (lf 999917878962077846) (lf 1022408385884373028) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 3260709) (lf 1153049058291286042) (lf 3260709) (lf 3260709))) (node (node (lf 7748434236364146507923) (lf 1035944469373550620) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8389091357) (lf 927843783054819386) (lf 8389091357) (lf 8389091357)) (node (lf 1062975421309026468) (lf 17181925596) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3408225) (lf 6789194543922755797030) (lf 3408225) (lf 3408225))) (node (node (lf 12819062935) (lf 837764095133827116) (lf 12819062935) (lf 12819062935)) (node (lf 1646665) (lf 125351037239372) (lf 1646665) (lf 1646665)) (node (lf 7584211023) (lf 792721504877281294) (lf 7584211023) (lf 7584211023)) (node (lf 125353386082332) (lf 990906279982137406) (lf 125353386082332) (lf 125353386082332))) (node (node (lf 3825606697) (lf 963872580610506798) (lf 3825606697) (lf 3825606697)) (node (lf 62128917192783) (lf 1144052852273938528) (lf 62128917192783) (lf 62128917192783)) (node (lf 1711436586065756268) (lf 1153025968144105492) (lf 1711436586065756268) (lf 1711436586065756268)) (lf 102263641866298))))) (node (node (node (node (node (lf 548871) (lf 113258757996620) (lf 548871) (lf 548871)) (node (lf 12416524455) (lf 102262098051118) (lf 12416524455) (lf 12416524455)) (node (lf 14027440328) (lf 1135033558256975974) (lf 14027440328) (lf 14027440328)) (node (lf 139105000063196) (lf 140752253517844) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 9597722763) (lf 139646432821276) (lf 9597722763) (lf 9597722763)) (node (lf 3959857203) (lf 954862084565925940) (lf 3959857203) (lf 3959857203)) (node (lf 53332287348761) (lf 124809335046180) (lf 53332287348761) (lf 53332287348761)) (node (lf 3227943) (lf 1044925284241702948) (lf 3227943) (lf 3227943))) (node (node (lf 83418980840616371656237060) (lf 117654187327516) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1024045) (lf 1035930175722324026) (lf 1024045) (lf 1024045)) (node (lf 108203214782563297027211302) (lf 6493893502061884063756) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3424613) (lf 1153018272770555942) (lf 3424613) (lf 3424613))) (node (node (lf 12819030159) (lf 9371783753541599313964) (lf 12819030159) (lf 12819030159)) (node (lf 5436416069) (lf 126451354222668) (lf 5436416069) (lf 5436416069)) (node (lf 8523735119) (lf 999887087736700942) (lf 8523735119) (lf 8523735119)) (node (lf 138547525812252) (lf 140752253861950) (lf 138547525812252) (lf 138547525812252)))) (node (node (node (lf 1597579) (lf 117656804655190) (lf 1597579) (lf 1597579)) (node (lf 12550758563) (lf 117653784674350) (lf 12550758563) (lf 12550758563)) (node (lf 963886882651390098) (lf 1022435872064864268) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 17249059068) (lf 7674638250666331865110) (lf 17249059068) (lf 17249059068))) (node (node (lf 79174300680324) (lf 113254932594716) (lf 79174300680324) (lf 79174300680324)) (node (lf 7852171285) (lf 1035926877858742324) (lf 7852171285) (lf 7852171285)) (node (lf 1810644) (lf 936845486160740400) (lf 1810644) (lf 1810644)) (node (lf 3309881) (lf 140749300826160) (lf 3309881) (lf 3309881))) (node (node (lf 14429642899) (lf 125351842578460) (lf 14429642899) (lf 14429642899)) (node (lf 69823216672815) (lf 963872580879171642) (lf 69823216672815) (lf 69823216672815)) (node (lf 15638257833) (lf 855771899526365196) (lf 15638257833) (lf 15638257833)) (node (lf 3482023) (lf 7010591507102250238000) (lf 3482023) (lf 3482023))) (node (node (lf 12013854883) (lf 954857685445673004) (lf 12013854883) (lf 12013854883)) (node (lf 1663051) (lf 1135020364117311566) (lf 1663051) (lf 1663051)) (node (lf 958563) (lf 8191210130727875624974) (lf 958563) (lf 958563)) (node (lf 1135001673023848492) (lf 990910679236673616) (lf 1135001673023848492) (lf 1135001673023848492)))) (node (node (node (lf 581639) (lf 138547391594608) (lf 581639) (lf 581639)) (node (lf 130304007577741) (lf 1144039658134208558) (lf 130304007577741) (lf 130304007577741)) (node (lf 990910679573217476) (lf 1022439171136667668) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 3178765) (lf 936836693758705690) (lf 3178765) (lf 3178765))) (node (node (lf 5435957263) (lf 1026922976333217820) (lf 5435957263) (lf 5435957263)) (node (lf 93696104730989123407855638) (lf 125351037075510) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 140202699579599) (lf 140754334236734) (lf 140202699579599) (lf 140202699579599)) (node (lf 3457357) (lf 999906880153960516) (lf 3457357) (lf 3457357))) (node (node (lf 14563942553) (lf 1026915279751725100) (lf 14563942553) (lf 14563942553)) (node (lf 55531042086981) (lf 1144016568389992506) (lf 55531042086981) (lf 55531042086981)) (node (lf 1941675) (lf 7010591487311040937996) (lf 1941675) (lf 1941675)) (node (lf 3506557) (lf 1153030368069730352) (lf 3506557) (lf 3506557))) (node (node (lf 6641602578041397330052) (lf 1144008871808598060) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 44535523139599) (lf 1035945568885276758) (lf 44535523139599) (lf 44535523139599)) (node (lf 8389566517) (lf 792721505279934484) (lf 8389566517) (lf 8389566517)) (lf 138547391594542))) (node (node (node (lf 1187973) (lf 94565516541980) (lf 1187973) (lf 1187973)) (node (lf 91277957943850287122137102) (lf 837768494254080052) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 122610110882003) (lf 124806919094328) (lf 122610110882003) (lf 122610110882003)) (node (lf 3162391) (lf 7674701303260138422298) (lf 3162391) (lf 3162391))) (node (node (lf 1812111379) (lf 113255738097692) (lf 1812111379) (lf 1812111379)) (node (lf 1126004372998013082) (lf 7516979254) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1876069) (lf 124809335406672) (lf 1876069) (lf 1876069)) (node (lf 3277145) (lf 140752387833950) (lf 3277145) (lf 3277145))) (node (node (lf 10805797015) (lf 94563100704812) (lf 10805797015) (lf 10805797015)) (node (lf 118211393167559) (lf 1135023662652096588) (lf 118211393167559) (lf 118211393167559)) (node (lf 8389501029) (lf 6124985643284297842702) (lf 8389501029) (lf 8389501029)) (node (lf 98959536390151) (lf 990906279579484216) (lf 98959536390151) (lf 98959536390151))) (node (node (lf 1035920284480454790) (lf 5100716078) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 131405532684431) (lf 1135033558256894042) (lf 131405532684431) (lf 131405532684431)) (node (lf 17181638840) (lf 990888684977258516) (lf 17181638840) (lf 17181638840)) (lf 126452897726518)))) (node (node (node (node (lf 286739) (lf 113258758144078) (lf 286739) (lf 286739)) (node (lf 15637749925) (lf 117653516156974) (lf 15637749925) (lf 15637749925)) (node (lf 14027391120) (lf 127558583541864) (lf 14027391120) (lf 14027391120)) (node (lf 14093884496544902398014) (lf 855771900197453846) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10403045515) (lf 927840484519739420) (lf 10403045515) (lf 10403045515)) (node (lf 12550840499) (lf 963869282746941492) (lf 12550840499) (lf 12550840499)) (node (lf 14564384981) (lf 1022421580158320678) (lf 14564384981) (lf 14564384981)) (node (lf 3359023) (lf 972868789715271718) (lf 3359023) (lf 3359023))) (node (node (lf 954846693886673028) (lf 1144031961552699420) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 8389042205) (lf 7896134307331279798330) (lf 8389042205) (lf 8389042205)) (node (lf 1071984270166999238) (lf 6789068428839538032652) (lf 1071984270166999238) (lf 1071984270166999238)) (node (lf 3408231) (lf 7674701309857208188966) (lf 3408231) (lf 3408231))) (node (node (lf 999887088542466190) (lf 94564040409132) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 7047094345) (lf 963883575995449422) (lf 7047094345) (lf 7047094345)) (node (lf 16040911055) (lf 990883187016384526) (lf 16040911055) (lf 16040911055)) (node (lf 94567060062252) (lf 990900782826569796) (lf 94567060062252) (lf 94567060062252)))) (node (node (node (lf 7158066364012550996100) (lf 1144031962157006934) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941055131661) (lf 1144031961552699438) (lf 26941055131661) (lf 26941055131661)) (node (lf 12544308436063486623764) (lf 124805308334094) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3326211) (lf 990893083158052886) (lf 3326211) (lf 3326211))) (node (node (lf 43433863553039) (lf 6442893340) (lf 43433863553039) (lf 43433863553039)) (node (lf 99517816152213) (lf 1144013269855240244) (lf 99517816152213) (lf 99517816152213)) (node (lf 16913244372) (lf 1022439173015715888) (lf 16913244372) (lf 16913244372)) (node (lf 3473729) (lf 120958628397112) (lf 3473729) (lf 3473729))) (node (node (lf 5972893719) (lf 1135033558256893980) (lf 5972893719) (lf 5972893719)) (node (lf 516145) (lf 963872582355566650) (lf 516145) (lf 516145)) (node (lf 893003) (lf 999887087602483212) (lf 893003) (lf 893003)) (node (lf 3391859) (lf 1153022671488221232) (lf 3391859) (lf 3391859))) (node (node (lf 55528357437477) (lf 963864884297777196) (lf 55528357437477) (lf 55528357437477)) (node (lf 6107521091) (lf 1135020364117442638) (lf 6107521091) (lf 6107521091)) (node (lf 811091) (lf 8191291195521168441358) (lf 811091) (lf 811091)) (node (lf 9060139054) (lf 1044956073788506192) (lf 9060139054) (lf 9060139054)))) (node (node (node (lf 1630343) (lf 94561087356956) (lf 1630343) (lf 1630343)) (node (lf 8707655931444491223180) (lf 139646433361966) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 990910679573102740) (lf 1022425977131155478) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 3293453) (lf 1044923084815794202) (lf 3293453) (lf 3293453))) (node (node (lf 9731956877) (lf 1144016568389681180) (lf 9731956877) (lf 9731956877)) (node (lf 3825655833) (lf 1135020364117164086) (lf 3825655833) (lf 3825655833)) (node (lf 139652943757518) (lf 124809335308356) (lf 139652943757518) (lf 139652943757518)) (node (lf 3440975) (lf 140750777221190) (lf 3440975) (lf 3440975))) (node (node (lf 50029725442059) (lf 6862999537914772619308) (lf 50029725442059) (lf 50029725442059)) (node (lf 125908377182403) (lf 9371972912422530613306) (lf 125908377182403) (lf 125908377182403)) (node (lf 1958059) (lf 990896381021896716) (lf 1958059) (lf 1958059)) (node (lf 3408255) (lf 8560226095687728234544) (lf 3408255) (lf 3408255))) (node (node (lf 8412526040113757855876) (lf 1035922479812231212) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 52232104534031) (lf 8486529212276024311894) (lf 52232104534031) (lf 52232104534031)) (node (lf 8523800679) (lf 972865490375082004) (lf 8523800679) (lf 8523800679)) (lf 98961147199493))) (node (node (node (lf 1253521) (lf 3624255516) (lf 1253521) (lf 1253521)) (node (lf 7583703087) (lf 963869282075770932) (lf 7583703087) (lf 7583703087)) (node (lf 122610110881943) (lf 124808529707088) (lf 122610110881943) (lf 122610110881943)) (node (lf 3293463) (lf 1153025968546758682) (lf 3293463) (lf 3293463))) (node (node (lf 12013707411) (lf 113257214492700) (lf 12013707411) (lf 12013707411)) (node (lf 483373) (lf 1144039658134208566) (lf 483373) (lf 483373)) (node (lf 107598678076773038304280612) (lf 140752723771472) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3391835) (lf 7010555471708161441828) (lf 3391835) (lf 3391835))) (node (node (lf 10805764239) (lf 1135001672419295276) (lf 10805764239) (lf 10805764239)) (node (lf 127008023044291) (lf 1035945568885194828) (lf 127008023044291) (lf 127008023044291)) (node (lf 16980484325) (lf 720658413281001486) (lf 16980484325) (lf 16980484325)) (node (lf 102263641554972) (lf 8560289150480558047288) (lf 102263641554972) (lf 102263641554972))) (node (node (lf 2751782949) (lf 125351036895278) (lf 2751782949) (lf 2751782949)) (node (lf 8781587041621250719886) (lf 1135032458745249888) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1040507) (lf 7674674278363839266836) (lf 1040507) (lf 1040507)) (lf 139647037456438)))) (node (node (node (node (lf 1335429) (lf 113258758275150) (lf 1335429) (lf 1335429)) (node (lf 1400875) (lf 963883575726948398) (lf 1400875) (lf 1400875)) (node (lf 6107619411) (lf 1022401787203895308) (lf 6107619411) (lf 6107619411)) (node (lf 141304358887615) (lf 999887088273571862) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1155085) (lf 98962489376796) (lf 1155085) (lf 1155085)) (node (lf 12550824083) (lf 98962489688116) (lf 12550824083) (lf 12550824083)) (node (lf 14564368537) (lf 124809335062566) (lf 14564368537) (lf 14564368537)) (node (lf 3522863) (lf 828759099197292592) (lf 3522863) (lf 3522863))) (node (node (lf 1237015) (lf 7516930076) (lf 1237015) (lf 1237015)) (node (lf 4228341807) (lf 9298086856935755857978) (lf 4228341807) (lf 4228341807)) (node (lf 1908841) (lf 7010438364923710062604) (lf 1908841) (lf 1908841)) (node (lf 3359083) (lf 8191246172719034187814) (lf 3359083) (lf 3359083))) (node (node (lf 999903581216882830) (lf 1135001672419475500) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 14564270279) (lf 963883577471844430) (lf 14564270279) (lf 14564270279)) (node (lf 62129454063665) (lf 990888684574605326) (lf 62129454063665) (lf 62129454063665)) (node (lf 94566926090284) (lf 8560262135479863541828) (lf 94566926090284) (lf 94566926090284)))) (node (node (node (lf 565253) (lf 9060614240) (lf 565253) (lf 565253)) (node (lf 26941055082509) (lf 138546787336238) (lf 26941055082509) (lf 26941055082509)) (node (lf 119311307530389) (lf 1022431474152505358) (lf 119311307530389) (lf 119311307530389)) (node (lf 3547567) (lf 990900779739562006) (lf 3547567) (lf 3547567))) (node (node (lf 9961593105863934074886) (lf 138546787041308) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 828761849185206420) (lf 102260621656118) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 69825498701915) (lf 1022424879901212728) (lf 69825498701915) (lf 69825498701915)) (node (lf 3227973) (lf 891817190561988670) (lf 3227973) (lf 3227973))) (node (node (lf 10268893333) (lf 1144052852273938460) (lf 10268893333) (lf 10268893333)) (node (lf 4765294659) (lf 1035930175722438714) (lf 4765294659) (lf 4765294659)) (node (lf 909387) (lf 7010510422517748121612) (lf 909387) (lf 909387)) (node (lf 3449251) (lf 990896383437815856) (lf 3449251) (lf 3449251))) (node (node (lf 88255274414894044227608580) (lf 9371909854331165917228) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 113263322349706) (lf 1144030862041153620) (lf 113263322349706) (lf 113263322349706)) (node (lf 2056403) (lf 1153043559927758862) (lf 2056403) (lf 2056403)) (node (lf 116557158711342) (lf 999920078051590232) (lf 116557158711342) (lf 116557158711342)))) (node (node (node (lf 598033) (lf 94563100622876) (lf 598033) (lf 598033)) (node (lf 26941189349391) (lf 1135006070465806388) (lf 26941189349391) (lf 26941189349391)) (node (lf 52232775720983) (lf 1022439171270885398) (lf 52232775720983) (lf 52232775720983)) (node (lf 3244303) (lf 6789194537325686030362) (lf 3244303) (lf 3244303))) (node (node (lf 10805715085) (lf 6443073564) (lf 10805715085) (lf 10805715085)) (node (lf 101716906541208) (lf 1035945568885194806) (lf 101716906541208) (lf 101716906541208)) (node (lf 193520556818512) (lf 1022431477910601798) (lf 193520556818512) (lf 193520556818512)) (node (lf 3244369) (lf 140751448309840) (lf 3244369) (lf 3244369))) (node (node (lf 12550627475) (lf 7896017206044386557996) (lf 12550627475) (lf 12550627475)) (node (lf 1026937276495052932) (lf 1135009369001164858) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 2056363) (lf 990906276626694156) (lf 2056363) (lf 2056363)) (node (lf 3539327) (lf 999920075367235632) (lf 3539327) (lf 3539327))) (node (node (lf 56628540203047) (lf 98961147199534) (lf 56628540203047) (lf 56628540203047)) (node (lf 114912858300559) (lf 125351037239386) (lf 114912858300559) (lf 114912858300559)) (node (lf 7986798647) (lf 140748226986004) (lf 7986798647) (lf 7986798647)) (lf 98964972896308))) (node (node (node (lf 1646745) (lf 116553870065692) (lf 1646745) (lf 1646745)) (node (lf 97318323159184) (lf 98963563315252) (lf 97318323159184) (lf 97318323159184)) (node (lf 999917878962176198) (lf 127558583844968) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 3178789) (lf 999920073890840602) (lf 3178789) (lf 3178789))) (node (node (lf 14161207443) (lf 116554273030172) (lf 14161207443) (lf 14161207443)) (node (lf 3959857181) (lf 138546787516470) (lf 3959857181) (lf 3959857181)) (node (lf 1062977070778040516) (lf 124809469722718) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3539291) (lf 7674674287159932289060) (lf 3539291) (lf 3539291))) (node (node (lf 14966595727) (lf 7822257251347178405932) (lf 14966595727) (lf 14966595727)) (node (lf 8486466154191170060422) (lf 6443188300) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1957999) (lf 7010456380421731205134) (lf 1957999) (lf 1957999)) (node (lf 117656804573212) (lf 8191246185913173721150) (lf 117656804573212) (lf 117656804573212))) (node (node (lf 3288670245) (lf 102259682132014) (lf 3288670245) (lf 3288670245)) (node (lf 1712209) (lf 1144040757645852768) (lf 1712209) (lf 1712209)) (node (lf 2089211) (lf 990896381558767636) (lf 2089211) (lf 2089211)) (lf 954865384644313146)))) (node (node (node (node (lf 1335431) (lf 116557293027412) (lf 1335431) (lf 1335431)) (node (lf 3959808043) (lf 1135020364117164078) (lf 3959808043) (lf 3959808043)) (node (lf 14295916739) (lf 1022421578413490188) (lf 14295916739) (lf 14295916739)) (node (lf 1153061709118423230) (lf 7674593214670058078230) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 81000834017446539126980612) (lf 1135006070465789980) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3825639461) (lf 98963563479092) (lf 3825639461) (lf 3825639461)) (node (lf 12765696389844702937114) (lf 855780692867924016) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3473719) (lf 972874287273410608) (lf 3473719) (lf 3473719))) (node (node (lf 84023517546404981246148614) (lf 126450683084828) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 8523341871) (lf 8412670162993851039802) (lf 8523341871) (lf 8523341871)) (node (lf 62129454243881) (lf 7674539165976971395084) (lf 62129454243881) (lf 62129454243881)) (node (lf 3375473) (lf 1153035864956862502) (lf 3375473) (lf 3375473))) (node (node (lf 11208532131) (lf 927836088755142700) (lf 11208532131) (lf 11208532131)) (node (lf 15638012101) (lf 113257214591054) (lf 15638012101) (lf 15638012101)) (node (lf 13577312605488510795824) (lf 8191183109130111352846) (lf 13577312605488510795824) (lf 13577312605488510795824)) (node (lf 1026915282100977708) (lf 1153035867104346182) (lf 1026915282100977708) (lf 1026915282100977708)))) (node (node (node (lf 1613957) (lf 126452897808486) (lf 1613957) (lf 1613957)) (node (lf 97318390292645) (lf 7516979246) (lf 97318390292645) (lf 97318390292645)) (node (lf 121510599237829) (lf 1022413882368851988) (lf 121510599237829) (lf 121510599237829)) (node (lf 3227913) (lf 1153035863883120662) (lf 3227913) (lf 3227913))) (node (node (lf 927820697673220230) (lf 954865381221548060) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 34638441930775) (lf 1135009369000722486) (lf 34638441930775) (lf 34638441930775)) (node (lf 52232909938767) (lf 1022425979815510078) (lf 52232909938767) (lf 52232909938767)) (node (lf 3260743) (lf 999903581619077182) (lf 3260743) (lf 3260743))) (node (node (lf 10805780629) (lf 954857684640055340) (lf 10805780629) (lf 10805780629)) (node (lf 13624729795) (lf 1026922976333529146) (lf 13624729795) (lf 13624729795)) (node (lf 109412288176133264657432618) (lf 7674638245168773726220) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3391869) (lf 990899681972748336) (lf 3391869) (lf 3391869))) (node (node (lf 125906229436579) (lf 1144008871808548908) (lf 125906229436579) (lf 125906229436579)) (node (lf 100344827885064449117683724) (lf 1026938369496268886) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1728691) (lf 6789095454835348815892) (lf 1728691) (lf 1728691)) (lf 8926265390))) (node (node (node (lf 1187975) (lf 94564040146972) (lf 1187975) (lf 1187975)) (node (lf 34637770711055) (lf 837768492777685044) (lf 34637770711055) (lf 34637770711055)) (node (lf 103367511432038939215151174) (lf 124809334964250) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3195157) (lf 8191147086930162090010) (lf 3195157) (lf 3195157))) (node (node (lf 14027071633) (lf 138546787221532) (lf 14027071633) (lf 14027071633)) (node (lf 105015911211163) (lf 7516930102) (lf 105015911211163) (lf 105015911211163)) (node (lf 1876195) (lf 1044959921408114758) (lf 1876195) (lf 1876195)) (node (lf 3424599) (lf 122060555944030) (lf 3424599) (lf 3424599))) (node (node (lf 1946378261) (lf 8486313016404165951532) (lf 1946378261) (lf 1946378261)) (node (lf 56630687948871) (lf 113256140750924) (lf 56630687948871) (lf 56630687948871)) (node (lf 7584194661) (lf 140752253452300) (lf 7584194661) (lf 7584194661)) (node (lf 8925855772) (lf 7674701319752812838968) (lf 8925855772) (lf 8925855772))) (node (node (lf 88859811120685952419553286) (lf 98962489376814) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 122609573945487) (lf 139646433230938) (lf 122609573945487) (lf 122609573945487)) (node (lf 17248755897) (lf 7010510426915794632724) (lf 17248755897) (lf 17248755897)) (lf 117656670355510))) (node (node (node (lf 1006739467) (lf 125351036829724) (lf 1006739467) (lf 1006739467)) (node (lf 11879645328) (lf 927840486801653812) (lf 11879645328) (lf 11879645328)) (node (lf 999917328870719638) (lf 1022413883442593828) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3309861) (lf 828752502127525924) (lf 3309861) (lf 3309861))) (node (node (lf 1220629) (lf 116555749425180) (lf 1220629) (lf 1220629)) (node (lf 434221) (lf 954865381221695546) (lf 434221) (lf 434221)) (node (lf 1892455) (lf 1044959923018727518) (lf 1892455) (lf 1892455)) (node (lf 3473761) (lf 7010555472807673069606) (lf 3473761) (lf 3473761))) (node (node (lf 14966546583) (lf 8412553061706957799468) (lf 14966546583) (lf 14966546583)) (node (lf 4899528773) (lf 7516979276) (lf 4899528773) (lf 4899528773)) (node (lf 7584210991) (lf 828750301896310798) (lf 7584210991) (lf 7584210991)) (node (lf 126452897726492) (lf 8191291221909447508030) (lf 126452897726492) (lf 126452897726492))) (node (node (lf 7046832169) (lf 102260621656110) (lf 7046832169) (lf 7046832169)) (node (lf 62128917192781) (lf 9298194966416557129828) (lf 62128917192781) (lf 62128917192781)) (node (lf 141304224653533) (lf 990906277163565076) (lf 141304224653533) (lf 141304224653533)) (lf 1026922978548154426))))))
set_option maxRecDepth 524288 in
private def p28383 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x441e2a98551012a411a882c02b00460eda881c4df09f2179410690f0a1f743ec880c04f08f943fe27285530396093a5ffc4db09ba2ffa87ec3a907f20f526d4cda904b63c52762c48f0bcd3a0e76284eb1d0542ce01383b5216543ee23e847906820dd287cc41d089543de1da80bd012943d60a38198a1e7124c23d50f18bc617940a482d6a1df10e42e050ed892611f2875c063003e072a874cda71efe0f2c7bb50e789ba16142eb81d70a09439634982628d1b1c9c34650e3875a3f1a870c15d18b1437e01d803d1fad43767218dc702ba349286dcdd71a66057472850d9882e130424e46d18e4e1b4286bc31f06321ec286ac4c10c15434e23485c0a1a3019c0cc50cf85321702864c26b2191433614282cd05891a3e3a6868e993707bc64d50b7a16e0172865c05d216e0282864c21904c51bb6376874d0df6134a863c6c307791c4638887370d9d431624784768e131c9c384465380821ce432980b2a1871604281463f8e6a18fc02e47438e0e1cdc3a150c188da11c40ca50bf8dc6199e39c8666a17b1c4c37950a9828a42a2397c7410e5e16ca85dc3cb2173116c405465f8e76197a85bc6490c792f36072811c97372f3425984b5096e2e6a5e6d0b7175212fc5e650b78982130c5c84bc3973a13145de4ba1978612e45d04b8f897612f45c750b597fa2f742608bcaa1670ddc1fa50b1858e1d4434ec7370d3942be1828962a15b172c398c7370e6216ca855c7390ca5192639d8648a153037403d50a781be01ea852c30305e6298a5dfc4b7177d428e0a290a181be0662320c05d0c821b9a84fc0dd213b05140cc467b8e6a19ea84dc0d500f542660a4807aa12f0d0419c8446a12b1aac35986f6a12717dc2c6861ca12317cc191874a970f2e1c37646df8e6e1b7a369c7030da5423e35986aaa11b0e8423e508b8d3e1c4e3938712a11309ac1325087882e12cc24d508581c2103c03c8280a107159481750818e7a1b2e3a686caa0471374811507f8b9e1604305507d86be140a83dc5190b3541e6320805c8d4f1be4353473f882e118238dc57b0c1514fe38d853e8c6318c439f504987f6167a81ac5f1075615ac81a46398be21c0431c9048a0bf417c36f50778b7e112231cc6ed0c1618e42d2873d0bf941d63a686eca09317c424f849d0a6e4122839c31b1d7d18462f78610a0e3161c3084fd58bf23f523a5c5d30c1d1c062f6874b0e9e18e4318873d0dde41c231ac6350e0141c624f849d0a5e16a42fe506f8af6174c305506d8dda18e4835c6fb09ad41a62558fb8a0cf05846a8506583ae0c6c7895063883e1084017427d8bf20ca4311427984fa01c413c5061815a0fc2306c5890bde174c193860ca0bf1cdc3a8505d876a0ecc017505b8bde173c2c0860c8a0f1374283505989c2163c1b885148e33082410184f883cb138427281e48e2f18e438b853e8d2314fc13187190e821a4237ac6350de9415e2b59055898617bc82a85fd0e7a18e4376874b1fa1415626183ad0b0e17bc2d285a90c16102c24d50538e821bba828c60b0817102c377504f8ae60932826c2710b35412e8148750a09316b4305504789c6139401750458ba2131430550438e8a1b1e39386c6a083055c0ac802ea07f166c81ec73f0e821c8281dcfc50e3d40e62b290250b361a3c3a6871ea06f0eac2f790358e9e18c4377874b0c721cf42fe85a9093540ce2bd90318bde1832817c2710b3d40b626f856f09f1405626f85711ff11a5e80a874a8c6f18dc34b46338bde184c3a886330d3a087c144901f20570ccc16246938d2640a639b8710a04f087c1315025843209b41314fc99f9214fa811c35f0a0d408606c827ea03f184c8098262a03b14c429e859f04ae0f5280dc21f05120b6a305c5ef0c15406624d83c10d871bb43a686c2a02f1bb480ac74d0e791a563938694a0271a54393875283c701340f15011807203bc086500f80ba1a94320c71d0c81403619c8374a01700f4101819f0395402606e819881e3013410281e281df03c407785c0a00f0a3c171500588ce1702801d0031d2e0804752500383fa07fc7594ff38a160e647f9500189c214342ad4fff833e07227fec205040609327fdcffb1d920e1c76a4ffb871e0e2c7614ff98bf2088c2ad4ff3809a3fca7fbc0ed02193fd6076814102193fce0f3802d06ed3fc6027839900f53fbe77485971dad3fb62708feb8bee17027f4c2b905ad3f9e07682b10219029601c80a48cf31cec33c4fe5840601340cf81e69fc7036406d8e9c9fc3013410281e89fbf088c129824d05d2022406c80a69fbb17d42b786029fb70e8c03d4be580de12624e7c9cf17c93f662f782890ba60b6c354860c9f873f342694b878e9a1bea205c6310e9d101e203807308152bc61b5802e954f0fe426b49cf925a2bc40a5815116a217e45538305139e088c1744af1925a2bc41788b5095e330244968aa7096e17bc7e1831315e21d3c31886ef093e0eac5c34aa7851e0c045534fd7851e0ae227bc4df09ed3f5617385470c0d3f4e33587350cad3f462f78587075a182c2d6849a8d6318dc3584fcf873a178a7e6cfc50df52bc62f7860f0ba62bc2354c74f0e821aa27e5c58914911b5632987390da93f0e2fc8fc305c53f263a087189f8f17c420a849a9f8b1d343a54fc38446273c182892c9f8312e41d4835f07a53efe03780750501) (q (ReplayFast.packedGroup 6 0xa3c17485530b8107560ea8628a38b050c08a51c384460b9a217c29705d1104e209842ea383035c05551bf820246f632f8668a377163c2ad51b9819e02aa8dbc5890c2546d61fc8b70a36707ec83c51b185ce153c30e51998ad246628d7c64d0cc546b61788305130546ae037827e8dcf41e437351a98b1228fa8d3c26b1d4d1b9e373848aa34b074413342c7859a0a141634b09962a0fe458451a385e224ca8d0c48122b1467e037810e9fbf16247ef519d8b1e0dc4287519b8b1218428bdd17b0c0546661a384f294ff29dc1fc8a7ea2170a3c8859006a32f082c13f5195a2160ba28c9c53b09354646043802ea31f0a3c174518d838a13e28c5c1d704c5412e82590e6a3130a3c17247018e02183a80dc58b2035461e11482e6a30b145c28851838c7e195a8c0c1d71e2945fe2ac8250a2fb081c0f4517b8a8218728bcc41d089145de037840ea2eb0a3c15a51738cbe18ea8b8c1c50ae213f28b7c52f0bf945b614785c0a2d71bd43aa860ea2d31d3c31885fca2cf159c2e185fca2cb088c8035163844e45861149062a2bf06ec126515d867a0d428adc58d0c351b5e35986d6a2b3145c2f15157804a0a628aac5730c05454e291914ea2a31bd424e514f8a1e144c2a0914b8e32452c0f1514d8346071a8a5c19f09f143fe19c83728db7446c1fc90ff0e8d10b61a3842d077a1b1c36d51498b1a0e5c1d2850ea28f107422351458a4a143a767ced71d9e0f2c6c551438412078a8a0c14105ad44fe0d381e2a27b03bc156810ca277414c24d51398b8a446a89bc3490d5a017289ac74f20a6438a899c56f0c0116ce37a85b2a26315bc27b4f85868e3e12897c5e3225b0854295512b8a9e0b9a894c21105ad449e31e868b03b1117e22f86df0de144960a0810ca06f03bc08650258ad240927c2d0371f8d38d671a845b1f09448e1a3848308261724216512187561c7288fc42d0dba1c2a88ec4a70c01446e2b585fc8e6b0fe439a51198ad6430c88bd0170bf9445636886f2a1ff18d426950d98eaa432e31a84d6a187105c859c3ab093542a68719087a0ea1bec26a507d842614aa81cc3ad093540de21686d90de140961a384eca03f087c16d501d8b22186a367c6cf0dbe117a80dc2190a7d0fb62a683eca0330ce41bb46298c5218ba7e3c3ab1f8d404601890ca9fcf162c80e4fdf8bde407a7ecc5f1203118ce19286329fa317e47ef4fc189be43fa5e6c01b21651d3613690388e9704fc80847418baa41f239dc561206d1ce62618fd08e6f0c8c7ec47358b063f02399c04317991cb626e90c28e4f084485447258bde436238ec5f1210d1c3609d82d68e0f15fc81247058642406a381c5ef0e951be60a08fe689db136c276410180660402281c4dd0a0506ce01a81b2836b00d40da41b1806a06c21a5c03706950d2601b8348869b00dc1a6409f8062027a04dc03101350276018809c814300c4050411f8086047a08ec0430239048602181208237010c08d410580660412058c041016102d602080b48167010405940b9808202e205bc041016d076e02281da83bb01140ee41d9808a0762083c033020d06de01a81b683bf01140ef41038066040a1b1c04706c50d96023836486c3011c1b0460f8bde183a282c4dd0a0919d63a086748d8b1d0436246ef8e821c12321c74d0c851afe3a6870c8c5b1c7431646898e3a1a2233ec71d0cf9193638e864c8cb31c7432c46bd8e3a1afa35bc7350d6d1a1e39a86868cd71cd433546618e6a1982359c7350d791a8635986a08dc31c0c37046dd8e061b72364c7030d9114fe393853e8dd71c9c392469b8e6e1a6a36cc7370db11ae639b87068d5b1ab435c46c18d5a1baa35ac6ad0d811a6637c86988d171be4345467f8df219fa315c73b0c551a0e39d86b48c531ce431446458e721a0a2d9c7330b65190e39685b280bb191402e463d8c86017231dc63d00b918be31d805c802318bc008462d8c5a0042315c62b00211aae35586b30eae184a251c74f0e821bbc25150718bde41c216dc5f305b517f62f685fc8c2717bc309449f8be2127a251c5f10945126e2f8849a893b17c424e44a18be21282277c4db09dd13c626d84f089e7136c27951138406078a38cc4df0e314036027900ca09f088c82750458b0e4112803c5f9200d3ffe1018ffe9feb00ec7fa4ff384123fca7fbc03b1fed3f8e06b8fe283cf01340f341eb809a07aa1bbc04f06ed0dee027837a86eb013c1ba4373809e0dca1bcc04f06f1187e2fb861e8c3b17dc30e46218bee188230dc5f70c35188e2fb862283d301340f441c9807a0722175c5f905d518162fa8604815300e405440a78072029a0d5c4e503550d0e2718342822700ec089410f8076043a086c03b021902fe02480be8a2b138428a4129809604a2055c0390155044601d8110822b00ec08a44f989be13e227dc4df09f5144e27085128a231384288450f89c2143a0e3c03d038d073e01e81ce839700f40e541cd807a07321a9c03f06a50d4601f835086af00fc1ab4355807e0d521acc03f06b10b8e2fc82e285cb17e417242e78bf20b9a174c5f905d113f626f84fc8c0f17d430346038bea180a300c5f50c0143ae01e90ea83cb01340f246298c520042888d11104de09c44a55111949a09ac4e9510f86ee138c1a085c0a21b170407e9106a217154c11482270b8244262118425005d) (ReplayFast.packedGroup 6 0x21ec194922b0c46187c2bb85910c4a21d443e8885075a12d41fe85610bfa1d143a386d10c6a0f4c269835b090211da92cce9d1d720cc4755524186b60fdc1f545778aee188a91dc37108ed43562e890d48c7318e443e52318ae2094231cd2310af648ec305874f0c6218e444287530dd61b1c43983ff0ac6167c1348271109e15cc1118251012e49041e0525781120b9a92ac28f0565494e18e9030a4a30a4c07782b8a09b1594826524fa2ba0d4419c8476a49b1c2437944ed89da0ef4364870a9f9f0d641cf8fcea45748ac43e5247873e0d4a921c5230bd148ae9218887248e2214926887b10e6493c25a88750b2209f4915524fa48e22142e185c710da21ec441856110fe16a485983ab07fe1bcc36383bd060e0d148b8884ea49b493492188870c32491c44285c310fe137c2e3886d0b8a21dc2fb875f0ec20bcc438828f0b82458c171524da486221c92492472486221c266887510e612ac1fc84071f61492e2558ee2a48f490c44392470a8215cc439884f11060ffc312861b04f209c47a884cd080d49260d98882a48f490c44386250c0549163648728a48721cc2d285a910f612dc85986f50eaa1c6c4415241875621ea91fc57b0ac60ffc2cc523d863a21ba91dc4b710f545862df8f1f22c20ba291ad2350ea548e61478fd7056605040875237838a15c4126522f8dde1c8231cc6392236171c184922b245e21b239dc57b096e1cec3055233888a0aea31cd2330c7221ec17e89fe8c7348cc2b0857b096e18e44fb815110e548ce2b092330bfa171c4eb52358dd6166a919c309245d48c62e9886ea45f0a3c183886f109e174c18e822305d2052c380887aa45b40ec30551d989764762915c2f310e146362b8918ca21717e488552298b8a17f2913c9cf17e5489638a86a1059144fe293913f0a29488e203840f01aa0fd2091c0290046048c8e7521981de3ba2905c2a3036104ee09d80f7825203d607b80f50b8148261b0865b8d6a196a8f6c4411dd146ae6b0862e9e3f0a5411382e89dd304fc0874e898ae213e26b0c66702351a66014802502b50fce1d1840e87db0fb41f9463d8b1a188a13ac63d0d3209d2356c31f062e0c6c56041b39ac206cc77346478692077635686508367191c0d9826f203a42320d9cd611d1206cc1e2864722b60de40ee840d01c203547a383d11b3106ce6b081b307fe3c7c76b4e8980e601e413f8ea68cab038420741b39ac219540d94e3f81b6103232acea701b209fc10982110bc906ce6b081b308063a9c76b901d240d06ce6b08e3f036634cc32a8d8a9cf701d48d5467b8236003c0ec465580fe02cc32a8649013e08b413c41b39ac234cc069827f04220814105821303da09e41168d611dd23a2474a8eb50366192c04f807d010202fc7288591030218820d9c67b0d0e06740d94e3f9d4e35863239209203a187c91180dd01a2456c03983791c7e0ffc1fe80d7018205ac9058e7b1eb635841388db7010647b48e9520b8c3e191c904901d24460374068915b00e60de471f83fd01ae186c2a4908d04de482c90c4e3f9f6636c47a88f9f04de0f4450b845d02e238fa911d0f5213a179a910c27f0422084c2f5521f842209fa90ec39906f1486e0398198a4333d6c7aa921389a23d42904d01d01be103403b8198a11b423425984b91431423651384b5142d191e80e861f2412191c06f8171081a0e5484646478c8e09bc30f901d24323ecc1949213096a27fc178887aa433191c137861f203a0ff4909c87506520bc44fc4fbd8b2e3ef2904cf1f0c8e09bc80e8ed7141b0ff41ff8a0c9e3f4074203465380f201c420646478c3e40740ee920724123d541d0840d01be3a9a0eed21303ba100c32341dd8c3e484c90c8279045a0c4c30d857703ba0ffc2b18ed70b3e0374395827f0d6207b41058205066a3bec78f829f02d605d40ce81b11cea36c433b80830ca548661fe8647a42e3b5a0eed21303ba485c77141dda42e3b9c76b921704f208b420084d11dba077413f80d901a634cc6c5807f013e194c32341dd80ea07b410882130416081475a8ee91d123a5401a819d008a486431d862f0cf219140d9c1b30362146416681dca43304c40968dd71c3603ac8ef521781ba09fc90ac0750331484e8ad901d0c36152430f8f5b1ea23a9c1fe84d11eaa482c908c0d721e9482e0a38f590bee3514905816b1cc205746f5920f88824836077810ea417051c476819910ea01c40f488a703ae3c1a81fc561207d48262408ea701be05c4206839508f9481e070840d00f209fa902c5730c0d480e0fc8035008604b483c5201886a17028ffc0f90b8147f60728102a3f7068c0e551f9855e0432332c64b013d193e02c805700b606c433f86650c9e47de0808009013547c602c80570016003c8f851f588a212628f9c0ed021d47c604d91af020547be073815d020547b68f2809ea3d7290c2618a30a3d3022405351e780fe02cc04e91e58c9219528f1c101237a0472204c06f0811478603f80b4a3bf11040874af1a212473c23b812715e1477610581caa07f40fc2fe51bba0ba46ea8edc20d03911c0625b8700a3b312dc51351d7897613045eb51d5818a3a728e9c083016547460638d7ca39f442423c51cd8b7e11e280cc3932031472e0ce81b0a393090c0e44bd185da0bfc1808854977f2f445df8bc4a38f436430846298bf2))) (q (q (ReplayFast.packedGroup 6 0x3ac09446218b221882999c0ed23bd005600a801d00f54cc60d182988027004c00d807aa65f0aac2e051f78c9247da996c33b06a54cae0238337226d4ca615581caa64f044415685c0a64b0ce480c83732647163c2885321811602342ad531f89ea0d4a98ec25f016149ee101927aa6370f2c059531984b602c297ec03325f94c5e0198133071a4bf298ac3370a020d8a04fc07f0776027a989c03901ae01ea988c3a1081d4c3e1bf833706c20d2434186baa61b1644311530b898e40721f3c33d06ad0f861f083e70ab54c1622d811ca5f7039c1518100a36700d40978043072246ca978c37906f601cc01380bea3bf050c8ef4be580e62f92971c215041a13e2958c41d091e112a957c39307ca43fa7edc0e11fb54a6e04180b0a46b093412990b781b2029a7e0c2ed11753206047904698834a6c48e4c3d80be09fa531cc3d19020a9462046658ae6154c2de866514c64b8c97882b494c7154c97d8fc08ccb15cc2a986070b7a137c2718665049a094c63080d916de31dc5318c6b25c247a461d82b918b20a940af92ae94c719942b98553049a094c06c8b6f243e31dc63084eb0aa64bec2de84df18ce0acc14f889905e23f445314b6f842609fa332c5730c0619941218c6516de31dc2ee923496df2dbc6358665048631942b986030aa64bec85b92358666319a868c59718dd42de1c581ff006e138495285df26160a6c1588c711fca30ec21586d718c6057c0228c5901124c14082866320f203040534b6f8cca090c63285730c06189426f84e109c60d4c1cf839b072631dc6378c6d1fca165c6318501244d19962b986030c0e154c26f84e109c608b41288c1923ba082c9868665056217742ef8c3b18ee31c47f281630722318c36b8c6b06a60e6c1c98c6f216e31b4280891f07fe24b236bc5bb068a10ac22592b08ccb15cc2a9825104d23064301862525f6181c2dd85bd09be138411682b518ce4c3c63885e90a2e41f48688399073e0e8c1be8c6d18d631bc19b83bb01961b5c5b78c4925e603ac2149047069201f435b866496df045c22d847b16de2dd45b68b710af248d483f530f89be138c2ed92f50882050c63b8c6b25e6043c1c58201189203b40218c5902c24c3c325930725ca31ba987c031261218fa986c5bd26160ad4633812d026a3124638844125e54c2e15885df187604cc6385309818209fa983c3bb01960282982c0e301ca411c0258c48a6070a840988100a60304ac072811aa5cb0e8432a4c9ba5ca334c1c38cea98fb31f464d8c8aa5ff0a948e552fda0f2198c08152fb807a00e412952f98102026a8eec4df09ca477297bc07724354bd61ce8352a5e704dc075810ea5e34bb409f900904a14bbe09f8198987b0a8414f8c3ca5db04fc975c0d703314ba6633833318c931f60fd81f518f94b9e01b803519054b961c7838b199542de63b8c19187631bc6318c710062058c06580a1008a07d409990b6a3ef197c8fb52e3828a066406e80d704a14b862228356a5bf034c13f52dd8036017c05352db85624a92618c045008230c296cc087017d4b5e7fe81e684eb165c13a52b7872e4ada96acc7118ea134463752d38cda0472968cce7259f165c65652cd827e045236bc4550dad4b2e0768112a5933fdc0309296a50704dc94152358abe48d2952c4df09ca4a92963c4eb18d54b16195818ca587011c0218c4ea583008c08652bf8b761384271847b08f20f641ba52bd89be139410781caa57731ac2158c70893b12cc20b849ca573137c271843f06a94ade27084e308da0dda13ac25b04e91d963b2876900f51d7e3af876100f54ad61cd8352a52f00ec94b52b382820452958c4df09c223fc47e851911f54abe26f84e1113a226c28c8898a5530e6c95150d189be138403280630a553f068688fc125524ab60cc92aba52a17a294cc31925314aa67e090f4a537247c28c8920a1a34a6c0a290d0a54f0e541fa52a5841a072a951c0db081d2f0e3048b9b17854a8626f84e122594a7e26f84e10a554a7666e8cf308b6315a94dcfc121394a6618e8ab8a52f03b40449046a52b137c270929380ee01d42954fc180e2037406b8fc0a52301c40cc528f88824712946c3a3251703842065289898212dc5944641964e12ec59a44898c82122236bc38d09a20f241b086d708094a1e0d38298a50b15c427b528381d60432940c4750b8149fe10381e6a4fb03ac09b8128a4f7067c0e3527981b2029293bc295044e0b8a93ac13f021949ce28a91430a1d49c627e820f09ed49be0a18ff6a4db012c0248196a4d7037487a5269868e13b2933c5d32061499610681cea4c30614174525f8cb219ca3a0c41d0b8115de2bb88828c7313743a0457790f6497c2bb8639110e164443a84b510f9497e2bb84b10c7209f4443457790fa15dc2088639110e48ac92f88750afa0ff493088850c4a4554427856504e2167c3909263a0a640e2930c5610bfa405c81c525f8c72221c92ec591099a09f292dc5910c4a133430d46438dd641322bbd25b110a15842bb887910f6497429d887d082e17c491584b30bfa1cf483a849d029618a4436886f050a1764321525da4b622142b0887b0aee21e420b922b10fa12cc2fe90170935496e2fc925b22aa213c13c82711966170414782ff10d9496e31c8625110d15de31c8887099615da865c5fd21961d1a2bbc639110e) (ReplayFast.packedGroup 6 0x2182828d0511f8d51b62538606a8d71bd47e35469928a270ca33c26b147d519618482f11689513e06b909c94c351445304aa1a89e2a841808922a8c70c1c1828922a3271cc48299192a2d713048b58724a8c31624818545fa2ce2472a2ec40b2071516e0ca8191011e02faa2cd45915420bfc4e2545986060c1c4ad5457873211f2a2ac3171485514e265861ea8a30bb41788896a89f0c24a26c303112d512e265827c928b09c41378944a893063430c818ea37f039409591bea61b133498654478122501268cc1631a3151169e39272a8870ca48b2544185e250fe1778860a87b0ca49b9543b8b1a143a9e8c26f27a150e61ce8358a86f1bac37f54358ade13f2a18c26f286150ce1fc84b50dda3f1aa18c57f0b3d50be01f803d09f950b625a90e29f0b10547c2542b80be00baa14c19f049d509e18183091141509699080a89f13165c7c453db8a2e4f6aa11c31b10e150860ae8d2ca83f273428c89d0a83b162c29f500fa01e0b42a0dc04d009e1452a0cc559049d1a260ec86890cd92b7e18d8adea82f27841358960a82b26f41358a34a8270eac1e0470783ae1c1aa08c3311d7946fe8df811aa34b163431e851106264692464c3091191503e0778112a19f00ac01690cea81b0fec9bf5245a48a0ef2917c5c90ac648bc8124595868e172426d83ab0ac61c24363853f204a16541de540b8e2618e2a04c3471e7d1a4e2be8692a80f02240ad540581f6056a349c3fb0b31141613186930a09500e08b847ea30b1a5437582630b3607448c241ab852206aaa00c58d0a214ffe1ce8350835708840d553fd87e24fee2a2855904a54fe601e803904950ee61dc859ea7eb13f49fa84f8a7ef0bc41778868a7eb0e7c1a853f38ac6157c5c253f1865e3af29f7c3cd1e714fb66f18e5902ba34ea9f5c1bb04a54fa657b826f13e54f9e0a091f2a7cb088c8c750498afa41229f1cde71cba05746a053dd8b920d1c9ee84a1882a0eac25053e1a642029a9efd2350112094a917d22f0b354f7692684f2a7b70b2c2f453d981b202aa9ebc33b06ad4dc69b882e8a7ab4f2c9e9c305060225929e8c57f0b354f3e2918510a79b390c0b08d24a79722849e1c2ff10d54ef69e193bd13a94f266f88e6502ba352a088c14302214f1e027836f005d1afe35f871ea78b084c14053c384e209ac52753c1882a12829dfc04b009206529dec26f129949c627e9271038d3d4e7a98de708563cfa9ddc31d24cd44ee86a8417098244ec3a753b9811202a29dbd04d276b1c5c38f53b3851e4ecc0768fd723b60ad29d9c28f2472072403a820d021e0ad29d8c21f0512075c34fc2c504c61a5434f515f8442457a9d7c0bb07d94eb62b385c309dd4c662bf9318835706ec0d550e583ae43949be53ab86020bfc42d507b84de41ea9d4c025044248d292bc0a90116495a9bec51921cd1b5e24086d6a37713848dd4af189922bc28cac5f9232945a62b09168a6570dfc99546a7825a1a9a993c141264d30f60318c3ca21f013c8874fd987563f62319c5890c654c662b0937ca513020c98c4641a5121902091c06902453e162e48f848e9b15fc3a652678af6499a083c131020d429e02590a6a5f704c497d531b818e4c6a98ac38b26294c961c99324a60b04bc982409f818e027a97fc1ef25fd479e06191e6a41707e4905539981b24e629c2c39927094ca61069328a63f0e7c98f535784124d5a8e5c1ef239518e62c18638a3c3030c8f051c9841647228eac0c723a9474606691d08e6704ac399472d8b9e1cb29d3c20503cd1c162f987048df300ec37c48718aee21c29d2c13f23e54b6606792d8a5730e7495c50ff872643fa806c39320193ffe01e8ffea2d345a4933538385264e0a9d1c2f111f14e860a8849ea73f130c24f539d8816184a9cdc4cb0c7942661089098a733082c1218280a72f0504906539581b602aa9c9c39507b20de221ec43d0b814e460148128a71f13dc0e4434b80f201cc13f41dd899211f2050c05b00aa02840ee834a816b003405a46b78a8a0fc21a4c10f022a008c00a81c10149001e01b86b70c7e001c1a446d581b23ea2202c6d5080947c62a7855907e9193e8f8864e820f0a8c083538d81b647a29c5c5410a9e09329c4c0df21e93f6e1098fda8123024c048855aa70f037c20753858a120f6c1ba5383852200ba889c19f2225429e09c90a6a2db17e48b6538185220a4c82e537f87520ef29bec26f0b354dee1ca8374a6bb474c074935ca6f315fc132537789ba15e438b53758ade181a9b9d00726e3151c303536fa08e0ce42e08295005d4db63a2870909e50d5627184df06a94dae7e1871aa6d3035c7d4c08901493e8611280948e6f087c39b4db39b663ea41e58fa0a66f0e1c19b83c9266d47f609591fc8d4f0b44353811aa6cf0dcc9918376a52301d494842418482156a9b2c19d03b14d8e1cb807aa637020c98d51ff81b6029a12ac3cd016503ee07d91fe8497092c2a38254a6c30f74206535f853604129aecfd302354d6e0a39312a6b31b0424553578a16079a9aac39906ed4d4e0e3928503954d4606b80a6a69f035c052534d86720e4c1a8534b873a12629a4c0cb077602729a3c4c726194d161c08360a687085403d46a78d4e19ba9a0c54507e94cfe06183bb079a479a99ec07f018602ca99dc39706e54ce604380cf014d4cde22e8360a66b)) (q (ReplayFast.packedGroup 6 0x426ea38910a9f4b12a47714f9f8742426a772c31f04de3cea35bc5410d6d3a4e2b8852309f11f0e13582710f8536c605f818c929b123c2f147fd93aa0ffc2b484ff0a3215e42cc8723205225323fdcee51d251fe62a093408e3b1c743fe47f79b620f447cf47f19f663e941e58db68e3b1fdc24087fb1006017c027804900ca1fc420783ff07da1fcc25a84d3075a013c02586fd20a640e438e841108fe1fe2a84c05f00ca103aa01d0530c6242cc2d4911a8fef1fec40187fd096212043fb94030ff11fde3fb84c90fe5500e3f883ff0dda44823fbc7fd096212043fb848f0ff2500c26986fd20a64eb43fd540387fa200a9e0c74f215318c48b347f78ffa12c424087f721521fea9b1c519119148962c6941a9dcb3b942808ecc840f081c0f1514ba29612ec2608bdaa2972f2425b8bc0a113086484450cd8ba60c74866502b8ae206f49d450278096013c23f4815902e205401750238b9e075c30683270ea61d44389869d28064f0238ad3cf0ae2148c8a546a189a23ae231bc04f26c5162e2c58289062a17640eb90230e2a18dc3508539a056409a133cd4f02c637da05ac05d0c7e1ad432b80b506c50986133853904c1326627281eb1931141e9128506aa0f0e541bb50238baa408a28ac4e106e2163ca4d85c10a2a03d49435505862e3ceaa81c565276d0fce06d83f2aa030c8c93354ff841e0722a7ec295044e0baaa7dc34f0899408e2c19022a73f0eb49cf442f82264b2c21754f9811200baa7bc589063e184aa7ac191011e06525add4bd119e0c245ad54f3807a00ec15b4ba197362e82a78c2b3272e0ae2a77c3ff0ac650c25a0c56707f22d024a6c94d12e2439c4e854ed87320dd2a75c327212127ae18e831f13d5190e1b583ea83ab190c3a941d383a60752a74c31d0e05466e18f919a8827120c20942338a7a08caa0ec21f283910c620a8347086141c62619070a8070b241ad9402a087157c1a390432271431e2af834707563f1c1ff90c68e63174c39854e78af61842589cb132235410e821940ca9cb0ff4a18540ba8161bcaa71c36d24e54e761b5847e8e4b13049ce8724a9c315f42bf8a208787136c9da423384660f0aa6fc4071dad4d0e7e3924d23314c2e312930aa22f16441f550cb87d641261cb83769fb309bc8244b55868a111a5a9c56b0b5a169488b90b296a31bf437d90531f8a52742d6860e9683170c8654b3781ba0a02596d1af23f92c4e81e9430960f0e8c9a148c991922d024c0c56d01323f62464cb51166e2c1c5a98b131192260459691210dea1d5455e925b16a9535e312901ca233133480e4b53960e23244c08b2d09720fe459b91210de61bd483a86eb0eaa1bec82284d316aa120431285e30a2e2d442b194c0957b12ec2e8871a919323245a94a05897e44624c0cb41140a26045aa94d7157a12f42e9860b16a21d5431a84bd29bb0ff426b4a05940a2cdaa6dc39b2445536614285cd0e5d281658984c929b22d0455e8609063a12dc502832b16a209bc79c92171d7d53664c08b54a4a7174c9294b49883a123c23c49819682260458345fd8b5217f2532c625036526065a884cb0366281413794d70ac60ffc2cf87210d8a18c45a883ff0ac62cdc1d583bd068a26043128b5293030c1c8b3830313022d248b88a64a9af2d442bf8a04a9ab12dc24f840b0e0519ee33586870cf5534e03f80b0a9a30e7401f804901a64262a67cf551bd610ac7a054cd860224da339c0a9277208a4174462d804601bc08645b38be2448420b85b282a718b43398152a75b105c25f90388e874eb43a19166a9970bc4a64c2ef10d54bf607292fca7ef0bcc9fb5289818a4a22091c061024546662e49198a783173c9e050258b9240929f9c56127e54ca60d19328a35701148d5536f809e4dbaa2dd45b01a60652a62c56929891a4610f8690a98f06940f5542f8ade50baa62c34729870fe49bf54c18afa0ff42cc54bf868a145c89851e381ca478a824c563209152f617882f3126d52ee5fc84b717d152e617882ed112952de11081e2a96b0bc4176889ea9670ce41a954b18b5e42caa57c3fd0b3d52b61ff85630b3d52ae2bd859897170ff45c54aa7897a2a9aa54c04500860b22279c34509e5529e2f98589043e14faa52c4c92475528e0dd93a8a467071491991708e630a242f984b7082a1cc2a50c3ff09ad2d861fe83ff16c129b61ff8a6ca92f0cac0c9545da92e130ca2e549f868a113217bd49f12c20bdc433549f85ea0be444e549d896e42caa4dc37108fd526625e83fd09a5525e2c384c30c25525611f82450ab5524e0df84fc8e6f162439b5231844648c2a1ec4a7287952461a2937ea91f0a3c8ca53c7a78e1452a46c5610bf948e614782b901da48e2a45c36b068552262bd85871749453e025804903191aae27b934d229d0b6e35582daa12315ec8b44731a122464c3a885330e61521e10481e8a90b1624a41c7252903102c86a547f8af64352048c09102b5464e2f8860b0ea2464c3a7535181124d42a3ec26d0b3551ee39886f1093550761d6941ca8f306b411e54778a9e09429e0c5810a0d45be829863122de4f02a3ad11721c529f65398a9f07f629f2a39c39b07d5462e10c826b2315519e1389466a8e300f401d82b8845708ac2ad546f86e2163c9395463863e51824e2d46313891a4626e858503ae1a424e2c9c50612) (ReplayFast.packedGroup 6 0x3446108c35224e01fc04d815d18ba059ca96816d189a334457c862307e20b0c3e587ed19a5291e4ea8c911fd2328c0f887c90cf229640228a47006605ac62e817102ea313461a812b23064a22893c4df09ca08b411b91db19053fa684f8c6a94b3332c26f84e5019a031c0658ca3186a30848e48a59190608b497f47c993aa19a407f8033192201143e48c4d0256449c8ee863b24ea332c0658fe9184149d664887c9189a04ac8938033008a19a48ee863b0182039493a92a31842032490f8ca2a4eb19a41d0839524ea33327f4c5bd09be13940668ca318d608448e481451fd149d69828cc8a3bb313427084e306fa291c4f285e119a60e14664837708a21cca4f2c37d0b7a16d42708ccd07064afc4f24a47948e332a3e4c7c9197a05c46354a47871a326c2f08ccc8f93324452387c904b230d465180d3243d291e1898549148e328c8ee8ccb19aa49d4973862304624c2618e89f0a5cf05cc63552758b2e177466951dda14631aa523ccd50422324402280330bba291c66985df03ea333409993090c75449e0fa8af919a5403e22884e109c6115c22e8ccd209233225b7c04503ea18ea57cc5dd19a9016662193a7192216f427082cb00b219140eb8c83056e0a8c44d40b7816e0b2c93585e883b3051c2f440b781ba2dba02cc059026a31ac9358ccc80b3076405b805903e6011426f84e515f247248ee8c21053600c48074af9808a320c973819d224d02de9ea8c6a80b307cc26f84e106fa291c62682c120fa291c626805900ae0df46698c9b070a0384664840d078a0f7461a80b70cf6195a523c4df09c20df4523907d19a5291e1be8a47070a2746a918cc88c8b16f415a91dc83b307cc57c8c83033a2bd4651927518d619144e893c503b12bd6062833115e949e60ba8cbca4eb19dc3518af91906014c0f98c6b276230d40618c21276e49e401193d505a20a6c151927518854f5616093c5857a31340b88cbca76f08b414f91caa76331ac0ba832d19792be657c8cbb8666328a57cc4df09ca4724610832d01862bd66358cbd02ea30d252cc08724f127968878cc893a307cc16081d88ffb0c643f7c31d13c91f2e3e484e109c60dd466483d113d20c8c4fc47c989c2139412f81eb192108c63e58231063608c418987c88fdb138457a84df19762bba3e5c9f50fda1fbc11883130aa616f4356952d05d508c611887cb18f21ff42f38971aa2e43d23fec9d10f9729643e584df046216f4272897115f61994a7f82b30ff925c628b84e115ea137c57785c30e8606b44b8826915f215e481f4a5989c21f2c57a84df15de296465dc51915f129663e58a5915f619941188cbb0b7a1ff419993b7056529662fd862692e308c42a985bd0a8609341598971061a29629d3c4e109ca4e9a647c4a918e5302ea8a85e8956300ec27284e3011e03b401749d184621792421d51727891f2e3e587fd8ffa19949ea47fda84e533455847cb846216f415984df09ca1f2c03181c90cca1ff23e5c5bd0aa61f2c42182e913a2282a421c84313a3532c33294bc908708c42de94f32a5a282a3e5c4e109ca07ac3e5832b191e075c4218c0b0cca274413582791941210e27084e503d61f2c1958c8f05e64ec23e5c5530b7a0ba427084e503d61f2c647816b18c51f2e27087cb03ae210ca96541fa52e017c7d453b7aa1e32c29d8c8c903ae282a9b6c5d70b0a0c849d84c0980ee01e416b4a058b862812118c23109be138c60492bb87260d4a670cbf10a322fea604c23109be138c6048352991b051416b807121393026646866504622754a9484e100e601e41cd8281213a30148688c08980b30146364c8d8462323495c8c9d8c4e33ea646d5291917189c2f14c0f89be138c95a4c0598c6140463b4845908a34022b3c5670b864db48b34a4787160e4466649d589c2139493f484daa52178a422cc9d0a0233823fed52b10991f2e3f7884503ae1f2a118c4e509be08c410681c90cca13847f2803d2a52154c2de86271a0232745ad82e90ffa1404670804f2a591ff66058309126108c652389d50462547c3138665060a507a26cd2bb187508c611884d9060a199426f84e1139a271c4e887fd133113663138a468463291ca948c8b181e275431384df1256157c27089310af21364332886b11c2246c11883ab276d275652386270cca275418289349803340466a84eb1919291e60284e109ca08440f3952909be340466a8c8d193a13ac6008aef03ae291a659d2c718ed3016a9484df1a0233546468cb309d630141378a46aa5b055c0ac9046aa570c243c5551daa3a32aa820c5530b7a498419547c98aa616f427284e30f9227d43e583151416410417555298bba31e4950d2a100e64272a87c4df09ca543aa93cc1918ca08dc630542b89ca138c033942aa1c3438461d427780d6019c13b5525868a112aa91c4e109c611c41bb551588865452963d2c718c1548605e83f0aa3f137c27089310a3224aa854d0a90e41547661f842b19454b3e9678cf8aa3708240f255198b7616f42da817102d64432a8bc4df09c24d060399340a9db138427194eca83f137c270941eaa2b0e741aa4be389662f8aa89c5971965544628c922eaa1f082c0e452d1a5a233e2868cc7721a23192a86cc8709d6333aa85c5bb09be138c1ce844906ad32060798c80a8e30e94295534180e214aa885c3a10819)))) (q (q (q (ReplayFast.packedGroup 6 0x15241f7866511e2137c47585530a8602dc1294c4d8b76137c271835706a60e7422446a580061a946268c5918e6137c27192e118d7057c61d4c5d98b2058460c4c539a02544c6774c4f80c20662626c0031887310c90d84df09c60d4a621c4df09c601dc1a94c35a01a406426483f098433f4c3994ab182e611ea12ac0d704a9279684e85e88ffb137c271835300ee4baa352c7fd0d4a279400184df09c62ac4a858352971f2e3c5e14ab1815a000c2a4855109c2303c1f8900d15621f2457ccce907963372558c0032572138480685bb08ee059c52c84df17262e545c88ab115eb14645cb4ab180064ae426f8c0f09c6491c67f8ceb09a233d252cd29d14b2115422b8c4e94b3336422e8c5293cb1a9405680030a9215442dd84e118ea303c1f88c6f201a0f346368c73257231c496a847708aa2e42324c04b01e61922352c003181e05b435249d589be138483e46a580061a9495c8c728d4b02b400185490aa2137c27186a525760fba352cc6f18e21a9400185bb09c2403463683cb13ca1924079847b1892116c5ca8a47180a27542f44a4789be138c92349e58ffa274661d816318311ff600180ed0ffa11144e889e5148d1a966378c71015a15242a8804b009e1a9462483ef217631b2523c0ed0ffa111467b49e582da31ca4e8c00301da1ff42228c7303f21fb6258855101da1ff422280ad0a9213841f8900d0f921fb23fec35500ee043a3f6d5150b7612c4270900d08ee137c27284e319e2336c22a8b9506a601e41cf8cf90a02079c64b47c9879a0f4466b47afa3ca026a371c11d0ce21b0424646a58b76012c027847a8c9b0b0c3d7456780924642001ccd5000612ac66740038c4a000a002c0eb208d000e1188c6b000a000c62185530b7a04fc0b6819902ee05e406e8c35197a0bac651825d0ff9146e22084a8800b0014667427581b609560558665095500160028003188631ac0fcc13f2141047e0248ab0816f06b42b3405989c2138ca83400598d601646658cd10006310c2a485510b761384271813f033201cc0688005186a0fc462e83cd06ea059c664847f189a11745c84059999633440018c4309a2016466640058006310c6658cd10076052c02c8ccd016e001437190ab0cce07e4626804b01d6047c823808700fa30d4063825483f303a4807811c823f00ec02580eb02de441a05bc0031886154c2a18135196e4b6c64180b71842094c0b0823b10c102de00192ed1885016622084a6800b332c668800318860e34246900f000a03ac626400599a2000c621803b0a92154427084e308a2403c22a8c4d1992012c1bd9521208d000e635805919461f2465b80b70006308406b805919461f2465b813109c213940b5817102ea05e462e8c4d186a3344073900f023a19b40cc865900ea079c9448c9080070014001815d18ba31ac0b587c900b2328c65b80b7866232f202cc7c9196e02dc63540058f9232dc07f81fd03f2328c3228c828007001466587c9196e04c40018c4d01ca2be4080866300b219f428d405981ca010c66587c9196e04c401984e109c61974331866720f20df464d838119920ddc228811f0582546c6484003800a332c3e48cb7026203fc019804b0c9a1fb4352866313a2000c61a80410c7619e413a8c8305464bec0808c5d01c6003c0d88649184208dc651805905a1192627284e3007253e213ac00519962744019864d0f9232dc0988003186a010431d86490fda198c02580ff09be1394271803d0c8a328c13a829b0202038c00480e7005e31740448c21013608b4a7f8fff19a632442cb825b110509d63e480ff0c8a328c0208cb7026200cc26f84e520164af40e68c9119a608b413a40038fda198c02587c9196e04c40018c83007a320462e80e705420402001c7ed0cc62794651800519962744326804b0f9232dc098803305464bec0808c5d0006003c640863b007219e46108237036127963e48cb701fe191464192fb02f631724e8c0c7186a05bc63547ed800a332c33e87ed0a37033452c851b19451fb60198005199619343e48cb7026241e40228c910f9232dc26f87ed2016320c15187668fdb03fc2de84e11fca0ada326c37d071a0e044e88ccc800b1f2465b813101fe00cc2de87ed148e3174073800505360adc08086450cc6328c3268c350082031483c8c6b01be06640a3813913c919363e480ff0b7a001415b8645194632dc198927918d5001663587c9196e02dc002451ba74e3242002ccbb1906291c62e80e70f9232dc0988af90202198c3268ca3000a308411b8fe8800b4e546518cbb1906291c62e80e70f9232dc0988af90202198c33e865f0fda138411681b72396482c64880051136146ca8d8cd28a371f2465b81310066146c57a863a99771f2465b80ff0c8a32ea7f4c0810192026a57cc7c9054232da523c7c9196e137c2728c6b01be291c14d82a3190648540e54a478f9203fc2de8a47056e4e3465b8af900b2222257ccc831842154c2a18ca3049e08dc4284a4798d64e346108a470f9232dc3f681310066137c27084e515f24af40e6900b19a608b464891f7008a18ec44d851b11312be63e485bd01fe0ad2523c0c302d230d23f6c4df09c207b41008cd30f970e8c29547c98f9231aa276c56909d91f268518c6b213a3fa465189d51922291c65e85490f9219e452c86490aa201cc033805f01ae) (ReplayFast.packedGroup 6 0x1a961528e7e8d1316fc226468585e652d2315c5bf0895159e7408ed509d63b0a1efc42b1d8d0f666e894211c950d967418ee086ab1ffca178804864301fc06187af29a509561ba847e83b70cdc02e932b0d6a10a48fa836083b308241cc850b0a55038e1c994b2815f03541ca936080af10dc2e040538ba6228a028c56924d1004602880111892030407140518022312406090f50022312406089e48023004406090f501820144956801080a30044060909c8023015c0ec805318b203a412a8c5900ae137c27280fd185e03140418c65239219dc63093a706aa000c636833718ee014402a803718c630140ce80110c561ad43429315015e076a029c05700a64e34637405380ae014c26f84e5018e03346178c6501fa047c8e4818106410d560c783d90d11095602b802323fd07660608c6f018e30bc04380a681fb00e427284e30acd015e02b80c901fa0d940ec805907be329462580c91956116c0018337018630cc63285490d4a047c62d80e902ee05d41aa8255195d1a9606480c31866319400183450b76112c61f951d11ea05740b48c5a87bf0f7c060921e87bf0d9433b80fd0bd107662dd81d908f50d9607e80570192030c0658c6f186e32a49d38c9519c631442a485bb0aa616f40ba8cc102ee05a41618ce908f2188c1758457156a0c6411840fd80ae03f40658c6f019249ac65440fd818243d41d080570192030c0608c2f18ca03f41ef840c81fb1a9433b93a7180a31dc636804918920e840608003068a16ec26f84e118ea11fc22e8bcf10524b1c84c820b0c8a050c7cf405780ae308c60c80fd256e05dc60880c7184a01640ecc395257d03f602b8c23182a30642dd84e109c60d9423c81d9072e0dd407e8c11018a49ac60e40fd809e30642a485530b7a1394271817502d203f405e8c1f05d6188c01790d704610d9661585490aa216f42da84e109c601641bd910f184a0fc403c839702ea07946138c1f1836115c26882c315a5076660c813f0182066202bcc150b760d6c02b8c1301ca0764258847f08ba12c4001833706b630642a483550fda1d7c60842558c4623ac11841d9985630640ec81771821076660c80c1018e03146128c1d033219dc0a281d880af3054060805708ba116c6158c2704aa304406393111849015e0018337182a015c61280c71822047c60b80e906ca30ac1e4835486cb031c608825582ee306202bcc1900060cdc60a805300ae1e8c60880c5183a19dc61687c9185605b460b80e9023a19b435e83650a0209523e4c677185a30441ad85490aa216ec26f84e109620f4423f83f517262bd45ca47a39832000c19b835b182a15242dd811f182e03a41aa8177185611fc3afc8eb046205d4311435580a6015c1aa46a587ba1a2627084e326f519de1d189d486ab0d5408e465d866e0d821abc68902350d5633686bd06c109569d38c1a800b012c00240b7808e011464940038006310c05b40e3a52a066205bc003016e30bc5238c0f01c6137c2718357088a31ca071cc7718de0e3c61d93391832032c1aa80e3026204cc63394d118e1038e12a8c61274e318c0228c7703f600d401f84df09c618ec32f80e318b219748f740e3a74e318c02484e509c6023c640802f1892038c8d582c3030231a21aacc6f267230640658c3b18ee0e3c12a8c6103f6012401f85530a864344a93824f0f460d546408c4902c6137c27187fd0cbb10a41ab435598324384433432198d231849d38c6301c630ec2a985bd18920b0c6b082b905c6197433b82a525fe040417c8a5284ab0c84626825518150c8612a92b90bd1095663b8c0f18de137c272820d254a4b6c0e4829b187630d46388133267200cc116838f1832032c0b191f716de079463140fd8b7616f40b7816901f906be84c85e4816f000c35280b7035e000c12a92f706a9095600184df09c62f0c1a982552a2a0e7c03989e484ab13841e2900d0f922be4056803f0b7616f42da817302da1d7c12a832100c244323afc5bb0b7a16d402f80d722190c862a985bd09c20f1480687c915f205b40bc82eb186a16ec0b9847b015a00fc2da8255221a0194031877f0ede1ddc3af876d06be0c8465f42558b7630d412a8448986b137c27192f49787303c00148ed8256478a475c3c5097a2f0a3f6cc2307a230aa0d7c4e1078a403426f84e318da0f2c3f640b78d4a02dc00184df09c64ad4056800311d615442a480ad07de137c00181af073e1384295821304123294649825b10e906be05685490aa2137c27088eb07de06bc66f48eb8a9215442708c34816f1a9405680030a92154426f84e106b602dc5238c0f07de33ac0d7c8ed035e23aa3fec12b25f91fb695a8c6e816f0d6c35280ad0a9215441fb83ef016e000c26f84e3248e138447684df11d631dc0d7c51911dd02de00187fd00061a942a8835b0a9202b41fb83ef016e06bc95c816d0b7611dc0b38a5911c906be62687ed02da33da05bc55106b6152405683f707de000c3b9803f220e3154626800306b615442a480ad07ee0fbc3b9803f220e315464185bb0b7a16d488680b701c6031c02092b9035e05cc23b8cf311ce239426082312a32188a0d7c003257210a40b9885909be23ac1ad85bb09ca11dc4728455188e4c5c0f681af03923222641c4df09c60d5a62ac35b0b76137c271951501d611ec47292e119e2116c62a40b78aa2)) (q (ReplayFast.packedGroup 6 0x38c1f3943908ed30ce7e9933c985b02a40558023233d309e10682d698470c74a2e43bf806200dc1d4856307f60efa60fc0ef0221306e2b8822327ca07149ef4c17858246fa367c1e903d601e40168374802f17541af8583097e0eb420b86cf07a5001600b8004982b005c7cf4c13802e54b2608c0172a3118de00b8636981f005ca224c0b802e4f1a5e7c017291d2f0e00b90a6972b005c9c04b93802e4e0a5a8c01726dd2c4e00b8fda960f005c8b14af1802e4582425c0172375211e00b8af09083005c8ca483d802e473a41cc017221120c600b910c904b005c8834727802e1c9a411c01720b9208600b90629033005c7f84809802e3f42017c017005d01ee00b807a8e4b162439248059a823d2c1dd8f3e900316eca4f80028feb07a48be82090bd51cbe26d85cb050a1cba3f5c12d023515ae2b58b128fc70c74a6a403d871a00f23efc14324191f6e147909a846714c411947d9896e2d42392c5d10e491f5e2f8941c8fab1714a3a46338abe18ca2cac59500051d6ea8a875a86ab16dc1aa427787f609da3e8c3a3253d1f362708c988863172421847c78b8a45ba394c56927b9001e095800681cf039c394465d86fe19723e1c1ef26c91f06211948a8daf15eca7046d58af24392319c57920f5165607f86d6820317c42ca409da8223a8201dc5d30c6500362b1940c800f039408040018776001c325809d0002003401d424384861b523dfc12b01ca11743b592d2807b134401e47bd8aa60baa3dcc6271dcd1eae20e87aa8f6f107424784488f6715042a283ee8f630d1c7c947ab809e012c247847a8f5344cc2ed91308f4f116c6d947a19c720f2c71e479d809e01247698d8707963b323cacfc7249a40923c9d121222a1cd23c8c143241d0fa61f483e30ab51ca60af93028da71b4c394478d882e51723c4c23902c23fa23bac017160d015e0a1805724191dae32c86bd016600341b0434d866e0dfc1a6462f8062030c317475b8886050c1ce849901de4c9c21183508e23029c12393208d87107486245c78a061c441e94355828610dc9064277875215f41e941d584ba096c78841af9b2e363c12c8da48343009c015815a80db04bc08e406b87fe0fec58840698ae6092c12881a10395019e00b807b2132084c2f2403f802e03847ed81ae807b04cc22b848d217e1cca01dc03707760e1c89b40398a82153c129401780720bcc00b403980ce01ac13f803b00724fe43ca403b860e005a01cd0df00d100666be825f1d15005e034803b007a3f5c1aa8805002e00e401e82ef04961e9a00bc06904ee0d5401f9171108e0d543e3826f00ce01ac13f835503aa212c41e801700d601b42e3852b0b1a49cc1aa81d51096006436185dd22311b0e034803b007a0aea00cc35500ce00ec00c803f00da20641b992b11042103441c83fd1e7a37947a8842b0bb63d222e3c3550fd601ac00b81e30f8e07544259401108214640eb8f0486ab019c035827f0b8e1f0c1aa8039007a351411d8ef28b8f00e401e824b0f4200e401e824b0f1a0d5401d826f1bd61eac6a243558c4a171c0ea8789060a1ea217dd4c50d8650b20eac06700d609fc9fc81d505b21dac3d8826f063e019c035827f0eea50bc304803d007e0cac7778f3105f61c7c1aa82ef0f390d562af84eb27a10bee0ea8fc505de1e4a0eac76b0f6209bc18f806700d609fc2c482fb0c1200f401f806921be171c1aa879506561f6c7778f310c1a13ac0ea406980ce01ac13f93f900d21e44180875a80d3019c035806900da0c1417f87648f63019c035827f0eea00f43d8880121be413c3eb82ff0f411ec62e382ef0f411eb62af831f0b1241ec81d905a8f57058c3ad47758f56019c01e806b0f5a09fc3ba8ef28f5b0bec423826f0ed51eae17d88470ed609bc3ba82fb00ce00ec035827f1bd61eac15287d88f57019c035827f00761dac17d88471dca182401e8fd706551e5e0ae8e608eeb1824313476b8ed6019c01d803d00d63f5c3d882ef17261e323b5c7ab0b8e0bfc3c645c780ce01ac5c942fb8f2e0c7c3ba90df0f7a171c17d9091061e1daa3cbc2fb0f661e5c3db91390e7a3f149dd87ac8eeb1e5c17d87750f661edc3d891390e7a3f143dc47758f2e0bec3ba87f50fb61714a754775864a0bf43cb877505f615ec2e291690ed51ef63cb82fb0f9a1f542e290908f7354043d647978f2e1cf47e287b90fc61efa3dcc7b90f2e1cf47e282fb172a1ef425b871a8f731e5c39e8fc505f62af430687df007600fc95847978f720bec2b0857b291a459c2e387c10ea61bac01e803f0f6620243e884fb22e2145ca3e87968f8300fc01d82fb291a4ac42d288228f73209417d857b0f822af401d803f25621ee23e0c3ff0ac200f401f87530e9e1bac31885990b3e279428b826909f64fe43e0826d0f39209617d857b007600fc958882511d620c23f1c60d0fc51ee63dc860d0fbd2e5601d803f0ba24ac43dc42fb85f6019c03587a1172709fc9fc42fb807600f45c982fb1fae20025c9c3030fad2dbe0eb90cc8d2f1c6c34b948c95f31054a2e47938f424eec3c94af58af6166a529ca5321651ff602187fc94a71bd43aa94e8948f056c0c649e58b86446a411c57b0c16279441284b71045279625d84c1106123ae1d5913a905316b438d47ff89b642b23f6c2391de11f2683691208f470ff43afd06d2759) (ReplayFast.packedGroup 6 0x539445e4ba1851e3e7c4518f150ea61bac91f88ba8ddb0a3c7cf88a3118a1d1c46684e90c4a233c78a87550c6a120446184b709a913a614788c511863f4473b84b11fb622ec27485e71d8a12047e988c1117a44841fc86ec89d30a3c4618747119a3f6c45d83ab22aa21542b688c51fa2228c2df85bd050616e4156932f1fba231c46584db04e20ffc648848f1fa6178446084071f6a2e842748efa99230ffc2df844b22b20d149228c909fb70a3c3a38ccb11993f4e46284cd1ced3f4614788c3118a3e7c4678c350dea1b247e88fd3117e02c445d4fd3851e1d1c466915510aa16fc45d856d224223042648ec5091e22f4156844b068a530a7e8c28f1f3e233c25b832b1f151d1e1478f9f11461d1c4678f150e9e18c43a986eb060e459c42a88c7231a145c465931910e13c562e9946110e11d1e14788c50e8e22f443888cb0ac20ff4a1887210d8a18c4183916710aa231c8b8834526fe22ea73bc1b311951d1e88c828f11960a3c3a3830710a91d1e2c8828f0ede2e542dc87470b86171446388bf22e239f41a7822517251d1e14787470c321dbc5ca88a310e209bc2bf85610b2240fca4685170e8a463434a87130dd6231c73b943111920fdc83091a48e8f0a3c4628871051e230c4518f9f05221d1c2c8858d117a23240f584b503ae3c4c30a8f148e8f0a3c46182910c460c1c42a8fd1117a1d1c9d684cb11811d1e43888a30de61bd4389874722ce231c2b8918d0e32145c87393cf11913f4626686229f3f0a3c7cf942311453f2e1fe857d075a0f4c840948c9f931c8ca604f9f862a0c5c4374f93914e22bc45a88ab115a22cc1fe80168f2721ec43e887310ea21e43c988809e930e6c2074f3d82520632798c2ad1fe9117e20b845f27593bc6138893e8e5f12dca7485d30e5e1d3a772c98b09062632763c5630dd61b1c1de94bf0b3139fe0a280df0ee939f626f85710ab539de2bc85d70a32166492085029ceb412c3064e398be20ffc1d5859f0e42414ca588fc8982b012460a4db381861efa6d2c04f279e406420e848f0cf606a442346e381d20e3437146518b7e111a1b1c5510a920fba007c00f0209027e1bf83370796027c1b186b50ca1363e0a384989b0f444c1048c5a9afb120c55e84bb1f8533560128cd483cf069c0f34d619b023a3412d8e9c997f18246798cbe933f0fe44cf4d35899e264c7bf4cbf997e26e2680c9070982244267aca29098228c24c0c8cf07fe2602679ccf3096e12ec4d74cf3937e12cc4db4ad78ba6173c2e88ad693370ffc4cd4ce9966612cc59e4cdf81a601ea666c0fb199933766ae8e7702ba381266dc48f083a4a0c81b8b4919b311ec26494ec99af49b40cb819101a201ea66ac02305310d66071947306b125262bd85891291334e3a994e68fdb1fb42f34981882e2602668cfc329cd068e0d181cc999f03ec2e08ccda2ae056a665c4a70c0933261b88367225d33060b18dd2997f13044d84cbda562038c3614abb957612dc25d8a8c95772a5c2608a8e954b2a8c54e84b3152917362e485cd15491fb623e8abb0bc60dc4896423b8fda08d411d8d428fdb1fb469a4cbb9a4e058c6e54cb7947e0fec50d4cab899e05dc3d94ca987fe0fe44774ca59242235c1fd88e8994717242774ca1852253fc2f24c9b864e21c25d0c5d90b65266e1fd899a961308ec27583b895fb01ac5848b4280d701ac58283fd15f92e6e7308e750b2e39f25c7c57b11d52aeea2b85e2939b4a64a2a8b469397174c16249c9891e129a4c9cb9b132527060a88356937716fc14c812708f5004e009801502b526ce03c80750931264e5c78ba117bd25fe55d81d7140525b6a7f82b290c70a3c9b843b993820ee44dd479f87fe43621dcc86307720c4c3af89cd186a1bd43cf89b32242264a4aed2770391251e14881c8877327241dc8c9b12fd0ee64e0875f139a25b418e895d051e1d7c4e682e524ee251c13c826f07724eca4aec96d12ba1d7c4e6831d0ba640cc16687570d62251c4cec26f06691d7e4ce89bb09961d7a4cec9cb13811e7e4ce84b7060225744a3828f0f3e1f6c42089c904f205ac0c2826f1d45326e1788862939727240d9862513960c24431475f93661d7c4314c998b82111c1a280028f4712fc3d1475f8ebe2676178897e8ebf49744e0899d09661d7c1fe89c8992f53c403a820d241a0ad24dec06f05ad0ee614782e50296401c10b8ca1193e45942fc874124ae34ec1dc8949136a1c944de43b98bde15ec64b87530772263ca41898c992f1c0c55e89ae992b0a5c0ab82e49927249449a83ff11c132462b183ff0b451c2e20a83ab068e46649a18c910e16134436483bc99230d1c88f91988e331c640f147e387561f8a641c07722ed32061078215056d1ffe2b6902e850f0a1c3ff45818b0215ec7e54c65842208341254c5b8566315614881e298a3030c97c43b98ac61bac1dc853e8dc704bc37145338a6e14cca3d4647a6920eec323415581d20552509c27104d6284a33dc4df0b810d5e61a84b722a102c661a84b728d5002e3ca91a11f0900260f8867b0cae02c4004800b06ad31360a184432695312e194861e988f0cac0c84c43864a46da309c20b056514ee2e98c350dea12dc2f78415093614dc29d861329b21d3a61fc5230bc930de23684ce970f2e1c24d4c358eaa1c0e25b94e70c221c0c2c489f087cf))) (q (q (ReplayFast.packedGroup 6 0x2aa454d80171525259e4648b31162e005c59d467d9dee0a946f74045808e01140208d8c8cc700cc01b80311a25193e9a991fb0cc5168e7b78db9025a3722151c99b12cd07de53e83fd14d9041e6818dd08193168c0648597020e3aaa064ce871d663a946ea82a303ed00062148ffb0c9e19f42cb8ec31a52384406480008cfb400c6b7867d1d2d32c6a0092871fd9193e7fd8ea51d9234c470c864f000131fe659952707713076001824b183a32c45848c7e8b47400c0db8e9d0b463492716c4f709f6026c3d94e1f9c3e3d7c71882c11e1d387e7848e2d057a387a784c2bf05863c22785c2bf05863c2a795c3751d37138c8674e819d42165c77041a7834e00ba70ace9d06663aaa6c2c59107e20fb41d983769acb010c70a47d987a23d8a317d36707da0eda0dbc1b71b9916862d080cd1e55067e038840e81374d4c016819f26cd000680184290ffa00040968dc908823aba000c4290ffa010c000862f2622101c06a83c5013635942208d848c5f37342208ed0813701fc018863f0c5e192c136809a8cfb349474d8e0b1ff61f6474e45a387ee032c2d141a383460734331c4e50b8109ce11a83b8836f371c2cb8dd4820f3a748018e111b9a3b5474082a3020e198c13982710cfa06dc9014e1d867e0dca317c62f2156478270ac047008a38726bfc04d040a01ea352c2a10d49340e1fb8d031c2a3b846bf8eae9dd7189c20385911e9201c41cd84cd03c64c94911480787fe0ff44034d0d9a1a11ea0fac1fb03ea3baa7b7c1310256383260bcc171bc91f660968000800f373469480070fb2384266fc04919bd3cb60608d03009201ea794c04d00f53626986862685a30b041684c179e52389c60b8f009aff0e3c10087fc9adf34940658e9c9a0735bc06580c71a0535be69480c31b01168e74e8ea51c160e3c3fe4007806635fc6c08d6f1b1204c4021800704020e3c8b945a1a3aa47446ca452d8b4614b42d0494384e209bc4a14f05873e0ce4071852306e924f6138826f127924ee137893a9a9337bc6a48d9d0fb238b265bcf051bdd28465068cb714213cae0628d808727013c1c9807a9e2b079c7f282b88f5f013478a464f819a3b520fbcd31019207da11bc7af267907de7438e191a6207dc11b864f0ff90d0687f8373068211323afc2710ebd1f6603f87d89e2b2e4c017819f05711e3e138826f0f1d3c362fb80f6836f14840db4f05866237ca6b3c25904ba359a77ec13d02513bee2f48497091e04a277ac4bb0966246a55dce4918f52a9655d8aa49cef1ccc8de91fc9caf03440cc4e498bee17d43134cfd8bee17d43138cfd0bea12aa571cb3d062a2b8a32dc3cb2636196c32e4db39a5605847244dab9a5e058472641fd855e17020f8c1fd1b5607fc0f88f0c9b5707f477e81f51e5907f60f9820103fa3c1269cc2a1054a3bd2686c17f08ed334664a816d1947461c0174ca19e563da42cb8f6e992710541ab4b2d97a2222c1778850942f057c0b08d0c8013096c00448db97ca43d23dfc38107921efa427cd391bc2057472b47d9965a026a3cbce5b1e663c040ae825f06411d666f783331bc91d1e1e88db28e133ec46af83bb1f311bbe30d81790c391bb63128cca8c8736641e58f4689e71fc41e683c91b55100642e840110ca214c42a858b109d13c6312917b0c4a05e430d85410c0511863cb8d4483b72e5c1378a1680770b140ed9155116a248448b88dd0756118447788830c4a24d425b8589007644ec27844c78b22131c32144f183a2075c4859059125911860ed915511ba248448b8f9f08c2189449a44618fb22a9a200d11910b1076e0ed82c482330b14279811903b70bbc433411989e60b143a386ef0eaa18d43a886df0d3a1d4c37587130e121bb42bd84f30b7216f42df932f035a0b147cf82910506174ca5488db29fe3ffc0e485e900f201d40f6848105de1d641dc88610abe526442c932310ca146428194ab247e13bc2788ca3261e100c20085a903b612ec08c846091b71bbc376875309e60b142bd82ef10ae21841ff8ec70756217a377c4f30dda0b14a80874689e71bb47cf84f3115e1bbc3a7870311591bbe27988b5038a22c42af8f9f035a1bb445785b90b7a16fc99786ef11b616942e785d109de22cc4558517233a17a44538481097a0ff466848db8dde071427988b1116a1bb47cf90330ea61d54375863511b513ce7cf81ad0dda07141578c931242249c650874f09e62372650c5d328c2220a279c56920a61bbc8cc88ff122e4484a4e890b0b5213cc9584c938dda0b140e295010ea61d5438486eb0c6a236c48e88d90ac60ffca18887e91b706b437681c10ae616e42de85bf265e0a441498c930ee2235c65085170a3217a446d848129322344425858f296e1442650c55f09de4f449154c938abe1bb42bd8f9f035a48142dc85bd0b7e4cbc15784a7192624441d5913b120e123c95885e9068a145c2784c93a47e0ffc28b85e90902123c66884bb192312dc4824ba18c4a45523a3c2ef10a51bb62dc85bd0b7e4cbc16286ed299218947ee8ca08ddb45543128c9311c224d40e2892b0abe136c162891b0756221c274c5f3043e15fc9da9430858b0a3c3a388cd11463e7c2df85bd050616e446284e90c4a233c46585d31e2a1d4c3a886eb0d3a1bb45d085170bd20b2c99782c5205a0744463855f0a322324288858f10e2) (ReplayFast.packedGroup 6 0x12bc098456780e2193a1dbc8d1013d0dde6e681631a510dce50b8d191b79005e74d8372800f18942558006802b084c66f40078e8e001c2c885df092a176c00a801725464ce41f883b5014e03645614015800e005422185db250a1d1c00b84950bbe17dc2b3834f1b9207c41db824a869f138c270855106ee0d3a2b3c5910c4618942ed85f7280215c402b8dc903e2092c9fd92e507e2060431782c51dc2310417988df12520ffc2b3462f9a5a0584725457189c615449b3834e840b21cc1ff887c802b125c2ef84950bb620043a380070b2217dc00a857125ca18bc0718689056a443c99182052016337c9fe462fa22e0fb49fd820b19bd15c62fb824b1b720d3c0718689056a443c8059322869f16444f340158b22125c24a85db0bee15c49428e892056070c1a7801525ca525466f83b50e3218ba00ac5711b7209441128591202a176c74481c3250a463431284970bee078c77580151b4a4eba4f3d223222d259e6e4825283ab07540d74747899a001a0ded2b706c500ce12c825d1af5005e26685db24d6164424a862321ea4e240ba80d71b0a0fc499191131ac1001e24085db0c4a005c9428e89231a43fc1a781bd287600cc30c800721ea017c3a38cd107091d1e6688520800f001c2ed8e810066186400384070bbe4962019c0070bb6005c94290ff287646343128481006643d406b899704fa0e1429046639bca057c72d45218d0a259c18483218606222a019c0070bb6005c94290ff2876101c74481c309be17dc90084430bbe0c8496c81e700650c8620385df1b1a091e4688e14813f3aac1968eb8800f176c00b9285088649ac7449399080e070c24a84971e5a337c26f85df085208b47868006802f18942ef84950bb617dc04f80170962186412390f502da4e240b9807100be034406b81e5045a17dc2408801068250ec0f485212402092c8fd91751bba1c4419045a3862e3cda190ce1f064209bc9f489e713de27a45a089ec8a4308b4344844d15e20ad41c28e1f06423ebc68193e886430c846f24247880e091a00bc09f092a17dc00b8521048e43d406b81e48a4338fc0f244358bbe176c56141e5849637546e44017813e189424b85df092a176c214822d090220041a0943b03ca3c34203824721ea030406880d702d60ca46b280171a92072e1998f4a802f337400b826f06120bc40e58b4c848f176c2ef809f158509162fb83290869072e7a785210395005e8468a1b145228f400b8a3082633a840988ee0847f234475085971ad5079604f8623132e4844311809f132e4b6424b85df03ca0ad414981290329079624a8623013e265c71f92d92716176c2ef900b068200ca0e5cf4d1bca365469f8f430e8e389a098c5971da1027e24b84950bb608b42fb926b251604c40e581e5048a082c6e49399047e314466f84e5256e4b5c04f41e5a4d604c40e5849703ca03641238c3d25b2185430c85df0b4616f494b82b31c31168e2fb903701de4c847869165148d07966c081310bb6177c30c81cb092a4a2c24b85f7206e015c7869165076e50040f243b7840a316a0f2c61924d612040f28ddd04031c4476841e5840a079a0e5c1310c2a125493586250bbe176c2fb8481100207941059495265a1a2422682b5083e0edc01281ca83cb0d04a1d8615251617dc0f28801040107966c68a04826349ac24b84950bb608b409884370b464a2c2fb820b1b924e6466f81e509c60dcc04f45a3a66a168c93585df0cc603641238dc10b7a0acc96080a69b83185c2fb93e08cc7198c6c0c5430aa6094a331c5f7206e45b43318d6591a21c46178806a8cc74a2c768463f9a52058472345a3a4d6516a098c5df24d6125c4008e1d1e1a185c31285db0bee04c4100c0d90e2104c624a8341287620049458497085208b42fb84811b1a2814122820b292a337c7968fe11aca168c6c0932d11a2370471d866302623524100863e940b0aec468867d14da223444c8895111e28144494e1da4d6516c40084971e1938660869283004602fca244e11a8020dcc01681e29bdf36346eec8d11c3e3e4a5b0cb6117462d841fd8b7c95873b845618e149bab150c2a982509b93050c07791f900ad371604480ed02b537064688fae9b7315148bf49978a8251da083c821132d001e6c68dd1020e352415080069b1b37440b18d2c9b0317dc882827d012135be19481949a6337540b18d3098a3452462848d1994a32a41fe88d09ad73754698815d1c9d34561cb8378980b04f478641f1828640da019c1f11d0200ca04fc003180a30bc6378c6d013e3062628c5f7280250ec70e90009587165c7504a799d0249624afc95712be256400b8952932f53ec017493992720ffca2c4939927225441838a7892730c0c17f89968ffb09c413789388c7f18fc3fe864b1a2a37046288d6a861b2ba41fe8ace854707dc50882a304de1e5a151c2a3061a0ff41ff8ac2861b0c3457442418492090200ac495250a3a240de81c32402005414c4d618a8a50623cbc2cd06363c9a21ac4351d360d4a1c2c1f705da2bf2190cd950f2e34fa0dbc02f10420d0a098c38b070a3e3205ac8250b810116a1b859e806701140db8ed51ac23aac7658d811a261684746803302620e1428080b484af08bc12b83208d4b1a946e2829f1b91344e7698d8107a23b2a33ec67d05420a7c6ee4d03a14a0bcc9b14a6d9502)) (q (ReplayFast.packedGroup 6 0xca412280f719aa440c29484f50bc2079c1948407246a02d4151867d03a92f3629484fd055e45325b0c2b124c92d06071932d07dd2b0e00085e49477146451d49e7819603340638d06929f23446774017802e00040c2861d0a82253c4afc6030955253e0008ee302da005a49cceb51c360b0474a48dba7ee215418388cc8f27279c6f0829f1bb1168e0b18d1e870b2f44182894e868352dc889824e848f3d2c06480c51b5902d61948384802f005c00083d711b6005e24b849500024464203801700ce1e4c90b862f0681005e0009119016a178424a85f70b46110421984ab1fba13c430185730a82150c30e85c10652091c293913f047e005a123d341048e02ac1b94247880e091a2d1c001223202d42f085a3212605e477145a380023b8c20390f502e605dc0bc8071018246c40f485a301932d047a540b58002032405a879389561d7e8aa82788aeb40dc1568056816b000424b8495019217941088cdf0caa17dc88c9021242e09fc02f8575086e44a408482ad016915d66c68340819300042ba84ab09e2446406445758002446420384348ae335146b185971ab513ee6f58e090b2e380a21acfb11eb2165c7dd406781b24b74033440184de4de21eec4e109be51c462943d7894e3b8a1a0c8d11f6108ae06980668407149c03d41d584f2101c3c98c1704da10020d7c1d5035e0d0479b40c9880e0322098cdff1aae057473840c99fde3a9a003d16d03e100062b88001026213342c880070bee080c11583a10192110c22080ed0bb6188c13e84fb0302056c5e684e11b9209e47708ea11d061d7a064c625095603221a7cd2502c6371a064c6250262200411583a10b2213340008203000e03242fb8d890bb6177c0c0832901f636340ad8bcd2802444c4af422b8262000431284cd045612541a7422b899a16442fb8d8903020ca407d83f10a8a0242101c16b0c4500060008131000e032626691b901924e2406d8ac2819346e42c883f1076a02a2000c0010c4a12a400080c907422f9420740c99272001c13c8434800304c426694d70956000424b8495127204c4266859104064cd40644203800204c42668591092e125449c88011e1a03260c783dd07ae488a000c131099a535c25581310b22133413e94d7092e12542ed8939000e17dc000933509f6063c1a78575009202f402b9037172a0a441154001800e04c426682791272177c24b84950bb610a41b988011e1a063c02480bb00f60004a0082030191000649c8131099a164424b88011e1a063c024800704fa0dcc13c85df0bb617dc000901924020fac5ca8b2c927304c40a385db099a17dc49c8199271201cc03880d10bbe36141a78dc92802316c81b4939828e176c09884cd0b22001c0cc938900e603442ef94d71b0a09f4a00911305762cb415d84ab12720a8a561cfa9014a008c5614b419c763d9c78d8dad039704b400441318396189425480070396176c46d8be513660a0488581308ce70a3c3394ac39dfa063a4c2c2f106120c144c24a79a9ea056c0c844fb8886137c6e484fa94db010c71b4a5d847e0ad24afc2bb1659251e89586228e2316f46664689992a04a21dbd277192a328a11fc9470575072e00381cb0152008c8e091b92772125c11f8129031d08fe00381cb0152008c8e091b92772186424b8f3c8397177c2ed8007039629b411f83b702d61104203827902610ede24b8ff7086e4cd422084070bee1204311863d0a92015c8b6829103d6377438883b6847f125c0e5843714da110420385df0bb6001c11f8a790546297420390f524d601c4344895e94f323441948710847f4cd420385f70902188c31e854900ae07c413c8291047e07ac1518ddc94db072c22085df0bb629b430c8007080e05b413c8a7894db177c0e584410c3210dc2038a6d013e072c21b84430882176c53685f718e6372427d836516c129b630c84070bbe176c2fb926b047e0ede7be832d1ecd0a8e73881611aad08fe46892cf03e218a429041cb880e177c2ed8007047e072c0b582a3086629742fb88d104f2284413783b705ba14861788afc876f0ad42e0867b03463072151c4071b1a29b20e5c62509560a8c11f84070bbe0edc00382790c7a101c24090f501a2059c03881e91bba099c0e58279142209bc0d7834184be3c0a11fc625095608fc20385df092a176c00383410a420dcc536c8d114bb09e470a4521a876101c93583290a4223444afc7930eb309bc7a54521880e1c44738815f1bfd08fe31284ab000e09e420385df0bb6148411f809e8a430a8c3118549092e17dc87a80d101ee065a151c4070c4a177c30c82a302da12ac1db42a38c4a12ac2ef8619080e0a8c93583b79b1a0eda151c5db0bbe101c151807121ea08fc70a42a3800e176c2ef86250c320a8c4008495068250ec24b85210c32101c2ef84811e2a3c346ee8d8d21ea03442d181cb83963d9a290c495068250ec203849709021d6493d81c7003e4e4403d8def01a2168c2904759880e0e1433e895f060e29b2151c495068250ec203848122ea49dc64a8efb03d637741518759148f058c6ab4a1782be392a502cb93056927b61798a5c93cf0a941508eec8b47284457e81d50b45090615a82bb0b7a0902004c2c100111d1e75083331d5d1c660a191f2800f001c2b8cbe5262215c2344d1491c2250ea2b8c5db136618945f290f504fe) (ReplayFast.packedGroup 6 0x9e476f87471d422b0c5b08234821b181c2a39375099e25444318fd515e20ba40c5844708920a5c071810d19061eca4b9cfb70aea25561828ac292a305640ab8607099e06140c1937324ee00bc410909708921ecc6418ff68fff038ca6d46dd882e0d5a364c48311260bfc42e455da756224227ac863030a4dca209c607080e15142a084f5254e4a8a143cd0326ea15741438413167a33a45998b4f164a120c7c28b0c88270a1c9ba864108261b245958b1b165e431c58046c98d92120c76c46c996422e3c57f4413a40a1b22143d375050e104c90286dd05de26da36ec4b30dba120c17783b91f0a266236ec2ef1359104e1779205137d0a1e18c9375240a0a1c3ff84b7186a1bd420986dd1f8e0bbc4d146dd96ca2db42e487311589104e18c8c350dc21b7437a829b05e2448417785d1096e0ee4772898b0e7e172439891bf08251ffe18c8d7d135e174425d860f0ea21b644c7912305de2692143c31926ea1ffc25b8c350dea0a1c6ca8fc713460bd45424287863230d437a84b70ba2105c890860f0ea229d414382ef12a11ffe4d782ed05de25522aecd03240a15743ff8b3d19d22ccc586898713022d623ffc6c90ffe0eac4b9857b227625e418288c092e7260c18288ca8fff25cc18288ba8d932ce45938b0312f615ec55e83ff20761ffa2aecd030c0e157490294cb063236444d784b7186a1bd43648da505de26326d2c3ab21660bc42088447068a0ef41ff890a9b2b0bb453749af85de26ba6c8c3190ba212ec307874f20a6364489082f105de215a6c8c2f105de217a4c7c98f05f223526bec2ef07710a1e2f9828694eb29d417a83b89af715eca41495592c225544a883ff1af9347e1fd8bfa930b0b5468f48db930a236a6bcced91dbe13447684d77942e3a8a204c077081135ce110802e9adb35b4197832d1d2d35b675483331d3135ae0dd94f09acf39ec8944d65a7ca06148b24d6385e60bc44914d618c822d1a6a8ce6b1bf205746a84d5ba37202a49ca808d07e100266d78f4d1ed23c740048e3c9a0b37dc734815d1a9d32a665488dc9763374c697815d1c992e365c683f917612f8e6ad825d97c6096412e8d0497c72f8c6844d5b9a9205746abcd5704b209746b94d579aee096c72a4d499ace377c12d8d68813b02747574d3f87020e1c7c74cc5939a3312696c049009e0fb2694c32928a5308e2e98c229a4b3f34a744d23863a2ada68fc2d300f51ce67e287389a3312dc685c4d50c6a30d229dc31d0a7533ce18f8317119d2d8e6028fac8a231554a2342558a2209521fdccf307f60ff45b14d078952340e3138ee29a03286450d4cf387fe0fea677cda904b209746c84cd18cd61cca230c4611bd530467338d4d02ba37ca5d4c4cb22b5035606a9310973705745cd476b8e661dac336452982ea3042221d17d0885131e2b094c0837b06f460b43b38766131a0e1c52903851f061d987c08b8f15fc8c2403f874200fa28ac4c90a29160e2c185c696a317e45a843fb97520fec5c14ccd87da30741f8804f172932fe27083749947132c3134a6d808e29b2648c54b0aaa0fd2628c625065504c68ae934d08fd005e09883cd002d30f606f840c88df063423781929867357c7038db51c8230cc39946cf9e7638ac15f8f2e8a17142c3674c1d87da434c60bc5510a920fc2510c4c907d9286651084bd096e2862510ca39096a2882602cc05182e23cc25b88e6982f12d425e891a980b249447484c3122105560418154857b0afc15e8e2097c7096c69b4bd190ee1cc44374bcd9f663ef47ad4bbf9f163dc41988f5a96ef3e1c7b683311eb12b0e65f8cf3138d285e1998eb092cf2efc8eb8be317e12506819903b15e91fde27184e10aa2152486544c197062ddc2608b6a8fe33dfc7c48f388cfb09bc13889408aeb15d44928ef5121d15d66808ef51921153650b8dd089eb48148dc44f38576046415a4235846a08e469144638ba2182c82f84628887444c0f5829105650a66076926f051e056a0d4d331053206a412642a3876a3e820e1c1c31d11069e027932306da069a05ad22d0b3d019e52e81ce802f35b4685815d1af100060008017203a005c00080b505460d2c0a1806704f2186c2a4854f0a8217dc4b3422b809208aa151c0b50002005c30d85490bee1e4405a8001002e49f430f832905464b649088dc5031d0a8e15180011dc50a8e00b80010c3602d44cb85490a82456c2fb82a30fbe110c21b85c1179a4d0487a42a3802e000430d80b50a92050c2fb8575158502d60008017016a186c2a48c04848b26cc13f41d589e61fdc3f840b58002075400b80b5203a4b640c7861b0a92187c19485f7011250120f3c0c7019a36620ead211016903262b0856311bd02d605a84a70191041e07b818e819302d45f280170002186c2a0860121ea492a05ac0170002186c05a85410c3e05ac301924a816b005c000861b016a15044af40b5802e000430d854d0a9e150480e861f22b607542268421016a101c77181072926485c87a9341086902d624b80170002187c0ea844d084204a480e915b1dc6101c0ba921721ea10d403880c1016a17840f480c883ab005c000861b0a9217dc90081d50c360a44149901d080e15342a7861f22b63b8c083c175242e43d404a843500be041c9a041d5802e000430d85490bee48042a08495092e153c80e861f22b6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10cc21f80a7250a159a073c5df00ce039c07c93331d42109c50b40f98c4e4ee40d085f50bb6177c24a834f1b1a17fc219843f09ee073415a82bb14ba03e47ff807102b64d9c207808f07da264c50b41cd8d32073463f8cce80d3109c4a2806881cf189c2fa866501f6039a0d3c26f0ffd039e2b986650bea056c0488089132d026e6608d2e80d308ec4e1406786da019c2f085df24d64e24034831302f2026c4c98bcd17922fec5d28bdb0ba21e3204dc06921ea03440bc926b2712019c2f085df01cd01a687a8be500be01c4908926b2712019c2f085df00d205b40d3809b039f16fc0e741a7834e15543029155088213ec14341a7895610d4288409b813616f43de409ba2da43c2034d0f501a201c4039926b2712019c2f085df028e01a42fc82990296026c073c6b70c0641a4255843512a1026e4c98bcd17922fec5d28bdb147e174420b83ad094653da034c0670bc2177c935938905c22f342aa4067834e143487a9389065249ac0b8816b02f205d403393af0d6e01a42ed8ff30c0612ac11f8e411b6a3db40e58f2280d34e2435b87f70bca43d45f2805f00e201cc908926b013617e4578862900d1026e4a887ff04de17e457886290fd607c4552843f01361e4a033c1a702ea05e40b5926b0a1a0ca49c4921121ea017c5f2807100e605c44c9868901ce176c03340e781ce1792344ccb9187232bc62b81cb0f99039e31389930bf22bc431481f100d2039c2ff8cdd1949143628680010aab152c490423f89563d62034c6270fd610cc21f91310c9e01a411f450d8656069a033c99320d217d42aa8c3f0c0a4554219844100ce14322aac9930a563f74834454b85e22d0a288c92117f20bf45a141a7a712069a0e5c0c50395109e4a887ff04da2b0a14cc5110aa617e428885bd05d5069e87a80d100e6069c21382990c7a361214cc1a721ea109c3fb807100e649ac0a382990a9615540b38bbf12a21ffc13786cf1e760c7c57545558bf214422a5c299034e49ac1708bbe88c7397c6a1815d1bd10b866b089510ffe09bca824299a1ea069c21393af0fee2f94068805f00e201cc908926b028e176c7248d8908c614440ac82e11c9225443ff826f01f649dc41085c122da2d4414c8e2d154a193c3c9451181ee335a231c42721ea49ac0a385db034e4ebc1ad80d100e201cc24082f719ae045c288854b17922fec51f858908c5152e3f8832d194114466b082f10ae9109e1b68427034e49ac4c98bbe8a1b039c11d87b2884f43d45f2805f00e2484493581a7028e39243138427132614440ac8c1305c3176c93b882122da17047fb82e10a1a48149ba8067047d14362ff843f04a21432288d0f500e201cc0d381470d12335a213c1a7084e43d493585db01a2264c0d0933b139a1fc48748ba48a1b4e3c11fc23b047d109e87a81a7132601c40a3807319ae392466280f685ef0fb41cb87f703424d9c824850d07e2151428841d98a9615541f841a7a712069c2ed816d03b20004266909323622f245d28b4315ce28fc2c58bf283b343d40d385db17ca4844935816d02ee109c3028fdd0c064554220854719560b9c0ec828705ee27349f6442789562dda0d3c1a706db0004278834392420d061848bf8834f05cc0bb816d24d6484487a807117ca133c2f2805f1b12069c64a927705ce470c1728fd5076e2bc48ef81e31046151c147843f06860db4938874705ee213c19693ec85ef2f8c4a28a3e834f43d45f2926b00be01c490881a7084d08fe27a89c6834f39242208433087e17fc4189131139a0bdc279823f05220a4c5ca899927da0a8c1a081b7034e2f8c51e8a3b147d0bde89891fb00d225cc143899927da165c17b49999bf6058c6a9499199c22fda2b8cd4f02c239a227dc4fb173615c24c7cbf30baa0d7c22f498b8b76549400141cf960e0baa033c067265e073a4c0cdd503fa092a4bdc5bd0b7632624bcd3f11d411e2615f8edc81cf3d347398d591c023da407391af0f1125ce7c08ef91a9a2c247b947eb8c0e189a15fcee709a23b5a0aac15524be474a11bc2bf0fd501fe03f823692a3452c5fd47ff99ea290a3d9c9911336270a3a3c925115e310443e8e75123d1ca609781351c1908d611a8e9f1b063ab470981cb1d1d19063208ce88d930c9480f458191a232a2185c1a90b810bde17b89830616299a209c5d10ba622aa1fdc3fb171908d674f80c51b0508ce0968e128203160430840998132150c3038c9c8133340c11a842701324814209937517be2fec5db8bf11706271c1a386c910c6052c25087290de61b1c11981008d93271c17f8aa288274814217827928ce3a82086c5d10ba62b4a04ccd03046a481404c89c7060a249204ccd03046a109c90285f509ea02644318af1089240dc209806f015618ba04cc2351a06481421384f5013209c413c8ea0813348149dc84f516fe452c4908099021a357227ac9c3137226c45c78990885f270c4dc89b1134e2b0c4c8857b0ba24142213d205084e532c5a34427884e0bbc59a8b29160a2e3c5a14427a88225f2209c2ff112d0a1ea1f88c4846b340c9ba85f5050e08d430385470ae613d46bc89731906104c4319239276647cc016802922ea109c9974413a72a10bc6c6841289eb181c2b9854709ea10bc76c84131b1a4ee42a644138d92157211ad3750c0e48142a08545021a35e420987ff089e) (ReplayFast.packedGroup 6 0x135c37e86fb20a61ce22a5cc83214114be1ff906a808b011426b4511a05214bc7e4450d89761e7c55e44fb89f62d741ff8b9689f70ff48da43f987f22e2a27ac0a90c5a02aa260c31f2611128e5098994886f09ac4da4435863e518480990c8885f02b49bc442783ae3f7a207c5230d55102e6af81631c0d101673d8b1286d3163c1b49144880326142f443c7843e0c5c2004359a7ae0d621e1c9850bcd0ec62c785c686db0c7c3f74341990251c2187d0950e090bde18c86eb0d2a087c1379431294e0f1c9bc42e1838a3a4a0e6c5c50b862c7a086c30f05fa296a06ac30f05fa297a014c0d500ce00a42668591021a09f4462410d899a535c6b1402980ce241c06a8029021a23a40e682e10682247a170c32905c1043603388e9120e035401482f7123e04341a0c6250bc6244428b8297852e18e217bc067118a00a443e82f70682244447483ad124209bc10f857d0be6235c65285630bc6145c291859d078624721a0c62501a90436033810c85ef0bcc491423f97b22b6c8738a3080cf035411f80670652039e312917a80cf08fc06a925b06820bdc11f80d50052039c17888c91622019c1b640e781ce2cd21b6c3ad082e18942f1849b0a2e502a1a1c72327a10bde17b834185e22ca217bc0d5047e496c06a823f005218948ad85e30962148c17b85f1082e0bc45a18a0116222cfc1d684db0abe126c379901b22aa25f217bc2f116690b863129092852f42f49d6423fa8ca03540e6c329154245944e2406780ce2ca20d3c3b1075e054a06ac0d5039904366b188c481ab069c11f810d01aa08c441d85730c0e129c1808aa3051e4f94404815903760d0a0d3c10d06122ff2086c10d06822f22063c0c7080a474a086c2e1047e0a5c17b81a70cca15cc8b293e5240a0c4c0ab8159021a40cc3a7905327ca052c60d82230bf2129c91a81bb06da520c9cf882714522f145c887ad10962f1a1b6c833068720848b642f788160bdc1a0d14b17b6105c5738a5316fd0bde2bd834122760eac1808a72852f271411f8aa122ca4f94189814b052e0c245e54297861229043928bdc80a31724028424586be160a11fc2f1168e358459485d1168615ec305874f20a609120d1d3410a5620641d183ec80d313346c4862080cf2cd425f8b108053120403484b10052000426680670c4a24845e48ba517b6152c1949093131d039e56d8a3117b2162c5ce4067805200041a14029839a00a403380d5860a271a033c02900d208fc1788b46800f17e4003402983460354033806901ce341c5f289b3052e00a206ac2f700d100a64d98be5050217d425380ab07b231340a1810f0fbe1ea401481c901a90bde258836c852f35948e291550bb60dcc78f80a72042009c82793ff26a5068e07380690962133c0d1836d05ee0c4c03484b106da069c30883050e9e13d4829829686db152c2bd82f116522cd4a408244852f069c2fa80690962019c902857322aa3594111843f0882176c1748f1f22620dcc141829725ba212c56b834106da105c205c301151d0db6859919314e6172c5be434186022a5a17bd1c305c30c1427a429988823a82122cb29160a430c59a41a78af646a2073c1a701cd08fe6b28301154508ee182897c834f01a411d82f106020c140d3423b80d208ec1788301060a2d1c5518d65138d08ee0a58069096208fc11d8bbc847f052c2bd82f1047e0c0418284f51aca520c54b423f8af6520c59a423b96d60eac569849f08164eea0d3cb43153e35944e141a380d22a844e28d6528c9041e62186a90d9101a6034800112422f241a08a3f0c4a535c30f915b174a0ca45f98ae70b162d0a034c06700d2041c48385751222068c24089250ba209a4490857b21aa1d4c3a886950dbe1cfc08b8191031e0c4c056887d26f214f489d41a381ce041e0838be5048a01a2083c1a300d208ec0d38497034601a40338441020e0dca0d3c067034e3b7c0d38069047e019c14c41a7834e068c034823ba40a09e20d3c1a7034601a4033875f087e10cc999823f092a125c2fa85db0bfe44c4698895512a2259c28c823b0b8219540a587ff05c235fc991899117b252145e342e180e2034c17b8223051e193c9ef41a7892e068c034806713260b840d3810781b217d405593390cca041a170c993047e3b7c4c98299a666026a11fc0d923d1069e76f84411761068e03387b9061242d207cc70d031d0356118842f0156549a034c06900ce129c7508edf034e2542034c1cd034601a40338ee680d303e40d1806900ce264c260823f189a110430085410ae6109c6ad880524fa03540c7423f80d203e44a885f500ce08fc24a8497132608ec083423fa672069c86e41a38346073649289070aea2484488857b082e43543a790532166235a0d1c5df01f201a424b806703463b7c03381cc834701a407c89930bbe17d424a849700ce07340d18437047640dc314927d188d08ee2a885490fee016491141a39002068c1ec41cd8bea11041b992e903474ce408340f980ce1ee44a88627034e3a9a034c06901cf2494483814b124215eca41891080d301a403380e71dce109c75340e780d245540348067249501a603385df0bb6189c073815901f24ee4034933324de10dc303854322d901a631385f50bb6177c6c69175069e17fc219843f09ee068c03440f98bea413c3328573044648146e4917504a2)) (q (ReplayFast.packedGroup 6 0x27476284a90bce484420547d3813a053476284a90f9e05e45bb47cf813a05347628fa48f9b4e343c947c98ba62be23dec15f1ca11e4e69981631bad1b7e703815f1cf1196e32d8f508d4b33bc79d8f0704be3662242cded090a378a32dcf471b323d0432d8e608be735449f68be3048d12266848d371a2e072c6a344859b7635a40e58dde88e711cc3c940a381461222231c46302c2058c6df44639a1e057c68d41a5834a50a215ecf0b057a38ba1bbce0502c63572123cd01143247aa0d7c4790b7e2102089d2831692044a051c41d0225026e04d8376813b02740518485035e189c3f585f50a8617ca0d7c485014602740d7816d02f2189c7ea9205070906be0518485013a189c94887eb0ae62cdc8e08463013a028c31387eb0ae60e1424280a3013a1fac31381690dbe4a442b98b370a8205ac0a685430bea03ec3de91c10a9632340ac9277181e07ac13381af048e284435247bd8ae6059c0b88fd507091ee601788392739048e26881228f5311f4027883c8e7f37c40af8e648d4b130452743fb95fa0c641fd44f5824a0b5a242c0a3029a12146c692830c5e49bc7fa92cb1fee10745a490f30992111c78285e8890b027405184850a9a189c90284f4890b028c04e86270fd60e4e2b993b88717134474f433986721ea47d5838b1f210e3e2428e4286730e341c741c783d607a40128071017d043673381611a99028e0a6809d021a1ee43de84a7083a2d243618489024e049495880a3015202ac9ec802500e218a40e386a50e7d028e19c80e325ba070c8158393014600ba3dec4a701ae06640928b488f7305343dc810d013a189c25385f5083a2d242478489024e4ac44c583730c5a333a3dcc10d013a0534253841d0c4e074c2fa85ff1692123c361848902ce04e40b881272562262c0cc90ef067203741db81a907090e3e1c3838f1f2d1ea61c483911f29026e04d84d11a56058c6e7478d8926124403d473f8e7e0c143c68ea288c70c0439f8463060a1e364b2895b096e2562292c31d0ba642c492942038a4a080a2d1c663196e057c2d1430b81de0c2a3afcbab07fa300a2cec15f1a910a7e69c8ddb053e37b20fbc3fd12e904360a684c9060204340c2816d03ee3fd47fb8c830f7907de086814d030a0c0404e84c90962129c2ce875e821b0c040a6809d0c4e17fc2fa84c9021a06240bc84a703ee101c20e848f0c7e11ec32984f50cca03bc81b912500ee01bc2f480a727c2009c2848374890b057c6e3410d8602053404e86270bea13242429283251e1d1c20e847b03ee101c086818d267218fa242c09d029a189c253859d09091d7e1788a6114d6296c533855514bd1d1e9598115238a4aaca0747398cca1ce21b6c31906d90fee1fd8d1e8ca7391c0af8dcc8b3b32543d5848f083a4ac431683b70b3a0ce4558462d891e1074686815916a116768e1925706e512160a6841d0bea3a6c24785ff09924ac44c590ef199e335424285e91e0a4c7c4dd847b275205cc0548372890b17fc6468c0906e60d4c05392e31379043697b85f309c632fa04ec625090a027206ac4b51f950276312814d09960c0431687a9013a0ca45508edf01aa12d4086409d8f5218b43a3875f029a132c089830127361e34093812502f61ee40ac859d0226027485b8d8c8b3b359c8be82d7035e194c2ce89de8f7b07dc04f4489a5064a3c23c4123871a1222089c1150226471409147b982b602246c647a98e8e12a23c9c3991e551e36265819525b236323afc4a90ebe4a0c2a6475f829a132c0c792d90c5d1d1e0a684cb083a2d24361812725061aa4958858d28963c14658462d8c4a18b239fc7fd282d18b631684858602497424246df8a961ada364d2770d3107de0fb8a7c821b043454040d581aa2a6a355c395081918b6312862d0652193e18084848c5b1894316438585e20e12316c14d09964e6c36492cd191a0c0490b862d02ce1aac327462d829a132c311939b0c5a48444cb8309215d1b265a492830d534ac480686c28c9f12a468293c906624f8a316c47d21f60e642f4414d80ce1b7c3278301029a18b40d986c91dcd18b60a684cd0dbe18b4327830122aa1aa439f8279234d1cfe4f089db13ba1e8c4ec46df8c5a13c40a6462d8c9e0c040a683090dbe0c04014814d099a18b236fcc4b0909193e0a686250dbe0c243278067060205342428a9315360ca42598a5720e6278a36fc14d2522189436f4739844615cc4cb8db90ab51b7e184864f00ce0c040a6848515260ca493b8a9b0c7a295c0f189e30966419455446c9953212cc54846ab81ae4b640cc8139032d1aa64b0895712a61e8c4ac41f783ee29fa327c14d099a019c1808625061218b65498a9b155a1e8c540462980e226f2310d34125260662300c13901ed17ce09f90368b974a4c2f445c7862a0c5c50689f08b3b177c6468d78890b0bc41848a68875f121c26a430d861a2bda0a6c14d00cd074e02f8c4e829b05341808aaf153a2a5453d814f89660ffc3e4414d86022a940a68a91151a276c18f87030f3e29ba0a6c301029a2a644f0858911d629da0a6c301154a15ec55e87530eaa1a5431a859d1af644ec47584d509ae053c0a6853d075e121424384030fa61f3c4eb831f04de098c0e98a548b3b2af43a986eb0af6277413794ad14e1162e13885650089160e1ff80448acf41fc4e7455587fa) (ReplayFast.packedGroup 6 0x21c4f68a888487090c12a82eb25b64e3413a42eb8486095496d800505d609d663c85dd04e90bae94b882725aa1dea13acd810006137c3ba425584864b6c0028003068a154c2de84df18f2177465982e9118e0bcc17789290cca0ee2121cc730486177463b8c71187600142ca42438a86180c404419f80060d142a184e5041a4e3a08fc5530b7a150c15c824d1659045663081ef18c5033e4028c70812b000c1c3838919c5021e001834509b1016618e88a8800b001402c938900b200142de84df09ca021c2ef926b029a0acc04a8dd50fdd021e02c800524d60164002854909c21394271814d010e178493f8c5325ee43d437780d1244e06f41ba8844810f00142de84df09c2021c2f2409d92e2179204ac0592422001202cc00500060d142dd85bd0b6a150c2728059074202740678095022a177c2ed92e5056626040cf938e822b001404e80cf18ba4ccc77140f98c761a0c1a6409d80b227449c687fc80b331cc00280f9013a123c38c8c5d02860454248805900060d142de854309ca047c2ef82b3069201c49c782318cca12ba08fc005013a1a2428d40f9813a016400280f90bbe31cc00183450b7a150c2728441251e146c4d982b30cca4e3a07cc0f9000a02743fb85490c361a244c9851b1dbd03e6002809d0aa616f403380cf0f52317408f9333030a06f476885c718d1033e0a6800518f2177c2de84df09ca1fc204ec059000a15242dd85bd0b6a138427284e3029a03e404e9027092227443fe82b5130a192493f80cf199a095204ec9d1029a00142de809d0ffa13842718005209203e40a680590a9216f427285e50c360b4c93f8845244e0f7412182b881f3053400285530b7a150c07c848f09961ff43d482b5046206142ef860306da12a466140f9829a00142a485bd0ffa060c0c281bd099e187404ec5df0569016600285e1074a176c02c8143013a12642208cfa80b300142de84df09c2016204ec5430c063b146474095a51e31ca043c2b3041e51c202cc3410299001604e800503f20164002809d000616ec2a984df0a86138427180870bd24b6c84e807301a2035c06e8c17049e0dd423b927d00ce296427d8c2519d62c24642408780b202742dd85b5010e053407c897b25e611e404a806681f312ac2de84df09ca03e204ac27519e233dc2688ce6810f4a840024059800a027402c85e9029a05cc0438109012a07e417540958b763362043c553000a05dc0b68551010e025404e813f28560662175c00500b217a40bb84e109c64d541b1806702f205b42a985bd05d6053413a8ce70b8e330a13ac5bd09be139425780f98cca25b2043c00525da027202cc005013a154c2de854325b6427402f80d101ae0374127816d104a05340bc810905d651b446d4005813a16f407c8087023e00142f4883d00b103f600180370712201437340598b764b5460b94ed08ee019a002c09d010e047c07c854909c2139496d93e7085231c493f8c31000a09d463e8059009605f4609862301fa08c202cc003071216ec23c80111002016452c4275800a138404e80871fea0b4c26f87ca800b0274001800525b6360407c84df25aa09d43bacc6118322c2463b42758a86177430189c4810f3174002c0f9013a021c2f483f30b764b54033847708f253b400280bd182d021e63982750eea027496d80f900060d142dd84df25aa019c23c8005010e305c6378cb3185e31d41e68ba28eeb02740a085bb01f2137c27084e30bba1dd496a806708ee0e64664837481f3027407c88310bd231cc427c84f095520f63e89295041e20f2427c5bd09be139433294ff252a20f61598ff69063027407c85b527ce25ec41885e30aa616f42558625046206143d480fc9003000c01b88010dcd20c62a185dd12bd209e964941f1aca37123f8c2b323924ba23e7c6270bcd03e66398c5d18f2154c2de80f90c4a0ba4118904101fb0db463440f9813a31e407c84a9021203f43e78ca324f91f3ea2486268eeb036c96e87748d13150c301409d8a9216ec2de88190f9e02743f885e9029a059c0b5816919020adc23c86230fa219143448c1713251fc604e87cf1032262c2dd84e109c6427403980d101be305c1ba847702ce019c52c84a709f6339a04ec09d1316129c3f847cf903205b440c809d0b7616f42da81730f9d027640c85bd289e179c15a809c885712ec25e880a820b10ac082481998e6262c2534809931612a2402c13518cd20060978c488ffb31ac62c47f198be30a40ae8c4487270e4c30343e3803a018408741b787c602f40db47efa52207223e7c1d302ee20c22e3c5c715f910f621e920c836f0f940db47bd948e37fa394c7bd1bad08ce39482331d590ede6a981611cd905363e78c8d02990e161db8159005d05360a6809d070a1fbc27ac48f19950e160a68385022603e43e7809d0bc6085427a8b490fe103e63fe93390f9e0e1404e80f9042a178a3f8c4a71b190e163f8838502da1f3c7fa809d0f2618a47d443859002053404e87cf070a17e44028c8d21b52016959814119b625321c2c7f1070920063e787f10c5202aa3ffce93201918b60ab862d25611ff63e7862923d11fc63e78c8d013a45543f7c09d24951f4e731815f1bd91f3e3e7809d029a3b1466547cf8fa6485c3e747a9a4c20b8a0d7c1af02d6056493b87a8835f11f402781ae8fa71f3c0a687d30226))) (q (q (ReplayFast.packedGroup 6 0x434443887d10e20c6461a86f5224221ca0a2c10d110e21f44388319186a18d45538872821b220c0a2810d223221ec43788790bb221c4144887510fa0ff49158873080e33b42d94145821a132c924887c821b21c431282f31109029e053814d02f205b48c4854b03a64a4497b817302ee09040868521242e118c0a293130496265c15181c503760ac45a0844b0b760cba225c821089611342ef91550955118e8c484632626092c889860088c7462409f85bb0c4104362a5855b213e402409f82bb2732043419684628ab7074c94892f7231215c42ad9313027e198c65b85bb02be399a2add1890ab515c60e9929125ee46240a293130ab716ec08643b78522156a120c14d02f205b48c480a70b7609040a6817902da4a4459b91c102e605dc2e381ca865f129c2b84241829a05e40b691892382029c2a582410b76462419782ad076e191c1ee84ce8c8f03f41dbc5f511b50cbe2908c10848305e40a6816d23124a4459b91c1014e152c26482410b76189c2fa85dd076e0434197815f02c215c46888645894e185615685a388760bd2197cd1d1cb208e49de85490b2e2524a4189b4848305348c485bb1aaa058473740a7829a05e40b68177099a029c12042678b7e10ec15a4241a31213c446d40a78bee074c94892f7242e099c06b9211014e4c4c84e8027011a022c09f9237056a09041a985bf0c2a112c25386de84cf485c2fb854b03a646246dc824b1f4206ec1338821065e260429085a2865f17dc22f42678bee129c1c293e3065e099a310c62106661f4a310cde302be3962300c5bb039718043108d3b1a2e34240e58d368c4305841998e588c03351c0b08e628b771ab42dd45c7a226316a2e0c57d0e2d16ee1b685ba806708946b94019806600622dec2b7119e0c5445c401186be00422ddc9f5062a282a2dac3191a4516565688b23062a17c45b38ad1144a2c8c5dc83ab0ac609bc348455b83760aca2a9c5dd1b0d154641c84a88a93250ca0a44a3942624ec2514543a6724b7c128453584de3bc2299c7cd0e5110f651b826f17d109162ea82448007000c21e430b80060c2a294c0030c0104ee001813a800f000c00341fd800607f228dc0031ad513ee00193e089cb000ca1240f7800603da0f8c00303e10246001809089c7000c64b44e18006307a1f4c00307d1137e0018fea86ab000c1aa40578006015a26cc0030f2112fe00187de895f000ca7844a9800645b224cc003206d03ee00180fa87c3000c1f0445f80064cba21ac00324190fe6001928087bb000c3a04387800649421c2c003243103d600180f481df000c077436380061d2a1a6c00320090d260018ff88683000c2ad42f580061702175c56129550b4630688ac856f0c7c91e42758646326a139c09721ed09a62d2948c84ab46340e285dd0575090e31c8a3284630bc456041bda4ee0e12051c0a321f1067e0018141227a170208fc0030bf245b481b4115a646242207ec003272d033e81e8692819740c482d85d3116502de2bd858711dd02862c48434813b0c6c8c5407f818601fa002c12d0009025681a8b530e35021e2f8872e8103158c71c4075a32614d4299403f8b921c2a008c4bf08bd00160f982d08007000c0e980108007004400293890005001600280030bd21f4403a90a10021001600890a3000700fc008926b007e020400880050bb6000c1a285530a861394908929104a24e3c0434005807e001404e8010810300fc008926b007e004400285530b7a137c2a184e524224a4412881c905664a3c04a40058022427c2f085df18a6150c00880050aa6137c2729211252209440e480a0807f020401f85e8810316d405b897b109a1774008808125ee1c9a040c005010102de42680110bba0014001855309be150c84e909f01a2035c128819f095613c404a84a7016e305c6028cff18562c2464440b7802200142a985bd02da1ea441281091659025600880050aa616f429482e3023d00fe00884df09c21882008cc73002202dc01f8095088216f494782b30462543a05bc003068a025401f864514c616f415b801118f2176c00284df1966226201fc0110bbe33ec04a84e509c249fc10880110bc205242ef8005016e038401f8637019502de00885e109c2139493f80950292177c2a18603016e08ac27181bd06ea00142708845129e24b2065c4e1108a1dfa05bc011092a12ba050c003068a137c6008926812b004463c85df25d1021e2a98543049a000c1a284df195a33e4643950d04e50206968800309be23fc493834711b9004663988190022090c42785e88023090c2f485530b7a150c17480110cee0fcc12882430b7a17a43e8820f056600145964011848617a428b800504aa27541cc82690022210c0438c1900060254067822d0cca36040d68c7118de316463680cb07764c1c04083372022192c05086470d661d0c24183f92689021e9d380b68023090c2f4825513aa0e6404385bd0b6a137c27291c905661d1c941842900224b0c9d38c71022a31b4624845b01f909a612a82430bd2210c12185530b7a0ba412a82690bd2145c00284df0cca36040d6891d0e86248a134c5e904d2145c00285bd09be138427291c9123a247c46289210566157c2bc88970b360bd485488610cca248a12ac24325d1021e12192e9048617a442182430bd216f415a92bd14c6154c174898b0cca) (ReplayFast.packedGroup 6 0x249405c83dd0506081420e84c9018e247c81188ae818f145482c919d0522450a05cc029083a08143128925115e174c193860d0ea21a7405c84c9169212a408b82c7112d02e647489210c4a249410288af0c1a1d4c3758fd911ad020e247800080ef1894018406da2e246341cf85db249d016e8888030808709fc018403da412474a018cea7018e38ac0188f5b02da05dc0bc8e611b323cec07480431e0e097c161803d0cae19ac343823726021f0c7978deb1de60ac402ac14d040900f60638e2b00623d6c0bb816d1cc205e479d803d00863c1c02a8f551b32097c041929b017203040f383c522163d4202ac2c31b32097c228812f08b6046c7a3866f0cda1a2c32c929b00aa079c0ef8f5109fe4e4a021c2db03c600c47ad816d02f253f40188f5b02f23cec16d81e9212616ea01ec0311eb605b473081771b32020c0638e2b01d205e479d803d1eaa01b4336865900863d440f3931b263a02cc7a38f07078a142c0188f5b02da39840638e2b01d200f47aa806d0cda19640bb8d9900863d440f381791e76020c98e8f071eba46cc8898ef2808700c47ad816d1cc200f40818f54807b031c71580311eb605b40bc8f3b02ee366416d814701d6010c06f803c808700c47ad816d02ee03ac73080c71c560b6c7a88043009e11b49ad8d4500b63d041dd82a280b711b41158c4d0cae33446f5404380623d6c0bb8f5103ce031c715816d1cc203a40bc8f3b1b3232d47a3865b065e0e0402d876b0cda37ac11b875b1e5d00c60638e2b05b632d40188f55028e010c6cc804901a2305431b807b1ea23d1c1ce845d1e824cdc35a86710e6603947ac4043808639840188f55028e031c71582db00ee114422e8f47009e0e5c31b935b1b1e030401484b309723d640aa844108c101de056804300623d5403b80eb87420e741cb865a80ef031c71580431cc200c47aa814705b632d403b807b271203047a883cd23a6195c7ac866b0e6603966f580ef23d901de02180c71c563984074804f00be3d1c1e8805b0cda0d4484e8f2e80b7196435e933d263619740828d44808700c47aa80431bd64ccc7ac404382d236640218f51079a079c0b58f3b00623d540a380c71c560b6c09580e50f7e3d1c02783970c6e4d6c6a2933d0cae1984335811d046e11447978be50c5210a49af404382d63cec0b48d9900623d540a380c71c560b6c06f83a1007b3ca403d8f0704be1932018c0c71c56115c0f78e6102d23664018813f1bd61ccc01e866d1ea2196402180771a89010e99e83c5081100c697b81d303de39840638e2b08ae04bc02182db01d6016c0cc9313274a07e40608d4508523d44018812283df031c715845703de3d44081c0c71c5603a403686690cbe037c0a5848125ee07e40818deb23fa3d24a6741ef88ae1344371405b80b605ac0638e2b08ae04bc07581ef0d9e048433886c103f2484c24641ef81d64e9425880c70df23bcc0fd81ef1eba3c1c0268e7f1ea213445a4802881d705ac79d81691b32031c7158457090212c416d8deb01ca00f47a880df01d601ec794855b1e0e097c3dd4351818e38ac0968237023a3cec22e81791eb50cbe7a38643079205dc7ad42dba5223a9a082cf5125523d02081d2a308c103ae6f5837d07420e6c1ca8f551e82533c7a38133066e0f4422a83610d76197c081810505360532063c16f1b3204e40cc80c71bd6059c73081731eb6030406b80df1a8a11847a883cd267e474c7ac8f41094e195c214843f0cc23d5409991ee818f059c73080eb02723d648f68ee9088a3d540b98f4102de3d6c1c48d99033207e406b8f511a8a0f341dd84d1018d08ae95790ff1b32079c1e291d283db03eca03407780ee4a8a0a8c1511b3e3da41e58f6482a305446cd83c91b3905461e687d882231e846b840cd82a2270461a85ad0b621bd49d0853d0a6e0b6a02ec7db10820c4c197403788d611a4211842508ce1244249822b091e11441e283eb0a8a180c1a884a51f623d647d18f991c8229b469f80cd0cba00dc35a85c703da0174095812d1c0e3db416981108b8f01243c680d11dc5046e07482c3023514162c281d70a0916ce71e8f6905823c722b8c65507460e54a1d455b8096440226fc41d09bd1486194814d0fb6019a226c4cb00510bde40f93a3163a00a447c814d05ee0c144d342f7a7ca05641209238847f2c7420a8b34828b132429084b1047e0bdc0a282f112410516178891d05e2157c26d831929ce1d4c22694a702890bde2908bdb063212c4a738753099208fc5eb84db173a157c17b8a30847f156c5ed831929ce1d4c11f814d122108fe389891105f226e4170918d0a2e08fa2adc2f10ae22484a4488e9075a0c64a73855b0ea515c64908923012a235a2adc8d7194a3b1a290c4cb05e22492226c3ab075a2d7a197c14b19250a8e151844d16e90a8e5b588d3029a14844c6832f05462c042fc828f27ca052c5b4835708220bd2197c31306320cba290c30511a5118e0b593e4889b11345b9830911a511365b88a0f04de1894225c4f11d4e2e8413c432fa2ca2c02151c2f111a509060dd8550840b21ec0a2c871021a221c43e922b17a2051443a887105e622142fa8883048221e420e82f5040a0bb44364205848221e4086888710fa12dc438831929ce1d4c375857b05e62214148946f110221cc10283ab247e3b1c28c887e8483)) (q (ReplayFast.packedGroup 6 0x12c7668e171db61e7485c432780d210ac03340b58af602d2192ce231e32116c79043219f86182a135c78f0f4a09ac3e242d78ba245aa091c5690245010e266804284ef012402781d502f23b3a021c0430f6908ae3f087bb03ae20aa104c83307fa20d2101c71f295907ee1af883e83931e9c7cd406980d21e1c0e491550f0a07243b6820300d21e1c030805f009e018c03286250f164eec2bd87510d3a07ec3b2820921d6454c3bf8b6f0ec1082602f8063065609fc82741fb83f601a43c38061003a13cc08787ab0ee21de4475877683f707243b680690f0e0184027804d00c60b5c5d091550f1617743c2918d0a261df43bf85191cea1d820e4c76d03f61e2c2e9875d04060c4c3c293bb04e2159417f875712821da4358851705de0b1411580690f0e018400e801f00c613cc159810f03924dd42b7844509ed07ee03487870c4a07ec3c2420380c2017c0cc805f009e018c03293bf229e052c3bc82090f16489426584cd0efe1e14206827f0ef61ddc3b981a50405082625882090ee6161c9cf86f50eaa182c2e9876c8413132410294850eed01a603487850bf60814313804280d31e142fd820504de01a4179876e80d3017c031827f0652018402f81990ef648943bf804f0092012c03280691ade132c3b9840d0eee080e1fe835f1e8507ee3b0804380be018c137804283c3004c8a7413d898e1b4c13b40f58afa52ba06dc4b5207100de2c7941b233a0e9482c8209006e526c09e807b0bb60a0c24793af182a3f3c9118c910f820ed407a82f5018200bc14a8514806f46741d290590412163ca0d81e100f6176c14185e108d610742df85b7078a114401b80e1182a036c3fc91f104a2180c7ff84a50566138461941e188d643b201bc03707d9031e1ee841d018d077e1358866839b10dc51541a584de08120c3d25b007b00f40c3925d23462d5a0c3c2f324ba00f418488ca807b073417981cd0b2200f4000818700d20c4c0d2857f043e09bc17881df05120784497890d279e490c2ec81d105961a7a0f0c26f05b64f6c9b641df839a0bc445b41a5839a0bc41024187807a073401482f1110a24a426d855f12320c8446f40c197260bd2036d46f20b20dc41b481e11e520494876403d899a0cbc2c8861b00da4d1c1898451039a49741e281fb06b212940ef832528de41648ce85db08fa061c0be81250ff22884101857107e603040d291111cba3cfc7a28d9706fe0cdc01e4325894a0d649f98bff064a0d841a18351064e292c50a8a450af254421a8c3f707fe0d445bd4327843e15fc274859f074e1c7c1fa868f085d077e266859103f612940368359268e0c4c0e6925d06e20d9c1928343064e19541b081df06a2087c5f38ae10daa2f821b0cae914822fd41618bee86a32ffc9f981df043e0c845648b850daa2e220efc1df142a1ec45224343887a09bc5208a4b03be285452283ab0a320142193d25d099a16440fd8371064a01b41ac84a5039a17dc1938343086a03f42e543438bee12fa193c4511ea6379c2388e2905e20bb447643258b2a2ed20fdc4cd00da020c20e86c301c612ac223406da68e0c4c2668591039a49742fb8325064e0a24141832f00da0f743618b4906b60dac08b80f5006639f45ca8343266215e42eb81fb1d12278c28b82c72116140a197d5091a5901b62c884cd0c360c941418327039a1294036832f06870bb4554432f8506070c0f4832f05e22212197c26f03ae3c0c13f80dd1d210c9e1928591064e1c545794327839a27cc57084dd15d22b242b18320864b4fdc0e6432187fe0eac274428386e2454a0f7c553233907360f78069062649740e6814d06422324192826f06120c9c357833505960a0c6c3905916622c2c0a78b3a850f08941438032864f09bc2bf86eb295a2c2a192d25d06490c860e6814d00d20c4c92e8321064b0c24504432186122afc1618b4d05b6145c8c688da85b7175c13790e70a0a40a42988342839b49740e688cc85874df435f86328507467400085e8839b49740e6832083f7175c0eb8506839b17dc0fd81cd04c30b141ee41cd83f61584034831324ba08140e688bf24521d143a486eb0d620a0a0e6c4cd203a17dc2ed85df0e3a0734130802b00460a1e0778a04839b17140e6918d060e25da130c4cd203a176c8ce88c90e3a177c137857f0ac20c4c2c885f7291a40fc3a285190d2a1baca1883f7076633340568187017a09843dc8b9312fe06fc15941fb83de133492e800103f50a0e13793190a2e08de2f4822b85960cd20fdc2050ede230413788c3096612ac7ab834b1cf640246bc840501c210020f7d25d118a0c2492e8b4483cf12cc59c409181da02420aac68502a9077e50a83ff149905560aa864f119905563278303028f0bcc445412f9a2a48742f1412b87fa15f42c5411d8ac60472091c415075610b2083c2890ba6041a08ec57f04de160a08dc4b70de61d4c414849a820b107423c41038ea61baca18820481d717d41ee40b981d602e48aa828681d702e48aa88610aee09ac072c279006102e631289250052081405c82f712420c7c07284b10992539c47491351221039646b80b9124200a4102826f05ee129c9ba9205123a0f9c13c94088173235c07288e90bea00a4312892501720f7410288c5064a244460290710ea61d3c82990390b5e1f5c2b1803b28a103962fa80290c4a) (ReplayFast.packedGroup 6 0xbdc147807b029627ac2fa8357082219ea03dc28f00f60b9417482170a9e14d41318d7b13460c1447a4263896e0c4ca7387530d2a15ec1a1893f04c607444b493cf03ae26a21a1c4b729ce1d4c3758695186a1b8431a857b0aca4134841830501ea100c43b834311ea4de413185d5013a140420b83af26ba119202cc05907720c1447d4281896e0ffc05a405980b209b6312828080b3016411bc9ad060a240a02cc20905ee139c13680590eae1ac43aa8635046d0d0e375853501ea081442d88fd11c608641d842378a2e12dc26a84d70902165c4f5823680b312dc2fa94e7062601640a6828f09c62574257426d896e157c1a187230e3e1ae47e2871b29ce169427781ad04da17d414784ae868715ec29a859a83cf079c59741019116230413088be81ab135ca0186fc818f281c4ff83431402035450584b7018e0d841ac8cd2818f0d444fe8a0101aa282c25b855513f217d406385bb02021e7c4fb43599402035450584b70af627ec1ac89f686c303541b68a0a86b3431c1158a0286a303545058a01140e14344fb40e584e2039201ed30b0079035606a86250687282419bc3090409035606a911913f1035650089ff096a03544fd942d20ea1beca6e8a0681ab281c1fe857d13fe12d41d6833709961b0c532835b14120f4c06a86cd0b52498a19bca0713fa1e8c4ff432f918622f487188be864f39140af8dca862b52e4461431186023f02110c22127d50bf617e8033009d0bf62c794e2859f08941da8340843f15ec25b83ff238d069e0d3849a843b3a8c2688e9c82a73ab475584d11d610216042821f043a054a143d14b17d612cc5ea42818a6a039213dc54f0c2e401a13bc85b05de22fa136c14d00b109ae0a6857484570eac1ff8ec6841323dc11582090483129c902422b86122ed2104c305134907ee2a480e4806f0dc401b41eb871a0e447ce41e1a3ce51e20eac3ff077a12ac5aa41d384de00c20e7c41d1d8a067c3db40c1840a09bc2254013802603020e4c013050d0176009805c838f004c2904033802600ca0dec0130aa106de0098240836b004c0de419b80260f0a088c013036d030e00981ce814b004c4c240998026026203dc013179d01c60098b9480d3004c5c9406580264c4a031c0130fb501860098b0680bf004c578404f8026212a026c013108d012e00988408093004c41c40438026208a020c013104100be009802e806b004c03d401f893a127c1d582a2803b007c312814d003a0ca48b28279029a0ca48b2803d053600d40208309143d010601e831b06122b3a01ac93d0612287c5678bad0586075c16d8eff0a3e14740e3911303d645f40f48d931dde00940cd8f2700e2010401a81b5059e029433c8d3b018618ea010c317062a27a200fc63d06520076312803d06120bc458b401b85e20c144ba40199d460e2c74e40138032006c312801b00320124027950900260fb4034801d189645543f982f90f310076104806900ce006c104801d0972010c0008064803b006c91280190412542402f804d00c620b41fe915504f61eec115879b04da3c0200dc20900360124027950900260fb4417832704120124027950900260fb440581d30f39006e024804f2a12004c1f6804b103a0124027950900260fb4010801f0036007440a806104120c9c0e4820902210726024804f2a12004c1f6804d0bb6144c0e987fb10250186024804f2a12004c1f6820900d2019c19388071f65012e0099509009e01240ea8061109201a4104806703c2012a030d0450e9e414c03093ad10690186262804b80260824a848069009e0134025806707fa01947cd85df0bb60d7c2d985130fcd0066034820900ce00640308049009e542400983ed0412072440583fd03a6344a0e4c049009e542400983ed039212cc25c880c8393082400081118092013ca84801307da074c197406580265424027804900960ff40e4811080c301a40a681e10092013ca84801307da019403087dc83c30124027950900260fb41048327105e12e440e406580320124027950900260fb4104806900c2202c40e881b0bb21a5c2e1831105fa20443cc8c1b0fe501860099509009e012431381d480330124027950900260fb4104882d102e075400c84b90c4e010e024804f2a12004c1f68209009a48940fd883f0fd23c5c0eb87c480330824014401383a6006426680610026542400e801b003e008413b8043102900660308019065501861a1801980d205346b2806300be09ec009826b0061004e034814d00320a3c00982092a12013c02484cf0f52153c2ac83ee8033004c030805f00c601940e9832b03c1004e030805f03321864034814d00c2017c02680490096018c03294490026459413d826b1d320064745864d1c15082603481d30f560f8c104814d0502156c19b85df07ad0a06034814d1aca09ac02f8063050201a400d80a5069d08261ac87ab03a65424034804f003a006c024804b1442056c0c6818f062612c41a88209106e212441a80cd10050d46034880f103a1fcc066880c84130c4c00e801b00d2056c1f1950906a20824329435186a20bdc41d87c90fc90d4600e801b00d2056c1f1950906a10d660e9801d00360124025815b0996063a1a8c3fd0ca50d0e030805f0092012c0318065002606320fdc82d03f6205a02bc05705690cde3d5902707c616fc15a432f809e)))) (q (q (q (ReplayFast.packedGroup 6 0x234407a800d0902123c0238029097a0c842d286da808f17b41d4857d0ac6249448784b90db6134c2d386ff0a7e1b443758114801b03d405f810301aa23440238c05124a0034062890f083a03e42548b5a81f30c0c450400d875215f42b183d3027a1b3436585170d8a18c438f800d078227942cf8345125608e4942886a818b0d6c1af8931018a1d144f29153125503162be85630dd6166428b8c8a808f03d421480d511a2043422880290ac613142e880b5208a1d4c37582eb03fe0ea42be86d107aa03141e9835d008e1b1c1df874f0c620c844f2800d090e03e2086c0d5021a241c25e879f0245043607a841d01aa040c05f90570752158c602891103aa14bc3638fc50e8a09a438d40f5820602fc20380d50752234449b82630bde12f42558ce501ea046c48c40bf91a2158c05f86cb0e3e50c40864105a9224a1205fc10503c202fc13180830bd217dc08180d50afa2344104892f0e6a24341ee84cb0d520ab4089420984c60ea42c6850f06b60f4c25a8918817f158c06a85170d2604140f081030412132c05f4209921a1c84829826322422462082c10301aa2344104822b080e12ac7d68105005108ae0f08209020602fe25580be820b12e4082420991a203540818407096217b42558ce5089a03d411541e1820612b40f040cf8ac6033c89c41e18206035446881e11202101c1318209090250cc48c420984c63e9c241890d099635e410292170eb1078606a88d1080e078447c8209096a053c7d684cb11e907862f683a90afa158c821913919ca1d1439e86c70dd614fc83a800d078216642cf822f068a145c11e942d03c108f648e928510c10786489928510bd03d61d4857d0ac61b1c36886eb0a7e0f0487e825701e9040e0818c0503c20812115c6ff09ad07862fd811d04c504567f3820481ab035447880e511e6040e278862511a2537a072c8d10ac6040c06540d58bf612ac06a840701ca23445b140e581aa23440728115017e238c2e2856b021902fe2fb808307ba1b0c8a387b7017e3c140dbc2ad0bd104562fd84aa81cb03542fd88d1080e23a425588e51f5a12cc47340d58962234447380d511d1032e10293bb04da15ec18f826f2336032c25880e5114e0a0c8ce83711162145c36188a5245e22a2072d19b2776130c45640a189920dc49d7806c813b027407280a10e3e3f1409140a1813a00a404e80e50456145c2b28271036e03d4102841311561a54472831f01421c1c0e8811481cb039404e80290aca09c42e884bb016a0ffc17788ba81cb02740148abd0ea61a54346856504e2174425d80b507fe0ff41158517045a15ec30482d90bf2081413c80e5063e0864844862723ce08f417f81ad205a223446c82c505660ae433984eb05aa000c69e405d851e017204ec2730456145c04e8265233a0bbc45e85f905fe223c14783dd11c6078447342658456145c139809d05de23242fc82ff11360a3c1ee88fd122a0786183827b00ba02e204ec1e1050a1d4c2bd869504e6132404e88a683c30a143a9857b0d2a078404ec09d0409078614287530dd60adc2bd908307ee1a541398271114e081410c8265015a1adc14287530d1a173c115851904e6145c2b28271116222bc27c88ad05020782142c2050af608ac28b8273063e4eec065919d114d09ee478919d125d09ce1028273045a039430480b90c4d09ce2b28271097a03d481d919a84db22aca3f88ac84c702e4491422b8aca09c457a82630e3e3f14102831f28c61d340e8868f0af60864132919b0bde16aca8183cf277608ac06542638e3e3f1410294630ba2048a115d059114d0206040892a8183030413188c0818308ac48786250182242a115c22b121506d664a81b4810f03d4043871e8393155c0e4426385e62432115c57b120e06dc375822b040908de0918753040a1bac2bd822b84de52b415141b78ea6048e9dd88aa820b242c0d98625121a0bcc18188c1112609ec13e40bf820a4a0c8bc40818102246a043c5f1075a1702040c087010205341818241126d021e04093d327850206545808714f6139c2e6812301022aba043ca7b15162a8c17d8a8309ce17341a383ab09062a5404384d109da145c8ce8aab0a322aba043caa3151629ec8638aae810b065c0c880d1017d017e02c808500bd020655183ff14f5017e02f808109520532040cf1f00be15dc0408329126a246c470857f04de158c043822327ca02e4a5683ff023a1c841358c050d8a123c02682732825021e25493ca8103470c8c482e7042e151c30180b90c4a4ef449a891b10d6238404386d7180a0202043c14d030e0bfc450408580b206dc0a6822b0982220c2c48609010a227448b88dd116a0b3417f83ab0c1a0a1405c852510ce44ec3a8874f096e39dc34d869d20a642cc5b785a9244e0aa40d68e92810b220c2c485ef017222743c0891711ba1e0c45a89270e061f8c04383ab09b615a43a984190836021429f422b80b206dc0a68205063e01640db814d017208dc11587570d621d4c37594ef111a0b344ce4237915a229425b811c84571c0c16841b780be12a202cc059045606dc9f289ab060a23fa0dbc059046e08ac511831f0412052c0db8725176506de47f923902b206dc18289aa846f08ac02c943d177508ae02c8a87060223fa02cc24104da01640a6855c80f715ec1d5822b023501661048059046e) (ReplayFast.packedGroup 6 0x6e66fa8df309a237e20cdc4c90d6e4bdc0a68cfd030e1fac2f3819b039e03f406b840a80d3132467e81871392129c5a483dd024a0a3c19585bb045e066426480d101ae4ebc1b584a716920f740b3807100d206561f8854f21ed05ee9f78d9282a705342a787890c4a054c0bd828f200e060417441538f1218940a68d7902a64bcc21d84a9037205f42dd822e82a705346bc85f5032a063c0e68153049a0a3c03682b32226070404d90210666087411a424d832a31443c441cd855a168c9f3417b837203b40c0817b14f106e60dc9339292d06fe2fa927d25e604dc08185e9088a07f4a1a824d268202aa0dccdb30c7e13446d5409b80be06540c78d7900da078473d814d051e17d404d85a323e501b60be814b06520c4c0368549277a51a4649817516920162036c17d00da019c037cb49094d01b60e68329029a09e40be8159051e017c2fa828b24723a8c4aa81bd0372015c1c5806d01ea0d3c7f18fa880db11f4751838b029a48e40ac81bd037e45d42f491f300de4a4c03686ab1d39015e2ef805685172d244aa8ea2839b05f40a583290626455430284a704f22d24033803102eb15249de86dd0399017e0a6805f02c34dcc0b5886280bf0a2c0a6816b27ca0a3c1748229269e037c2ac81750a9e0fc402f8f1f06520c4c0de827900ce264c0b08549039a4ef42418d0a82c3397c0b08d42851b018417a428b829a401c14784a700c20a162fa82f48503451c04c40e581ca391213ec3ff133d09ee2c080b884eb355c729825f1ae909ce59e84b5163109b68338e6a84d339640b08d3a84bb355c0b0825c821b09a40868aef09962b540c38acb15ca1e8c56e426995ca043457781b304d218945764269821a2bbc1348187159509a62b0857d07fa2b7425a89ef04de0112086cae5021a3f14134831f13dd09a63818adc821b1bec56e84b729422b1a06fc0df03f204320a3d1d9028d08461088612814b029415a426586322152131c205056e0c6c45c42578876067a11ec4b529b908e60a68036801f1ba4372867f0cbe003c0d84171879a0f246d041499aae396208dc11b242205240b8820fa40a06be02f8429094d05c6111814927ca0ba408d85f906c605c4255907682e3050c0b881490652083c0d793e504d5083e10784ad1f71083e0a183290c4d05260b5814382364d448e1411b841e046c11c823d02860524249917504d508f611c822303c2189c12b820f2462092c2fc823d18ca4ca407a8c2705d20bd420581bb02b201242ba423d8c4e08f4018420f83c212ac11c81e10c4e3ee208dc263044648c4125932905c6046c11192310496098c99482e9041e08e40f086270f121be43c980b884c708e40f087ce841f08e40f0820f04c6189c2f54263849648c411182632652046c1714263841e098c2f5823903c2189a131c24b24620784111823904ae4ca417482e302fa189c20387ed0131095e0f084aa841f08e40f08db9132e48c4125820f074614ac12b840724460dc4255809884b738141508f6a84af0e8c9c341c78672038c0e3423d86663db211cc99704f908be75d86a11d7d077649b88cd0e6e22da0d3c1a7173e12cc5cb41a7897212d45e041a385e62eba0a3ca39096628ba08dc16b05d1025648b809d10bd00de01b811a807b052c02f4037840a00f44508895006e224c2c4913b0756223201bc4c9012a00dc44d803d1142225405c84b720fe1d4c38987550c6a135424081dd06b61cb428b87570d6217a410282cb113a0c7c4ce4095812a051c44d81a3083a129a0a3c03d1142225405c84b720fe1d4434e88890ba6045c0a3828906460b240eb8204828f00f44508895017212dc83f874f20a61d4434e8889022e1d8c3b385d3096e081413a81d7059216c4146828b034e0d5a01bc371006e077204ac89d007a228404a889f013a48144284095807a228444a889d017212dc04a888c807b225444e80b9007a224c0a7888c8237046c44e403d817200f444e84cb036500f605c803d111e225425a889d0996189444f81470ac2044c2c687d50d5222420a3c4cb04fa051a115cebb1c1e116c75b420991be0034499405b84f2016a0efc279006208140d281de83ff3c4c79c825b1b4d073633e81cc83d70c6c16d40cd896e03320f0c5f90e71001e1aa8006807f15a401f41d581aa00a20e3c38303d5068e01b923a802f03e400b415da526068a09ec34d183903de2fc80f6806b125424b803482474bcc762927c820b0af4082411b801a223208ac06900260f7428d804881f34ce407c410da13a0ad2082c1051e2103e607c862f027e395a082c2bd1c660b047b04103883a10d207cc3d901a203e40ba8df7033242749e483311cf64f8a07cc10302ba0f6406881750332427473d80f88207370c0b18d2081f335046a783311a9503d6158914081cb058469340d58172035406781c7018d035606a80b905e2071c5a140d58172053406780d50612189405c814d168a510c4e240d584de2ea469494530062232455c831304f20b6c1618517231a2cfa067c2f1017302e446282f304c503169e88204817302e44e28263018a098ca2680cf124a24842bd88af0ba60c4c818874f0c62098c60d945e819f0ca413180c5a2ca5132023c1131979003605f800d01ca040c46880d50ac624dc48190432272033c183892b0e8a145c43586c70209003605f80d50afa)) (q (ReplayFast.packedGroup 6 0x85c679804d04de4de434a875305da466c46740399742083c1954015802a00ce0a6803327ca2e8401c818d0b764ce407240399742003c9f2927d0b760c9a00ac037002a00ce9f28ba106550056019803909e64bcc05b818d1ada0d2c73d80150bd100e600793e5018202dc5d085f50b7a04ec01c84cf065606341f2822a80732e846234033a7ca48145d0800f0ae617d4a51810905a604ec01c8421083e10e405e8033099e150c0c740398bea0424007813b05aa0b4c9f28ba1258a17d417a933900720d2c66f41098ae64814a5193e5001e2e842ba84f3088a042493e80bd099e101c13a8ed2817b2e8419581910222063205bc0bd22aa177c12080b7006e481422084f2816f2e8405e820f22aa177c2ed82410ae6181c21f820519e64a142fa843305ea0a6c0f8810b016e082c8fd410b974245542ef820f02030cac6b640cf86563b0205ecba1001e17d48aa814d240a015c9f284a70526125c220812906e64ce4962408d829a359402f40818c82079c00e84b9096a2c9a007c0cf01022e840858c37017a003c0a685bd011a08e42df85730bea044c08085e908e6490c29391fb053e0c2c73d84988203044c0468101017a003c66a85f50e22033c64686291b61044e5d080bd0655042e0808ba1017a003c0a6808d019e301411c85bf08f6123c24080b909aa045437e4101974202f4007814d0b7a020411c808d0ae6049c092928303124cc40d49129053d02065d080bd001e08e40a6808d0b7e044c0408100816f0cac14f4081816e2d2404691cd09260e5c0678ba1017a003c11c814d0bea1c4404081c30656335a05bc00f029a2e8406780bd047202342b981272662042c04087ff09f902062de8c05010202dc308874f022b414c176832e8217003c08980cf197a3a4c35440cf801e13240898ba1017a08e40a6808d0b7e033c080c47708fe049c8aa93310b7a0cac2ef829e819f003c5d084c9017a02341b380cf239a124c2fa87110656311c9488cd6819f0d9c1b584c9174202f4046800f0ae617d40938125266200cc388832b07c2064c948921700ca093a05ecba1017a481400784b1022606bc31684a6817b481405e89c9011a088c2df8573019e0b9c0da8d0d067e0dbc2c98348819f023490282dd035d02f60469155001e08e42648113017a485c08d40bd9ba60a941508e851d62177c106870d2399028617688c2811b17d41ee8240809b0bb446540498172245c1ab8934807317d44c0824b06e60462007d2050ae617d403c802b001e156401c811500920cec17a84a7246a0abc95840398ab248142b985f5004e023412984a7083a123c1ee845f03fa17a498f862a80574f940ac81bc801f4554312800f0172013401585df0bba463406785f5168e2ae459a8b111846104411f82f5055a101c080402b809a003c05c80a10bea01e48aa86250ae600e41a08217044a07244e6802b18160bc45a38b4315722cd458880c71192130c2e9826f084d00e601c80bd00720714026800f0172481415a8407094e32f4247814502032bf409940bd8bea48140fe8267094d00e62fa9205017a00e4810938a817b07041c3938b0576084c8ef85e8814317d403c8573040e02842a78ffd03c502862fa80790ae60d0411294c7039200ac6074079805a009408a404da2aa01340f78442809b13248aa92050ae617d4026918d0bea129c65e848f036e0f72026c1ab20b213242ee85db0099003e8aa92050ae617d400784c9014217742ed8d8720b206ac026c04d004e02f41678079038a48cc9fa407982ba01e414540a1a2aa1894007832b0b7617d48ce8443035604042f4848f097e13cc050832703da32ea080d155001e132490285730bea177c02682cf02020f6c36184a6820301a4902400fa2aa0a6c22885f504ea003c08585df0bba4634120842907ba040420382ad0265042e20391550c4a0cac90289c9001e09d4902829b08a217d42538429083a0f7491981010266042c0fe809f20124bb41254133883a18ac65e80e3014e3434329400f84ea4554312920508a215cc11685f5080e129ca518429083a123c1ee85bb06563dec00785e922863c3c09981fd04f904ce7af81f3026a10a414d82bb1df211140ce81b11ee61a041c49358801f3dec14d822d0bba0b4c156845f231a3e040f18df31df2071c0fa8133001e122a145d07d0a5607049c5427d85e213ca13dcc3d1c7e32ea13acafd05e209ea126c13f25e64e9466b42358f6609f44c483fd1329087630285f5051e015c04c420385da233a010c021018e0c6c5594171a1d205c46d183d11ee907a62da8ae283af0a240eb85850a71052613a814883b30c1404e41d38af24ddc10141cf860a066e17f8036812b025448d4195801a05820b1c27903a50586470809d10ad04f621485f9240a0534302886326e60a3c02b813d05be4e948f987a91f7e320c7508d7928d104f6431839302c23632008c5d50021037e8cb803881770cac2dd8cba814b05bc5e1817303b2004c29440a1a5224bdc264807119fa02840b7801281434a4426492f700e202840f48cfd16920e1405290f5242249ac05d813d051e16ec19580df032a058c2424195891234ea06fd2110bbe129c20540a5899233f45a483850336473405d80a480e32f0c9c491cd01bd004e510836b099211d409283f902ce004c03280710329066e0a680690335) (ReplayFast.packedGroup 6 0x4f34018804b071e006400d93951d3a01242ff803d001e17d40558c2d09ca10ec30a8445007a003c00585f50bd207f427e93410b1e01ac17c82348037003c9ba803b015230b4039802706a60a0424780288033002c023838f0bea006414c84be8033011c750804700960064005838f007a17d400d84cf0c8a011c00593cd001e02a402380310bfe002c00793cd23720e3c025803d0bea0094011808b009e06fc962401b8092011c007800b279a4e5474e83fd00960064264800b001e006a00cc00b071e4f340078ea312aa00fc00c404b808e01da00cd39500310126005800f2359011e0218047001e260c13780c6808f0c14005404385e2002a01fc5f5091e12fa01ec14d001500ee00780aa806717d4048401580be05b40bc9188801700540058033001e2174005800f10be02e401e800b001e17d401f885710b60f740218f9f043e00ea021c00f0016216c42b8867001a01ec2648046807f00f4005800f007e09943818855186a1bd4a1688590ea21a743a9869510a6174c39885c907720a0c43281d7040900fe005800f10a614ec02e8036807b002c007886a801700f4005803f0dda240a01fc19b007e00f42fa8033121e010c01d83dc808700fc01e88e10ada246c1d58033121e10742f880b9001e09c40ca80430436074c498848f2949010e01f803d0bea00cc130890e807f00cc01f82a31216061c006403f8172137c01d84cb14c900f60e780b9001600cc01f80c1120a0a8c455803d0fc500fe04e803b01d6002c007805904ed002e005803f001e18940fd403f8016003c04a400b808602e40cd856d0092002c026893504e224c41ff856d075617c42bc81d30b3e085c10d82190e42414c250814b231e031a005c19b0852002ca1e819b00160a3c021856d01720124214805100ae012c0a584a10de21b64495803f086206b407f8fd680a300cc487400b808615b405c819b009200cc005805105de2cca028c033008602e40cd800b0ada01242148057125601441778b5880a30eac1ff90c700a2145c8ce82ef04e5015e2b7840e801710a4312911d22b615bc258800b17520bbc59540498066015c03a8415293a1bd43aa86f30d8e12dc05880490c12159a03ac415293a1bd43aa84b7218e41bc086404986260eac040806300ea145c18c87950091020618e8ad880eb0c4c304919d00c60fec1de8319068e012202bc415293a1bd43aa84b70c1210a42b7807b20fe103c4e740438086013621486ec8093003c1dc81d9169500ce019862504c6003c02480150129012601986250172010c89086f5186a053c49a4043801e058446e4039801e09e2019c00f03bd0056007862503bd003e0078ba1006602e401c801500662e841314039921e08dc48540158066081405c80391742005448d891711aa174413783ff0ac602d200ac033040a02e401c801502962e8420b82d7009204744704033801e00a40a68033011a01341a586550085013600a803322aa17d4147805704461ea401c8edb240a15cc0f0915f1aee022407d82f5039a00bc020833d1ba60f7c02c4043802a00cc8aa85f5051e015c11187a922ca0604108902102fa026a01cc0330446455400a8ba1001e15cc2fa84b104d615d44c9802902ae0a3c60d805f050e051c02b896704de15fc2af8039295a18cc2cf838b0422408411082a3009e12cc5bc4039801e2e84014814722aa0a1c1378575006609ac2fa828f00ae459418984b100be00540ab89930446052c2b987210e5619d43588335059645d492a80ff038206ec0b28043012e0d04128815301c209fa019d1551742003c0148033096215d4178808080672e8400780150052052c019803905e22ccc55a8b270fc60a8a01cc03305e200e40078029018e2ce408e8b02807300540a5800f0052105c0198ba10b760d5c11880150296105c007802906ae1274019803905e2031a01cc6f7211e1bcc375800f002a00a40a58ba10e0a2d64137857f295a2c32019c00f002a00a40a58ba10182081467980330072105c1ab849d061e22e201cc91b020e22b2019c8cf0e4a230a00ac01500660534107929125ee2e8400785f500720b5409d832b014e335a01cc015006605342b9921722be083c9488ba1001e17d42dd832b03c614a401c90f5242203440e54039802a00cc0a68039056a0a4c5d0820f065616ec8aa82550ae6485c8af800f00524a4497b85f50bd214ac17e84cf132609ec0dc815f1cd500e600a813f033203442b98033242e4bb412882251b72265c0fc820f1742003c05383f1065649f40424033802a15cc2fa80330472481490b915f094e00e4128824b044a046402082f480734a4497b806525da0b542794033841e028400780c1174200a42de8203186a1bd48908310802b2e840078015053609ac01980b900720c4c026820f01821744307874f20a60a6c7e09121062901360198015041e02f201cc0390066005405b91c3009a064c05c8ba100ea16f41174075801e03045d0829b04d602bc0728f831bf23ddc22c845305da0a9c14e88c300ea233a072cba10b7901368e18033002a013408b8205001e03045d0829b04d633cc05e85d10c1e0bb43a8869d058e228a05ecba1040501365d0800f099e470c0198015053609ac2b985f5009a063201cc0331742003c00a829b04d615cc2fa92830072470c0c8818d099e013605683e9040a))) (q (q (ReplayFast.packedGroup 6 0x2e2017c3090015007e82986310bfa036a005c00b015202e4029802f011e081403d81870102022c1fe83ad05de0bb4044808d006e007c8c682e10a2e07ac042408989b6157c274400b8172014c005807b0366133405b400b805e02ec029808b00a602e403b802f06320a2400585d10976183c3a8869d0ea61bac009807b01120ff404080ad0a2e02fc04282e1003e157c06240bf83d60812056c5e5231a0b2c00f89cb03a24c8c04287ad040902262e884bb0632183c3a986eb0112178c28b81a50a590226240936a8017014c045805300ee00bc060807b01961d4c34a80890bce0814195826f00160f1c018814b015a485c237408980a601dc01783190512030403d857b05360b2c29288ed0656331c6fe82ad07ba03f2029c2f3005f02e40178053030e233a017c053119e232c05f802e80a70224465856100a622f482a88c280a7022402988c90b9e230c39d802e80a7014c463857b0a4622ec8ce80e30181014e4618089096e170c029869681c723ac46140df81be265a070c32922ca053203cc5f900f100be01783091175037606e9220808f011c48d40cd88c64592023c309008d032697780dd01ae001c0098cfd03c9024618482f10121002e00581dc817b002c0d140bb80161a1205bc00b041102d600581548167002c06440b180161d7a057c00b061902ae00594ba8153002c31340a580162b82050c00b146d02760058a4a8137002c516409780162e6204ac00b1501024e0058bf88123002c598408f80162462046c00b10d1022e00588b68113002c4664085801624ba040c00b11e101f600588de80f7002c4994077801624da03ac00b13e501ce0058ace80e3002c57d406d80162d12035c00b170101a60058ba680bf002c520405d80162eb202dc00b143d01660058a5080af002c5e9405180162bda027c00b175d012e0058c0c8093002c5ab404780162fb2022c00b17d1010e0058c06807f002c52b403d80162a6a01dc00b12c500e600584a48067002c5bd402f80162c2a013c00b1295009600589a08047002c4e9401f801624a200dc00b1699006600584aa802b002c4b7830910a5004e00588da801f002c313805a801700f4009828f0016218c17484a700c212a2005c0130016003c02c84a70279003e00c8015007a004c14785f5001e0f7410e400f8026002c00d800f00da061400dc03d00260a3c2fa9373200e0a3425340198026006416f80e68033004c01e8329200d005601e8013002a002a009c01909e20cac00984f10031004e013801b0026007c228802300324a440078b3725ee17d45a4824d004a05a49b48699034203ec017807d0b763ccc0bd8e251b26378c4f38c210165009600c929125ee009c00f80131692093401e8cd705aa124c012402780160bc4024801b00160064948800f166e007c01984c90046009c799830503ed00ce00f800b001e051411d401b803e003c00d8033028a2d0c138897c806700cc00d801f0016132c26484b1001e4ef42a480cd186a031c37a8039050a104481c8b1504e225d201cc03d0032006c0bb816d25220a440f1800b2522003c59b814904ba4bb42ce40338036009e00f84cb0b75006e009801f003200f400d80d10332427487a813f004b473415a401b8036006400784f1004e51a200dc00b0032004c0cb86992522003c59b84f10b7651a49de854903c607fc06680c680270064948801f024e00f400d801300660a1421181e3004a1eba019c01300324a4462a803c8027006c00c84f100164a4497b813900ca007c01185f502de00f4009816702e6003c59b85bb0be5006e00f801909e2002c94892f70272019401185f502de00f4009816702e6003c59b803f049a006c3618291055a17a49ab85bb04da09a412e8246803f00e4019801e80730064278832a803f00642788023003e09d469a401f80720064278800b00524a440078b3725ee00f4052801f1e7205d40a5819719ae46e409f8d5080730064053800a8067006427885ba8047006494892f7187a00f401184c900e1008e00c92f7187a061c1fb8029003e008c019803909ae18d42dd8c348073003c4b582ef156d00ce011801925ee30f40c3801f00520fdc69284d68047006400792f7187a061c00f802907ee010c5ac898716662cf41388565082e011426b8537170d007e014800f0c820bbc5614019803e061c203801f030e075431280190f1213d400081a71dcd006600c801f030a039a00fc0190bea07b401c8033004600640a5800f003e4214750800f09464ef42a483ab096e127c37a836d1869007e00c80ed02b6011c047803b01260fc40c280330992026424084b10046052c75e81e9210e007a023c033080e09d4768403b806615043034033804600640d0803d0bea00ec07691df009617fc0e680330bd201340238d0d0a120e641ba938500d1013621d84a68097006401d80ed23be129c21d85f5033e179a023c0230032052c00782790b760cac0ba8e98807700642fa81ed007302ec0054027a77a12dc2a440238046129c007827928d23a82011c00b0032019c01e85f5091e0f7420e8d0d004617a415682ab21f240b407140238046177400782790201008e005801900ce06842fa860509ea178c2f38ccb07ba095c3158fdd248d006601c8018803717d408182848033011c025800b0bea4f341c7801900361364023800f0016) (ReplayFast.packedGroup 6 0x3bc93e92f3026e3bec01186c313020e6471f8e14803f009426580010bce007c6b64025802e04fc80492f7252205340cc806501a200a401285f7001a10d401580130bee04fc0cc80d125ee4a440329009076e265c4c080410c4605b4013402b82d600441db802700822602012c0250053005c09f92f725220194804807904960042012c017015203242f34017802e009400c854c804b005c0a68025001a0a3c0548ee30a6600e431680290952018421987a90f11009600b8abb003200c200bc019002e009497b816702da4d442a587bd0056019c0ea806b015204c4384402b87fa102c00e80a8804b4a4400c801702d61b240b3816902da05345a48029004a459404893510a960ddc3de84b307fe0c2401940258026003400780a912aa078c01240178032005c0a6803523121edc00992f70dbe09540158449089e107c1a94035802e0534948803501ae00da01ac035213a023200bc14d0072005c06b803b0022427415a82bb049216e406b909d2422179c054861709f500ee00b80d7010e4274196873e802f1b7c0538016806f05e436f8017a5ee3374054801d030e30f400b40318a9a07b46c6400b804200bc005800d00ee032c3a986eb040a09bc2bf80b300fa167c1ff80b88057000405440279b723e82012cf251f16097c6db401f8c3202a200ac0830bcd004600880150152007c0b1800e803f058c063401585b2004a008c00d0025003e19b8011002a003c0134015a2ca0152007c337001a08b40074011805e01540088313004201d4933874f20a600549f2814b014200ac014849d01350056006800e802300340178058801b0ca400884a9200e4624030854f0072188c0068021030e05b42038a111da100460a68205001b004413c800d0652470a006c01104f2088c00a87a9002a05fc0c38021002209e4070800d0652459414a8d6701e2006408288a4802b00440c38329242e39ec13c945b003e03da008c02104de00bc1948187002200840ea80310bbe00040318d6d0112008400a83fd0049005600a8025804a0bfc04a4015804200dc3148c09081a3ccc653831b014a00f400a4037806e00ec01f82ff002900ee18d8c9f1e4e0b3401d803d8432014a01bc0a50f2e00f2018c1d50652061c010803106363cd405b814d09523a6497b8c3d1e66134479c8f3702da030c01c4031830e01cc04580a501c212d4095801480230ca400840238b6e040a010c02f012600c4022807b0042012c05482f10092053402894e9063a1d5468c863509ae003c1fb80cd1aca0afa010c023004100c60228031009e12d40494031830e02ac025402380f60384182802280430124178807a803f187c01893470c4600b486085db0bbe007c31e802f1ada481c04f80af004245948c680370162010c023805d0586016a021c171065a054201bc06900be01b418b81708043187c2fb85df0c7a4d1c311802109c2053406a802f011e00dc01c8081096a096a016d2d9005900c69a380d50062101c6bc40318bee18f400f93470c4600e4010cb49083a0f74361848f0d5203cc806844701463cc49198efb07320a2a00fc021003e061c31e85f707ba1b0c247900d00321942010c19125e60082016c0df01a6265a010c18703264b644a38084803f061c0c98191128e4b6493e808480230044a29861d0b22424c00f8031069609e49038379005a488406e802101b208b46998d8b1d9e025c03f82f301c22c3a016c01128a60004016401f8022514c30e859103b60044a29801f005b00bc02b401f8022514c137809b14521584513801f015900860699220802300b484994530c3a164468a80010902010c010809d01760d7c7bc801115bd02ee566831b23010276a43917d0bc9010e8499453005a00040178042805b00b42f3802128a618742a78541212617dc3fa813b018202740188259064902762f185e7042a0d2c81082791ace41f40e28252805b0084a29861d0b22424c978837b06f2487401685eb24fe0d2c3524021a8a618742c89093017600040108a3d1436456431c870f20a64eb451840218042514c05d80010c3e12c484985e30a2e02f405f809c817b0ff412285110c71008605e94530176000430e8591212617dc09785e7004204ec060ce351ef102f605d861d0b22153c05e83fd0182016a05ed4530176000430e85910a9e187c2589093017a02fc060c303200e276205fd1590ac2131c39187212052007c12140bd813a016c05083ad22b2091205dc61d0b22424c5248a1d146a00448d08296815b1bf411e408da0ee0ad2044c14302da470a043cdf702be39a2042c373001501ae017806a80bb00bc02e4079841a03d2029c565010d011e05e8b14805f00bc1818307061200dc10280850652023460d8053008e22b448993c10c19014e0178303061200dc046802b18360c1c042832905e60b1404482e90296014c487892b0172127480b916680a700bc1818309006e02340158307010a0bcc162808905d2052c189841300a500ae03c802a811b0c240178303006e0c1c042832905e60b1404482e902960c4c10285f910be005443585d328c252143a7885d0f8e0f7442d4089861200bc1838303006e021419482050446089c114885f10d606f42c4885d11d6215a042c205200e49dc8c491650a9e08a40a5885f002a06f418d885d0e4a21ac311816d003209e44bc40538e02)) (q (ReplayFast.packedGroup 3 0x3ad419680ce800b005c00080a9024600940a6800f24aa444c14d80a91c363ad449c8e95025a07cc00286a70d4603a43338121005e0cb4052872500e100060068017002217a40c38001251a009400c82008003003400b8009002200940008015003a004c0c392d9001a02d42fb802d1302188c13381810c5d00760c58d6c802b061c2fb80ef021e102400a8183007203e200ac1d5003235e2008c5f7010612fa004c5f70bce005425f4001803e07540c38017001a02d4012801d07fa00440c78027000217a46c384070466168400484b90121009e5a4871923e601bc2048d788023005c0128011003e061c2fb800d016a) (ReplayFast.packedGroup 2 0x16008401280170002000c2fc800d000a095c07e40058282001c08f80230131000e0008017016a0ab40a08079004a004c00280a90bba17dc8c680fd00061854178802f06ca006a002c001002e02d4156802518f60bd40268ee28003009400080a9000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28383 : (runProg 6 (evenMask 217) (s28383,get4 s28383 0) p28383).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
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
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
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
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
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
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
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
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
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
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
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
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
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
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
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
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5947 := (m.poolC false [51] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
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
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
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
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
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
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h16 h30 h32 h46 h64 h78 h79 h87 h91 h96 h102 h109 h112 h120 h122 h123 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u94 := (R u30 Z1500 30)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s28383 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4406 u120 120),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u4 Z990 4),(R (R Z5228 u87 87) u112 112),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2047,Z5856,Z2047,Z2047⟩,⟨(R Z3205 u122 122),Z7160,(R Z3205 u122 122),(R Z3205 u122 122)⟩⟩,⟨⟨(R u1 Z180 1),(R (R Z4779 u78 78) u87 87),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R (R Z1234 u96 96) u120 120),Z5371,(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2242,Z6358,Z2242,Z2242⟩,⟨Z3496,(R Z7405 u16 16),Z3496,Z3496⟩⟩,⟨⟨Z461,(R Z4866 u78 78),Z461,Z461⟩,⟨(R u32 (R u30 Z1512 30) 32),(R Z5523 u102 102),(R u32 (R u30 Z1512 30) 32),(R u32 (R u30 Z1512 30) 32)⟩,⟨Z2623,(R Z6710 u64 64),Z2623,Z2623⟩,⟨Z3762,Z7572,Z3762,Z3762⟩⟩,⟨⟨(R u79 Z745 79),Z5110,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u4 Z1825 4),(R (R Z5691 u102 102) u112 112),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2817 53),(R Z6940 u16 16),(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨(R (R Z4033 u78 78) u120 120),Z7785,(R (R Z4033 u78 78) u120 120),(R (R Z4033 u78 78) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4582,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u117 Z1056 117),(R Z5267 u87 87),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u121 Z2119 121),Z5998,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3261,(R Z7223 u46 46),Z3261,Z3261⟩⟩,⟨⟨Z254,(R Z4798 u78 78),Z254,Z254⟩,⟨(R u30 Z1300 30),(R Z5401 u112 112),(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨(R Z2320 u46 46),Z6458,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3579,(R (R Z7430 u16 16) u46 46),Z3579,Z3579⟩⟩,⟨⟨(R Z518 u15 15),(R (R (R Z4885 u78 78) u112 112) u120 120),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1564,(R Z5547 u120 120),Z1564,Z1564⟩,⟨Z2678,(R Z6775 u46 46),Z2678,Z2678⟩,⟨Z3827,(R Z7626 u64 64),Z3827,Z3827⟩⟩,⟨⟨(R u65 Z843 65),Z5146,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1862 68),(R Z5731 u109 109),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R Z2884 u64 64),Z7002,(R Z2884 u64 64),(R Z2884 u64 64)⟩,⟨(R Z4174 u120 120),Z7824,(R Z4174 u120 120),(R Z4174 u120 120)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4702,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1108,(R (R Z5296 u87 87) u112 112),Z1108,Z1108⟩,⟨Z2175,Z6126,Z2175,Z2175⟩,⟨Z3355,(R (R Z7289 u46 46) u64 64),Z3355,Z3355⟩⟩,⟨⟨Z334,(R Z4817 u78 78),Z334,Z334⟩,⟨Z1349,(R Z5430 u91 91),Z1349,Z1349⟩,⟨Z2413,Z6578,Z2413,Z2413⟩,⟨Z3651,(R (R Z7460 u16 16) u64 64),Z3651,Z3651⟩⟩,⟨⟨(R u68 Z586 68),(R Z5064 u87 87),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u65 Z1700 65),(R Z5567 u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u117 Z2737 117),(R Z6825 u46 46),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3875,(R Z7666 u64 64),Z3875,Z3875⟩⟩,⟨⟨Z901,(R Z5172 u112 112),Z901,Z901⟩,⟨(R Z1948 u46 46),(R (R Z5792 u109 109) u120 120),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R (R (R u121 Z2945 121) u122 122) u123 123),Z7062,(R (R (R u121 Z2945 121) u122 122) u123 123),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,(R Z4230 u87 87)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4761 u78 78) u112 112),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1150,(R Z5333 u112 112),Z1150,Z1150⟩,⟨Z2212,(R Z6294 u16 16),Z2212,Z2212⟩,⟨Z3415,(R Z7342 u64 64),Z3415,Z3415⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4848 u78 78) u102 102),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1490,(R (R Z5486 u91 91) u109 109),Z1490,Z1490⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6650 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3722,(R (R Z7484 u16 16) u46 46),Z3722,Z3722⟩⟩,⟨⟨(R u30 Z660 30),(R Z5084 u120 120),(R u30 Z660 30),(R u30 Z660 30)⟩,⟨Z1787,(R Z5657 u102 102),Z1787,Z1787⟩,⟨(R u53 Z2755 53),(R Z6882 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨(R (R Z3984 u78 78) u87 87),(R Z7701 u46 46),(R (R Z3984 u78 78) u87 87),(R (R Z3984 u78 78) u87 87)⟩⟩,⟨⟨Z947,(R (R Z5204 u87 87) u120 120),Z947,Z947⟩,⟨Z2016,(R Z5826 u109 109),Z2016,Z2016⟩,⟨(R u124 Z3098 124),Z7107,(R u124 Z3098 124),(R u124 Z3098 124)⟩,(R Z4336 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4490 u102 102),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z1006 68),(R Z5233 u87 87),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R (R Z2078 u102 102) u112 112),(R Z5865 u120 120),(R (R Z2078 u102 102) u112 112),(R (R Z2078 u102 102) u112 112)⟩,⟨Z3211,(R Z7172 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R u65 Z206 65),(R (R Z4784 u78 78) u91 91),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u57 Z1248 57),Z5380,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2264,Z6390,Z2264,Z2264⟩,⟨Z3503,(R (R Z7410 u16 16) u64 64),Z3503,Z3503⟩⟩,⟨⟨Z476,(R Z4871 u78 78),Z476,Z476⟩,⟨(R u32 (R u30 Z1516 30) 32),(R (R Z5528 u102 102) u120 120),(R u32 (R u30 Z1516 30) 32),(R u32 (R u30 Z1516 30) 32)⟩,⟨Z2645,Z6722,Z2645,Z2645⟩,⟨Z3780,Z7582,Z3780,Z3780⟩⟩,⟨⟨(R u79 Z750 79),(R Z5127 u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u4 Z1833 4),(R Z5700 u102 102),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2821 53),(R Z6944 u16 16),(R u53 Z2821 53),(R u53 Z2821 53)⟩,⟨(R Z4046 u78 78),Z7794,(R Z4046 u78 78),(R Z4046 u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4602,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1069 117),(R (R Z5278 u87 87) u112 112),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2136,(R Z6014 u46 46),Z2136,Z2136⟩,⟨Z3317,(R Z7234 u46 46),Z3317,Z3317⟩⟩,⟨⟨(R (R Z279 u78 78) u102 102),(R (R Z4803 u78 78) u91 91),(R (R Z279 u78 78) u102 102),(R (R Z279 u78 78) u102 102)⟩,⟨Z1312,Z5410,Z1312,Z1312⟩,⟨(R (R (R Z2397 u78 78) u109 109) u112 112),Z6470,(R (R (R Z2397 u78 78) u109 109) u112 112),(R (R (R Z2397 u78 78) u109 109) u112 112)⟩,⟨Z3591,(R Z7435 u16 16),Z3591,Z3591⟩⟩,⟨⟨(R Z543 u91 91),(R Z4892 u78 78),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u79 Z1595 79),(R Z5552 u112 112),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R u124 Z2707 124),(R Z6787 u16 16),(R u124 Z2707 124),(R u124 Z2707 124)⟩,⟨Z3831,Z7637,Z3831,Z3831⟩⟩,⟨⟨(R u65 Z854 65),Z5152,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u53 Z1874 53),(R Z5737 u112 112),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u57 Z2917 57),(R Z7008 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩,⟨Z4186,Z7834,Z4186,Z4186⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4720 u120 120),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1121,(R (R Z5303 u87 87) u120 120),Z1121,Z1121⟩,⟨(R Z2185 u122 122),(R Z6174 u16 16),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z3373,(R Z7302 u16 16),Z3373,Z3373⟩⟩,⟨⟨(R u4 Z346 4),(R Z4821 u78 78),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1367,(R (R Z5452 u91 91) u102 102),Z1367,Z1367⟩,⟨(R u79 Z2445 79),Z6602,(R u79 Z2445 79),(R u79 Z2445 79)⟩,⟨Z3677,(R Z7466 u16 16),Z3677,Z3677⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z5069 u87 87) u120 120),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1734,Z5572,Z1734,Z1734⟩,⟨(R u117 Z2742 117),Z6833,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3879,Z7673,Z3879,Z3879⟩⟩,⟨⟨Z913,(R Z5179 u120 120),Z913,Z913⟩,⟨Z1982,(R (R Z5798 u112 112) u120 120),Z1982,Z1982⟩,⟨(R u57 Z2954 57),(R Z7071 u16 16),(R u57 Z2954 57),(R u57 Z2954 57)⟩,(R Z4250 u87 87)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4766 u78 78),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1182,Z5338,Z1182,Z1182⟩,⟨Z2217,(R Z6314 u16 16),Z2217,Z2217⟩,⟨Z3424,(R Z7366 u46 46),Z3424,Z3424⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4852 u78 78) u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1498 u94 94),(R (R Z5492 u91 91) u112 112),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2575,Z6662,Z2575,Z2575⟩,⟨Z3730,(R (R Z7488 u16 16) u64 64),Z3730,Z3730⟩⟩,⟨⟨(R u79 Z733 79),(R Z5092 u91 91),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨Z1797,(R (R Z5672 u102 102) u109 109),Z1797,Z1797⟩,⟨(R u53 Z2759 53),Z6892,(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨(R Z3988 u78 78),Z7720,(R Z3988 u78 78),(R Z3988 u78 78)⟩⟩,⟨⟨(R (R Z968 u87 87) u91 91),(R (R Z5211 u87 87) u91 91),(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,⟨Z2023,(R (R Z5833 u109 109) u120 120),Z2023,Z2023⟩,⟨(R u124 (R (R Z3102 u122 122) u123 123) 124),Z7115,(R u124 (R (R Z3102 u122 122) u123 123) 124),(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩,(R (R Z4356 u91 91) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4532,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1013 68),(R (R (R Z5251 u87 87) u102 102) u112 112),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2083,Z5954,Z2083,Z2083⟩,⟨(R Z3235 u64 64),(R Z7196 u16 16),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4789 u78 78),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u121 Z1270 121),(R Z5386 u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u124 Z2276 124),Z6418,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3538,(R (R Z7419 u16 16) u46 46),Z3538,Z3538⟩⟩,⟨⟨Z490,(R (R (R Z4876 u78 78) u109 109) u112 112),Z490,Z490⟩,⟨(R u30 Z1520 30),(R Z5535 u112 112),(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R Z2661 u123 123),Z6739,(R Z2661 u123 123),(R Z2661 u123 123)⟩,⟨Z3787,(R Z7601 u46 46),Z3787,Z3787⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z5131 u102 102) u112 112),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u4 Z1838 4),(R Z5718 u112 112),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2846 117),(R Z6970 u64 64),(R u117 Z2846 117),(R u117 Z2846 117)⟩,⟨Z4126,Z7803,Z4126,Z4126⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4622 u109 109) u112 112),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u30 Z1081 30),(R (R (R Z5285 u87 87) u109 109) u112 112),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R Z2161 u46 46),Z6050,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3331,Z7259,Z3331,Z3331⟩⟩,⟨⟨(R Z302 u15 15),(R (R Z4807 u78 78) u91 91),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1328,Z5417,Z1328,Z1328⟩,⟨Z2401,Z6486,Z2401,Z2401⟩,⟨Z3619,(R Z7441 u16 16),Z3619,Z3619⟩⟩,⟨⟨(R u4 Z560 4),(R Z4897 u78 78),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u32 Z1611 32),Z5557,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u53 Z2725 53),(R Z6791 u16 16),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3837,Z7652,Z3837,Z3837⟩⟩,⟨⟨Z885,(R Z5158 u112 112),Z885,Z885⟩,⟨(R u53 Z1891 53),(R Z5749 u120 120),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u57 Z2928 57),(R Z7026 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩,⟨(R Z4198 u87 87),(R (R Z7839 u46 46) u64 64),(R Z4198 u87 87),(R Z4198 u87 87)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4752 u78 78),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R Z1126 u94 94),(R Z5312 u87 87),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2189,Z6210,Z2189,Z2189⟩,⟨Z3380,(R (R Z7306 u16 16) u64 64),Z3380,Z3380⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4838 u78 78) u102 102),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1418 u60 60),(R Z5471 u91 91),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2459,Z6618,Z2459,Z2459⟩,⟨Z3684,(R (R Z7475 u16 16) u46 46),Z3684,Z3684⟩⟩,⟨⟨Z609,(R Z5076 u102 102),Z609,Z609⟩,⟨(R Z1760 u102 102),(R Z5577 u120 120),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u117 Z2747 117),Z6853,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3883,(R Z7677 u64 64),Z3883,Z3883⟩⟩,⟨⟨Z917,Z5186,Z917,Z917⟩,⟨Z1995,Z5806,Z1995,Z1995⟩,⟨(R u57 Z3011 57),(R (R Z7078 u16 16) u46 46),(R u57 Z3011 57),(R u57 Z3011 57)⟩,(R Z4266 u102 102)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4770 u78 78) u87 87),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u32 Z1197 32),(R (R Z5355 u102 102) u109 109),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2224,(R Z6330 u16 16),Z2224,Z2224⟩,⟨Z3430,(R Z7384 u46 46),Z3430,Z3430⟩⟩,⟨⟨(R u65 Z422 65),(R Z4857 u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u32 (R u30 Z1503 30) 32),(R (R Z5499 u91 91) u120 120),(R u32 (R u30 Z1503 30) 32),(R u32 (R u30 Z1503 30) 32)⟩,⟨Z2583,(R Z6674 u46 46),Z2583,Z2583⟩,⟨Z3737,Z7509,Z3737,Z3737⟩⟩,⟨⟨(R u79 Z737 79),(R Z5101 u91 91),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨Z1808,(R (R Z5676 u102 102) u120 120),Z1808,Z1808⟩,⟨(R u117 Z2786 117),Z6914,(R u117 Z2786 117),(R u117 Z2786 117)⟩,⟨(R (R Z4004 u78 78) u102 102),(R Z7731 u64 64),(R (R Z4004 u78 78) u102 102),(R (R Z4004 u78 78) u102 102)⟩⟩,⟨⟨(R u4 Z976 4),(R (R (R Z5218 u87 87) u91 91) u120 120),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2027,(R Z5842 u112 112),Z2027,Z2027⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7124 u46 46),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩,(R Z4376 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4546,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u53 Z1027 53),(R (R Z5260 u87 87) u109 109),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u57 Z2100 57),(R Z5970 u16 16),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3247,(R Z7200 u16 16),Z3247,Z3247⟩⟩,⟨⟨Z248,(R Z4793 u78 78),Z248,Z248⟩,⟨(R Z1282 u91 91),(R (R Z5393 u109 109) u120 120),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R Z2290 u112 112),Z6438,(R Z2290 u112 112),(R Z2290 u112 112)⟩,⟨Z3550,(R Z7425 u16 16),Z3550,Z3550⟩⟩,⟨⟨Z503,(R (R Z4881 u78 78) u109 109),Z503,Z503⟩,⟨(R u32 Z1557 32),Z5541,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2667,(R Z6764 u16 16),Z2667,Z2667⟩,⟨Z3803,(R Z7617 u64 64),Z3803,Z3803⟩⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R Z5137 u102 102),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨(R u68 Z1854 68),Z5723,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R Z2880 u64 64),(R Z6981 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩,⟨Z4148,(R (R Z7814 u46 46) u64 64),Z4148,Z4148⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4666 u112 112),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u30 Z1090 30),(R (R Z5291 u87 87) u109 109),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z2167,Z6090,Z2167,Z2167⟩,⟨Z3341,Z7275,Z3341,Z3341⟩⟩,⟨⟨(R Z307 u15 15),(R (R Z4812 u78 78) u91 91),(R Z307 u15 15),(R Z307 u15 15)⟩,⟨(R (R Z1339 u94 94) u122 122),(R (R Z5424 u91 91) u112 112),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2406,Z6522,Z2406,Z2406⟩,⟨Z3641,(R Z7455 u16 16),Z3641,Z3641⟩⟩,⟨⟨(R u68 Z577 68),(R Z5057 u87 87),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u65 Z1689 65),(R (R Z5562 u109 109) u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2729 53),Z6818,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3866,Z7657,Z3866,Z3866⟩⟩,⟨⟨Z892,(R (R Z5165 u109 109) u112 112),Z892,Z892⟩,⟨Z1928,Z5781,Z1928,Z1928⟩,⟨(R u121 Z2941 121),(R Z7038 u16 16),(R u121 Z2941 121),(R u121 Z2941 121)⟩,⟨(R Z4218 u87 87),(R (R Z7850 u46 46) u64 64),(R Z4218 u87 87),(R Z4218 u87 87)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4757 u78 78),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1134,(R Z5326 u91 91),Z1134,Z1134⟩,⟨Z2197,(R Z6234 u16 16),Z2197,Z2197⟩,⟨Z3386,Z7334,Z3386,Z3386⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4843 u78 78) u102 102),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1447,(R (R Z5477 u91 91) u120 120),Z1447,Z1447⟩,⟨Z2507,Z6634,Z2507,Z2507⟩,⟨Z3710,(R (R Z7479 u16 16) u46 46),Z3710,Z3710⟩⟩,⟨⟨(R u79 Z639 79),(R Z5080 u109 109),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R Z1764 u102 102),(R Z5583 u120 120),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u117 Z2751 117),Z6871,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨(R Z3977 u78 78),(R (R Z7684 u46 46) u64 64),(R Z3977 u78 78),(R Z3977 u78 78)⟩⟩,⟨⟨Z938,(R Z5197 u87 87),Z938,Z938⟩,⟨Z2008,(R (R Z5818 u109 109) u112 112),Z2008,Z2008⟩,⟨(R u57 Z3015 57),Z7083,(R u57 Z3015 57),(R u57 Z3015 57)⟩,Z4306⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4775 u78 78) u87 87),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R (R (R Z1230 u87 87) u96 96) u120 120),(R Z5361 u102 102),(R (R (R Z1230 u87 87) u96 96) u120 120),(R (R (R Z1230 u87 87) u96 96) u120 120)⟩,⟨(R Z2238 u123 123),(R (R Z6346 u16 16) u64 64),(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨Z3489,(R (R Z7394 u46 46) u64 64),Z3489,Z3489⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4861 u78 78) u112 112),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u30 Z1508 30),(R (R Z5505 u91 91) u120 120),(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨(R Z2608 u122 122),(R Z6694 u46 46),(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3756,Z7533,Z3756,Z3756⟩⟩,⟨⟨(R u79 Z741 79),Z5106,(R u79 Z741 79),(R u79 Z741 79)⟩,⟨Z1816,(R (R Z5682 u102 102) u109 109),Z1816,Z1816⟩,⟨(R u53 Z2807 53),(R Z6928 u46 46),(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨(R (R Z4020 u78 78) u109 109),(R Z7781 u64 64),(R (R Z4020 u78 78) u109 109),(R (R Z4020 u78 78) u109 109)⟩⟩,⟨⟨(R u4 Z984 4),(R Z5224 u87 87),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2032,(R (R Z5848 u112 112) u120 120),Z2032,Z2032⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7142,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩,Z4388⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4408 u120 120),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u68 Z999 68),(R Z5229 u87 87),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2050,(R Z5858 u120 120),Z2050,Z2050⟩,⟨(R (R Z3206 u94 94) u122 122),(R Z7162 u64 64),(R (R Z3206 u94 94) u122 122),(R (R Z3206 u94 94) u122 122)⟩⟩,⟨⟨(R u1 Z186 1),(R (R (R Z4780 u78 78) u87 87) u120 120),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1235,Z5372,Z1235,Z1235⟩,⟨Z2243,Z6370,Z2243,Z2243⟩,⟨Z3498,(R (R Z7407 u16 16) u46 46),Z3498,Z3498⟩⟩,⟨⟨Z462,(R Z4867 u78 78),Z462,Z462⟩,⟨(R u32 (R u30 Z1513 30) 32),(R (R Z5524 u102 102) u109 109),(R u32 (R u30 Z1513 30) 32),(R u32 (R u30 Z1513 30) 32)⟩,⟨Z2634,(R Z6716 u16 16),Z2634,Z2634⟩,⟨Z3763,(R Z7574 u46 46),Z3763,Z3763⟩⟩,⟨⟨(R u79 Z746 79),(R Z5111 u120 120),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u4 Z1827 4),(R (R Z5692 u102 102) u112 112),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2818 53),(R Z6941 u16 16),(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨(R (R Z4035 u78 78) u120 120),Z7788,(R (R Z4035 u78 78) u120 120),(R (R Z4035 u78 78) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4590 u109 109),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1058 117),(R (R Z5273 u87 87) u120 120),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u121 Z2123 121),Z6002,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z3263 u123 123),(R Z7226 u64 64),(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨Z257,(R (R Z4799 u78 78) u91 91),Z257,Z257⟩,⟨Z1302,(R Z5402 u112 112),Z1302,Z1302⟩,⟨Z2321,Z6462,Z2321,Z2321⟩,⟨Z3581,(R Z7431 u16 16),Z3581,Z3581⟩⟩,⟨⟨Z523,(R (R Z4887 u78 78) u112 112),Z523,Z523⟩,⟨Z1566,Z5549,Z1566,Z1566⟩,⟨(R u124 Z2694 124),(R Z6779 u16 16),(R u124 Z2694 124),(R u124 Z2694 124)⟩,⟨Z3828,(R (R Z7629 u46 46) u64 64),Z3828,Z3828⟩⟩,⟨⟨(R u65 Z845 65),Z5148,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1863 68),(R Z5732 u112 112),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R Z2885 u64 64),Z7003,(R Z2885 u64 64),(R Z2885 u64 64)⟩,⟨(R Z4175 u120 120),(R (R Z7829 u46 46) u64 64),(R Z4175 u120 120),(R Z4175 u120 120)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4706,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1114,(R (R Z5297 u87 87) u112 112),Z1114,Z1114⟩,⟨Z2177,Z6138,Z2177,Z2177⟩,⟨Z3357,(R Z7295 u16 16),Z3357,Z3357⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4818 u78 78) u109 109),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1358,(R (R Z5443 u91 91) u102 102),Z1358,Z1358⟩,⟨Z2415,(R Z6586 u46 46),Z2415,Z2415⟩,⟨Z3671,(R Z7462 u16 16),Z3671,Z3671⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z5065 u87 87) u109 109),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1706,(R (R Z5568 u112 112) u120 120),Z1706,Z1706⟩,⟨(R u117 Z2738 117),Z6826,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3876,Z7667,Z3876,Z3876⟩⟩,⟨⟨Z903,(R (R Z5174 u112 112) u120 120),Z903,Z903⟩,⟨(R Z1949 u46 46),(R Z5795 u109 109),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u57 Z2951 57),(R Z7064 u46 46),(R u57 Z2951 57),(R u57 Z2951 57)⟩,(R (R Z4238 u87 87) u120 120)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4762 u78 78),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1151,Z5334,Z1151,Z1151⟩,⟨Z2214,(R Z6298 u16 16),Z2214,Z2214⟩,⟨Z3417,Z7344,Z3417,Z3417⟩⟩,⟨⟨Z387,(R Z4849 u78 78),Z387,Z387⟩,⟨(R Z1495 u94 94),(R (R Z5487 u91 91) u109 109),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6654,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3725,(R (R (R Z7485 u16 16) u46 46) u64 64),Z3725,Z3725⟩⟩,⟨⟨(R u30 Z669 30),Z5086,(R u30 Z669 30),(R u30 Z669 30)⟩,⟨Z1788,(R Z5662 u102 102),Z1788,Z1788⟩,⟨(R u53 Z2756 53),(R Z6883 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨(R Z3985 u78 78),Z7712,(R Z3985 u78 78),(R Z3985 u78 78)⟩⟩,⟨⟨(R (R Z964 u87 87) u91 91),(R Z5206 u87 87),(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨Z2018,(R Z5827 u109 109),Z2018,Z2018⟩,⟨(R u124 (R (R Z3099 u122 122) u123 123) 124),Z7109,(R u124 (R (R Z3099 u122 122) u123 123) 124),(R u124 (R (R Z3099 u122 122) u123 123) 124)⟩,(R (R Z4342 u91 91) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4520,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u68 Z1008 68),(R Z5234 u87 87),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R (R (R Z2080 u102 102) u112 112) u120 120),Z5868,(R (R (R Z2080 u102 102) u112 112) u120 120),(R (R (R Z2080 u102 102) u112 112) u120 120)⟩,⟨(R Z3232 u64 64),(R Z7190 u16 16),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4785 u78 78),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u57 Z1250 57),Z5381,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2266 u60 60),Z6394,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3505,(R Z7411 u16 16),Z3505,Z3505⟩⟩,⟨⟨Z482,(R (R Z4872 u78 78) u120 120),Z482,Z482⟩,⟨(R u30 Z1517 30),(R Z5530 u102 102),(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨Z2649,(R Z6727 u46 46),Z2649,Z2649⟩,⟨Z3782,(R Z7584 u46 46),Z3782,Z3782⟩⟩,⟨⟨(R u79 Z751 79),(R Z5128 u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u4 Z1834 4),(R (R Z5703 u102 102) u120 120),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2822 53),(R (R Z6945 u16 16) u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩,⟨(R Z4048 u78 78),(R Z7795 u64 64),(R Z4048 u78 78),(R Z4048 u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4604,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1070 u87 87),(R (R Z5281 u87 87) u120 120),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z2151,Z6018,Z2151,Z2151⟩,⟨Z3319,(R Z7237 u64 64),Z3319,Z3319⟩⟩,⟨⟨(R (R Z280 u78 78) u102 102),(R (R Z4804 u78 78) u91 91),(R (R Z280 u78 78) u102 102),(R (R Z280 u78 78) u102 102)⟩,⟨Z1316,Z5411,Z1316,Z1316⟩,⟨(R (R (R (R Z2398 u78 78) u102 102) u109 109) u112 112),Z6474,(R (R (R (R Z2398 u78 78) u102 102) u109 109) u112 112),(R (R (R (R Z2398 u78 78) u102 102) u109 109) u112 112)⟩,⟨Z3596,(R Z7438 u16 16),Z3596,Z3596⟩⟩,⟨⟨(R u4 Z548 4),(R Z4893 u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R (R Z1601 u87 87) u91 91) u96 96),Z5553,(R (R (R Z1601 u87 87) u91 91) u96 96),(R (R (R Z1601 u87 87) u91 91) u96 96)⟩,⟨(R Z2715 u120 120),(R Z6788 u16 16),(R Z2715 u120 120),(R Z2715 u120 120)⟩,⟨Z3832,Z7640,Z3832,Z3832⟩⟩,⟨⟨Z859,(R Z5153 u120 120),Z859,Z859⟩,⟨(R u53 Z1879 53),Z5741,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u57 Z2920 57),(R Z7021 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩,⟨(R Z4190 u87 87),Z7835,(R Z4190 u87 87),(R Z4190 u87 87)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4730,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1123 u94 94),(R Z5305 u87 87),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2186 u122 122),Z6186,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3375,(R (R Z7303 u16 16) u46 46),Z3375,Z3375⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4822 u78 78) u120 120),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1394,(R Z5458 u91 91),Z1394,Z1394⟩,⟨(R u79 Z2446 79),Z6606,(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3680,(R Z7468 u16 16),Z3680,Z3680⟩⟩,⟨⟨Z599,(R Z5071 u87 87),Z599,Z599⟩,⟨Z1735,(R Z5573 u120 120),Z1735,Z1735⟩,⟨(R u117 Z2743 117),(R Z6835 u46 46),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3880,(R Z7674 u46 46),Z3880,Z3880⟩⟩,⟨⟨Z914,Z5181,Z914,Z914⟩,⟨Z1984,(R Z5800 u112 112),Z1984,Z1984⟩,⟨(R u57 Z2955 57),(R Z7073 u16 16),(R u57 Z2955 57),(R u57 Z2955 57)⟩,(R Z4252 u87 87)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4767 u78 78),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u32 Z1184 32),Z5339,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2219,(R Z6318 u16 16),Z2219,Z2219⟩,⟨Z3425,Z7367,Z3425,Z3425⟩⟩,⟨⟨(R u65 Z415 65),(R Z4853 u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1499,(R (R Z5493 u91 91) u112 112),Z1499,Z1499⟩,⟨Z2576,Z6666,Z2576,Z2576⟩,⟨Z3732,Z7495,Z3732,Z3732⟩⟩,⟨⟨(R u79 Z734 79),(R (R Z5094 u91 91) u109 109),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨Z1802,(R (R Z5673 u102 102) u112 112),Z1802,Z1802⟩,⟨(R u53 Z2761 53),Z6895,(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨(R (R Z3990 u78 78) u91 91),(R Z7727 u46 46),(R (R Z3990 u78 78) u91 91),(R (R Z3990 u78 78) u91 91)⟩⟩,⟨⟨(R (R Z969 u87 87) u91 91),(R (R Z5212 u87 87) u91 91),(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨Z2024,(R (R Z5834 u109 109) u120 120),Z2024,Z2024⟩,⟨(R u124 (R Z3103 u123 123) 124),(R Z7117 u64 64),(R u124 (R Z3103 u123 123) 124),(R u124 (R Z3103 u123 123) 124)⟩,(R Z4362 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4536,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1015 68),(R (R (R Z5254 u87 87) u102 102) u120 120),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u57 Z2086 57),Z5958,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3237,(R Z7197 u16 16),Z3237,Z3237⟩⟩,⟨⟨(R u65 Z219 65),(R Z4790 u78 78),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u121 Z1271 121),Z5388,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u124 Z2278 124),Z6422,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3539,(R Z7420 u16 16),Z3539,Z3539⟩⟩,⟨⟨(R Z491 u78 78),(R (R Z4877 u78 78) u109 109),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1553,Z5537,Z1553,Z1553⟩,⟨(R Z2663 u123 123),Z6740,(R Z2663 u123 123),(R Z2663 u123 123)⟩,⟨Z3789,Z7602,Z3789,Z3789⟩⟩,⟨⟨(R u79 Z755 79),(R Z5132 u102 102),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u68 Z1848 68),Z5719,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R (R Z2857 u87 87) u120 120),Z6973,(R (R Z2857 u87 87) u120 120),(R (R Z2857 u87 87) u120 120)⟩,⟨(R Z4130 u91 91),(R Z7804 u46 46),(R Z4130 u91 91),(R Z4130 u91 91)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4624 u109 109) u112 112),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1082,(R (R Z5287 u87 87) u109 109),Z1082,Z1082⟩,⟨Z2163,Z6054,Z2163,Z2163⟩,⟨Z3333,(R Z7261 u46 46),Z3333,Z3333⟩⟩,⟨⟨(R Z303 u15 15),(R (R Z4808 u78 78) u91 91),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R (R Z1336 u94 94) u122 122),(R Z5420 u91 91),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨Z2402,(R Z6490 u64 64),Z2402,Z2402⟩,⟨Z3620,(R Z7442 u16 16),Z3620,Z3620⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4899 u78 78) u120 120),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u32 (R u30 Z1617 30) 32),Z5558,(R u32 (R u30 Z1617 30) 32),(R u32 (R u30 Z1617 30) 32)⟩,⟨(R u53 Z2726 53),(R (R Z6792 u16 16) u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3840,Z7654,Z3840,Z3840⟩⟩,⟨⟨Z887,Z5159,Z887,Z887⟩,⟨(R u117 Z1909 117),(R Z5757 u120 120),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u57 Z2929 57),Z7028,(R u57 Z2929 57),(R u57 Z2929 57)⟩,⟨(R (R Z4206 u87 87) u102 102),(R Z7841 u64 64),(R (R Z4206 u87 87) u102 102),(R (R Z4206 u87 87) u102 102)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4753 u78 78) u91 91),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R Z1127 u94 94),(R Z5313 u91 91),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2191,Z6214,Z2191,Z2191⟩,⟨Z3382,Z7320,Z3382,Z3382⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4840 u78 78) u102 102),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u124 Z1435 124),(R (R Z5474 u91 91) u112 112),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6622,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3686,(R Z7476 u16 16),Z3686,Z3686⟩⟩,⟨⟨(R Z620 u15 15),Z5077,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R Z1761 u102 102),Z5579,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u117 Z2748 117),Z6854,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3884,(R Z7678 u46 46),Z3884,Z3884⟩⟩,⟨⟨Z922,(R Z5188 u120 120),Z922,Z922⟩,⟨Z1998,(R Z5812 u120 120),Z1998,Z1998⟩,⟨(R u57 Z3012 57),(R Z7079 u16 16),(R u57 Z3012 57),(R u57 Z3012 57)⟩,(R Z4267 u102 102)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R (R Z4772 u78 78) u87 87) u102 102),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u32 Z1202 32),(R (R Z5356 u102 102) u112 112),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2226,(R (R Z6334 u16 16) u46 46),Z2226,Z2226⟩,⟨Z3446,Z7385,Z3446,Z3446⟩⟩,⟨⟨(R u65 Z424 65),(R Z4858 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u32 (R u30 Z1504 30) 32),(R Z5501 u91 91),(R u32 (R u30 Z1504 30) 32),(R u32 (R u30 Z1504 30) 32)⟩,⟨Z2585,Z6678,Z2585,Z2585⟩,⟨Z3738,(R Z7511 u64 64),Z3738,Z3738⟩⟩,⟨⟨(R u79 Z738 79),(R Z5103 u102 102),(R u79 Z738 79),(R u79 Z738 79)⟩,⟨Z1813,(R Z5678 u102 102),Z1813,Z1813⟩,⟨(R u117 Z2788 117),Z6919,(R u117 Z2788 117),(R u117 Z2788 117)⟩,⟨(R Z4008 u78 78),Z7770,(R Z4008 u78 78),(R Z4008 u78 78)⟩⟩,⟨⟨(R u4 Z978 4),(R (R Z5220 u87 87) u91 91),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2028,(R (R Z5843 u112 112) u120 120),Z2028,Z2028⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7139,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩,Z4380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4548,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u53 Z1032 53),(R (R Z5261 u87 87) u112 112),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u57 Z2102 57),Z5978,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R Z3258 u123 123),(R (R Z7201 u16 16) u64 64),(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩,⟨⟨Z249,(R Z4794 u78 78),Z249,Z249⟩,⟨Z1288,(R Z5395 u109 109),Z1288,Z1288⟩,⟨(R Z2316 u46 46),Z6442,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3566,(R Z7426 u16 16),Z3566,Z3566⟩⟩,⟨⟨(R Z514 u15 15),(R (R Z4882 u78 78) u109 109),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u32 Z1558 32),Z5542,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2669,Z6768,Z2669,Z2669⟩,⟨Z3806,(R Z7619 u46 46),Z3806,Z3806⟩⟩,⟨⟨Z811,(R Z5141 u112 112),Z811,Z811⟩,⟨(R u68 Z1857 68),Z5724,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R Z2881 u64 64),Z6985,(R Z2881 u64 64),(R Z2881 u64 64)⟩,⟨Z4156,Z7820,Z4156,Z4156⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4672 u112 112),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u30 Z1093 30),(R (R Z5292 u87 87) u112 112),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z2169,(R Z6110 u16 16),Z2169,Z2169⟩,⟨Z3351,(R Z7279 u46 46),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z316 79),(R (R Z4814 u78 78) u102 102),(R u79 Z316 79),(R u79 Z316 79)⟩,⟨(R (R Z1340 u94 94) u122 122),(R Z5425 u91 91),(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨Z2407,Z6526,Z2407,Z2407⟩,⟨Z3644,(R Z7456 u16 16),Z3644,Z3644⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z5061 u87 87) u102 102),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u65 Z1692 65),(R Z5564 u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u53 Z2731 53),Z6820,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3868,(R Z7659 u64 64),Z3868,Z3868⟩⟩,⟨⟨Z895,(R Z5166 u109 109),Z895,Z895⟩,⟨Z1937,(R Z5785 u120 120),Z1937,Z1937⟩,⟨(R u121 Z2942 121),Z7044,(R u121 Z2942 121),(R u121 Z2942 121)⟩,⟨(R Z4220 u87 87),(R (R Z7851 u46 46) u64 64),(R Z4220 u87 87),(R Z4220 u87 87)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4758 u78 78),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1135,Z5329,Z1135,Z1135⟩,⟨Z2198,Z6246,Z2198,Z2198⟩,⟨Z3390,Z7337,Z3390,Z3390⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4844 u78 78) u102 102),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1473,(R (R (R Z5481 u91 91) u109 109) u112 112),Z1473,Z1473⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6638 u46 46),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3712,(R Z7480 u16 16),Z3712,Z3712⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z5081 u112 112),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1765,Z5586,Z1765,Z1765⟩,⟨(R u117 Z2752 117),(R Z6873 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨(R Z3978 u78 78),(R Z7686 u64 64),(R Z3978 u78 78),(R Z3978 u78 78)⟩⟩,⟨⟨Z940,(R Z5199 u87 87),Z940,Z940⟩,⟨Z2009,(R (R (R Z5819 u109 109) u112 112) u120 120),Z2009,Z2009⟩,⟨(R u124 Z3095 124),Z7086,(R u124 Z3095 124),(R u124 Z3095 124)⟩,(R Z4314 u91 91)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R (R Z4776 u78 78) u87 87) u109 109),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R (R Z1231 u87 87) u120 120),(R Z5362 u102 102),(R (R Z1231 u87 87) u120 120),(R (R Z1231 u87 87) u120 120)⟩,⟨(R Z2239 u123 123),(R (R Z6348 u16 16) u64 64),(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨Z3491,(R Z7396 u64 64),Z3491,Z3491⟩⟩,⟨⟨(R u65 Z431 65),(R Z4862 u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u30 Z1509 30),(R Z5508 u91 91),(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨(R Z2610 u122 122),(R (R Z6698 u46 46) u64 64),(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3758,(R Z7556 u64 64),Z3758,Z3758⟩⟩,⟨⟨(R u79 Z742 79),(R Z5107 u109 109),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1817,(R (R Z5685 u102 102) u109 109),Z1817,Z1817⟩,⟨(R u53 Z2808 53),(R Z6933 u16 16),(R u53 Z2808 53),(R u53 Z2808 53)⟩,⟨(R (R Z4024 u78 78) u112 112),Z7782,(R (R Z4024 u78 78) u112 112),(R (R Z4024 u78 78) u112 112)⟩⟩,⟨⟨(R u4 Z986 4),(R Z5225 u87 87),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2033,(R (R Z5849 u112 112) u120 120),Z2033,Z2033⟩,⟨Z3158,Z7143,Z3158,Z3158⟩,(R Z4392 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4414,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u68 Z1002 68),(R Z5230 u87 87),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2052,(R Z5859 u120 120),Z2052,Z2052⟩,⟨(R (R Z3207 u94 94) u122 122),(R Z7167 u46 46),(R (R Z3207 u94 94) u122 122),(R (R Z3207 u94 94) u122 122)⟩⟩,⟨⟨(R u1 Z192 1),(R (R Z4782 u78 78) u87 87),(R u1 Z192 1),(R u1 Z192 1)⟩,⟨(R u57 Z1239 57),Z5373,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2247,Z6378,Z2247,Z2247⟩,⟨Z3500,(R Z7408 u16 16),Z3500,Z3500⟩⟩,⟨⟨Z464,(R (R Z4868 u78 78) u109 109),Z464,Z464⟩,⟨(R u32 (R u30 Z1514 30) 32),(R (R Z5525 u102 102) u112 112),(R u32 (R u30 Z1514 30) 32),(R u32 (R u30 Z1514 30) 32)⟩,⟨Z2635,Z6718,Z2635,Z2635⟩,⟨Z3776,Z7576,Z3776,Z3776⟩⟩,⟨⟨(R u79 Z747 79),Z5113,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u4 Z1828 4),(R Z5696 u102 102),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2819 53),(R (R Z6942 u16 16) u46 46),(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨(R (R Z4036 u78 78) u120 120),(R Z7790 u64 64),(R (R Z4036 u78 78) u120 120),(R (R Z4036 u78 78) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4594 u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1059 117),(R Z5275 u87 87),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u121 Z2125 121),Z6006,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u124 Z3291 124),Z7229,(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R Z275 u78 78),(R (R (R Z4801 u78 78) u91 91) u102 102),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u30 Z1305 30),Z5407,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R (R (R Z2395 u102 102) u109 109) u112 112),Z6466,(R (R (R Z2395 u102 102) u109 109) u112 112),(R (R (R Z2395 u102 102) u109 109) u112 112)⟩,⟨Z3585,(R Z7432 u16 16),Z3585,Z3585⟩⟩,⟨⟨(R u79 Z526 79),(R (R Z4888 u78 78) u112 112),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1568,Z5550,Z1568,Z1568⟩,⟨(R u124 Z2700 124),(R Z6781 u16 16),(R u124 Z2700 124),(R u124 Z2700 124)⟩,⟨Z3829,(R Z7631 u64 64),Z3829,Z3829⟩⟩,⟨⟨(R u65 Z849 65),(R Z5149 u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u68 Z1864 68),(R (R Z5734 u112 112) u120 120),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u57 Z2914 57),(R Z7005 u46 46),(R u57 Z2914 57),(R u57 Z2914 57)⟩,⟨(R Z4176 u120 120),(R Z7831 u64 64),(R Z4176 u120 120),(R Z4176 u120 120)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4708,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1115,(R Z5301 u87 87),Z1115,Z1115⟩,⟨Z2180,(R Z6154 u46 46),Z2180,Z2180⟩,⟨Z3359,(R Z7298 u16 16),Z3359,Z3359⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4819 u78 78) u112 112),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1363,(R (R Z5445 u91 91) u102 102),Z1363,Z1363⟩,⟨Z2418,Z6590,Z2418,Z2418⟩,⟨Z3672,(R (R Z7464 u16 16) u46 46),Z3672,Z3672⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z5066 u87 87) u112 112),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1712,(R Z5570 u112 112),Z1712,Z1712⟩,⟨(R u117 Z2740 117),(R Z6828 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3877,(R Z7669 u46 46),Z3877,Z3877⟩⟩,⟨⟨Z908,(R Z5176 u112 112),Z908,Z908⟩,⟨Z1977,(R Z5796 u112 112),Z1977,Z1977⟩,⟨(R u57 Z2952 57),(R Z7068 u16 16),(R u57 Z2952 57),(R u57 Z2952 57)⟩,(R (R Z4240 u87 87) u120 120)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4763 u78 78),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1153,Z5335,Z1153,Z1153⟩,⟨Z2215,(R Z6302 u16 16),Z2215,Z2215⟩,⟨Z3418,(R Z7349 u46 46),Z3418,Z3418⟩⟩,⟨⟨(R u1 Z389 1),(R Z4850 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1496 u94 94),(R (R Z5488 u91 91) u112 112),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6657 u46 46),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3726,(R Z7486 u16 16),Z3726,Z3726⟩⟩,⟨⟨(R (R Z674 u16 16) u46 46),Z5087,(R (R Z674 u16 16) u46 46),(R (R Z674 u16 16) u46 46)⟩,⟨Z1789,(R Z5663 u102 102),Z1789,Z1789⟩,⟨(R u53 Z2757 53),(R Z6886 u16 16),(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨(R Z3986 u78 78),Z7715,(R Z3986 u78 78),(R Z3986 u78 78)⟩⟩,⟨⟨(R Z966 u87 87),(R (R Z5208 u87 87) u91 91),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z2021,(R (R Z5828 u109 109) u120 120),Z2021,Z2021⟩,⟨(R u124 (R (R Z3100 u122 122) u123 123) 124),Z7112,(R u124 (R (R Z3100 u122 122) u123 123) 124),(R u124 (R (R Z3100 u122 122) u123 123) 124)⟩,(R (R Z4344 u91 91) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4524 u109 109),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z1010 68),(R (R Z5247 u87 87) u102 102),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R (R Z2081 u112 112) u120 120),(R Z5871 u120 120),(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨(R Z3233 u64 64),(R Z7191 u16 16),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z4787 u78 78) u102 102),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u57 Z1251 57),(R Z5382 u109 109),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2267 u60 60),(R Z6398 u64 64),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3531,(R Z7417 u16 16),Z3531,Z3531⟩⟩,⟨⟨(R Z487 u78 78),(R Z4874 u78 78),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u30 Z1518 30),(R Z5531 u102 102),(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨Z2658,(R Z6733 u16 16),Z2658,Z2658⟩,⟨Z3784,Z7586,Z3784,Z3784⟩⟩,⟨⟨(R u79 Z752 79),(R Z5129 u102 102),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u4 Z1836 4),(R (R Z5704 u102 102) u120 120),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2843 117),Z6964,(R u117 Z2843 117),(R u117 Z2843 117)⟩,⟨(R Z4122 u87 87),Z7797,(R Z4122 u87 87),(R Z4122 u87 87)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4608 u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1076,(R Z5283 u87 87),Z1076,Z1076⟩,⟨(R Z2157 u46 46),Z6022,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3323,Z7242,Z3323,Z3323⟩⟩,⟨⟨Z281,(R (R (R Z4805 u78 78) u91 91) u109 109),Z281,Z281⟩,⟨Z1317,(R Z5413 u120 120),Z1317,Z1317⟩,⟨(R (R (R Z2399 u78 78) u102 102) u109 109),(R Z6478 u46 46),(R (R (R Z2399 u78 78) u102 102) u109 109),(R (R (R Z2399 u78 78) u102 102) u109 109)⟩,⟨Z3613,(R Z7439 u16 16),Z3613,Z3613⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4894 u78 78) u120 120),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u32 (R u30 Z1607 30) 32),Z5554,(R u32 (R u30 Z1607 30) 32),(R u32 (R u30 Z1607 30) 32)⟩,⟨(R u53 Z2721 53),(R (R Z6789 u16 16) u46 46),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3833,Z7641,Z3833,Z3833⟩⟩,⟨⟨Z864,Z5156,Z864,Z864⟩,⟨(R u53 Z1885 53),Z5745,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u57 Z2921 57),(R Z7023 u46 46),(R u57 Z2921 57),(R u57 Z2921 57)⟩,⟨(R (R Z4194 u87 87) u91 91),(R Z7837 u46 46),(R (R Z4194 u87 87) u91 91),(R (R Z4194 u87 87) u91 91)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4732,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1124 u94 94),(R (R Z5308 u87 87) u120 120),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2187 u122 122),Z6202,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3376,(R Z7304 u16 16),Z3376,Z3376⟩⟩,⟨⟨(R u4 Z353 4),(R Z4824 u78 78),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u32 Z1395 32),(R (R Z5460 u91 91) u120 120),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u79 Z2447 79),Z6610,(R u79 Z2447 79),(R u79 Z2447 79)⟩,⟨Z3682,(R Z7471 u16 16),Z3682,Z3682⟩⟩,⟨⟨Z606,(R Z5072 u87 87),Z606,Z606⟩,⟨Z1736,Z5575,Z1736,Z1736⟩,⟨(R u117 Z2744 117),Z6850,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3881,Z7675,Z3881,Z3881⟩⟩,⟨⟨Z915,Z5182,Z915,Z915⟩,⟨Z1986,(R Z5801 u112 112),Z1986,Z1986⟩,⟨(R u57 Z2956 57),(R Z7076 u16 16),(R u57 Z2956 57),(R u57 Z2956 57)⟩,(R Z4254 u91 91)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4768 u78 78) u87 87),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1186,(R Z5352 u102 102),Z1186,Z1186⟩,⟨Z2220,(R Z6322 u16 16),Z2220,Z2220⟩,⟨Z3427,Z7368,Z3427,Z3427⟩⟩,⟨⟨(R u65 Z418 65),(R Z4854 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u32 (R u30 Z1501 30) 32),(R Z5497 u91 91),(R u32 (R u30 Z1501 30) 32),(R u32 (R u30 Z1501 30) 32)⟩,⟨Z2581,(R Z6669 u64 64),Z2581,Z2581⟩,⟨Z3733,Z7501,Z3733,Z3733⟩⟩,⟨⟨(R u79 Z735 79),(R Z5096 u91 91),(R u79 Z735 79),(R u79 Z735 79)⟩,⟨Z1803,(R Z5674 u102 102),Z1803,Z1803⟩,⟨(R u53 Z2763 53),(R Z6897 u46 46),(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨(R (R Z3992 u78 78) u91 91),(R (R Z7729 u46 46) u64 64),(R (R Z3992 u78 78) u91 91),(R (R Z3992 u78 78) u91 91)⟩⟩,⟨⟨Z970,(R (R (R Z5215 u87 87) u91 91) u112 112),Z970,Z970⟩,⟨Z2025,(R Z5837 u109 109),Z2025,Z2025⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7119,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩,(R Z4366 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4538 u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1016 68),(R (R Z5256 u87 87) u102 102),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u57 Z2089 57),Z5962,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3245,(R (R Z7198 u16 16) u46 46),Z3245,Z3245⟩⟩,⟨⟨Z225,(R (R Z4791 u78 78) u109 109),Z225,Z225⟩,⟨(R u121 Z1279 121),Z5389,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u124 Z2282 124),Z6426,(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨Z3540,(R (R Z7422 u16 16) u64 64),Z3540,Z3540⟩⟩,⟨⟨(R Z492 u78 78),(R (R Z4878 u78 78) u109 109),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R u32 Z1554 32),(R Z5538 u120 120),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R Z2665 u123 123),Z6742,(R Z2665 u123 123),(R Z2665 u123 123)⟩,⟨Z3792,(R Z7604 u64 64),Z3792,Z3792⟩⟩,⟨⟨(R u79 Z756 79),(R (R Z5134 u102 102) u120 120),(R u79 Z756 79),(R u79 Z756 79)⟩,⟨(R u68 Z1851 68),Z5720,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2865,Z6976,Z2865,Z2865⟩,⟨Z4134,Z7806,Z4134,Z4134⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4636 u109 109) u120 120),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u30 Z1087 30),(R (R (R Z5288 u87 87) u109 109) u120 120),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z2164,Z6070,Z2164,Z2164⟩,⟨Z3337,(R Z7264 u64 64),Z3337,Z3337⟩⟩,⟨⟨Z304,(R (R (R Z4809 u78 78) u91 91) u120 120),Z304,Z304⟩,⟨(R (R Z1337 u94 94) u122 122),(R Z5422 u91 91),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨Z2403,(R Z6492 u64 64),Z2403,Z2403⟩,⟨Z3633,(R (R Z7443 u16 16) u64 64),Z3633,Z3633⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4900 u78 78) u120 120),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R u32 (R Z1631 u16 16) 32) u64 64),(R (R Z5559 u109 109) u112 112),(R (R u32 (R Z1631 u16 16) 32) u64 64),(R (R u32 (R Z1631 u16 16) 32) u64 64)⟩,⟨(R u53 Z2727 53),Z6803,(R u53 Z2727 53),(R u53 Z2727 53)⟩,⟨Z3854,Z7655,Z3854,Z3854⟩⟩,⟨⟨Z888,(R Z5161 u120 120),Z888,Z888⟩,⟨(R u117 Z1913 117),(R Z5766 u109 109),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u121 Z2939 121),(R (R Z7033 u46 46) u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩,⟨(R Z4212 u87 87),(R Z7842 u64 64),(R Z4212 u87 87),(R Z4212 u87 87)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4754 u78 78),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R Z1128 u94 94),(R (R Z5315 u91 91) u102 102),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2194,(R Z6218 u46 46),Z2194,Z2194⟩,⟨Z3384,Z7323,Z3384,Z3384⟩⟩,⟨⟨(R u68 Z367 68),(R (R (R Z4841 u78 78) u102 102) u109 109),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u124 Z1436 124),(R Z5475 u91 91),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),(R Z6626 u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3689,(R Z7477 u16 16),Z3689,Z3689⟩⟩,⟨⟨(R Z621 u15 15),Z5078,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1762,Z5580,Z1762,Z1762⟩,⟨(R u117 Z2749 117),(R Z6855 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3885,(R Z7681 u64 64),Z3885,Z3885⟩⟩,⟨⟨Z928,(R Z5189 u120 120),Z928,Z928⟩,⟨Z2001,(R Z5813 u120 120),Z2001,Z2001⟩,⟨(R u57 Z3013 57),(R Z7080 u16 16),(R u57 Z3013 57),(R u57 Z3013 57)⟩,Z4274⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4773 u78 78) u87 87),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1205,(R Z5357 u102 102),Z1205,Z1205⟩,⟨Z2230,(R Z6338 u16 16),Z2230,Z2230⟩,⟨Z3452,(R Z7387 u64 64),Z3452,Z3452⟩⟩,⟨⟨(R u65 Z427 65),(R Z4859 u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u30 Z1505 30),(R Z5502 u91 91),(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨Z2602,Z6682,Z2602,Z2602⟩,⟨Z3739,Z7513,Z3739,Z3739⟩⟩,⟨⟨(R u79 Z739 79),Z5104,(R u79 Z739 79),(R u79 Z739 79)⟩,⟨Z1814,(R Z5679 u102 102),Z1814,Z1814⟩,⟨(R (R Z2805 u102 102) u120 120),Z6920,(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩,⟨(R Z4010 u78 78),Z7776,(R Z4010 u78 78),(R Z4010 u78 78)⟩⟩,⟨⟨(R u4 Z980 4),(R (R Z5221 u87 87) u91 91),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2029,(R Z5845 u112 112),Z2029,Z2029⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7140,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩,Z4382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4552,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u53 Z1036 53),(R (R Z5264 u87 87) u120 120),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u121 Z2112 121),Z5982,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R Z3259 u123 123),Z7220,(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩,⟨⟨Z250,(R (R Z4795 u78 78) u120 120),Z250,Z250⟩,⟨(R u30 Z1294 30),(R Z5396 u109 109),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨(R Z2318 u46 46),(R Z6446 u64 64),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3575,(R Z7428 u16 16),Z3575,Z3575⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z4883 u78 78) u112 112),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u32 Z1560 32),(R Z5544 u112 112),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2672,Z6770,Z2672,Z2672⟩,⟨Z3823,Z7620,Z3823,Z3823⟩⟩,⟨⟨(R u1 Z814 1),Z5142,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1859 68),(R (R Z5725 u109 109) u112 112),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2882,Z6986,Z2882,Z2882⟩,⟨Z4166,Z7821,Z4166,Z4166⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4686,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1099,(R (R Z5293 u87 87) u112 112),Z1099,Z1099⟩,⟨Z2171,Z6114,Z2171,Z2171⟩,⟨Z3352,Z7280,Z3352,Z3352⟩⟩,⟨⟨(R u79 Z322 79),(R Z4815 u78 78),(R u79 Z322 79),(R u79 Z322 79)⟩,⟨Z1346,(R Z5426 u91 91),Z1346,Z1346⟩,⟨Z2409,Z6570,Z2409,Z2409⟩,⟨Z3645,(R (R Z7457 u16 16) u46 46),Z3645,Z3645⟩⟩,⟨⟨(R u68 Z581 68),(R Z5062 u87 87),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u65 Z1694 65),(R Z5565 u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u53 Z2735 53),Z6821,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3873,Z7661,Z3873,Z3873⟩⟩,⟨⟨Z897,(R (R Z5168 u109 109) u120 120),Z897,Z897⟩,⟨(R Z1945 u46 46),(R (R Z5789 u109 109) u112 112),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u121 Z2943 121),(R Z7053 u16 16),(R u121 Z2943 121),(R u121 Z2943 121)⟩,⟨(R (R Z4222 u87 87) u109 109),(R Z7852 u64 64),(R (R Z4222 u87 87) u109 109),(R (R Z4222 u87 87) u109 109)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4759 u78 78),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1137,Z5330,Z1137,Z1137⟩,⟨Z2207,Z6262,Z2207,Z2207⟩,⟨Z3412,(R Z7339 u46 46),Z3412,Z3412⟩⟩,⟨⟨(R u68 Z377 68),(R (R (R Z4845 u78 78) u102 102) u120 120),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1485,(R (R Z5482 u91 91) u109 109),Z1485,Z1485⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6642,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3713,(R (R Z7482 u16 16) u64 64),Z3713,Z3713⟩⟩,⟨⟨Z657,Z5082,Z657,Z657⟩,⟨Z1770,(R Z5654 u102 102),Z1770,Z1770⟩,⟨Z2753,(R Z6878 u46 46),Z2753,Z2753⟩,⟨(R Z3980 u78 78),(R Z7687 u64 64),(R Z3980 u78 78),(R Z3980 u78 78)⟩⟩,⟨⟨Z941,(R (R Z5200 u87 87) u109 109),Z941,Z941⟩,⟨Z2010,(R (R Z5821 u109 109) u112 112),Z2010,Z2010⟩,⟨(R u124 Z3096 124),Z7089,(R u124 Z3096 124),(R u124 Z3096 124)⟩,(R Z4328 u91 91)⟩⟩,⟨⟨⟨Z175,(R (R (R Z4777 u78 78) u87 87) u112 112),Z175,Z175⟩,⟨(R (R (R Z1232 u87 87) u96 96) u120 120),(R Z5366 u112 112),(R (R (R Z1232 u87 87) u96 96) u120 120),(R (R (R Z1232 u87 87) u96 96) u120 120)⟩,⟨(R Z2240 u123 123),Z6350,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨Z3493,(R Z7397 u64 64),Z3493,Z3493⟩⟩,⟨⟨Z436,(R Z4863 u78 78),Z436,Z436⟩,⟨(R u30 Z1510 30),(R Z5521 u102 102),(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨(R Z2611 u122 122),(R (R Z6700 u46 46) u64 64),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3759,Z7567,Z3759,Z3759⟩⟩,⟨⟨(R u79 Z743 79),(R Z5108 u112 112),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1818,(R (R Z5687 u102 102) u112 112),Z1818,Z1818⟩,⟨(R u53 Z2809 53),(R Z6934 u16 16),(R u53 Z2809 53),(R u53 Z2809 53)⟩,⟨(R Z4028 u78 78),(R Z7783 u46 46),(R Z4028 u78 78),(R Z4028 u78 78)⟩⟩,⟨⟨(R u4 Z987 4),(R Z5226 u87 87),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2038,(R Z5852 u112 112),Z2038,Z2038⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7144 u64 64),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩,(R Z4396 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4472 u102 102),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u68 Z1004 68),(R (R Z5231 u87 87) u120 120),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R (R (R Z2077 u102 102) u112 112) u120 120),(R Z5864 u120 120),(R (R (R Z2077 u102 102) u112 112) u120 120),(R (R (R Z2077 u102 102) u112 112) u120 120)⟩,⟨(R (R Z3209 u94 94) u122 122),(R (R Z7169 u46 46) u64 64),(R (R Z3209 u94 94) u122 122),(R (R Z3209 u94 94) u122 122)⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z4783 u78 78) u87 87),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u57 Z1242 57),(R Z5378 u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2249,(R Z6386 u46 46),Z2249,Z2249⟩,⟨Z3501,(R Z7409 u16 16),Z3501,Z3501⟩⟩,⟨⟨Z466,(R (R Z4869 u78 78) u112 112),Z466,Z466⟩,⟨(R u32 (R u30 Z1515 30) 32),(R Z5527 u102 102),(R u32 (R u30 Z1515 30) 32),(R u32 (R u30 Z1515 30) 32)⟩,⟨Z2639,Z6719,Z2639,Z2639⟩,⟨Z3778,(R Z7577 u64 64),Z3778,Z3778⟩⟩,⟨⟨(R u79 Z748 79),Z5114,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u4 Z1831 4),(R (R Z5698 u102 102) u120 120),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2820 53),(R Z6943 u16 16),(R u53 Z2820 53),(R u53 Z2820 53)⟩,⟨(R Z4044 u78 78),(R (R Z7793 u46 46) u64 64),(R Z4044 u78 78),(R Z4044 u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4596 u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1067 117),(R (R Z5277 u87 87) u109 109),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z2131 u109 109),Z6010,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R (R (R Z3314 u96 96) u112 112) u120 120),Z7232,(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩,⟨⟨(R (R Z276 u78 78) u102 102),(R (R Z4802 u78 78) u91 91),(R (R Z276 u78 78) u102 102),(R (R Z276 u78 78) u102 102)⟩,⟨(R u30 Z1307 30),(R Z5408 u120 120),(R u30 Z1307 30),(R u30 Z1307 30)⟩,⟨(R (R (R (R Z2396 u78 78) u102 102) u109 109) u112 112),Z6469,(R (R (R (R Z2396 u78 78) u102 102) u109 109) u112 112),(R (R (R (R Z2396 u78 78) u102 102) u109 109) u112 112)⟩,⟨Z3586,(R (R Z7433 u16 16) u64 64),Z3586,Z3586⟩⟩,⟨⟨(R u79 Z532 79),(R (R Z4890 u78 78) u120 120),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1571,(R Z5551 u109 109),Z1571,Z1571⟩,⟨(R u124 Z2701 124),(R Z6784 u16 16),(R u124 Z2701 124),(R u124 Z2701 124)⟩,⟨Z3830,Z7634,Z3830,Z3830⟩⟩,⟨⟨(R u65 Z851 65),(R Z5150 u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1871,(R Z5736 u112 112),Z1871,Z1871⟩,⟨(R u57 Z2916 57),Z7006,(R u57 Z2916 57),(R u57 Z2916 57)⟩,⟨Z4182,(R Z7833 u46 46),Z4182,Z4182⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4714 u120 120),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1118,(R Z5302 u87 87),Z1118,Z1118⟩,⟨(R Z2183 u122 122),Z6158,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3372,(R Z7301 u16 16),Z3372,Z3372⟩⟩,⟨⟨(R u4 Z341 4),(R Z4820 u78 78),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1364,(R (R Z5448 u91 91) u102 102),Z1364,Z1364⟩,⟨Z2444,(R Z6600 u64 64),Z2444,Z2444⟩,⟨Z3675,(R Z7465 u16 16),Z3675,Z3675⟩⟩,⟨⟨(R u68 Z590 68),(R Z5067 u87 87),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1729,(R Z5571 u112 112),Z1729,Z1729⟩,⟨(R u117 Z2741 117),Z6830,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3878,(R Z7672 u64 64),Z3878,Z3878⟩⟩,⟨⟨Z911,(R Z5177 u112 112),Z911,Z911⟩,⟨Z1981,(R Z5797 u112 112),Z1981,Z1981⟩,⟨(R u57 Z2953 57),(R Z7070 u16 16),(R u57 Z2953 57),(R u57 Z2953 57)⟩,(R Z4246 u87 87)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4764 u78 78) u120 120),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1154,(R Z5336 u120 120),Z1154,Z1154⟩,⟨Z2216,(R Z6306 u16 16),Z2216,Z2216⟩,⟨Z3422,Z7364,Z3422,Z3422⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4851 u78 78) u109 109),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1497 u94 94),(R (R (R Z5490 u91 91) u112 112) u120 120),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2560,(R Z6658 u46 46),Z2560,Z2560⟩,⟨Z3729,(R (R Z7487 u16 16) u64 64),Z3729,Z3729⟩⟩,⟨⟨(R u79 Z732 79),(R (R Z5090 u91 91) u102 102),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨Z1796,(R Z5670 u102 102),Z1796,Z1796⟩,⟨(R u53 Z2758 53),Z6888,(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨(R Z3987 u78 78),(R Z7719 u46 46),(R Z3987 u78 78),(R Z3987 u78 78)⟩⟩,⟨⟨(R Z967 u91 91),(R (R (R Z5210 u87 87) u91 91) u102 102),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z2022,(R Z5830 u109 109),Z2022,Z2022⟩,⟨(R u124 (R (R Z3101 u122 122) u123 123) 124),(R Z7114 u46 46),(R u124 (R (R Z3101 u122 122) u123 123) 124),(R u124 (R (R Z3101 u122 122) u123 123) 124)⟩,(R Z4352 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4528 u112 112),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z1012 68),(R (R Z5249 u87 87) u102 102),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R (R (R Z2082 u102 102) u112 112) u120 120),Z5947,(R (R (R Z2082 u102 102) u112 112) u120 120),(R (R (R Z2082 u102 102) u112 112) u120 120)⟩,⟨(R Z3234 u64 64),(R Z7193 u16 16),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4788 u78 78),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u121 Z1268 121),(R Z5383 u112 112),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u124 Z2271 124),Z6414,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3536,(R Z7418 u16 16),Z3536,Z3536⟩⟩,⟨⟨(R Z488 u78 78),(R Z4875 u78 78),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u30 Z1519 30),Z5533,(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨(R Z2660 u123 123),Z6737,(R Z2660 u123 123),(R Z2660 u123 123)⟩,⟨Z3786,Z7599,Z3786,Z3786⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z5130 u102 102) u109 109),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u4 Z1837 4),(R Z5717 u109 109),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2844 117),(R Z6967 u46 46),(R u117 Z2844 117),(R u117 Z2844 117)⟩,⟨(R Z4124 u87 87),(R Z7799 u46 46),(R Z4124 u87 87),(R Z4124 u87 87)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4620,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1079,(R Z5284 u87 87),Z1079,Z1079⟩,⟨(R Z2159 u46 46),(R Z6042 u16 16),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3327,(R Z7244 u46 46),Z3327,Z3327⟩⟩,⟨⟨Z291,(R (R (R Z4806 u78 78) u91 91) u112 112),Z291,Z291⟩,⟨Z1322,(R Z5414 u120 120),Z1322,Z1322⟩,⟨(R (R (R Z2400 u78 78) u102 102) u112 112),Z6482,(R (R (R Z2400 u78 78) u102 102) u112 112),(R (R (R Z2400 u78 78) u102 102) u112 112)⟩,⟨Z3617,(R (R Z7440 u16 16) u46 46),Z3617,Z3617⟩⟩,⟨⟨(R u4 Z555 4),(R Z4896 u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u32 (R u30 Z1608 30) 32),(R Z5555 u120 120),(R u32 (R u30 Z1608 30) 32),(R u32 (R u30 Z1608 30) 32)⟩,⟨(R u53 Z2724 53),(R Z6790 u16 16),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3835,(R Z7642 u64 64),Z3835,Z3835⟩⟩,⟨⟨Z877,(R Z5157 u109 109),Z877,Z877⟩,⟨(R u53 Z1888 53),(R Z5748 u120 120),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u57 Z2926 57),Z7024,(R u57 Z2926 57),(R u57 Z2926 57)⟩,⟨(R (R Z4196 u87 87) u91 91),(R Z7838 u46 46),(R (R Z4196 u87 87) u91 91),(R (R Z4196 u87 87) u91 91)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4751 u78 78) u87 87),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1125,(R (R Z5309 u87 87) u120 120),Z1125,Z1125⟩,⟨(R Z2188 u122 122),Z6206,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z3378,(R Z7305 u16 16),Z3378,Z3378⟩⟩,⟨⟨(R u68 Z361 68),(R Z4825 u78 78),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u32 Z1400 32),(R Z5462 u91 91),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R (R Z2448 u109 109) u112 112),(R Z6614 u46 46),(R (R Z2448 u109 109) u112 112),(R (R Z2448 u109 109) u112 112)⟩,⟨Z3683,(R (R Z7473 u16 16) u64 64),Z3683,Z3683⟩⟩,⟨⟨Z608,Z5074,Z608,Z608⟩,⟨Z1746,Z5576,Z1746,Z1746⟩,⟨(R u117 Z2745 117),(R Z6852 u46 46),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3882,Z7676,Z3882,Z3882⟩⟩,⟨⟨Z916,(R Z5183 u120 120),Z916,Z916⟩,⟨Z1992,Z5802,Z1992,Z1992⟩,⟨(R u57 Z3010 57),(R Z7077 u16 16),(R u57 Z3010 57),(R u57 Z3010 57)⟩,(R Z4265 u102 102)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R (R Z4769 u78 78) u87 87) u91 91),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u32 Z1191 32),(R Z5354 u102 102),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2222,(R Z6326 u16 16),Z2222,Z2222⟩,⟨Z3428,(R Z7369 u64 64),Z3428,Z3428⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4855 u78 78) u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u32 (R u30 Z1502 30) 32),(R Z5498 u91 91),(R u32 (R u30 Z1502 30) 32),(R u32 (R u30 Z1502 30) 32)⟩,⟨Z2582,(R Z6670 u64 64),Z2582,Z2582⟩,⟨Z3735,Z7503,Z3735,Z3735⟩⟩,⟨⟨(R u79 Z736 79),(R Z5100 u91 91),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨Z1805,(R Z5675 u102 102),Z1805,Z1805⟩,⟨(R u117 Z2784 117),(R Z6902 u16 16),(R u117 Z2784 117),(R u117 Z2784 117)⟩,⟨(R Z3996 u78 78),Z7730,(R Z3996 u78 78),(R Z3996 u78 78)⟩⟩,⟨⟨(R u4 Z973 4),(R (R Z5216 u87 87) u91 91),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2026,(R Z5841 u112 112),Z2026,Z2026⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7122,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩,(R Z4368 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4540 u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1023,(R Z5259 u87 87),Z1023,Z1023⟩,⟨(R u57 Z2095 57),Z5966,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3246,(R Z7199 u16 16),Z3246,Z3246⟩⟩,⟨⟨Z228,(R (R Z4792 u78 78) u112 112),Z228,Z228⟩,⟨(R u121 Z1280 121),(R (R Z5390 u109 109) u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u124 Z2284 124),(R Z6434 u46 46),(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3543,(R Z7423 u16 16),Z3543,Z3543⟩⟩,⟨⟨Z493,(R (R (R Z4879 u78 78) u109 109) u120 120),Z493,Z493⟩,⟨(R u32 Z1555 32),Z5540,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2666,Z6755,Z2666,Z2666⟩,⟨Z3801,Z7615,Z3801,Z3801⟩⟩,⟨⟨(R u79 Z757 79),(R Z5136 u102 102),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u68 Z1853 68),(R Z5721 u120 120),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2878,(R Z6978 u46 46),Z2878,Z2878⟩,⟨(R Z4142 u102 102),Z7810,(R Z4142 u102 102),(R Z4142 u102 102)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4660 u112 112) u120 120),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1088,(R (R Z5290 u87 87) u109 109),Z1088,Z1088⟩,⟨Z2166,Z6078,Z2166,Z2166⟩,⟨Z3339,(R Z7274 u46 46),Z3339,Z3339⟩⟩,⟨⟨(R Z306 u15 15),(R (R Z4811 u78 78) u91 91),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨(R Z1338 u122 122),(R (R Z5423 u91 91) u109 109),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2404,Z6502,Z2404,Z2404⟩,⟨Z3635,(R Z7454 u16 16),Z3635,Z3635⟩⟩,⟨⟨(R u68 Z574 68),(R Z4903 u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u1 Z1663 1),(R Z5561 u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2728 53),Z6809,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3861,(R Z7656 u46 46),Z3861,Z3861⟩⟩,⟨⟨Z890,Z5164,Z890,Z890⟩,⟨(R (R Z1919 u102 102) u109 109),(R Z5773 u112 112),(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,⟨(R u121 Z2940 121),(R Z7035 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩,⟨(R Z4214 u87 87),(R Z7843 u46 46),(R Z4214 u87 87),(R Z4214 u87 87)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4756 u78 78) u102 102),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1132,(R Z5325 u91 91),Z1132,Z1132⟩,⟨Z2196,Z6222,Z2196,Z2196⟩,⟨Z3385,Z7332,Z3385,Z3385⟩⟩,⟨⟨(R u68 Z371 68),(R (R (R Z4842 u78 78) u102 102) u112 112),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z5476 u91 91),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),Z6630,(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,⟨Z3691,(R (R Z7478 u16 16) u64 64),Z3691,Z3691⟩⟩,⟨⟨(R u79 Z637 79),Z5079,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R Z1763 u102 102),(R Z5582 u120 120),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u117 Z2750 117),(R Z6870 u46 46),(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3886,(R Z7682 u46 46),Z3886,Z3886⟩⟩,⟨⟨Z935,(R (R Z5196 u87 87) u102 102),Z935,Z935⟩,⟨Z2007,(R (R Z5817 u109 109) u112 112),Z2007,Z2007⟩,⟨(R u57 Z3014 57),(R (R Z7081 u16 16) u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩,(R Z4298 u120 120)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4774 u78 78) u87 87),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R (R Z1229 u87 87) u96 96),(R (R Z5359 u102 102) u120 120),(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,⟨(R Z2236 u123 123),(R Z6342 u16 16),(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨Z3488,(R Z7392 u46 46),Z3488,Z3488⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4860 u78 78) u109 109),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u30 Z1506 30),(R (R Z5504 u91 91) u120 120),(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨(R Z2607 u122 122),(R Z6690 u46 46),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3741,Z7516,Z3741,Z3741⟩⟩,⟨⟨(R u79 Z740 79),Z5105,(R u79 Z740 79),(R u79 Z740 79)⟩,⟨Z1815,(R (R (R Z5680 u102 102) u109 109) u112 112),Z1815,Z1815⟩,⟨Z2806,Z6923,Z2806,Z2806⟩,⟨(R Z4016 u78 78),Z7779,(R Z4016 u78 78),(R Z4016 u78 78)⟩⟩,⟨⟨(R u4 Z982 4),(R (R Z5223 u87 87) u102 102),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2030,(R Z5846 u112 112),Z2030,Z2030⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7141 u46 46),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩,Z4384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4564 u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u53 Z1038 53),(R Z5266 u87 87),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u121 Z2117 121),Z5994,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z3260 u123 123),Z7221,(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨Z251,(R Z4797 u78 78),Z251,Z251⟩,⟨(R u30 Z1299 30),(R (R Z5399 u112 112) u120 120),(R u30 Z1299 30),(R u30 Z1299 30)⟩,⟨(R Z2319 u46 46),Z6457,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3577,(R Z7429 u16 16),Z3577,Z3577⟩⟩,⟨⟨Z517,(R (R Z4884 u78 78) u112 112),Z517,Z517⟩,⟨(R u32 Z1562 32),Z5545,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2673,Z6773,Z2673,Z2673⟩,⟨Z3826,(R Z7622 u64 64),Z3826,Z3826⟩⟩,⟨⟨(R u65 Z840 65),(R Z5144 u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1860 68),(R (R Z5728 u109 109) u120 120),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R Z2883 u64 64),Z6989,(R Z2883 u64 64),(R Z2883 u64 64)⟩,⟨Z4168,(R Z7822 u64 64),Z4168,Z4168⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4696 u120 120),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1103,(R (R (R Z5294 u87 87) u112 112) u120 120),Z1103,Z1103⟩,⟨Z2173,Z6122,Z2173,Z2173⟩,⟨Z3353,(R Z7282 u64 64),Z3353,Z3353⟩⟩,⟨⟨(R Z330 u87 87),(R Z4816 u78 78),(R Z330 u87 87),(R Z330 u87 87)⟩,⟨Z1347,(R Z5429 u91 91),Z1347,Z1347⟩,⟨Z2412,Z6574,Z2412,Z2412⟩,⟨Z3647,(R Z7458 u16 16),Z3647,Z3647⟩⟩,⟨⟨(R u68 Z583 68),(R Z5063 u87 87),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u65 Z1698 65),(R Z5566 u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2736 53),Z6823,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3874,(R Z7663 u46 46),Z3874,Z3874⟩⟩,⟨⟨Z899,(R Z5171 u109 109),Z899,Z899⟩,⟨Z1947,(R Z5790 u109 109),Z1947,Z1947⟩,⟨(R u121 Z2944 121),Z7057,(R u121 Z2944 121),(R u121 Z2944 121)⟩,(R (R Z4226 u87 87) u112 112)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4760 u78 78) u109 109),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1146,(R Z5332 u109 109),Z1146,Z1146⟩,⟨Z2210,(R Z6278 u46 46),Z2210,Z2210⟩,⟨Z3413,Z7340,Z3413,Z3413⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4847 u78 78) u102 102),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1487,(R (R (R Z5484 u91 91) u109 109) u120 120),Z1487,Z1487⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6646,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3719,(R (R Z7483 u16 16) u46 46),Z3719,Z3719⟩⟩,⟨⟨(R u30 Z658 30),Z5083,(R u30 Z658 30),(R u30 Z658 30)⟩,⟨Z1782,(R (R Z5656 u102 102) u112 112),Z1782,Z1782⟩,⟨(R u53 Z2754 53),(R (R Z6880 u46 46) u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨(R (R Z3982 u78 78) u87 87),Z7699,(R (R Z3982 u78 78) u87 87),(R (R Z3982 u78 78) u87 87)⟩⟩,⟨⟨Z942,(R (R Z5201 u87 87) u112 112),Z942,Z942⟩,⟨Z2012,(R (R Z5822 u109 109) u112 112),Z2012,Z2012⟩,⟨(R u124 Z3097 124),Z7098,(R u124 Z3097 124),(R u124 Z3097 124)⟩,(R Z4334 u91 91)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z4778 u78 78) u87 87),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R (R (R Z1233 u87 87) u96 96) u120 120),(R Z5369 u120 120),(R (R (R Z1233 u87 87) u96 96) u120 120),(R (R (R Z1233 u87 87) u96 96) u120 120)⟩,⟨(R Z2241 u123 123),Z6354,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3495,(R Z7400 u16 16),Z3495,Z3495⟩⟩,⟨⟨Z440,(R (R Z4864 u78 78) u120 120),Z440,Z440⟩,⟨(R u32 (R u30 Z1511 30) 32),(R Z5522 u102 102),(R u32 (R u30 Z1511 30) 32),(R u32 (R u30 Z1511 30) 32)⟩,⟨Z2613,Z6702,Z2613,Z2613⟩,⟨Z3761,Z7569,Z3761,Z3761⟩⟩,⟨⟨(R u79 Z744 79),Z5109,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u4 Z1822 4),(R (R (R Z5689 u102 102) u112 112) u120 120),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2810 53),(R Z6935 u16 16),(R u53 Z2810 53),(R u53 Z2810 53)⟩,⟨(R Z4032 u78 78),Z7784,(R Z4032 u78 78),(R Z4032 u78 78)⟩⟩,⟨⟨(R u4 Z989 4),(R (R Z5227 u87 87) u109 109),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2044,Z5855,Z2044,Z2044⟩,⟨Z3198,(R Z7159 u46 46),Z3198,Z3198⟩,Z4398⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28383 ok28383)
