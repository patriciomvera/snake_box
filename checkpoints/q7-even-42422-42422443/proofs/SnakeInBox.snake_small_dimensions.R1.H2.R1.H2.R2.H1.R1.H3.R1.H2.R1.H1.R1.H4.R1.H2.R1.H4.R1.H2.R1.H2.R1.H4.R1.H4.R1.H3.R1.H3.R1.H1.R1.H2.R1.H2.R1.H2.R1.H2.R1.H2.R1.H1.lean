import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s32001 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539315) (lf 90117) (lf 90117)) (node (lf 1450153) (lf 16912449590) (lf 1450153) (lf 1450153)) (node (lf 14564335817) (lf 9371972912422530613306) (lf 14564335817) (lf 14564335817)) (node (lf 1859787) (lf 96766955749396) (lf 1859787) (lf 1859787))) (node (node (lf 1384593) (lf 16912523388) (lf 1384593) (lf 1384593)) (node (lf 8781505959233624260750) (lf 810742494550982700) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1712209) (lf 1022399588314824718) (lf 1712209) (lf 1712209)) (node (lf 16980582645) (lf 936833391197290522) (lf 16980582645) (lf 16980582645))) (node (node (lf 12013723795) (lf 117656670355510) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730988573316399126) (lf 7896044228741662457902) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1108004270018969750) (lf 12348842040) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3482023) (lf 104464745218086) (lf 3482023) (lf 3482023))) (node (node (lf 6375858203) (lf 1117018060839911524) (lf 6375858203) (lf 6375858203)) (node (lf 140200551866543) (lf 8486511179185817124916) (lf 140200551866543) (lf 140200551866543)) (node (lf 12986944728738600452128) (lf 81373390077966) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3547567) (lf 990906273539784784) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1335431) (lf 3539325) (lf 1335431) (lf 1335431)) (node (lf 1417261) (lf 125358016593996) (lf 1417261) (lf 1417261)) (node (lf 1679437) (lf 9371981929517390020684) (lf 1679437) (lf 1679437)) (node (lf 7449731119) (lf 5903651740395191353366) (lf 7449731119) (lf 7449731119))) (node (node (lf 13624369291) (lf 1026915281966759980) (lf 13624369291) (lf 13624369291)) (node (lf 11879686289) (lf 837764094328520748) (lf 11879686289) (lf 11879686289)) (node (lf 123709085556881) (lf 1022431474555158548) (lf 123709085556881) (lf 123709085556881)) (node (lf 7986798647) (lf 101165807632416) (lf 7986798647) (lf 7986798647))) (node (node (lf 5838921751) (lf 1008908577555300357) (lf 5838921751) (lf 5838921751)) (node (lf 94905178124558541550665754) (lf 9150512897748741242926) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 136904298930377) (lf 1022431477910601798) (lf 136904298930377) (lf 136904298930377)) (node (lf 3227925) (lf 114361021104176) (lf 3227925) (lf 3227925))) (node (node (lf 11208532131) (lf 95669054717996) (lf 11208532131) (lf 11208532131)) (node (lf 104465954111648) (lf 1008918473160097846) (lf 104465954111648) (lf 104465954111648)) (node (lf 1859779) (lf 87970459942926) (lf 1859779) (lf 1859779)) (lf 3211601))) (node (node (node (lf 1351813) (lf 12080021509) (lf 1351813) (lf 1351813)) (node (lf 846773498580123812) (lf 15435874388) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 121510062301381) (lf 9372062995410194464846) (lf 121510062301381) (lf 121510062301381)) (node (lf 974965) (lf 91269531746326) (lf 974965) (lf 974965))) (node (node (lf 927837190414786694) (lf 1008901982968873006) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 33538930286629) (lf 1035922479140995116) (lf 33538930286629) (lf 33538930286629)) (node (lf 51132995624981) (lf 1022420479841370138) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712114393) (lf 7010510435711887654948) (lf 16712114393) (lf 16712114393))) (node (node (lf 5972959257) (lf 113258758045774) (lf 5972959257) (lf 5972959257)) (node (lf 846779546229620890) (lf 9298194936729743179822) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 68725987057749) (lf 6124958620587021942796) (lf 68725987057749) (lf 68725987057749)) (node (lf 3375405) (lf 118759604551736) (lf 3375405) (lf 3375405))) (node (node (lf 125906229469349) (lf 102266258800686) (lf 125906229469349) (lf 125906229469349)) (node (lf 125907840311491) (lf 1135024762163740726) (lf 125907840311491) (lf 125907840311491)) (node (lf 13208400238163494748198) (lf 103363622961166) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3342681))) (node (node (node (lf 204817) (lf 688135) (lf 204817) (lf 204817)) (node (lf 105015240155303) (lf 136354743648356) (lf 105015240155303) (lf 105015240155303)) (node (lf 100949364644900102929465358) (lf 9298185957018279116896) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2023603) (lf 990874387702579222) (lf 2023603) (lf 2023603))) (node (node (lf 14026940559) (lf 98965106884660) (lf 14026940559) (lf 14026940559)) (node (lf 6936804533563976614036) (lf 7527082325669036064814) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 52232641470535) (lf 1022425978204897318) (lf 52232641470535) (lf 52232641470535)) (node (lf 16980541628) (lf 104464611000356) (lf 16980541628) (lf 16980541628))) (node (node (lf 102264984453258) (lf 138546787287047) (lf 102264984453258) (lf 102264984453258)) (node (lf 139100905971885) (lf 7896125296833490157620) (lf 139100905971885) (lf 139100905971885)) (node (lf 69825364418639) (lf 103363488743436) (lf 69825364418639) (lf 69825364418639)) (node (lf 3359031) (lf 891817186132803646) (lf 3359031) (lf 3359031))) (node (node (lf 1035923583015338118) (lf 117659824472116) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8486466154191170060422) (lf 7896134307331279798330) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16711983305) (lf 7010438369321756573716) (lf 16711983305) (lf 16711983305)) (lf 3424615)))) (node (node (node (node (lf 548871) (lf 3424633) (lf 548871) (lf 548871)) (node (lf 3959791659) (lf 12482936890) (lf 3959791659) (lf 3959791659)) (node (lf 5302231115) (lf 9298086866831360507980) (lf 5302231115) (lf 5302231115)) (node (lf 8389501029) (lf 101165002326036) (lf 8389501029) (lf 8389501029))) (node (node (lf 1646761) (lf 17046757502) (lf 1646761) (lf 1646761)) (node (lf 11215841098488869093392) (lf 810742496564248620) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12396644407632502259728) (lf 1022413881966198798) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16980549813) (lf 10335535130) (lf 16980549813) (lf 16980549813))) (node (node (lf 7748434236364146507923) (lf 126452763508790) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11511025036863824265240) (lf 9297996778346138517550) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 66526426882133) (lf 1022425979681292348) (lf 66526426882133) (lf 66526426882133)) (node (lf 3211529) (lf 6936804530807277813808) (lf 3211529) (lf 3211529))) (node (node (lf 6375858191) (lf 1144039658604183652) (lf 6375858191) (lf 6375858191)) (node (lf 12819341473) (lf 9371981916323250487348) (lf 12819341473) (lf 12819341473)) (node (lf 123709890896033) (lf 6936651389728249266190) (lf 123709890896033) (lf 123709890896033)) (node (lf 3293509) (lf 14496284760) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1597579) (lf 3441023) (lf 1597579) (lf 1597579)) (node (lf 33538393350157) (lf 139651667968076) (lf 33538393350157) (lf 33538393350157)) (node (lf 51132458688525) (lf 1135020364117213262) (lf 51132458688525) (lf 51132458688525)) (node (lf 1958063) (lf 84672461881366) (lf 1958063) (lf 1958063))) (node (node (lf 112711552868493) (lf 1135001672419213317) (lf 112711552868493) (lf 112711552868493)) (node (lf 3691421747) (lf 9297996777246626889772) (lf 3691421747) (lf 3691421747)) (node (lf 8265082710607389065360) (lf 1022407285433204758) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16712130775) (lf 855771896439357472) (lf 16712130775) (lf 16712130775))) (node (node (lf 963853893275631750) (lf 1116994971095728186) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 105016045559987) (lf 1035923578652622894) (lf 105016045559987) (lf 105016045559987)) (node (lf 1117015867454570648) (lf 1022435876628267088) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 3162391) (lf 11811930160) (lf 3162391) (lf 3162391))) (node (node (lf 12013854883) (lf 112161729380396) (lf 12013854883) (lf 12013854883)) (node (lf 13356277955) (lf 963883575726948406) (lf 13356277955) (lf 13356277955)) (node (lf 13134604257418382426148) (lf 7010501416418004992014) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3375445))) (node (node (node (lf 319495) (lf 1089590) (lf 319495) (lf 319495)) (node (lf 846773498580074636) (lf 123159664394326) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 990906280989769924) (lf 1035951066443415636) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 974931) (lf 101165136543766) (lf 974931) (lf 974931))) (node (node (lf 2214731791) (lf 1035923580733145134) (lf 2214731791) (lf 2214731791)) (node (lf 93091568025198314593337380) (lf 8265105209906579554348) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 48933972254741) (lf 1022420480244023328) (lf 48933972254741) (lf 48933972254741)) (node (lf 1024123) (lf 96768029491236) (lf 1024123) (lf 1024123))) (node (node (lf 12416393367) (lf 117656804573268) (lf 12416393367) (lf 12416393367)) (node (lf 68723570860085) (lf 98961684086836) (lf 68723570860085) (lf 68723570860085)) (node (lf 1567320846489067604) (lf 6124994649384040972300) (lf 1567320846489067604) (lf 1567320846489067604)) (node (lf 3408175) (lf 107764756545596) (lf 3408175) (lf 3408175))) (node (node (lf 8412526037914533249156) (lf 117659421818926) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1026932878448541828) (lf 1035953265466703926) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16577781927) (lf 855762000834707470) (lf 16577781927) (lf 16577781927)) (lf 3375457))) (node (node (node (lf 598057) (lf 15033171975) (lf 598057) (lf 598057)) (node (lf 131404458762415) (lf 138553901154406) (lf 131404458762415) (lf 131404458762415)) (node (lf 114912858300559) (lf 9372081019704308629600) (lf 114912858300559) (lf 114912858300559)) (node (lf 1108019663920054450) (lf 7010483408616565243930) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 11879587985) (lf 1116991672560844852) (lf 11879587985) (lf 11879587985)) (node (lf 9002857884217955877012) (lf 837765192095285294) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103367511432038389123694614) (lf 1022418282294476848) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 14093884496544902529118) (lf 11006623780) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 6375612443) (lf 1026938369496236037) (lf 6375612443) (lf 6375612443)) (node (lf 4228341815) (lf 8265069185507607035956) (lf 4228341815) (lf 4228341815)) (node (lf 1843297) (lf 108861046964236) (lf 1843297) (lf 1843297)) (node (lf 3522871) (lf 972881979425620030) (lf 3522871) (lf 3522871))) (node (node (lf 3825541159) (lf 136351522422836) (lf 3825541159) (lf 3825541159)) (node (lf 5436416071) (lf 9371873833230728282170) (lf 5436416071) (lf 5436416071)) (node (lf 909421) (lf 6125039689778361270292) (lf 909421) (lf 909421)) (lf 3359083)))) (node (node (node (node (lf 548883) (lf 3187075) (lf 548883) (lf 548883)) (node (lf 12550774955) (lf 126456320278586) (lf 12550774955) (lf 12550774955)) (node (lf 13758980291) (lf 1135019264605585484) (lf 13758980291) (lf 13758980291)) (node (lf 8389500973) (lf 7969849205141493235732) (lf 8389500973) (lf 8389500973))) (node (node (lf 9597722763) (lf 94566925910060) (lf 9597722763) (lf 9597722763)) (node (lf 11879702701) (lf 8486313016404165951532) (lf 11879702701) (lf 11879702701)) (node (lf 123709085573321) (lf 972855591482097678) (lf 123709085573321) (lf 123709085573321)) (node (lf 8523817079) (lf 91270202834976) (lf 8523817079) (lf 8523817079))) (node (node (lf 83418980840614172431630340) (lf 139646432886789) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12416622745) (lf 8265060175009817395246) (lf 12416622745) (lf 12416622745)) (node (lf 103971162662587912732344344) (lf 15235252284) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3326217) (lf 7231979457584931782704) (lf 3326217) (lf 3326217))) (node (node (lf 10551960982613441822734) (lf 1144040758115811430) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 12685090993) (lf 102260219002934) (lf 12685090993) (lf 12685090993)) (node (lf 123709823844512) (lf 5903651735997144842254) (lf 123709823844512) (lf 123709823844512)) (lf 3375437))) (node (node (node (lf 7158066364012550996100) (lf 8925921287) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90673421238059478307651620) (lf 125358150811726) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 51132458639373) (lf 9150548944137946316878) (lf 51132458639373) (lf 51132458639373)) (node (lf 17114718415) (lf 720658410059857942) (lf 17114718415) (lf 17114718415))) (node (node (lf 918828891447050372) (lf 95666437537838) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12148170915) (lf 8486421102795223040044) (lf 12148170915) (lf 12148170915)) (node (lf 14430134467) (lf 855766399216762902) (lf 14430134467) (lf 14430134467)) (node (lf 1144050661371723990) (lf 936836689732173856) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 1253401) (lf 1144016568860000314) (lf 1253401) (lf 1253401)) (node (lf 103916399648923) (lf 8412679163596036030510) (lf 103916399648923) (lf 103916399648923)) (node (lf 14832722075) (lf 118755510960216) (lf 14832722075) (lf 14832722075)) (node (lf 3211553) (lf 103366441533496) (lf 3211553) (lf 3211553))) (node (node (lf 55528894341157) (lf 123156845821996) (lf 55528894341157) (lf 55528894341157)) (node (lf 14161600707) (lf 1144027563506122806) (lf 14161600707) (lf 14161600707)) (node (lf 16443547845) (lf 6936723447322287325198) (lf 16443547845) (lf 16443547845)) (lf 3408215))) (node (node (node (lf 1368199) (lf 12483338298) (lf 1368199) (lf 1368199)) (node (lf 26941189316623) (lf 138552827412566) (lf 26941189316623) (lf 26941189316623)) (node (lf 990906280989720716) (lf 1135033558256894036) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 679987) (lf 7969849206241004863510) (lf 679987) (lf 679987))) (node (node (lf 3288473613) (lf 1144009971924451374) (lf 3288473613) (lf 3288473613)) (node (lf 103916265447603) (lf 8486511174787770613804) (lf 103916265447603) (lf 103916265447603)) (node (lf 102762974726248130400632852) (lf 1022408385884373028) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 14020088513050675347548) (lf 7969822192339821985828) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 14563877013) (lf 125353251864660) (lf 14563877013) (lf 14563877013)) (node (lf 12685107381) (lf 1144013269854765108) (lf 12685107381) (lf 12685107381)) (node (lf 139103322218701) (lf 87970325725196) (lf 139103322218701) (lf 139103322218701)) (node (lf 3211569) (lf 118759872987196) (lf 3211569) (lf 3211569))) (node (node (lf 56628003282983) (lf 136351119769646) (lf 56628003282983) (lf 56628003282983)) (node (lf 98530627489893313900199942) (lf 1144050653250650166) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16711999717) (lf 108861181181966) (lf 16711999717) (lf 16711999717)) (lf 3375461))) (node (node (node (lf 1253511) (lf 15435874309) (lf 1253511) (lf 1253511)) (node (lf 105015105872015) (lf 139654889193596) (lf 105015105872015) (lf 105015105872015)) (node (lf 113813078204559) (lf 9372081023002843512934) (lf 113813078204559) (lf 113813078204559)) (node (lf 8121131093) (lf 90170288537626) (lf 8121131093) (lf 8121131093))) (node (node (lf 1204243) (lf 1144013270325116980) (lf 1204243) (lf 1204243)) (node (lf 34638441930775) (lf 963865983540707374) (lf 34638441930775) (lf 34638441930775)) (node (lf 119311441649815) (lf 1022431476434206768) (lf 119311441649815) (lf 119311441649815)) (node (lf 115457101795695841518534718) (lf 6936804525309719674918) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 4228128783) (lf 1026943869403299936) (lf 4228128783) (lf 4228128783)) (node (lf 8523341883) (lf 1026919677798547508) (lf 8523341883) (lf 8523341883)) (node (lf 53332690018337) (lf 990868890144440332) (lf 53332690018337) (lf 53332690018337)) (node (lf 3309881) (lf 936856480941473860) (lf 3309881) (lf 3309881))) (node (node (lf 11342766245) (lf 13690830902) (lf 11342766245) (lf 11342766245)) (node (lf 5973352521) (lf 8265105217603160948794) (lf 5973352521) (lf 5973352521)) (node (lf 909411) (lf 7010501419716539875348) (lf 909411) (lf 909411)) (lf 3539307)))) (node (node (node (node (lf 1335429) (lf 3416479) (lf 1335429) (lf 1335429)) (node (lf 11745452171) (lf 113263388508236) (lf 11745452171) (lf 11745452171)) (node (lf 1695947) (lf 9371909871923351961676) (lf 1695947) (lf 1695947)) (node (lf 7449927759) (lf 972858889681436692) (lf 7449927759) (lf 7449927759))) (node (node (lf 10403045515) (lf 927836086473162759) (lf 10403045515) (lf 10403045515)) (node (lf 11879702673) (lf 94563637575724) (lf 11879702673) (lf 11879702673)) (node (lf 14027448465) (lf 1022407285298987028) (lf 14027448465) (lf 14027448465)) (node (lf 8523800679) (lf 96767761055776) (lf 8523800679) (lf 8523800679))) (node (node (lf 810731505810817156) (lf 918836587491065914) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 16711622809) (lf 927837186387722286) (lf 16711622809) (lf 16711622809)) (node (lf 136904298930391) (lf 12751495230) (lf 136904298930391) (lf 136904298930391)) (node (lf 3293453) (lf 8117459201921619902512) (lf 3293453) (lf 3293453))) (node (node (lf 15100813457) (lf 1135043454465704056) (lf 15100813457) (lf 15100813457)) (node (lf 855787295642878112) (lf 1116994970222805046) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 827491) (lf 6051252710184853962766) (lf 827491) (lf 827491)) (lf 3440975))) (node (node (node (lf 303109) (lf 11543814188) (lf 303109) (lf 303109)) (node (lf 103915460059277) (lf 139651802185806) (lf 103915460059277) (lf 103915460059277)) (node (lf 100344827939109294114897932) (lf 9298167932724164952142) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1958065) (lf 6936714444521079078934) (lf 1958065) (lf 1958065))) (node (node (lf 113811198697611) (lf 918829990421299246) (lf 113811198697611) (lf 113811198697611)) (node (lf 837768498751226002) (lf 8265069181109560524844) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 51133264076883) (lf 1022435872735952918) (lf 51133264076883) (lf 51133264076883)) (node (lf 13872496543863466033208) (lf 990879885260718112) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 5972893719) (lf 1135019264605519877) (lf 5972893719) (lf 5972893719)) (node (lf 102816351084699) (lf 9298167915131978907694) (lf 102816351084699) (lf 102816351084699)) (node (lf 120960373571738) (lf 15235514460) (lf 120960373571738) (lf 120960373571738)) (node (lf 3227941) (lf 8117459206319666413624) (lf 3227941) (lf 3227941))) (node (node (lf 99517413499043) (lf 138550008840236) (lf 99517413499043) (lf 99517413499043)) (node (lf 55531042086981) (lf 1008923970718318646) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892455) (lf 96766553096206) (lf 1892455) (lf 1892455)) (lf 3539287))) (node (node (node (lf 598023) (lf 13691314252) (lf 598023) (lf 598023)) (node (lf 91277957943850287122169870) (lf 136354475212896) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 52232238784527) (lf 9371954913417183887446) (lf 52232238784527) (lf 52232238784527)) (node (lf 2007251) (lf 891795195900248086) (lf 2007251) (lf 2007251))) (node (node (lf 5436219409) (lf 918833289090400308) (lf 5436219409) (lf 5436219409)) (node (lf 101716973625493) (lf 8486529189186280128556) (lf 101716973625493) (lf 101716973625493)) (node (lf 1761367) (lf 1022431475628900388) (lf 1761367) (lf 1761367)) (node (lf 114852565098911132447113276) (lf 103365099356196) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 7969822190145161576596) (lf 136347495596037) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 139100906021045) (lf 8264979113515059462196) (lf 139100906021045) (lf 139100906021045)) (node (lf 6510338135) (lf 7010510422517748121612) (lf 6510338135) (lf 6510338135)) (node (lf 3375413) (lf 7969876249829001691198) (lf 3375413) (lf 3375413))) (node (node (lf 783718705347707014) (lf 102266661453876) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 127008023044291) (lf 8412634134196832010298) (lf 127008023044291) (lf 127008023044291)) (node (lf 16711999689) (lf 120955809267726) (lf 16711999689) (lf 16711999689)) (lf 3506533))) (node (node (node (lf 1253509) (lf 16643981317) (lf 1253509) (lf 1253509)) (node (lf 8781505959783715651750) (lf 783720898799976492) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8781587041621250719886) (lf 1022420478901846028) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8389566517) (lf 846761398649716762) (lf 8389566517) (lf 8389566517))) (node (node (lf 10403094675) (lf 112159112134710) (lf 10403094675) (lf 10403094675)) (node (lf 30239992635415) (lf 1116988373153005614) (lf 30239992635415) (lf 30239992635415)) (node (lf 1108004270019068102) (lf 1022420481854636088) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 17114710206) (lf 7231970444888118886438) (lf 17114710206) (lf 17114710206))) (node (node (lf 4228079639) (lf 1135030260326170720) (lf 4228079639) (lf 4228079639)) (node (lf 8523341871) (lf 1144013269855010868) (lf 8523341871) (lf 8523341871)) (node (lf 53332555735073) (lf 6051198666989325418510) (lf 53332555735073) (lf 53332555735073)) (node (lf 3473723) (lf 120959433146436) (lf 3473723) (lf 3473723))) (node (node (lf 11879653541) (lf 15033172022) (lf 11879653541) (lf 11879653541)) (node (lf 1646791) (lf 9150593969139103825978) (lf 1646791) (lf 1646791)) (node (lf 109412288176133264657432618) (lf 6936723450620822208532) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3391859))))) (node (node (node (node (node (lf 90119) (lf 3252619) (lf 90119) (lf 90119)) (node (lf 1515689) (lf 17046683702) (lf 1515689) (lf 1515689)) (node (lf 1712329) (lf 9372080998813587701818) (lf 1712329) (lf 1712329)) (node (lf 1859755) (lf 6936804515414115024916) (lf 1859755) (lf 1859755))) (node (node (lf 1646737) (lf 16912539772) (lf 1646737) (lf 1646737)) (node (lf 1450033) (lf 6862999537914772619308) (lf 1450033) (lf 1450033)) (node (lf 53331750412365) (lf 1022401787338113038) (lf 53331750412365) (lf 53331750412365)) (node (lf 16712114405) (lf 972862188216320026) (lf 16712114405) (lf 16712114405))) (node (node (lf 14161207443) (lf 123154228576310) (lf 14161207443) (lf 14161207443)) (node (lf 1515577) (lf 8264979110216524578862) (lf 1515577) (lf 1515577)) (node (lf 1108003719927611542) (lf 15235219512) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3514795) (lf 114360350015526) (lf 3514795) (lf 3514795))) (node (node (lf 4228046863) (lf 1135032458745249797) (lf 4228046863) (lf 4228046863)) (node (lf 139650796044462) (lf 9298167918430513791028) (lf 139650796044462) (lf 139650796044462)) (node (lf 12986944727638820388896) (lf 5903633721598635327502) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3195205) (lf 120960238452816) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1597575) (lf 3359103) (lf 1597575) (lf 1597575)) (node (lf 26941055131661) (lf 126457528238156) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535388921869) (lf 9372081008709192351820) (lf 44535388921869) (lf 44535388921869)) (node (lf 1958119) (lf 6125012669280108625942) (lf 1958119) (lf 1958119))) (node (node (lf 1155085) (lf 1035922481221517356) (lf 1155085) (lf 1155085)) (node (lf 1450153) (lf 7896044227642150830124) (lf 1450153) (lf 1450153)) (node (lf 14027432081) (lf 15234924564) (lf 14027432081) (lf 14027432081)) (node (lf 7986667575) (lf 846764697184600096) (lf 7986667575) (lf 7986667575))) (node (node (lf 84023517546404981246148614) (lf 1008908580038639674) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 94905178124558541550600218) (lf 9298086850338686091310) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 136904298930329) (lf 1022435875957178438) (lf 136904298930329) (lf 136904298930329)) (node (lf 3277077) (lf 972874282844225584) (lf 3277077) (lf 3277077))) (node (node (lf 11476967587) (lf 98967589650476) (lf 11476967587) (lf 11476967587)) (node (lf 103366442483872) (lf 1026932871938015286) (lf 103366442483872) (lf 103366442483872)) (node (lf 1859747) (lf 6125057700878335901710) (lf 1859747) (lf 1859747)) (lf 3244369))) (node (node (node (lf 1613957) (lf 12080685108) (lf 1613957) (lf 1613957)) (node (lf 792728653582860428) (lf 16643981396) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 114912724033677) (lf 1008923970718318676) (lf 114912724033677) (lf 114912724033677)) (node (lf 958547) (lf 96767089967126) (lf 958547) (lf 958547))) (node (node (lf 927837190347636870) (lf 1008901983103090734) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 33538930286613) (lf 1116987273641623596) (lf 33538930286613) (lf 33538930286613)) (node (lf 46734814781461) (lf 1022431474957811738) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712114361) (lf 91270471270436) (lf 16712114361) (lf 16712114361))) (node (node (lf 5973155865) (lf 1026933971449659397) (lf 5973155865) (lf 5973155865)) (node (lf 855786745484361882) (lf 9372062977818008420398) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 68725987057741) (lf 78074720927756) (lf 68725987057741) (lf 68725987057741)) (node (lf 3440941) (lf 120958627840056) (lf 3440941) (lf 3440941))) (node (node (lf 125906229502117) (lf 112161863598126) (lf 125906229502117) (lf 125906229502117)) (node (lf 918844288368394372) (lf 1144031961552699446) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 108203214782563297027211302) (lf 7231979438893234110478) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3293533))) (node (node (node (lf 335889) (lf 1106004) (lf 335889) (lf 335889)) (node (lf 97318524477583) (lf 138553766936676) (lf 97318524477583) (lf 97318524477583)) (node (lf 100949364644900102929432590) (lf 9371972933313251541088) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1859795) (lf 120956346138646) (lf 1859795) (lf 1859795))) (node (node (lf 10805715085) (lf 963869285229969460) (lf 10805715085) (lf 10805715085)) (node (lf 9002857885867424759972) (lf 7600869301964008489006) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 52232641372183) (lf 1022431475763118118) (lf 52232641372183) (lf 52232641372183)) (node (lf 16980345020) (lf 107763145932836) (lf 16980345020) (lf 16980345020))) (node (node (lf 2214813719) (lf 138547525812308) (lf 2214813719) (lf 2214813719)) (node (lf 1135011022429913260) (lf 8265060178308352278580) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 6376054863) (lf 855760901323079692) (lf 6376054863) (lf 6376054863)) (node (lf 3408183) (lf 108864402407486) (lf 3408183) (lf 3408183))) (node (node (lf 1384489) (lf 123157382692916) (lf 1384489) (lf 1384489)) (node (lf 8486466157489772093574) (lf 8265069188806141919290) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 2040009) (lf 7969669061156398088212) (lf 2040009) (lf 2040009)) (lf 3457383)))) (node (node (node (node (lf 155659) (lf 3449251) (lf 155659) (lf 155659)) (node (lf 3959808043) (lf 117660227125306) (lf 3959808043) (lf 3959808043)) (node (lf 5302214723) (lf 9371873843126332932172) (lf 5302214723) (lf 5302214723)) (node (lf 7315693645) (lf 7010609506107596963860) (lf 7315693645) (lf 7315693645))) (node (node (lf 7379454317793767374980) (lf 783720902088310828) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1369121227708629008) (lf 7896017206044386557996) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 12396644407632368042000) (lf 1022420479036063758) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 16443547829) (lf 6125057710773940551712) (lf 16443547829) (lf 16443547829))) (node (node (lf 1220629) (lf 136348368306230) (lf 1220629) (lf 1220629)) (node (lf 11511308765289750265880) (lf 9371783754641110941742) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 66526963769431) (lf 1022431477239513148) (lf 66526963769431) (lf 66526963769431)) (node (lf 3227913) (lf 7010591507102250238000) (lf 3227913) (lf 3227913))) (node (node (lf 10551960982613844508694) (lf 1144039658738401380) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 12819308721) (lf 9372080995515052818484) (lf 12819308721) (lf 12819308721)) (node (lf 123709622460577) (lf 7231799294908138962958) (lf 123709622460577) (lf 123709622460577)) (node (lf 3342661) (lf 14764720220) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1335443) (lf 3473791) (lf 1335443) (lf 1335443)) (node (lf 59927477755949) (lf 13825114190) (lf 59927477755949) (lf 59927477755949)) (node (lf 51132727140421) (lf 1144027563506171982) (lf 51132727140421) (lf 51132727140421)) (node (lf 17114718439) (lf 6789122477532624715798) (lf 17114718439) (lf 17114718439))) (node (node (lf 774698310208405636) (lf 1135001673023848492) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3959857203) (lf 9371783753541599313964) (lf 3959857203) (lf 3959857203)) (node (lf 1728595) (lf 1022408384944848918) (lf 1728595) (lf 1728595)) (node (lf 17114783975) (lf 104464342564896) (lf 17114783975) (lf 17114783975))) (node (node (lf 963853893275631750) (lf 1135009369000722437) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 105016045559979) (lf 1135002771931168814) (lf 105016045559979) (lf 105016045559979)) (node (lf 1117012018962432152) (lf 124808529166416) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 3227927) (lf 7010609525898806263864) (lf 3227927) (lf 3227927))) (node (node (lf 8338730055520019054755) (lf 113261241024556) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13624713411) (lf 1008919572671742006) (lf 13624713411) (lf 13624713411)) (node (lf 13134568224772871192612) (lf 7231862345302922264590) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3424597))) (node (node (node (lf 581639) (lf 442375) (lf 581639) (lf 581639)) (node (lf 1433647) (lf 125358687682646) (lf 1433647) (lf 1433647)) (node (lf 936861435992506508) (lf 1135030259721961556) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 974899) (lf 7010609507207108591638) (lf 974899) (lf 974899))) (node (node (lf 3288473615) (lf 1116988374025961518) (lf 3288473615) (lf 3288473615)) (node (lf 93091568025198314593337364) (lf 9150548925446248644652) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 51132995510293) (lf 1022431475360464928) (lf 51132995510293) (lf 51132995510293)) (node (lf 1040507) (lf 6936804524210208047140) (lf 1040507) (lf 1040507))) (node (node (lf 14563877015) (lf 123154228576340) (lf 14563877015) (lf 14563877015)) (node (lf 68723570860077) (lf 963869282075590708) (lf 68723570860077) (lf 68723570860077)) (node (lf 15101305037) (lf 82472767504396) (lf 15101305037) (lf 15101305037)) (node (lf 3440943) (lf 108864268189756) (lf 3440943) (lf 3440943))) (node (node (lf 8412526040113556504708) (lf 123156980039726) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1026932878649892996) (lf 1144039658134208566) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 15503777959) (lf 104463134605326) (lf 15503777959) (lf 15503777959)) (lf 3408225))) (node (node (node (lf 79791760605869320014184452) (lf 15033491552) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 131403519221903) (lf 139653412798566) (lf 131403519221903) (lf 131403519221903)) (node (lf 131405666967751) (lf 9298194966416557129828) (lf 131405666967751) (lf 131405666967751)) (node (lf 2007157) (lf 8117288053041151606810) (lf 2007157) (lf 2007157))) (node (node (lf 14027071633) (lf 1135006070465789957) (lf 14027071633) (lf 14027071633)) (node (lf 9002857885867424645268) (lf 918829986595913774) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311441748167) (lf 1022420481317765168) (lf 119311441748167) (lf 119311441748167)) (node (lf 14093884496544902529086) (lf 7010555472807673069606) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 2214780943) (lf 1035945570965700694) (lf 2214780943) (lf 2214780943)) (node (lf 69823216705591) (lf 9371873829932193398836) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332690051161) (lf 936825694615896076) (lf 53332690051161) (lf 53332690051161)) (node (lf 3211577) (lf 118760007204926) (lf 3211577) (lf 3211577))) (node (node (lf 3288670245) (lf 138550545711156) (lf 3288670245) (lf 3288670245)) (node (lf 5973286983) (lf 1008908577555513402) (lf 5973286983) (lf 5973286983)) (node (lf 893027) (lf 720657310548230164) (lf 893027) (lf 893027)) (lf 3391851)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3219847) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11611234443) (lf 136351925076026) (lf 11611234443) (lf 11611234443)) (node (lf 1679563) (lf 1144026463994544204) (lf 1679563) (lf 1679563)) (node (lf 7315497005) (lf 855765299369590804) (lf 7315497005) (lf 7315497005))) (node (node (lf 10403029131) (lf 837764097616855084) (lf 10403029131) (lf 10403029131)) (node (lf 11879702697) (lf 9150395803058917769260) (lf 11879702697) (lf 11879702697)) (node (lf 14027448521) (lf 1022438071222370318) (lf 14027448521) (lf 14027448521)) (node (lf 8121147495) (lf 7674638256163890004000) (lf 8121147495) (lf 8121147495))) (node (node (lf 10182981059645284720644) (lf 139646903238710) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 16711622837) (lf 8412634127599762243630) (lf 16711622837) (lf 16711622837)) (node (lf 103972048137830297584074776) (lf 12617474108) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3195149) (lf 855780692532379696) (lf 3195149) (lf 3195149))) (node (node (lf 1318945) (lf 1144040757645852679) (lf 1318945) (lf 1318945)) (node (lf 12685090977) (lf 963872580610506806) (lf 12685090977) (lf 12685090977)) (node (lf 123709823778976) (lf 7010456380421731205134) (lf 123709823778976) (lf 123709823778976)) (lf 3457357))) (node (node (node (lf 1089541) (lf 9060384773) (lf 1089541) (lf 1089541)) (node (lf 90673421238057828838834188) (lf 126457662455886) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 100344827939109294114947140) (lf 9298122896727891165262) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 17114718383) (lf 87970996813846) (lf 17114718383) (lf 17114718383))) (node (node (lf 918828891648401540) (lf 837765192095219717) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12148170899) (lf 9298077842039919706156) (lf 12148170899) (lf 12148170899)) (node (lf 14430134419) (lf 1022425977131155478) (lf 14430134419) (lf 14430134419)) (node (lf 2039929) (lf 114359947362336) (lf 2039929) (lf 2039929))) (node (node (lf 1677910037) (lf 112159112200268) (lf 1677910037) (lf 1677910037)) (node (lf 103916399583387) (lf 8412724199592309817390) (lf 103916399583387) (lf 103916399583387)) (node (lf 14765670602) (lf 14496325720) (lf 14765670602) (lf 14765670602)) (node (lf 3244321) (lf 7674701319752812838968) (lf 3244321) (lf 3244321))) (node (node (lf 88253503491431971867082756) (lf 125355869110316) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8338874188302428700867) (lf 123151745450038) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16443547813) (lf 747675609777618958) (lf 16443547813) (lf 16443547813)) (lf 3424599))) (node (node (node (lf 1630343) (lf 12483354682) (lf 1630343) (lf 1630343)) (node (lf 34637904994319) (lf 139652339056726) (lf 34637904994319) (lf 34637904994319)) (node (lf 1695823) (lf 8412724221582542372950) (lf 1695823) (lf 1695823)) (node (lf 111830139851395718072385586) (lf 8117423158830949711894) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5435957261) (lf 98964972421172) (lf 5435957261) (lf 5435957261)) (node (lf 101716973740197) (lf 9150593961442522431532) (lf 101716973740197) (lf 101716973740197)) (node (lf 102762974708232082422267924) (lf 1022418281489170468) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 14020088513050675347516) (lf 101166076067876) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 12416458905) (lf 125353386082388) (lf 12416458905) (lf 12416458905)) (node (lf 12685107373) (lf 7600896326860307644468) (lf 12685107373) (lf 12685107373)) (node (lf 138553499295948) (lf 6125057699778824273932) (lf 138553499295948) (lf 138553499295948)) (node (lf 3244337) (lf 990895278423507004) (lf 3244337) (lf 3244337))) (node (node (lf 30239724199971) (lf 138550143057966) (lf 30239724199971) (lf 30239724199971)) (node (lf 118210990497987) (lf 1144052852273938486) (lf 118210990497987) (lf 118210990497987)) (node (lf 2040039) (lf 114358739402766) (lf 2040039) (lf 2040039)) (lf 3391845))) (node (node (node (lf 1384583) (lf 15436128358) (lf 1384583) (lf 1384583)) (node (lf 131403384938639) (lf 6641611587432091074604) (lf 131403384938639) (lf 131403384938639)) (node (lf 131405532684431) (lf 1022405085738827788) (lf 131405532684431) (lf 131405532684431)) (node (lf 8121131061) (lf 96767358402586) (lf 8121131061) (lf 8121131061))) (node (node (lf 1543675923) (lf 1144013269854748679) (lf 1543675923) (lf 1543675923)) (node (lf 31339772698647) (lf 1008901980485500974) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804250415255) (lf 1022435874480783408) (lf 135804250415255) (lf 135804250415255)) (node (lf 17114775790) (lf 7010591501604692099110) (lf 17114775790) (lf 17114775790))) (node (node (lf 6375612431) (lf 1035951068523839584) (lf 6375612431) (lf 6375612431)) (node (lf 4228309039) (lf 1035926877187506228) (lf 4228309039) (lf 4228309039)) (node (lf 53332689952801) (lf 9396011020) (lf 53332689952801) (lf 53332689952801)) (node (lf 3359035) (lf 114362363281476) (lf 3359035) (lf 3359035))) (node (node (lf 11879653543) (lf 13825065014) (lf 11879653543) (lf 11879653543)) (node (lf 13490512069) (lf 8412679170193105797178) (lf 13490512069) (lf 13490512069)) (node (lf 909355) (lf 7969732111551181389844) (lf 909355) (lf 909355)) (lf 3285391)))) (node (node (node (node (lf 1597573) (lf 3441021) (lf 1597573) (lf 1597573)) (node (lf 12550758563) (lf 13690896460) (lf 12550758563) (lf 12550758563)) (node (lf 13893197963) (lf 8412724216084984234060) (lf 13893197963) (lf 13893197963)) (node (lf 7449927727) (lf 118757188632596) (lf 7449927727) (lf 7449927727))) (node (node (lf 11476787339) (lf 94566926155820) (lf 11476787339) (lf 11476787339)) (node (lf 11879686313) (lf 1135001672419295276) (lf 11879686313) (lf 11879686313)) (node (lf 123709085556937) (lf 1022413882368851988) (lf 123709085556937) (lf 123709085556937)) (node (lf 8523800663) (lf 7674674284960909033504) (lf 8523800663) (lf 8523800663))) (node (node (lf 98966046916740) (lf 927843783054671877) (lf 98966046916740) (lf 98966046916740)) (node (lf 1116994424494424216) (lf 7896134300734210031662) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 123709622509721) (lf 15235268670) (lf 123709622509721) (lf 123709622509721)) (node (lf 3326221) (lf 108863462883376) (lf 3326221) (lf 3326221))) (node (node (lf 123156108083344) (lf 1144050653720461432) (lf 123156108083344) (lf 123156108083344)) (node (lf 104466222612656) (lf 1135009369000722486) (lf 104466222612656) (lf 104466222612656)) (node (lf 843875) (lf 7010483402019495477262) (lf 843875) (lf 843875)) (lf 3457359))) (node (node (node (lf 565253) (lf 11543830572) (lf 565253) (lf 565253)) (node (lf 103915728511141) (lf 14362001492) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912724082885) (lf 9371954909019137376334) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040730801) (lf 90170020102166) (lf 16040730801) (lf 16040730801))) (node (node (lf 783705509597364358) (lf 927837189676056622) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1482805) (lf 8412643133699505373228) (lf 1482805) (lf 1482805)) (node (lf 48933972369477) (lf 972859991139221526) (lf 48933972369477) (lf 48933972369477)) (node (lf 13872496543863466033208) (lf 120957017227296) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 3825410069) (lf 1135019265209892940) (lf 3825410069) (lf 3825410069)) (node (lf 855787295844221098) (lf 9371954891426951331886) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 14094516378) (lf 811102) (lf 14094516378) (lf 14094516378)) (node (lf 3260709) (lf 7969930289725995352120) (lf 3260709) (lf 3260709))) (node (node (lf 125905692565667) (lf 139649520484396) (lf 125905692565667) (lf 125905692565667)) (node (lf 97926090784102505085681668) (lf 1026938369496236086) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 13208400242012121219142) (lf 7010591488410552565774) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3211609))) (node (node (node (lf 139269) (lf 13825531982) (lf 139269) (lf 139269)) (node (lf 91277957943849737030778894) (lf 138553498501216) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 43435743043599) (lf 8486529212276024311894) (lf 43435743043599) (lf 43435743043599)) (node (lf 2007219) (lf 114359276273686) (lf 2007219) (lf 2007219))) (node (node (lf 9731956877) (lf 927840488210939956) (lf 9731956877) (lf 9731956877)) (node (lf 134702591025317) (lf 9371981911925203976236) (lf 134702591025317) (lf 134702591025317)) (node (lf 52232775721031) (lf 15235055652) (lf 52232775721031) (lf 52232775721031)) (node (lf 14020088509751603462204) (lf 7231979450987862016036) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 1269787) (lf 136348368306260) (lf 1269787) (lf 1269787)) (node (lf 12685058221) (lf 9297996781644673400884) (lf 12685058221) (lf 12685058221)) (node (lf 69825498701903) (lf 96766418878476) (lf 69825498701903) (lf 69825498701903)) (node (lf 3424565) (lf 882809986878046270) (lf 3424565) (lf 3424565))) (node (node (lf 8486285992611741450374) (lf 112162266251316) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 127008023109831) (lf 9298077849736501100602) (lf 127008023109831) (lf 127008023109831)) (node (lf 2040037) (lf 9530228750) (lf 2040037) (lf 2040037)) (lf 3539301))) (node (node (node (lf 1384581) (lf 16644087928) (lf 1384581) (lf 1384581)) (node (lf 8781442908838841073806) (lf 7895990184446622285868) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1071971074416656526) (lf 1022425976460066828) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 7852564565) (lf 103364428267546) (lf 7852564565) (lf 7852564565))) (node (node (lf 12013707411) (lf 113258623778870) (lf 12013707411) (lf 12013707411)) (node (lf 34638307581975) (lf 1144009971319881774) (lf 34638307581975) (lf 34638307581975)) (node (lf 972895731106496662) (lf 882806688678707256) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 140204243271870) (lf 103365233573926) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 6375563287) (lf 1135030259721961479) (lf 6375563287) (lf 6375563287)) (node (lf 12819325103) (lf 8265105214304626065460) (lf 12819325103) (lf 12819325103)) (node (lf 53332287299617) (lf 6124985643284297842702) (lf 53332287299617) (lf 53332287299617)) (node (lf 3522875) (lf 13154107460) (lf 3522875) (lf 3522875))) (node (node (lf 12416524453) (lf 15301640246) (lf 12416524453) (lf 12416524453)) (node (lf 14027399365) (lf 9298167921729048674362) (lf 14027399365) (lf 14027399365)) (node (lf 1958115) (lf 7010510426915794632724) (lf 1958115) (lf 1958115)) (lf 3424627))))) (node (node (node (node (node (lf 155655) (lf 3375481) (lf 155655) (lf 155655)) (node (lf 1400875) (lf 112162668904506) (lf 1400875) (lf 1400875)) (node (lf 1777865) (lf 7896134317226884448332) (lf 1777865) (lf 1777865)) (node (lf 1663147) (lf 7010591491709087449108) (lf 1663147) (lf 1663147))) (node (node (lf 1384601) (lf 17046741118) (lf 1384601) (lf 1384601)) (node (lf 26941189365777) (lf 7527082324569524437036) (lf 26941189365777) (lf 26941189365777)) (node (lf 53331750412361) (lf 1022405085873045518) (lf 53331750412361) (lf 53331750412361)) (node (lf 16712114357) (lf 118757591285786) (lf 16712114357) (lf 16712114357))) (node (node (lf 12013756563) (lf 125351036895237) (lf 12013756563) (lf 12013756563)) (node (lf 66524279136309) (lf 8412553062806469427246) (lf 66524279136309) (lf 66524279136309)) (node (lf 1777753) (lf 1022421581634715708) (lf 1777753) (lf 1777753)) (node (lf 3547567) (lf 118758396592166) (lf 3547567) (lf 3547567))) (node (node (lf 6375530511) (lf 1135032459349426276) (lf 6375530511) (lf 6375530511)) (node (lf 12819341497) (lf 9371954894725486215220) (lf 12819341497) (lf 12819341497)) (node (lf 123709890961617) (lf 6051207674188580175886) (lf 123709890961617) (lf 123709890961617)) (node (lf 3227973) (lf 13959413840) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1204363) (lf 3383707) (lf 1204363) (lf 1204363)) (node (lf 33538393350181) (lf 136353133035596) (lf 33538393350181) (lf 33538393350181)) (node (lf 51132458688581) (lf 963883575726997582) (lf 51132458688581) (lf 51132458688581)) (node (lf 2089199) (lf 6789095455934860443670) (lf 2089199) (lf 2089199))) (node (node (lf 9887652990688889487364) (lf 1035922479140667399) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1450129) (lf 8264979109117012951084) (lf 1450129) (lf 1450129)) (node (lf 15101206729) (lf 1022401787874983958) (lf 15101206729) (lf 15101206729)) (node (lf 17114800375) (lf 103364830920736) (lf 17114800375) (lf 17114800375))) (node (node (lf 118207768879251) (lf 1026922978548154426) (lf 118207768879251) (lf 118207768879251)) (node (lf 94905178115550791936065562) (lf 963865983540953134) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1117015867454570696) (lf 124807858077766) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3293461) (lf 118759067680816) (lf 3293461) (lf 3293461))) (node (node (lf 12013838499) (lf 11543167020) (lf 12013838499) (lf 12013838499)) (node (lf 4765294659) (lf 1135019264605519926) (lf 4765294659) (lf 4765294659)) (node (lf 1876069) (lf 6789140487533087719438) (lf 1876069) (lf 1876069)) (lf 3260753))) (node (node (node (lf 122887) (lf 12080021511) (lf 122887) (lf 122887)) (node (lf 846773498580123788) (lf 16912449620) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 121510062301325) (lf 1135024762163740756) (lf 121510062301325) (lf 121510062301325)) (node (lf 958515) (lf 7010591492808599076886) (lf 958515) (lf 958515))) (node (node (lf 1187857) (lf 1026916381478387758) (lf 1187857) (lf 1187857)) (node (lf 31339638464533) (lf 1135001672419541036) (lf 31339638464533) (lf 31339638464533)) (node (lf 51133264076869) (lf 15234973722) (lf 51133264076869) (lf 51133264076869)) (node (lf 16711884985) (lf 7010555471708161441828) (lf 16711884985) (lf 16711884985))) (node (node (lf 10268893333) (lf 1144027564110495822) (lf 10268893333) (lf 10268893333)) (node (lf 1548349) (lf 9372080992216517935150) (lf 1548349) (lf 1548349)) (node (lf 68725718556749) (lf 7231790286609372577804) (lf 68725718556749) (lf 68725718556749)) (node (lf 3457325) (lf 12348801080) (lf 3457325) (lf 3457325))) (node (node (lf 6641602578041397330052) (lf 113261375242286) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8412634141899923931268) (lf 1117015860944044086) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040911047) (lf 7305766415188206534670) (lf 16040911047) (lf 16040911047)) (lf 3342685))) (node (node (node (lf 598033) (lf 14362402902) (lf 598033) (lf 598033)) (node (lf 131403519221927) (lf 139653278580836) (lf 131403519221927) (lf 131403519221927)) (node (lf 100949364644899552838074382) (lf 9298194964217533874272) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1859763) (lf 10067099670) (lf 1859763) (lf 1859763))) (node (node (lf 11879456909) (lf 1026919680013271092) (lf 11879456909) (lf 11879456909)) (node (lf 9002857885867424759956) (lf 8264952088618760306734) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 103367511432038939215151174) (lf 1022435873809694758) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 139104597278908) (lf 114360215797796) (lf 139104597278908) (lf 139104597278908))) (node (node (lf 2214813711) (lf 139646433132549) (lf 2214813711) (lf 2214813711)) (node (lf 1564735) (lf 8486421107193269551156) (lf 1564735) (lf 1564735)) (node (lf 8523604055) (lf 104463000387596) (lf 8523604055) (lf 8523604055)) (node (lf 3424567) (lf 936853182406590526) (lf 3424567) (lf 3424567))) (node (node (lf 2751782949) (lf 125356405981236) (lf 2751782949) (lf 2751782949)) (node (lf 1646665) (lf 8412643141396086767674) (lf 1646665) (lf 1646665)) (node (lf 2039977) (lf 675621314274443284) (lf 2039977) (lf 2039977)) (lf 3506535)))) (node (node (node (node (lf 286731) (lf 3473785) (lf 286731) (lf 286731)) (node (lf 11745468587) (lf 123157785346106) (lf 11745468587) (lf 11745468587)) (node (lf 5302214667) (lf 963882476215369804) (lf 5302214667) (lf 5302214667)) (node (lf 7315693613) (lf 846758100114833428) (lf 7315693613) (lf 7315693613))) (node (node (lf 1006739467) (lf 810742499852582956) (lf 1006739467) (lf 1006739467)) (node (lf 11879702701) (lf 8264952087519248678956) (lf 11879702701) (lf 11879702701)) (node (lf 123709085573325) (lf 1022425976594284558) (lf 123709085573325) (lf 123709085573325)) (node (lf 1135043461982748852) (lf 738678306127511584) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 10182836929063844724740) (lf 138546787041285) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 11511308765289616048152) (lf 7600977388355065577518) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 66526963769429) (lf 1022435875286089788) (lf 66526963769429) (lf 66526963769429)) (node (lf 3260681) (lf 101166881374256) (lf 3260681) (lf 3260681))) (node (node (lf 10551960982613844508686) (lf 1117019160351539302) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 12819308705) (lf 918836583665713206) (lf 12819308705) (lf 12819308705)) (node (lf 123709823844560) (lf 675618015739559950) (lf 123709823844560) (lf 123709823844560)) (lf 3260743))) (node (node (node (lf 1597587) (lf 3506559) (lf 1597587) (lf 1597587)) (node (lf 59926672416781) (lf 117661569302606) (lf 59926672416781) (lf 59926672416781)) (node (lf 44535388872717) (lf 8265105228598277226574) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040911055) (lf 7231844335302459260950) (lf 16040911055) (lf 16040911055))) (node (node (lf 918813498284261508) (lf 1144008872278605868) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3959873587) (lf 7600977387255553949740) (lf 3959873587) (lf 3959873587)) (node (lf 5839167571) (lf 1022413882503069718) (lf 5839167571) (lf 5839167571)) (node (lf 17114783959) (lf 882793494203629600) (lf 17114783959) (lf 17114783959))) (node (node (lf 117657945956486) (lf 1135009369605242938) (lf 117657945956486) (lf 117657945956486)) (node (lf 105016045559963) (lf 1144009971320127534) (lf 105016045559963) (lf 105016045559963)) (node (lf 1117015867454455960) (lf 15235416144) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 3440927) (lf 7231970454783723536440) (lf 3440927) (lf 3440927))) (node (node (lf 1351717) (lf 11543412780) (lf 1351717) (lf 1351717)) (node (lf 14161584323) (lf 1026933971449659446) (lf 14161584323) (lf 14161584323)) (node (lf 13134604253569890156580) (lf 7305649321597894688782) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3490133))) (node (node (node (lf 1171591) (lf 1105974) (lf 1171591) (lf 1171591)) (node (lf 26941189349415) (lf 126458199326806) (lf 26941189349415) (lf 26941189349415)) (node (lf 990906280989769868) (lf 1144037459110920276) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 811091) (lf 846759199626461206) (lf 811091) (lf 811091))) (node (node (lf 5435957263) (lf 1135002771930857477) (lf 5435957263) (lf 5435957263)) (node (lf 93091568007182266614972436) (lf 9298122878036193493036) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 64327672045589) (lf 1022435873407041568) (lf 64327672045589) (lf 64327672045589)) (node (lf 1007675) (lf 7010591500505180471332) (lf 1007675) (lf 1007675))) (node (node (lf 10805780629) (lf 123154362794068) (lf 10805780629) (lf 10805780629)) (node (lf 68723570810925) (lf 1008905279020384308) (lf 68723570810925) (lf 68723570810925)) (node (lf 16980386013) (lf 6051252709085342334988) (lf 16980386013) (lf 16980386013)) (node (lf 3457327) (lf 114361826410556) (lf 3457327) (lf 3457327))) (node (node (lf 8412526040113757855876) (lf 125356003328046) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1630279) (lf 1135033558256894006) (lf 1630279) (lf 1630279)) (node (lf 9076870067985174806694) (lf 882783598598979598) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3490145))) (node (node (node (lf 1106053) (lf 15301910628) (lf 1106053) (lf 1106053)) (node (lf 96218744414351) (lf 138555109113976) (lf 96218744414351) (lf 96218744414351)) (node (lf 114912858267791) (lf 9371981942711529554020) (lf 114912858267791) (lf 114912858267791)) (node (lf 8389599349) (lf 720660609083113498) (lf 8389599349) (lf 8389599349))) (node (node (lf 14027202705) (lf 1135006071070359604) (lf 14027202705) (lf 14027202705)) (node (lf 31339772796967) (lf 927837185984872494) (lf 31339772796967) (lf 31339772796967)) (node (lf 119311441748119) (lf 1022424879364341808) (lf 119311441748119) (lf 119311441748119)) (node (lf 14093884496544902398014) (lf 792724800190939174) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 4228128791) (lf 1135024762163740677) (lf 4228128791) (lf 4228128791)) (node (lf 4228341807) (lf 963869282075836468) (lf 4228341807) (lf 4228341807)) (node (lf 53332690051105) (lf 114358605185036) (lf 53332690051105) (lf 53332690051105)) (node (lf 3227961) (lf 120959030493246) (lf 3227961) (lf 3227961))) (node (node (lf 3825541157) (lf 139650057355316) (lf 3825541157) (lf 3825541157)) (node (lf 5436416069) (lf 1026922976333430842) (lf 5436416069) (lf 5436416069)) (node (lf 893003) (lf 87970862596116) (lf 893003) (lf 893003)) (lf 3457387)))) (node (node (node (node (lf 1138821) (lf 3375485) (lf 1138821) (lf 1138821)) (node (lf 11745452195) (lf 138550948364346) (lf 11745452195) (lf 11745452195)) (node (lf 13758980235) (lf 8265105227498765598796) (lf 13758980235) (lf 13758980235)) (node (lf 1957999) (lf 104463537258516) (lf 1957999) (lf 1957999))) (node (node (lf 11476770955) (lf 918828890909671468) (lf 11476770955) (lf 11476770955)) (node (lf 11879702673) (lf 9371756731943835041836) (lf 11879702673) (lf 11879702673)) (node (lf 15101206735) (lf 15234875406) (lf 15101206735) (lf 15101206735)) (node (lf 8121147479) (lf 7969786161343779700768) (lf 8121147479) (lf 8121147479))) (node (node (lf 810731505810817156) (lf 139646432886791) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 136901614280857) (lf 8486421103894734667822) (lf 136901614280857) (lf 136901614280857)) (node (lf 103972048137830297449857048) (lf 1022431477373730878) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3244301) (lf 104465416306736) (lf 3244301) (lf 3244301))) (node (node (lf 1297089471455625232) (lf 1144040758250029158) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 12685025441) (lf 1008908577555300406) (lf 12685025441) (lf 12685025441)) (node (lf 123709555343520) (lf 693632414249074702) (lf 123709555343520) (lf 123709555343520)) (lf 3490125))) (node (node (node (lf 106501) (lf 8926167047) (lf 106501) (lf 106501)) (node (lf 97318390292645) (lf 136353267253326) (lf 97318390292645) (lf 97318390292645)) (node (lf 100344237589254090412032012) (lf 8412724217184495861838) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040714415) (lf 6125057705276382412822) (lf 16040714415) (lf 16040714415))) (node (node (lf 1171471) (lf 837765197128482862) (lf 1171471) (lf 1171471)) (node (lf 12550824099) (lf 9371864818334892130348) (lf 12550824099) (lf 12550824099)) (node (lf 1728707) (lf 1022431474689376278) (lf 1728707) (lf 1728707)) (node (lf 1693419988264583256) (lf 972865486751203360) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 2214797335) (lf 1026932871938015237) (lf 2214797335) (lf 2214797335)) (node (lf 105015911276699) (lf 8486511175887282241582) (lf 105015911276699) (lf 105015911276699)) (node (lf 14765670554) (lf 15235481688) (lf 14765670554) (lf 14765670554)) (node (lf 3277089) (lf 855785090578890808) (lf 3277089) (lf 3277089))) (node (node (lf 88255274414891845003001860) (lf 126455380754476) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1613893) (lf 138546787287094) (lf 1613893) (lf 1613893)) (node (lf 15369543845) (lf 91268994875406) (lf 15369543845) (lf 15369543845)) (lf 3473751))) (node (node (node (lf 139271) (lf 13690830853) (lf 139271) (lf 139271)) (node (lf 34637770711055) (lf 125359358771296) (lf 34637770711055) (lf 34637770711055)) (node (lf 52232238784583) (lf 8486511197877514797142) (lf 52232238784583) (lf 52232238784583)) (node (lf 2023669) (lf 104463671476246) (lf 2023669) (lf 2023669))) (node (node (lf 3288604689) (lf 837768495663366196) (lf 3288604689) (lf 3288604689)) (node (lf 103916265447589) (lf 9298167914032467279916) (lf 103916265447589) (lf 103916265447589)) (node (lf 102762974726246480931749908) (lf 1022420480512458788) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 14020088513050675216444) (lf 7010609514903689986084) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 14563942553) (lf 126452763508820) (lf 14563942553) (lf 14563942553)) (node (lf 16980091067) (lf 837768492375031860) (lf 16980091067) (lf 16980091067)) (node (lf 53332690001999) (lf 7231862344203410636812) (lf 53332690001999) (lf 53332690001999)) (node (lf 3260721) (lf 120958896275516) (lf 3260721) (lf 3260721))) (node (node (lf 56628540203047) (lf 139649654702126) (lf 56628540203047) (lf 56628540203047)) (node (lf 118211393167559) (lf 918836584202731578) (lf 118211393167559) (lf 118211393167559)) (node (lf 1892553) (lf 972855591146553358) (lf 1892553) (lf 1892553)) (lf 3424613))) (node (node (node (lf 1646727) (lf 15435874311) (lf 1646727) (lf 1646727)) (node (lf 131404458745999) (lf 6862972516317008347180) (lf 131404458745999) (lf 131404458745999)) (node (lf 1071971074416656582) (lf 1022407284762116108) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 8389566565) (lf 828747000140202010) (lf 8389566565) (lf 8389566565))) (node (node (lf 1812111379) (lf 102263507337270) (lf 1812111379) (lf 1812111379)) (node (lf 34638307680295) (lf 1026916379263418414) (lf 34638307680295) (lf 34638307680295)) (node (lf 118211661586583) (lf 1022438073504071728) (lf 118211661586583) (lf 118211661586583)) (node (lf 140204243271870) (lf 101166210285606) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 6375858209) (lf 1035951068658057312) (lf 6375858209) (lf 6375858209)) (node (lf 69823216672815) (lf 1116991671688134708) (lf 69823216672815) (lf 69823216672815)) (node (lf 53332555800657) (lf 5534689832924518449166) (lf 53332555800657) (lf 53332555800657)) (node (lf 3391803) (lf 118760409858116) (lf 3391803) (lf 3391803))) (node (node (lf 12416524455) (lf 688182) (lf 12416524455) (lf 12416524455)) (node (lf 14027399367) (lf 9298122885732774887482) (lf 14027399367) (lf 14027399367)) (node (lf 811051) (lf 90169885884436) (lf 811051) (lf 811051)) (lf 3482023)))) (node (node (node (node (lf 1138823) (lf 3473789) (lf 1138823) (lf 1138823)) (node (lf 12550758539) (lf 117661435084876) (lf 12550758539) (lf 12550758539)) (node (lf 1663171) (lf 9298167931624653324364) (lf 1663171) (lf 1663171)) (node (lf 8523735119) (lf 120956211920916) (lf 8523735119) (lf 8523735119))) (node (node (lf 13624270987) (lf 94563637493767) (lf 13624270987) (lf 13624270987)) (node (lf 11879686289) (lf 1144008871808253996) (lf 11879686289) (lf 11879686289)) (node (lf 14027432137) (lf 1022418280415428628) (lf 14027432137) (lf 14027432137)) (node (lf 8523800631) (lf 7969822190140798730272) (lf 8523800631) (lf 8523800631))) (node (node (lf 98966248267908) (lf 927843786745823290) (lf 98966248267908) (lf 98966248267908)) (node (lf 1531963) (lf 8265069182209072152622) (lf 1531963) (lf 1531963)) (node (lf 136903762043081) (lf 1022425980218163268) (lf 136903762043081) (lf 136903762043081)) (node (lf 3178773) (lf 7969930285327948841008) (lf 3178773) (lf 3178773))) (node (node (lf 1335331) (lf 1144052852273938437) (lf 1335331) (lf 1335331)) (node (lf 104466222612640) (lf 1144016568389681206) (lf 104466222612640) (lf 104466222612640)) (node (lf 1876195) (lf 7231844330904412749838) (lf 1876195) (lf 1876195)) (lf 3490127))) (node (node (node (lf 1155205) (lf 11678031918) (lf 1155205) (lf 1155205)) (node (lf 97318390243469) (lf 15033172052) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724082829) (lf 8486529207877977800782) (lf 114912724082829) (lf 114912724082829)) (node (lf 1712305) (lf 6494001593950499291158) (lf 1712305) (lf 1712305))) (node (node (lf 927820697673220230) (lf 95666437783598) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 33538661834773) (lf 963864884029325356) (lf 33538661834773) (lf 33538661834773)) (node (lf 48933972369429) (lf 124804636852246) (lf 48933972369429) (lf 48933972369429)) (node (lf 1693419988130136120) (lf 10738188320) (lf 1693419988130136120) (lf 1693419988130136120))) (node (node (lf 5972893717) (lf 1144026464464650316) (lf 5972893717) (lf 5972893717)) (node (lf 855787295844221082) (lf 8486529190285791756334) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1810525) (lf 1859678) (lf 1810525) (lf 1810525)) (node (lf 3309861) (lf 936849883871707192) (lf 3309861) (lf 3309861))) (node (node (lf 125906229436579) (lf 98967723868206) (lf 125906229436579) (lf 125906229436579)) (node (lf 97926681079912863791333380) (lf 1035945568885194806) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13208400242012121219110) (lf 101164599672846) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3227993))) (node (node (node (lf 204805) (lf 688133) (lf 204805) (lf 204805)) (node (lf 97318524510375) (lf 139653010145376) (lf 97318524510375) (lf 97318524510375)) (node (lf 52232104501263) (lf 9372081014206750490710) (lf 52232104501263) (lf 52232104501263)) (node (lf 2023651) (lf 972859989193064470) (lf 2023651) (lf 2023651))) (node (node (lf 10805715087) (lf 98964972666932) (lf 10805715087) (lf 10805715087)) (node (lf 134702591025301) (lf 9372080991117006307372) (lf 134702591025301) (lf 134702591025301)) (node (lf 52232775720983) (lf 1022420480646676518) (lf 52232775720983) (lf 52232775720983)) (node (lf 139104664395965) (lf 7674701308757696561188) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 12550627475) (lf 138546787287045) (lf 12550627475) (lf 12550627475)) (node (lf 16980091061) (lf 9371783757939645825076) (lf 16980091061) (lf 16980091061)) (node (lf 6510338127) (lf 6936804511016068513804) (lf 6510338127) (lf 6510338127)) (node (lf 3473717) (lf 107764890763326) (lf 3473717) (lf 3473717))) (node (node (lf 1035920284480454790) (lf 113261777895476) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 7896134315035445444742) (lf 9371864826031473524794) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1876169) (lf 5903633724897170210836) (lf 1876169) (lf 1876169)) (lf 3359079))) (node (node (node (lf 1646725) (lf 16644104312) (lf 1646725) (lf 1646725)) (node (lf 8781505959783715651726) (lf 8264925065921484406828) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1071971074416623758) (lf 1022431474018287628) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 7852564533) (lf 855768597904474138) (lf 7852564533) (lf 7852564533))) (node (node (lf 14161191059) (lf 5637586949) (lf 14161191059) (lf 14161191059)) (node (lf 93696104730989123407855654) (lf 7600896323561772761134) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1108004270019068054) (lf 1022431476971077688) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3162371) (lf 8117423167627042734118) (lf 3162371) (lf 3162371))) (node (node (lf 4228079631) (lf 1135030260460388448) (lf 4228079631) (lf 4228079631)) (node (lf 17114325179) (lf 9150548929844295155764) (lf 17114325179) (lf 17114325179)) (node (lf 12986944728738600517712) (lf 7010429358823966933006) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3309885) (lf 13288325190) (lf 3309885) (lf 3309885))) (node (node (lf 1384613) (lf 15435874358) (lf 1384613) (lf 1384613)) (node (lf 14564270277) (lf 9371954898024021098554) (lf 14564270277) (lf 14564270277)) (node (lf 1958091) (lf 91269397528596) (lf 1958091) (lf 1958091)) (lf 3473779))))) (node (node (node (node (node (lf 286727) (lf 3408249) (lf 286727) (lf 286727)) (node (lf 3154485291) (lf 113262180548666) (lf 3154485291) (lf 3154485291)) (node (lf 1663051) (lf 8486430127586663841868) (lf 1663051) (lf 1663051)) (node (lf 130857051963562) (lf 7231952420594004721684) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 1646745) (lf 17046683655) (lf 1646745) (lf 1646745)) (node (lf 11215841098488869093392) (lf 7600869300864496861228) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 101553310987325458780586000) (lf 1022407284896333838) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16980549861) (lf 990876586725834778) (lf 16980549861) (lf 16980549861))) (node (node (lf 14161240211) (lf 125353251864630) (lf 14161240211) (lf 14161240211)) (node (lf 66524279136297) (lf 9150422825756193669166) (lf 66524279136297) (lf 66524279136297)) (node (lf 53332287348821) (lf 1022424880169648188) (lf 53332287348821) (lf 53332287348821)) (node (lf 3383707) (lf 11140841510) (lf 3383707) (lf 3383707))) (node (node (lf 6375858199) (lf 1144039658134208517) (lf 6375858199) (lf 6375858199)) (node (lf 12819341489) (lf 9371972909123995729972) (lf 12819341489) (lf 12819341489)) (node (lf 123709890961569) (lf 6124994650483552600078) (lf 123709890961569) (lf 123709890961569)) (node (lf 3260741) (lf 120960775323736) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1335435) (lf 3408255) (lf 1335435) (lf 1335435)) (node (lf 26941055082509) (lf 138552156323916) (lf 26941055082509) (lf 26941055082509)) (node (lf 42336231399437) (lf 1008919572671791182) (lf 42336231399437) (lf 42336231399437)) (node (lf 1958095) (lf 8117261029244364079126) (lf 1958095) (lf 1958095))) (node (node (lf 9887797105876965343236) (lf 1116987274514333740) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1466419) (lf 8412553061706957799468) (lf 1466419) (lf 1466419)) (node (lf 15101206673) (lf 1022405086409916438) (lf 15101206673) (lf 15101206673)) (node (lf 16712130791) (lf 7231979448788838760480) (lf 16712130791) (lf 16712130791))) (node (node (lf 83573018345606) (lf 1035930177802911802) (lf 83573018345606) (lf 83573018345606)) (node (lf 94905178124557991190806554) (lf 1008901980485746734) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1008925627905540248) (lf 15235334214) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3326229) (lf 120958090969136) (lf 3326229) (lf 3326229))) (node (node (lf 11476983971) (lf 102266124582956) (lf 11476983971) (lf 11476983971)) (node (lf 5033730115) (lf 1144026463994478646) (lf 5033730115) (lf 5033730115)) (node (lf 13134604257418382426180) (lf 6936714440123032567822) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3342673))) (node (node (node (lf 188423) (lf 12080701492) (lf 188423) (lf 188423)) (node (lf 846771849111306380) (lf 17046683732) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 121509793800333) (lf 1026943867054456916) (lf 121509793800333) (lf 121509793800333)) (node (lf 974947) (lf 828744801116946454) (lf 974947) (lf 974947))) (node (node (lf 1140973581) (lf 1026916381612605486) (lf 1140973581) (lf 1140973581)) (node (lf 33538661720085) (lf 1144008871808499756) (lf 33538661720085) (lf 33538661720085)) (node (lf 51133264076821) (lf 1022413883174158368) (lf 51133264076821) (lf 51133264076821)) (node (lf 1121531563521802424) (lf 7231916400593078714404) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10805780631) (lf 117653516222469) (lf 10805780631) (lf 10805780631)) (node (lf 33539064504365) (lf 918833285130797108) (lf 33539064504365) (lf 33539064504365)) (node (lf 1567305453124878412) (lf 81373255860236) (lf 1567305453124878412) (lf 1567305453124878412)) (node (lf 3522861) (lf 104466221613116) (lf 3522861) (lf 3522861))) (node (node (lf 8412490009117514285188) (lf 11677630510) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1026930679425286276) (lf 1144037459110920246) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040911015) (lf 7674701296663068655630) (lf 16040911015) (lf 16040911015)) (lf 3318163))) (node (node (node (lf 598041) (lf 15033475168) (lf 598041) (lf 598041)) (node (lf 105015240155279) (lf 136354877866086) (lf 105015240155279) (lf 105015240155279)) (node (lf 114912858300615) (lf 9371981940512506298464) (lf 114912858300615) (lf 114912858300615)) (node (lf 1728691) (lf 6789122479731647971354) (lf 1728691) (lf 1728691))) (node (node (lf 14026940557) (lf 1035926879268028468) (lf 14026940557) (lf 14026940557)) (node (lf 9002839869819446395028) (lf 9371756733043346669614) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103367511432038939215151126) (lf 15235072038) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2089087) (lf 118758262374436) (lf 2089087) (lf 2089087))) (node (node (lf 4228128795) (lf 139646903238740) (lf 4228128795) (lf 4228128795)) (node (lf 34638576148527) (lf 9371864822732938641460) (lf 34638576148527) (lf 34638576148527)) (node (lf 8523604047) (lf 882782499087351820) (lf 8523604047) (lf 8523604047)) (node (lf 3473719) (lf 114361960628286) (lf 3473719) (lf 3473719))) (node (node (lf 3288670247) (lf 126455917625396) (lf 3288670247) (lf 3288670247)) (node (lf 4899528773) (lf 9298086856935755857978) (lf 4899528773) (lf 4899528773)) (node (lf 1117019166727536808) (lf 82473304375316) (lf 1117019166727536808) (lf 1117019166727536808)) (lf 3539303)))) (node (node (node (node (lf 548875) (lf 3539321) (lf 548875) (lf 548875)) (node (lf 11611234467) (lf 125356808634426) (lf 11611234467) (lf 11611234467)) (node (lf 13893214411) (lf 1008918473160163404) (lf 13893214411) (lf 13893214411)) (node (lf 8389501005) (lf 103364025614356) (lf 8389501005) (lf 8389501005))) (node (node (lf 1812045835) (lf 810742499986800684) (lf 1812045835) (lf 1812045835)) (node (lf 97318524526737) (lf 8412526040109193527340) (lf 97318524526737) (lf 97318524526737)) (node (lf 14027448525) (lf 1022431474152505358) (lf 14027448525) (lf 14027448525)) (node (lf 2023543) (lf 90170691190816) (lf 2023543) (lf 2023543))) (node (node (lf 10182981044251920580612) (lf 138547391594550) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12416622761) (lf 7896125293534955274286) (lf 12416622761) (lf 12416622761)) (node (lf 66526963769417) (lf 12617277500) (lf 66526963769417) (lf 66526963769417)) (node (lf 3293449) (lf 103365904662576) (lf 3293449) (lf 3293449))) (node (node (lf 10551960982613844475918) (lf 1135033558861054054) (lf 10551960982613844475918) (lf 10551960982613844475918)) (node (lf 12819243169) (lf 927843783054671926) (lf 12819243169) (lf 12819243169)) (node (lf 1013430876934635680) (lf 82472901722126) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3342663))) (node (node (node (lf 1597603) (lf 3539327) (lf 1597603) (lf 1597603)) (node (lf 33538124849165) (lf 123159127523406) (lf 33538124849165) (lf 33538124849165)) (node (lf 51132727140365) (lf 8486466157483194499150) (lf 51132727140365) (lf 51132727140365)) (node (lf 16040911023) (lf 8117288050842128351254) (lf 16040911023) (lf 16040911023))) (node (node (lf 7527046280383705464964) (lf 810743599364210734) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12550840499) (lf 8265060173910305767468) (lf 12550840499) (lf 12550840499)) (node (lf 1761491) (lf 1022420479572934678) (lf 1761491) (lf 1761491)) (node (lf 16577781975) (lf 8117459193125526880288) (lf 16577781975) (lf 16577781975))) (node (node (lf 117657878806662) (lf 1144016568389681157) (lf 117657878806662) (lf 117657878806662)) (node (lf 103916399648939) (lf 8265105211006091182126) (lf 103916399648939) (lf 103916399648939)) (node (lf 14832787611) (lf 124809066037336) (lf 14832787611) (lf 14832787611)) (node (lf 3490079) (lf 7969840217733447778360) (lf 3490079) (lf 3490079))) (node (node (lf 55528894308389) (lf 117659287601196) (lf 55528894308389) (lf 55528894308389)) (node (lf 13624729795) (lf 1135020364117164086) (lf 13624729795) (lf 13624729795)) (node (lf 107598678076771388835266596) (lf 90169483231246) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3359063))) (node (node (node (lf 1237127) (lf 12482723845) (lf 1237127) (lf 1237127)) (node (lf 34637904994343) (lf 136353804124246) (lf 34637904994343) (lf 34637904994343)) (node (lf 990904631520952460) (lf 1135032458745249876) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 811059) (lf 103364159832086) (lf 811059) (lf 811059))) (node (node (lf 2214731789) (lf 1144009971790233646) (lf 2214731789) (lf 2214731789)) (node (lf 93091568025196665124454420) (lf 8412724198492798189612) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 102762974726248130400632900) (lf 15235022880) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2072701) (lf 7231952429390097743908) (lf 2072701) (lf 2072701))) (node (node (lf 12416393365) (lf 125351037140997) (lf 12416393365) (lf 12416393365)) (node (lf 1423171021246464044) (lf 1035926877187260468) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 16980353229) (lf 720652912501719052) (lf 16980353229) (lf 16980353229)) (node (lf 3522863) (lf 972880879913992252) (lf 3522863) (lf 3522863))) (node (node (lf 1368103) (lf 126455514972206) (lf 1368103) (lf 1368103)) (node (lf 56630687948871) (lf 1144040757645852726) (lf 56630687948871) (lf 56630687948871)) (node (lf 1892581) (lf 107761669537806) (lf 1892581) (lf 1892581)) (lf 3514795))) (node (node (node (lf 1187975) (lf 15301927012) (lf 1187975) (lf 1187975)) (node (lf 105015105904783) (lf 139654620758136) (lf 105015105904783) (lf 105015105904783)) (node (lf 131405666967695) (lf 9372081021903331885156) (lf 131405666967695) (lf 131405666967695)) (node (lf 8121131109) (lf 87971265249306) (lf 8121131109) (lf 8121131109))) (node (node (lf 7674638256168252850316) (lf 1144013269854748677) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 34638441930791) (lf 95663149203502) (lf 34638441930791) (lf 34638441930791)) (node (lf 135804250415303) (lf 1022425978875985968) (lf 135804250415303) (lf 135804250415303)) (node (lf 14093884496544365527102) (lf 96768163708966) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 6375612439) (lf 1144031962157006934) (lf 6375612439) (lf 6375612439)) (node (lf 69823216705583) (lf 1008905279020630068) (lf 69823216705583) (lf 69823216705583)) (node (lf 53332690018385) (lf 118756651761676) (lf 53332690018385) (lf 53332690018385)) (node (lf 3277113) (lf 12751454270) (lf 3277113) (lf 3277113))) (node (node (lf 3825606697) (lf 12482723894) (lf 3825606697) (lf 3825606697)) (node (lf 5973286981) (lf 1135009369000935482) (lf 5973286981) (lf 5973286981)) (node (lf 892971) (lf 6936714443421567451156) (lf 892971) (lf 892971)) (lf 3506539)))) (node (node (node (node (lf 1204357) (lf 3391869) (lf 1204357) (lf 1204357)) (node (lf 12550791339) (lf 139650460008506) (lf 12550791339) (lf 12550791339)) (node (lf 13893198019) (lf 9298122895628379537484) (lf 13893198019) (lf 13893198019)) (node (lf 8523735143) (lf 107762072190996) (lf 8523735143) (lf 8523735143))) (node (node (lf 13624254603) (lf 918828887084204039) (lf 13624254603) (lf 13624254603)) (node (lf 1450159) (lf 918828887084285996) (lf 1450159) (lf 1450159)) (node (lf 123709085573265) (lf 1022405086275698708) (lf 123709085573265) (lf 123709085573265)) (node (lf 8121147447) (lf 792721501656055840) (lf 8121147447) (lf 8121147447))) (node (node (lf 83572884127876) (lf 139647037456438) (lf 83572884127876) (lf 83572884127876)) (node (lf 16711622825) (lf 9298077843139431333934) (lf 16711622825) (lf 16711622825)) (node (lf 123709622509769) (lf 972881979761164350) (lf 123709622509769) (lf 123709622509769)) (node (lf 3260685) (lf 107763951239216) (lf 3260685) (lf 3260685))) (node (node (lf 15100813465) (lf 1135043453861691397) (lf 15100813465) (lf 15100813465)) (node (lf 12416589985) (lf 1026922976333217846) (lf 12416589985) (lf 12416589985)) (node (lf 1013430876934635680) (lf 84671925010446) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3359055))) (node (node (node (lf 172037) (lf 11543085061) (lf 172037) (lf 172037)) (node (lf 97318390292621) (lf 138552290541646) (lf 97318390292621) (lf 97318390292621)) (node (lf 100344827939107644646129676) (lf 8486511193479468286030) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1958097) (lf 6493992586751244533782) (lf 1958097) (lf 1958097))) (node (node (lf 5301985295) (lf 837765197262700590) (lf 5301985295) (lf 5301985295)) (node (lf 12550824083) (lf 927836086876094508) (lf 12550824083) (lf 12550824083)) (node (lf 1728659) (lf 972859989528608790) (lf 1728659) (lf 1728659)) (node (lf 1693419988264583224) (lf 118757993938976) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 3825410071) (lf 1026932874152804428) (lf 3825410071) (lf 3825410071)) (node (lf 105015911211163) (lf 9150593962542034059310) (lf 105015911211163) (lf 105015911211163)) (node (lf 14765605018) (lf 14764761180) (lf 14765605018) (lf 14765605018)) (node (lf 3178789) (lf 104465953177656) (lf 3178789) (lf 3178789))) (node (node (lf 95119098552483) (lf 136350985551916) (lf 95119098552483) (lf 95119098552483)) (node (lf 55531042054213) (lf 139646433132598) (lf 55531042054213) (lf 55531042054213)) (node (lf 1099004218327990436) (lf 792711606051405838) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3490135))) (node (node (node (lf 204807) (lf 13691297868) (lf 204807) (lf 204807)) (node (lf 91277957943850287122169894) (lf 126458870415456) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 44535523106831) (lf 9298167937122211463254) (lf 44535523106831) (lf 44535523106831)) (node (lf 2007267) (lf 882787996645490710) (lf 2007267) (lf 2007267))) (node (node (lf 5436088337) (lf 918833288956182580) (lf 5436088337) (lf 5436088337)) (node (lf 103916265447573) (lf 9371954890327439704108) (lf 103916265447573) (lf 103916265447573)) (node (lf 102762974726248130400518164) (lf 1022424878559035428) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 14020088513050138345532) (lf 7969840206738331500580) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 14564139161) (lf 126452897726548) (lf 14564139161) (lf 14564139161)) (node (lf 103916399665325) (lf 7896044232040197341236) (lf 103916399665325) (lf 103916399665325)) (node (lf 69825498701911) (lf 90169349013516) (lf 69825498701911) (lf 69825498701911)) (node (lf 3309873) (lf 12617236540) (lf 3309873) (lf 3309873))) (node (node (lf 88858040197222780681601030) (lf 12080037940) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 118211393151171) (lf 8265060181606887161914) (lf 118211393151171) (lf 118211393151171)) (node (lf 1892521) (lf 118756785979406) (lf 1892521) (lf 1892521)) (lf 3457381))) (node (node (node (lf 1187973) (lf 15436144742) (lf 1187973) (lf 1187973)) (node (lf 7010555477762724118670) (lf 7527055302971760164908) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 936862535504150670) (lf 1022418279878557708) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 8389566549) (lf 101165404979226) (lf 8389566549) (lf 8389566549))) (node (node (lf 10134659219) (lf 102263641554998) (lf 10134659219) (lf 10134659219)) (node (lf 34638307680279) (lf 1035923578652377134) (lf 34638307680279) (lf 34638307680279)) (node (lf 135804116066455) (lf 15235153968) (lf 135804116066455) (lf 135804116066455)) (node (lf 17114775742) (lf 7010609516003201613862) (lf 17114775742) (lf 17114775742))) (node (node (lf 1812127759) (lf 1135030259721961477) (lf 1812127759) (lf 1812127759)) (node (lf 8523341879) (lf 1135006070466052148) (lf 8523341879) (lf 8523341879)) (node (lf 53332555800609) (lf 5903624714399380570126) (lf 53332555800609) (lf 53332555800609)) (node (lf 3440955) (lf 990899676470018116) (lf 3440955) (lf 3440955))) (node (node (lf 1384615) (lf 14362001462) (lf 1384615) (lf 1384615)) (node (lf 14564270279) (lf 8412724206189379584058) (lf 14564270279) (lf 14564270279)) (node (lf 614443) (lf 6789149498030877360148) (lf 614443) (lf 614443)) (lf 3359091)))) (node (node (node (node (lf 1204359) (lf 3506557) (lf 1204359) (lf 1204359)) (node (lf 6862972516324592599178) (lf 123158993305676) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1663115) (lf 9298194953222417596492) (lf 1663115) (lf 1663115)) (node (lf 8523735087) (lf 9932881940) (lf 8523735087) (lf 8523735087))) (node (node (lf 11476885643) (lf 963864887183458348) (lf 11476885643) (lf 11476885643)) (node (lf 1450157) (lf 7527109346167288709164) (lf 1450157) (lf 1450157)) (node (lf 15101206733) (lf 1022420479438716948) (lf 15101206733) (lf 15101206733)) (node (lf 7986798679) (lf 828750298675085344) (lf 7986798679) (lf 7986798679))) (node (node (lf 1237015) (lf 102263507550266) (lf 1237015) (lf 1237015)) (node (lf 94905178124558541550665770) (lf 8412643134799017001006) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 136903762043033) (lf 15235317828) (lf 136903762043033) (lf 136903762043033)) (node (lf 3195157) (lf 936845485825196080) (lf 3195157) (lf 3195157))) (node (node (lf 2617548835) (lf 1144052852743716988) (lf 2617548835) (lf 2617548835)) (node (lf 104466222547104) (lf 112155823800374) (lf 104466222547104) (lf 104466222547104)) (node (lf 1892579) (lf 720654012013346830) (lf 1892579) (lf 1892579)) (lf 3178833))) (node (node (node (lf 1220741) (lf 11678048302) (lf 1220741) (lf 1220741)) (node (lf 103915728511117) (lf 15301640276) (lf 103915728511117) (lf 103915728511117)) (node (lf 112713566560397) (lf 9371981930616901648462) (lf 112713566560397) (lf 112713566560397)) (node (lf 15973613744) (lf 6936723451720333836310) (lf 15973613744) (lf 15973613744))) (node (node (lf 7600842263877932630150) (lf 95666572001326) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 29140480991253) (lf 1008900880974118956) (lf 29140480991253) (lf 29140480991253)) (node (lf 51132995625029) (lf 1022405086678351898) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712130777) (lf 6936723459416915230756) (lf 16712130777) (lf 16712130777))) (node (node (lf 3825475609) (lf 113255335444485) (lf 3825475609) (lf 3825475609)) (node (lf 855787295844155546) (lf 9371972905825460846638) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 53332555767885) (lf 6051171644292049518604) (lf 53332555767885) (lf 53332555767885)) (node (lf 3162407) (lf 972878680890736696) (lf 3162407) (lf 3162407))) (node (node (lf 99517413531813) (lf 11677384750) (lf 99517413531813) (lf 99517413531813)) (node (lf 97926681115941660810297348) (lf 1117010363385823286) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13208364209366475784230) (lf 846754801579950094) (lf 13208364209366475784230) (lf 13208364209366475784230)) (lf 3277145))) (node (node (node (lf 598021) (lf 1089620) (lf 598021) (lf 598021)) (node (lf 97318524510351) (lf 126459138850916) (lf 97318524510351) (lf 97318524510351)) (node (lf 100949364644900102929465414) (lf 8486529217773582450784) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2023635) (lf 118757322850326) (lf 2023635) (lf 2023635))) (node (node (lf 11879456911) (lf 98961684070407) (lf 11879456911) (lf 11879456911)) (node (lf 134702859460773) (lf 6862999539014284247086) (lf 134702859460773) (lf 134702859460773)) (node (lf 48934106488855) (lf 1022421580158320678) (lf 48934106488855) (lf 48934106488855)) (node (lf 16980541660) (lf 855774095462613028) (lf 16980541660) (lf 16980541660))) (node (node (lf 12550627467) (lf 138547391594580) (lf 12550627467) (lf 12550627467)) (node (lf 16980091053) (lf 7600977391653600460852) (lf 16980091053) (lf 16980091053)) (node (lf 8523620447) (lf 101164465455116) (lf 8523620447) (lf 8523620447)) (node (lf 3522869) (lf 7674737351848366751806) (lf 3522869) (lf 3522869))) (node (node (lf 1035923583082487942) (lf 12080283700) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 8486430125394151096454) (lf 927843783457488954) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1876137) (lf 6124994653782087483412) (lf 1876137) (lf 1876137)) (lf 3408231))) (node (node (node (lf 1253521) (lf 16912449541) (lf 1253521) (lf 1253521)) (node (lf 8781505959783715618958) (lf 9371729710346070769708) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1071970524325265550) (lf 15234859020) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 7852433461) (lf 104463939911706) (lf 7852433461) (lf 7852433461))) (node (node (lf 10403111059) (lf 8926167094) (lf 10403111059) (lf 10403111059)) (node (lf 93696104730989123407855638) (lf 837765193840148526) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076770979996205891734) (lf 972878681226281016) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3416479) (lf 855775194974240806) (lf 3416479) (lf 3416479))) (node (node (lf 6375563279) (lf 1035953267547095140) (lf 6375563279) (lf 6375563279)) (node (lf 17114325167) (lf 8412724202890844700724) (lf 17114325167) (lf 17114325167)) (node (lf 12986944728738600517664) (lf 666610816484802574) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3350935) (lf 118761215164496) (lf 3350935) (lf 3350935))) (node (node (lf 12416589993) (lf 16643981366) (lf 12416589993) (lf 12416589993)) (node (lf 1646789) (lf 9298185936127558189114) (lf 1646789) (lf 1646789)) (node (lf 1958059) (lf 7010555462912068419604) (lf 1958059) (lf 1958059)) (lf 3506547))))))
set_option maxRecDepth 524288 in
private def p32001 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x443e164910d8fae1fd43ae510b807a0104884c291041a090a883c1d51d85441611891038faa202c3a151018b7a437c18f50ff8bfe18fa875d02d0ef13f9e7f386529b3306c466a4d3fa1d601aa3f0c7e1007a010469f80cf1b311f8601e80410fc143f631286f49a9b20943b9831e8fc303240638d4c8f331f844058798a1f70c4c17350f98fea1f5a87bc6170b751c2e401870b00d5433624490cd00d543d633a86090b320b9c17281ad068a16a436990f38faa202c40d50f18292022a877d0d920161b1a394c8110e51435e291808aa017054c86b42f985f21fe640c87f90ca5145628a810f0f771eec38fc8130e3d1c4e389900b05152a961a48aa4a1db2a541a48aaa8a2b0fbc28a50eba1b61c22399c733032940968128712a1d3148c873c4a70115439641490e390161d92870c67d0ff7202c3fd86528f7b200c3de50dfa1661de286ec69f09ca41042dd50db90261c4a86cc15521af03a404550d586960d2444650d381d6022a868cfaf0ec5171e28a806b0b8e1efa866d0cd0e15433e3de90cd90061e8a865c2a101151ce64018738931726244c5808aa193038404550c78a3213f2862c2a521870a8c045432384120d2c19150c1852242fe314827ca17b1aac31586f4a1771b341b587cca13f1a8c84f508ba1161bd23d9c80b0f6542e63e7879ca16f1e043bd50b58ece42ce3fa87e2a07b17e481e8778a0771b341b5903aa1631b341568369063d42be41187730dd71b2c375864b063d42b67ec8814a157412c30350a986aa1b8a693c3cf1a4d429e40a8797904a1e5a821c59b2085429634c86170dd1428e06f80bca14318043318538a13f0484180509d879e16ea84dc3771ed942667e9833aa12f0484729509587fe022a82ac1d504b53e467c783411f220ad482a50938b8e01aa7c7c605043608747c7476d90061db2848c0b71bb51dc63e38770a11f0be412d438187021be2846c5cb0bcd422e330833aa11318a431f47ed8fda17e2843c6250de542162a686e2a0d3106483450838cb214ca840c1211cc941fe35686f2a09f199c15a82b7209e14ea40bc67716e91bfe37f88168e0f1c1c40a86d2a0fb085c303441b88361eca83dc61f1fd93f460af841f1fa241e2377c6cb0ddd41e610e815f068141de0418087033541d630e86eea0e7189437c50718c4e405a3e6c69d0dd91c0e38187cca0df03fc097505d8a0e139a294c61120ba1ba2292c525010e14a2836c6ad0a030df437b44fb8a02197c27d506b8c3e1b2c34e83750dd541a631386068837202c41444178836105c018506786360e8a832c6cb0da2418e38090618d961a6430b86ea8b87166c2e1505f8b3e18b41ed86af0b991b6e30786770db5417638086d6a0b7167c2d181daa0b31c1c3f485f8a0af17e440a88250fd1415615b9053883e413a828c0a102ba413e20e8030882b10542088030a09b4114414504b8b42168c01850498d36158437447938fea1e4a3bac5510dc51d3e36586ea8e93167480b4701a05e208a22dc59b0eea1de437f87010e921f7c3f6825b0b86116c2fc47058e0a1d3a823c74b208b202c3f04f9b9f3617e2821c3cf0b8541063f187f50f6940fe378902b04ad40f63fa87eca0770ab418f503984160ab419350378296049a81ac4ad09c940ce25785328dd31b2c3745031895e140a817c825102940b63fa874ca0571d343fa882a8253030c060802500fe04a2814c05103b218bc7ff470d861601ac3b785c78fe61c32132c0510b8e09940ed42eb808207c40d081c885c30b8432d82eaa04f01440f9826103b102ae01e823f015540964098730a04712bc29a502181fa03ec334501f855e0cea80ec6290156025c10c8606a037198433384f8a013172c1fc9008a03306840e34fa586963e9280bc2110c0d003e20786068003003c00084cb077540260289008a02b01440fa808a822b03e408a501381f2053c08a5011a00602b4807c20d201b104c303500b90261d42804c1dd005e0f82803c05307f2022a802c241200700f40555001871a0e5c78a4ffb80a23fea7ffc1f100a206840ee4ffd84c23fe27fdc1dd0032022a7fcc05103e6077a7fbc6a51fe53fd624d808a9fe718cc1bf86f49fe31a1c3704fef862e0c640454fed8d961a741bb86f09fd73fac36c88150e0e1dcc3fb831f0bea194a7f5c5eb0bde3fa6329831f1fcf1fec40587769fcb03dc08d4fe380fe149a7f0c7950bf21c0c3f74fdf895a141c2724fdd895e3e8c29d8fdb883a0f7a7ecc8250ee53f5e36582ad0d3a0c9c7d886ea9fab1aa43634fd38cb61b827e8c6670a753f3e302821b043a3e367c6853a9f9b08441a9833e9f53166433e860d1f513f2e1af86e09f930abc1744fc78b3214fc30583b909ae0b142d74fc58a0e15f27e1c4130a713f0618982e49f7f3e543e44fbd8242062a7ddc6d70bde0c7a7dcc4af1f6f10642994fb5883214ea7d9c6790c220d343694fad8d963eca7d2c6cb1f5a1c1c40a8fa50eea1bfc4138fb38dda1bbc32085e90da53e9619086451f493ec64138faf90321dd27d6c6cb0ee6208c190864b0dd93eae155831e9f5306c42d74fa7890615f27d2c3230bde1b4a7d1c4191f4312bc29d4f9f8d96187c10386eb1f3b17e44138f9b90321faa7ccc66d0c1e1b4a7cbc2ad06493e5641288229f271c0c4164f918a72199c1a04f8f8a723e3625a84b70061) (ReplayFast.packedGroup 6 0x6c2e9806d1fee442c440888d1146224c4568679112207461b590630bb60744450406d852e18a410b837b1ff609e200dc8810bb600fc020801b00da1a1418990fb05c20a9c1a2835b0ba61b4c1b291230fc61d343f588b106d6233a3f5c36f06ce244a3f1c89111160d9c44946d38d921b4c3a68209063e1de43fa87e3107a1fac483897f0fc3166c3f047eb8b32212443987e18c361a84654474d8c221b2401e8043124a22d447a89270b3219d410381d50c361a842de87dd0fbe209440c87d1102a1fac6a985a68da7228c448888b1126166c30d86a103aa082c880406d9102006c2ed897300da448c36988af11ca235447886090cea082c3ac46d380da448c440801b12e6176c33c874d0c221b4c46289251312081c3acc36f12791b4e440801b12e601b43a6912303621d643f088b5119e0dac36947e18fc235023acc881003625cc036874d1162448c3ac8d409aa71b642fc853d080e109422789189a8301043ebc1b11dc11d36891801b0d92176c3a688c5124a26241b7861f0ba63eac4bf87790b361a643fa87e30b7a0754483474d8cf2448c00d803d008218243a685d30fae222c45a88cf11920a7c121836b0c2e081441847d780361f5c3f0c36706ea24c23ebc01b007a01046a0474d9162448c00d874d0eb323d41b789128e9b182433c9123003600f4020874d0fae187c14f8243040a20c400d88f480db220400d89730d92176c1b288490ba601b445788e511aa239c2cc820b055a1f8418f406d9102006c4b988490ba60d9436485db1af2220400d89731092354c15483650d9206c403688b504120c7c3b988250eb222f2036c881003625cc4248d5303620064308867900da01ec0ec83650d9236147d58773104a44826c2c1b10ba6010488389269aa7174c1b2801b0d92176c6a98d79918a24944bf8fab1ab3166c3f0c1d50d42186c3f087789aa720f41b2801b007a01046438d418e9a1f5c14f8243040a187c304867910622142654c1d50b79321e352908692e700f4020834512d6435446a834d112525ae14f8248927b187c418c6c9205d1f5e33c86c90bb6222c44988a11f56182438347658cb213b4363475d904a208c830474d8bb626242e9893d1321006e00d8685055e43ea00dc06d00f600640ec85d3008200f489285db0036448c3a6875d0eca0d3445788f111ce0dd40ea8ec1045e35623b2c03f0082222c456888d11460dd40ea8ec1058e37ea3aec06d00f600640ec803d008220e43b2869d0eba22bc47288e70c3e081c1ba859903aa3b046ac82270b7a411c12b475d80da01ec00c81d9007e00f4020875d118a25fc1ba81d51d823bdc6ac8dfb044e0b1477583911de51d7630881b1055219e434e806d00f600640ec80410da60dd43ae82c905de3b0a3aec5990d921d743af87f50f021f5c41088010b5e1b6432984bf11791d9602088cf11e226244c881b103aa0dcc760474d808200f4892890711a622c444886090362081c1a6874d0eca08c23f4cec104a236a23b2c8b100da01ec00c81d900821b4c1278ec28e9b1b243a3878110423eca369c0411dc1006e036807b003201e40ec85d3008200f489286c90bb601dc00b80150d660d941be80bb024e3afc00d869d0da61d341a688af11ce187c10381d50eca38d46d18d53030a08a481f4765840e187c112822f207e35240c28d408e9b005403b806d017600fc020888b111a228c0ea8ec305820b1c6fb8d7b1bbe0e340b58de88da7176c020803d224a174c1be8ebf06ca1b2436988c511ca22844bf8207055207547d9861f0d3a207440d88150fea202c412874d0eca208c12d912706011b4e2ed807b003201b403c8041007a44940ec85d306fa3afc34e8017024e1b2430486750fd220c445786d311cd20c634e801500ee01b405d836500820aa40d88e8b1062232430f89730d5225ac0908e391b0a0e1c1288e3692e719d430485990d92448441287f71046194c37884ab0aca157c4b590c712e520c60ea883c8eb319d430485990d921f443ac88150b5e0b3c26586d88fd319d4304869d0ba61b2444588a30da7187c0ea86d30b3220743f0c7f50fc616f2386c67503a31824019c6c90da5006e020803d224a0df475f801700f201b4093801500ee02ec03d801903b21b2401f80330036010c03e89071062234c45888911212182433a861f069a081c0d886991d1607443f4862711f60f7c05b8da71b5636146d68d7907120e1409983e70fc21c346d247e986ca010489087e9104a32a46438823224f061437847e98b320d9489088250fd2208c2fc86f1080e15942b38607120223ec19b8fa29d7f005c03c806d024e005403b80bb00f600640ec8041119e23c44c48913115a26441a681b103aa3a2e75f8e351b460e240b58e8aa24b0a7c1088242a2471a9487e51218b321f442d4511f9d9638e41798ebe8e8b1fd43a2511d9db2383c1628f30a23700f4021849f08a14466313849508f91b5636486d49f57082c7d550af8506095a81ec627092a18fa817c6d3205e42ba3cdc7f50f3524f630485990cf21b2401e8043126240f4467820b05560c7c2038773104a1f4440a85a70db214f4212844f12791c1e3838772a22f1b2483186d28a2b132428a44eb89d619a281ec931119e082c155831f0c3640f287dc03f008243ea88ac58b0335444e366820b06ce0c7a888c82f20c1)) (q (ReplayFast.packedGroup 6 0x1b7a837c6ad1fe5418e1aa8ff0a0b710642a68532a093038406050478c6241fa81fc50b1f1140e6075819aa06f1c0c2be4fc58a823f12817c54b0a6540ae6d0816d1b1d40a60fc81cc85370a7414d808aa03b03fc09350198c224192809c6710a1a1ad2808c70f0eae0a2a805c60f0a864192259c4fb09f212cc09350098c1241927fdc3b90b4d3fae30486d89fcb082c1934fdd8d4a3f1a7edc0df01813f5e10387d488ef17f423b4f9b9f361f7a7e3c6310de53eee28486b49f5719f4890445b8c42116a6d4c6c921e9369e365903e8a531b242944da58d923faa6bcc6c91f75353633e8fc69a8301346d3428f851e3692412c59d1a8120662cd90dc902712948744811807a4072405c03d202120261b98d7890071a7c84e480180a63f723ffc36b1fad1ff63658da88f3b166c3ce47f58d9635323b2c65f0ec91fce3668faa8fdf166c87b47ed83fe402a191c6cd064504a602781288fbb0d9c81c47cd8d961f322e0c59b0b8116fe2cd85be8b4f16642d3410d806e04322ddc59b0b7506d601c81b4836700e40d943bd80760ef21ddc03b07750efe01d83be814b00d405240a7806a029a091c0470245044601b811083af01240eb4113806e044a087c037021d0f4602583d08ddb1b2c37645bd8b3616f23e9c8190fa51f3e41287ee8f5f20943ee47a5904a1eba3b0c8250ec11e1e3f987868e771fcc39d47178fe61c5a3aac7f30ea91e363f987a48f0b1fcc3c6478190061e12395c8030e551c8640187208ed31e043b4475f8f021d7a3a3c7810e8d1ede3e787b68f5b1f3c3d647958f9e1e52397c7cf0e5d1f563fa87ec8f8f202c404475b90161d6a3d5c80b0f551f1640587d48eff1dfc3e2478b8efe1e2a3e0c77f0f811e9e3bf87a68f1f1dfc3c7477d8f8e1df23abc7c70ead1cf63e3873c8f07204c3c140139022004a39fc8110e7d194e40086528fef1ffc32947f18ffa194a3f7c7f70ca517e63f885f88e231fbc2fc406b8e2201aa387c70f00d51c26384806a9f670ee4305867b086e028c12381ad0b5d3e6641786f09f2f1b2c83a431f8d9a0c7a193c6cd064d0c863668320864b1b3419246d18d921b4236cc6c90db11b5e36486d69f271b247cc46f18d961bc22d4c5990b5116b62cc85ac8b5716642d545af8b3216ba77bc0531fb5119e02984669de7013c81b4eeb809a428a439c48f10e53b0610690c0870318cc1c0426583e6099275fc1f1205102ae07280aa9d17013c8374e398c3a412271bc1f1203137ee01f90129bef07dc8044115807e04520ecc05103b1076e02881da83bb01440ee41e180a207821f0c05307c10f7e02983de87bb014c1ee43e380a60f8a0efc05103bd071e02081c6816300f405840ad807a02b20d5c5a303550ece2d083b2823700fc08d4117807e045a05fc04d017d030e02680c28b9b167c2e64de9807e3f92095c04f025504be027812e825b013c09640c1809a030205dc04d017502f602680bc815f00f405740b3807a02ca08cc03f0231049e0278126823b00fc08e41c5808207120e6c0410399072602081c8839701040e543c580860f121e1c04307850f2602183c8878f010c1e343cb80860f2a6efc6c91f6516de2ce85b69b4701346d147eb80821faa6d6c05120b536ae11482251aad36a61bc85651a991bf620c860680271bf40094da78176026c04e860687630f842d083b10cd112c625884b30061145609e803b0a291e7630b85bc88c31b2c30e84610de23e4c3ce4da381c211a46d14da5841a0384073827b1ffe090a233c4671fb5368e04e80bc9b0b0134028827a9af3187c2b380b71fda40ac12d4d538ace159461942318c1a06c41184927924e014c27d4d4d8c361a643784d418b46180c0e4824298d716642cd8c6a99531024241846096830a8403649899b96094478049738c3e185c5a049278d5213ec27e83b107bd248e2cb891d8a42435a478c14b02921b1a439c627081e11ea411ce8d1bd60b1474f47eb80e600840e4474d9b923d9422b8f6083a3189c247863e80db189c24c863e803701f403d8041007e01dc03c88810036174c03681d1068a25cc369c31305c1074603e807b00ee01e400d85d300da3fdc88588810bb61b4c34290fb054e07443a68925120e25fc4c487d784120dac81d877b8ef61e04888474d8c223fdc364874d041222143eb8371063d1f5e33a87078d921c1a3b9c815104a1dcc858474d80fa01ec03b807900da21420e8c5db1146224c45088ad112219d40e846d380fa01ec03b80790036174c0368ff71102176c36986110e9a2494472890712fe2624104867906d61faa3a6c07700f601e42e9807d1ff60a5c314863f00da3fdc4398279040a181441188f10fae234c1b5874c8faf19d42cc86110d9206c415587d70b5244841b587d5104a242440587730fee1a6440d891d064923c633a85990c221b2448988f113220aa435081b10b5244843ea882510161dcc3fb881b1f2e247632986d902b612ac29e853890e719d430885d3052e18a431f8ff70d920d9443988238cea166430888d5124e24c449188f50362185c24a85a9123a1f442b3882510463fb2491c6750b32184446a89271262248c0d8855f0b52429449ecf950fa11d3630886c90cea1d34439c2090fae23c447387eb8c2e20c23ebc20903620aac6a691208e9b01043eb88d48da701f403d807700f2) (ReplayFast.packedGroup 6 0x4b0695886b8a2731b744e9475181a20a1c05290db0ea1448635a91390b751b762a686e321ea1a1c4e68689137a196495883450dba0d7c1aa92c1134227043068209036244847ec8325259b056c29a52cb8e9e17cc18f52c98eb61f1c3fd82cb258f12f435c52c58a361652961c62520fd1fc63ea87f0a5830d741aa89bd0556270295fc5a708664af63ca87d8a57707f40e652b987fe0f2a95bc2a90f9d4ace15489be90330f3c40c52b1a5664ac44de52b3a56647544e952b584120c7a959c677138d4ac633f89c6a55f08244d052ad8482091c14e80aca55710741e252a9876a113a7dec3771f794a9e33082e2a5430abc95052a5882641e4227844901ce400a951c15d25433f24171814f022d4a7e0e18240a53b1f4c403529b9f2a1d3a94cc249048a06e41098030a52f1a744df5295927a16a2949c679069200ca948cfbf0dd14a3e1bb89bea51b056c193528ba50e271a944c4af0cd14a1e2a086770da14a163f081d50fce1da418052838bca006c045511581d64452940c6c10d7e19a2092c02b004a0494914527f858a06ca93ec103020219a293dc09101b6400c056924b0176103c31a91cea4f317f42255277856a086c1a05275821a0c243b88724a4e7053408b473f829207d418d41d78e7e075c12580baa4e3054c06e9094a4df18dc3034acb8d8a10142db85e68eaf161431f447d8d1616da23bc47708f90a26387875705111e2e2bd8f888e370eec3c5871a87c70fe41f14ac38bfa113255ecac30a1a142c55e4ac39586141c565526d81fe3bca935c101068149a6090920b1cbd499e3028240a4cb0c3c1cc46e58d121b92931c43d0c0d498609e80f309be048a92fd0b30fe149762da83c68e7b041433447198b660722034c1f103b1019e033806500d206cc39e87250e32496e086800b01494966278812aa4af03e408b52558d8a0c6a929c0f5021d494604980aca49f1cf4392524d8d5a1bd2925c09101b602f2375cf951fb21baa924c6470c9e491e3a792459f620c7a921c0952483039c056523f83f2072291ec6770a821b5284ac043212948ee1f8857b01ae433291cc5b5079548de25784fca46b17a43a752338d7248c63e78804a45f43cc2d3464b8c960c7a916c4c7021d48ae3088677006548a625884fc852b1a6414a9060a44f198433384fca44b082c12c5223833e06ca910c23d038d487e33a9064a43b010c01e844aa4370754404521982a2047290bc211067d48560aa85270106066a909c3551f96084432d8340a4230adc1a0520f8e021b52906c0e30165482e0a3812ca413037406052078c3e1bc2902c75b0595480e3cb8790a40319b436a51ff895a46ca880c677220147f6283857ea39b182c8e651fb8e2e1c8a8fcc6910dd947de07f812aa3eb0aa417f51f382420bfa8f8c5ff068547be34891c29b4f187c6d351ed836219f42d451eb86ee1f328f4c2a90ff5479e1bc86eca3cb0de48ee51e38c961bc28f0c6090da1477e1a487f2a3bb187c377517186a645c28edc6890dc147661be835522fe1b828ebc0e903354756344835d0dc1474e2f786d8a3a3083413e51cf841a181a8e6c3b90b5d472e0e182e8a3930cc433451c783aa427a8e2c4170c0d441e3459106a3871b448e0c7010dd946e628c91b8a2c31abc334462d8c5a45828d3c6790c22469a8dfc1d505f946f630886d0a377185c8d288291fd9467e1bd919ea3731aa48d751b78c3a3fb28dac6a5235d46ce090850909cd46c62f586d8a35f1a1418986c6a35b04841e784e88feb1fd48d5d04d0fc146a635090b583aa1f8485a82fca34f0d3436c51a58b361a843fd51a3855e0cf27ebc6211fad468610e833ea33f085c8ad519d84120d2c858519b8f8e1ae28ccc0b70c4209628cbc7cf10294656156909ea32707547804ca9816e1884654514ba296139a8c8c2f30d71463e09086a320bb12b482e518d8cda428a7e0c6851f81462e3028244a3130ab41905187829604b28c2c0e30895460e0fa81dea3030204042819aa2ff195432d86f50bfe0cea855c15f02ba0cdc855517d855e0b928bdc147024d16062af861d1f2e120c2c08ca8a2f3070c2db51778c6a181a8bac3030d7145ce25684cea2e3084419d458182e216028b7c2af0cd145b630486750da145ae04d80c2a2d308448ad5167812a400a8b2c1b90481458e0a9808aa05f104c817516187b611d28afc6770d36141c8aec7c90afd456e1a8901ea24f1aac31586f28f970dec893441b8836139a3e4c7cb0f921bfc7ca91598da217a437451578cf612b48605155816e372a8a9c6b906060e728a8c5050d69453e3808032a29b1eb440f50378a86428c2419037103d452e3db87f6a293058c72a5147a17211928a2c1f703b10f560438fa307aa145c80e84faa287132470f51418cee428a89fd01d0a7544f634386dea277350423c51398f5e201289bc5070a8219dc25684e50da21bfc3d85135813202ea899c6ff100d44c607f912f8292049a896c66f0d6d44ae13e827f042a0772894c14f0231449e10b833aa22302640614ffb8c163fea883c1c305c51e0e3c183baa203184436c50fb87723de287bc68721eb153436f50e9813202f286ec0ff02c1435e246840f08e9435634f8295a1aa20aa149c2950526022a86ad0b30fdd431e1bf86330df143062d384cf0f5a1f62851c543213b183c36850758a9e))) (q (q (ReplayFast.packedGroup 6 0x43c3dd8510a69b054408b4fe381063f8a0dac1e5033e06d29a5c44f09514d2601d83ef21250b7616e8cbca68f195c7e553458fa61f7a9a0c6032681327664c8cd319f20b1c64e53438192323a9a0c247247e091299fc2c30276043299ec2c724454cee06d9339812202ea99bc041007a091a996c6030cca16742d18657048a09042d8932ca66b033c999c08f014948fe2ce85a3247d4cc60a8852ca65f03640658c8ea65b0b940e4532b828a4ca607b811699334ca464f82c119314ca616182c519a94c9e22280aca64b00ec01c8cd68227044c3844c7d819e035c63e525b8e161c2438a871f24b5044e38f811285b30b6498c53238cae1b8205fc091017d4c860ab83f70a594c7e07a8514a63b1f543bc8324a63703e408d53198b3a168c39f531587e24c4e06a9010a4b3197433184fca18310142f3508d8b3a168c0fe81c8a02b182c1dc90c09bef347c2648d3485430a8431f482580ee020407380ed1049374612882889a5f210c423808a9a4b34d4696857b199d16c601f85b0997b053c08e4c2d9f5e0c823bdc36f0ef61fca4b0c1dd04f1237e0ea89f8906b0bac13c478781ce12a23c2c56718591cfe0fd81c88d87349469784df197916c607c80932095001602380051b1d0efe3c287be8777052c92c400987ee14aa002d3130096374498a80051b9e16c498b4005a11a360498a804b1ba237dc2788dd71bb6136498980491b6a132441a800511be00241df85a505d636bc1628dbd0d861cfa004c04f0ae215bc6d08dd3028e03ac045901503e236f41628dae800b132426c8009000a015c02c82bb0d1204444b087230e4e1e1c3e083bb0a2210842a185690aa63762846d3150096374498980491b6a37a4342868b03ee423298bc3a9078d4c5602583f91ba10efe004805700b214441df87870f7d13de20c847a89eb13d427b8668a62701246da804b1ba232546fb84f509ee19a493e81a9262607740428126a627012c6e880490b9636d2988d27d025d37de0248db5009637dc6e8530f83ea0772095c0f7028a04aa980c1a103894bb60729002a5670ad410d833aa52345142e651e183fa16da8c2c15f2341454e07580ed073d44de07280ed0895420607591849a9b128c071844c8f13143434892910afd139606e9134877b47844e492ff13aa15948f089c90d3635344e986c92562271c25683bd068a0d4c1a889a1137a18449159303103617c495943bda3c2272441e883f077a3e444df8e8b21010ef68f089c90d3635344e989c7256214f41de854b13864bb430789d123861b44284836510363e243e3858722a50ef68f089c90d3635344e992b10a7a1f244e3831d1396154c8af8fc50a0e10842098481077a139471c86e9138a17a430a913708e913968f089c90d3620a43d9816d20b90ef6256869b0d921bb48e18829104e17ac30486110f561ecc37f87f9099e134427286d507da0e941de82bd069e1df43c44d4da3c2272436e91d906aa1b844e589d51fe21a0434486e32602157c34d89cd13a226f44e383651a9a1bb2984c4130a9614da827c667209d4c168cd8828a5ff0df483952ed8dba274c36491e113924ac441e883f25da148429190c5138e12b42e985e50d8a1afc4e7808b210e06644ea83a306a226fc4de8565055246ea976d2ff0dba274c958883d107e4b8c25384a5092a3fbc94789c5032e174c31e85910746273c29e834525d3186440192ed0db14b8e2ca819703324b862f1928f8bca022a945c5190d524a2c25384a51fde1b1c32c85d308ce13e2945c5fd0b2a18fc0cb9304a3c34a2c4e591e1138a125483689d5261e274c25792e9205e10644e1862d0c1e273c30b928ea3c34a2c4e584af25c6478294bc12709f5478698789d320da27548f089cf095e4a2c4e592b1205e270c30786d1102a3e542b390a4a3c312bc83689d50c3a4a2c4e5930f13a6271c97091e1102a3e542b39296a3c34ac48f085cf13994bf62b386e8a5bb103c247862ca51741b44ea855f261e274c94589d1138e4b7440a8f95214a4c2296ec5412562478497e528ba0da27549588691251620a43e392dca51741b44ea855f26221bfc348930f13a61ba42f4928aa6231a44958880725b94c3e98792c313a94c3e987930d13a14c3e1aa86910d661b744e5855f261e429437489cf0c3a27142ea86e107b61abc32c92e50a06052c296530fa60e26f43708687139a271c6a686e2a61b1a0496f530ba1f216a2984c5d3139d4b060d685a89a9b1b744e5850d0d2220ac41490f90f561f1c9608d4d0a9e270a983c35923b54c162f190c4a607453c3745301939613641aa86e1213247547f88681043608444de89cd13a214940e589a10362142c77352ff8dba274c30492fd8bb62732401c59b10054bee34086e0a26f0f3489b52f98da24bde89986b4a5674acc3fd52f58d5a1bda979c02b03b14bc63409074a5df052409652ed8f5e2052975c07f024d413e29d841f209d4ba634786990d221a6c4e789d113920f6c28c92e7895e13e2947c9c70dba274c95884af251d4b961ed86af09f14a5e94b86e88e671c2c39952e3a5c2271a947d2e10da220547ca928f0e9d4b8636e89d30a8a40bc4e152dda5ba1ad296fc3550dc14b7628689c6a2873dec8a18f88a5b70df437a52d9876a169a96bc82925ab1f1c35a52d3a16e20bc3a752d1883211d2967d29d0b51) (ReplayFast.packedGroup 6 0x508e5378a5328431a5428486b887b3014c1ec8030a83f0224295541d84f209dc31a90e8a27717fc301860522753fd67fa8532a8370284049844ca83309149b282769dd709149b291d08503167430384190826107c20e828107864c042db428184f23bac1405417a03650567798502a8270ffc8f054119f9e413c1a151e18b6e47840e2540fa166170aa06c627081e21cc23a9359262e112aa05c0930161502614f863ea80f075417e8257280b40b43b354039dc208bc6b252a78caa4a9a8b2c20f22c9500610b901ea7ff4444061809b06814ff6977812d028a0b929fdc29104824fe60d693f4a7ef104c85553f58c1219d42d450538cce0acc829853aa7e7106485553f1896a107429953ef8826405a7fac6630c0d12862508ff4a7db1dcc01953eb869626b29f4c62708f54f9e1088240a63b1b3498e53e58d4a1bd29f1d14f278f20542f993c6a7c30fe41ee53df80661c048f553dd9bbe1c048f25071883241c2708c61f0ace02dc70886f0a7b712bc81753d5868e4f529ecc7471041453e8a7874ea1cf129487353d7a52642b48ef52b585560d1c95a53d58556082418f87790eee1d143ad867d036208c4164828306060e6a9e9c30527a31a5c35b52838bc64a0a7cec6cb1f3949d609d9274a477050491d51b38d4646ca8ddc6cb23750ec602983b0a5a71a7496951738cee45ca9c5c6912715049603c81249597080c56552858d424a12924c5f1249147fe35191fea79b0ab49e650d1809e43429a9c13b26a54e4620e9390a67b079499e5115829a4452938c20324e149fe0f6927ea76f157c8f5512d8d2644b2654c55d19514df60fe937c88d70fe4235471983fa1c629aec1fb26b949561019254a6f707dc9bd522383ca488a401c619100548860fc9220a36f159c8db479d8d321e723f7c6990fdd1f7636687dc93830ef44e040db81b64eda9acc09126b14f3e0a69256800b0114002531787e64c5a05fc0db017d45e6345917888cf0fd42334ebf83423afa71bc0411c6d4b4e1b592d320754f36104836b063d3e762cd8f9d20c14e9e15993a6a797473c21f82428f7704f43dd53c9a16e208436a53c79fb20c7a845c37d21154f162a786e2a78717a42f79246a783111431f53bf880a14b29dec7e1189102be1e28029015d4eee0fc81c485bb053c16e53b981ce02ca9bec3ff26f90b7616e82daa76f0244925863501750efe26d856f276e0efc28853b789b611541e853b5808e04e4385523987fe48e2916c0f5027a48b29d9c0e527194ec606f9134a04b40940ca53af81ce111492853ad80460f1a9d5c5ff04811cd63aa8734a7531aa428145c58142027c303446b8b8a11ac1ef538581ce4e129d3c2b100614e9601781c680d30684034400f8c4e003a9d1cf8d21a7057401850d1828e434a180c2ad0602434418f53a185620acc20b539f881e21cc9cec25f2737037c6a051738a8a45ca9ccc409086549a632c865f0d8d1d9627d86a90eca13e290ac5a10b3e198c32e84f904ff0fd41ef427784fe17fc13b40fd81fa28f407e9393242a296c9348a590a7a4e2443585330cb2197c9cc81530d8d3ef62b28fbca73341dc8c09398a4d303f49cd8a4927264854284926913f14e6e07e853d272640ca9ccc19b26ae03ac2265395869628329c9ca5b08264e2290ac1550336038c075853d14b611349c44e5da1f216ba07ed3950a8203f429e853f144e394620990329c234e4c0c64de3828e4072266c61d0abe1ba207ed3950a8203f4538855f0a7e289c209853d242a294428384cd1a9a066c0a38e5c899b4e542a08a510242280207ec53d272a150429f8a27082603f481992152732133265dc0dd21d113362a08a510ab2141c2568a010d46048482e87b10f6e384450a920b1ca2378c65b8cbb06e613344e987f9233e0aa44f54e118d9a0da41568d171c2213343fb5399a06629442ac837d06fe280450a89d30d460484366905d0f623ebc3ee939782b614da9cac53d148a150c50d8413272a40cc90a939707120e341be8a0913ea40cc51d812124d2142c52186a5236a1b1c4ef8659069214e47458e4ea72f43f44fa86ad1476485489192690a16290a9cac53d0a86286c2098193148e157c29b853302b612bc51d89f51f7b47ac7de93938e5e20b285fc297217d03f60a6811724ae03f429c5391805200b425a81610a714e3e071938d8126400a9c5c66d26054e2651e8545143d424e7ca8e388e7b424c3df8512820f041c39e408d811a031c0535263a4c602b29c3c3f508da0f729c2c44301594c9e0739326a707023c9b553818b0e0554296537f82aa4d5a9bec5b50bcd49560ab9254a6f7172c0ee537987fe0f1a9bbc3f907c14dd60ab86c5080a14aa9b9c0e301594dc60719002a6df0ea41f983c2a6db0ff4293536b81a610b40535369811e029a37dc6ad0df54d9e101808a8e631cc40ca53658122036c056536383fa401a9b0c6310df14d360499004a04303e49a64015802a007404542dba042045a169c2db05a619a29afc431014d4d7616981c8a6b7080c2f34097812a025c303525d87fe4972980c1f126014d6606d9002a6af00f4071808a88d311a423786068df718c437d53558cda00ca239c3ad079109ae23884730c0d097e12f826b0c0d4d4e07a82c5021916ce2d982eaa6a30124387c70f0ee20c229a7c08301020f1c01781c88f77)) (q (ReplayFast.packedGroup 6 0x18342cc84090fe12ae62579507141a0dac311859f09724754359940f163a54342e792b92a120a0c14f82a3273607346e18b69186a2ae418293d503620e447664dc386d6370c1b591b71056209c8168faf256a29f405b92249b872b945bf8b63016e0ee46e155098c4618fc2ea85d72a1212a2a86c6230b3e104c2a7900d0a721b8c04f835f043e542e0158160aa0f12e435991d5052e188c31f85d72a12175431182970c7e503ca8384a8aa1301fc075831b0741541e31185cf0b3e104c2a7900f10234e44408550582964efaa81c56523fd54065ca940f236e2f8aa07c4af29ce3e8a25cc4b9281e0da44fc54fd851e53daa07d07329f91ed6a0787b4a9fb2e5425c837717f952ee84e87011c71474e257853b2976408a25cc4b925ea474a25cc4b923a71acc2928f6b237f142452444b993f212e45064d799f5e1bfc8e9831e8973296c68d82ad0d2e1b3433894ef14ba26c4a7e829f14ae4184414882721c61f1c8d28faf0dfe12e4a578d79143e0d14a41839b13960c0c8df54c39ab21f72a5dc4130aa512e633884b929861ae418194baa9ff27e434b8a5d29fb53f42a9949b1f7253fc30e8a2ea9fb0ab4a7786230b3e104c806820529fa53fc96e861d163a520c55c54ff8e9e209c37f85cf290953f629e8fb90a6e28bc0ad861d0ffd53ee13b81f7225553e61a6914ea437081c90d54f7880612a2a7ac4b90ff553ae33894eaa98f082ca6354f3895a465aa78c20d253d315635985250b36345c2848c54a97f1acc62b8525297d53be104834b296e42b418f54ed8d9a08246f5c4091bd553ae25685091a2e1feaa74c6711ff5539e35783db25ca49b428154e58be60c9aa71c1f703bd538636487f90ff6209c40d9234a3c3478401854df853e0742a06c48f281951ce3389472a9bb1b3433889e314920aaca39c4ad28e5536e0499372a9b30aac16754d78f8e19c435a510da21a0b3aa6ac3790e9d204614b86290c7e4de42518811089d13d6313848f09ea4c5c22454d386e24ad2844c297211153461558691248f0dbc30f820b248d533e2e28160a99b3f643e854cb868e3fa2a64cfaf2569531e310840920b13fa668b8fe8a93f0d2ca4f9100a98b0a7c1cf54c3a7c6278aa60c5ff04894e2e30f938aa46b48d436854bf8a123daaa5ec6d10c2226c2a5dc0fd13620d6c1ce52fd8c3a4bf2a5cd15125c950862cd94208b87185c2e14759869608243088758a7c70dc41a482ab27864f8c949532189fa4c8428154b7869648aa9e4c349279152d61559197252552ce06e80bca963083431a54af8a8a4272a56c8290f9952a659c8545295152ae81985fd20fd52a63388b3916664274a48881aa94f17f47d054a5a77250c431f54a3943e0ee452a54a184124fb2a4fd0ad0645527663485671871472ea1591caa9374e2452d54998aa63ee2a4bc041007e0ba2a4ad4530eed524e0ad8fa2a92319c43e28ffaa91f0f6c94854438c3e453a7d9c79321f2166430594431f6552361dc8b7ea91718743a754818d965202327c6cd1f5e193aa44c61f0e9d3a1665e8e1a89eb123c27a8e669cbf3adc72f81631d091e162b28784963b187c58e54878c3e4a6e94d8814a90b296c8b68a54a90718a480752cb8eee4b2aa40d2490ca61fec85b92cb90524b2a924c5f524912c7630e8b1ca7934f243f9547f9b8205cc752520fa41e1d3a83ec62920f951f67a88f490992383a8e7c629239d4e7e9cf81d0a8f7057c0ae904aa8f31f1c7dd5477a592206aa3acf571b820614727534b896e0582327c64f0ff14aa605b85631ba9441e03e8043007a01dc9a5921c9ccf123c7334e4d891e103c2254c1b8da245b43078c1a85bb393416e910687b30f6494840a381464aa295bc697256d51ce34a9231a4623eeaa38d347239d51be1fe83ca9fc33f849cc542b808601042db51cba856472aa36c17b05fd51ae2049446a8d3127c2a584130899519e2a28a28a8cb1ad426285a6a8c71b543af882089eb4d6423c410980a612c427a8108a8c318043344da5855a19dc6d250538562414aa22c6770d9212b4a22464f8bea193c18f545f883214da6d2c4ad1b49517628c86a9246d516e1dc9398a3e71a8c8f9545988121f526d2c6a31b49515e02880530b995156a29881b0da9514e34b82a92591076e0d081daa8a31514502544f81ea0432a26c03700761352a22c59b2889512e30685a6a893133c3d687f6a88f166c30c87d4a843186482c51e1805e0f048f04fbb8ce23eea37ec671284118d631a86fca83318d423a4fbb8d2a3eea775c20d28323bac75f8240a88b1a7c3fd5443840a1f52964c67125914f2e1fe83c2a3d3181412343ab841a0eac106859d22f2070c9e543ab8b3a45e41d591e8a883010401e8248a397472c23e543f805200b40b051e9a2f2472e1ff83c29ccf103c2264e4d8d16472a716c1c705cd38ae34b91e8886f102421b4deb8c261f526cecd9d030a38b26c4cdeb1c9a05cc6c44deb82de05ac6df4ddd9cce3a7c0bd8e2a9aef37746f581851aed50f60a79256a87708441578357068150e610b833ea09f3f3c8278340a86f197c29d443f887e181a72ec3b90c163972a1ac09701594ab69568093048d50ce3e787d087570eac303543181ca02caa17c3ab079150b61fe83c6a85706f40185413a3c2504c1e1542987560f0aa13c09725d9509603587a7090d) (ReplayFast.packedGroup 6 0x18a432b8659201a086429d8629052e08540b08017003e18fc20188c0842b195c31485a50b8a4034a418161042a03e4170910783fa071a84dc50922ad42663f0934529d1425e313939ea0331abca474cb78f621fe46488129196d3bf620c94371f8d394e080812e9c572fc418f4c578c3a46dca76882a98ab0d2c8ce8bf1a15a1b625b4d4e10bd617c494d86d09623315c0e583651622540c62b4b35aa062c462b287b3295917d63648671060a0d2494993ed103617d4a294ad1855a056c74587dd196e3f9a564d4af0e022e0255ccbd717e21514307856523850b263ad82c88ca70d2432944b9808600f47269106839727e425c92ff039525d68ff8a488397072c52e42f9855e4a8a0e5c97509720be4359835525664a343708ff12132196c0e5821d042e0cf498d83bd06ea3d1c7708e15058e2a34a01822525da3c524bac4b9260e0be2461d50315912306188830f218a022c251863e865f16648cb916c85f312e452e8ab9118212e44618353068a2ae417c8a5d065e173c60d48c3865e2ae417c8a5d0972230c108829f048a31541cf48c38972230c15b815d0679230e1bb84b9230a4acc2e781e11e02230c4ba865b285647824bac3770972461495986970ce22b445888b69297d230e4ba81d511852c4625c918525661a5c3388ad116d229f4a5e4ad18a7a2c4402192a4957312e419782170b3a0a5c314907d04fa368c31f42f98972467c1978b3505f10cbe25c8a5d15a20cbc460d49b0aa60ef41ba8f6c865f12e47158353068a230452e8ad10d661a3455c83771836346c31187d7065e4032715ca5d15a2458455c4ad195a2526c2a9909a95a32b4425c4c55873602a4597c15303352b4614b92309183297425c835115a223049244ad18972467c55c4a7d8d2e206c40a87b31f2a2e04a818b2e918312e41a882af067a057480f85ff230a4acc8b4919f0d2e19c4728853d22ce230217cca5d0972467c1a8868b055e0cf40ae92a100d23a2c8c292b322d2167434b86710d661b2c568949b0aa6173c3588a7d22de0dd45c084ab18aa394c77e82f9104d2b462e78ad098371a5c1de8375170220a441386ff18362e0c18282a92735306e91589b096f7481440d4b69a30a4acc19d85ff11822e0441386ff297a296a460c8c116d229f259aca5d09720d4434582af067a0574959859d0fae07848c291690d2e19c4568949b0aa629f41ba8efd03aa295a568c68b28560abc5888a7d170220ac41390b30dfe2b448de8b338fc23192568c7e115a129f659c8a7d166a0ddc80c4b118a7a4a941e0886b00612ae65888ab929352c4634b922509712ae65888697097214f41de837517022ae441487b308261b2c3388b7b0a6612ac7154b118d2e12e43388351055e0cf474591bf2936154c59988151f2a2e04a548b1096672ccc60d8375212e315a8dfc4b922d21acc292940d077a1e141ba91bf1ed148c6209923096f7540c5bd52498aa612e4257901f0c0a14ca918c2170c52361413c907d0b46167c33281dd068601eca3d516188261a5c25c92b3230a48c491284130d2e14f41de8fb90a6e2e04883815d105642cc8b0862316d148c63e5866520f948961de91679702209c37f948496672ce48b68b32a2c30ef47f4c7e114ad2e061ba948896d31abc1ec4ae58ce248c2567c28d29e11f5e25791608ca70c141b582ad0d221b34965924928a512e64fc84b9141a1f5c5b486b3251a194c8ea869715ca0c145678ff105020d144e582ad06ce1fcc9cd8776959f283434b84b90fae2da452e92f506d22b3a5b4d07514ba195487e4ae5a0e62e123ebc9f90d221acc25c928d0ca6475450682ad06d61f5c9128acf1fe20d14572830527aa0a0634391d50c522e042ee84b505020854a094ae58d661494366867116f62a34256850904123fa2567ca0d0d6612e4946865323aa2b3c95c91668faf28341b582ad0d221acc25c928d0ca612bc5b48ae51fe20d143eb830517024f569cd8777256a1fcc53e539ba1c60bf452b81d513952e0634391d5052e18a431f94fb0bba368c140853b042a50fca0947d79fe20d14359928d23aa2e043eb8a8c982b08249694ae589722834348836b0d664a343298ae5159f3054567528da3aa0d7c14f839f0736054c629c20306352b3e18282ad18a6317c5678b33256a345e0ea877721c60bf2629c305055a1b342cc8c53256a0d1ca4a4c5395a242d453e4c15852e18a431f84030bce4d6c8c083a095cb12e45068b69095e0dac156865323aa2e045bf8b6329d21f443d78fd90f3a1f840e78ae5052e18a431f827704f2368c102928d0a752da625784130a9e14ca329d0bd14ba194c4fc4ab98d6614942cc8d170a12314a329cab90c46167c25c86530832181c1028b690b9e1acc2928a0d06d60ab434886cd25724e6c3bb94eb18294e6e20c8a0d06d60ab425c903b064e0d140ad86e10cb214ea60acc1518a60ee47ae51678d6614945bd8b6316fe14241dc8f5896d3153c24781d11cce50243f8c2a522cd194e55c84b923aa283491285cf0d66542414b8b1d053e0dac15686910ce21fc432984ad15922cbc1a392468ca71acc29282ad0d9a19c43298c5316662b3c284820b2995194e15686528fe32dec5b484ad0fe1489625c8dc38826153c84190748ca71b342cc87cf0ca61f4485b8ffb256a2aba3f8c6cd15ca2a345bf8b630416)))) (q (q (q (ReplayFast.packedGroup 6 0x20e441d89a905c252bc0d681c1103a39744d9497ba7b60ab41b594ef0ce21a5c3298ac912f6276ca578815207a3e54a4589dc95930a7c14b89a9159226824bdc2ad06d653bc34b86e707460e7c1818311061e25ec599838292f719c441c883b1352439ca578595103614148cd497192e225ea588c54b16212f8e106827a92f725e4528497192e20dac408897b052e0a8c1528c53032e0e3c5f14c5385461acc6298cb70635314e3738ad092f725c440886b319fe065c6298199032e4f6c373867116722ccc05982ad13d626e4182834712f635747848777044e0b2267fc81112e20e7c1d186e7070633fc65b8b33137132de0a48cb69a334d9413d4cff8d660e8c181836b055a1a5c4bd877721c60bfc08f8c53196f12bc043851b09f6165427e84950d5e2004a1f83de92fb020403f831a92e325f44b84c65895a2942630c979159925c61b58970987308d43034c1b895e439c04594090a2e0fe42fe913f09f52f8e440888313a6022c1ea80c1118228da0e0c1c1183525f64088be312fa30e414f89b898731a5c3738b3906060dac15683831ede0e7c0cc903d0182372c61c90e310522e043a78c578c3a2c8a61cc18505fd25f69ed8221187250c41b586e7070634647a3940300d2289c4e98f0118ae07544be4c39a7b60dac373838304423d1c1cf8f15241a08a46b24c1d87060e7a5f1c81117c60a5c4dc8c1d06222cca61bc5671ef530761d1819716670834a208629211209046c28b3297c70a5c4088be307460c4418788811106306e873908897c72f8c30b861d12f92f8e10487ff02b62dfe811858921112ce61c1839a966707f48734b1d8b36497c3f04b11893e164a3b0c36b055a201c4028faf1f2a1d84193946d21752b461d18ab9873a0a5c1c14a7d8b320ee4a24497d94d2503c51b497b86d64ad44f5497986ee2cd24bbc6710d6627b4182942292eb08441224971966a2942461c6af09f9230605b85671b91219e5ec854517fd204600989f88faf0c148fa45f5a94e41fa27ac68b2395118e18286cd0bea17bc2f5949521610cae9e1914e850b20542f98fd92075072e20784f480270cac00990630656004c0e5828506fe47547f88345070a4b0c35985250d2e072c1b28671141a272c4f18a490d9a0ab43f98305095a14243bb8cff0ff50f6608582e08027004c0e583d908c51e7e14f929e88c7072c142837f0c4a41fc35985250d2e19c452d8a0d1396292436482ad095a14240908ad11dfa28bc05b8563196e25d2206cffb095a50ca205c20b1c550cae00981cb07b20cac009869703960d945068a5d055a0dfc4e591d513c60c1485a912714ad0cae00981cb06560f661be8a5c8657072c142837f0c4a41fc35985250d2e19c452d8a0d1396295452486c9055a1664256850902421fdc56887b71dfa47fc2b18a2e850b004c52e42198b3e1f5a009c01304320d540e5837b0dc63fc429e854f0d96272c52a94a3143e187c2cc860b2132426c5248285236e10244158fd71f6626c217cc1c322f2111c12442198026072c8ea869706ca08643a785f105f20caa1d5d0830dbd0caea6e8a0c85f3072c1b286970e9e1874830828594ae503c51742198026475433888290f8e4f4c4f142158c5241d4209854f0cae1a1ca38881083a750ec0e1868b05f1004e0e581d306f6004c2a986970ce208541428c1d16722e0441590f9216653a410c8c60842b1a5c0e58365102a29f47ca874f1f722c720e9ca5b00261b9c0e583650d2e19c414288151f2a1d3c30e85f30f9a41847ec855303a6085455c8785055a0c9c20c9396842b3ee410a8c36850b52bc50f421583960d94a7f85cf17ed074ea4d869703960d94338916d0c123fd440a91c31f2a159452486e703960d94a7f95008027004c0e5821506f61a5c0e98b3918c22e0441590b30433173c59941d3839608541bd81d30826004c0e582150d2e08645c08829104e1ecc37f82850756189c247832b243a1674332860312e24fcc1a043ab8d2e2e0441487b30f0a25d2195c1cb0ce24fbc8068337065646f4461432b882614f425c886b1f1d0a1634b8b81104e1bfc0e58671050a1a5c5c0882b21663fa2142c4af0b3e188c9f7900d066e3f0c29e94bc8433072c10a837b0779004e0e5821506f6004c0e9c34506a20cac1a98c1b0b3e188c80640138b321084373869703960d94338821912f625dc4be897916722c4430f8b81082620ac87c902d0f3642cc3f08c650b3e188c35792dd202e4fdc8068c39293a2b5493b8205043a02dc40491990c1a3e7c94883d903a60a14205840d079a03c400984630f3e512c1db848a8433072c34b886b10ce272c5c0882b104e42cc37f8fe922da188c29e93f71f2108561d58219039608541c381d1068a1a5c0e583650ce2296c304870d27be453c40a85670be63f6481d8be2842b08541d5c6e70706072a10ac21504330a5c52d869703960d943388a0d0c520ab4a77821914aa0eac4d84219a7c62dfc546859d201d085637381cb07061a5c338821514b64f8c506421593c6072c2d2869706ca19c410a8219118214f48e991569183104c29b42198c52169434b81cb06ca19c410c853d1182455e58886091fea470c2cf878529065032460c8c114b63fd6304906514ad23062cf87d70b8a0acc0b04219882618a410c86031fe9086620986290b8a4d2c29942158826) (ReplayFast.packedGroup 6 0x14f42af91c29703183c3048a209017276c30791c3064e156c20c89dc8fff0ab41b586970cda0b7429e8b690956104c19385e90bde1ffc0ad853a864f2da425586d1102a14ec7ca8fd91ef50b7633681c106d61a5c15682dd0a86428c5b4881509563e547ec874f0be64b3419342dd8cda07041b5869705ba286c28685411f1e1ad216ed0010012104c405859d0a66199c32f82dc9017070420990010cda00241b586970d660ab4366880b1f662e04299882909561fec5b485990a8228fa7d9cfb3138d202e14f820d048206fc14f880b0489426e3f08a22a1074b64224500198a60d2433681c106d61a5c15689db0826277c7d9c54116d212ac2994f978f9215f27c7c807100a1bfc7ca92349ef71d3c0ad94e49e13189c8e2480b8c52422420180e70bce167c4054c578c1e51623cfcc570a65101e2cc860b18350706203876100120dac34b831d03821e7c6258c5318660d2455f8b6f053e3e5ca78882b0b9e2c9c85993bc8f3f3dec3b0800906d61a5c7848fb30bfe185431186290e9e20ac8598ff518a60d249f5879f13bd3dee210876100122914629834927d6277c0e18c2c880f3e3c3b08009063a07047bd8a3f080e3ecc51e44078cde16641b58697055a1b3430a86230c521d3c4158829104e42cc3fd86ff09563fd4304916d0a7a101c4e34ff598a21f845954fb38ec23fd462993eb1f66286a7facac518223ece24f94089f1f1d84004831d03823e3a7cbc74f20c22e0430e8c49164e309c2cf94b0880f306c20385329f1f3dec51f8a3d0c1619bc2cc876100120dac34b86cd1f1e314c9f5829f207a28ac30e84090e9e20ac87c87d5183608149fd89c69f1f182c2108ac5053e30b481e81ad1852187494a874e9ef71d84004831d03823c266198761148930ce1a58c5298371b3430f820b0fa92b4633782ad060a06c495a834705921dda547c55b0af91d863b080091e121b9c359831d0dc239748ea866b151e2a2455f8c1b11812a3e00486e10cd647541b58697055a30cc96587c727a6277a3b0cf09102214343388009278a3fc41b586e70d2e1acc18e86e10dc6475432b853d15a23e5c72e8f8f0832189c95c8607040a2a3c18287610d712a3e5478f7b150939763708657278a4a3472e91cf07053e5e34b836b00123c2440891d50a1a19c49e28ff1055a4ae47cb834713b627947bdc3b90abe3dea7cbd4811ea23d2490c84c31c1d2b4628686710dce156c7cb8fa71052064c3e3917515a13e9e30e855b0f11306e60d88289f1f0024370866b06d61a5c7c786b9060a27727c7c8071f5e277495a89aa9e1300248424eeb8b9e3ffa72ec29f0c0a17f420f824524825022716c31121cd315e14f86050bfa107c62b824498670d1c4ef4c2d853e09249d5824124865022004c009185a0d146298c3313720d6c4f54d5d8ce64f4a004c009068a4f3485b882f1181354e1068629052209e267fc3cd0fdd32de24f908898cb18a413d4c57a812129c0564009986600241a28c5718a6312c6198009068a1a5c156924718a62cac1ad8297158a0824969861d207a30a2629c69718a5315e6198009068a1a5c6168b7718a719b41424c2d8ce630b2619c34500120d7c1ae8c330cde19cc5b88a8904124b4c30b85cf16e530ce0048c2d06ba277a616c3450d2e0dac15692cb18371f1c9e94b7f8a9a2dba405c09710152b362ad8fa687b70f6c28148c18abe42ea004c00900261a5c338850d068a0dac15692d5259500261a28671159a23040044acd8d2e0a124bdc53512e3196436f48c1863a15349c883450dbe195432c905b1182408c81985fd083e05840158017003e03fc91485030a2e146c1ef90c512f618fa460c54d0dbe196482d836b11824b348c448c1a16e20bc46091b7145923063bb87b32a05193e30e85610de100260048697068a19c4460864f06b625c41b5903d16fd002634b83450ce22304327835b12e20dac1c88395052e0a8c15286b316fe106424a862727d2165423a93b1017600241fb853b0052009c0a886590cce0f842e78e2c8c9f2304338834506d61a5c1568acd207a2dfc632864e96ff209c3d886971aa61bc430e950318652b3618e829f06c52b2624a859292e30dac1568faf0c9e4f342568acc91832b244608ac912e20d141b58697055a40f44f58a37060a159c8db8f351052209c1c990e31f5e3aa417f816323112b264b893db068a0dac3738697055a0c741c18389070e0e14314903d06c627ac5138a3728120c142b38409236e12042308e9f104e0594616497b8bae439a4b8c34506b625ec1ca897092f719c41a2836b0d2e0ab44bd88c107420c0c16b9481259638543e392c691830dac14b8ac91fb628dc46089d29593106424a8fa327624fa24bdc35b068a0e1c4b8d03d146e26e49e68fb1236d194e30f8c56850b0ab41b593c300660a1419541c1902225c432981c112f625e44f0497b855a0daca7786e71592482c0cb819912f60a7c599903d0706030472a8dcb030a3dba564c2ad06d653bc3738ad112f60c4414f8b33183925ee4bc89ae897f130425f8e1683830ab41b594ef0ce21a5c32986e727b625ec0cb819915920704423884313462ccc60d8203167107060cc819727b61b9c0e0830f071a40047b78b7f28823bac60d804d00a2262441f4b7f907220ec045856707aa26aa0e0c19727b62ce45bf8b33279e)) (q (ReplayFast.packedGroup 6 0x2f642a88ba2a43b2f2c0098c00a40b1a0487a51ff8c6211d286ec09921b947f61fb83e0a3eb15648fe51ed853e09128f0c40326cd47366ed816b1cc9472e2928f8888a33f8c22851c58cbe40ba8dfc6ff22d946ce34886e8a34b1254971519d855219fc3fc4fa188263e8212ec1f3034e09740ec44658f36119211fc23f2765465e09681270d5249f28c2c6810dbd45de7928e0109923c5a8bac14d022910ce28284c908653e6e7cd87e0816302c4a05821d06810efe1f583be85930b2440d5157842e45da889d3f521e645b268cc629041a0a4468c8244a21f12549f4412580e20492567c35b159d193e34d864e8973446c25c50fb8cf647322e1c6990b853a1633b94ae9c5b19ec7fd4d178c1a47b2680c04d24e106960d2935c98b700e49a84c538c1a47b40d8910e95c30ee4844848127324af47fd4ad18c16426a3dbc2ad1a2e202a260c54d0dbe0eac32a85fd0de512fe2fe903289530e8c31f830f1c59118e38287b888a31004254441184164aba1e4c49f089a114420893788503127c31f40138d2e0ab436684630502154426083c9097e0c143fb87b7002625de29f89da8fef276c2a289ea8f6f0024140855109821b34156869708c60f2425f830513da449c256853d0ce244f486387b713ca279c84c86dc8f6f1a5c15686cd16ca2c7457044bf8a1212b433886b31a010f26260828108c60f24528854514390f26629846305021544260853d0ce21a5c18e913d0f6e4e441e49127218e25ec98d84bf15a216642cd8c5a8f6f0d1437144c188c619c434b86b3055a1b344bb80130a4a143469984c1095a1fdc3db913e898325dc009850d0d66118c2928d33050215443388697055a1b344f083050d723d0440387f909823a12680c6fd100e1fe46808d3302ae507c18d497792ee0a02568c2ad0d9a1fec3bb880b13911b961a38adc8aa30024140855115a2118c3388697055a1b343728545143a12b489390c714462c744e146e580120a042a88ad10a7a118c3388697055a1b343728a51095a449c8638a69163a274a568c53d28ce1b945384551850215442a0881112ef0c7481784b7261214f424f941b02c11546140853d0dca118c33886970d660ab43668551002614942868d3314a203f42568eb70ff215b43d891b28aa31544326d02f0cbe421a2a8c00923aa29c2140c46312ee12b432689e1050225dc25684630ce21a5c2a88013118246f48b68ad08aa315441408977095a12ac2318671055a41cc817836521f653bc40e90f9143a53a456850fba13a2872326c28112ee193433886cd060a0d24a2a428192ee12b42318a510aa21acc23191130a4a004c2868f8712ee43ec34b854f095a19c418e89e1060a3d0435c8cbd100e386c7d784c31eea4ae43438ff11f960d141c2880b217a0a044e450fb88c625dc25690faa22725dc256846314a225dc25585510a9a14cc2fe86df1a6f1954379497788c61a5c35982ad12ee004c292850d1a66455a4bbcd3712ee154433882ad0d9a45d440d87c7234a444a8bad09d0daa46f41a489a313b6459e24f91618c4a50228abc6710d9a1fe440390129a6f25dc23186710d2e0ab469b859b0bd61b4440d87c722273eec2a88463224e293269bc6710d9a0cbc3fd881b237a51cc568ca4b038626ba4bbc4630d6625dc88989770b36154456889770a9a34da889c0130a4a143469949778ce21a5c15686cd0ff2201c4bb9112a1f747545284977855a1b34a39897695cb07e41d1497788c6294423186cd055a19c434b87fb12ee1ddc4f08369256a26bc1af908492ef0d74842455188c6002487d867100121a5c2a8915712ee4bdc84e8a2892ef0024538915708c61acc4bb8d331a6e15342924977a3aa118c33880090d2e0ab436689768aa3002434b82ad0d9a314c2a88671065e2994572859b0b9e29aa2a8c551001229c22a8d15708c61acc2a885250a9e3e1a2a8d1d508c619c40048697055a1b342a88d3712ef1fe44038976a2af1424629513f8ab246ca87dc4ad14a5314e231800914a5118e961846295a3449c534446395a200242318a710a82314ca33446395a2002487d8a7113da0d2423150fb95a219c40048a7121f6070c4dd8c558c2231520e1c29f06b645e40e1929f275625ac1099385281143ee568800914e21a5c532916d103a206c3e390fb2227404c00950fba1f2299433893db1ff628a284dc3b91f6539762ae8a3895a3426c29e913d0a7a0024359831d0dbe1a244f68e5d14ca26ec1b48ad0a16b53a494e9012a13719c400486970d660c7484d80130a1a47541b489ed060a1ae472e8807299226ea72ec35f1cb9426e004831d27b628a42a69391227a0f2487d8a64a00312bc20c8fb925ca161431646e586ba1b927f0c4091fc13ece24193989ef7157481b4c53a7b62042619c7c7202523068999012886710cc240859490170ab4889476184160c7a1edc6af07b50f161d483c48383189c23c4009838200244604327956614fc56242dd8c3a37aa004c8290f8e00240e087610d2e404c522400983820dac34b82ad0cda30cc00482dd1352183c2a191c3064e156c20c89aa85bb314c336836b0d2e0ab420982dd064e17a49f5874f0fff1434a6b882885bb314c2a093ea8013314c1a4866d038200241b58697055a0b7429e87ff10163dec2f4860f17021d3c567882b0b9e270c859909a9ef7) (ReplayFast.packedGroup 6 0xe9e56982df0d120e9c8f58009104e1bfc3c18bf914291e0e56983a70a1f00245044191a3d620b439788290f8e0ddc34880b7101238440c8857723210e9e56982df1626209c37f8b9b1792463438683a714122e7c32b89c729064faa1d3cb13104e1bfc5698bc9231a2e6c41487c710560b7c30490f915a61a442cc82bb0cd61adc35a93f50b4e050c28781ed1412306c18483a70f061daa5e4cb9b0d122ed25cdcb13104e1bfc16f8bf9167b1a245004b1395a61a4437486ed0bd20dc45698af9172230cc40d928695f31a245cd4ad397920b7c5898af90c121a143358ad327be27fa569cb130abe2b4a583c3710c952be681d8ad317920b7c3048b13167a4a1c40a8f951fce1a14583855f2176479457c4b998abe4792583cad317920b7c3048b13250e20547ca868517322c1a81dcfe70d0a284c5e4834b15a60b7c3048b3d250e207487c83450d0a195c14b89b7239e4fe49334fe78d0a290c5e48ad316260b7c3048685250e20547ca919f1fce0ef25fcc609250d2f1695e909a96273f845894ad38d0a2b4c7f08a6e966f537c89d4ad397921a14335917f23c648945698bc50d3a2cdc8cf8bf9050b0d2c1424b378d0a40ec8bf8b37244b1964817513b996e127c34586570c4e003c0e882a522764c5ca138e4c9663152c24f8b312836104c226915b25da17fc14051e3a2fe478c24f8685053e0d6ca048fa50bfa188c9be921d8a9611228f1c68522fe40ec32b9483166f2cdc8358bc4a2ff2cf416f8bc90d0a45fc40e8b1f22d90b4e34586850cb2195c32a829f28820e8c169830f06223e949d590e7094a515c2f3517fa2fe19ac16f8ffba1f23fea8bfc68514492c7e58f8a42a2970d6c899c29f25823e9281dc68514b2209c37f82df179245b44158b3d1d0a14f487c86090d0a19ac5128413093e420a5ccd06b17313f9e83589fe8c971bbc37685f30c953f863128d3689530a7c1ad84a89edb0ee4305853f1ed93e9e89a80810bcd3e969d5863e9f1f1b2c30e84090faa1de441591e3063d3db62418fe08f6b196432a941509f113a63da84e8987b1b2c1568fe7207530061b88fa497cb12b42838bd98d9a0ab409086a322952f26344868514d92cf63428a42963f15145124b138d0a29ba56cc5451c5a43cc36c42df85be1a2c3428a6095771a7414242df85be1a2c51f48c18c52403216fd225167a0b7c40888c1250e17a42af86912485230659e869105be2304408470f8c3e535216fc70f102a3e5416f8b3d0d16273483589fa92f319ac32c94b88e1f4894742868b14421a2c59e93db12f10b7e8cf82de8aa351e441442df967a1a44912870f0d1619ac32c82df06ca40bc2a8860f0a8a470c2b385651626400456c42df97922cf416f83030cd61a4435b42df8e1e2cf43458cb7052e2c7c1cd83a11e2a3dbc2b3856506b60b7c9068ad91dc23594800822715752f26912868b100e1bfc7428cb70aa12eee209853a975b112c2a94ad997e6004c5dd4aa7866e42ac95681b920a1231e2a593f71f85219e02580490b85135e01b803b09ad1c3e34589fb118e1a2c52f81d5244a2cf4463861f0d222a9c1b2874f104e1bfc742868b10ce184494388110cb21c3a433cb3d154e0d944339225118e187c348874f104e1bfc742868b0cb22b642a0870f10212b6630f8691244a1d3c41386ff105642cc345866b0cae1b442f788090fc22b648388c3c967b2cf43458a64954f2cf43458a65118e092c4338351256607845d68f6d2265219e3458a5f167a231c912868b0cd61a4c90e8c0110ce20442a0850d1792402c7c790650d7218441818aa706b63e9a5e4c68b22fd219e59e868b243a30045e488c722fe4894125868b0d1219ac32c8bd90a7a219c7db8fc317ca44448aa4f6d86ea464a5eccf6d20ca152c3078bd8a43b1a2c9188b3d243948c64638693244a1a2c32c836f20c220a441387c70dfe3a143879013102145fe1ba8b9697932cf4345921d17922044912854106ca19ac3488f8f20253e9e5ec8aa7053e07441d18be503263e9a5e4c365167a48943458659179230045089061104e1bfc742902f17b12f26345801317922cf4345921d06ca4894345865920c2209c37f8e850e1f40bc510457f8afe15f409f80d70e1d2cf659e801322671a2c4fd4b3d8d16283c32a850095eb44cc74248c78d16231c59e8b3f0d162bd40098b0506fa0d448bf4b3d967a231c34592410caa18ce31986f4967b1a2c463919f06fe4872598c54b1f85231e463868b16622cf48cf8a0e967b48943458b3d104e1bfca5b8e850cae2884a4189b2975b1a2c52f4b3da0c2297a598c8c7233e1a2c58fc37106ee2e5a589cbe500262eb2463d23110221a2c59e86590d16489491a88c7118a19ac32a902f1626183c2a28e8520ca20741b290b3249214142848b3109fa13e41e685c3039e497c2b38b1ea4bf196c24a862709ee3e8c1eb809901fe058401892b304360b7c0d552498cb248d48178b131d0a206c3e3881d21661514335860f20ca1a4435c8567163e125420c862708ea0f342e182ef15e948d685288270dfe3a148178b12a46348c434589cca46348c491a86930d16490430b855f24871ffc3745241a33e487291ac68b1792004c8cf8a10a4631a2c32a8ff315ea004c87e837d160948a69fb8552a44b1a2c3448a629747443c9d8903c92f3292c4bc89fa8aa3))) (q (q (ReplayFast.packedGroup 6 0x196416e855f102240bc33583db052a3edc29e906514450a561ed868b15a602c432c82dd0abe204481785670aca301414a8c0687b71a2c56980b10cb20b742af8811205e159c50c868b15a602c432c82dd0abe204481785650d0a0f6c50e468b83220b7c32982dc87ab064416f82dd07aa194e742881d21f238b21eac3d508322b4c058865905ba157c408902f0ace28621eacad303220b7c30480b10cb20b742af8811205e159c2b286910d0a19ac299853d22da20547ca870f07aa2c3c58683db162a41941bb8aea87ab2b4c0c882df0cb214cc29e916d103a43e4a7482dc832324f40c88b1715a60b74058855f1022159c16f86850d1219641ea86290ca628dc1ed849508ea0f3471687d112f21ebc3f746538832194a1eac0b10ace1a2451b893d15a60b74058855f10221a2c342865908323ed41ed83d51f4e443a49ec19101622b4c2b2868917ea00245e0419181620b7416f8b170cb22b4c2af88110ace1a44344919f03222c8c49e870e962f02c432c8ad305ba157c408902f0ace159434286891812305c1ed8c1f052a0ddc5d2497992f228421edd2e5200254141ed4af9903a206c85987c70f3a0bbc896429595a61a4433586590caa0a52578c3b91d0a45348b94ab39f2a41aa16ec0b10abe0b723dac53d22d90b7656987b505ba02c434882df0cb215942b38ab3164a30943878af11f6d2ace058856714562b4c3da82df0c120b74348866b0cb23edc7da94e70a7a45b440a8f950e1e2bbc594837720c91ed616e80b115a61a244af896318962cac5da800906ea2fbc1a8904f02ba15942b38c451852400455987b485bb467c16e8a0895ef2fac0048bb285bb0b745694af1904e14f48df4295852a41841e6882909f21f1c8a84ab398a20f3414a4aa78c4e11d254dc1ed27e925e60048bcc927b24f4a7448bf8a7e289a329cbe700122eba1d3c50d10210b4e05b8dcc83233ed420c8ba2816322fc1d382d3016247ac57c40b181620b7c34488bf074e06445ed866b1ff620aa0c8cad3032202c4408854b15350b4e56981910162204445f868905a62a9c210865312f12a9e8cf88bf0d12274c0588ad3117e467c1a88ab30d22187c55386e8956722fc56986910d1225cc374882b21662acc58b8ba50fc2307a559cad30d2222fc34489730dd220a4058949105bd2a9e41590f910522b4c16f86890cb651e47168c17281e4ffc8488c088ca72b4c0c880b10ca62042169c3510d161a14a1d821105a60a7c0cc93cf27ce09140df8093015a0a0431185e726fa10148a146538a96194a54dc8bf074e1a2456981910162204434886591f6e4f6c5f38bf50aa24bf2329cad3032202c4408849f05be183445f86910d1219ac32c86571f6e104c83e86530dd220ac87c908292f32acc54d93db18c122fe56980b105be19ac45f86090d2242944158829104e43e43e386ff118f51948b648bf917e0b7c56986910dda19ac0588609238620ac87c88290f8e519245fcad30d220e9c16f8659117e206c414916d0dd214f430e861f06ee3edc46348bf81622b4c0c88811117e209c37f8e8512f20ddc9ed89f092f30ddca3c89f6917f1f1c0588ad30d220e9c374861d0c3e22fca3c8377118e25e45c9919f15e1231e5c7919f15d922fe508919f06ee2bda404c3d708e91f0e30e861f15f91e0e32c865509f10e9e1d38ad30d220b7c1b8878323821c323c1c78315a51e7e20c910e8f07002459e43a795a61a241d3877d80122802203c409080d0e9e1b88ad30d221bb441590f9016219ac16f8609238614f41a28191102219641d3914b093e1e7a1d3cad30d2202c433582df0c12470c2a2853d06960644408831d0d1626a49c8849f08264de422440b195a602c416ec00913e902c605882dd03222fac3be8345074e2a8414f82d3207a06640cb8bdf16662bfc06090908efb0b7c304866b0ef90e9e05883a714111df69ef8b90874f2b4c16e82df0d220d2c38688151f2a0d3e1b886ec85bb1a2456980b117de00245da40b185ba1a245698691233e2cac8f3882b21662ed47fa83510322312c0588623069d02c6344919f16562b1410382df0b322b4c34883790c1a3e7c8f3882b21662ed47fa902d0c3e1b2c31180b1185237ac8cc8c1105060a02058c68906a2196c24a8b37182202c47c284231ae50d3e344896312be19648b4943b118e2a9a16ec80915a60b7c30481910d2219ac8cf835105ba45a410883650dda20ac87c834f164e22fc14f93e7048a0b4c89981bf032e12949ab434f85be2b4c34882dd22d20d9437688270dfe1c34a1d815b06a214f40c88659069e4e247db83a71c2228aa1d3c19305a50d3e110831d057610842a3834f0efa1f0a16ec9ad233e14f456982df03221a442cc865905ba104c7e183bd0c3e1ba441590b3147a217c43189f50fc22cc4520862321550b7629e831d13821a44365861f040e1ba44158a1b1f6e0b745154191874e1e0c5cf8b9b233e06441bc83bc8323150c56986910dda20ac8598351233e14f418e868b0cd6195c4e0885f10c6286c4fa8f910fc2056c520862327de40340e58205032228aa5cdc78317352e7e1d3878310122e6e3448a4490132b4c34882df0cd618248e1837906ee467c5774783874e2b4c34882df0cd620243c1860923860de4589d19f07791e0e3c18b3c90131e0c2a08b3c8f072b4c34887ff23d5) (ReplayFast.packedGroup 6 0x4a0a56dc59f0b46080c0ee85fb0c06209614b82788f4f07942cf85a30406077456d83130632423456e882508062cec3d38c671a351e9e2ce8b3f119e1e9c66d4c678c7a31861278cf6980b1b849414b3b8b3e168c10181dd19cd2b76332859d0b3e319c6318b3b178e2e140ea8cdf19a20d9c0d88bfd22e22b5a56dc1e50606180c2ce865706260e2c1c2908d0dc2090456d8add18c62f1c5c28c6915ae0aa433e834d18a52b760f28313211a0e3418c86c50b3e168c10181dd0b3a2b746928ce719b6100c0ea8b3f119e1e9a56ec59d17960794301831307160e148468b510482336c0d88a9c95b716742cf8c6d1712301456d4a7f8406197432b90ef18e120960f28313211a1b1430186650b3a195c6928393072e1b8419d82411a222b7466d47a795ce23440d8928f104a29fa0f2c59f0b3a080c5ee85e7010e320c18d91d5080a0fe41f28c610b4607742fd86030cca502431f9107072e0e2c692833b03ca122e4dd8d1d142d07969928cc91a1a342c66a8cdd1a12050406b804903ca01ac86687a708ae122c645935918dd34761a58a709a0f1d1c1194ced9a2e533495a4ce9880a329266bc67b07a9334e1018bdc994b08044634c9b8b3a168c6034c7599b231d42168cd6990717ec1c8863e95bb31dc56e8b8a98ef31dc8764c7b8c060a7c1204c77869a0d2c5ae4c618b3a167c1018c6098e317ec31f4c6f98f2341c2168d0a98c30ffc2f34c5d8c122b62628cdf7194531366528c8302d632fa622cce919a6089c63b4c3f8cba195c3634c2386b60e8a610c1ef01aa0a2a60fc59d0b4601040fc90cb038d30661a68d9895bb31bc0d88adc982f348468e842d18f5304e64d84c919d9302e66d8cf7044e31fa604ccdb1a060b1465143d98b3e16841ec423b8b3a168c11d8c0783f2071a602c1b119b52f365e68a5897bb100c4634bcd90223132200c40121ce14b25e4c4012191170e852904d0b852f164088a5897833aec7c3857b1f05252e408894a976b0d346974baf8af215dc7bf4ba5874e1ae25bdcb7b0db12e8e03880750a4d2ace20c8ab2973f18748d9462b8c561aaca2b4b9b87ee100423a4b9380824d8a1ddc3f7077613c401683dc971f0d548424b8d8d2642d25a2c661282d2cf625786a912792cde3f08a1096630a341214b2b86e2479c7d88fe496530de4708439992fa0e62568c53f15a12c9e84f940504b5095e30d8256964b0d2c104836f1647187c3204b178c2e08243098f9c962b1844a7c4b0f86d63692586c36923292bae05d913523412b4e0b28dc8956718c423f4a9b87ea0f824c9c2ab0cf238aa4bcc69b0aca1bc2322c64500650c0609083008ec31a7c3b0493da8c214ea3dbc6990de1107e25a84b7083d17b635087b68873166430490570e1910d621c85ed0869231e2cf859d0bcd20c655988148c8320c43208645248919063a78641106120661a593cc875f17341d793e084af0d9c40581d521d6095a3f8c00f00d207640fa82e28f6b025c0554783801e4a823b0c61920851ce634c93028237046c98d92108e0f189484541d386ae074a35ec609243d1a2e1af86e28c87194432185f30bd21c1c18f432ba7860cac9e3803289eb003c020803f05cd107e20f841309e91a2685687608c93186440c41b38b323db2003c1eb050e1d4c39c870b000e06ca007cfe1001d1706856870c89a31a541e78619224112ee19b8fce816312542c6400f8162003c52343d987f20f7a16fc413281218fc3f8844a852b182c716853f1789064636694c6801f0b7c14a865305be0a54304800f01622b4c335819118421a4c1ec87d1100a205446343d98f5e2b4c058800f0322308434982df052a1824364866b0cb20f6460c946722da207440d90f90f8e169c89686b50a0a12ec3c1832f079a17041768ba687b33eec401880718161bfc3da8fb687ab38b487c880d0a1a14fc8098649202908e60d1821e801f02c43448a7115a613441da857f074e204416f800f0c0a02c4335860907b21504943881f0e0608e4240848f07a9134656982df0cd6134440882950c1248bc94344d1801e18142ff80b115a60b7c344866b093e4f6c2a5844d09a231741408fbb046e203456e90f9289513469ed80b115a60b7c335897884731124345844a8397399c11c81ca801f003c32b80b115a60b7c344866b201a188c314922510220f64638893d16890f661d388110c124a1c2a0881d103643e43d587c727ea404c35e81ad0c920c0c1ec84d092f318242d390f9101a3eec529400f8cae02c43448659001e4034311862918e22d1449e902f18d124f6058868915a61a4c809880d21661f845e9400f801e19ac16f8609068a1c3440e90f90b4e0ed42bfc49f076f104c90e400f85be182433583450e1a207487c85a7076e4fd401c881f0e06206c3e38657001e02c456982bb10220e9c2a090130d7a1a4c34b8a9b201a188c4c98c3f0aba15fa345c5ff012a02ac9e04685846e4bb21edc01317610f5672e857c85bb142c954429581621a24538419181620a546098ad303222f740098ba6852b18ac69b41918d12064432a80b1184618ac96d8c22832302c40c882950c5602c469b8295a8ce304a0c8c0b114520df450d8ad305be18ac926916d103651e450e40b195a6196405882dd0abe204481783d50d1606441b88377233e2e320c8c68b15a6064416f86090162)) (q (ReplayFast.packedGroup 6 0xbec0eb4c698192325463493af167d31a604886010cc64c9c29c4c678b3e168413f4c6384ce02ea1e8c3a507a1318606a8cf68af315e46964c5da3f64da25d3c65d0cae2e9a385c0df0e15316e38490db26d12b7661f88c68e6b013c56e428787e2121c8678510832b065439a8286826b050409a8cb89833012c0248ce09827035c9a14bd390222dba5e8c9f70012282a5a1cb431a3d2f2e4f48bc393ae00244ec487d90a621f4004884c976f327442340a58e2e029226ac4ad09a92ec63048675222d2e9e36385fb194a18fa361c6c309c7138c26d84dd1965138e69184e319712e2e0a391f6970f03ac5c2c15503352d46071819a968716742d09378967f1804331853296771974331804f00a613fa598c409257d2b9e222855295bb03dc8254ad98626045254ec4452771245e32b86de922b013457349118b3e168454d48f381ba066a412c1f304c636b2409c08f01a202923a9c59d0b46441c1ad908c8e17099c89a423b8cca195c11d82e5247d02ae04880aa8b4f07dc5ee41e59676058c0b28c80828b079468185a7028a0bbc2cf85a315ba05141b285fb0c060f9441245a78b3a2f2c3859347153a18342d382830cae1b848ea834506aa23cc5a88b9d1a2e0824882470b8b4e1c2c4098b5106a21d4c5ce48ef8cba195c363815125c11d4e0a2875306da2bea409c75315f6169c5e9829f153a081c3858345050616745e581b104621d0c3e293f48ea70a5c2d3c14506ca167c2d185a703c22b6c57d45a7828a0d9447741458b3a05145e587530b4e2444409934706ba0d5454e8b5119da2e72409c1450ea6169c488834503ca197432b86c70b3e2f3c48989170b3a2f2c2fd8bd30c1219d431f85e510262f1c56c8ba7122a1f7c37f8bb70a821b6256cc59d17962f4c33a860915b22eda48ac917091e128c5d892831006147c5e149118cba195c0f286c7122e1b841d181550bf618fc07592828b4f1d4c2ce8145179607942fd86030cca195c2d386e117a618fc5ee81fd04820b8c54e8c1916a1169e68d8389028a2f443a985fb0c7e0f945ee81e303fa2cc41a2859d179619bc488891503ca33dc6818cdb19ce333c69a80d5027e23cc5e986090e1a207487c85a707de316c0d8901091e716744798bca96630d142cf8145179e1a4c2ce8bcb0cde141466d86b5100e1bfc3868bd311e74d1c1ae8a9d03622d423a9c1450ea61c2e32b86e117a616740f286650b46344414f82a3153a071c1a682e316a105160a2870b0ea70e1c68d470b8c0617ec3a98b310ea623bc0a2875311e62d0c1bd8b85167e180c2fd87531b0a1c2c0a281e50cca167432b836305ce2b9c50b8a65137619d462a853d21412e160a288f317092d0e5a18b8586b627b25a1c59d0b46441a59fc70b14e12cee653817719092cc61f2827a91e71d4c59888f306f6285a598c8ef0ea52b9e01f85a30b42026407c803091e70aec30185fb0ea61c2c0a2831d06c642341f28b3104f64d94a6f924a91df17ec30183e504f12346156876d841238aa3a9cb3f13a91c2e0a2835d028a0d544f693471376285c2ce8ced14c90f962cf85a31809051659f88d11a0a4c8c0a286650c060d040f28cf907ca0c1432e859f0b46195c3e581e116861b1c66e926d17090f960f283e50cca1f2c57343e58cca33e42cf865705c60b947ff8b3a828b07943328657182632bc0a2932b05c905160a28c13195e2b9c14b8ceb07ca035406580d11992322c63c81472416492c09380ff1f450f960f28cf9028a2b9c6098caf052e33ac0f78b8b0b3a2e1c304867516ba0f943a994a1050d0f960f28cf915ce0a5c67581ef2656327c09d88f311de1db4390870b061a0f943598013118e044404280f1024d304e0f28cf90b3e168c1798cdd180b07dc0ee414583ca167c2d182bb028a33740ee81e104e23ffc0428c8b193a4ca46578177022a33020a2c1e519f20aec2ce85a305e632bc6028127010a05140e48c98980b0aec0f28cf901ee423464c48d191a22cfc332932313aa1f2c601c9ed14e20d2450b46e598ee300c3728b8a91a32cfc0f286650cae0b8c4688665180a285c3e589d4980b301460986570dc229c2609c34b1375301632b81e50cca0b8c32e8663037e0a7c996893c91a3167c7ff85fb0c0616742d18073009a23440e3828d04f52cee9958b3a970b0bcc6574b3f8496167c59f81d514d52cfe2cf85a315b92cee65782f319b92b760f08ce695b7339c6308d1a95af17ec3018391070a09e24cac59f0b464c3a4b7ca4714e2150452e473d89be1cf24a2c67b18b91e9e6098cf287b3328c98f8cc483cb0794362865707b218f43d38319054a320c60247a78cba17ec30086630b3e013c0268053132a11e427f89451a4e25ba1ecc1e50f4e1b142cf85a30406077481e83d915ae2b6c2cf804f122e2654468925903aa25bc6728cab09be338256dc1e50bc61e9c2fd863f094e22147f74ad78f4e17ec0f2863f094e167c2d1820303ba180c32b8d8504f20c641c28c048f4f2b741b2859d15b6318c3d381e50c060c4c1c5838506f642345c28bfd048233b456b4add8bf61e9c301859f0b46080c0ee827915b62f1c2ce8c6303ca0c0c332865706260e441468b850dc20cec56b82a90cfa31a463b8c5295b71e9c0f286c50b3e168c10181dd0bf6180c32b831915b60e2c1c2838d1b0a09ec3708d2501c2) (q (ReplayFast.packedGroup 6 0xe0434886b705da2cc418285cf12112cc64af82ed0b9e239a4afc87b0082010c8cf847d124b25444838013124924ee49b83f30c2221ec33680410086257a176c93707e618441c0887b0cda1a44365803f0082166c49d882b1052209c85987c70dfe377c3688033068a1e7435b86b506060b8446988dd05da53d249dc93707e6184443d866d0082010c49d895f9bbe00cc1a5895f08fa24dc43d866d07e61844019807900ee01ec03e8bb492bf23948cf89249277206c3e3881d21660e0449b887b20c2429403c866d0d22005c35b86b50fde1e7428283cd09b60bbc94b890087e724ec1f98838927724ec885889292770e0443d80092216224249bc881126e32245f888959916225249bc93713323204644893b12be01e401e804100f62cc449682170636259c3148297188a4032598c31d166124de36e8c89007a010c64789370826153c2274c8f90f6324c64c8c9f191e1dd48ea88d6991f01e4020807d0a5a0e9c8ea8c8f1dcd327e8ea88dc9933217c6498c9f03620aec43d807900f60c6c64c4c9f8eea215a64cc079007e010403e852d074e37cc76b82c31da1324e43d838106aa21440048848991f06c446e8079007a01f429683a7052e35bc1138f249917153c01e80430826113a644c881191e21ec5f88c89077201e401f8041008601ec64588910026224c8cf8355063622341828e071d9e0b1c7964c8b909247546448013077201e403d831b1916321446a4c8b8082010c1828c8a991f220436e886c991706c47674c8992b623fc1c08009123e32161aa8fd30f9532066408380990731dc380918c9903243c004919f125931f60d89112959b2b347df8b9e98ef156c5cf4c6d8ab618749814c6986ba1b4a630c59921c10fce1a983f2982705fc0bb8e30981b367c0bd8d8287030e047fb888497e30d7c1f943818702431c48b4bbb8d5a48da5d3c3cf20692cc6487801312592bd649286dd12592b7648386dd121d0e061c088849337182430888a092cf243c47683051331245e48989671336004c498476d8c221db2488c59920b21d0411847ed8cf640523dac3df0a051e9e57a8fba8dfb0aac33f85450c1e1bf239bc545293d1cd61dc8fa88dfb0d245f883208dbb1a1ca1543f3841a4cda1e2c3f307890b6e90c800f05b516c65e28a3c897f1df453640f181e228347f08a170abe16c47f08a17097e284c34886ed06ee27ba2d8c0f1141a3f8450b84bf14261a4441487c72026282225fcfe1142e03c450685d31422157c25f44d194122fe450744c5a5ae429225fcfe1142e03c450686810d0628545048a0f214a1c045fc42238d3a27ba078c65501e2421c50b40f18cd603c45098681142a28243418a0f098a282c25f84d1140e174c50883cf0d364354111908923ce2702268c85310a2125436092e2898b214c4288519098a469450344c58a32214c42892e304471824240849f140a514411144bf81e2284c3418a0f0d0228543048a0910a621443358565141614649718481093e12545029451140e088e1dc8b3081e3282425f8a0701e2283c3438a150446282c33593db2002106450294511422427440e90b30c4e125467f8474897f03c45078687142a088c50586910cd64f6c502945107ab42740cfc8151f2a4bf2078c22314161acc00785a50d1a03c425f819e844714241ea8223141d0f5600789d90cd619643438a15205e2814a28909d10361f1c37e830513dd088e359800f0cd61694346819f0c4e188c50384d11421067e3438a0f01e21a2c4d3860d001e27640d886cb0b32282432b819f0c7e40f414084a72576281c50292b9286a38b430e840907721f446aa8ec7044641620cfc687141e03c434589a70c1a003c4ec81b10dc60d14504865705061ed414b83c90dba2814103910521f503c6340868714262824507866b01e2153440840f187aa153c50240ab9776154a048c6010cc603c405580910b1214ca048c0f1018a2e1404880f120ee460456e4091815603c4048819f268e2cfc2c48ae6833f02ac04893b9088a245c04880ab277211149ac80f1033e0e5c07e8cf50196324a0cfc09101564ee40629003003a4d64078803d09361fb464a80cb19ed02ae0788091018a067c0558b43076a4d941db8b2e833f024406286010cc6067c928853a833f2d0c1da83b7033d075e5a183b518a1067e07880c5033603c40438155174d02ae1cb932f19120334678409198fe0344048819f0156496448881d719de32b40688cf309be018466380c500c603445a183b50f4e28ea0ebc63d015702ac63f419f812203145c280f180c2333a048cc7f01a2018404880ab0b16067a055c0d31a59024632e866309fa31fc0688061012202ac0eb80f10c7a33ca0ebcb43076a18042278589199d03c6068806101e2067e31e8cc681e32d0c2c486c301e234e2055c09118fe031c06985fb0c0232d46478d2b08ea02aa078c431098a3032055c0c502f643a466140918b3e16849bb4063829a066a030c06118c218f463e406198c2035c0628c69182602ac0268091104a342c671806100c6330c63181671a29018e2d1859d244233642d88ca1267a08849d9406181ae31a42d18c610b3a488466c8c13104a338c0cf804d007a024482580f10156018403180c50e6e1cec3918735196a075c63682f31a2a0e2c67e47359a1600f439a8ca1058e0432636c063018a) (ReplayFast.packedGroup 6 0x20e430681b11f563f644058848859709e4105820911150afe116888484b3189c24a92d08463003c7e4422d859622041188359115e0b2c01f803d23aa096411682271ac2351c1aa82bf03620b1457a8d5f06de0e146b242bf915e187c36988d4845b0d64118825923aa22bc103803d0082355c116884300823b641aa86dd115e187c436885106de1bac7d54259807a01046d54231846209641a282bf25f647541b0c07900f60bb61b0831b05d90d8601f804105820b0c6fa42ed807e010476982c71c1109661188345057e4bec8ea88af06b2081c30f8279003223a446e88d320d60dd4415902d216609643f080b711ce2cd446d86232032238a15fc2cb110108c64578359040e0b2c1b08231057e0bb44c285cf084e263a3a0c2ab248d109e16589990d2223b430f890f12ce0dd41549406857f0b2c118836111da22bc1ac804103620afc764838706f23b8215fc0411db108c61b0835900f200fc020804300fa1b7411892fb0dc2343c76c8e0f1e9219ac15f81b111ba0ee426488d71ea21dd429642bf8d9623944c08951058a0afc34884c9098648ca118c8af06c21b7416583550462239457a82ab248e1a4434c89810ba625fa118c6cb115e187c1ac820706c20d5401e8041008618346458231108606c44888d57084e3b8a118c8af040e187c46b891904620dbc375874086c347544578359040e187c1658937121e4b4c4964359807a01041ac896b10710d66165835911560d8400d899886c30b2c01e804106c2449449643618d220d1445782cb248e0aac1ad88ec86b30d7c1ac8345115e22341aa88930556491c3488699114e174c4514359868a22bc30f836106b2224c10592d3112117e61dc8f7489731a047e54439869210a61b788b8884b0d343078599036210a47d48425234e20743a287e30fa9109621284311a0e17e2214c34d0c1e1f443ed87c520b21d1c40d82330852469a165c4b90c1e0b2c13c8759113e22ec21c85db11ba256c45e889b069a1a4430f914f06ea23fa21cc2cb04f222f43ac8839113e0b2c21c88dd1bbe20547ca906b120d10e603c807700f601f45da82070c3e12e4365807900ee01ec03e870d0872207487c88d1084e3ea469748d18e1a20547ca906b103a1d1425c82070c1e08cc0d888d28fc7109c119475984421d6402191790fc51d6601e80410eb20d144b54759859622ec457861f0eb212e4307914f0d3a23fa45dc67911b922be13c883c8eb30b2c45744b985961d6444f8933113612e4457c279007a010445e836f224a247a25cc2790972182445e89510b9e2554830882b21661f8447f44b991ba00f40208679117622bc41386ff0da200cc29e834523d212e245dc6cf0d22006c4ad489f8eb20104021847d0fc709e449b889f068a0d6c468899b11161f8c45cc20b1645227e01f803d008225ac17088910626227a3acc2cb0eb222e2320c34b0c811d660078279117a50ac4a88675126e1d6448f48b9859622e413c88dd1bbe20547ca906b117922e616588fe916b19b433c88e885970b2c42448af84f200f402194890e9e22e430e8e4d1175215e2e787e113190b2e13c869d0d96215c47d88cb001222d413c88cb0cee01e401e8041008601ec892888b126e0c6c4578ddf069a0c1440d82cb233524de01f8041001e0d447e4485791f6215c83588270dfe3a144168703007a010c49b88d711d2104c2bf8e4d089612e45e283a711b6120429e8a8e926f3a1433b803f0082003c44f8611050a46f491592870a7a0d145e2911b1f92246242bd06b104e3ebc1ba869d23be215c47dc6cf0035215e41386ff1bbe00f40208857125244944534857904e1bfc74288290f8e19dc02183050d720e9c2bf8856913f003c01f803d0082227c00488d11f9225ac44948d186b60d44449489f807a0104453889586b625aa15cc2a918c109e615c86cf003609e2329c3b90a8a194a369cc1511a50fce03c807700f601f469743819fb23e542af8b068573220415c930d04f10ae6428884904f2234415c838125f622aa1c0c85f07e619ec2cc86d307021a7401f8041041222544768347036230f447d84c31bdd225697d827887e709e497d82ec85730e041b58279068a0ae49e690b7105e0fcc17686dd0ba641844bf43f3868a0e049e6877921f209e400d885f04f20fcc6458d171c5a235a15cc8d110be09e400b8019115624dc34083f30572227c3e88e2d11291b4e13c803f00821b4a49bc8ab0dba228244fc85f0cf61664156838106d61a7413c86cb1fb21f3c9e69189095a056c59e889e91f722ac47693cd299a3ea2468cbf111010a1634e82848d6f0dac1a588d08ca7469c8798fa887e700fc0208c6885db176c4c242c98cea428a13cc381126e21ec33683f305da09e447f8009123e467c46e8ddf069a06c418282a9059109e6176893707e60e0443d82790d6e23d4a5b88151f2a194c47c803d0086393447d8c770afe252a35bc27905da0fcc49b919f11a6377c40e90f91a2d09e61c0887b001209e48cf885084f324dc43d83810d220bb42cc86cb07e61adc00488d5042e18a41bd829704f20f94806865311ad1ade6ef834d060a0aa4a3b42ed87e60e0449b887b0cda1a443658079008601ec49d881b0f8e257c18d82ed12a2241c4728305069a1ae4165c75b060a0aa496482cb099233ea176c93b10361f1c49b887b0cda)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x204e06881e71a7e204a477c1e705e60b0c93a4017802e23ba488c0171791243e00b8a7e8803005c200490b802e4b82484c017282112ee00b84ba8953005c2544907802e48a2481c0171e11240600b904e8213005c08444a1802e128247fc01720a523ee00b93f691f3005c9f948f5802e439a478c01721a123b600b93a091d3005c9d348e7802e4e8a472c017251d238e00b928a8963005c2584293802e0a4a46ec01721550a6e00b829a91b7005c49148d7802e247246ac0172189234e00b8f90882f005c20b48d1802e414220ac0170829233e00b8f8c9197005c8034031802e00c2045c017011523261c4838f071a4f3c7e0889305c2198415882b3235e05540fe85e30bb6441c464801502c1232600b806f01c650fc94c48c58cea402a3b0c1d50ec122fe6b082271db122f633a8fea90873574421880491771824337916d15f241923b0c761209a193a45cc5190b1922d6331865f0cb24c42458d02b030605c471942df8bfe0b7a457c55917c9205e07c8816915b0dcc8e34041819e010235bc6110d6d1096364842480f30aac03c48ab8692264a453c6671689228e305945a88f3204457b432f8cea0cba04fc09f08f122860a3819a875f17f41d7489f8a8222fa2f6c3670bd920f62ab883c906304cc418489b81ea4cfa16dc0e105b50f461f383d0912b037c6314893801e45f2448c00f22dd0b8e00782e285d3003c17442e5801e0b92346c00f0d1922360238e648e33003c38c488b853e0d4c9f348858cf62b82440c67b14f90cbe364832e90f70a445994873801e4ff2436c00f1b51217e256913e90af1b2462b48518cfa314a424c6792791210e33992b6907b15048af4839802e101410090d8906303cc0864817829a04548cf81608b67003c2d947e3847a4eca3eac55f141906263ea8eab1d7a06246d047d58faa3dbc0b88dda8fab05d40b98dca8f8b0d344f647998dfe3ebc15592930bde0c7a3b9c83121391d667318dd902d63aea3a3c1e71ba11bd609083cf1cb113fe029804f095e13fa375c305260913fe35484fe8dbb050409f86b88da71a4496b92fc891b014c02784af2751036e24690d708ee036c5614479802e086c869440f83a2123c20786270b42167c5a19377076a11e4726913726720a449ac45c1802e0744100848f0c4e103c4398475273e037c1fc90070cae198c32e88c70a3e23c427e44f58ba63ffa261c0ff25d644d2173c00f05cd11f6114881288db005c7f74361802e47821acc03518b50bb61f6803b01ae04fc38442db88da02f2165c0cf01ae35b215fc5bb0f32117a13cc01724d2080c8b14277802e065c862422d8cda19e440b407d82a20b6a03dc01728f64a2203bc28d23a209dc75f93aa80874f6c9284041a04a4cd201fc249048a068c0e4403d802e430a00cc017009e43c200bc22d05da00f400b83591261005e00b803d054e13d40079497070a01ec00c80430b4a01f485e85e6807b01dc02186750c1209e41b082cb008222c4105803d06da38aa01ec22d0082244c1b0803f00ee0d141a5803d11210106116888506c201dc020834b09850106261803f068a20e401ec017001e525c330803d00820afc1c586f50bfe091a165c361002e01dc00782cb068a525c333885f0a8a15042e088f9205e240a165c361007e0c0c0218077045a1c3440d88150f8e3f64165912d08fa130c893891289870d8402180770e1a20547ec82cb10361f1c01f83030cea4f4223ec2791192202c48442cb803209e4465880b121500fe1768851002e010401f82e106b60d1403b80430596130c23e45c18032004c43d44c3802e13d43308279045a0d941b690fd119d11f62e0831e87e71f8486f880a86c30bb4428404385da214400b803d008222541f98077002e0104021836108fa22841a58907101642dc41084c300322602261d35500ed102e40590ad1f250fce00b8279008623148bc888b059601dc1a5827911621dcc03b8279296e22f21b0c077002e0104021847d13350d66156891285db24dc00b42bf802e0d6ca2040798cf20d24205407785da220200dc36727ad005e00b801985da006a00bc22d110a005c03d807d06fa140485e86552856179a00bc01907e6005c1a2822d00ee241c56e890b122623d42e786c925860aac47f89091202166ca39407780ee2494116942b1fc2245a03bc279119624a44c0880b21be215a00cc2bf0b4a01ec03e91270bcd005e176801b007a01044b582ed04f201e400b801900f601dc47488a713320d3445a81d90636242c1548359130206c4093911e86b30bb44cc86c904f2232c01f80430b9e256c4c686a103aa2c7477c84c31bf101de01e804112d601e403d83590636234c44682ed11da01e403b807b00fa2ed403d82790032076403c80171e623bec17981271c9d0d6603d807906b20c6c01e804112d600fc021807d258614ac1b08849060a3cb47018f2f0992217a1b0c2ed11020d3441c4359807a01044b5822d115a0bb4116899f069a09e4467807900ee0064020807b00fa0764489831b060a3b2c77881b103aa262c2e7899085db47541f9835900f2010403d82bb0da60bb41b08ed9058a0c6c79843618da60aec1b042ed8da60aec1ac8079007e01ec1768e0e8da70d6497d44279e1e356c1178ec886b30d741ac42578416095a1acc34506be0afc8ec86dd04f220f4436884310a2) (ReplayFast.packedGroup 6 0x1d743ce91850a7a4bec1a28ced0fb61ff625c89ac8fb719f4155860b1c5a0ee43e892bf0fb33f642fb831e88474bc43d2875d0f3a475425c87d484af1e9425c91d525f64bc431394a524321d743ce85d3211218fc14183872246169495d83450faa38542118edd1e660b144de89e704ae275a211c5a525763b8479b8d65058a108c4d189ed162e279a3eac9db0f7f33b44d447af805200bc10f43e787ce40423d6c61d0de2193c177869d17791e962ed875d0f3a47542e984b913661e945328a5f13ca3fdc95a89fb1ab22732228d1850a9a1a0483a92fb0d4a448c31292c31f8e0e141c386c708a218fa3d2c4b913661d743ce918523aa174c52f89e5256a42dc41782ef0a9a157c52a475d8bb64bec1aa8a0f0eba4bec1aa91d513b11d763d692fb06aa174c50887af0f4a1e7425c86810f7e41d454f8e2d0eba1f423dfd2fb06aa174c50887af0c2e1a843ce91851a2e1f447ca86f10a9a1f523d7d2fb06aa174c50884b90f7e345c3e887af142e1f847fb89c08f7f321c55547b7972e0754582426f84de368c30347a5a5f60d54504479d8f3a0dc497d83550f4a27ba3d6d2fb06aa27ba3d2c3770f3b0d9489192fb06aa285c1b291230b830da4501440f8b82103c84b4799895e238c29d47958c4e13da3c6c67906922aea3b0ced51e560b14705475f8562071a3a1c199032e242a38dc4a7094a11b431e83a08daf056c37e46b9a4163952337c769115917ce06180c1004e02040ec42d38ce22e92167c3050d2e1ae215ec3550dc6476452382bd23b20d547f88a64857b153c2a685f323b228a430592df0d0229bc1d382bd242626ec50181b1060a1a5c10242bd86aa4b7c32d87cb077a476434086550a9e28a41dc860b0a9a29742d285f305764c6c15e82cf0cde28e49ff855d05a50af653783a714ba19fc52985250ab212b434a8d311e9e0af470c466f86aa4b7c32d87cb077a47643408a6f0a9e28a4a078a6b2132280a2f9d1d523b227b22e4c355278916ee0fe820305cd0a6624c82990c7d01e61b380788b5f0b540e245ad85ae37a21d6c3ff075a0f1a2d5c1ff03f60922294c2e305620762273c0f3267d138604b926289bf034c9b444d78ab62b3226ac3490f31134e9b5842d0e35126e2ce86830cd111ce2ad86ee886b05449b6441b86de481a1e2c39b06bb07e417142f5936e27a495a8a1285df185c3db42bd8b320b1c15e94330b5d0b3e1e2847328de13e20f8c3550ee9076e0f881da840b19bc96786ba81b717247ff405f86fa448a011c023059e0d1401c803700be0d4c1a880db11d622a4102890d0552176c4c1891d0cfa4432102c3450bde081206dc8371082469c33c881b01b6217202fc84f10e20b3c02f835b10fe0d14420867928c60bba02fc2cf068a017c43f4205806a00e401d85db130618342d591030465017e41b803b1686017c10285f30412081c49088b31fee24bc34c85290ab618d448d405f8c2200d401c805f0dad0bbe33c8922859f0d141ae835525e2217442784b9006a00e4420867f01b61d0c42a88370c26082411942779a9635bc26f8d6881b700e401b82ce80bf4f6411940438aca048420d82f48047247c43f88790046010c64385db130d010e43c8871004609dc2ed8943129e166c34c861700862414364803b006e19dc21a8fed10521eac26b83cd00be25a417784d5126a14f406d4435807600dc282851912d212b426987a91f2a1e943e786f105ee139a021c0430a3215944b44043806a00ec01b856512d2017c9ed945d1f464dbc99580ff1a8a049c03f804284ef21e40118871086a126c4828277236d135e30b8699208a16ea24dc3cd079e25a421bc51900bd09de30b869904ed10d62ed8878859b0f3c30b86991c7209de41590b30b7501761ba876080b7125481e85dd04ee4b1446a4023923e008c305805d132e19d448987d90f5a016c177895880b7182c48f899712261f643d687950cea15a401a803b12b2151421a843700b5017e35492e680bb008c43882cd0936182c48987d90f2a1eb433a8569006a00ec2708435086e217402dc05b00ba017c26b85130f7e1e3424444e18a7a15144a385190d5240cc97384670b19126e33a860b12261f643d682ef11fa21c464386750c16244c3ec87ad05de1f447ca89650c2e0bd62b28fec85df00ec01b854509a90b3648f82cd0d422432166c91f121a0b3433d895c859b182c01c803b0b5e1f643d682cd05de2572166c95d0c1600ec01c85af190e26743e887af0fb61d7c24d87ef079a1e7430b87d90f5a3e5401d803705ea233416687650de225b426d84e109a5126e01c803706060c4c49488ea85eb1f443d787e085df00ec01b85050a32134c256896c804721c448f88790046126c49c42cd807200dc17a836b05de24ac8cf88eb0cfa0b3224dccb7119a321c4ce93db12da1ff441590f9007200ec4ae867b0b59008e01d80370c1219d448987d90f5a215441980230a0a134c255902e8047152c011849b0b19008e2d2849f0b2e06640cb88e500460f1c2bf492985520b32419c60912261f442a587af10e2127c9ed89470b1a20cc291852111aa0744401893e924b1b141d14923807200dc1a494d8923f481443c491d807200ec33e85ae8eb74af47d442cf8f561d6ca268651059d24668c690a71951245e2b18dda886f00d401d8436922700e401d86750b5d)) (q (ReplayFast.packedGroup 6 0x24b617d82f31e6d24ae18982e2925324a47378e3302f23aaa494c9291cfe05b4714492982ce4522486c90d07412486265842b1435134e7938e0109963c5a008c01109a62482491c1910aa524866cb816b1c51134e0b284d2807b037c01e48ef8cea40da41dce8702c639823afc0f311dd1126300844885c30b943af82e08fab1f5441d491f87fa0eda48ec8e905c924463188b9b11c10226044891092370ac41734913810601fc2954911810a14aa486c157063524164f18a5b0692283247eca6d14260d244f442478c06091a476c2370c0d23ae301824491cb082498e48e3804e026c4b048e187c247fa466c0471199236672381691c49065606a8194919b01240228d86917f47dc73948b18ae615ec79145bf9162372c755816b1ca9114622885be916704ec09e8f40822700dc08948a781ae229a454c36915f5229e0648dd2914b05ec794489d8e1a19d49174899826e379a0d4c1a91ffe0ba244bc0f30245223e0b9816b1bc92216138806885db1c7c17643c5861e0f1243fc601089521e677a81e71e1921c60d0902690bb0b0c1638ecc897f12fc50a479d83e6076228ac2b7114d134e0b181691b190046008879d181900466c88e21030a39b2005c5150992002c00884d290ab35bc2168f74884f109c427cdab117d20ce0098a2a8c5b28cc3f089c489a30abc26891d51429134615784d1141a27bc4198a170d3a214c319884f102a3e543e6874f20c218745088a0711da125431685651415213e15784d1141a199c81782af140a0abc3ecce85141113463ec82af13de20cc50b93b7104e1bfc2688acf134e18449438a088fb30abc4f78833142e27043ec8a0f0b9e20de2fb8a108fb30abc4f78833142e4edc41386ff0fb245b2419c661210d11960ea8563079e11921b3ca0106ce274a3fec54113e918ce3fe863306e21702319c7fd06da0d94330863286db0db41b489be8ffb0abc33089ef06e60ddc4e08ff3142d1f662a08a088fab214c1a588828c8b0d2c10486110c8a0c7a3e7c5910b1a1efe0a9836181d60d823d0c20d0b3a181a320c2090c811d9e3088b248bef46ac8354465816e188484f8b270ece17dc2324781809a2442088c13701e60b0c088400188560fb406984870f461e843c090db00024d7a20ac03724b50ffe223925084cb0684132805107fe16d471b8c39082a4aaa293c1550a4d1e9636494b48f3b0594609478b895a2f623c2c54d12f51d7625686a3235906a60d481dc8eb72a6410592d28d0301440fb808a8cf72b441dc875a8b7f1e2c7c245a98cf616a225cc313254e0b8403e91ae89070dc45e3836917f911462b985711efd10461b9836d06f22e7217ecb0b06ee2ba212bc69d05f906462e9841125e212e497d879d0eba1e940c8868123aa48143df8451068a2a145b28b4716c62d9c9e68fb104ad11463529123070a1b1a12bc8d905de156c2ab8b5f16c2095c7ea4411a40a06443d2875d0f3a461497d834523aa174c340841108a216fc1c286c70d1e1a9435487850f9e2d345a78b4b0c2e155c24186f08f9f0d148ea93cd0ef242dc87c882f1c5a2dfc3e7855f05dd1f3e8ea8b728b7f1d7422884110f4a1e7497d91d50ba6448c3c289e7068a16fa3c2d1d513d917b62ad8f8e8b7f4184241d1d51056209c87c8faf1c5a4f345a44451882248143ae879d25f60d148ea85d30972223c5488a81151a1a842288303070a0e4412b85ed22462a1c5398a950812120c2ad862929f602d42304451897210448ea81911502174c54886a1240a2a343d2879d0d021b1c35286a9152a2a2c30b85570de220ac87c8e2d151110460c887a50b321d74366879d230a14f497d834509721a04155867d19da104422885bf070a1b1c3478e2d0fb61f442408fd90f9e42243f984ad14f516fe3d2841107721e7497885a525723d72228c7a508220ee45a1918525f64bc41a2879d0eba064467685a50d66174c29e802309721a0435484ff25121b1c95c81a507260e141c882571d4e3d6476d87db0b7e3c440a081af262910463ce875d0f4a33b43fe42578bc60e44036846c83231e948ea85d304ae1d7420881910f0a06443ae820904ae4bc43ce91d50ba62d7c5b287d50ef242dc859882f10062d8428c845116c62d9c2ad82ee8fab475497892fb0eba1e741a2831f055a2d1a3c2c9dd13ce102430682090d9a50843e88e2d13bd064625c91d5230a1e9497882570b321d7429e8a85150e182c5448e2d110a1f440c88a7288231f54208877921f21e1441387a50f3a1d74676825725e212e47fb87d91c5a2adc56391b715311f665568ab5236e2a5a3eac4110ef21e143ef84b90ba61e743ae87a525e2095c67687d5156229dc3f08a968fab43e4366860b1c5a2adc53c8ac10812082ca2344118f4a1e743ae8ced0556095c97891850a7a4bec1a291d5097210423c2c7a50f3a1d7467682ab04ae4bc48c2853d25f60d148ea84b91f5e104618f85ef08221f544d68885135516fe676804b0092226445288970c3216fc3ef87d31c5a2272211c55f0f09095e8ea92550a0a1e943ae879d230a14f497d834504ae120424c85850846182c41988370cf638b41dc87ed0fa24afc32887d8906f1d7441b82ad23aa2d2241bc75d0f3a4bec1a291d50ba620dc28f87fd16de2dcc5b6820908a20c7c5bc90b70aae20bc1774837a3aa238448548338f4a) (ReplayFast.packedGroup 6 0xe0a320c66d23dd15de69c8d350aee333a31bc5990d9a0aaca198fa88a7f14fc28684d68bef12b444045758aea2f022b5c56b0bed18ce7d786ff0c891276251849d011517de75d8f870ae23e2a2c1c543143515d65d78eb70aea3aca2b5c56b0b0517b633a93028b073af42bb8f888adb178c4cd456b8ad615b475b436786ce29ba246c5fd0c7d11ce77582ea87cf1df453843e59b0209446fe4367948e285c0098a028617157c1b892b51f6247e2153c6250c7d0a566c782511c810a2e313847e80f71a4433986eb276d008e339867116ed00560c880150cca195c01186a9091a01ec8e94023802a1b142f283e50bf6180c28f851d190e008c31f878104f640e41c183a080fb01340298476802b005428f851d00470e541c388d5009e01342df4015802a008c0c885532955008e00a906d208e1aa428e8fa1224e50fc9368950802b005436086c50a3e1aa425792892392465c19483a1170a03740bc401594e61aa403e8191068a00542a9802306260d6c2ed85d305160a541538abf17d64e2462386750d6e2eca153c505054e29045c089ad147e185c320863310d90a9e7dc88ee852b174c0c88553189630445628bef189e31ac104860d06e217b47dc8c2885170054011835b0bb651bc2e981910aa629cc1a28295054e4e241458fb90cee1b2c18586770c1e251436c89b3186a317c40e820928d50c2e55786b717410a9e3548313057601f40c886b3247a227c2698e1d1e8620540f7813b061a3f643b5871f0d5201f470e82bb1062513c73182a709da4a0214ac19114b606442a98fb90529008e0c88a73068a0d8c011851f0ba611cc31b402383220d8c00a855314e61aa403e851f068a176ca37847306ce008c50f894514a90a2e5eb894517ed008e33b86c50ba608840c886b3068a141491e889f1e4e3de470e8f43103a207c011813b03de42cc38183e715760c2c3b787550516308406c858287cf214c508890b10ce1fbc06283e686cf06441b38a5a88e7174c314820d1b0a116e53e890a86cf06442ed83672812189c14aca2714c60a5451b43678aa6176c1b3889f0902289c4f58a6313a60dbc3ed436797b62ffc7dc829517cd005628f845b002a42242518863121500561b38a7308b611cc1ad85d30a3e14741a280150c7e18542fb873912ce29e239cc7670eb517de5088aff0bee2e422ffca09138e1d9c4d644738322147c1a283630bfe11ca31bc9df141229043bd89c68bff174c0e885db0bfe25344a0895312ae18742ad86090cea1ce2239c19112c617fa20dcfb1083500863b68a851c5500562f284a30c6e242c00a8021043e403222dca7b0626176c1ad83670cee174c0e88a730a3e0d14441890b094618fc84485fd0c2a116c1b2863307424a041d6908088b71b2c23989b1141a27e452b8a2f13961844104869d08b511ce91e881d102a42cc7ca8473127529ee0c8836306ce19dc2e981d114e6147c1a285db0bfe220e42d886f10ee21ac30e855b0c121ce21b3c1910a3e0d9c1ad88830bfd0d9e0c885db0ba6074453986cb0a3e0d1444189b9146e28545318a69121608243068699094642244e983671402116e0ea845b279929de5238653937627b4514865314c929ce5238345032229cc1a8835314e225bc4dd89ed2202207487c85db1a2e2992539c19112de147c1a28a7314ee0d6c53d4a858c1226ca53dc5d3148e22244dd8a6b14f6242c8808a290946207484490b313aa1f845014a7794e60d1453b4a7f804e542a53ec629051e422253bc19112de147c5238a1713da29ec53b8a288bff176c48584a30152502493c85ff269e090a53dc5db128a299253bc8890bb6242c53284a30c124224501807913a929ce0c88a70933f20547ca93b691df2f7c5ea8bed0ab623ba4cec61d0c26082495a8f8f216e191c7cc499b8bb64eb4485403d809a00f24ccc3d700610bc61788e08932f154c29b499382ce3dba4c4c17f1b35060e4c4824f04a636d20bcc993030605e40be8d8e8307365c0c18e289327372c72a81771cfd264652c8811181d263e51c8a35140e00244f9495187be40c2190c1851b710a9e15384d10c660c824a5c9511295263651c855f145d25464a891cc913b3a040b38f6483c3460c0f043318c122272011c6b300450a663148298820b041419848978266225a4c5c14d16a116be0fd85ae8e8f197c03e4433898e10ca084c02b02111866024874680730dcc59340078072001a15fc619057d0d660678358930f19e45bd49859e2a39cc0c08f2893070cb41d049819d2239040b58db492ff28245068541142925ee1bc837105f925b604588e90b7525a64db89a7001226924b3caef165a305457f487d81a63172158c2b11f0235c42168f76885721f444442b18562359c2158d6a856310bc2188f7083c301a40f082b105c5259619a838292c307e44af4097812e400a4afc2e10399257601381a7200920ee4ae883b02d205bc713495d9cd638bc0bd8eb892b724dc7378e3302f63af24acc0e1226924de49b816302d239924aac313074525460b9816f1b1d253e01483c6929738cc75e81851b41251e1378d40928703440698f20927f1bdc37c866123e124ee31689f2927307b40f48ec2926f38a40b78e88926b362475249338192033c6a1446586e61192198c09306620582498cbab016e2bca497c133027639220f2c1e51899))) (q (q (ReplayFast.packedGroup 6 0x2e00c943d0016018469280910c0619941a086570dc2006416c824716860ed4300844b143e29ec63740919a4a2d0c1da860100c2112c2e3801905b2002c2ce82d70b5a278c50f8a5510d2024409a8c75035e0502030c01900163494030814f10d6242a00cc2bf001615dc00c42bf857e138c97d42bf857e002c20182030c7a25242a944e3a68e002c15f8b070b4616bc31e8b1c857f3494005801996860ed46288a3c801730fc00583190902167c201863d040640f4253849f11ea319c00c88771676219442d88590d3e138c1e78409057d0f66437886307722162005c6570cba002c3634141968600ec384873321b6332c65f938318e5002e585800a827333240a08d0c80c317ec072863e801715a400585fb027201843f1863e80c32b5c2b4866505d2018209cc6b30ad22d0c1ec8d34826b04d409c40458096011464645c796860fb41f78d2880172d0c69a83ef0d662d0c69a8d2d1946002c63f40618d662d0c01d83b50b3a34d46288ccf19b6328c1f7813d13be218451f8061035e171a57dcafb06c52b5e32e86570bf61b1c1c2899527ca2b5c4338d1a963b2d0c1da8c51181626b2211c4231a792c5e0fe82e296170c4c65e494983a2128c4a44b0795ce4d1c54e4b058c02168c2d0815f11cd252690a8c6700321b0c32b865d0d8e11b40eb894895ff152ca6d4139999a04e46534afb870a0d0a57cc6010cc614ea222c0e7088a50d2003c227000d2bd62fd8af480eb01d403988c695ef17ec1d08af599a618fa579cd651dc2089c78a4a8d9ece15ec7b5491b8c72181a43cc02b022d08e6152899a843f08e448d821e82fb2a3443c41719b7a094477a416782fa05c40b38d9692074834059943112fa0e823a4d4c10492462c3a481c880db01b405d4213804e00740128213120524b6780892d1ca92bbea04862326b51e1e222878695d30b140034ae18c46179a56ed08907052b560a4831a95a703a40314acd81c62cba563d34104921e846a0495d92ba0762562cff1007d2b0e31482930ead2a3e34b8a8e913324bc44c4933806e00ec70b471992661c646a8425583063c5477782551b712b066ff8f0b058a3b12270c0e709c12a4e25784fb09fa1abc4004a8f8d262f3a4ccc4fb09fa1abc1ef44778c022a3a03ec07d133211da277c6550cb213f2275c4ef09d52a262b78e9487b70f6c5f44a8195062a24549801315012ade1f88487219e2ada55fc51f0a3a022a42ec85d1be20b0470241a5834a0d024aec1a112b92ae65e98a58956f0fc42894ab587de18660658618846706c4306823295631a7c5d3439984220d4c1cc921729b647b2167c673059d2abe46a839a955b1a6c556462f8d460ae21ccc353298909f6317827c853b0a741cc4aad8d221a745df4aab8d2252221edcc4107b630aa552c6770cea2fb254fc6610d8d2a667a88e4f09ba3d5a0d1cfcb268e0d7c61681a320d11e9633c87a4952f19b497b9200952b1a8c15687fa8fe718a4148863e88370dbc20d87f2856b086c15a81aa84a7094c12a8eec952302ac29a4a8f8bfa104ca1a4a8d83d207bc77747199266031c6d041a383461c6243fcb43076a21fa0e2c1fb03892a2e3328c9b05d120d641a850d0a0e2df241acb6d0a162dd2228c45115151e863d0820d10691d460f7875088a311440dc4a8b88a23ada53cc0d103de11f24cdc5df0bba022a4c9c1a3180d24164c98ebc91ff0feca1447839b4618ec9ce47139d6a059c7b4447d84521c4c23e420f8bb6083a3b7c2670705185616d8029270d12ae6ea81651d05116e22d816715a5116e73e81711b29113e14b93b083733af42b78eb2821b04f4086417d9cde36840be8eaa810f223c6bf4043967e15ac542856b0ede116c4698f8b08b615ac47f804302be05749f8841300621e0c0dc81bd0956495c043807f078e400c22744ab855e29e2021c8ff08b615ac209853326362a2c4b78a73095622d480b8615149227e451e869b0242010c2638de491ff15aca4d483b842247b222dc56b08b620eca2f8a869077116c2b5883b13363d4a41dc56b08b624144cd883b02564bbc47f82e493374e4c29b476f94ba1594524419583de065222dc15b0ad6116c3b7899b06262ae44aa499b951a29645e6881118962fac6008abe8edf15ac22d899b0ede2a1c545cf531e9e4c6c70684c714791dbe2b5845b27e210643138a8b151a1dbc23a85d326ed2a3652c8bcd102215946214a8b93363d4c84b949a88b716c414f94c50746174c18c845b07052a1e2118c590ac630ea542c1910b6129f633a91c294f7296c9ca89b08907120c5fe8377172929e67e085b094e7296c4f1834d1361266e539899b069a2a92539cb8316b20d2c546499b95aa0d1c5fd49678a0e293a4abc957148516ae07685aa92c714344abc50b1475025e073809692a729dc53848ed801226fa2d5c8ed012d083e14f896b048a16ac10781c892a328544f58347137125361bb837113dd219e1b6886692832f44527486793820de443348ef934e0dac4d248a98d361a744fb47c594e21f144dd488381ce494217ec8a905f921b633b86750cf22dc2433c37314051fbe10b837b217d1f6e1b8837913811e06348850d1f2d1df61fd83f50765160e44f85828edf1264249876e8ef71844542476f88da1d6e31e83a28eab0d2c4b4473986960d344ec43e7942a0f9c53646eb84f6) (ReplayFast.packedGroup 6 0x28e42fd8a6a904b1aa400786c705a21ce2409c95912950e4607090e886770e2c1c8833a9023260c1d142138b36082c7cd400b8016084a222c00b08891fae005926e8fc7002c48d44e180161382275c00b09d51e0e00587828fab002c46045ab801616aa04bc00b012d1eb600594ce8edb002c4a3426f801609ba132c00b04c912e600584b8887f002c21f475d8016455a3a3c00b0e8d1d5e00594348ea7002c9ce473980164a22399c00b20f91c6e00594828213002c08445c580161712384c00b201d18d600586348dd7002c80646c38016473a335c00b20e119a6005889088d3002c234425f8016097a083c00b020d09ae005826a8ccb002c93e4663801649ea32ec00b2501195e0058d408c0f002c3034651801619a2323c30f062223d231bc07514d1180e523843b8876290a300c9bb234e27b22fdc0752082200a2e3cafd16422bb40098b188b83079c98945bf83aa26022d7ca610b5b173c53345a793e2002451245a38d221a744ff45a1825e04b4012807f0179167e014802f083a233a2cec12103aa38fa2bcc419283115de1a88892822b194408a450f855a11921eaca1b07aa28aa27cc6110c1e26a2274c9b7069a27a2271c739134e0d244d1447d94160d244f044798f5a0bbc5194475903a20547eb8f950c8e479a22dc35b1839112674585be834b222c14f8353042206941d14087810e35da21dc50f13e9108e509836b13fd0fde373894d233e219a1ecc6e712f50d8633b866d14850bb62b3856517510b9e2b385651635059e0b382e705da262473442ed82d205cc6c942e788b63aa216cc5670aca28b216bc67713bd0afe2e08a16848f19ac363423f8cb62a7a11dc557207d08d633e863683cb1d0c38d41d79ca621ca0d7c303113106562ac918e828b1a44547414186a620ea011c66d004504e621d88fe826b08d44c9411991c644aa08ac69f09d1024609f819480eb158c3ae404588f2296201ec0d108f9002e3008663001614ca00cc0f30f75002e0058075022a00f400c800b0bf6180431e8ca507f211d432e866309f217ec3798423028900f6048803d029a011208ac0910032002c32e86630a4a4cc41fb932b0a0501160228090807b0454005803c822b002c57b811506a2002c2fd863f0b4e1974379860301221804331853b122a1baa08ac00b012217ec32e863f17ba021433186650cae045449e40918122046400c800b20ee329208cc0910032002c638918117b9024604880190232002c5a183b50cba17ec30086630b3e33a431e8ca51a4a21fc1fc8a59102231244c884f908ea305c62183cf184d046600c80910b3a168c91081190cca0ba40058ce90c7a349409c8ab88233024432e86630cca195c11f893c8123002c6388bdd03fa19942dd8cd301224d1c54e8c091816268a048c00b15ee0d946388bdd03fa17ec32e86f3028a14f408c86030486302c048411980322c1a048c00b0b3a167c4d989b9136e26d4336900880c328444da834b14d100f657a83a28033006431e800b003200f425288c7010a0116300866324ae14ea01ec0190b12002c3018665094a2bd446385bb03fa00f412183a30a9a18043318363160a14ea01ec65d0cc6199432b93af1279006600c800b19d217ec3ab80198a9a006499580448033165402293cf0b2a00f4331865d09fa17ec37981450016180c332859f0b420d0400c8c7119360e5c1718d1111fa2f449bb86c2808b01142fd85950cba1bcc0a2853d001616742cf803d00c231c45458c9b072e075c64e8b7316e22ddc5ba88bb1691018633288eb26820e5c17240458b2a2bfc57c403d872a31c200cc5fb2811005e1a5876c801701140058017003e49cc332859d00323f0401e40458016005c02885fb0c060e546c2838915b620fa01ec7eb176d006600b8071003e002c1c983132632211c08c8138802f005c00580190077162c5c34019987e002c0a98361002f005c005883918e1005e32b865d0d8e002c2f1890e801700f4030859d0b4600ec332800b05c6488430191ed1935002e0058071003e0464030923f0076002c01e8bb68017018401d863d0016101401e8141003248fc00b804502a22352022cb43076a112464e81351a7215e464b89211995006633282e505c6054460f401780c200ec100863d007a002c5a183b50c02167c2d0923f012244dc2258017157e47f400c8c7b27660112048c0910283018400584050a46235209ccd1119460b1c66d4135968616745b7948d16c5024632b803d0dc2154a030c03d124a002a01ecb3f001600f48108af8802b146400a403d807a18f43a9803b001600f42c280150cca0b9c0c883a10b0a17ec331860315ce2e8c2a980ab048623ec1b1403d801600ec2028061007a31c45a183b50c0208fc225809103222d0c1da8601047e2eb2048c00b1686167429183d911a901862fd823b0c7d00f601d800b18e2167c2d0803d002a47f400c80459686333c6968cdb1946331468181ed05da4d4a01ecc7100161014291803d199e34f40b98c9480771b14005c00b187d006602288251831002e00c814f15b2428400c814f0016265416c86570c7a0184048803b0dc2091c301866506821f54189890b1bd203840f2409180c20b64301863d0486064416b86030cca2bea01dcb4300763434660813918f233546758cdd07de089c024881280c34c9c01283132251)) (q (ReplayFast.packedGroup 6 0x33b453046538ca627ec0098a3e8ca7190c00989d719da2692321c9df19da26b228ec06d23aa47640c880f1142627bc4ec8a111f961b841548305134e0d142e78851141d01b60c8806d098216c2180c20b0d3e0754180406da3aa476403689d913de0aa450481911426189483f8475218e217c1de866f0f7101b62cd91d50c4a47640c8806d13fe27a4521867f20fe22bc23a406d8d9a15a48ea86930a3a27d44eb8671074e0aac4fa859b0c4a47640c8907f08ea12b42ac87f90f623f7c55883cd13e62acc77e84190ea60264863806c8a3b1a4c8ea862523b20644156801313be19cc182907f12c611d4090836905fe1da440786ba89af299c4fe801314810ef628e834506da27541de89c109ae274c1a58349134226f414f89bf001227441898b3889af14741a2836d13aa01d44e589c1032247549e286e313a226f44e389c30a7a0d1c1d384d71342068c4e2451d86da27544e0864306da27544e092b10322274c55d89be88b7147400a851f155d0db69618653139226fc03a89cb13824ac44e388af0b32166c4e685d1139d01d64e086cd25620db44e48697224e26fc4e786a3055a166c4e3845b095a27443fc8fdd0f6201d44e2469786da272489c83bd13824ac441f89d506e215944df8383024200244e8874303ca0b9c2cb8505230e271c658878a86db44e44e083bd107e0db44df869713aa0e0c00489d10e860b9c0f288b88d2f1a5c4de93db138644e44e085f50dae271a34bd1b90ca7116c4e8464391da274231bc29f12d64eac3ab452980d214a20d4c3130351060e0c18f148bf7184401945f1955a294c34a8a6e8bd31aa48d7851f12150b56271895084eb0e8c1a283a106ca1a4413a85e90be2187c30e87c30c861e9457142d18cda4be2118c4330b0a022428d851711aa1234173854b095e14ec810908905a2204492a8203001e0d44157808b207a08c49ff8219247203bc9ad917928150b461c1827b07420e7c9e5925505aa0b440078219159516be4828e888b4f07d4a0e459f873a1c2c1d14329a6ea0e8a17ed255074100a606080bb00520274488408985ce10cc04482fd0652244c290d18707630f544ad4329852e467c1bd890c85fb10cc2c2918705ce09ec19486e721120f641c182fc8653161419485211226461c1d883668a430d9c1a289130b0a461c3129087224e1be48b0866123fa138c12c80c100220a9e81082e507160a9a1d8c625224e1be48fe8259018224d41c382a68653431c1b342fd9ede3aac0b78e5485db0f6420882fc85cf174c2198c870a46148428c85850a7a235424685db0d821b1435f83a107460d941a2859f06f60d4c1a8832907622a9c2a5877b10da1b6440a8f95103a42cc53b847905ce159417685670fc230ba2cfc4330a46148446a85850d8a321c56e83a08b2b105c40480308a1f1fcc3618da31d8113a61a3899c897f1a5c3eb44ab813a181a24bc5a7140910ce2a6843288bf166c30d87108867059c2ca8433092a321c9619127218e412423a845f08b6124405b8916892327cc4198a0688b7271c4e08013137d10ce219845b02cd11d652789f71476004c505445f946a299c4ff8a130a1e274222dc37d127d10ce2ca81670866431c82492c310c110ce2ca81670922125c1f0cefd26c2411c89390c706fa44d413d83e11565059e0b385950a7a152c5138495146e10245388a45090210cc5388a6d0d22159c25f8a0106ee118405a80b713a60dec0c444338812159c30e8a01236e20ac41487930f361ecc451845f14c60f3421b85d10c6e29421ead135129509eea1f859e84eb0e8c1d0834506ca483a0d4c29f1845059e13a8595093e125425284a70a7a12bc255816703521a4433683d50866167c549853b07864cac6d18477228609ec2b3898e886714f424f849507aa12ac25293af072209eca1f83c3131e252c2b385ae84f70c740a087ef09f2219c4e094870da106a60b3859504ea127c24a84ab095e1294240853d144a290c51a85670c1e19dc2048433152614ec99586050bfa368c2d189ff06ee46dc230882b104e02dc3c986ff13a2228c36c82970fde09ec530834511fa173c2ef81a88867127c2558a25092a14f40ad93af0a620e442198a1306e21cdc37e896913d20a7c361845a8867127c5128495146a102430785670d9205043f785fb136e274427484752201059e2ca8275093e129c25584af148e29bc219853b1b4611dc1b38a0302ce0c7442381410fde0d944f686531382173c18282a9235229aa219c59504ea12542558a6f148e14f49d7853107220d9c24f8a290c1e125451c84090d920c740a087ef0bf6280c3e28601137627044f6881d016e3f5c18282a9130e1e4c2198c908bf7191c42c44ab892a1294253846d0ba61e6421b83df0c7a2044a1f42758b2a12542fd849f094a129c240853d1076167c1e18275155a0b64255866d12b60f542d7d32b228512ae5278a25148628d44ff91b7105620a43c987b3114601d42d7427594a6291c51c8a6f0a12158c7418eb50e2612ac82482750ed920ee2ca849510752186745894a90b320441a8863b11ba0e72423c351120120ee7458391129517ee2ca84950a7a174c2fd85d30bb6127c24a84a5094e11b40f2875b06ca0d14423883b149a2ec45254847945628644a28a309077193c415882721661bfc40188bd14bd17ee5298a471406) (q (ReplayFast.packedGroup 6 0x4e41178065018e0a9c6dc84d90c2a3ca426d8f1a845f100c0478f270032390c2b480991d32051c07588f11bc61a040fe8e731dde3b242a393330a920b140da8431045e0cc209cc7270f821c8c38b8505011e3c9c00c8e430ad23c842cb83f1085e051c15384df09b222fa047c08f1e4a161c23d40a78032482c721408f8032390c02785050866051c80e80191c86013c28284330b120b6c09c8e731ab6023c4a18f211c0226141c4838d1e1e3c3444d87230e2e4ccc05383e1084d0b6e7398f290cc60a1e0bf8db882730fd400cc47b0032048e4528e7280330f2400c84e5197615e43318cbb08e204e478b8019024611349b7412382723c5c00c85690b0e3ca479283211e524f3c7008f210cc6139465d8d5b08a6250c091842126de15e2091c3f109ba03cc0998037008e121ca128ab70f461cac0918307030e3c341c68f1482730ed49e7813922ee161c2694139a79e380409980191e4204e42b482db0792198c6ad894300023c9c2c38f29050e3c9216dc453197636e422c8f288273108421682da803315a42c585891e523c9479381391e2e0fbc00c80b91c010b6ea6d8d5a82733ca409c83a902f639cc23585c5030a0b6c6dc41399e52162c79285891e4e15a478d83eb003238049e78589027214da05cc18502f636e473984e5197602e440b401989ba131c00c447b81323a6221bc96913750fd69958e4281330264721816f1e510f86210842d24723c5a04ccf2902e605a46dc8e7301fe44bc04c8193102205821eed32b1c01002e9938a9d00161e1a1e4cdb9030a3ca2143c4dd050d0ede1549284875b15ec79f43298ae615c479d42938c5223d4149863e85bb06640cb808a854318f42cb4183894e0a82058c5190ba6178c0c1843728ba200405880ff05b902c628c80b10bc617942e988b90b2223c449342dda2f610ca0c1c51909fd0416433818281cb152c24f80e5076e0b742cb80e3032e15b2072c2dd0bb6127c28c852308260edc2a583ad0ada353429c865d01ca0414194436d8d4a005c87e42dd8bb6152c1e442a7898e1442014cdb505e6363a00bcc87002e0dfc3858efd1fb5005e1bf82a5071e0ec41c390870caa1b841bf92c30052005c8c38e8b1dfa29441b68a6d14b60b7451b40298b7a0e2c1c3837f06fa0e3c26091270a520f748c3829f054a0a8c01490871fb619840088935054e054417282d4854f421c330852909820df447a82a705a90f7689385bd06fa1ab4823847f0be90ebe00989de802f0f8400b94ab116a3a2c29a401787ba0fd41d783e10a7a005c1168c54802f0df423d84e30a7a047c1ee83f5055a0d9433c80171af21d8c25f829f136d138e14f8a8088f70a7c27143e187160e1c1bf838f07c23bf42cf894a87c33f6c4a543af8c4a0dfc1c78387071616f41f08fdb03e60fd41ee837d06ca41fc0eb82ad06da082c1d787dd02b600421d7c2830ef21ddc81690e3233228b4456829f075e28ca231c6651de50fd6643912708c616f41c5838706fe0df41c783f507c211ec35685f513f211fe257838f0a52145c936827b0f6911ee7ed86cf08f614a404491870b26129414f908711aa19840a882e505aa24d223dcfdb17722eac498891687eb16f41c58387071e16741f0c6311dfa10642cf847b08fe03b41fa83e08b3b0dfc7ed838f0b3a16e42fa926d129516e62b485248b3b18f4228446380da2802014c49500521e7a1eec37d13de0f742de838b070e0e3c14f82a50546176c2ce8463236a0b840a8890a8b3b235c219875b11b5118e14f85bd07ba176c814837d071e0dfc1c3838b0ba628447fe82a3054a118c1ee838b0d4a1b1c1be80f088c7064455f91870b3a2b7c5ac8b5715062d540ea861b040e0654231869e8b3b16742dc834d16122ffc5fa81d50362048471a45b985521a842cd8a7515522a8c55088ad0d9212b48ce87628b3b447c2dc81b114ea167455145b98f6e2fcc0908e3e87bb0df42dc912714210ebe35586250b9a0ebc2ea83dd0f5e1f8a2dcc2a50b7a0dfc1c785b925860ec48c385288b730df450992c30b723ff414f838b070e0dfc1be838f0b7e075430d8ef5060a1b04103869f0e9641143f046c195462a0c09081d71c8116fe5818b010ab2142c8e54529886616420f9c1f30a5116f61bf837d071e013c02680510c5616f450888b70b7e23da2dec38b070e0dfc1c7884d06da082c36086a103aa186c34f874b208a16f2360c62b10ed1a7e1ce83a306ca42ba34bc3470e811a4e31487f30d861c6c20c94fc8cff1aa439c466f8fde42246d187328b1f10cc2c7437586ea1a74a2146438abe0dc41a4838109aa20544138fac895745ac25580c28a3b1a443ff91f8888b28243218a3e807f188c1af8ff1007d0f661a394d0857323d446a863e846b2e3c11a80f121e908d60c8806d0be20c741b38475087647541ec89ff084627a411a90f714c108d625686cd063a01b40c882b9046a20a44b4864f053e40f44c743d980da0c740c891d508ea0d9c21d84ad0d9a17c4004850913ae0aac87b89fb046a25a41af868b0eea14f44408496846b0aac366831d18c208d43bb83b9256a125c65b83d882ef1f9c942870502ee096a036c06d23aa18940c8851d09ae42f41b2867f0d0e19bc01fd1d506be1a2c14f863f0bae111401f467f832201b428e84d7217a0d948ea8fcb0b9e19be32989e9136e) (ReplayFast.packedGroup 6 0x1b4c40388050dfe3e54742870f14320ef424a908880eb146c28b83ad040a1a440f88671014214642828075095e1aec181821310224e042c5848d0a65084e25790230a7616142464075900a3e5440690f9040a1a440fb80a103e24f6c5138e2d14c6016c2e7866f146e25cc03a856706f21bc2102d3db0a322894102851903ee29b437380a10a36145c1d6805b0b9e19bc51a8a6700ea02dc2b384090d320de42308481091a177c81982dd0461081628c8a2514c2146c28b83ad0a3207c44ff8e2d0fa23e548db821283ef2e3c0504145892228d2050c0a10bae146c28b83ad0142188c238863e814307c410286710a36145c1d692c30a3214149ed81f70142016c2ef82dd052611c42c9853d028a090c17e838507ce09d41b342438bbe419a0a2c1c307ce051427c82d0814307dc25793db0a36145c1d692c303e21464860935b010207f4050853d0b0a161c87f848d07420e8c29d836524a2056c810824306c616ec1f3836712d2527c26840a1895e4f6c28d8517075a408c9f885332042494430280a1091a090c29c858b06c61d6a0fbc4af0a36145c1d68519207a47542a687850dbe44f434593f10a66195432d90c125760f7c30280a103ee140c0d580ff0061081628d8517075a4b0c28c8a67142629bc2cd861727b62894102903d23aa15348428785146a27a489e868b068a056c20482ab14c226dc30588e4840b14649ed8a250a36145c1d682050812084e81e8a34840b14649618a6f27b62894536860f163e166c50981f10a36145c10288fd0db6251440e8a611836177c14983bc840b07c433b8519258629bc30b86cd0a3627fc35b8213136e0ef41ad887a83e307c49618a4683e3146452186910a0a16f40f88a450cda08144d686b5100e20147d786ff1f2a377c3228aab13be2c4c50442058a32290c0f88a450cda16f4348851b0a2e141414d903d1456187496b874e83e3146428d851703e226b47e5835f05361a2c34385850b0e2bbc1d141f18b7a475428d8517044207c41de8629057215e42ef90a9088907c628c8a430a36145c4ef86910a0a0c7c50481f120c627d450d8a3f060a184c0d88204863f1a4418f85670b7228aa2dfc6730d222c522dec37713e916e61d6903c8b4b0a9426e459d8b0e0b9a1a3c37b233e0a3403b8663011d0c7e1a3841a85170ab418f401d803a0a2a226c01d089914a600e852885bb007416e458f803a163a149c01d052508c600e823088b7007422d4595803a17a22bcc01d158515ce00e864684f7007413d4167803a059a15cc01d0571022600e80888867007421942e7803a0b9a11cc01d047115b600e87be8a93007455f4547803a266a021c01d0085127600e849c8a7300744b64511803a24720f2c01d03c913fe00e874280b7007402d4279803a09e204fc01d013d138e00e937e89bf007441c4401803a100226ec01d1215107e00e841e89b7007448444bb803a12ea254c01d0951134e00e89068983007448044a1803a1282258c01d11f111c600e88f488db00744734463803a4252215c01d0961105e00e88dc8537007414d43d7803a235a1d6c01d11a90ca600e88d28603007420b4161803a2342045c01d119d00c600e803080e700740454071803a11b2037c8b11e39014e4588f1e80a30ca41d68f3c809f3a5c2318e92809b1ac4334401f8cee15043c0401d803a01c4037804d009e066c4a5401d909a014c026911910b600744448567009e007c2e980b110ee1bd4432401f803a22242b3804d08561fbc6ed80b707790076315887700e201bc028801f003a0134027884d00e60ef40ea907306ca005c1be81610602066c4c0430190a618ac43b81d50c4a01bc028804f25860a044328757060204846a48e3d1c4629e423840738c4a18ac0268073052e0dfc895428b9f46057c0ae84190c4e181c3ae809f04360f5c2ca8959051512fe6ce817302de362a23fceab1cfe05a47b7447b9bba23640b781631ce911c615691a888c715cc544444d801e23a43284443874e259a1fac5370a6a17f432f86f287c3187c4bc43dd816e18848cc85c104b50f2641a8f8686630ab434e8b2a864310643cf86270ea640f216dcead1b9a05ac72b42a79d4239dc0b48f44850f2a347554015802a2092117c46309e6461a0f1c689006506d61a882af1255048e189857715a60e6a05cc14701334cac09382b305c9006604c8e990032390c09180991d3200647218f29030a36e405c8e0101e6061c78a838d1e1a13941388eef05e605f41c481b524e906860d0937a836b0b0c7874019828e378c73980191e5205fc4798db8815f003c0fd873f0d060c6a053c9e30abe27b2047c2492982462c3d0406581ee49ca00cc08f015e408c0328131003204b4721406588f6019479280191c86029c9368e72814f029c047813982b6408a032c0191c860f74032808f0a0a0064721804f0f9d01960478f2700ca48b473980af88f600646f18e4280cb11ec78681391ab61c8c39d80191c86051c0718065045e100c478868103c607f47778ec900920b140da93492446169478b8221088602ba117c0191c86051c0478f270ad21c9c3e08f2107e20a9c26c812c80cb3c3409c8d5b0032390c0478f27098e15a439387c10efe019415384d9171639cc0478f270ad23ca42a3842126ca0a1a09cc08f1e4e131c2b487270f821dfc391873b0e2e))))) (q (q (q (ReplayFast.packedGroup 6 0x3d5c0bd8e7b006e1c543d1808d090e37042298cba806f00047a880651c9e03647078133006e1cac3de93b5112e033c28940d581b2000406b8f5101aa383a06bc0011ea2019472780d91c1e03cc09987bb021e0fc41f783eb01ee1c747a68f491e961ca42358897034e3bec17d82f31e8e3cc4109856d1269034e00080651531033e1838f31072e00640f381eb1df6068476c40018002035a023c1e703d63bec4428ed88003033c2b480651c9e03647078133006e011c0aa858b0b0e3d347ab8f5528ea05ec0c380dd1cf63d1c272866319761c2c1388d6108a6006477d80d3085e00040f394251e920fa47a58d0117263cc476c84270019033e0328e4f019e01945c280dd28e904e60328e4f197613942378f5704de03d60c38f4681b701940648e4e81b3035c9e780651c9e032473d40d780ca393c067cea502de3d5a05fc40b00e501ae06780bf1ac101960328ea51eae51fc0b48e7b2262167a032c0651eae378c73d806b1ac2198c0bf8dc080d701ac90584d91ea2035c7a683f11eae15bc7078de31cf603d43dd947d01a6036c9b4842126de3d2c22a80d90f46122206dc71501b301ac7a880d71e9a0fc490584d91eae15bc707813d1bc639ec390944f01ea1eeca3e8147030205fc7a38dc1071a037488e81fd08c5035e06b82370b1204e490540d7828e40e2035d18700ea051c81c8f57230e13c47a58f4d08aa0fa46f1804b09da13cc26c81471de64cac01681011c1e00dc06d838f0032036412f8f4907a21e3c1c68f3101ae04ec035425f87fa50b424d852c81b73d5c73d81811e8d035e79881e903de07b406b8efb1e1e3b6406d8f48846f378c73d40d79e6207b406b40d5898e03547aa40d784ca3b6206ac433007103260bd8f56817f035c06a80c91e9a3c3c6e0936526b210f411b846904be02fa132cf3103d207bc77d8f0f04ca00b492e42b388a6115c65d8dc0847b0acc17140f787d60fbc7a583a91e91036e07b80db072e3cc207bc1f901ee03e4979826304c205e206dc4df1ea2050c1818025005a0ed4288947d260208f406d863d1e99036e6b08e0f0b6610b420a8e7b01b6041a20ac87d24a5102e1878ae505c501061138040864707f42da93a524b9069e1d4846b26f6172c0d384670c0d0a4610084628187161c5c2409d9c2637840c28d7c80cf3cd40c28dba80bf04cc01b804707d61cf2022cddb2222030c04e853a8073011401c83bc808b017c506804514ba2a140338ff720de0dfc2878a7b006500e60228a5d13f2017c50682ad04160a4452b86ab064629247e38a2f0c4202dc01c84150b610c8e02292c314b90a4602f8a0d008a29744fc8625052241fc5244291855a0da4090928480bf011452e805f0b6101162d88045083e2832022c31d008a0dc418e86e7150a28f42058a490646159c8e98a2f2932056c03384131ca214f4a4f89b10d86176c1de8a550416182445589e3052223240d4432394ba28341b88323292628bc30e85d314ae0bbc4158827205a3ebc21c89b10d260ef410580b711be096a21cc067103227e2191c5d300ce295c17788271f5e0c8c4d88693077a0cc44fc440b941a27e451e84ad00ce19dc2b282ad2376102a20fc9f90d3a107c33783bd23ce20ac85985d31fd1107e54285650ace29241ef8a2e882b0754205c5d314ad0f7e7dc840f0aa50a46354800f0626116c3634285943a3ef44f841158ace158c52940a588ca04842b183cf0229019e5428a5a801b011c0f682c5082a20c40338723001a02920f1cd4b1a8605ac6a840338306078c01985b08487082c1de40338cda1a542858a970d6a15044038faf0dfe00cc2f790b113e9078e0c189ff055a1a8c52c86c904ea14945218d330cee53cc91e418388ea060c1428a530c4a107c5288a0b2246005c0f1834508fa0d2c4aa91b5135e2e14075940883c7282c1428a531fee0ef4105841f14a2176c52586090cea448c1b28183149227dc15682911c55060e20f8a51050a294c5058183190e078c5274183850a294c312841f14a2282c1a2847d069626bc0c1824322ce12a431b81bf05b9078e33689f706d20ab486383bd03c6102c3088a1d22ce26ba148c54114750a161ef8a0b14a20a44142894101ca537c2e98a49145a293430e855b0d321ba441386ff0872110c4f0443981ca29442ed81a9149603f48b64285935e282c52889410bb6292c33a8284852329445058445149619d414889af050b0a144fb4291943a10e41de84450c1e2504148820d0c52292c33a90890ba6293427086990c2e0914884834506b60bac8a783651aa510e62228a4b0cea183c505836f0ece10e44d789e117a2293c0d485d309fe29348058a48888b176c4a044438f1a27da20fc06d14a60f7e5e88191149d0eb62c48432863f06444f442fd83220d9a15cc66d0a16155481b423b8d66149411d429b816213fc0f282048527057c23642758b62110c4ab405180a23a7474d856f1d3d090e201940884631ecc558421381c21db2102c0890b2d07de83c84b5083e11b20f8c4d50ec502862b690fe80eb4f6c03a92c3145207dc538851b0a2e0eb405081f10a32084c81082050486177c16e84710462164a121ca7114ca179c9ad894503fa15dc44587c4840b12bc28d8517258601d40fb80a10d5e188c2e785d70cd201cc0c1895280eb081403a869103e219c428293db0d6a) (ReplayFast.packedGroup 6 0xe84362829a80bb02c427f85db0496321c43380370322044402e80d114022694086c353034a05041d188830d8a0812068c2a9076e46a40908303135e0d4c1d1405d93da268c4eb89e10cd601744ee40b58bb6092c64388670322081c06884ff0162043c30f810d016a27bc50089fb022210944eb410d8ba6176c01b819114be29a421289e7021a2842088c037021902d630f81d50fc21f9c82287051052096c7f680b50f3e0b62087c2070ba6176c6438037032229ac50b8a7114ca186c21289ed021b0d444aa40d18ba6176c1258c8710ce064401c810901a215742ac855f131a0f7c5294109940628044fd88c513f903460c880cf01a229c43fa8a6881a3150c0688a6b14be19d43b940d18c361f843ef90450fa61bfc41491a71fda27b453293f90369033e41b8a16819b280453482ad0416186c0ea87e102ee530a064c4b5076502ae2e98b36806f0db414f829703220324055803707060d8c06b403785460a5c01b80cf0156003415280c9019a0a7c0c8840f018204241c3810d01a22a1c08785a502b23a2c5398ea31b7e059473c410fa30e29cc49a40d18a420342086c109070e18f41528297019e00dc00682a3019a103c06080ab053e06440958935002240842288a7282130a940068037019e103c14b80c10892136a055c0ab019f033c00682a50546033449140ab819202ac2bb81088157032401b800d054a0a8c06680cf053e02ac31e810c8157064421a92690bb6178c19180ab078e06d4a1f410d88260b7c3f1410988260a7c14b863d0bb6178c3f182df129e087a07bc6cd152903d633381f681e7475456240e98626083a06dc161052503662c283ac81af0e6c006839c81ab462c56340d3804a0422014c0291b7903463ad8450819f003401b82a5052e033c8c386390cae252a067c00d0c7a15d415282a3007203361eb843305410326152805e8087154c0214037854a00dc02fc5e300e100de01b82a3054a152431e80b1052e003401c8867050d00de15282a30a9213742e9829729c6178c11f86a90bb60a7c2ca92bb0eca04941c184bb0fc606ac1808ef6801b0334006805f072a03a401b81911fe24f142d89077170a27fc4fd89f513e20f2c28685f8806f03240678395071e4acc06a8037001a017c1cb80d1051a3f343ce917510ce3cdc06982c31c29034606480d1019e0e5401b800d01ae0362067c397019e05342bb40d9801a275a06bc34d134903460068a00819303541ca8037001a017c1cb838f01a2032415d803703e60bb4069c0e91e6e3954780813703d20c243b5871f09ce018c70a40d1872a00dc00680c4819f0e541cb838f256645a415782e30472301a064c28d018f27bc500834b134903164f789d706922802035ce1d05863d0a006c05f01d2018c0678395072e0e3c06b806b0aee4acc06280371e6e24bc72a892d04ba1e7413180d3067e0a346e58ee1271e3594a0180c7001903166f180c880d70a5c06b806b01a2003c0c883951fe20e5c1c7829f12c203147f889e90ca62762035c0d7072e0e3c79b839500020ef406b80cf00be0e541cb838f01b603641618b5916b60b0c0358b5d217a3fe48c98a1080d70b0c0c9869d276e157c413882d0dfe1cbc0798f0100d60bcc0ea920b031e284482f80b716a503ce14181cf00d21e746d38ee1005606742f7820722f64a1c93f8e55249e044206dc0cf058604ec1de80d701d20e3c06d80f301ea01a43ce8ee1005606740f6917b1caa139c39187250e761dc493f830d0442002437240f5858604ec780806b03d207546f1920b22f639fc012889b01761c946e58771061a00245c4905f016e2daa079d0bd1ff201ac97a920a81b7035c1ca8397071e03660f980b900d5035e14b83730779033e06780d580be03a445040d380d20a3498040cf871e38546f3839705e1017e27f805f032e0a8c23884df0b19017e1ca838f019e199c02f852f0679017e14b8201019e0e3c32f86f701d2017a068c3950dc1033e10082dd0baa033a02fc19711960a442c3858900be04741cb80d0819f03a4100819711960a442c3858900be047414b8395072e0e3c06680cf2416378c80d833d01a30bb479b8e151ed63d747b18f67028613241d283bf1edd033e1ca8001019a161c0748201032e232c27d86b100be0e5414f80cf210a0b52067c20105ba17741ca838f25662e3c34686510982058419c87e280d701ac72a40cd871e41ca064c33d056e45ea062c85d0ec1023616a800080bf065c1ca80e9072e0a7c151854700bd01ae1798f0080cb0f9c3aa848a80bf0b8408b802b180e08f2023c2631fb50006000803700d63a9201bc001018a00dc6e080cd018e032c7a68d611e1e18ec3ab843d0b5500de33180011ac2034478780651c9e3d5c1c780f4800300040329474800300047a880371eae15bc7a685711d4a019472780c9027239ea01bc0011ea2019472780d91c1e03cc0998d131a1e034c06b84bd006e3d2c1f580470e421cac3de810d24c2210c289404780023d4401b8f4b01b2383c06980d7098e3d540328e4f0f46023475281631cf624d40b68f470e160064023805f08660e9a046c0011ea2036470780d301ae131c7aa808d1e9a162401c408d81b639ec0008f51006e3d2c1f582b3091100de0008f5101b2383c06980d7098e3d54a3e80651c9e4dbc2108441088e3d346b083f101aa)) (q (ReplayFast.packedGroup 6 0x564017818507e2396a049c221028e450c51e406b867e0d041c6823e801713044ba80e304224d340058085036e2d444ba94db01c611dc09e902e80170574005402f800200640be8933005200bc7a28f07035e1862014cdcf1b7a375c0148d8109920b0c5a4402f919a032c0c28de7052a22cc144400b92ea038c108934d0286536c06b93cf0aee0dec0348663018608849e28093005e06ec0b08b5120ee16c407e8131078e00040a3800b1ca201ac1e44161832e12842a5858c812725d404994db01c608449a6814301ae11dc9e7857706f601a433180c304420724018813d07824fc481793af16a216c40988147803224cc0ac81471f0a3c1c6ed83f10c3105667ba8f051bae3dfc1f68618828f15bc7818f73156a374a0a1c153071a07ec8b4831a818725d4071821101863f4480240c3898225d4a6d815516a2038c06193f10076050c48f8072828706dc06d413d9fa211b429793f0810744d4888895901062382043cd77111e35d40b7808681f737ec89480fb067904ee00b9072827300dc1d04137892e28a2099c89302570b0c00f412580e60c3c2bb406780ce3912091c4ff0b1e129c2528070822f0e3480f41058a7a13fc2c881050b25043e27f80b106320c5c23893750b1d0436a338a7082134f2c1e183fb0b190416253852309b903460c8858705ce14f428280e5016229145288a27095a176c3f68a62819b078c1148018816718342f640a7a14a27f202dc0750b21007e06889ed00b600e4066801f13c2155c05986910a16029c8f589d6814f19b496b401f80b602cc066866d01a227b4348801f281e279c08280a70989041602d8039016614344ef405b820a02cc066801f13be152c4ed8e85103a43e408489e100b653a44f241098a96276c4ef80b30f4e0332082c01f01661acc20c8fb90c4e12542c685931736055429540cd803e27ac066905b0a9a25c2066c0b3019a153c4ed803913be03444f6801f020a503c4f38b8d13ca418c5e14105807202cc06889ed04762782066c01f0832189c30380b300723ee44f0850b0d661b8c4ef8525227a3e1c0e58976816727a4059819113d502ce00f80b31f72278406889ed0aca27a406682590f3e039424a936f26ca0ac44ed40cd93d2033400f40b393d2007c0c889eb019a06444f584ff05cd007e00f89eb063e041405989db13ba03444f680390a7e277a082c0b313b6007c4f5854d0dbe277c34389e5020a50bc1dc89dd01a230dc4f64105803e27ac2a683aa8167007c4f580b3063d02d638d83bc8167007c4f5854f215203445e189ec803f277405989e1020a4f6c01c80d113da02d44f48c77104e1bfc41487c7105640b433686910ab6104c30e8841108a042439983bd06f2277c94385410f12007c2f786110dba12141ee410981a227b45e580b5a7b602d2082c0b313c2042408289e8821303444f689dd0d22067c4ed8e8513bd041605880b48167277406889ed021200e471c88270dfe04144ed82b9059202cc4f4410585ae03444f689dd021200e471c882d0e0620a43d9882b205a158434d861d0d9604142f785eb0c22268c38d83bd13be3f142568fdf20ba1fec22b89d705ee423a082c0d113da27740848039020a38e2084c9dd13be03444f686cf0cee04244ed87f72975042606889ed0ac203944f48551173d041641386ff250e277a068cc8713d2275c97f83af13b1033601c89df016a2784283840f13b62bc405940b58322277c64380b507be277205ac03913da156c4f585d313ce429441386ff17f202ce2ed89e4815702cca52808301022b82046c3630119017e06086270cad00f61898037007a0e8c06b88c909fe321c12583830aee0abc0a68341207243fa01ec35b06a20d142ed85d3190e064401e841100be03343bd842880bf285c50183f314d5017677f8f1304a2372201ecc87016a00e402e80370322017c05580d11452289c2af803d073226a49ee89db06a2048a01ecc8700720344514861f13e20434416872f104e1bfc01b8191144e00642af81930496219c1c68389007a176c510916d0a7a3ee4194815b050900f600089f10d3a46040c9824b1432482405b8b291b7a056c0f7927703b200f2068d1810496321c01c803703a248242e981df01a2280c51c8a6b0aba02dc0ea8db281a3460412580370ba6077c0e89209190e219c01c855f01a20e341c48019173205f4000882b105a42cc397803d016e24ea01ec193031a36d46de818f007a1d7c6a1898b07c9034612581048157092c4338383140a0744503920922a9017e64380b50072017402f8a1713de187c086882b216602aa02fc24b190e219c01b811100be280c4f682a90ba6176c53587e114ca46a43ef83030fa6204468b81a51375017e01c805f190e00e42af824b10ce0bbc41386ff105642cc0c885db0fc22804067c9fb17f227d202fc1110ba6157c01b819114d2288c4f393dd136a0d4c0a083a30152017a05ac05d190e13fc05880e5143a28a450285650d360de430f81110de227c44ed88290552438c45685d3144501761258c8710ce10840c885db0ba602d402e80390212033c068861b0fc21f9482290b9105232a408689bb147205043138b410ead04362af8fec81a329ac5348a5f0abe1a74307854314f901762e985db049600dc0c884ff0162034402e8a69021a26d2068c4ff190e00dc0c88a150706) (ReplayFast.packedGroup 6 0xd7c7e5829f004e196c1d180ab028241e49b940ad807e01b40c880ad190a125a056cc85042902ae036803f0322125a01fc06d015a00fc2a690a901e20dc401f80ad0a9a42a4078808f001e1a2c3438652807f108401f81a3015a02ac078808f00da00e4007801f061602fc047803919ae26b2055c421015a1a1c01f86272572023c03680390cb61a440c883550f9619ac8548027077a02ac29e80d70abe479c258882d1f461c0c292896310aa15f205fc039011e02b4007801f0d0e01b451f83a700f627ea01fc08f015a003c00f8687084201b40c880cd01e2002406a83bd2112100ca7b80810bce00fc05f89fa81ab00e4348861f07b21d041b783450e9e20ac87c80d50a7e101c51f40d5884228c451589ab21f606b461640cd811e01b401c80ad001e007c32d83550f960ef45cc882b0f3632a451589f3074e01ea05fc0390dce16644c7861d18ee14fc4158a0929da26b2056d1d500da064487a85b1011e007c05683a700f601b40478fcb0dc226941aa830b13dd02b603681910dc20d5421d406d80da0af417e40a381d61fac20c94f68107411c31884191dfa09ec04184f715362aca047c08f0b9206448ea89e9278a41d42a78413068a0d7c32c86871f86056c07889b714c2082415583250ef243e43a28fa9014608ca047c191015a023c5c78a12811f06445128a43015a284c1aa8ff114c20ee452c806d14de023c2af835509823fc420c866f0c4e0ef420b92b906f23d6a056c0ad032226dc345854d14b2068c04740ada3aa06440368a6f148602b4110831d13d202fc53087350fa23f6421182f4817f06444f4806d14de44f42a68a5906e2157ca6990b7105e0bbc2d640ad83222892047c191146a290c0478a130b92418c512866f14c20ef456892031951023e0c88a4323aa27a4155808f144a4f1483a854f068a0d7c32c86871f8626dc530815b041206c430683250ef243e42d4408f832228d40368a6f0c3a1b2c52191d50842023c4db835f185a3fc41758a611a32090c0d9408f832228d418e806d14de156c8ea89e9084613a203bc5190a5101ae92b82e480d3227475840438062010c088806a8087010c2028111055e00c487f8341091a003c81082e502ae4dd49df84eb154e16ec039919f222203bc58882192816074c860404380d200c4088804302a201ae2c784510b61010e035806926560abc17182a5233e010c1ea834080d701a40a7838b24ae468a034c2af05ca0ba419d8311008708e409a4031a33e00c415781d720f2010c172806910260d0493b8605011501a6006838d0142407a021c043010a495c26040438086053423890388087467c02190490062075c4a54043801e1b84034803100d6126424a849300ee01cc0a6804280ef0abc8c0840a80d30abc1be85010e0e468c06b83c522a6197c302831100e61df404f403180d20abc0188341011e222c8f681bf01ce1274928406980ee023c018806901d6129c07380e101da128c98382af068240742d8855300021d640668583064d01a61578031068201a4187840b279e224a034c08f080601ca018c08f055e181410e8211043610ac05680ed00d208e403981c70efa0b8c1748031071603e48d140ad855e023c0568403017e03ac1c68b1700e502fe157808f017e102c23840bf811e02b420180d5010202fa06ac00f0dc20cdc302849d132d02fe157808f017d02b604780ad08e240e41cf40ad811e0204932819b0ae6035a049c2531b66093c6db408f862215dc0a6875a8087123c24a804280ef01dc18a8893029a044203bc4dd01d60442035c2af00d63f04157806b05ca055c17481fb080101ae0a8806b08020abc88a840a80d74454088406983fe0d72013d1db1fe21acc01381ff0dc2195432c9085000201a456a86b3264101a665e81ff003e1acc29282751c360b1c773829f0399009e0358039000200640348027003e3fc4017869106061b8c65e8077153a213c4d989ad05a6203487c93c5257226a41dc90fb058e385a03bc6b30c7e188c10190c108a101ae03580d90dc501ae017858f00ea08d2034c027049209043718095264e3e92013cff103f60734079873f004e1acc4be93c5015900be01791810d6600bc0a9838d00720c6c2af83f71edd00be3738029801a0e4c0cc838d00d2219c0a1806b071a0e4c00681532872085c09e802f00520c6a034c39300020e340cc800d00d24acc035801f01f638541638ee1038a07ec03b809280d74acca0082af077a2bac3f8825480d30e4c000800d00320e340cc815300d20c4c0358437045235949b8938f26b20094897817880d7054c006839303320e34034830f00d601de3318077077a257412a4069823a01a43318077077a09540fa895c80d3023c12494c1077a01a406a8254823b007c046811d03221dd40fd890306ce2bcc4b4411d800202347f8811d039a38541638ee08287253415f413da872085ca0e4131903620a48ac40dd8f521eac7ca881b22b1032e22c84551b89030e110930081274acc3a4406b872653042b69408805f02042d34029801a0e3495981d903ba085c13e80dd0bb201ca005c9750422030c005806b01c64d3401492b322d2035c39f85e100e100a64ba82110186002c03580e3269a0e340fe8335279e3f04934837b00d2378ca6d8663044211dc0b0853316a20ffc9d781310126000400c89330052))) (q (q (ReplayFast.packedGroup 6 0x291c83589f4804f022c0c185db004e005618991af002a165428f803b010201ec25c40278c52178c2f285d3004e1fcc361828f08ce01c42a48764807706a401d87f28117321c04585db14ca18245018045007200fc00d83bd0c520374164870d14521c240b340dd990e03dc40d401b807a006c00f408b89b2011401c803f0aae022c07888270dfe0374087c5db13f503c634d834e81bb182401f929305921c3400f89f1018e02d601e80b4811742ec3c68827003e3ebc37f91af103210142ed80390a4e06a44d98bf91359011601f8105016203940c184ff006e321c08783a3068a011407d8a1b14522c3c4f8404589fe00dc045810f07460d1409c83650bb6321c08280450c1e037433a86d91036205407b8f950c9e03c456489f281e32c3c81e8a2a81bb321c4fd8a65006e13fc082810f147e0e8c1a28b0e808b321c36680f9023a1a6c15680450bb603ba022c10501ba048c123804481bb14142fb8110808b166407280fb081a044201fc115007e00e40228159140a183c0878045006e00fc01c810501ba060c09680f1140e04541d185db0ba60d1455292e91421056601f8187007104c626c81210d7103c6098803f0072011408a80f10b3a164c096c03f007213fc02240f1807e00e402280f1030604c47ee8a170b1e065c4f7812d0242159473240f1826200fc01c80451fba03c428c86a90b1e00a43634131807e125401c40dd807e01f60118038808b00fc01c8321007e00e40c38a13008a285c3488a0725fa209c37f81150fb22812022ca072586060c2b1806d218e02dc843865f008900fe06e8a17026200fc26c855900f900fe06e8a17030a037450b803f0263321c509403f940e037450b8115007e281448c806c807f281c2ae803f00fb060c28586b302d100fe20980dd142e03c435690331f4201f4312803f2499037608a85691412056433b82230316060c2ab84ad0a0e1f2406e8fc50262133c24087b3076a3f7c1e6816d140a104c0c6844b134e4d648de81c1102a424c503416d9412062c0c185570446045433b856902b204c43d9905d107a183c0b691c28317088c2b480f10316284c33f84d1031e20547ca819101e63ee42668a06832303c450481150446062c509867f09a219dc0c689a702c218446368a070bb650320c7ca09022a3a1491e8a05031a05820c5c115141219dc2b481590316281c6418c77140a209c0c686ff237a269a0c5c1150ad23ee4079818d134e18440c5418d8ad2056438d818d142604542e985db0fb6284435e8a0e831b1a44504871b077a30cc41487db2911062e2b48a09074e056434882d10229061e0c3864d142d061e0378a0727b6060c0728a131c7220a43e38fbb141101be2a5862700dd061682381828027047400981108303135441383490c9642b47d6410d821a291a0bfc1210ab2062a0bec00f045d05ee409895a82f3377c91e89ac82ef18a410687f309c244220bac80314d505be01e8b1281ef280c1568a47095a03e433b80f7288a166453585d114c902960ea861b014905a62b491ca80c7018c0cc8fe280c7018c3a38587029a495c29a40bf817e00e2046c4bf05b5009e013808c821b009c0864167804e122a032c02700c9031e01380c6818b009c0624165804e0f9a0b0c02705a90186013806082bf009c601415d804e2a420acc02712fd055e01388fc82a7009c4b7414f804e227a0a3c02709a504f601391d2826b009c5364125804e26e208ec0271401045e0138a50822b009c50a4111804e2912083c02714d103f60138a3681f7009c51340f9804e29c2079c0270aa503be0138a6281db11fc2d78175030239ba075c2d9022a28e2073c14d1316475c1224095a1fe025434240d586a2010a056c02701f901be20c80ac80a7155c04e404f809e014c2b8806e819b3ffc68c40cb947229ac1e78a52817f15744c640ad8a6e14cc25b87ac81571d340658dc708ba3d7a041cfc70d56020a04fc38301ad02761b593cd1f621f32047cc31184a2f840098ba881170344219407d80560094083808a80cf0034005402380ea12bc0338023011e01f427d827b0a5202ac0068199032e0e2406c83f90d02266487f941d09ca1e5203ec07500fa4bd4294802901ad01f603380750a52023c056908500460e0c03380750a52023c9e78197071a489c172887b0119019e03a84af204614ec06c84330bfa003431f402380ea41b45c780232046136c260838902cd008e03a85290046057403a917b0155008e0ae8b8f20da01d40b39273011e00340cc819709f6027c014801f07f21a045c98023065a0ccca0e84e510ce0ef404e8ac100ce0b143f4402380ea41b45c781670332065c04784fb01b20034a2e815d24e6489c04f802917260fe425784fd0d1e4f6c9b784ef29b6064c29e815f02b61f2c4ba80d709ca0ef425d80bf00fa033401185b712a5008e5948a35146e28640118772819b41b45018b2913e5027e2bb812506a20f4c04f8116817f489c27d819703321a045c981aa815b2eec2c394aa81574fc47dc84af118613ec13f858c812713041c484da811f378c936852880f7071c43c895e80db431c1de405d81260172029c0531d2d00fe3d683370a62181a013cdc3015a0ef401f808f00da1a448ea801f004e26a403d8697140901ee8ea801f007e01b404790a90a9a286c01c83a700f627c2013c06d011e) (ReplayFast.packedGroup 6 0x1446a780070ea2113406140418106141403c806d008e492c44680572262052489792ef265617cc0158025020209b4138930f017a52cc1a190bd0d5e0384259858f00d20104241857b037101060158f131ac639f4754828701a601040578ede80ab015402b8059044e2ba2041c88d00da020c1dd8f888107012c7be407980923c1a037c08100fe0764015812680db0124025806f00da1beca0788870b8621d2038c88706ee212a036c06d1119001e02a805700b2353c74b8823000e3a32037c88d00da22347d184c306f64372036ce8b116a3ed2031c77b0da1018600680ed089e0622029c023002500f601181550332101426e852a80773a2c731403386b6002c06a4029a38a1bca013c893003d004e00981828037004c0c186a902de0052009c02700260d9c0098027140600fc1b48121007a00ec014801b002600cc09c8693070500f6351803f055a004c01380f906060c4c17f81f1003d00ee090803f06d2009c00984d9241600ec1898393071a057c725403b807600a48c09077007a038c23b84e304f214ea01ec03f06d200f41c48130807b003400d801301ae462c36183828077064c01f8369005200e4013801302b605fc07b872c805313fc2b48013004e03e400d822109b200fc173829f006640f408285db00da03940d48a0301960f8c7578f1917021294253801f00f201c40488f38804f00a4013801b053e00cc01d903d0116083431a403b820e0b3407e40298d36004c01f80290076007c06282ab0cf2050c195403b804e006c05a803b004d00a600d8027007e1e3400f80b5005100ee00d835b007a00cc61680cd077900a6013803f0f1a007c1b582ad003600a41de8acf170200ec029806300c241940198a4080c3286c2a1806080c70ab434d84ad065e1504030c1050071014e01d869b147e2884256854516d100ee33a8677147d00a6013803f0f1a007c00d801304960c4c1ad809e804f014c00d803f00760ef41b7869b0c3e1d3c413801302ca135400f835b004e0e0c0144053853e006a014c0d700520e7a013c01b007e00ec1de836f0d36187c3a78827004e135400f81c30076004c01f83bd06de1a6c30f874f104e009c01c86ff10521ecc02989ff032a180a029c03f001227ec5fc86028077004c0b2894d00361a6c01f80530072155c37681811052209c00f90e30dfe0d6c01c801b041a0a34009803f0c5209143318be3039e2c344ff918d0075014e4a6801b007e15940c0801f06b618a443d8197095100ee3ea8136804f004c0b2401b8036004c01d805302c9006e00d802700da12540524053804e004c01f80530c060d2c33b94b7157620547ca89ff06e215948fc4053935a26dc3d389a88077006c013869b007e32dc072849f28d201bc2bf83bd012a020c21f836f0ece17fc3119489136e26ac28489b5105215841184027802626ec07c803f004e52dc52340278026059c4dd88151fb2280c01f820901ba0a2a010c4ad0221006e074801b004204944db86750bb626ca010c01b01d200e400984d9007e00841a2816700ca031c0b08557002a00dc1b587cd062600644aa86610d4e08a47e080610172018c86a898b079a09da010c013007e009c2ed80210cea03e4029811c804f27fc0298a6e8043299402989fa803703a401c8013007e00841de803b015a009c04e861114de006c50140ad877a00ec009803f00ca0d2c045403b81d2004c01f8125134a26dc01d803d02c100860748039002600fc14b8021024a26944db89bb11de1a7455d85db0aae0d140b0877b12aa02b48e14021852e00e4009803f0042059c03280c70696155c2ed90bb003203bc415822b044a4c2a010c03f041203a401c8013013a03e40a98a6f1406176c1568369004102762ab809d023a03c438085fa81d300e4009803f0d66059421b80650cda17ec40a838102a6315450140dd80260afa052c4d9007e005427f8037020a01b435384a5094e0794038836507460d142ed82d908f2209c7d786ff014a04949e6811c814b22f44fd88191365020e65b83bd06de03f409a85610c9e20a43d994690afe044404a843f0a122ac4311810680db005427f86bf0b1d00ce3538014802700fc0198c87002604d2019c06d007e1b34125820b006600e409d80dd0c4a0a04041912701d20294125808301ba0512052c0a509ad03a64f889f313fa183c2b18621016e10241e7914708bd00ce125808301d200fc2b4824b09b20374312803313e60d141a4834b1356048400f829f03ae459400c84ab228a0a52074cc87007e02dc229856904961364074850b0c4a00cc4ff834502ae04840eb84ab1b1d03a605b84530ad2092c26c85251bae04a490491111cbd03763528014808b15044d6403b8072202c85b8821105e48f48358a46804f03e4092811d0c3e305200ac045007e00dc013808b0c5200ec0c1801501ba1fcc0bb847317c6084c6a940dd808a009c045803f0076060c00a801f0bb603bc64380f9023a0dac6768124802b176c00a403b990e03e408e836b006e00e42ab80dd003e46bc01d85d3024a041c177882b104e42cc7d78803279a03f41a28299170a255206ec5db01de166408e867d115e0442045cc8701f2047434e83bd007a007c6438037007200fc1c1855f08360d140b0839f01ae2b340744027990e011401c803f004e0ef4176803d003e212426a8541104e)) (q (ReplayFast.packedGroup 6 0x104c00a8733077a05bc00f8a030a7a176c3f08a650fbe31f43e989bb27ea06b4445400f8046001c537853d148e0e9c0078a39005a00741b3402d805a29ba007c023000e29bc52383a70a7a003c016c0130be2001402889ba801f008c00380f3082629bc52383a70cda14f41b380050e6626ec1de91bd040e188405b881d103640b43e3800f006e007a007c3bd001e0abc10c8a0310ce415453540238076008c7dc80391472291c33b802d14de0e9c01a8f7b145100d6728803a805b00ec0118153148e3ee451c8039005a3944514402d802a05bc307802d1f661e443c98797103a32a40208034805b0ee4016403b8026294c01d800514de17c44dd8611007a001c01c850b05a100f601d8a6f14a600940a98321147203ac523810d095a142414086230c9229aa01dc03b020a054a01dca531406004c090816f00760d14018803d006a00e440e8321216628e42e98174807700ec194403d802605bc00f867914060aa45298a470d461b2425681950f621bfc8d887f88037015400d8602806f0b3c50140338abe4edc053402d8bb62992003c0370046001c0238012800f00dc011800f064200cc0038cbb007a06640cb802509fe00a42c690ff0a5e00b402683e314fe1ac4602865118ca259417680ab011e0f6c2e3856500b900de0118033000e066427f8055000a4e34a34832119761fbc0cb8547257600b495c83e3006e036ca7182b48067008c0198321000e43a41c8858f0b260344489403392963a2c003402f929644444ad400180620002016c5d70baa01ca014c625005a1bcc33092ff20e600a40cb8389071a001c0358054805300b48638025190e4b0c31280290a5210148c389130a5618fc0a88585092a412404383f527e204243ac9251011a132c50d843103c500b60039073190e16c40178625006601240a3908706fe1984016817b08a100b61c4838d279e00b2024cc870b6200bc84380250cbe15ac29986050826028c2464033a5863a2a017c62520fe321c292402d85ca0152008c34307120d02003c01100a6001a008c093000e14a4016801100ae001a016c02f005a001c06c805a805f00b400380750b1d00b60168055005e00cc2608929000e163c1c28593011211ec00f811d060a034409a4033805e001c8c3858e805f001c06c8da30a6d00b6016801306a20ca2016c95b000e05f42194007805a256c003813d025d001602c8031000a25d433180490422005c019802f002100ce01980490062005c4be805906f644c41d84059809200c40198fcd004e0a7489a8188809300c40334041804e0ef200cc0250062000400c801701ce0f941618170806708441ab901f000a00ca018c35b06a60152001c0b70c3a159c002836500321bbc6ed8d3b1e8a3af40f7882b2496412488880c100060b2c09f89371ae63e1474480491e0e093442b936906b2436c2428730805f49ac897402b94720014015801f055e05bc1a8803101aa28d487f802f06824f3c172402b877a28e44f980fd000a19e4020806513560d34015404193e60aa451c83bd06ca0e34020882b105242cc871805900c101064f98a391556010483d8a35145a01dc05f406586a6002c00b406194721a741b28303071a0bfc08f894a80b30ef430f8663028201642e9862c80bf00041a9817880b303f44d585bf1469015e011918680ab004c9618015003e00fc02a8013004600e4321836680ab004c9618165002b004c354801480a31844168404fa33e173c02681e101ea06f415a404580720114092404984e201ba023c351006101061bc83e0806f107406440358c0203e2015c61106e9005e00b83a2804f0d4c1a34025800a018200bc00501ad00362bb8382800b00dc00b8387000a1c2c13388951fb6009404d876f025e0d041358514800b00341c38001008200dc14b8017071600149958383026637b2002c3870002010414b800502160b0c00b83870716009c1c14005800a05cc0248e1e800b00d401b887103f201041c38001002e0e2c0068da1053e36d409f81e900560dec995895f1b020b0c0278dd7000a1c6402388a6809f052c04c801e8057010401a803710e236d40f4800d1b4204fc14f81f9070e000400b838b009e4cac1c1895f1b02224c16193bb000a00ac7798dd6809f18f44534005800a16d46e783ef0992044a024d32b006f0a5c01b800d129500de06f805e806b00dc020800d006a3a3c1c3804f000100d60208387000200d4160801f006f0a7c1c38001002e0e2c17182af006e0122025c2af05c50126032803e808f0e0c1348096806b0a5c0258ec3008224e400b8383054a00d46d78051001a0354020838700024cac02a403580921c2c7ed80470f0602ec73884531aae3b940128163006a38ec91d8ef31dcd012e1c382610f3a012c93b870b1b5e05cc774404b84c2012a02ac12b1be901460b58e3a809f0b0400f404b802e0e0a023c267267501061c5800d1d423d1415381730e1636f2016c13d0126004a003c10302b9000e03680790be601e4138824b008201b4023924b111a012c99585a100063d8479a8f131ac6384c02a81a11dbd000e446807904e209cc03680470006049c042807f017a046485e807080072234995807904e209b412580410106141403680472496000c016802b004a03fc0808103017a52cc1a1808101c207742c78069217a1abc241804f0af6) (q (ReplayFast.packedGroup 5 0xc8401c855f000604d48fc88290f6604440ca811c8007000401480f90bb603bc0018117000a1b2c0b7801f023a002c07e864f10520084317400b800200a407c86cb0bb603bc00181170d3600140b7801f023a0aa42078321007203ec0888507095a053c4404003800202c400180fd1f72103c0794003800202c425786a9022204740028669003e00e401480f90006049433d80fb0ba6041c90d84130e660ef2004c3770239000e0018005802a00040148164800700040028211005219ac07c80fd000e00e42ad8031068e47b444585d302de219c1de866303b60474083801f016e41ec15481d5105236c408d90e31af60b0c12b40018002001c01c400180020d140048013004a000c00580030326003c2af856900020024009800d02de007c4548679069a01144d787c923ea26b2006c56900064604004819300020d14009800f0dce0034008804f0aee012c0a6807a802300240078aad0abe15a400f822d069a011455e915c801b0094050838d165e456c4be40038002000c012800f068a002400980d5002e0e7c00f830306ca0dec1a683bd134a26bc5cc82a921ca47ca001c00f00020d1400480130dce19ac1a394c5077a00ac01792ef00050006004800f0002001c01c800d155a18440088361001e157c63693df13e50046004800f0002001c01c800d155a157c30880130dce004400f919f06a20ef4027861f271602cc53040118012003c00380390abe000400993dd077a085c31a400d801e157c3088009002605bc00f88a90cf24c0c9ef86170ba627f2000c00700020024009800d0022003c01c816f003e26944cf805e802300144db400d801e00e400480130d6619b400280450daa20547ca93b71349002603e800f0abe1b9c004800d00aa005401f894d0b461bb441386ff0c6610dc0e180ce801b003c2af86e7001a2694002802710ce0ef48ee882713ea1bfc5fc810e801b003c2af8611001a007c6ef93dd103a205440f83bd0f363e543818629042e00cc375940f13e227cc2a18580801b003c2af816f07ee27fc3fe86408013003c2af91eb104e3ebc37f8009007e006400d801f09a2007c373804706a2467c012804321fe00449e7915b071a003200dc00f0abe47ac41386ff10521f1c2b486791bbe01140318d5d0bb626da00cc00f0abe47ac41386ff1052438c1bb8569000a08440a0888b004e05bc2e9866309ea0ef400f80190cf20aa418183192146095c0ea8a2301521372004c00f0dce0c740048819002a26dc01181372282006a011c4af00620c7400a8055001e002401286e70e360ef4198815b1f86006c17c8bf914c1003e014800f0046001c07985d314d6) (ReplayFast.packedGroup 1 0x1005203e40048007000600a401c800101f204d400280fd0ace1474088400580020014005801d022d002e000802901f2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32001 : (runProg 6 (evenMask 217) (s32001,get4 s32001 0) p32001).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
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
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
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
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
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
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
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
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4147 := (m.poolC true [21, 38] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6081 := (m.poolC false [6, 43] [48] 0 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6215 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h14 h15 h64 h78 h91 h96 h106 h109 h111 h116 h118 h120 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u79 := (R u15 Z705 15)
  have u32 := (R u96 Z1606 96)
  have u45 := (R u109 Z2295 109)
  have u52 := (R u116 Z2666 116)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have good : Claims4 f s32001 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3841,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u116 (R u68 Z1015 68) 116),(R (R (R Z4811 u14 14) u78 78) u91 91),(R u116 (R u68 Z1015 68) 116),(R u116 (R u68 Z1015 68) 116)⟩,⟨(R u68 Z1862 68),Z5576,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2747 117),(R (R Z7117 u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z169 68),(R (R Z4042 u14 14) u78 78),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1181,(R Z5073 u91 91),Z1181,Z1181⟩,⟨Z2030,Z6034,Z2030,Z2030⟩,⟨(R u121 Z2973 121),(R Z7385 u111 111),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4334 u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1367,Z5226,Z1367,Z1367⟩,⟨(R Z2240 u111 111),(R (R Z6529 u64 64) u128 128),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3335,(R (R Z7604 u64 64) u128 128),Z3335,Z3335⟩⟩,⟨⟨(R u15 Z721 15),Z4682,(R u15 Z721 15),(R u15 Z721 15)⟩,⟨Z1594,Z5398,Z1594,Z1594⟩,⟨(R Z2478 u64 64),(R (R Z6900 u64 64) u128 128),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3620,(R Z7837 u111 111),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3879,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1076,(R (R Z4843 u14 14) u78 78),Z1076,Z1076⟩,⟨Z1924,Z5701,Z1924,Z1924⟩,⟨(R u53 Z2822 53),Z7173,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z219 65),Z4166,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u120 Z1224 120),(R Z5105 u106 106),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2071,Z6146,Z2071,Z2071⟩,⟨(R u57 Z3014 57),(R (R Z7443 u64 64) u128 128),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u15 Z512 15),Z4393,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1470,Z5265,Z1470,Z1470⟩,⟨Z2285,Z6630,Z2285,Z2285⟩,⟨Z3415,(R (R Z7677 u64 64) u128 128),Z3415,Z3415⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4751 u14 14) u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R u96 Z1657 96) u128 128),(R Z5447 u91 91),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6945 u64 64) u128 128),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3690⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z3985 u14 14) u78 78),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z1124 u118 118),(R (R (R Z4863 u14 14) u78 78) u106 106),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z1961,Z5751,Z1961,Z1961⟩,⟨(R u57 Z2914 57),(R (R Z7226 u64 64) u128 128),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z332 u79 79),Z4226,(R Z332 u79 79),(R Z332 u79 79)⟩,⟨Z1299,(R Z5152 u106 106),Z1299,Z1299⟩,⟨Z2143,Z6254,Z2143,Z2143⟩,⟨(R u116 Z3092 116),Z7492,(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4516 u106 106),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1498 u125 125),Z5305,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2360,Z6718,Z2360,Z2360⟩,⟨Z3527,(R (R Z7726 u64 64) u128 128),Z3527,Z3527⟩⟩,⟨⟨Z905,(R (R Z4770 u14 14) u78 78),Z905,Z905⟩,⟨Z1744,(R Z5479 u91 91),Z1744,Z1744⟩,⟨(R Z2637 u52 52),(R (R Z7000 u64 64) u128 128),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3732⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R (R Z4011 u14 14) u78 78) u106 106),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1160,(R (R Z4891 u14 14) u78 78),Z1160,Z1160⟩,⟨Z2001,Z5841,Z2001,Z2001⟩,⟨(R u121 Z2938 121),(R Z7287 u111 111),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4276 u106 106),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1335,Z5196,Z1335,Z1335⟩,⟨Z2200,Z6422,Z2200,Z2200⟩,⟨(R (R (R Z3206 u118 118) u125 125) u128 128),(R (R Z7538 u64 64) u128 128),(R (R (R Z3206 u118 118) u125 125) u128 128),(R (R (R Z3206 u118 118) u125 125) u128 128)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4583 u106 106),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1544,Z5354,Z1544,Z1544⟩,⟨Z2418,(R (R Z6847 u64 64) u128 128),Z2418,Z2418⟩,⟨Z3572,(R Z7779 u111 111),Z3572,Z3572⟩⟩,⟨⟨(R Z969 u91 91),(R (R Z4790 u14 14) u78 78),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1815,Z5533,Z1815,Z1815⟩,⟨(R u116 Z2706 116),Z7044,(R u116 Z2706 116),(R u116 Z2706 116)⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3860,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u53 Z1032 53),(R (R (R Z4816 u14 14) u78 78) u106 106),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u53 Z1874 53),Z5661,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2758 53),(R (R Z7127 u64 64) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z173 68),(R (R Z4048 u14 14) u78 78),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1205 u56 56),(R Z5078 u106 106),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2055 u56 56),Z6054,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z2979 121),(R (R (R Z7396 u64 64) u111 111) u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z436,(R Z4350 u91 91),Z436,Z436⟩,⟨(R Z1415 u32 32),Z5233,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2245,Z6542,Z2245,Z2245⟩,⟨Z3352,Z7633,Z3352,Z3352⟩⟩,⟨⟨(R u15 Z725 15),Z4690,(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R u96 Z1635 96),Z5411,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2495,Z6907,Z2495,Z2495⟩,⟨Z3639,(R (R (R Z7847 u64 64) u111 111) u128 128),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3883,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1090,(R (R Z4848 u14 14) u78 78),Z1090,Z1090⟩,⟨Z1933,(R Z5715 u106 106),Z1933,Z1933⟩,⟨(R u120 (R u117 Z2836 117) 120),(R (R Z7187 u64 64) u128 128),(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨Z270,Z4181,Z270,Z270⟩,⟨(R u57 Z1239 57),Z5113,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2078,Z6178,Z2078,Z2078⟩,⟨(R u121 Z3028 121),(R Z7458 u111 111),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R Z541 u79 79),Z4410,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1474,(R Z5272 u106 106),Z1474,Z1474⟩,⟨(R Z2291 u106 106),Z6654,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3422,(R (R (R Z7686 u64 64) u111 111) u128 128),Z3422,Z3422⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4756 u14 14) u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1689 65),(R Z5455 u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2582 u52 52),Z6950,(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3707⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R (R Z3990 u14 14) u78 78) u91 91),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z1128 u118 118),(R (R Z4869 u14 14) u78 78),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R Z1971 u118 118),(R Z5769 u106 106),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u57 Z2921 57),(R (R Z7247 u64 64) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z339 4),Z4234,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1310,Z5158,Z1310,Z1310⟩,⟨Z2151,Z6310,Z2151,Z2151⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7511 u64 64) u128 128),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4556 u106 106),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1507,(R (R Z5317 u91 91) u106 106),Z1507,Z1507⟩,⟨(R (R Z2371 u14 14) u45 45),Z6751,(R (R Z2371 u14 14) u45 45),(R (R Z2371 u14 14) u45 45)⟩,⟨Z3538,(R (R Z7747 u64 64) u128 128),Z3538,Z3538⟩⟩,⟨⟨Z914,(R (R Z4775 u14 14) u78 78),Z914,Z914⟩,⟨(R Z1763 u106 106),(R Z5494 u91 91),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u116 Z2648 116),(R Z7006 u111 111),(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3758⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4023 u14 14) u78 78),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1164,(R (R Z4896 u14 14) u78 78),Z1164,Z1164⟩,⟨Z2007,Z5852,Z2007,Z2007⟩,⟨(R (R u121 Z2945 121) u125 125),Z7298,(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨(R u68 Z377 68),Z4302,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1339,(R Z5208 u91 91),Z1339,Z1339⟩,⟨Z2215,Z6450,Z2215,Z2215⟩,⟨(R Z3232 u64 64),(R (R (R Z7565 u64 64) u111 111) u128 128),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u15 Z709 15),Z4597,(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R u15 Z1565 15),Z5366,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2454,(R (R Z6868 u64 64) u128 128),Z2454,Z2454⟩,⟨Z3579,(R Z7788 u111 111),Z3579,Z3579⟩⟩,⟨⟨(R u4 Z978 4),(R (R Z4796 u14 14) u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1825 4),Z5541,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2721 53),Z7069,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3866,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u117 Z1058 117),(R (R Z4821 u14 14) u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1903 117),(R Z5670 u106 106),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2762 53),Z7140,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4130 u91 91),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u120 Z1212 120),Z5083,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2061,Z6081,Z2061,Z2061⟩,⟨(R u57 Z3000 57),(R (R Z7422 u64 64) u128 128),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z464,(R Z4365 u91 91),Z464,Z464⟩,⟨(R u96 Z1432 96),Z5251,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2264,(R (R Z6566 u64 64) u128 128),Z2264,Z2264⟩,⟨Z3359,Z7652,Z3359,Z3359⟩⟩,⟨⟨(R u15 Z731 15),Z4706,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u96 Z1643 96),(R (R Z5421 u91 91) u106 106),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R (R Z2503 u111 111) u128 128),Z6917,(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3915 u91 91),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1098,(R (R Z4853 u14 14) u78 78),Z1098,Z1098⟩,⟨Z1942,Z5722,Z1942,Z1942⟩,⟨(R u117 Z2846 117),(R Z7199 u111 111),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R Z279 u78 78),(R Z4194 u91 91),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R u121 Z1270 121),Z5133,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2123 121),Z6197,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z3050 u91 91),(R Z7476 u111 111),(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨Z546,Z4418,Z546,Z546⟩,⟨Z1479,Z5279,Z1479,Z1479⟩,⟨(R u109 Z2330 109),(R Z6679 u111 111),(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨Z3470,(R (R Z7696 u64 64) u128 128),Z3470,Z3470⟩⟩,⟨⟨Z882,(R (R Z4761 u14 14) u78 78),Z882,Z882⟩,⟨(R u65 Z1700 65),(R Z5463 u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2600 116),Z6961,(R u116 Z2600 116),(R u116 Z2600 116)⟩,Z3718⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z3994 u14 14) u78 78),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1135,(R (R Z4874 u14 14) u78 78),Z1135,Z1135⟩,⟨(R Z1976 u118 118),(R Z5781 u106 106),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u57 Z2928 57),Z7260,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z346 4),Z4252,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1315,Z5173,Z1315,Z1315⟩,⟨Z2159,Z6350,Z2159,Z2159⟩,⟨(R Z3179 u64 64),Z7517,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4566 u106 106),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u96 Z1527 96),(R Z5326 u91 91),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2388,(R (R Z6792 u64 64) u128 128),Z2388,Z2388⟩,⟨Z3546,(R (R Z7762 u64 64) u128 128),Z3546,Z3546⟩⟩,⟨⟨Z924,(R (R Z4781 u14 14) u78 78),Z924,Z924⟩,⟨Z1787,(R Z5507 u91 91),Z1787,Z1787⟩,⟨(R u116 Z2694 116),(R (R Z7021 u64 64) u128 128),(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3775⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4029 u14 14) u78 78),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1172,(R (R Z4903 u14 14) u78 78),Z1172,Z1172⟩,⟨Z2016,Z5868,Z2016,Z2016⟩,⟨(R u57 Z2949 57),(R (R Z7319 u64 64) u128 128),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z387,Z4310,Z387,Z387⟩,⟨Z1347,(R Z5213 u91 91),Z1347,Z1347⟩,⟨Z2224,Z6470,Z2224,Z2224⟩,⟨Z3237,Z7578,Z3237,Z3237⟩⟩,⟨⟨(R u15 Z713 15),Z4652,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u15 Z1569 15),(R Z5376 u106 106),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2461,(R Z6878 u111 111),Z2461,Z2461⟩,⟨Z3586,(R Z7805 u111 111),Z3586,Z3586⟩⟩,⟨⟨(R u68 Z999 68),(R (R (R Z4801 u14 14) u78 78) u91 91),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1836 4),Z5552,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2726 53),Z7086,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3809⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3875,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u117 Z1065 117),(R (R Z4838 u14 14) u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u117 (R u109 Z1911 109) 117),Z5679,(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨(R u53 Z2818 53),(R Z7164 u111 111),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z212 65),Z4147,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u120 Z1218 120),(R (R Z5092 u91 91) u106 106),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨(R u120 Z2066 120),Z6114,(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u57 Z3010 57),(R (R Z7433 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z490 u106 106),Z4374,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u96 Z1439 96),(R Z5258 u106 106),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2274,(R (R Z6597 u64 64) u128 128),Z2274,Z2274⟩,⟨Z3378,Z7669,Z3378,Z3378⟩⟩,⟨⟨(R u96 Z804 96),Z4722,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u96 Z1653 96),(R Z5428 u91 91),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6932,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3683⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z3978 u14 14) u78 78),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1110,(R (R Z4858 u14 14) u78 78),Z1110,Z1110⟩,⟨Z1950,Z5736,Z1950,Z1950⟩,⟨(R u120 (R u116 Z2892 116) 120),Z7205,(R u120 (R u116 Z2892 116) 120),(R u120 (R u116 Z2892 116) 120)⟩⟩,⟨⟨Z323,Z4206,Z323,Z323⟩,⟨(R Z1282 u91 91),Z5141,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2137,Z6214,Z2137,Z2137⟩,⟨(R Z3075 u64 64),(R Z7483 u111 111),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u4 Z555 4),Z4505,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1490,Z5296,Z1490,Z1490⟩,⟨(R (R u109 Z2346 109) u125 125),(R (R Z6698 u64 64) u128 128),(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨Z3491,Z7714,Z3491,Z3491⟩⟩,⟨⟨Z895,(R (R Z4766 u14 14) u78 78),Z895,Z895⟩,⟨Z1729,(R Z5474 u91 91),Z1729,Z1729⟩,⟨Z2613,(R (R Z6981 u64 64) u128 128),Z2613,Z2613⟩,Z3724⟩⟩,⟨⟨⟨(R u4 Z147 4),(R (R Z4004 u14 14) u78 78),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1153,(R (R Z4886 u14 14) u78 78),Z1153,Z1153⟩,⟨Z1986,Z5801,Z1986,Z1986⟩,⟨(R u121 Z2933 121),(R Z7275 u111 111),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z353 4),Z4268,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1328,Z5178,Z1328,Z1328⟩,⟨Z2189,Z6378,Z2189,Z2189⟩,⟨Z3183,(R (R Z7530 u64 64) u128 128),Z3183,Z3183⟩⟩,⟨⟨Z595,(R Z4577 u106 106),Z595,Z595⟩,⟨Z1533,Z5333,Z1533,Z1533⟩,⟨(R u15 Z2408 15),Z6809,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨Z3563,Z7771,Z3563,Z3563⟩⟩,⟨⟨(R Z964 u91 91),(R (R Z4785 u14 14) u78 78),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1805,Z5526,Z1805,Z1805⟩,⟨(R u116 Z2700 116),(R (R Z7033 u64 64) u128 128),(R u116 Z2700 116),(R u116 Z2700 116)⟩,Z3782⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4037 u14 14) u78 78),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1177,(R Z5063 u106 106),Z1177,Z1177⟩,⟨Z2026,Z5990,Z2026,Z2026⟩,⟨(R u57 Z2953 57),(R Z7359 u111 111),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4322 u91 91),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1355,(R Z5219 u91 91),Z1355,Z1355⟩,⟨(R Z2236 u111 111),Z6494,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R (R (R Z3261 u111 111) u125 125) u128 128),Z7589,(R (R (R Z3261 u111 111) u125 125) u128 128),(R (R (R Z3261 u111 111) u125 125) u128 128)⟩⟩,⟨⟨(R u15 Z717 15),Z4666,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u15 Z1573 15),(R Z5381 u106 106),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2469,Z6887,Z2469,Z2469⟩,⟨Z3594,(R (R Z7814 u64 64) u128 128),Z3594,Z3594⟩⟩,⟨⟨(R u68 Z1008 68),(R (R (R Z4806 u14 14) u78 78) u91 91),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u116 (R u68 Z1854 68) 116),Z5569,(R u116 (R u68 Z1854 68) 116),(R u116 (R u68 Z1854 68) 116)⟩,⟨(R u53 Z2736 53),Z7097,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3854,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u116 (R u68 Z1016 68) 116),(R (R (R Z4812 u14 14) u78 78) u91 91),(R u116 (R u68 Z1016 68) 116),(R u116 (R u68 Z1016 68) 116)⟩,⟨(R u116 (R u68 Z1863 68) 116),Z5586,(R u116 (R u68 Z1863 68) 116),(R u116 (R u68 Z1863 68) 116)⟩,⟨(R u117 Z2748 117),Z7118,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z170 68),(R (R Z4044 u14 14) u78 78),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1182,Z5074,Z1182,Z1182⟩,⟨Z2032,Z6038,Z2032,Z2032⟩,⟨(R u121 Z2974 121),(R Z7389 u111 111),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4342 u91 91),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1394,Z5228,Z1394,Z1394⟩,⟨(R Z2241 u111 111),(R (R Z6530 u64 64) u128 128),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3337,(R (R Z7622 u64 64) u128 128),Z3337,Z3337⟩⟩,⟨⟨(R u15 Z722 15),Z4685,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R (R Z1605 u79 79) u91 91),Z5401,(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨(R Z2480 u64 64),Z6902,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3633,(R (R Z7839 u64 64) u128 128),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3880,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1079,(R (R Z4844 u14 14) u78 78),Z1079,Z1079⟩,⟨Z1928,Z5707,Z1928,Z1928⟩,⟨(R u120 (R u117 Z2833 117) 120),Z7175,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨Z228,Z4170,Z228,Z228⟩,⟨(R u120 (R u96 Z1226 96) 120),Z5106,(R u120 (R u96 Z1226 96) 120),(R u120 (R u96 Z1226 96) 120)⟩,⟨(R u120 Z2072 120),(R (R Z6166 u64 64) u128 128),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u57 Z3015 57),(R Z7450 u111 111),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z517,Z4394,Z517,Z517⟩,⟨Z1471,Z5266,Z1471,Z1471⟩,⟨Z2287,Z6634,Z2287,Z2287⟩,⟨Z3417,(R Z7679 u111 111),Z3417,Z3417⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4752 u14 14) u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z5448 u91 91),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6946,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3691⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z3986 u14 14) u78 78),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z1125 u118 118),(R (R (R Z4865 u14 14) u78 78) u106 106),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1963,(R Z5754 u106 106),Z1963,Z1963⟩,⟨(R u57 Z2917 57),(R (R Z7237 u64 64) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z333 u79 79),Z4228,(R Z333 u79 79),(R Z333 u79 79)⟩,⟨Z1300,(R Z5154 u106 106),Z1300,Z1300⟩,⟨Z2145,Z6270,Z2145,Z2145⟩,⟨(R u116 Z3093 116),(R (R Z7500 u64 64) u128 128),(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨(R u4 Z566 4),Z4529,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1499 u125 125),Z5311,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2362,(R (R Z6730 u64 64) u128 128),Z2362,Z2362⟩,⟨Z3530,(R (R Z7729 u64 64) u128 128),Z3530,Z3530⟩⟩,⟨⟨Z908,(R (R Z4772 u14 14) u78 78),Z908,Z908⟩,⟨(R Z1760 u106 106),(R Z5480 u91 91),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2639,Z7001,Z2639,Z2639⟩,Z3747⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R (R Z4012 u14 14) u78 78) u106 106),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1161,(R (R Z4892 u14 14) u78 78),Z1161,Z1161⟩,⟨Z2002,Z5842,Z2002,Z2002⟩,⟨(R u121 Z2942 121),(R (R Z7289 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z371 68),Z4278,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1336,Z5197,Z1336,Z1336⟩,⟨Z2207,Z6426,Z2207,Z2207⟩,⟨(R (R (R Z3208 u118 118) u125 125) u128 128),(R (R Z7545 u64 64) u128 128),(R (R (R Z3208 u118 118) u125 125) u128 128),(R (R (R Z3208 u118 118) u125 125) u128 128)⟩⟩,⟨⟨(R u15 Z706 15),(R Z4584 u106 106),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R Z1551 u78 78),Z5356,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u15 Z2419 15),(R Z6853 u111 111),(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨Z3574,(R (R Z7781 u64 64) u128 128),Z3574,Z3574⟩⟩,⟨⟨Z970,(R (R Z4792 u14 14) u78 78),Z970,Z970⟩,⟨Z1816,Z5535,Z1816,Z1816⟩,⟨(R u120 (R u116 Z2709 116) 120),Z7048,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3861,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u53 Z1038 53),(R (R Z4817 u14 14) u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u53 Z1883 53),Z5662,(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u53 Z2759 53),Z7128,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z174 68),Z4122,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R (R Z1208 u32 32) u56 56),Z5079,(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨(R Z2056 u56 56),Z6062,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u121 Z2981 121),Z7398,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z440,(R Z4358 u91 91),Z440,Z440⟩,⟨(R Z1419 u32 32),Z5234,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2248,Z6546,Z2248,Z2248⟩,⟨Z3353,Z7634,Z3353,Z3353⟩⟩,⟨⟨(R u15 Z728 15),Z4692,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u96 Z1637 96),Z5417,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2498,Z6909,Z2498,Z2498⟩,⟨Z3641,(R (R (R Z7850 u64 64) u111 111) u128 128),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3884,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1091,(R (R (R Z4849 u14 14) u78 78) u106 106),Z1091,Z1091⟩,⟨Z1935,(R Z5716 u106 106),Z1935,Z1935⟩,⟨(R u117 Z2843 117),Z7191,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z275 u78 78),Z4182,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u57 Z1242 57),Z5114,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2083,Z6182,Z2083,Z2083⟩,⟨(R u121 Z3036 121),(R (R Z7460 u64 64) u128 128),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R Z543 u91 91),Z4413,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1475,(R Z5275 u106 106),Z1475,Z1475⟩,⟨(R Z2292 u106 106),(R Z6662 u111 111),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3425,Z7688,Z3425,Z3425⟩⟩,⟨⟨Z859,(R (R Z4757 u14 14) u78 78),Z859,Z859⟩,⟨(R u65 Z1692 65),(R Z5457 u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2583 u52 52),Z6951,(R Z2583 u52 52),(R Z2583 u52 52)⟩,Z3710⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R (R Z3991 u14 14) u78 78) u91 91),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1129,(R (R Z4870 u14 14) u78 78),Z1129,Z1129⟩,⟨(R Z1973 u118 118),(R Z5772 u106 106),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u57 Z2922 57),Z7248,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z340 4),Z4242,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1311,Z5162,Z1311,Z1311⟩,⟨Z2154,Z6326,Z2154,Z2154⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7512,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4562 u106 106),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1509,(R Z5318 u91 91),Z1509,Z1509⟩,⟨(R u109 Z2376 109),(R (R Z6763 u64 64) u128 128),(R u109 Z2376 109),(R u109 Z2376 109)⟩,⟨Z3539,(R (R Z7753 u64 64) u128 128),Z3539,Z3539⟩⟩,⟨⟨Z915,(R (R Z4777 u14 14) u78 78),Z915,Z915⟩,⟨(R Z1764 u106 106),(R Z5498 u91 91),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u116 Z2649 116),(R (R Z7008 u64 64) u128 128),(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3759⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4024 u14 14) u78 78),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1165,(R (R Z4897 u14 14) u78 78),Z1165,Z1165⟩,⟨Z2009,Z5855,Z2009,Z2009⟩,⟨Z2946,Z7303,Z2946,Z2946⟩⟩,⟨⟨(R u68 Z378 68),Z4305,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1340,(R Z5210 u91 91),Z1340,Z1340⟩,⟨Z2217,Z6454,Z2217,Z2217⟩,⟨(R Z3233 u64 64),Z7569,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u15 Z710 15),Z4602,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1566,Z5372,Z1566,Z1566⟩,⟨Z2455,(R Z6871 u111 111),Z2455,Z2455⟩,⟨Z3582,(R (R Z7790 u64 64) u128 128),Z3582,Z3582⟩⟩,⟨⟨(R u4 Z982 4),(R (R Z4797 u14 14) u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1827 4),(R Z5544 u106 106),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2722 53),(R Z7079 u111 111),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3868,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u117 Z1059 117),(R (R Z4823 u14 14) u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u117 (R u109 Z1905 109) 117),(R Z5671 u106 106),(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨(R u53 Z2763 53),(R Z7142 u111 111),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u65 Z206 65),Z4134,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u96 Z1213 96),Z5085,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u120 Z2062 120),Z6086,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u57 Z3001 57),Z7428,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R Z466 u14 14),(R Z4366 u91 91),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R u96 Z1433 96),Z5252,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2267,(R (R Z6567 u64 64) u128 128),Z2267,Z2267⟩,⟨Z3373,(R Z7657 u111 111),Z3373,Z3373⟩⟩,⟨⟨Z758,Z4707,Z758,Z758⟩,⟨(R u96 Z1644 96),(R Z5422 u91 91),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R (R Z2504 u111 111) u128 128),Z6923,(R (R Z2504 u111 111) u128 128),(R (R Z2504 u111 111) u128 128)⟩,Z3675⟩⟩,⟨⟨⟨Z35,(R Z3934 u106 106),Z35,Z35⟩,⟨Z1101,(R (R Z4854 u14 14) u78 78),Z1101,Z1101⟩,⟨Z1945,Z5723,Z1945,Z1945⟩,⟨(R u117 Z2847 117),(R (R Z7201 u64 64) u128 128),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R Z280 u78 78),Z4197,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R u121 Z1271 121),Z5136,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2125 121),Z6206,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3052,(R (R Z7478 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R u4 Z548 4),(R Z4474 u106 106),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1481,Z5292,Z1481,Z1481⟩,⟨(R (R (R u109 Z2342 109) u111 111) u125 125),(R (R Z6685 u64 64) u128 128),(R (R (R u109 Z2342 109) u111 111) u125 125),(R (R (R u109 Z2342 109) u111 111) u125 125)⟩,⟨Z3471,Z7699,Z3471,Z3471⟩⟩,⟨⟨Z885,(R (R Z4762 u14 14) u78 78),Z885,Z885⟩,⟨Z1706,(R (R Z5466 u91 91) u106 106),Z1706,Z1706⟩,⟨(R u116 Z2601 116),(R Z6968 u111 111),(R u116 Z2601 116),(R u116 Z2601 116)⟩,Z3719⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z3996 u14 14) u78 78),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1137,(R (R Z4875 u14 14) u78 78),Z1137,Z1137⟩,⟨Z1977,Z5796,Z1977,Z1977⟩,⟨(R u57 Z2929 57),Z7261,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4254 u91 91),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1316,Z5175,Z1316,Z1316⟩,⟨Z2160,Z6358,Z2160,Z2160⟩,⟨(R Z3180 u64 64),(R (R Z7521 u64 64) u128 128),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4568 u106 106),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u96 Z1528 96),Z5329,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R (R Z2400 u78 78) u106 106),Z6793,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3547,(R Z7763 u111 111),Z3547,Z3547⟩⟩,⟨⟨Z928,(R (R Z4782 u14 14) u78 78),Z928,Z928⟩,⟨Z1793,(R Z5508 u91 91),Z1793,Z1793⟩,⟨(R u120 (R u116 Z2697 116) 120),(R (R Z7026 u64 64) u128 128),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,Z3776⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4030 u14 14) u78 78),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1174,Z5057,Z1174,Z1174⟩,⟨Z2022,Z5970,Z2022,Z2022⟩,⟨(R u57 Z2950 57),(R (R Z7342 u64 64) u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4311,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1349,(R Z5215 u91 91),Z1349,Z1349⟩,⟨Z2225,Z6474,Z2225,Z2225⟩,⟨(R (R (R Z3258 u111 111) u125 125) u128 128),Z7579,(R (R (R Z3258 u111 111) u125 125) u128 128),(R (R (R Z3258 u111 111) u125 125) u128 128)⟩⟩,⟨⟨(R u15 Z714 15),Z4654,(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u15 Z1570 15),(R Z5377 u106 106),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2463,(R (R (R Z6882 u64 64) u111 111) u128 128),Z2463,Z2463⟩,⟨Z3589,(R (R Z7807 u64 64) u128 128),Z3589,Z3589⟩⟩,⟨⟨(R u68 Z1002 68),(R (R (R Z4802 u14 14) u78 78) u91 91),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1848 68),Z5553,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2729 53),Z7090,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3876,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u117 Z1067 117),(R (R (R Z4839 u14 14) u78 78) u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1913 117),Z5687,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2819 53),(R (R Z7166 u64 64) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4150 u106 106),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u96 Z1219 96),(R Z5100 u91 91),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2067,Z6122,Z2067,Z2067⟩,⟨(R u57 Z3011 57),Z7438,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4377,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R Z1444 u91 91),Z5259,(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2275,(R (R Z6598 u64 64) u128 128),Z2275,Z2275⟩,⟨Z3380,(R (R Z7672 u64 64) u128 128),Z3380,Z3380⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4726,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R (R u96 Z1654 96) u128 128),(R Z5429 u91 91),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6937,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3684⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z3980 u14 14) u78 78),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1113,(R (R (R Z4859 u14 14) u78 78) u106 106),Z1113,Z1113⟩,⟨Z1951,Z5737,Z1951,Z1951⟩,⟨(R u120 Z2895 120),(R (R Z7214 u64 64) u128 128),(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨(R Z328 u79 79),Z4210,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1288,Z5142,Z1288,Z1288⟩,⟨Z2138,Z6215,Z2138,Z2138⟩,⟨(R Z3076 u52 52),(R (R Z7485 u64 64) u128 128),(R Z3076 u52 52),(R Z3076 u52 52)⟩⟩,⟨⟨(R u4 Z560 4),Z4506,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1495 u125 125),Z5297,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R (R (R u109 Z2347 109) u111 111) u125 125),(R (R (R Z6705 u64 64) u111 111) u128 128),(R (R (R u109 Z2347 109) u111 111) u125 125),(R (R (R u109 Z2347 109) u111 111) u125 125)⟩,⟨Z3493,Z7718,Z3493,Z3493⟩⟩,⟨⟨Z897,(R (R Z4767 u14 14) u78 78),Z897,Z897⟩,⟨Z1734,(R Z5475 u91 91),Z1734,Z1734⟩,⟨(R Z2634 u52 52),Z6983,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3726⟩⟩,⟨⟨⟨(R u4 Z148 4),(R (R Z4008 u14 14) u78 78),(R u4 Z148 4),(R u4 Z148 4)⟩,⟨Z1155,(R (R Z4887 u14 14) u78 78),Z1155,Z1155⟩,⟨Z1990,Z5802,Z1990,Z1990⟩,⟨(R u121 Z2934 121),(R (R Z7282 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z361 68),Z4270,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1329,Z5186,Z1329,Z1329⟩,⟨Z2194,(R (R Z6398 u64 64) u128 128),Z2194,Z2194⟩,⟨(R Z3184 u64 64),Z7531,(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨Z599,(R Z4578 u106 106),Z599,Z599⟩,⟨(R u96 Z1537 96),Z5338,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2409,(R (R Z6828 u64 64) u128 128),Z2409,Z2409⟩,⟨Z3566,(R Z7773 u111 111),Z3566,Z3566⟩⟩,⟨⟨Z966,(R (R Z4787 u14 14) u78 78),Z966,Z966⟩,⟨Z1808,Z5530,Z1808,Z1808⟩,⟨(R u120 (R u116 Z2703 116) 120),(R (R (R Z7035 u64 64) u111 111) u128 128),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,Z3783⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4038 u14 14) u78 78),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1178,Z5064,Z1178,Z1178⟩,⟨(R Z2027 u111 111),Z6002,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u57 Z2954 57),(R (R Z7361 u64 64) u128 128),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4326 u91 91),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1358,(R Z5221 u91 91),Z1358,Z1358⟩,⟨(R Z2237 u111 111),Z6501,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R (R Z3263 u111 111) u125 125),(R (R Z7596 u64 64) u128 128),(R (R Z3263 u111 111) u125 125),(R (R Z3263 u111 111) u125 125)⟩⟩,⟨⟨(R u15 Z718 15),Z4667,(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u96 Z1581 96),Z5383,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2472,Z6888,Z2472,Z2472⟩,⟨Z3596,(R (R (R Z7816 u64 64) u111 111) u128 128),Z3596,Z3596⟩⟩,⟨⟨(R u68 Z1010 68),(R (R (R Z4807 u14 14) u78 78) u91 91),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1857 68),Z5570,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2742 117),Z7098,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3858,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1023,(R (R Z4814 u14 14) u78 78),Z1023,Z1023⟩,⟨(R u116 (R u68 Z1864 68) 116),Z5654,(R u116 (R u68 Z1864 68) 116),(R u116 (R u68 Z1864 68) 116)⟩,⟨(R u117 Z2751 117),Z7119,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z171 68),(R (R Z4046 u14 14) u78 78),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1185,Z5076,Z1185,Z1185⟩,⟨Z2035,Z6042,Z2035,Z2035⟩,⟨(R u121 Z2976 121),(R (R Z7391 u64 64) u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4345 u91 91),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1398,Z5229,Z1398,Z1398⟩,⟨Z2242,Z6534,Z2242,Z2242⟩,⟨Z3339,(R (R Z7626 u64 64) u128 128),Z3339,Z3339⟩⟩,⟨⟨(R u15 Z723 15),Z4686,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u96 Z1633 96),Z5402,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2491,Z6903,Z2491,Z2491⟩,⟨Z3635,(R (R (R Z7841 u64 64) u111 111) u128 128),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3881,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1087,(R (R Z4846 u14 14) u78 78),Z1087,Z1087⟩,⟨Z1929,(R Z5708 u106 106),Z1929,Z1929⟩,⟨(R u120 (R u117 Z2834 117) 120),Z7177,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨(R Z249 u14 14),Z4171,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u120 (R u96 Z1228 96) 120),Z5108,(R u120 (R u96 Z1228 96) 120),(R u120 (R u96 Z1228 96) 120)⟩,⟨(R u120 Z2073 120),Z6170,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u121 Z3026 121),(R (R Z7452 u64 64) u128 128),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z523,Z4398,Z523,Z523⟩,⟨Z1472,(R Z5268 u106 106),Z1472,Z1472⟩,⟨(R Z2289 u106 106),(R Z6642 u111 111),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3418,(R (R Z7681 u64 64) u128 128),Z3418,Z3418⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4753 u14 14) u78 78) u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1663 1),(R Z5452 u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2560,Z6948,Z2560,Z2560⟩,Z3692⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z3987 u14 14) u78 78),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z1126 u118 118),(R (R (R Z4866 u14 14) u78 78) u106 106),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z1965,(R Z5759 u106 106),Z1965,Z1965⟩,⟨(R u57 Z2918 57),Z7239,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z334,Z4230,Z334,Z334⟩,⟨Z1302,(R Z5155 u106 106),Z1302,Z1302⟩,⟨Z2147,(R (R Z6290 u64 64) u128 128),Z2147,Z2147⟩,⟨(R u116 Z3098 116),Z7503,(R u116 Z3098 116),(R u116 Z3098 116)⟩⟩,⟨⟨(R u68 Z574 68),Z4552,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1500,Z5312,Z1500,Z1500⟩,⟨Z2365,Z6740,Z2365,Z2365⟩,⟨Z3531,(R (R (R Z7731 u64 64) u111 111) u128 128),Z3531,Z3531⟩⟩,⟨⟨Z911,(R (R Z4773 u14 14) u78 78),Z911,Z911⟩,⟨Z1761,(R Z5491 u91 91),Z1761,Z1761⟩,⟨(R u116 Z2645 116),Z7002,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3749⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4016 u14 14) u78 78),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1162,(R (R Z4893 u14 14) u78 78),Z1162,Z1162⟩,⟨Z2003,Z5845,Z2003,Z2003⟩,⟨(R u121 Z2943 121),(R (R (R Z7291 u64 64) u111 111) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z372 68),Z4290,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1337,Z5201,Z1337,Z1337⟩,⟨Z2210,Z6430,Z2210,Z2210⟩,⟨(R (R Z3209 u118 118) u125 125),(R (R Z7556 u64 64) u128 128),(R (R Z3209 u118 118) u125 125),(R (R Z3209 u118 118) u125 125)⟩⟩,⟨⟨(R u15 Z707 15),(R Z4585 u106 106),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1553,Z5358,Z1553,Z1553⟩,⟨(R u15 Z2420 15),(R (R Z6855 u64 64) u128 128),(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3575,(R Z7784 u111 111),Z3575,Z3575⟩⟩,⟨⟨(R u4 Z973 4),(R (R Z4793 u14 14) u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1818,Z5536,Z1818,Z1818⟩,⟨(R u120 (R u116 Z2710 116) 120),(R Z7050 u111 111),(R u120 (R u116 Z2710 116) 120),(R u120 (R u116 Z2710 116) 120)⟩,Z3791⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3862,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u117 Z1053 117),(R (R Z4819 u14 14) u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u53 Z1887 53),(R Z5663 u106 106),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u53 Z2760 53),(R Z7134 u111 111),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u1 Z176 1),Z4126,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u96 Z1210 96),Z5081,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2058,Z6074,Z2058,Z2058⟩,⟨(R Z2998 u106 106),(R Z7408 u111 111),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4361 u91 91),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R Z1420 u32 32),Z5247,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2254,Z6550,Z2254,Z2254⟩,⟨Z3355,(R (R Z7642 u64 64) u128 128),Z3355,Z3355⟩⟩,⟨⟨(R u15 Z729 15),Z4698,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u96 Z1638 96),(R Z5419 u91 91),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R (R Z2501 u111 111) u128 128),(R Z6914 u111 111),(R (R Z2501 u111 111) u128 128),(R (R Z2501 u111 111) u128 128)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3885,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1092,(R (R Z4850 u14 14) u78 78),Z1092,Z1092⟩,⟨Z1937,Z5718,Z1937,Z1937⟩,⟨(R u117 Z2844 117),Z7194,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R Z276 u78 78),Z4186,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u57 Z1248 57),Z5127,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2086 57),Z6186,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3037 121),(R Z7465 u111 111),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z4414,(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1476,(R Z5276 u106 106),Z1476,Z1476⟩,⟨(R Z2294 u106 106),(R (R Z6670 u64 64) u128 128),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3463,Z7689,Z3463,Z3463⟩⟩,⟨⟨Z864,(R (R (R Z4758 u14 14) u78 78) u106 106),Z864,Z864⟩,⟨(R u65 Z1694 65),(R Z5458 u91 91),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2584 u52 52),Z6952,(R Z2584 u52 52),(R Z2584 u52 52)⟩,Z3713⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R (R Z3992 u14 14) u78 78) u91 91),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1130,(R (R Z4871 u14 14) u78 78),Z1130,Z1130⟩,⟨(R Z1974 u118 118),(R Z5773 u106 106),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u57 Z2926 57),(R Z7254 u111 111),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z341 4),Z4245,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1312,Z5163,Z1312,Z1312⟩,⟨Z2155,Z6330,Z2155,Z2155⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7513,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4564 u106 106),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1518,(R Z5320 u91 91),Z1518,Z1518⟩,⟨(R u109 Z2377 109),Z6779,(R u109 Z2377 109),(R u109 Z2377 109)⟩,⟨Z3540,(R (R Z7758 u64 64) u128 128),Z3540,Z3540⟩⟩,⟨⟨Z916,(R (R Z4778 u14 14) u78 78),Z916,Z916⟩,⟨Z1765,(R Z5501 u91 91),Z1765,Z1765⟩,⟨Z2665,(R Z7013 u111 111),Z2665,Z2665⟩,Z3762⟩⟩,⟨⟨⟨(R u68 Z159 68),(R (R Z4026 u14 14) u78 78),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1167,(R (R Z4901 u14 14) u78 78),Z1167,Z1167⟩,⟨Z2010,Z5856,Z2010,Z2010⟩,⟨(R u57 Z2947 57),(R Z7304 u111 111),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u68 Z379 68),Z4306,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1343,(R Z5211 u91 91),Z1343,Z1343⟩,⟨Z2219,Z6462,Z2219,Z2219⟩,⟨(R Z3234 u64 64),(R Z7575 u111 111),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u15 Z711 15),Z4613,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u15 Z1567 15),(R Z5373 u106 106),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2458,(R (R Z6873 u64 64) u128 128),Z2458,Z2458⟩,⟨Z3583,(R (R Z7793 u64 64) u128 128),Z3583,Z3583⟩⟩,⟨⟨(R u4 Z984 4),(R (R Z4798 u14 14) u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1831 4),(R Z5545 u106 106),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2724 53),(R (R Z7081 u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3873,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u117 Z1062 117),(R (R Z4824 u14 14) u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 Z1907 117),Z5673,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2806,(R (R Z7144 u64 64) u128 128),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z207 65),Z4142,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u96 Z1216 96),Z5087,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u120 Z2064 120),(R (R Z6098 u64 64) u128 128),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u57 Z3002 57),Z7429,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4367 u91 91),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1436,Z5253,Z1436,Z1436⟩,⟨Z2268,Z6578,Z2268,Z2268⟩,⟨Z3375,(R (R Z7659 u64 64) u128 128),Z3375,Z3375⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z4708,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u96 Z1646 96),(R Z5424 u91 91),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R (R Z2505 u111 111) u128 128),(R Z6929 u111 111),(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩,Z3677⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z3935 u106 106),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1103,(R (R Z4856 u14 14) u78 78),Z1103,Z1103⟩,⟨Z1946,Z5732,Z1946,Z1946⟩,⟨(R u117 Z2848 117),Z7202,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z281,Z4198,Z281,Z281⟩,⟨(R u121 Z1279 121),Z5137,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 (R u109 Z2126 109) 121),Z6210,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R (R Z3073 u52 52) u64 64),(R Z7480 u111 111),(R (R Z3073 u52 52) u64 64),(R (R Z3073 u52 52) u64 64)⟩⟩,⟨⟨(R u4 Z551 4),Z4489,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1485,Z5293,Z1485,Z1485⟩,⟨(R (R (R u109 Z2344 109) u111 111) u125 125),(R (R Z6686 u64 64) u128 128),(R (R (R u109 Z2344 109) u111 111) u125 125),(R (R (R u109 Z2344 109) u111 111) u125 125)⟩,⟨Z3472,(R Z7702 u111 111),Z3472,Z3472⟩⟩,⟨⟨Z888,(R (R Z4763 u14 14) u78 78),Z888,Z888⟩,⟨Z1712,(R (R Z5471 u91 91) u106 106),Z1712,Z1712⟩,⟨(R u116 Z2602 116),(R (R Z6970 u64 64) u128 128),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3721⟩⟩,⟨⟨⟨(R u4 Z144 4),(R (R Z4001 u14 14) u78 78),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1146,(R (R Z4883 u14 14) u78 78),Z1146,Z1146⟩,⟨Z1982,Z5797,Z1982,Z1982⟩,⟨(R u121 Z2930 121),(R (R Z7264 u64 64) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z351 4),Z4258,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1325,Z5176,Z1325,Z1325⟩,⟨Z2161,Z6362,Z2161,Z2161⟩,⟨(R Z3181 u64 64),Z7522,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4570 u106 106),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u96 Z1530 96),(R Z5330 u106 106),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2406,Z6798,Z2406,Z2406⟩,⟨Z3548,(R (R Z7765 u64 64) u128 128),Z3548,Z3548⟩⟩,⟨⟨Z935,(R (R Z4783 u14 14) u78 78),Z935,Z935⟩,⟨Z1796,(R Z5522 u106 106),Z1796,Z1796⟩,⟨(R u120 (R u116 Z2698 116) 120),(R Z7028 u111 111),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,Z3778⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4031 u14 14) u78 78),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1175,Z5059,Z1175,Z1175⟩,⟨(R Z2024 u111 111),Z5974,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u57 Z2951 57),(R Z7350 u111 111),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4314 u91 91),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1352,(R Z5216 u91 91),Z1352,Z1352⟩,⟨Z2230,Z6478,Z2230,Z2230⟩,⟨(R (R Z3259 u125 125) u128 128),(R (R Z7587 u64 64) u128 128),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u15 Z715 15),Z4656,(R u15 Z715 15),(R u15 Z715 15)⟩,⟨Z1571,(R Z5379 u106 106),Z1571,Z1571⟩,⟨Z2465,Z6884,Z2465,Z2465⟩,⟨Z3591,(R (R Z7811 u64 64) u128 128),Z3591,Z3591⟩⟩,⟨⟨(R u68 Z1004 68),(R (R (R (R Z4803 u14 14) u78 78) u91 91) u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1851 68),Z5557,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2732 53),(R (R Z7094 u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3877,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u117 Z1069 117),(R (R Z4840 u14 14) u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 (R u109 Z1914 109) 117),Z5691,(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R u53 Z2820 53),(R (R Z7169 u64 64) u128 128),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4151 u106 106),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u96 Z1222 96),(R Z5101 u91 91),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u120 Z2068 120),Z6126,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u57 Z3012 57),Z7439,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4378,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1447,Z5261,Z1447,Z1447⟩,⟨Z2276,Z6602,Z2276,Z2276⟩,⟨Z3412,Z7673,Z3412,Z3412⟩⟩,⟨⟨Z811,Z4729,Z811,Z811⟩,⟨(R (R u96 Z1655 96) u128 128),(R Z5430 u91 91),(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6938,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3686⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z3982 u14 14) u78 78),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1114,(R (R (R Z4861 u14 14) u78 78) u106 106),Z1114,Z1114⟩,⟨Z1954,Z5738,Z1954,Z1954⟩,⟨(R u120 (R u116 Z2904 116) 120),Z7215,(R u120 (R u116 Z2904 116) 120),(R u120 (R u116 Z2904 116) 120)⟩⟩,⟨⟨(R Z329 u79 79),(R Z4214 u106 106),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1294,(R Z5148 u106 106),Z1294,Z1294⟩,⟨Z2140,(R Z6222 u111 111),Z2140,Z2140⟩,⟨(R (R Z3078 u52 52) u64 64),(R (R (R Z7487 u64 64) u111 111) u128 128),(R (R Z3078 u52 52) u64 64),(R (R Z3078 u52 52) u64 64)⟩⟩,⟨⟨(R u4 Z561 4),Z4510,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1496 u125 125),Z5298,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2348,(R (R (R Z6706 u64 64) u111 111) u128 128),Z2348,Z2348⟩,⟨Z3495,(R Z7720 u111 111),Z3495,Z3495⟩⟩,⟨⟨Z899,(R (R Z4768 u14 14) u78 78),Z899,Z899⟩,⟨Z1735,(R Z5476 u91 91),Z1735,Z1735⟩,⟨(R Z2635 u52 52),(R (R Z6991 u64 64) u128 128),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3727⟩⟩,⟨⟨⟨(R u4 Z149 4),(R (R (R Z4009 u14 14) u78 78) u106 106),(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1156,(R (R Z4888 u14 14) u78 78),Z1156,Z1156⟩,⟨Z1995,Z5816,Z1995,Z1995⟩,⟨(R u121 Z2936 121),(R Z7284 u111 111),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4274 u106 106),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1330,Z5192,Z1330,Z1330⟩,⟨Z2196,Z6410,Z2196,Z2196⟩,⟨Z3203,Z7533,Z3203,Z3203⟩⟩,⟨⟨(R u109 Z644 109),(R Z4581 u106 106),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u96 Z1539 96),Z5339,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u15 Z2410 15),Z6829,(R u15 Z2410 15),(R u15 Z2410 15)⟩,⟨Z3568,(R (R Z7775 u64 64) u128 128),Z3568,Z3568⟩⟩,⟨⟨(R Z967 u91 91),(R (R Z4788 u14 14) u78 78),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1813,Z5531,Z1813,Z1813⟩,⟨(R u120 (R u116 Z2704 116) 120),Z7038,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,Z3784⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4040 u14 14) u78 78),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1179,Z5066,Z1179,Z1179⟩,⟨(R Z2028 u111 111),Z6006,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u57 Z2955 57),(R Z7367 u111 111),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4329 u91 91) u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1363,Z5224,Z1363,Z1363⟩,⟨(R Z2238 u111 111),Z6510,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3317,Z7601,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z719 15),Z4668,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u96 Z1583 96),Z5387,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R Z2475 u64 64),Z6892,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3603,(R (R (R Z7831 u64 64) u111 111) u128 128),Z3603,Z3603⟩⟩,⟨⟨(R u116 (R u68 Z1012 68) 116),(R (R (R Z4808 u14 14) u78 78) u91 91),(R u116 (R u68 Z1012 68) 116),(R u116 (R u68 Z1012 68) 116)⟩,⟨(R u68 Z1859 68),Z5571,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2744 117),(R (R Z7106 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3839⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3859,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u53 Z1027 53),(R (R Z4815 u14 14) u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1871,Z5658,Z1871,Z1871⟩,⟨(R (R (R u117 Z2752 117) u118 118) u125 125),Z7120,(R (R (R u117 Z2752 117) u118 118) u125 125),(R (R (R u117 Z2752 117) u118 118) u125 125)⟩⟩,⟨⟨(R u68 Z172 68),(R (R Z4047 u14 14) u78 78),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R Z1203 u32 32),Z5077,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2052,Z6046,Z2052,Z2052⟩,⟨(R u121 Z2977 121),(R Z7392 u111 111),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4346 u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1403,Z5232,Z1403,Z1403⟩,⟨Z2243,Z6538,Z2243,Z2243⟩,⟨Z3341,(R (R (R Z7631 u64 64) u111 111) u128 128),Z3341,Z3341⟩⟩,⟨⟨(R u15 Z724 15),Z4689,(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R u96 Z1634 96),Z5407,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2493,Z6904,Z2493,Z2493⟩,⟨Z3637,(R (R Z7845 u64 64) u128 128),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3882,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1088,(R (R Z4847 u14 14) u78 78),Z1088,Z1088⟩,⟨Z1931,(R Z5710 u106 106),Z1931,Z1931⟩,⟨(R u120 (R u117 Z2835 117) 120),Z7184,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨(R Z250 u14 14),Z4178,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1235,Z5109,Z1235,Z1235⟩,⟨(R u120 Z2076 120),Z6174,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u121 Z3027 121),Z7453,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z4402,(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1473,(R Z5270 u106 106),Z1473,Z1473⟩,⟨(R Z2290 u106 106),(R (R Z6650 u64 64) u128 128),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3420,(R (R Z7684 u64 64) u128 128),Z3420,Z3420⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4754 u14 14) u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u1 Z1666 1),(R Z5453 u91 91),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2581 u52 52),Z6949,(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3696⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z3988 u14 14) u78 78),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z1127 u118 118),(R (R (R Z4867 u14 14) u78 78) u106 106),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z1968,(R Z5768 u106 106),Z1968,Z1968⟩,⟨(R u57 Z2920 57),(R Z7245 u111 111),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z335 4),Z4232,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1305,(R Z5156 u106 106),Z1305,Z1305⟩,⟨Z2149,Z6302,Z2149,Z2149⟩,⟨(R Z3101 u128 128),Z7504,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4553 u106 106),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1505,(R Z5315 u91 91),Z1505,Z1505⟩,⟨(R (R Z2370 u14 14) u45 45),(R (R Z6747 u64 64) u128 128),(R (R Z2370 u14 14) u45 45),(R (R Z2370 u14 14) u45 45)⟩,⟨Z3534,(R (R Z7740 u64 64) u128 128),Z3534,Z3534⟩⟩,⟨⟨Z913,(R (R (R Z4774 u14 14) u78 78) u106 106),Z913,Z913⟩,⟨(R Z1762 u106 106),(R Z5493 u91 91),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u116 Z2646 116),Z7003,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3756⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z4022 u14 14) u78 78),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1163,(R (R Z4895 u14 14) u78 78),Z1163,Z1163⟩,⟨Z2004,Z5846,Z2004,Z2004⟩,⟨(R u121 Z2944 121),Z7296,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z373 68),Z4294,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1338,Z5207,Z1338,Z1338⟩,⟨Z2212,(R (R Z6446 u64 64) u128 128),Z2212,Z2212⟩,⟨Z3211,(R (R Z7560 u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨(R u15 Z708 15),(R Z4586 u106 106),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1564,Z5362,Z1564,Z1564⟩,⟨(R u15 Z2421 15),(R Z6860 u111 111),(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨Z3577,(R (R Z7786 u64 64) u128 128),Z3577,Z3577⟩⟩,⟨⟨(R u4 Z976 4),(R (R Z4794 u14 14) u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1822 4),Z5540,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u116 Z2716 116),(R (R Z7052 u64 64) u128 128),(R u116 Z2716 116),(R u116 Z2716 116)⟩,Z3792⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3864,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u117 Z1056 117),(R (R Z4820 u14 14) u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1900 117),(R Z5665 u106 106),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2761 53),(R (R Z7136 u64 64) u128 128),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u1 Z180 1),Z4128,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1211,Z5082,Z1211,Z1211⟩,⟨(R u120 Z2059 120),Z6078,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨Z2999,(R (R Z7410 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R Z462 u14 14),(R Z4362 u91 91),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u96 Z1431 96),Z5249,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2259,(R (R Z6565 u64 64) u128 128),Z2259,Z2259⟩,⟨Z3357,(R (R Z7651 u64 64) u128 128),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z730 15),Z4702,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u96 Z1640 96),(R Z5420 u91 91),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R Z2502 u111 111),(R (R Z6916 u64 64) u128 128),(R Z2502 u111 111),(R Z2502 u111 111)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3886,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1093,(R (R Z4852 u14 14) u78 78),Z1093,Z1093⟩,⟨Z1939,Z5720,Z1939,Z1939⟩,⟨(R u117 Z2845 117),Z7198,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z277,Z4190,Z277,Z277⟩,⟨(R u121 Z1268 121),Z5131,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 (R u109 Z2121 109) 121),Z6194,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u121 Z3039 121),Z7470,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z4417,(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1478,Z5278,Z1478,Z1478⟩,⟨(R u109 Z2328 109),(R Z6678 u111 111),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3465,Z7692,Z3465,Z3465⟩⟩,⟨⟨Z879,(R (R Z4759 u14 14) u78 78),Z879,Z879⟩,⟨(R u65 Z1698 65),(R Z5462 u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2585,(R (R Z6958 u64 64) u128 128),Z2585,Z2585⟩,Z3716⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z3993 u14 14) u78 78),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1134,(R (R Z4873 u14 14) u78 78),Z1134,Z1134⟩,⟨(R Z1975 u118 118),(R Z5777 u106 106),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u57 Z2927 57),(R (R Z7256 u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z345 4),Z4250,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1313,Z5172,Z1313,Z1313⟩,⟨Z2157,(R (R Z6346 u64 64) u128 128),Z2157,Z2157⟩,⟨Z3158,Z7514,Z3158,Z3158⟩⟩,⟨⟨(R u68 Z586 68),(R Z4565 u106 106),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R Z1521 u14 14) u32 32),(R Z5322 u91 91),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨(R u109 Z2382 109),(R Z6790 u111 111),(R u109 Z2382 109),(R u109 Z2382 109)⟩,⟨Z3543,(R Z7760 u111 111),Z3543,Z3543⟩⟩,⟨⟨Z917,(R (R Z4779 u14 14) u78 78),Z917,Z917⟩,⟨Z1782,(R Z5502 u91 91),Z1782,Z1782⟩,⟨(R u120 (R u116 Z2693 116) 120),(R (R Z7015 u64 64) u128 128),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,Z3763⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4028 u14 14) u78 78),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1169,(R (R Z4902 u14 14) u78 78),Z1169,Z1169⟩,⟨Z2013,Z5862,Z2013,Z2013⟩,⟨(R u57 Z2948 57),(R (R Z7306 u64 64) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z384,Z4309,Z384,Z384⟩,⟨Z1346,(R (R Z5212 u91 91) u106 106),Z1346,Z1346⟩,⟨Z2223,Z6466,Z2223,Z2223⟩,⟨(R Z3235 u64 64),(R (R Z7577 u64 64) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u15 Z712 15),Z4620,(R u15 Z712 15),(R u15 Z712 15)⟩,⟨Z1568,(R Z5375 u106 106),Z1568,Z1568⟩,⟨Z2459,(R (R Z6877 u64 64) u128 128),Z2459,Z2459⟩,⟨Z3585,(R (R (R Z7795 u64 64) u111 111) u128 128),Z3585,Z3585⟩⟩,⟨⟨(R u4 Z987 4),(R (R (R Z4799 u14 14) u78 78) u91 91),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1833 4),(R Z5549 u106 106),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2725 53),Z7085,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3808⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3874,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u117 Z1064 117),(R (R Z4825 u14 14) u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1909 117),Z5678,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2817 53),(R (R Z7151 u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z208 65),Z4143,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u120 (R u96 Z1217 96) 120),(R Z5090 u91 91),(R u120 (R u96 Z1217 96) 120),(R u120 (R u96 Z1217 96) 120)⟩,⟨Z2065,Z6110,Z2065,Z2065⟩,⟨(R u57 Z3003 57),(R Z7431 u111 111),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4368 u91 91),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u96 Z1438 96),Z5256,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2273,Z6581,Z2273,Z2273⟩,⟨Z3376,(R (R Z7666 u64 64) u128 128),Z3376,Z3376⟩⟩,⟨⟨(R u96 Z803 96),Z4721,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u96 Z1649 96),(R Z5425 u91 91),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R Z2506 u128 128),(R (R Z6931 u64 64) u128 128),(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3680⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z3977 u14 14) u78 78),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1105,(R (R Z4857 u14 14) u78 78),Z1105,Z1105⟩,⟨Z1949,Z5733,Z1949,Z1949⟩,⟨(R u120 (R u116 Z2891 116) 120),Z7203,(R u120 (R u116 Z2891 116) 120),(R u120 (R u116 Z2891 116) 120)⟩⟩,⟨⟨(R u15 Z301 15),Z4200,(R u15 Z301 15),(R u15 Z301 15)⟩,⟨(R u121 Z1280 121),(R Z5138 u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 (R u109 Z2128 109) 121),Z6213,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R (R Z3074 u52 52) u64 64),(R (R Z7482 u64 64) u128 128),(R (R Z3074 u52 52) u64 64),(R (R Z3074 u52 52) u64 64)⟩⟩,⟨⟨(R u4 Z554 4),Z4490,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1487,Z5295,Z1487,Z1487⟩,⟨(R (R (R u109 Z2345 109) u111 111) u125 125),(R (R Z6697 u64 64) u128 128),(R (R (R u109 Z2345 109) u111 111) u125 125),(R (R (R u109 Z2345 109) u111 111) u125 125)⟩,⟨Z3488,(R (R Z7704 u64 64) u128 128),Z3488,Z3488⟩⟩,⟨⟨Z891,(R (R Z4765 u14 14) u78 78),Z891,Z891⟩,⟨Z1726,(R (R Z5472 u91 91) u106 106),Z1726,Z1726⟩,⟨(R Z2611 u118 118),(R Z6979 u111 111),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3722⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R Z4002 u14 14) u78 78),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1151,(R (R Z4884 u14 14) u78 78),Z1151,Z1151⟩,⟨Z1984,Z5800,Z1984,Z1984⟩,⟨(R u121 Z2932 121),(R Z7269 u111 111),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z352 4),Z4266,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1326,Z5177,Z1326,Z1326⟩,⟨Z2162,Z6370,Z2162,Z2162⟩,⟨(R Z3182 u64 64),Z7526,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4572 u106 106),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1531,Z5331,Z1531,Z1531⟩,⟨Z2407,(R (R Z6805 u64 64) u128 128),Z2407,Z2407⟩,⟨Z3550,(R (R (R Z7767 u64 64) u111 111) u128 128),Z3550,Z3550⟩⟩,⟨⟨Z938,(R (R (R Z4784 u14 14) u78 78) u91 91),Z938,Z938⟩,⟨Z1802,Z5525,Z1802,Z1802⟩,⟨(R u120 (R u116 Z2699 116) 120),(R (R Z7030 u64 64) u128 128),(R u120 (R u116 Z2699 116) 120),(R u120 (R u116 Z2699 116) 120)⟩,Z3780⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4032 u14 14) u78 78),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1176,Z5061,Z1176,Z1176⟩,⟨(R Z2025 u111 111),Z5986,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u57 Z2952 57),(R (R Z7352 u64 64) u128 128),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4316 u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1353,(R Z5217 u91 91),Z1353,Z1353⟩,⟨Z2235,(R (R Z6490 u64 64) u128 128),Z2235,Z2235⟩,⟨(R (R (R Z3260 u111 111) u125 125) u128 128),Z7588,(R (R (R Z3260 u111 111) u125 125) u128 128),(R (R (R Z3260 u111 111) u125 125) u128 128)⟩⟩,⟨⟨(R u15 Z716 15),Z4665,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u15 Z1572 15),(R Z5380 u106 106),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2467,Z6886,Z2467,Z2467⟩,⟨Z3593,(R Z7812 u111 111),Z3593,Z3593⟩⟩,⟨⟨(R u116 (R u68 Z1006 68) 116),(R (R (R Z4804 u14 14) u78 78) u91 91),(R u116 (R u68 Z1006 68) 116),(R u116 (R u68 Z1006 68) 116)⟩,⟨(R u68 Z1853 68),Z5566,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2735 53),Z7096,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3878,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1070,(R (R Z4842 u14 14) u78 78),Z1070,Z1070⟩,⟨(R u117 (R u109 Z1917 109) 117),Z5700,(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u53 Z2821 53),(R (R (R Z7171 u64 64) u111 111) u128 128),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z218 65),Z4154,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u120 (R u96 Z1223 96) 120),Z5103,(R u120 (R u96 Z1223 96) 120),(R u120 (R u96 Z1223 96) 120)⟩,⟨(R u120 Z2070 120),Z6130,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u57 Z3013 57),(R Z7441 u111 111),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z493,(R Z4382 u106 106),Z493,Z493⟩,⟨Z1469,Z5262,Z1469,Z1469⟩,⟨Z2278,(R (R Z6626 u64 64) u128 128),Z2278,Z2278⟩,⟨Z3413,(R Z7675 u111 111),Z3413,Z3413⟩⟩,⟨⟨(R u1 Z814 1),Z4730,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R u96 Z1656 96) u128 128),(R (R Z5444 u91 91) u106 106),(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6943 u111 111),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3689⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z3984 u14 14) u78 78),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1116,(R (R (R Z4862 u14 14) u78 78) u106 106),Z1116,Z1116⟩,⟨Z1957,Z5746,Z1957,Z1957⟩,⟨(R (R u120 (R Z2909 u118 118) 120) u128 128),Z7217,(R (R u120 (R Z2909 u118 118) 120) u128 128),(R (R u120 (R Z2909 u118 118) 120) u128 128)⟩⟩,⟨⟨Z330,(R Z4216 u106 106),Z330,Z330⟩,⟨Z1296,(R Z5150 u106 106),Z1296,Z1296⟩,⟨Z2141,Z6234,Z2141,Z2141⟩,⟨(R u116 Z3086 116),Z7491,(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4513 u106 106),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1497 u125 125),Z5302,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2359,Z6717,Z2359,Z2359⟩,⟨Z3498,(R Z7724 u111 111),Z3498,Z3498⟩⟩,⟨⟨Z901,(R (R (R Z4769 u14 14) u78 78) u91 91),Z901,Z901⟩,⟨Z1736,(R Z5478 u91 91),Z1736,Z1736⟩,⟨(R Z2636 u52 52),(R Z6998 u111 111),(R Z2636 u52 52),(R Z2636 u52 52)⟩,Z3729⟩⟩,⟨⟨⟨(R u4 Z151 4),(R (R (R Z4010 u14 14) u78 78) u106 106),(R u4 Z151 4),(R u4 Z151 4)⟩,⟨Z1158,(R (R Z4889 u14 14) u78 78),Z1158,Z1158⟩,⟨Z1998,Z5838,Z1998,Z1998⟩,⟨(R u121 Z2937 121),(R (R Z7286 u64 64) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4275 u106 106),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1332,Z5194,Z1332,Z1332⟩,⟨Z2198,Z6414,Z2198,Z2198⟩,⟨(R (R (R Z3205 u118 118) u125 125) u128 128),(R Z7536 u111 111),(R (R (R Z3205 u118 118) u125 125) u128 128),(R (R (R Z3205 u118 118) u125 125) u128 128)⟩⟩,⟨⟨(R u109 Z645 109),(R Z4582 u106 106),(R u109 Z645 109),(R u109 Z645 109)⟩,⟨(R u96 Z1541 96),Z5352,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R u15 Z2411 15),(R (R Z6838 u64 64) u128 128),(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨Z3570,Z7776,Z3570,Z3570⟩⟩,⟨⟨(R Z968 u91 91),(R (R (R Z4789 u14 14) u78 78) u106 106),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1814,(R Z5532 u106 106),Z1814,Z1814⟩,⟨(R u120 (R u116 Z2705 116) 120),Z7040,(R u120 (R u116 Z2705 116) 120),(R u120 (R u116 Z2705 116) 120)⟩,Z3786⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4041 u14 14) u78 78),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1180,Z5072,Z1180,Z1180⟩,⟨(R Z2029 u111 111),(R (R Z6026 u64 64) u128 128),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u57 Z2956 57),(R (R Z7369 u64 64) u128 128),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4330 u91 91) u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1364,(R Z5225 u106 106),Z1364,Z1364⟩,⟨Z2239,Z6513,Z2239,Z2239⟩,⟨Z3331,(R Z7602 u111 111),Z3331,Z3331⟩⟩,⟨⟨(R u15 Z720 15),Z4674,(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u96 Z1588 96),Z5397,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R Z2477 u64 64),(R Z6898 u111 111),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3613,(R (R Z7836 u64 64) u128 128),Z3613,Z3613⟩⟩,⟨⟨(R u68 Z1013 68),(R (R (R Z4810 u14 14) u78 78) u91 91),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u116 (R u68 Z1860 68) 116),Z5575,(R u116 (R u68 Z1860 68) 116),(R u116 (R u68 Z1860 68) 116)⟩,⟨(R u117 Z2745 117),Z7109,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3840⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32001 ok32001)
