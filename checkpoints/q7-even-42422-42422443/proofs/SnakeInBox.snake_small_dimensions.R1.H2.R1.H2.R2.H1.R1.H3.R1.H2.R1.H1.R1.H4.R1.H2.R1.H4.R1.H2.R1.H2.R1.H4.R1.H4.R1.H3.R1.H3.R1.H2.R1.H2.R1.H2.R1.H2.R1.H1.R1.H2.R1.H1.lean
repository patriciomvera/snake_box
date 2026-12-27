import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s35473 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506491) (lf 7969714097152671875092) (lf 90117)) (node (lf 88858040197222780681601030) (lf 138547525812308) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 4899528773) (lf 981883682867068980) (lf 4899528773) (lf 4899528773)) (node (lf 1080992019110232232) (lf 1022405085873045518) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 1646737) (lf 3506533) (lf 1153040261929697302) (lf 1646737)) (node (lf 8781505959783715618958) (lf 138547525812344) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1071978771065159822) (lf 1144014369366933558) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 132507192074449) (lf 1022439171941974048) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10403111059) (lf 14362001413) (lf 140750240350240) (lf 10403111059)) (node (lf 11437512781245968597014) (lf 786516) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 8191327264458147414166) (lf 8855464088253328293964) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8121147447) (lf 1022431477776384068) (lf 8121147447) (lf 8121147447))) (node (node (lf 1269909) (lf 981884780365135879) (lf 140750240546872) (lf 1269909)) (node (lf 8389107765) (lf 9371864819434403758126) (lf 8389107765) (lf 8389107765)) (node (lf 1585320401457315872) (lf 9372081014206750490710) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 141304291885296) (lf 5903633721598635327502) (lf 141304291885296) (lf 141304291885296)))) (node (node (node (lf 1335429) (lf 3260741) (lf 8560262109091584475156) (lf 1335429)) (node (lf 3288670247) (lf 1144031961552699399) (lf 3288670247) (lf 3288670247)) (node (lf 15638012101) (lf 1144013269855305780) (lf 15638012101) (lf 15638012101)) (node (lf 2056429) (lf 1022408384810631188) (lf 2056429) (lf 2056429))) (node (node (lf 13624369291) (lf 3359091) (lf 7969822186842263846938) (lf 13624369291)) (node (lf 3691421747) (lf 100067638165556) (lf 3691421747) (lf 3691421747)) (node (lf 16174948497) (lf 963872581281824826) (lf 16174948497) (lf 16174948497)) (node (lf 9445818464107209818288) (lf 1022413883576811558) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 5838675991) (lf 16107233392) (lf 6936804524210208047140) (lf 5838675991)) (node (lf 9076653869361651925142) (lf 125358956118106) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103972048137830297584074776) (lf 1144031961552699476) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 13872496543863466164312) (lf 140751984681048) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 6375612443) (lf 102263641767994) (lf 8191237177614407335996) (lf 6375612443)) (node (lf 4094107697) (lf 9298140893534214635566) (lf 4094107697) (lf 4094107697)) (node (lf 130307766132933) (lf 1080989262411497568) (lf 130307766132933) (lf 130307766132933)) (node (lf 3178765) (lf 1153006176531857422) (lf 3178765) (lf 3178765)))) (node (node (node (lf 565253) (lf 3375445) (lf 7231844335302459260950) (lf 565253)) (node (lf 12416589993) (lf 131950455947360) (lf 12416589993) (lf 12416589993)) (node (lf 14698504387) (lf 9298077847537477845046) (lf 14698504387) (lf 14698504387)) (node (lf 7315693645) (lf 1022420479572934678) (lf 7315693645) (lf 7315693645))) (node (node (lf 1187857) (lf 3416479) (lf 855774099891585056) (lf 1187857)) (node (lf 6863008549520194945170) (lf 117659958689846) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 48933972369429) (lf 102262635233338) (lf 48933972369429) (lf 48933972369429)) (node (lf 2007251) (lf 1022435874480783408) (lf 2007251) (lf 2007251))) (node (node (lf 3825410069) (lf 963865986829303854) (lf 1153029267886997542) (lf 3825410069)) (node (lf 94300641405253634983526424) (lf 139653278580836) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 14698504347) (lf 125352379449428) (lf 14698504347) (lf 14698504347)) (node (lf 14020088513050675347516) (lf 8191029985643268849676) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 794657) (lf 112159246417996) (lf 140751448555600) (lf 794657)) (node (lf 14161633475) (lf 8043600170231632674868) (lf 14161633475) (lf 14161633475)) (node (lf 108202919607636519910162470) (lf 9372026978707803340900) (lf 108202919607636519910162470) (lf 108202919607636519910162470)) (node (lf 3211543) (lf 8191147080333092323342) (lf 3211543) (lf 3211543)))) (node (node (node (lf 204817) (lf 3391835) (lf 1153022669743390742) (lf 204817)) (node (lf 97318524510375) (lf 1144039658604183652) (lf 97318524510375) (lf 97318524510375)) (node (lf 14966989003) (lf 8412697182392592056374) (lf 14966989003) (lf 14966989003)) (node (lf 17114734831) (lf 1022431474957811738) (lf 17114734831) (lf 17114734831))) (node (node (lf 11879456909) (lf 11678031918) (lf 7969822190140798730272) (lf 11879456909)) (node (lf 134702859493557) (lf 131953878499386) (lf 134702859493557) (lf 134702859493557)) (node (lf 119311441748167) (lf 112158239785036) (lf 119311441748167) (lf 119311441748167)) (node (lf 8121131093) (lf 140749837393976) (lf 8121131093) (lf 8121131093))) (node (node (lf 6107127827) (lf 1026919680013271092) (lf 1153029268558086192) (lf 6107127827)) (node (lf 105016045559979) (lf 8412535048407959912494) (lf 105016045559979) (lf 105016045559979)) (node (lf 8523620447) (lf 1026938369496318038) (lf 8523620447) (lf 8523620447)) (node (lf 141304358953183) (lf 1153018271025725452) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 10773132748219717271556) (lf 117656670355540) (lf 1153043563685855302) (lf 10773132748219717271556)) (node (lf 1026932878649892996) (lf 8855355988668131672116) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 66528037642343) (lf 1022407284762116108) (lf 66528037642343) (lf 66528037642343)) (node (lf 3457327) (lf 1153035863346249742) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 155655) (lf 3309885) (lf 6789140490831622602772) (lf 155655)) (node (lf 127005875314855) (lf 117656670437462) (lf 127005875314855) (lf 127005875314855)) (node (lf 5436416069) (lf 1080962874132398132) (lf 5436416069) (lf 5436416069)) (node (lf 893003) (lf 1022418280012775438) (lf 893003) (lf 893003))) (node (node (lf 7379454317793767374980) (lf 3506535) (lf 6493974574551758274586) (lf 7379454317793767374980)) (node (lf 3288719377) (lf 1144052852877934716) (lf 3288719377) (lf 3288719377)) (node (lf 62128917192781) (lf 918836585008037946) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507057856721) (lf 1022408385884373028) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14161240211) (lf 14630821978) (lf 1153030366995988512) (lf 14161240211)) (node (lf 105015777091735) (lf 983124) (lf 105015777091735) (lf 105015777091735)) (node (lf 9076798001593970114710) (lf 1080976068808933452) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986798679) (lf 140752723673156) (lf 7986798679) (lf 7986798679))) (node (node (lf 12684894357) (lf 1026920779524898870) (lf 1153030368606601272) (lf 12684894357)) (node (lf 16980091067) (lf 1026916379263664174) (lf 16980091067) (lf 16980091067)) (node (lf 827491) (lf 1144034160576036954) (lf 827491) (lf 827491)) (node (lf 3227907) (lf 855766402102116366) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1597575) (lf 3227975) (lf 6125012669280108625942) (lf 1597575)) (node (lf 3825541157) (lf 1026940570868416602) (lf 3825541157) (lf 3825541157)) (node (lf 8560262142083443769540) (lf 8043618185729653817398) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1958091) (lf 1022424877485293588) (lf 1958091) (lf 1958091))) (node (node (lf 9887797105876965343236) (lf 3252619) (lf 936853186433122330) (lf 9887797105876965343236)) (node (lf 3691405347) (lf 117659824472116) (lf 3691405347) (lf 3691405347)) (node (lf 1728595) (lf 963872582892437562) (lf 1728595) (lf 1728595)) (node (lf 958547) (lf 1022424878693253158) (lf 958547) (lf 958547))) (node (node (lf 118209782145171) (lf 16912449543) (lf 1153024869706203172) (lf 118209782145171)) (node (lf 1515577) (lf 138553095848026) (lf 1515577) (lf 1515577)) (node (lf 119311374549144) (lf 1080983764853276756) (lf 119311374549144) (lf 119311374549144)) (node (lf 13872496543862660726840) (lf 140752723886174) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1812127759) (lf 102261024309253) (lf 8191246184813662093372) (lf 1812127759)) (node (lf 175925887434800) (lf 8486529190285791756334) (lf 175925887434800) (lf 175925887434800)) (node (lf 128108474179749) (lf 126451891093600) (lf 128108474179749) (lf 128108474179749)) (node (lf 3293453) (lf 6936696425724523053070) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1613957) (lf 3490133) (lf 855774099220496406) (lf 1613957)) (node (lf 3959808043) (lf 138547525812320) (lf 3959808043) (lf 3959808043)) (node (lf 12249124497688531386436) (lf 1026920777310175286) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16175177933) (lf 1022435872735952918) (lf 16175177933) (lf 16175177933))) (node (node (lf 5435957263) (lf 3539325) (lf 1153012774809681952) (lf 5435957263)) (node (lf 33538930286629) (lf 126456051843126) (lf 33538930286629) (lf 33538930286629)) (node (lf 12544308436063486623764) (lf 9298194943326812946490) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2023635) (lf 140754334122032) (lf 2023635) (lf 2023635))) (node (node (lf 5973155865) (lf 1035923580733145134) (lf 7674674293757002055728) (lf 5973155865)) (node (lf 101717040857256) (lf 139653412798566) (lf 101717040857256) (lf 101717040857256)) (node (lf 9224371956382669815962) (lf 1135033558256894036) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17249050869) (lf 8191048000041778364428) (lf 17249050869) (lf 17249050869))) (node (node (lf 1335331) (lf 112159246516300) (lf 140752388079710) (lf 1335331)) (node (lf 55531042021443) (lf 9297978767246163886132) (lf 55531042021443) (lf 55531042021443)) (node (lf 128108608413863) (lf 9372026979807314968678) (lf 128108608413863) (lf 128108608413863)) (node (lf 3408159) (lf 7231952417295469838350) (lf 3408159) (lf 3408159)))) (node (node (node (lf 598057) (lf 3539291) (lf 8191201127926667378710) (lf 598057)) (node (lf 97318524477583) (lf 126452763656294) (lf 97318524477583) (lf 97318524477583)) (node (lf 16040845521) (lf 9298140897932261146678) (lf 16040845521) (lf 16040845521)) (node (lf 1958119) (lf 140754333941786) (lf 1958119) (lf 1958119))) (node (node (lf 14027202705) (lf 12214902838) (lf 855787294031314976) (lf 14027202705)) (node (lf 103915996881045) (lf 13690896460) (lf 103915996881045) (lf 103915996881045)) (node (lf 122610110881943) (lf 8855401037858544992332) (lf 122610110881943) (lf 122610110881943)) (node (lf 8389566517) (lf 1022435875286089788) (lf 8389566517) (lf 8389566517))) (node (node (lf 14698111123) (lf 98964972961844) (lf 1153035865627951152) (lf 14698111123)) (node (lf 105015911276699) (lf 9297978763947629002798) (lf 105015911276699) (lf 105015911276699)) (node (lf 8523604055) (lf 1135024762163822678) (lf 8523604055) (lf 8523604055)) (node (lf 141304358756543) (lf 1153022669072302092) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 99517145063587) (lf 8926265428) (lf 1153040265822011472) (lf 99517145063587)) (node (lf 12027736542807803314182) (lf 98962489638964) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 66528037642341) (lf 1022420478901846028) (lf 66528037642341) (lf 66528037642341)) (node (lf 3424565) (lf 1153049057485979662) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 286731) (lf 3440961) (lf 7231952420594004721684) (lf 286731)) (node (lf 127005875364007) (lf 1026938371845161046) (lf 127005875364007) (lf 127005875364007)) (node (lf 7047094345) (lf 8855464075059188760628) (lf 7047094345) (lf 7047094345)) (node (lf 909387) (lf 1022431474152505358) (lf 909387) (lf 909387))) (node (node (lf 9597722763) (lf 3457387) (lf 7969714100451206758426) (lf 9597722763)) (node (lf 11216124826914795094032) (lf 11677630510) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 12396644407632368042000) (lf 9298077849736501100602) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 132507057660081) (lf 124807321780260) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10182836929063844724740) (lf 786439) (lf 8560262115688654241824) (lf 10182836929063844724740)) (node (lf 105015642841255) (lf 14362083414) (lf 105015642841255) (lf 105015642841255)) (node (lf 66526963769431) (lf 9372081008709192351820) (lf 66526963769431) (lf 66526963769431)) (node (lf 17114783959) (lf 1044959921408114758) (lf 17114783959) (lf 17114783959))) (node (node (lf 1548449) (lf 100063611633671) (lf 8191327247407931654200) (lf 1548449)) (node (lf 140200551866551) (lf 8412679163596036030510) (lf 140200551866551) (lf 140200551866551)) (node (lf 1892579) (lf 9298194960918998990938) (lf 1892579) (lf 1892579)) (node (lf 3547567) (lf 1153003977508569102) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1335443) (lf 3375437) (lf 7231817313704694988822) (lf 1335443)) (node (lf 7046897705) (lf 119855828107354) (lf 7046897705) (lf 7046897705)) (node (lf 6107521035) (lf 837769594302578742) (lf 6107521035) (lf 6107521035)) (node (lf 2056363) (lf 1044959918052671508) (lf 2056363) (lf 2056363))) (node (node (lf 13758505101) (lf 3449251) (lf 1153035864151556122) (lf 13758505101)) (node (lf 12550840499) (lf 126455917625396) (lf 12550840499) (lf 12550840499)) (node (lf 6107586627) (lf 8412697184591615311930) (lf 6107586627) (lf 6107586627)) (node (lf 974899) (lf 1044959919260631078) (lf 974899) (lf 974899))) (node (node (lf 963870386017198214) (lf 17046757502) (lf 1153049058962374692) (lf 963870386017198214)) (node (lf 3825655833) (lf 16107044960) (lf 3825655833) (lf 3825655833)) (node (lf 12765696389844703002698) (lf 125351037239380) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 1007707) (lf 6051171644292049518604) (lf 1007707) (lf 1007707))) (node (node (lf 1288047087359016974) (lf 1080966174076698682) (lf 1153035866433257532) (lf 1288047087359016974)) (node (lf 1597507) (lf 1035923579860729902) (lf 1597507) (lf 1597507)) (node (lf 8707908163813707907236) (lf 1135039055815114848) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3244303) (lf 8191075022739054264334) (lf 3244303) (lf 3244303)))) (node (node (node (lf 319495) (lf 3424599) (lf 6936768487716607623190) (lf 319495)) (node (lf 11745452171) (lf 1035953267681312868) (lf 11745452171) (lf 11745452171)) (node (lf 14027432139) (lf 8043744286519220420662) (lf 14027432139) (lf 14027432139)) (node (lf 1957999) (lf 140752723296278) (lf 1957999) (lf 1957999))) (node (node (lf 3288604689) (lf 3441023) (lf 7674638256163890004000) (lf 3288604689)) (node (lf 93091568025198314593337380) (lf 139650191573046) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 52232775721031) (lf 9372026955618059157562) (lf 52232775721031) (lf 52232775721031)) (node (lf 2056371) (lf 1022425979412856888) (lf 2056371) (lf 2056371))) (node (node (lf 14563877015) (lf 1144009971924451374) (lf 1153022671488221232) (lf 14563877015)) (node (lf 101716906541208) (lf 16912449656) (lf 101716906541208) (lf 101716906541208)) (node (lf 2072781) (lf 1144046255204073556) (lf 2072781) (lf 2072781)) (node (lf 16980549821) (lf 6936696424625011425292) (lf 16980549821) (lf 16980549821))) (node (node (lf 12013838499) (lf 1080976068271767559) (lf 8560226106682844512324) (lf 12013838499)) (node (lf 97926090784102505085681668) (lf 8855274923874838855732) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9076870068535266394278) (lf 1144046255204139120) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3195173) (lf 855787292823355406) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1384583) (lf 3440993) (lf 999903580947988502) (lf 1384583)) (node (lf 105015105904807) (lf 1144040757645852677) (lf 105015105904807) (lf 105015105904807)) (node (lf 13624729743) (lf 1135007169977778230) (lf 13624729743) (lf 13624729743)) (node (lf 1958063) (lf 1022418281220735008) (lf 1958063) (lf 1958063))) (node (node (lf 1812111379) (lf 12483338298) (lf 8191201133424225517600) (lf 1812111379)) (node (lf 9002857885867424759956) (lf 125358016593996) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122609976631495) (lf 981896875395989580) (lf 122609976631495) (lf 122609976631495)) (node (lf 16980549861) (lf 124807724646468) (lf 16980549861) (lf 16980549861))) (node (node (lf 120409073868947) (lf 1144013270459334708) (lf 1153049059767681072) (lf 120409073868947)) (node (lf 9224227824150620029082) (lf 8412553062806469427246) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 17114587351) (lf 1035945570093285462) (lf 17114587351) (lf 17114587351)) (node (lf 9445881521099734106302) (lf 1153035863212032012) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1026913085091496068) (lf 125351037140999) (lf 1153049062452035672) (lf 1026913085091496068)) (node (lf 14430052551) (lf 1135006070466052148) (lf 14430052551) (lf 14430052551)) (node (lf 108807751488355205487591464) (lf 1022431474018287628) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3424567) (lf 7969669061156398088212) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 548899) (lf 3547567) (lf 1153024868632461332) (lf 548899)) (node (lf 8486322024707362447494) (lf 117656804851798) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 14564270279) (lf 1035926878395613236) (lf 14564270279) (lf 14564270279)) (node (lf 614443) (lf 140754333843470) (lf 614443) (lf 614443))) (node (node (lf 10403045515) (lf 3441009) (lf 8191147086930162090010) (lf 10403045515)) (node (lf 131953275027600) (lf 125356003328046) (lf 131953275027600) (lf 131953275027600)) (node (lf 14027432137) (lf 1080966172667183162) (lf 14027432137) (lf 14027432137)) (node (lf 141303419117745) (lf 1022435873675477028) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 12147925139) (lf 15301927012) (lf 1153012775078117412) (lf 12147925139)) (node (lf 135802505322647) (lf 14362280022) (lf 135802505322647) (lf 135802505322647)) (node (lf 66526426865737) (lf 1035945568885194836) (lf 66526426865737) (lf 66526426865737)) (node (lf 16577650871) (lf 1044959922079203408) (lf 16577650871) (lf 16577650871))) (node (node (lf 1548429) (lf 1144014369366392839) (lf 1153049060304551992) (lf 1548429)) (node (lf 1144019321196298414) (lf 9371909855430677545006) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 57731139018789) (lf 1135026961187274842) (lf 57731139018789) (lf 57731139018789)) (node (lf 3227913) (lf 855768601125404686) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1089541) (lf 3211601) (lf 6493974572352735019030) (lf 1089541)) (node (lf 15637749927) (lf 125353251864672) (lf 15637749927) (lf 15637749927)) (node (lf 13758980235) (lf 8043699250522946633782) (lf 13758980235) (lf 13758980235)) (node (lf 7584194661) (lf 1022407285433204758) (lf 7584194661) (lf 7584194661))) (node (node (lf 96216999387275) (lf 3187075) (lf 1153043560733065242) (lf 96216999387275)) (node (lf 12282388643) (lf 139650057355316) (lf 12282388643) (lf 12282388643)) (node (lf 14430134419) (lf 9371927876426256826426) (lf 14430134419) (lf 14430134419)) (node (lf 111830139851395718072385586) (lf 124807321878576) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 2214797335) (lf 918829990421299246) (lf 8560118003799113007142) (lf 2214797335)) (node (lf 3825639449) (lf 126459138850916) (lf 3825639449) (lf 3825639449)) (node (lf 104576584825607806998102042) (lf 138546787385428) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2056411) (lf 5903624713299868942348) (lf 2056411) (lf 2056411))) (node (node (lf 1318945) (lf 1144016568860000314) (lf 1153043563014766652) (lf 1318945)) (node (lf 13356277955) (lf 1135002771931463726) (lf 13356277955) (lf 13356277955)) (node (lf 61029942616135) (lf 1144052852273938528) (lf 61029942616135) (lf 61029942616135)) (node (lf 3277077) (lf 1153011674090078222) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1368199) (lf 3227993) (lf 6936804516513626652694) (lf 1368199)) (node (lf 1433647) (lf 125353252028516) (lf 1433647) (lf 1433647)) (node (lf 14027432077) (lf 963870383869182006) (lf 14027432077) (lf 14027432077)) (node (lf 8523735143) (lf 1022413882771505178) (lf 8523735143) (lf 8523735143))) (node (node (lf 10805715087) (lf 1089543) (lf 6936804522011184791584) (lf 10805715087)) (node (lf 103915996995749) (lf 119859250413626) (lf 103915996995749) (lf 103915996995749)) (node (lf 103367511432038939215151174) (lf 981896874993287244) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 9224480056518695862450) (lf 972878682836893752) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12416458905) (lf 98961684070407) (lf 8191201142220318539824) (lf 12416458905)) (node (lf 11585104750433446281242) (lf 819750795330633774) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 69825498701915) (lf 8486484176279750525014) (lf 69825498701915) (lf 69825498701915)) (node (lf 1720444884832141422) (lf 1153009474932572172) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 8338730055520019054755) (lf 1135019265209892940) (lf 1153043563551637572) (lf 8338730055520019054755)) (node (lf 918844288368394372) (lf 918833285667848244) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1908841) (lf 1022398488668962828) (lf 1908841) (lf 1908841)) (node (lf 3162407) (lf 972881982646845454) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1384581) (lf 3375461) (lf 1153030366324899862) (lf 1384581)) (node (lf 7010555477762724118670) (lf 1135039056419192944) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 16040845455) (lf 1035927977907241014) (lf 16040845455) (lf 16040845455)) (node (lf 13577312605488510992464) (lf 1022424878290599968) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10134659219) (lf 13690830855) (lf 936853186835775520) (lf 10134659219)) (node (lf 1499191) (lf 138552156323916) (lf 1499191) (lf 1499191)) (node (lf 122609976533143) (lf 9371927886321861476428) (lf 122609976533143) (lf 122609976533143)) (node (lf 2023543) (lf 127558584090728) (lf 2023543) (lf 2023543))) (node (node (lf 12684894363) (lf 100064618512438) (lf 7969840217733447778360) (lf 12684894363)) (node (lf 1548349) (lf 7896125293534955274286) (lf 1548349) (lf 1548349)) (node (lf 53332689952801) (lf 9298239994716249522262) (lf 53332689952801) (lf 53332689952801)) (node (lf 141304359002353) (lf 855765302590472206) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 1368103) (lf 131950455947348) (lf 1368103) (lf 1368103)) (node (lf 127008023044291) (lf 963869284357554228) (lf 127008023044291) (lf 127008023044291)) (node (lf 1080992019110461640) (lf 140752723214348) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3277113) (lf 6493974571253223391252) (lf 3277113) (lf 3277113)))))) (node (node (node (node (node (lf 155653) (lf 3522875) (lf 8191075026037589147668) (lf 155653)) (node (lf 88859811084653856798556166) (lf 139646903238740) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5436416071) (lf 9298140896832749518900) (lf 5436416071) (lf 5436416071)) (node (lf 1080992018976014504) (lf 1022407284896333838) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 1384601) (lf 3359079) (lf 8560289131788860375062) (lf 1384601)) (node (lf 8781505959233624260750) (lf 139646903238776) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1071978771065127054) (lf 9372080996614564446262) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 141303419363537) (lf 1044959918857977888) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 12013723795) (lf 14362386518) (lf 7969876233336327274528) (lf 12013723795)) (node (lf 105015777091763) (lf 15301640276) (lf 105015777091763) (lf 105015777091763)) (node (lf 9076798002144061571222) (lf 9371972922318135263308) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8523800679) (lf 1022435875822960708) (lf 8523800679) (lf 8523800679))) (node (node (lf 1269901) (lf 981884783385329718) (lf 7969876246530466807864) (lf 1269901)) (node (lf 1423205656064114740) (lf 963865983540953134) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 1585320401457250336) (lf 1026940568519573594) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 17249059056) (lf 6493929531958414721038) (lf 17249059056) (lf 17249059056)))) (node (node (node (lf 1138823) (lf 3342661) (lf 1153040261795479572) (lf 1138823)) (node (lf 3825541159) (lf 119855693693018) (lf 3825541159) (lf 3825541159)) (node (lf 14564335817) (lf 9372080995515052818484) (lf 14564335817) (lf 14564335817)) (node (lf 1941707) (lf 1022413882368851988) (lf 1941707) (lf 1941707))) (node (node (lf 7453250302387237781643) (lf 3391859) (lf 8191183115727181119514) (lf 7453250302387237781643)) (node (lf 3959857203) (lf 102266661453876) (lf 3959857203) (lf 3959857203)) (node (lf 132505178579145) (lf 8412679170193105797178) (lf 132505178579145) (lf 132505178579145)) (node (lf 9445818464106941382832) (lf 1022418281623388198) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 5838921751) (lf 1089656) (lf 8560118002699601379364) (lf 5838921751)) (node (lf 9076626847213796245654) (lf 126458467762266) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14564376776) (lf 119853210615892) (lf 14564376776) (lf 14564376776)) (node (lf 13872496543863466164280) (lf 140752723837016) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 2214780943) (lf 963872583764852794) (lf 8560172059089269456956) (lf 2214780943)) (node (lf 4094107681) (lf 1080959575597514798) (lf 4094107681) (lf 4094107681)) (node (lf 130307766132901) (lf 125352379449440) (lf 130307766132901) (lf 130307766132901)) (node (lf 3195149) (lf 6051252710184853962766) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1155205) (lf 3391829) (lf 7969714098252183502870) (lf 1155205)) (node (lf 15637815465) (lf 8053850117) (lf 15637815465) (lf 15637815465)) (node (lf 14698504331) (lf 9371864823832450269238) (lf 14698504331) (lf 14698504331)) (node (lf 8389501005) (lf 1022424877619511318) (lf 8389501005) (lf 8389501005))) (node (node (lf 1140973581) (lf 3441021) (lf 1153011675298037792) (lf 1140973581)) (node (lf 1482805) (lf 119858981978166) (lf 1482805) (lf 1482805)) (node (lf 46734814781461) (lf 1135009369001033786) (lf 46734814781461) (lf 46734814781461)) (node (lf 2007219) (lf 1022439173015715888) (lf 2007219) (lf 2007219))) (node (node (lf 5972893717) (lf 981880385204600878) (lf 1153040263003439142) (lf 5972893717)) (node (lf 101717107974313) (lf 131956831289446) (lf 101717107974313) (lf 101717107974313)) (node (lf 122610245066907) (lf 1135032458745249876) (lf 122610245066907) (lf 122610245066907)) (node (lf 1711436586065756220) (lf 1153003977374351372) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 6509830169) (lf 963882479369502796) (lf 999917877283504216) (lf 6509830169)) (node (lf 8338874188302428700867) (lf 819754094670823476) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 108203214782563297027211302) (lf 1135032458745413732) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3277079) (lf 1153018271159943182) (lf 3277079) (lf 3277079)))) (node (node (node (lf 335889) (lf 3440987) (lf 855787293360226326) (lf 335889)) (node (lf 105015240155307) (lf 1144039658738401380) (lf 105015240155307) (lf 105015240155307)) (node (lf 14027415695) (lf 8486484158687564480566) (lf 14027415695) (lf 14027415695)) (node (lf 1974511) (lf 1022435873004388378) (lf 1974511) (lf 1974511))) (node (node (lf 14026940557) (lf 11678048302) (lf 8191183119025716002848) (lf 14026940557)) (node (lf 101716973625493) (lf 12483231802) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311441748119) (lf 1135019264605585484) (lf 119311441748119) (lf 119311441748119)) (node (lf 8121131061) (lf 124807321976892) (lf 8121131061) (lf 8121131061))) (node (node (lf 3959644171) (lf 1035926879268028468) (lf 1153030368069730352) (lf 3959644171)) (node (lf 105016045559963) (lf 8486322024702932336686) (lf 105016045559963) (lf 105016045559963)) (node (lf 69825364451415) (lf 1035945568885276758) (lf 69825364451415) (lf 69825364451415)) (node (lf 141304358953151) (lf 7231952416195958210572) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 88255274414891845003001860) (lf 117656804573268) (lf 1153049061244076102) (lf 88255274414891845003001860)) (node (lf 1630279) (lf 918833288083767348) (lf 1630279) (lf 1630279)) (node (lf 62129454243881) (lf 1022408384273760268) (lf 62129454243881) (lf 62129454243881)) (node (lf 3211569) (lf 8191327224318187470862) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 286727) (lf 3350935) (lf 6789194534027151147028) (lf 286727)) (node (lf 100617059360931) (lf 117656804655190) (lf 100617059360931) (lf 100617059360931)) (node (lf 5973286981) (lf 1135006070466150452) (lf 5973286981) (lf 5973286981)) (node (lf 892971) (lf 1022420479036063758) (lf 892971) (lf 892971))) (node (node (lf 1006739467) (lf 3260777) (lf 6789122479731647971354) (lf 1006739467)) (node (lf 7583703087) (lf 98967723868206) (lf 7583703087) (lf 7583703087)) (node (lf 53331750395921) (lf 8412634134196832010298) (lf 53331750395921) (lf 53331750395921)) (node (lf 132507057856689) (lf 1022413883442593828) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 7748434236364146507923) (lf 14630469639) (lf 8191291205416773091360) (lf 7748434236364146507923)) (node (lf 135802505339063) (lf 16912449620) (lf 135802505339063) (lf 135802505339063)) (node (lf 1777753) (lf 9372026965513663807564) (lf 1777753) (lf 1777753)) (node (lf 7986798647) (lf 1022431477910601798) (lf 7986798647) (lf 7986798647))) (node (node (lf 1319061) (lf 1026920777309929479) (lf 7969930289725995352120) (lf 1319061)) (node (lf 16980091061) (lf 1080959575597416494) (lf 16980091061) (lf 16980091061)) (node (lf 843875) (lf 8486529214475047567450) (lf 843875) (lf 843875)) (node (lf 3260675) (lf 7231799294908138962958) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1204363) (lf 3260743) (lf 6493947550754970746902) (lf 1204363)) (node (lf 7046766629) (lf 1035947770123173978) (lf 7046766629) (lf 7046766629)) (node (lf 1663051) (lf 837769592691966006) (lf 1663051) (lf 1663051)) (node (lf 1958059) (lf 1022425976996937748) (lf 1958059) (lf 1958059))) (node (node (lf 1207006482449645572) (lf 3375481) (lf 972881983452151834) (lf 1207006482449645572)) (node (lf 3959840803) (lf 119858847760436) (lf 3959840803) (lf 3959840803)) (node (lf 5839167571) (lf 9298122885732774887482) (lf 5839167571) (lf 5839167571)) (node (lf 958515) (lf 1022425978204897318) (lf 958515) (lf 958515))) (node (node (lf 819738705199775878) (lf 17046683653) (lf 1153030367264423972) (lf 819738705199775878)) (node (lf 3825655861) (lf 139652607492186) (lf 3825655861) (lf 3825655861)) (node (lf 119311374549144) (lf 119854821228628) (lf 119311374549144) (lf 119311374549144)) (node (lf 13872496542763149099064) (lf 140753059471464) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 6375563287) (lf 102263507648570) (lf 1153030368875036732) (lf 6375563287)) (node (lf 175925887434784) (lf 8855464071760653877294) (lf 175925887434784) (lf 175925887434784)) (node (lf 134705543946405) (lf 1135033558256894048) (lf 134705543946405) (lf 134705543946405)) (node (lf 3326221) (lf 855771899660337166) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1105927) (lf 3539285) (lf 8191093041535610290198) (lf 1105927)) (node (lf 3959775243) (lf 139646903238752) (lf 3959775243) (lf 3959775243)) (node (lf 12249124497688531386380) (lf 1035927976699134006) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 16980484325) (lf 1022439171270885398) (lf 16980484325) (lf 16980484325))) (node (node (lf 2214731789) (lf 3359103) (lf 6789194540624220913696) (lf 2214731789)) (node (lf 33538930286613) (lf 131953610063926) (lf 33538930286613) (lf 33538930286613)) (node (lf 12544308434414017740820) (lf 9371981919621785370682) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2023603) (lf 1022420481854636088) (lf 2023603) (lf 2023603))) (node (node (lf 10268893333) (lf 95666438078510) (lf 7969822198936891752496) (lf 10268893333)) (node (lf 101717040857240) (lf 16107110512) (lf 101717040857240) (lf 101717040857240)) (node (lf 16980336845) (lf 1144040757645852756) (lf 16980336845) (lf 16980336845)) (node (lf 17249050861) (lf 6051252709085342334988) (lf 17249050861) (lf 17249050861))) (node (node (lf 2617548835) (lf 1035940073407561804) (lf 140753059168360) (lf 2617548835)) (node (lf 46734412161093) (lf 9371765743541136310324) (lf 46734412161093) (lf 46734412161093)) (node (lf 131407143297191) (lf 1135033558257041510) (lf 131407143297191) (lf 131407143297191)) (node (lf 3490079) (lf 8191183109130111352846) (lf 3490079) (lf 3490079)))) (node (node (node (lf 79791760605869320014184452) (lf 3318163) (lf 1153024868766679062) (lf 79791760605869320014184452)) (node (lf 105015240155279) (lf 126452897874022) (lf 105015240155279) (lf 105015240155279)) (node (lf 14966988943) (lf 9371927874227233570870) (lf 14966988943) (lf 14966988943)) (node (lf 16040911023) (lf 1022407286104293408) (lf 16040911023) (lf 16040911023))) (node (node (lf 7674638256168252850316) (lf 12214255623) (lf 7231970441589584003104) (lf 7674638256168252850316)) (node (lf 134702322458773) (lf 117661435084876) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804250415303) (lf 963882478497087564) (lf 135804250415303) (lf 135804250415303)) (node (lf 7852564565) (lf 1044959920737026108) (lf 7852564565) (lf 7852564565))) (node (node (lf 12550627467) (lf 98964099989511) (lf 8191327243009885143088) (lf 12550627467)) (node (lf 105015911211163) (lf 837765193840148526) (lf 105015911211163) (lf 105015911211163)) (node (lf 14967070935) (lf 1144031961552781398) (lf 14967070935) (lf 14967070935)) (node (lf 140204310257855) (lf 1153024868095590412) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 125906229436579) (lf 6443139079) (lf 1153043564356943952) (lf 125906229436579)) (node (lf 98531217821732469624815622) (lf 1026919677798547508) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66527500738633) (lf 124807321583628) (lf 66527500738633) (lf 66527500738633)) (node (lf 3522869) (lf 5903633724897170210836) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 548875) (lf 3473729) (lf 7969822183543728963604) (lf 548875)) (node (lf 6715398561535624495238) (lf 1035945570965700694) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 7047159881) (lf 1026919679140855860) (lf 7047159881) (lf 7047159881)) (node (lf 909355) (lf 1022435872199081998) (lf 909355) (lf 909355))) (node (node (lf 10403029131) (lf 3285391) (lf 8191075029336124031002) (lf 10403029131)) (node (lf 132503030849681) (lf 117659421818926) (lf 132503030849681) (lf 132503030849681)) (node (lf 12396716465226405969936) (lf 9371864826031473524794) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 141303419314385) (lf 1022424878559035428) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10182981044251920580612) (lf 1106016) (lf 1153040262600785952) (lf 10182981044251920580612)) (node (lf 105015642841239) (lf 125358687682646) (lf 105015642841239) (lf 105015642841239)) (node (lf 53332287332425) (lf 981902372551442516) (lf 53332287332425) (lf 53332287332425)) (node (lf 17114783927) (lf 140752723689542) (lf 17114783927) (lf 17114783927))) (node (node (lf 12684796045) (lf 100064618807350) (lf 8560262128882793775160) (lf 12684796045)) (node (lf 140200551866543) (lf 8855401021365870575662) (lf 140200551866543) (lf 140200551866543)) (node (lf 1859779) (lf 9371981937213971415130) (lf 1859779) (lf 1859779)) (node (lf 3383707) (lf 5903651735997144842254) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1597587) (lf 3440973) (lf 8191048005539336503318) (lf 1597587)) (node (lf 11342766245) (lf 1135026961791287386) (lf 11342766245) (lf 11342766245)) (node (lf 1679563) (lf 9297996782744185028662) (lf 1679563) (lf 1679563)) (node (lf 1663147) (lf 140752723279892) (lf 1663147) (lf 1663147))) (node (node (lf 918813498284261508) (lf 3473785) (lf 8191327230915257237530) (lf 918813498284261508)) (node (lf 12148170915) (lf 131953475846196) (lf 12148170915) (lf 12148170915)) (node (lf 6107586579) (lf 8855419042361449857082) (lf 6107586579) (lf 6107586579)) (node (lf 811091) (lf 140752723427366) (lf 811091) (lf 811091))) (node (node (lf 963870385950048390) (lf 810743599364210734) (lf 6789194543922755797030) (lf 963870385950048390)) (node (lf 8120639543) (lf 983136) (lf 8120639543) (lf 8120639543)) (node (lf 12765696389844703002650) (lf 126450683084884) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 1007675) (lf 6493893502061884063756) (lf 1007675) (lf 1007675))) (node (node (lf 1288081172622163990) (lf 102263507845178) (lf 8191327249606954909756) (lf 1288081172622163990)) (node (lf 4765294659) (lf 9298194936729743179822) (lf 4765294659) (lf 4765294659)) (node (lf 9003056068993060733092) (lf 1144046255204073568) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3178773) (lf 1153009475066789902) (lf 3178773) (lf 3178773)))) (node (node (node (lf 581639) (lf 3490135) (lf 855780696290361366) (lf 581639)) (node (lf 12550758563) (lf 1080989263820882020) (lf 12550758563) (lf 12550758563)) (node (lf 14027432133) (lf 963870382258569270) (lf 14027432133) (lf 14027432133)) (node (lf 7584211047) (lf 140754333909014) (lf 7584211047) (lf 7584211047))) (node (node (lf 5436088337) (lf 3473791) (lf 7969786161343779700768) (lf 5436088337)) (node (lf 93091568025198314593337364) (lf 112162668904506) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 52232775720983) (lf 1135009369001230394) (lf 52232775720983) (lf 52232775720983)) (node (lf 1859795) (lf 1022431476971077688) (lf 1859795) (lf 1859795))) (node (node (lf 10805780629) (lf 819754097153851444) (lf 855787295105056816) (lf 10805780629)) (node (lf 1531963) (lf 17046683768) (lf 1531963) (lf 1531963)) (node (lf 16913219788) (lf 138546787582036) (lf 16913219788) (lf 16913219788)) (node (lf 9445872513900345131196) (lf 855771899526119436) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 11476983971) (lf 1080976069815566412) (lf 8191327254005001420868) (lf 11476983971)) (node (lf 97926681079912863791333380) (lf 837768494790950964) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8781695141208057757862) (lf 9372081028500401651824) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3227941) (lf 8191201123528620867598) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1646727) (lf 3473761) (lf 140750240268310) (lf 1646727)) (node (lf 96218744414351) (lf 1144040758115811430) (lf 96218744414351) (lf 96218744414351)) (node (lf 14966939791) (lf 1144014369366736950) (lf 14966939791) (lf 14966939791)) (node (lf 1974385) (lf 1022420480244023328) (lf 1974385) (lf 1974385))) (node (node (lf 1812127763) (lf 12482723847) (lf 1153024869437767712) (lf 1812127763)) (node (lf 9002839869819446395028) (lf 126457528238156) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122609976631447) (lf 8855419052257054507084) (lf 122609976631447) (lf 122609976631447)) (node (lf 16980549813) (lf 124808529952848) (lf 16980549813) (lf 16980549813))) (node (node (lf 120409073868939) (lf 837769595174993974) (lf 855787295641927736) (lf 120409073868939)) (node (lf 9224227824150619963546) (lf 8855274920576303972398) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 139652943790294) (lf 9298194958719975735382) (lf 139652943790294) (lf 139652943790294)) (node (lf 9445881521099733975230) (lf 8560262104693537964044) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 8412526037914533249156) (lf 125353386082388) (lf 1153049062854688862) (lf 8412526037914533249156)) (node (lf 127008023060679) (lf 1144013269855010868) (lf 127008023060679) (lf 127008023060679)) (node (lf 108807751488355205353373736) (lf 1022435872064864268) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3473719) (lf 1153003977911222292) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359043) (lf 7969930269934786052116) (lf 77978150488493595035746308)) (node (lf 8486322024707295297670) (lf 1135024762768031830) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15638012103) (lf 9371981916323250487348) (lf 15638012103) (lf 15638012103)) (node (lf 109412288176133264657432618) (lf 1022399588717477908) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 11476787339) (lf 3457393) (lf 1153018271965249562) (lf 11476787339)) (node (lf 1080961229026295952) (lf 11677925422) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 16174948557) (lf 102262635135034) (lf 16174948557) (lf 16174948557)) (node (lf 9445818464107210014928) (lf 1022439172210409508) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 12147957909) (lf 15436128358) (lf 6789194542823244169252) (lf 12147957909)) (node (lf 135801968320663) (lf 138552827412566) (lf 135801968320663) (lf 135801968320663)) (node (lf 66526426865689) (lf 1080981565829988436) (lf 66526426865689) (lf 66526426865689)) (node (lf 1144050110474928310) (lf 140752723771472) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 846764701211852940) (lf 1144014369970962486) (lf 972881985733853244) (lf 846764701211852940)) (node (lf 139650796044470) (lf 8412697177994545545262) (lf 139650796044470) (lf 139650796044470)) (node (lf 107598678076773038304280644) (lf 1144034160576233562) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3260681) (lf 7231817309306648477710) (lf 3260681) (lf 3260681)))) (node (node (node (lf 106501) (lf 3244369) (lf 6789122477532624715798) (lf 106501)) (node (lf 11879653541) (lf 125351037239303) (lf 11879653541) (lf 11879653541)) (node (lf 1663171) (lf 8412634131997808754742) (lf 1663171) (lf 1663171)) (node (lf 8389533805) (lf 1022408384944848918) (lf 8389533805) (lf 8389533805))) (node (node (lf 11745239183) (lf 3219847) (lf 1153049058291286042) (lf 11745239183)) (node (lf 12282388627) (lf 102266795671606) (lf 12282388627) (lf 12282388627)) (node (lf 14698569923) (lf 1026922976333529146) (lf 14698569923) (lf 14698569923)) (node (lf 2023669) (lf 1022424879364341808) (lf 2023669) (lf 2023669))) (node (node (lf 3825410071) (lf 95666437783598) (lf 1153022670817132582) (lf 3825410071)) (node (lf 8120639541) (lf 131956697071716) (lf 8120639541) (lf 8120639541)) (node (lf 14967070931) (lf 139646433230932) (lf 14967070931) (lf 14967070931)) (node (lf 2056379) (lf 6051198665889813790732) (lf 2056379) (lf 2056379))) (node (node (lf 270361) (lf 1144016568389681159) (lf 1153049060572987452) (lf 270361)) (node (lf 13624713411) (lf 6863008549512073887796) (lf 13624713411) (lf 13624713411)) (node (lf 57731273252903) (lf 9298194966416557129828) (lf 57731273252903) (lf 57731273252903)) (node (lf 3293461) (lf 1153012773601722382) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1630343) (lf 3277145) (lf 855785094336938006) (lf 1630343)) (node (lf 26941189316623) (lf 125352379449351) (lf 26941189316623) (lf 26941189316623)) (node (lf 13758931085) (lf 9298122883533751631926) (lf 13758931085) (lf 13758931085)) (node (lf 7449927727) (lf 1022420479841370138) (lf 7449927727) (lf 7449927727))) (node (node (lf 11879456911) (lf 8926167047) (lf 855785095008026656) (lf 11879456911)) (node (lf 99517816152213) (lf 12483035194) (lf 99517816152213) (lf 99517816152213)) (node (lf 103367511432038939215151126) (lf 112156629172300) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007157) (lf 1044959920468590648) (lf 2007157) (lf 2007157))) (node (node (lf 14563942553) (lf 98965106884660) (lf 1153024870511509552) (lf 14563942553)) (node (lf 11585104750433446215706) (lf 7896026214343152943150) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 6510338139) (lf 981902374564741206) (lf 6510338139) (lf 6510338139)) (node (lf 1720444884832141406) (lf 6789194529629104635916) (lf 1720444884832141406) (lf 1720444884832141406))) (node (node (lf 1351717) (lf 1135019265344110668) (lf 1153049061109858372) (lf 1351717)) (node (lf 8412634141899923931268) (lf 8043699249423435006004) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 62129454243941) (lf 1022399588180606988) (lf 62129454243941) (lf 62129454243941)) (node (lf 3211559) (lf 140750240202766) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1646725) (lf 3391845) (lf 8191291199919214952470) (lf 1646725)) (node (lf 8781505959783715651750) (lf 1144046255204073477) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1071978771065159878) (lf 9298194941127789690934) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 13577312605488510992432) (lf 1022425977802244128) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10403094675) (lf 1089620) (lf 972881983854805024) (lf 10403094675)) (node (lf 31339772698647) (lf 139651667968076) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804653068439) (lf 1035940071327137868) (lf 135804653068439) (lf 135804653068439)) (node (lf 8523817079) (lf 17181728958) (lf 8523817079) (lf 8523817079))) (node (node (lf 1319067) (lf 963870384741597238) (lf 8191201146618365050936) (lf 1319067)) (node (lf 4094124085) (lf 8043699246124900122670) (lf 4094124085) (lf 4094124085)) (node (lf 53332287299617) (lf 9372026971011221946454) (lf 53332287299617) (lf 53332287299617)) (node (lf 141304291885296) (lf 8191020979543525720078) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 56628003282983) (lf 8926462036) (lf 56628003282983) (lf 56628003282983)) (node (lf 15503909063) (lf 9371909858729212428340) (lf 15503909063) (lf 15503909063)) (node (lf 1080992019110461608) (lf 1022398488803180558) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3359035) (lf 6789122476433113088020) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 548869) (lf 3244349) (lf 1153009475469443092) (lf 548869)) (node (lf 88859811120682653817520134) (lf 139647037456468) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5973286983) (lf 9371927873127721943092) (lf 5973286983) (lf 5973286983)) (node (lf 909421) (lf 1022408384407977998) (lf 909421) (lf 909421))) (node (node (lf 1646745) (lf 3424615) (lf 1153043560464629782) (lf 1646745)) (node (lf 1450033) (lf 139647037456504) (lf 1450033) (lf 1450033)) (node (lf 1071978770662473870) (lf 918836584202731578) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 132507191877809) (lf 140752723378208) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14161207443) (lf 14362001415) (lf 8191237162221244547104) (lf 14161207443)) (node (lf 101717107957911) (lf 15435874388) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076770979996205891734) (lf 9298194953222417596492) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8523800663) (lf 1022439174357893188) (lf 8523800663) (lf 8523800663))) (node (node (lf 1548443) (lf 100064618610742) (lf 8560172056890246201400) (lf 1548443)) (node (lf 12685107381) (lf 981880382318870574) (lf 12685107381) (lf 12685107381)) (node (lf 12986944728738332016672) (lf 1080983764853325914) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 17249042672) (lf 6789077437138304417806) (lf 17249042672) (lf 17249042672)))) (node (node (node (lf 1204359) (lf 3162439) (lf 1153043560330412052) (lf 1204359)) (node (lf 7046766631) (lf 119855827910746) (lf 7046766631) (lf 7046766631)) (node (lf 15638077641) (lf 837769591886659638) (lf 15638077641) (lf 15638077641)) (node (lf 1941675) (lf 1022418280415428628) (lf 1941675) (lf 1941675))) (node (node (lf 1155085) (lf 3424627) (lf 1153022670011826202) (lf 1155085)) (node (lf 3557187603) (lf 112162266251316) (lf 3557187603) (lf 3557187603)) (node (lf 132505178579089) (lf 8486466146488078221370) (lf 132505178579089) (lf 132505178579089)) (node (lf 9445818463007429755056) (lf 1022420480646676518) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 84023517546404981246148614) (lf 16912449541) (lf 1153022670682914852) (lf 84023517546404981246148614)) (node (lf 9076653869361651826838) (lf 131956025983066) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311374549144) (lf 1026940568519524436) (lf 119311374549144) (lf 119311374549144)) (node (lf 13872496543863466033208) (lf 140751984877656) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 6375612439) (lf 981886982274367546) (lf 1153029269363392572) (lf 6375612439)) (node (lf 4094042145) (lf 95665565466670) (lf 4094042145) (lf 4094042145)) (node (lf 134705812644037) (lf 1144039658134208608) (lf 134705812644037) (lf 134705812644037)) (node (lf 3244301) (lf 6493974567954688507918) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1220741) (lf 3424597) (lf 8191075027137100775446) (lf 1220741)) (node (lf 15637881001) (lf 8926462048) (lf 15637881001) (lf 15637881001)) (node (lf 1679437) (lf 981884780365381686) (lf 1679437) (lf 1679437)) (node (lf 16175177957) (lf 1022425977131155478) (lf 16175177957) (lf 16175177957))) (node (node (lf 2214731791) (lf 3473789) (lf 6936723457217891975200) (lf 2214731791)) (node (lf 31339638579221) (lf 12214599734) (lf 31339638579221) (lf 31339638579221)) (node (lf 48933972254741) (lf 1144016568389992506) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056439) (lf 1044959919931719728) (lf 2056439) (lf 2056439))) (node (node (lf 3825475609) (lf 95666437881902) (lf 6936804530807277813808) (lf 3825475609)) (node (lf 101717107974297) (lf 15436021862) (lf 101717107974297) (lf 101717107974297)) (node (lf 122610245001371) (lf 1080990361923141716) (lf 122610245001371) (lf 122610245001371)) (node (lf 1711436586065690684) (lf 5903651734897633214476) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 6509830161) (lf 963882479503720524) (lf 1044953873557291096) (lf 6509830161)) (node (lf 1613893) (lf 8855256909476329340980) (lf 1613893) (lf 1613893)) (node (lf 131407277777063) (lf 1144039658134372452) (lf 131407277777063) (lf 131407277777063)) (node (lf 3326231) (lf 6936804512115580141582) (lf 3326231) (lf 3326231)))) (node (node (node (lf 598033) (lf 3473755) (lf 7305757412386998288406) (lf 598033)) (node (lf 97318524510351) (lf 1080990363332509798) (lf 97318524510351) (lf 97318524510351)) (node (lf 14966988999) (lf 8855419040162426601526) (lf 14966988999) (lf 14966988999)) (node (lf 16175194287) (lf 1044959918455324698) (lf 16175194287) (lf 16175194287))) (node (node (lf 11879587985) (lf 12080685108) (lf 8560118000500578123808) (lf 11879587985)) (node (lf 134702591025317) (lf 138550948364346) (lf 134702591025317) (lf 134702591025317)) (node (lf 122610110881991) (lf 1144026463994544204) (lf 122610110881991) (lf 122610110881991)) (node (lf 8389566565) (lf 1022424880169648188) (lf 8389566565) (lf 8389566565))) (node (node (lf 6107389979) (lf 1035926879402246196) (lf 7969930285327948841008) (lf 6107389979)) (node (lf 103916399648939) (lf 8855256906177794457646) (lf 103916399648939) (lf 103916399648939)) (node (lf 6376087639) (lf 1080981565830070358) (lf 6376087639) (lf 6376087639)) (node (lf 141304358887647) (lf 7674674273965792755724) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 10773348927598900822020) (lf 119855693643860) (lf 8191327260602071187536) (lf 10773348927598900822020)) (node (lf 56630687899719) (lf 9298077846437966217268) (lf 56630687899719) (lf 56630687899719)) (node (lf 66527500755017) (lf 1022413881831981068) (lf 66527500755017) (lf 66527500755017)) (node (lf 3244337) (lf 1153040261392826382) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 548871) (lf 3375425) (lf 6936768486617095995412) (lf 548871)) (node (lf 127005338427555) (lf 1026938371710943318) (lf 127005338427555) (lf 127005338427555)) (node (lf 7047028805) (lf 1144013269855109172) (lf 7047028805) (lf 7047028805)) (node (lf 909411) (lf 1022424877082640398) (lf 909411) (lf 909411))) (node (node (lf 1812045835) (lf 3309929) (lf 855771900465643546) (lf 1812045835)) (node (lf 7583703081) (lf 102266258800686) (lf 7583703081) (lf 7583703081)) (node (lf 62127843418129) (lf 8855355991966666555450) (lf 62127843418129) (lf 62127843418129)) (node (lf 141303419347153) (lf 1022418281489170468) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1220629) (lf 786437) (lf 1153035864554209312) (lf 1220629)) (node (lf 101717107859607) (lf 17046683732) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332287348821) (lf 1135019264605880396) (lf 53332287348821) (lf 53332287348821)) (node (lf 7986667575) (lf 1022435875957178438) (lf 7986667575) (lf 7986667575))) (node (node (lf 12684894349) (lf 1080963975053443126) (lf 8191291218610912624696) (lf 12684894349)) (node (lf 138551150198964) (lf 95665565368366) (lf 138551150198964) (lf 138551150198964)) (node (lf 811075) (lf 8855464095949909688410) (lf 811075) (lf 811075)) (node (lf 3416479) (lf 7969669057857863204878) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1335435) (lf 3293511) (lf 6789095455934860443670) (lf 1335435)) (node (lf 3825606697) (lf 1080983766262743130) (lf 3825606697) (lf 3825606697)) (node (lf 6107537483) (lf 8412553067204515938358) (lf 6107537483) (lf 6107537483)) (node (lf 1859787) (lf 1022431474555158548) (lf 1859787) (lf 1859787))) (node (node (lf 1207006482650996740) (lf 3408249) (lf 140750240301082) (lf 1207006482650996740)) (node (lf 3959840787) (lf 12080382004) (lf 3959840787) (lf 3959840787)) (node (lf 6107603027) (lf 9371909862027747311674) (lf 6107603027) (lf 6107603027)) (node (lf 974947) (lf 1022431475763118118) (lf 974947) (lf 974947))) (node (node (lf 963853893275631750) (lf 17046741118) (lf 8560262117887677497380) (lf 963853893275631750)) (node (lf 66524279136309) (lf 15301640288) (lf 66524279136309) (lf 66524279136309)) (node (lf 14564262040) (lf 1135026961187029076) (lf 14564262040) (lf 14564262040)) (node (lf 1024123) (lf 5682236762817187397644) (lf 1024123) (lf 1024123))) (node (node (lf 6375563279) (lf 102263641866298) (lf 7969930291925018607676) (lf 6375563279)) (node (lf 175925887369248) (lf 1026916380605972526) (lf 175925887369248) (lf 175925887369248)) (node (lf 9003074085041039229124) (lf 1144040757645852768) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3162383) (lf 7231844330904412749838) (lf 3162383) (lf 3162383)))) (node (node (node (lf 122887) (lf 3359063) (lf 8191102048734865047574) (lf 122887)) (node (lf 11745452195) (lf 139647037456480) (lf 11745452195) (lf 11745452195)) (node (lf 12249124496039062568972) (lf 100063611879478) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 15906676941) (lf 1130525562327777302) (lf 15906676941) (lf 15906676941))) (node (node (lf 3288473613) (lf 3383707) (lf 6936768493214165762080) (lf 3288473613)) (node (lf 31339638464533) (lf 12214796342) (lf 31339638464533) (lf 31339638464533)) (node (lf 12544308436063486509076) (lf 1080966173204283450) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 2056419) (lf 124807321944120) (lf 2056419) (lf 2056419))) (node (node (lf 10805780631) (lf 95665565057031) (lf 8191183127821809025072) (lf 10805780631)) (node (lf 833265998702641304) (lf 138554572243056) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1794253) (lf 131949449314388) (lf 1794253) (lf 1794253)) (node (lf 141304224653501) (lf 6493974566855176880140) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 11208532131) (lf 1035940073541779532) (lf 1153030369411907652) (lf 11208532131)) (node (lf 55531042054213) (lf 7896044232040197341236) (lf 55531042054213) (lf 55531042054213)) (node (lf 135805189808295) (lf 9372081023002843512934) (lf 135805189808295) (lf 135805189808295)) (node (lf 3522847) (lf 8560117990604973473806) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1187975) (lf 3375457) (lf 936853186164686870) (lf 1187975)) (node (lf 131404458762415) (lf 1135033558861054054) (lf 131404458762415) (lf 131404458762415)) (node (lf 16040730767) (lf 1080963973644025910) (lf 16040730767) (lf 16040730767)) (node (lf 2089199) (lf 1022408385615937568) (lf 2089199) (lf 2089199))) (node (node (lf 1204243) (lf 12214919222) (lf 7674692299359418548256) (lf 1204243)) (node (lf 6936804533563976614036) (lf 119860458373196) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311441649815) (lf 9298122895628379537484) (lf 119311441649815) (lf 119311441649815)) (node (lf 7852564533) (lf 140752723607612) (lf 7852564533) (lf 7852564533))) (node (node (lf 14698111115) (lf 1135006071070359604) (lf 1153040263674527792) (lf 14698111115)) (node (lf 102816351084699) (lf 8043618181331607306286) (lf 102816351084699) (lf 102816351084699)) (node (lf 140202699612375) (lf 8486529212276024311894) (lf 140202699612375) (lf 140202699612375)) (node (lf 140203773386943) (lf 140750240186380) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 125906229469349) (lf 9060483156) (lf 1153049061915164752) (lf 125906229469349)) (node (lf 12027736550504451858438) (lf 1080962874132299828) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 66527500738601) (lf 1022424876948422668) (lf 66527500738601) (lf 66527500738601)) (node (lf 3359031) (lf 6789077440436839301140) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 286739) (lf 3506497) (lf 8560117993903508357140) (lf 286739)) (node (lf 8486285992611741450374) (lf 1035945571099918422) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13490512069) (lf 9371972909123995729972) (lf 13490512069) (lf 13490512069)) (node (lf 811083) (lf 1044959917650018318) (lf 811083) (lf 811083))) (node (node (lf 11476770955) (lf 3375473) (lf 1153009475872096282) (lf 11476770955)) (node (lf 97318457376912) (lf 119858445107246) (lf 97318457376912) (lf 97318457376912)) (node (lf 12396716473473078722576) (lf 963872580610719802) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 141303419314353) (lf 1022425978070679588) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 83418980840614172431630340) (lf 15301910628) (lf 1153043561135718432) (lf 83418980840614172431630340)) (node (lf 100617327796375) (lf 126458199326806) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526963769429) (lf 117654187327572) (lf 66526963769429) (lf 66526963769429)) (node (lf 16577781975) (lf 1022435876628267088) (lf 16577781975) (lf 16577781975))) (node (node (lf 1220749) (lf 1135007170581987382) (lf 1153040264211398712) (lf 1220749)) (node (lf 140200551833775) (lf 963865985822670894) (lf 140200551833775) (lf 140200551833775)) (node (lf 1859747) (lf 1080983765390327898) (lf 1859747) (lf 1859747)) (node (lf 3178761) (lf 6493947546356924235790) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597603) (lf 3457357) (lf 1153006177068728342) (lf 1597603)) (node (lf 11879653543) (lf 1135026961925505114) (lf 11879653543) (lf 11879653543)) (node (lf 13758980291) (lf 918834385179476022) (lf 13758980291) (lf 13758980291)) (node (lf 9224444023323630321834) (lf 1022401787874983958) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1171471) (lf 3506553) (lf 8560262112390119358490) (lf 1171471)) (node (lf 12148170899) (lf 12080578612) (lf 12148170899) (lf 12148170899)) (node (lf 14698602707) (lf 981886981401952314) (lf 14698602707) (lf 14698602707)) (node (lf 811059) (lf 1022418282294476848) (lf 811059) (lf 811059))) (node (node (lf 1253401) (lf 819750798618968110) (lf 8560081975002093977638) (lf 1253401)) (node (lf 66524279136297) (lf 16912449632) (lf 66524279136297) (lf 66524279136297)) (node (lf 12765696389844702937114) (lf 131948912312404) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 2072827) (lf 8190993956846249820172) (lf 2072827) (lf 2072827))) (node (node (lf 1288081172622163982) (lf 1135009369605242938) (lf 1153040264479834172) (lf 1288081172622163982)) (node (lf 5033730115) (lf 1080959576134516782) (lf 5033730115) (lf 5033730115)) (node (lf 9003074083391570215076) (lf 138546787582048) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3195157) (lf 6789140487533087719438) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1171591) (lf 3539287) (lf 8191147084731138834454) (lf 1171591)) (node (lf 12550758539) (lf 1080989262411497479) (lf 12550758539) (lf 12550758539)) (node (lf 130306155323589) (lf 8412679167994082541622) (lf 130306155323589) (lf 130306155323589)) (node (lf 8523751535) (lf 1022405086678351898) (lf 8523751535) (lf 8523751535))) (node (node (lf 5436219409) (lf 3506559) (lf 8191147090228696973344) (lf 5436219409)) (node (lf 101716973740197) (lf 12482936890) (lf 101716973740197) (lf 101716973740197)) (node (lf 48934106488855) (lf 9372080998813587701818) (lf 48934106488855) (lf 48934106488855)) (node (lf 1859763) (lf 972878681226281016) (lf 1859763) (lf 1859763))) (node (node (lf 12416393365) (lf 819754097288069172) (lf 7674692308155511570480) (lf 12416393365)) (node (lf 33539064487963) (lf 139654889193596) (lf 33539064487963) (lf 33539064487963)) (node (lf 1826911) (lf 1144052852273938516) (lf 1826911) (lf 1826911)) (node (lf 2089087) (lf 7674566187574735667212) (lf 2089087) (lf 2089087))) (node (node (lf 12013854883) (lf 112159112495180) (lf 8560262135479863541828) (lf 12013854883)) (node (lf 97926681115941660810297348) (lf 9297996781644673400884) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9076843046387410583718) (lf 1144052852273938552) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3260709) (lf 1153024868229808142) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1187973) (lf 3490145) (lf 8191237156723686408214) (lf 1187973)) (node (lf 105015105904783) (lf 1144040757645852679) (lf 105015105904783) (lf 105015105904783)) (node (lf 14966907023) (lf 8486529194683838267446) (lf 14966907023) (lf 14966907023)) (node (lf 62129856716849) (lf 124807321747488) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 3422740499) (lf 13690830853) (lf 882809991307231264) (lf 3422740499)) (node (lf 9002857884217955877012) (lf 131955086458956) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 118211661586583) (lf 981896877006602316) (lf 118211661586583) (lf 118211661586583)) (node (lf 16443547829) (lf 124809066823768) (lf 16443547829) (lf 16443547829))) (node (node (lf 981886983751221386) (lf 918834388602028086) (lf 7231970454783723536440) (lf 981886983751221386)) (node (lf 9224218816401005428890) (lf 837765196256067630) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 53332690018385) (lf 9371981935014948159574) (lf 53332690018385) (lf 53332690018385)) (node (lf 9445881521099197104318) (lf 1153040261258608652) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1026919682161262724) (lf 126452897726548) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 14430036163) (lf 8043744285419708792884) (lf 14430036163) (lf 14430036163)) (node (lf 132506789404901) (lf 1022439170599796748) (lf 132506789404901) (lf 132506789404901)) (node (lf 3522871) (lf 5903651739295679725588) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1138821) (lf 3195205) (lf 8191291198819703324692) (lf 1138821)) (node (lf 1384489) (lf 1135024762902249558) (lf 1384489) (lf 1384489)) (node (lf 14027399365) (lf 1080962874669400116) (lf 14027399365) (lf 14027399365)) (node (lf 1958125) (lf 1022405086275698708) (lf 1958125) (lf 1958125))) (node (node (lf 13624270987) (lf 3482023) (lf 6936804518712649908250) (lf 13624270987)) (node (lf 131953274978448) (lf 138550143057966) (lf 131953274978448) (lf 131953274978448)) (node (lf 14027432081) (lf 1135009369000935482) (lf 14027432081) (lf 14027432081)) (node (lf 9445818464107210014896) (lf 1044959919126413348) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 810731505810817156) (lf 16107217008) (lf 6936768495413189017636) (lf 810731505810817156)) (node (lf 7010591510958326464662) (lf 139652339056726) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103971162662587912732344344) (lf 117655797940308) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 66528440295513) (lf 1022439175700070488) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 2214813719) (lf 918836587625283642) (lf 1044939579771912252) (lf 2214813719)) (node (lf 139650796044462) (lf 8486484154289517969454) (lf 139650796044462) (lf 139650796044462)) (node (lf 107598678076773038304280612) (lf 9372081016405773746266) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3293449) (lf 7305604285601620901902) (lf 3293449) (lf 3293449)))) (node (node (node (lf 172037) (lf 3260753) (lf 6936696430122569564182) (lf 172037)) (node (lf 12416524453) (lf 125353386082400) (lf 12416524453) (lf 12416524453)) (node (lf 1794251) (lf 8486421108292781178934) (lf 1794251) (lf 1794251)) (node (lf 7584194637) (lf 1022413882503069718) (lf 7584194637) (lf 7584194637))) (node (node (lf 11745222795) (lf 3375485) (lf 6493992592248802672672) (lf 11745222795)) (node (lf 12550824099) (lf 112162400469046) (lf 12550824099) (lf 12550824099)) (node (lf 14698569875) (lf 1035930175722487866) (lf 14698569875) (lf 14698569875)) (node (lf 2056437) (lf 1022425978875985968) (lf 2056437) (lf 2056437))) (node (node (lf 5972893719) (lf 95666572001326) (lf 1153024869840420902) (lf 5972893719)) (node (lf 8120639529) (lf 15301804132) (lf 8120639529) (lf 8120639529)) (node (lf 14967070875) (lf 1035953265466703956) (lf 14967070875) (lf 14967070875)) (node (lf 2072701) (lf 5682272791614206427148) (lf 2072701) (lf 2072701))) (node (node (lf 270353) (lf 1144016568994218042) (lf 972891881472720976) (lf 270353)) (node (lf 14161584323) (lf 819754093865517108) (lf 14161584323) (lf 14161584323)) (node (lf 108203214782563847118798918) (lf 9371981942711529554020) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3326229) (lf 6936768483318561112078) (lf 3326229) (lf 3326229)))) (node (node (node (lf 204807) (lf 3342681) (lf 7969822184643240591382) (lf 204807)) (node (lf 11142328842871013457934) (lf 125353386246244) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 8707800064226900869260) (lf 9371909859828724056118) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8523735087) (lf 124807321698330) (lf 8523735087) (lf 8523735087))) (node (node (lf 14026940559) (lf 117656670355463) (lf 7231952427191074488352) (lf 14026940559)) (node (lf 103916265447589) (lf 125356808634426) (lf 103916265447589) (lf 103916265447589)) (node (lf 103367511405016791359471638) (lf 1026932871938080844) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 8389599349) (lf 140749837197368) (lf 8389599349) (lf 8389599349))) (node (node (lf 14564139161) (lf 981883683739484212) (lf 972881984928546864) (lf 14564139161)) (node (lf 94905178115550791936065562) (lf 8043600166933097791534) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 69825498701911) (lf 9298140915524447191126) (lf 69825498701911) (lf 69825498701911)) (node (lf 1720444884832075870) (lf 7674638245168773726220) (lf 1720444884832075870) (lf 1720444884832075870))) (node (node (lf 55528894275619) (lf 1144026464464650316) (lf 8560262136579375169606) (lf 55528894275619)) (node (lf 1026930679425286276) (lf 918833286473154612) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 66527500755045) (lf 1022401787203895308) (lf 66527500755045) (lf 66527500755045)) (node (lf 3227943) (lf 1153029266276384782) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1253521) (lf 3424613) (lf 1153035863883120662) (lf 1253521)) (node (lf 8781442908838841073806) (lf 1144046255204073479) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 999913480043151502) (lf 1080963974181027894) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 13577312605488510795824) (lf 1022431475360464928) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 12013707411) (lf 688135) (lf 999903581619077152) (lf 12013707411)) (node (lf 11437512781245968695334) (lf 14362001492) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 135804116066455) (lf 1080976068271931468) (lf 135804116066455) (lf 135804116066455)) (node (lf 8121147495) (lf 17181925566) (lf 8121147495) (lf 8121147495))) (node (node (lf 10403094669) (lf 963870381587218439) (lf 1153024871048380472) (lf 10403094669)) (node (lf 8389107771) (lf 8855355985369596788782) (lf 8389107771) (lf 8389107771)) (node (lf 1585320401457315920) (lf 1135024762164019286) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 141304291885296) (lf 1153002877996924942) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 56628540137507) (lf 8053751815) (lf 56628540137507) (lf 56628540137507)) (node (lf 8486466154191170060422) (lf 981883681256456244) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8855486620552901755048) (lf 1022399588314824718) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3391803) (lf 855771900062990356) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 90119) (lf 3277117) (lf 6493992585651732906004) (lf 90119)) (node (lf 88859811120685952419553286) (lf 981902375571374166) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 7047028807) (lf 1026919677798645812) (lf 7047028807) (lf 7047028807)) (node (lf 893027) (lf 1022413881966198798) (lf 893027) (lf 893027))) (node (node (lf 1646761) (lf 3457383) (lf 1153049058022850582) (lf 1646761)) (node (lf 3288719401) (lf 1144052852743716988) (lf 3288719401) (lf 3288719401)) (node (lf 1712209) (lf 7896125300132025040954) (lf 1712209) (lf 1712209)) (node (lf 141303419347177) (lf 140754333990944) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 12013756563) (lf 14630469637) (lf 1153029267484344352) (lf 12013756563)) (node (lf 105015777091751) (lf 16107044948) (lf 105015777091751) (lf 105015777091751)) (node (lf 9076798002144061472918) (lf 9371981929517390020684) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8523800631) (lf 1044959921273897028) (lf 8523800631) (lf 8523800631))) (node (node (lf 10805747853) (lf 1026920777309929477) (lf 1153029269094957112) (lf 10805747853)) (node (lf 139100906021045) (lf 95663954755630) (lf 139100906021045) (lf 139100906021045)) (node (lf 1585320401054597152) (lf 1135026961187078234) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3162371) (lf 6936651389728249266190) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1335431) (lf 3211591) (lf 5903651740395191353366) (lf 1335431)) (node (lf 3288670245) (lf 1026940570734198874) (lf 3288670245) (lf 3288670245)) (node (lf 15638143177) (lf 7896044233139708969014) (lf 15638143177) (lf 15638143177)) (node (lf 1958115) (lf 1022420479438716948) (lf 1958115) (lf 1958115))) (node (node (lf 1206973497100812292) (lf 3506547) (lf 1153024869035114522) (lf 1206973497100812292)) (node (lf 3959873587) (lf 12080283700) (lf 3959873587) (lf 3959873587)) (node (lf 1080978823225868432) (lf 8855401027962940342330) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 974965) (lf 124807321796646) (lf 974965) (lf 974965))) (node (node (lf 118209782161559) (lf 16912523388) (lf 8191201135623248773156) (lf 118209782161559)) (node (lf 9076653868811560468630) (lf 14630715482) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14564376728) (lf 1035947767908483156) (lf 14564376728) (lf 14564376728)) (node (lf 113643491687329514818043960) (lf 1044959923018727518) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 6375612431) (lf 981886982408585274) (lf 7969885255928744820796) (lf 6375612431)) (node (lf 3825606689) (lf 1135002771931267118) (lf 3825606689) (lf 3825606689)) (node (lf 134705812644005) (lf 1080990361923141728) (lf 134705812644005) (lf 134705812644005)) (node (lf 3260685) (lf 6789122473134578204686) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1351813) (lf 3473749) (lf 1153009475603660822) (lf 1351813)) (node (lf 1400875) (lf 138547391594592) (lf 1400875) (lf 1400875)) (node (lf 44535388872717) (lf 100062001266742) (lf 44535388872717) (lf 44535388872717)) (node (lf 16980517101) (lf 1022431474689376278) (lf 16980517101) (lf 16980517101))) (node (node (lf 3288473615) (lf 3506557) (lf 855775199403229216) (lf 3288473615)) (node (lf 29140480991253) (lf 125356540198966) (lf 29140480991253) (lf 29140480991253)) (node (lf 12544308436063486623812) (lf 8855473085556978401338) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2023651) (lf 140752723509296) (lf 2023651) (lf 2023651))) (node (node (lf 5972959257) (lf 1026916381478387758) (lf 855785096081768496) (lf 5972959257)) (node (lf 833265998702641304) (lf 138553901154406) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 120410684874907) (lf 126451891093588) (lf 120410684874907) (lf 120410684874907)) (node (lf 14020088513050675347516) (lf 855768600991186956) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10805772432) (lf 981896877879017548) (lf 140751985426520) (lf 10805772432)) (node (lf 46734412128323) (lf 819754096281436212) (lf 46734412128323) (lf 46734412128323)) (node (lf 135805324288167) (lf 9298240003512342544486) (lf 135805324288167) (lf 135805324288167)) (node (lf 3359007) (lf 855785093800067086) (lf 3359007) (lf 3359007)))) (node (node (node (lf 598041) (lf 3490139) (lf 7969840199041750106134) (lf 598041)) (node (lf 105015240155303) (lf 1080990363466727526) (lf 105015240155303) (lf 105015240155303)) (node (lf 14027382927) (lf 981884782378696758) (lf 14027382927) (lf 14027382927)) (node (lf 17114718439) (lf 140752723329050) (lf 17114718439) (lf 17114718439))) (node (node (lf 14027071633) (lf 12214255621) (lf 1153022670414479392) (lf 14027071633)) (node (lf 134702591025301) (lf 139650460008506) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804653084887) (lf 8043744298613848326220) (lf 135804653084887) (lf 135804653084887)) (node (lf 8389566549) (lf 1022431477239513148) (lf 8389566549) (lf 8389566549))) (node (node (lf 12550627475) (lf 1080962875541815348) (lf 8191291214212866113584) (lf 12550627475)) (node (lf 105015911276715) (lf 819750797746552878) (lf 105015911276715) (lf 105015911276715)) (node (lf 8523604059) (lf 117655798022230) (lf 8523604059) (lf 8523604059)) (node (lf 141304358887615) (lf 8560117989505461846028) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 10773348927599102173188) (lf 119855827861588) (lf 8560262142076933308496) (lf 10773348927599102173188)) (node (lf 12027664485213765386246) (lf 9371864822732938641460) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 66527500754985) (lf 1022418279878557708) (lf 66527500754985) (lf 66527500754985)) (node (lf 3309873) (lf 1153043559927758862) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 155659) (lf 3408193) (lf 1153018271562596372) (lf 155659)) (node (lf 127005875298467) (lf 1026938369496236039) (lf 127005875298467) (lf 127005875298467)) (node (lf 5973352521) (lf 8486529193584326639668) (lf 5973352521) (lf 5973352521)) (node (lf 1007727) (lf 1022425976594284558) (lf 1007727) (lf 1007727))) (node (node (lf 5033385995) (lf 3359083) (lf 7231844337501482516506) (lf 5033385995)) (node (lf 7583703057) (lf 112161863598126) (lf 7583703057) (lf 7583703057)) (node (lf 62128917192721) (lf 918836586618650682) (lf 62128917192721) (lf 62128917192721)) (node (lf 141303419347121) (lf 1022420480512458788) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 46732801155093) (lf 1089632) (lf 8191327234213792120864) (lf 46732801155093)) (node (lf 135802102669463) (lf 119861129461846) (lf 135802102669463) (lf 135802102669463)) (node (lf 66526426882133) (lf 1144026463994839116) (lf 66526426882133) (lf 66526426882133)) (node (lf 17114783975) (lf 1022439174492110918) (lf 17114783975) (lf 17114783975))) (node (node (lf 1319053) (lf 100064484589622) (lf 1153035866164822072) (lf 1319053)) (node (lf 105015911309487) (lf 1135002771931168814) (lf 105015911309487) (lf 105015911309487)) (node (lf 1876195) (lf 9371972930014716657754) (lf 1876195) (lf 1876195)) (node (lf 3514795) (lf 8191029986742780477454) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597579) (lf 3342663) (lf 855768601662275606) (lf 1597579)) (node (lf 7046832169) (lf 119855693889626) (lf 7046832169) (lf 7046832169)) (node (lf 6107521091) (lf 8855274924974350483510) (lf 6107521091) (lf 6107521091)) (node (lf 1859755) (lf 1022435872601735188) (lf 1859755) (lf 1859755))) (node (node (lf 13758472331) (lf 3424633) (lf 1153029267081691162) (lf 13758472331)) (node (lf 12282405043) (lf 125356405981236) (lf 12282405043) (lf 12282405043)) (node (lf 6107619411) (lf 981886979791339578) (lf 6107619411) (lf 6107619411)) (node (lf 974931) (lf 1022435873809694758) (lf 974931) (lf 974931))) (node (node (lf 7896026202252887867526) (lf 17046683655) (lf 1153040262869221412) (lf 7896026202252887867526)) (node (lf 3825655849) (lf 15435874400) (lf 3825655849) (lf 3825655849)) (node (lf 1794139) (lf 1144034160575987796) (lf 1794139) (lf 1794139)) (node (lf 1040507) (lf 5903597691702104670220) (lf 1040507) (lf 1040507))) (node (node (lf 6375530511) (lf 1026922978548154426) (lf 8191291220809935880252) (lf 6375530511)) (node (lf 175925618933792) (lf 8855473078959908634670) (lf 175925618933792) (lf 175925618933792)) (node (lf 9003074085041039229092) (lf 131949449314400) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3211535) (lf 7969714093854136991758) (lf 3211535) (lf 3211535)))) (node (node (node (lf 188423) (lf 3408215) (lf 1153012774138593302) (lf 188423)) (node (lf 12550791339) (lf 1035953267547095140) (lf 12550791339) (lf 12550791339)) (node (lf 114912724082885) (lf 1135007169977679926) (lf 114912724082885) (lf 114912724082885)) (node (lf 16980484301) (lf 1044959918186889238) (lf 16980484301) (lf 16980484301))) (node (node (lf 5435957261) (lf 3408255) (lf 855780696961450016) (lf 5435957261)) (node (lf 33538661720085) (lf 138550679928886) (lf 33538661720085) (lf 33538661720085)) (node (lf 1761367) (lf 9298239979323086733370) (lf 1761367) (lf 1761367)) (node (lf 2056403) (lf 1022424879901212728) (lf 2056403) (lf 2056403))) (node (node (lf 12416393367) (lf 1144009971790233646) (lf 8560118009296671146032) (lf 12416393367)) (node (lf 101717040758936) (lf 139654083887216) (lf 101717040758936) (lf 101717040758936)) (node (lf 2072795) (lf 1135039055815114836) (lf 2072795) (lf 2072795)) (node (lf 17249050813) (lf 6789122472035066576908) (lf 17249050813) (lf 17249050813))) (node (node (lf 11476967587) (lf 1080976069681348684) (lf 7969930296323065118788) (lf 11476967587)) (node (lf 55531042086981) (lf 837768493180338228) (lf 55531042086981) (lf 55531042086981)) (node (lf 9076870068535266394310) (lf 1135039055815180400) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3178789) (lf 1153022669206519822) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1253511) (lf 3408225) (lf 972881983183716374) (lf 1253511)) (node (lf 131403519221903) (lf 1135033558995271782) (lf 131403519221903) (lf 131403519221903)) (node (lf 14966939847) (lf 100063611977782) (lf 14966939847) (lf 14966939847)) (node (lf 17114718383) (lf 1022413883174158368) (lf 17114718383) (lf 17114718383))) (node (node (lf 1543675923) (lf 12482723845) (lf 7969840204539308245024) (lf 1543675923)) (node (lf 9002857885867424759972) (lf 13690994764) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804250415255) (lf 9371909871923351961676) (lf 135804250415255) (lf 135804250415255)) (node (lf 7852433461) (lf 140754334220348) (lf 7852433461) (lf 7852433461))) (node (node (lf 14698373275) (lf 1144013270325116980) (lf 1153043562209460272) (lf 14698373275)) (node (lf 9224227824150620029098) (lf 837765194645454894) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 17114587355) (lf 1026938370838528086) (lf 17114587355) (lf 17114587355)) (node (lf 9445881521099734106334) (lf 1153030365653811212) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 810740302977712260) (lf 125353251864660) (lf 1153043564893814872) (lf 810740302977712260)) (node (lf 12027736550504384708614) (lf 98964100251700) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 108807456308923179341512744) (lf 1022425976460066828) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3408183) (lf 855766402504769556) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 548883) (lf 3522881) (lf 1153022669609173012) (lf 548883)) (node (lf 8486322021408760414342) (lf 117656670634070) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14027399367) (lf 8855473082258443518004) (lf 14027399367) (lf 14027399367)) (node (lf 811051) (lf 140752723230734) (lf 811051) (lf 811051))) (node (node (lf 13624254603) (lf 3408241) (lf 6936768489915630878746) (lf 13624254603)) (node (lf 131953275027624) (lf 11677728814) (lf 131953275027624) (lf 131953275027624)) (node (lf 101553901350691461164236816) (lf 102261024522298) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 132506789224625) (lf 1022431475628900388) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10182981059645284720644) (lf 15301640199) (lf 1153049058693939232) (lf 10182981059645284720644)) (node (lf 105015642742935) (lf 131955757547606) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332287332377) (lf 1026938369496236116) (lf 53332287332377) (lf 53332287332377)) (node (lf 16577781943) (lf 1022439175163199568) (lf 16577781943) (lf 16577781943))) (node (node (lf 1548437) (lf 1144014369836744758) (lf 1153043562746331192) (lf 1548437)) (node (lf 105015844192430) (lf 9298122879135705120814) (lf 105015844192430) (lf 105015844192430)) (node (lf 1876069) (lf 9372026973210245202010) (lf 1876069) (lf 1876069)) (node (lf 3211529) (lf 6789095451536813932558) (lf 3211529) (lf 3211529)))) (node (node (node (lf 7158066364012550996100) (lf 3490125) (lf 6125039690877872898070) (lf 7158066364012550996100)) (node (lf 12416524455) (lf 1144034161180262490) (lf 12416524455) (lf 12416524455)) (node (lf 14698520779) (lf 7896125297933001785398) (lf 14698520779) (lf 14698520779)) (node (lf 1941613) (lf 1022405086409916438) (lf 1941613) (lf 1941613))) (node (node (lf 9961448974183116652550) (lf 3539321) (lf 1153040262198132762) (lf 9961448974183116652550)) (node (lf 12550856883) (lf 138550545711156) (lf 12550856883) (lf 12550856883)) (node (lf 14430134467) (lf 9298140900131284402234) (lf 14430134467) (lf 14430134467)) (node (lf 679987) (lf 1022420481317765168) (lf 679987) (lf 679987))) (node (node (lf 1677910037) (lf 837765197128482862) (lf 1153018272770555942) (lf 1677910037)) (node (lf 66524279136281) (lf 17046683744) (lf 66524279136281) (lf 66524279136281)) (node (lf 12765696388194831515674) (lf 8053850196) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 2089211) (lf 1152999579327774732) (lf 2089211) (lf 2089211))) (node (node (lf 1288081172622131214) (lf 1144016568389681157) (lf 8560289152679581302844) (lf 1288081172622131214)) (node (lf 97322144410151951708749891) (lf 9298239972726016966702) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1892455) (lf 139646433427552) (lf 1892455) (lf 1892455)) (node (lf 3227925) (lf 855774098683625486) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1237127) (lf 3211609) (lf 1153018271696814102) (lf 1237127)) (node (lf 837765199679471754) (lf 1080989263955099748) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 114912724033677) (lf 8855401025763917086774) (lf 114912724033677) (lf 114912724033677)) (node (lf 7584210991) (lf 1022408385213284378) (lf 7584210991) (lf 7584210991))) (node (node (lf 9731956877) (lf 3539327) (lf 1153018272367902752) (lf 9731956877)) (node (lf 101716973740181) (lf 117660227125306) (lf 101716973740181) (lf 101716973740181)) (node (lf 52232641372183) (lf 963882476215369804) (lf 52232641372183) (lf 52232641372183)) (node (lf 1728691) (lf 1022435875017654328) (lf 1728691) (lf 1728691))) (node (node (lf 14563877013) (lf 837768495663366196) (lf 7969840213335401267248) (lf 14563877013)) (node (lf 11585104750433446281258) (lf 810743596881182766) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 53332690034775) (lf 981902372954128470) (lf 53332690034775) (lf 53332690034775)) (node (lf 14093884496544902529118) (lf 8191075021639542636556) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 12013887651) (lf 112159246712908) (lf 1153040265016705092) (lf 12013887651)) (node (lf 125907840311491) (lf 9371783757939645825076) (lf 125907840311491) (lf 125907840311491)) (node (lf 9076870067985174806694) (lf 1022395190134030348) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3309861) (lf 936853185627815950) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1253509) (lf 3514795) (lf 8191246163922941165590) (lf 1253509)) (node (lf 105015105872015) (lf 1144040758250029158) (lf 105015105872015) (lf 105015105872015)) (node (lf 16040648847) (lf 1026920778652483638) (lf 16040648847) (lf 16040648847)) (node (lf 62129454063665) (lf 138001461280800) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3422773267) (lf 13691297868) (lf 891817190561988640) (lf 3422773267)) (node (lf 9002857885867424645268) (lf 13691191372) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804653068487) (lf 9298140910026889052236) (lf 135804653068487) (lf 135804653068487)) (node (lf 138554908639412) (lf 124809469476958) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 10805797005) (lf 100064484294710) (lf 7674692312553558081592) (lf 10805797005)) (node (lf 9224227823600260169882) (lf 9297996778346138517550) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332690018337) (lf 1080981566367072342) (lf 53332690018337) (lf 53332690018337)) (node (lf 9408965512754617893054) (lf 1153043559793541132) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1026919682362613892) (lf 131950321729620) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 15503777987) (lf 963869282746941492) (lf 15503777987) (lf 15503777987)) (node (lf 132506789404841) (lf 1044959917515800588) (lf 132506789404841) (lf 132506789404841)) (node (lf 3178809) (lf 855768601528057876) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 1204357) (lf 3227973) (lf 8191327227616722354196) (lf 1204357)) (node (lf 2751782949) (lf 1144031962022789206) (lf 2751782949) (lf 2751782949)) (node (lf 14564270277) (lf 1135006070466347060) (lf 14564270277) (lf 14564270277)) (node (lf 1941731) (lf 1022407285298987028) (lf 1941731) (lf 1941731))) (node (node (lf 11476885643) (lf 3506545) (lf 855785094605373466) (lf 11476885643)) (node (lf 1466419) (lf 139649654702126) (lf 1466419) (lf 1466419)) (node (lf 16174948553) (lf 8043744288718243676218) (lf 16174948553) (lf 16174948553)) (node (lf 8892402629997261095088) (lf 140752723410980) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1237015) (lf 16107044871) (lf 1153018272636338212) (lf 1237015)) (node (lf 9076653869361651925158) (lf 14630518874) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103972048106303450790821912) (lf 1135024762163740756) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 66527500640313) (lf 1044959922616074328) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 2214813711) (lf 102263507550266) (lf 140750240579644) (lf 2214813711)) (node (lf 139650796011694) (lf 981880384332185646) (lf 139650796011694) (lf 139650796011694)) (node (lf 107598678076771388835266596) (lf 1035953265466703968) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3326217) (lf 8191048001141289992206) (lf 3326217) (lf 3326217)))) (node (node (node (lf 303109) (lf 3342673) (lf 855771900197208086) (lf 303109)) (node (lf 15637749925) (lf 126452897726560) (lf 15637749925) (lf 15637749925)) (node (lf 1663115) (lf 918834387595395126) (lf 1663115) (lf 1663115)) (node (lf 8389501029) (lf 1022418280549646358) (lf 8389501029) (lf 8389501029))) (node (node (lf 783705509597364358) (lf 3391869) (lf 6789140497428692369440) (lf 783705509597364358)) (node (lf 12550824083) (lf 12214501430) (lf 12550824083) (lf 12550824083)) (node (lf 981902380672499858) (lf 1080966172667281466) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2007267) (lf 1022431476434206768) (lf 2007267) (lf 2007267))) (node (node (lf 2214797333) (lf 963865986695086126) (lf 140750240399398) (lf 2214797333)) (node (lf 8120639513) (lf 138553766936676) (lf 8120639513) (lf 8120639513)) (node (lf 14698569883) (lf 1080989262411497556) (lf 14698569883) (lf 14698569883)) (node (lf 1711436586065756268) (lf 5903633720499123699724) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 6509830161) (lf 112159112200268) (lf 999913479236993104) (lf 6509830161)) (node (lf 14161600707) (lf 7896026217641687826484) (lf 14161600707) (lf 14161600707)) (node (lf 108203214782563847118798886) (lf 9298240002412830916708) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3162391) (lf 855780695753490446) (lf 3162391) (lf 3162391)))) (node (node (node (lf 598023) (lf 3359067) (lf 8191183113528157863958) (lf 598023)) (node (lf 11142328842871013425166) (lf 1135032459349426276) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 14027415751) (lf 981884780768084022) (lf 14027415751) (lf 14027415751)) (node (lf 16175194343) (lf 1022424877887946778) (lf 16175194343) (lf 16175194343))) (node (node (lf 10805715085) (lf 8926265351) (lf 7674674284960909033504) (lf 10805715085)) (node (lf 103916265447573) (lf 126456320278586) (lf 103916265447573) (lf 103916265447573)) (node (lf 122610110882003) (lf 1080976068271833164) (lf 122610110882003) (lf 122610110882003)) (node (lf 8121131109) (lf 140752723574840) (lf 8121131109) (lf 8121131109))) (node (node (lf 1269787) (lf 98964972765236) (lf 140750240481328) (lf 1269787)) (node (lf 11585104749883086422042) (lf 819750796135940142) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 6510338135) (lf 9371927891819419615318) (lf 6510338135) (lf 6510338135)) (node (lf 14093884496544902529118) (lf 8191147079233580695564) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 55528894308389) (lf 1144026464598868044) (lf 1153040265150922822) (lf 55528894308389)) (node (lf 1026932878448541828) (lf 8412634130898297126964) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 57731273498665) (lf 1022405085738827788) (lf 57731273498665) (lf 57731273498665)) (node (lf 3309863) (lf 1153030365788028942) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1384593) (lf 3457381) (lf 8191327228716233981974) (lf 1384593)) (node (lf 8781505959783715651726) (lf 138547391594616) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1071971074081079438) (lf 1135007169977974838) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 13577312604388730732592) (lf 1022435873407041568) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 14161191059) (lf 1106004) (lf 1044939577892864032) (lf 14161191059)) (node (lf 11437512781245968695318) (lf 14630469716) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 9076798002144061571270) (lf 112158239883340) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8121147479) (lf 1022425980218163268) (lf 8121147479) (lf 8121147479))) (node (node (lf 12684845205) (lf 981884783251111990) (lf 972881985465417784) (lf 12684845205)) (node (lf 68723570860085) (lf 918829989548884014) (lf 68723570860085) (lf 68723570860085)) (node (lf 12986944728738332016672) (lf 1144031961552978006) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 17249059068) (lf 5682272792713718054926) (lf 17249059068) (lf 17249059068))) (node (node (lf 56628540203047) (lf 9060679764) (lf 56628540203047) (lf 56628540203047)) (node (lf 1646665) (lf 8412697181293080428596) (lf 1646665) (lf 1646665)) (node (lf 1049465172316979368) (lf 1022401787338113038) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3440955) (lf 7674566191972782178324) (lf 3440955) (lf 3440955)))))))
set_option maxRecDepth 524288 in
private def p35473 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4d462b18756a69f07041d5534d91921e441d452b38e5a4acc3a0534b89c21b628a0d1410b7647323f9c7f326930a8419582fca68f18ac3505231a4621ae29a2c21f1d614cb6996806a9f4701ac99680ac9e9701d403c82949e633d2c02180471e62032c7d14f4b8086011c7a553438cc21dc27a5c0c501863d2a872c65f0ba142fe0238049217e43942cc90dca68348a4406485f90be2334436857ca67f0adc18f487f913a21fa99ec7370e7609ac1ce533b8cb216f23ccc8a90f3201aa99cc495263b4c74035531f80d64c7c0f0533790fa22c44615335829e0222999c26704291efe45c87bea64b056499248a39182228c35c479b8f3601aa998c8570f6b22ec3da532f80d6029c996c7a30f2d4cae17f932991a21fc645887f0914b22c445286b890b322a442c47ad91721eb241cc8390f4722ec3d15327873a0c7a992c0e501114c8e1bf88e49cd3039c0444e539cd206747295321878a131a514ca29144e022298fc7d10f2d1e6e3cd811311261ee293ac06b24ea216a98ec799115220ea3e9c8a90fa54c6e06e8088a633057404453178276052426d5315a4061b9c304873ea6270d6c4018538a6230c9c18f8101029e04b2987c2bf057a10e2955c7370cde4aaa401c803103221a2986c7370e1e199c3b8530b8e6647ea984c583244f489c42f52d98bf64a3e07281c6911f4b643b848519162214230dc61b0cf24a3c44753078ace1d72465c81910051fce3f98887913a221a3fdc8cb0ff61d6639787590d620d5a982c86f0b014c0e91488bca5071ccc94152378e66059490083590c3248da980c4af0aae14c297fc73302ca156c29a52fd81d2129c97dc08705394be614b915e8f27217c0e0879310da160a97bd2910c694bd6460886ea5e71c0c32c8756a5e310f431a52ef90ea4a4a976c6710c694bae2fd92e984820d42973c49b08fd4b962108088a5c7176434d52e1a4ea01aa96fc4af09b54b762e485fea5b7192434d52d98d960dba96bc6550ead2246448861aa5ab19843b752d382464212968c7110edd4b3e39687050eb54a6e39d86d7057a0afc94d85488f1b1e3445f528d8e6210b4321928ca59b093c31a52cb8e76093c1c9866f0eee1b2c1bb52c98e76093c1c9866f06de1b2c3bb52c7919a217a949c7310a6a14cc3089292a58b1cec12a817306e94b0e0e08582a5830fec8fb47758cc21dd295fc8bf1182203a95ed2b70c6921d639688cb119e1e4c3c688bd10c24af23c7c78f10e94af629a85330c121aa439f4527820204ca291c50d09b5141e29180850a4d0a661218294852f0a6403f82968a03141c3648500a577197495cc72f0e0e1d6295bc43f087600da95ac72f0e7e4ace94392b18e5e1c0c32c87588b87162c2e152af8b2219a41fd87150bad4ab63bc8770a5570e4c3b852a9872a1dc2953c239046616ba952c5910b2a0852951c793111e186a950c61b117a233444748678f1e219a94fc8c110c14a76221929b888200da21cc439086a00da94cc757244b4894430529781420f040848036a52b176c2df4885910a2342949c6af0ead4a462c98595006d1d76397875c906b227441a4895a3fa2252947c8cd11294a36467878d10c2232c3c988bd0e7e1aa4298528b8e5e1d62944c58f0de2192c2d75287a4f6232a442c8b111094a1630d8865113a2242941c2a706ad4a060a8812a8eaf1cbc3ab527f82ba0d4293ec85f24f7233445e47e1913a1f8293cc2130cd6085a93bc0f9023949d6449879aa4e70aec36c8105064149c60238233039a07ca17bc309068d0bb617686c305ed49be02c823504ce084a936c30b069d03f607f80fd0db149ae158836ea4d304ac38c812ca4cf0abc19051f78e2e47da932c6cb0dae13fa273c4df09ce1b62931c04502aa0222930c5c90836493292fc1cd03e207bc37a82f0a4bb07340f8525ba1ee101c87f52598c9a19242fe525784e20dac0e98256a4ab19a42198634a49b0164926525380b208dc0445251872e19bc1cd524f886e18d2926c217006a0ff2925c4f709e21b62924c693094d491e02d841b0111491688b86772219490e86a876921ad490639d839aa47f164439b870f0db148f621286930c011f4645d87d0a47308cc91c523b82b2071a91cc059039a085a000c013000e000403583e70f2a209645c88248e8f1cb43fd88010f261e3c45e88670a6614d435486090e8d48de35b8536a46b1cd432586f10ea51d7e39787070ebd48ce21280888c0f181c3a388bd0f261fec45083570c2e1ae2303c6070c161ae41ab9231914a22c43ff522f80fa1492916c4ab0a1a1362915c671090948a646687faa44f233443652258f1a233a8fcd1f90a91488e19583aaa4430ac417a521f90be12b41e787931082131a90ec50d0af916b62c785ac902f1c6436c434b8e720d2a3c8c791102d486e0b2835ea43347f44365217824606ca90ac739096a15ac21e8548a4271cbc3ad875d0d4e18143a0520b86b21aac9055211919e1ff646087fca41f0a8c1ab520d83820cec1d5520b86b6182c3a052098e5e217c43087930f1a22f4467873f0c0a1d5a1a5c43d096a15221a4c34b01060d22903c5110dfe4816371833b0e49480e39884ad0a614806398816506b547fe40691fd919a232a8fdc7070eb547e625d84bd006d47de2c8866b0422175a8fac7130eed17ee03e8083053917e62fc80870bf5) (ReplayFast.packedGroup 6 0x50060ce9072a7ff08e410953fda53e14c29fdc6e727654fe61e8880b00d54fde28784d8a7eb0e241cd53f3813a11fa9f8c87711554fbe21391dea7db21742ec8720a7d707049f4d1132212135482353e79146233a9f2c8670d714ef632593bca7c70f3c9c853e1813202fa9efc78d11594f760a7812aa7b7057429653d98dbe177439153d7848a18029eac50d260b233498253d3870a0dd29e8c6dd0a2a23344568724a79f1e5c3ef8200a79b12bc287920309b24f2e4288862a793093c1b753c78bba4cce3209332a7234e4493d53c5a53e49ea988d31123e54f0e93e8740a7334e649dd48cda53e1e3446653c1879e143425586eb098d4efe09287bf0f154ef637885aca77710b444853b9a44e16029dbc59b276b131c4248880a767190c39f53b18dba4ebe32193a3275b49f439f53ab8cda4b429d4c5150af94e9e437929f0a654e96272852aa74712bc9d0c42d0a614e7e2aa9312a73b1c442b89312a7370f7422e5399a58e21b49cbc1c10b014e5611d81f6a727090c2fe5391898e4e3e4228862a717040409553878dc2145439053538a0213fc25c812aa6771bac999c3cf0b354c962888720a62b08ec0f753138cda1dba23ec62908f9450e8a185bb23bd4c468cb871f23dd4c061dc83fca55b1e1c3c552a98a1e1c8293dc42d2405497e029938aa437014c9c3520f80763e8a905c733262547ee11e834c8c0f1cb4303409d80aa02728fcd36726212336396931491831ce48fc48bb808e497a45cc72d2415223e39b888e91631ccc90d48af8e6e4d4a454c7372551229e399920e9143162c99d489d80b24cca44dc2412649224e397927a91231cc498042f7829e0bda446c7372559222e39791fa9107038414e45c18b1617021adc73306b5166e2c4859a822300f408845bd8b1616f20f2c03f03c9078e01f81e283c300fc0f043d380820f4a1e8c04107a10f5602083d4815700ec05540a78076029a054c03b015102b601d80ac824b013c0924115807a045205bc04d016d080e0288202840b0144102420180a2080208bc03d022d079e01f81e6840f01441034113807a044a1f4c05307d10fae02983ea87cf014c1f343ef80a60fba1f6c05307d91d6e397875a8b7f162c2df48439182210a43dc8c110f51e76466879c876f23341db4877919a220a426c8cd10991fb646687ec8f8f23343e3401b9126006a410c89310411f5644987d48f4f224c3d3483d9126222a415c893107920a6449882a8f1322a43c4481f9152207a3eec8a90fb91ede45487b6903322a441447f590321fd23f5c8190fd51f3640c87cc90a721dc429484990ee212241bc877106d1f2e43b87ca90fb2274448486b913a226a42ec8b1115d1fa645887e8908b22c44224823916221f2405c80b104520fe405885c905f202c41f481d901620ba40dc86b1119202643588088fcf21ac3f347df90d61f7a3ebc86b0fad1f6645d881c8f0f22e43c3479f91721f6235cc8a70d711e7645086b8876f206c1db406b8f3e01aa3cbc79d00d51e563cb806a8f171e54035401b8f16006a3c4c78900354a56329858b252921862b3816506b21adc397835b0c321ac43098757119e2304430853886af1ccc1ab435f8e660d7a1acc73306b10d76399835c8e7f1cb439f47458e5a1d1229ac7310a6914e639885388a631cc429845338e6214ca29bc7310a6d16762c4859c8b3f16242cf528180ae4a029a1c737268543962c890e4a6db126c9b653658c924d923bac7370ee94b5639b92d4a5a31cdc968526980ae49a293cc05924f14a9e2c792a6a4ef011493b452780ae149a935c73b24d54976119925ca4af027c92b52618472498291ec2452479084e02c8212842b016410a421780b2085a10dc05904350ff602d83fc8ee71cdc3b947718e6e1dc23b7c7370edd1dde39b8776a3eb1cdc8fa421980b208620f8c04703e10dde39d83768a931ce42a441d98b2a07621e1c5930785175e2c885d6825b015c096412f80ae04ba099c057026504c602b8130817f015405f40b3808602ca08ec045023904ae02b812a8b5f163c2d745b38b1e16ca2eac5910ba9174e2c885d28ba316442e845cf8b22173a0f7c04703dd07de02381f683e7011c0f941f5808e07d21edc04907b50f6602483d887bf01241ef43dd80920f721f0c04907c10dbe39d836e86e31cec1b843738e760dca1bac73b06e916c62c785b08b6b163c2da47538e6a1d4a9b4c04726d14a9602c92a4a71b05943a392008f0f1e1c00d538b81aa4e1a9c4c3a7222d4e1e2019338813b02fc04d809d0c694e1603581110f6a1e5a9c1cb4d05162a729c0cbb90516373a9bfc3fd0b260efc36c537d8db2042c9ba537b8c5e095412986d926f312dc25c8036a6ef43cc8d8857b23694dd6317862d01464a429b9d0f322fa0e9c8ad5371849e0e3c13f536f8ac2159c6c351db9fb6096c89f5141a282476a5d9c65d0cb22eca9b6c66326d710cc240536980e2009c0f9536780ae016419353658cc6126c35053638cc612843505361a3fa21e29afc58b0cb61c2c9b052f584924d7a45fd2f5117d4d860ff85bea6bf19743fdc72d0ff54d76372863f0e831cb43a0535ba2524064166917ca6b301140238e271d1e0b3476551ffa3fe0eaa9abc24925051d0e3968742a41f092490753558cbe1a729a9c391268549ee25785630a651fee3a0927b0ff5)) (q (ReplayFast.packedGroup 6 0x14546bb533ba6f60dba5becbab17164cec5be5435976a2e2ca1a8b7ca8f70adc1c794bca8eb1c143ad541582ca51ea41cc839015137463218744976f040409643359ba20cd46d88bb7199e059497f85330c32184435786b7095e0d7c6bc88cb0ae2235c3ab8dd2976f0cd46d881c10a5e50546e98bb70f1e16046a785151b9d505619a8db10382505415b8391297a4e0c14b90cf0322537aa0ac3351b6207045658d4f0ae235e428681230e1a4b7c977c581109a21b219acdd10a5e0cd4a0a857328ea4bbc5655475a926334438394b2a82b0cd46e8947f02ca32fc0e08c9927aa51d219ac3352829541e0e08b30aa071abc3088530a82b2d3c583941516950cd619a82b70722540c0af83770c5654163c29478aa073744a3f43358a5e2b2c19a870728622c1a6e8c52f10ce2edc3c28dd0aa030caca7fc2a105fd52f612794bd2791524e0b29492976f23543aa857329ee4bcc445875d1b8e2b2c32e8bb6a9ef2354463875d0eb61814353873ea96b059445c54a982460bfaa3dc37d28e151e638983910ee1480631583769ba34b1c43692011b6635440e08dd10b01480643388c728f215c49008165199e32fca548c98a40315c443388c710d2232ca3d88a92402353c64c88b986fa22e2900cb4d10ce231c43488cb295232fc5d1837d04924802a54c6e703821d0c9ea837d194d333665f8c990382160428a8ccca8f72b2ca3d8d4f29263262a3dcacb169a1b9ca49947b197d524e1be94b4a8f7219c463873f292651eaa3cc52f10c62144a5494d115960cd46d88d4f28f235e2a54c52f258e21b438894a9066a36c46a781c129ee373aa54c2b7072252a2a7ec2b70db153ee37d94b6a9cf21a443388cb11aa539aa7cd1f716e553de28a8580a9a712b493d94d30a6553d62568be127c630423afc7310ebd53ce39885330a62057c30a842d06ea337c680829f0dd6228aa78cd5124f6154468554ef8cd21c541fd85cea9db109c3014dc19b6635446858dc1095a1bac9f18dd18a2a3742a75c2a11149538e30c835ea5df53ac97781651932233446794e2a9d733446a894e982ca533aa73c75d29cb1d6c30986b106bd538e66892f316860fec8fb94e116e5505625686fb2829538632e875ca9bf05ec1b84bb787f647dc5db54dd8dce1d0aa35c6f30ea5223ea35888f0ea522a6389866f1151536e12488b0a9b3182c3a054d78b1e535637a86d886bb05941ae54d382ca3232a3fd47f0a6553461c882b70e2652a6a548770a99f12b429954cd8cde0e4c3bb54c1879e167a19ad4c1159636cc19a8552a997190c57a54c9870a49aaa63c18102f63ff2a62c3852939488e1c09222a9874ecc3a1838117c153062b88b3103822c1c9ea8b16a97f093c95592f70d9652f60c28376a9770ccc39254b99a6a528c6d75225a44a14d2a5bc73f250e1d6aa12c3fb284952d61539470a96750c4a528874a9634dec1ba542f8cd250baa57c6f50b5952b625681230e1a143496f884f253e228ca55c6150a6152a63158377030a0dbaa53c091006d2fb637486e717d91d7e66f875f17c152960b28c98a947048c28784daa943143c2634a7d8e1a1c046bb4a7b829604aa3afc4ad0e0e0a843778a7b0a62184430a93e70ebd29ee383886310ce229446a860d0ebd0cd62228334866f22149af4335a91237446a88a7b14fa1c04466851527a221bc456857d0e42160419a833701a6104498e549f83020dd2a4ec2b106e121d643a875aa93709541b954998bb21742a4bc2a7292b05941af861925fd524e304860b054e05941af880325fd5246091906ea91f2174392548d833a41baa45c1330a4e040c1b854898dba1b9c6a65487810e020c296548582461c34291c4ab0a45520e36e93b2a903048c96f547f8ae251f625784ad1a3551ee64c84ad0a66218c4288571194e51e6091870d0a1a4b7aa3bc1230e1a4b7aa3ac571194d51ce1538358a8e31d1c1ac546f82a204c2a36c2370431223e30e8625111d51ae35d86c30ee218ac1b752f78cde093c447417382e605c41b592f6a8d3056c29694678102071aa32c159069d518e3c788b4a8c301f4253545f85620bc27f1d07f03463f8aa2ec14d02554fde25593f6a8b71ed43ca545980fa14b2a2bc6e7276649f493d54558c121cfaa29c3290e49514625584c6a89f1c14286944d8eb648642c0544b85621b62a24c6e70a1a511e3a19445917e1602a21c375049e0e7aa20c84510ba229426482c50e4950fe2088231263b4c742494893a846224aa0fc6e10a2a507aa1ec8cf0f1a1cfaa1dc63f0dca1cfaa1cc1c10a6621a443392c70f9a235443681b525e61d742c180b51686194424383fb08fd50de9dc93baa86b14549dc927aa867508c93d5431895a5052a17c3fb08f550b637387050a1a50aea0c8580a8530ef41ec54278e1e199c3b754258bb2173a904d2090a621824308873f250e1d5aa11c86711aa1d6aa10c6ef1149505637388cd241214c44679414a83f1bec39088ab23fa1d6aa0ec1c1283714442c0541990de21b43c691fd0e7e18143ab5417a3fa14c4a0ac6110ead504e1e786410dd612ac2638847108221fc426859b09b250462ec83e30b9d503e4338532a81b4a1c3a0540b9092231aa04c741280f4c0c1ac5405918e4fb63c79396a79b1b7437f93cd0a1e480c1f1886327da173aa01c6670e1e175c2e782390c05) (q (ReplayFast.packedGroup 6 0x17fc1a886f529621b6429d85729b6f036c135933d013934be1848130910b34bc324849b086616dc44284cf2602117402d86632a2e544c24080910aa21dfc39b87630c6a02fc35f86d504d652249bf4da59b6e17746d255178866192424d8663010201fc06b80e109021a7ca85d50b0bfd34be24d84330cc634bc24095138ed2532aa88c07f00fa0d42a44c41b0d3d35fe3a4877e9a5f192424d84330b6e2214267930108ba18bc318866301ae5442450c4af095634ba442c05b0b6e10cc324849b0cc6522434f85d9048a106c2ff858f2a16120444287370ef21d8c31a809b04ea228437a8d7f26024dfc16a85b49aff545404d827511421bd402d83e308662fb419485032a2612a46bf81cf0dfa16d41e295170dba1c8c45988ad110e1e342de86050e7d545e58586fd0dc21c8c45988ad110e210c2de84c70cb614545d355158612513e0a7834e9aff091c39b843317da1b0436b84b526f635fc5a8938d86fa2b8a6bfcb5116662b8c593855b271922861a8807d017d221624d86630c92522434f84330b6e106c12285ff2a1612042c7805b17da1c6c1858303110a1cd4378944f0c6a4dec13a839c910b16dc122841b0bfe1c6c184830b07c6176444284332a1612042c78329114235fc31a82752a2935fe39d86cf0a0635fc65686dd0dfa0df439193df0e855456a86839caa274de4281550d813618c4181830b00b62fb405f807d01ae0d4422e86f526f64c02450c3e316aa221638192b1110a228238dc4332a1612042c7805b17da0d241a786f500fa053c38d950d0d961b5c281550daa1a1b1431a951184ea0272a87c10b006d543628186cf0c6a09d49bd83988e370d2437a93010e3616d416a944f0efd542e2c784330ed21dfc39a86f10c6a542c1a4950d26021c6c2da82d5289d543692583670735542e39a830b2a1549b639a834f24da542e181924b289d52262db849b0c9210cc5f686630d2a0904a85808100fa036c070834f24da120422e83030ed24c041dc877f0e921cd4a4483dcaa1716dc324849b0cc6532c21987370ed21d8c24094a384d6528c980845d2a13024405f5507810a0d3a980c4152601528e120805b08662fb41f88089029e140c36086d70da6528aa7cc85d11a153d631a94f384c60a52a69c1cb03c1532e2a8877e9c4338846fd8e291c5a014406480412639530e71882cf1d39528e92592f70901522602d858f0b5e492c31a86d9039e120404d9378a89f1cd402d874926fd4bde13580db052933f61be838115452fb6024804308b92e8e183826728d90cd6a5192f70a9e153419a8db11b6634d467e86e70c861cfca5b88bd0e0e47f456594e128f62e8a19ad2f70a9a153c29e833529e65224a278bed298622f48fe888b29a651ec565548985620e141ba824f2912513e6a78d790382513aa44d4cb291250f4a6954f38ad64bdaa78c1c10eba370690c8582866b4bdc2a794a3066a374c6a881c11b821e3c2c0850d0ad635eaa6fc73b056e205aa69d4e129a52ebe15b8baea9a74b3c5c954bf829a04c2a5cc669041e175aa59c1110f6a1f02a56c1a91f555296379838705621d4c3128374a94715bc97b547f856e0c82a12c78f0b014bde19a8b24a5df0e4ca5f45238a1a4bbc2914ff7849e53227a3c22b25c1331e663874f0afd370646394f71b2e15346a893fb1a1534261c9824f25561b2c1bb4cd18dba1d0a666c4ab2945331e15b8391240251e23afc37106e61b2c31587708aff0adc1c88370866b0cd43af85510afe5094a6994a48aff1d7c2bf8165258e21b46664bd18a1a16022bfc86711aa21a446583350aa21d7c2bf8bd119a21e0c91a8cc699a30de44308b4e998f539c6e04bd18a5e15cc65f8cd125ee222c979875d08de2b2c663865d29f115fe963886d10d2232c3e683350aa21d7c2bf8d090ed23334a1a950717a1323632094c097a306d40d98c8d211a060ca638bd11ea532360c5817b031e3fdc7a38bd181de04dc061808b0222029c559c7a70f7115fe963886d10d2232c19a85510ebe06141c58191033215fca1a8ab28aff32fc64c8c8d17a2070425686ef1e8a15c4653850d2722111c2bf4d09a46a3422a1ac2a306f60d62684cb0716622bd459d84ad0dd64f8c2868571162d337e03e829a975f0e3c5bec24f06ed29f6216844c8ebf29f419a852f0ae615441c48b7d29e22ebc0e08cdf0f061d7c3a94cdfa84a057c1c486c306ea093ca1a865d0eba23543c7858128fe337c28a8d088ebf50940af862506ea0adc1588acb0ebe51fe93d8b06a84b14d4299842d095a337a5d7cd3524f633f25bec78310ce2354432887f0712154491a8dc111161d74979875b15961814328865d0df251ec5be9425175d51f697094b2a8731bec3ad52f78eb61abca1c4d0182461c34a804ce987264bda53ec3350e6a29f415b871307220e24a6883710e92057c0c0947f258e21b467494b9166133a615b836f0c5e1b649b3937b09e601e4023807706420bd41a84a7d866a1cc45658a7d28fe057c2a883891a021da41b8829f0ae251f4298842d19fa337c6748d090dc252b2680c731246a15c4a3e8531085a33f466f8ce91a02048c386850d0dd64b7ca56884f054253cca7a862528d552ce42d851e94fb2b2c43192c710a221b42b8947d14fa52cca5cc1c10b02524ea5c94931a3552e6288850d1a9952cea5c8d64a927) (ReplayFast.packedGroup 6 0x54f49d591f323d647bc244867317c655241458b7f0a222de28f9d1eb091209640c7954c97c7039414d819103160904121823b23720bb4812919723e60b2c38f8be2aa9b47ac8f78f77091e02b43d287a10322062c0bd87b70f5a46e481290b92a5a050c0788fe702220364165923b232d4dae336936aaa834eac2839540a3db47b42ba91f0aa9717ec0e35541aa7a4eac339866d0866120406c923b038e05342fd95412a9345bc8b6857522d154f69d594270ce6039c91d81c7010a020c0ad814d094e550414e953caa835504aa3d5470a2a144457e55479612143458c5541a32a47bc84083a1236a05e40d590b6aa7f02140e3553daa8611148b6845322c254f4a9f840b07a25504aa2c80b0f79550e0ad852aaa83062c0bd900f2136050c87a553f8a0e45b4262818b201d54f61d883b307fa458aa9dd2292a7320341d555378cee47ca1e9c5db07a554d6072829b0106071aa99c4070f314afe91192bf2a5f18ec37483810e8154ae38b866b04221742409c86b10250c96114803f009e04ec970431d864a1b2c18e5529828603bc26a81249747035c5d14107820e1b62972c0ef0225496e088800f014d496618783050db11ea618a86d880d31f5c3d4401980d243ec00c83ff0a5943fe2d483dca1ef114c1ec50f581e2044a034c40521ee016c20590f5081e43e420990ff003201942338fab24b2111422b849d1ea64b9404582390486431c867825b2a5a01a40545259880a43dc20590f507fe019a00cc01921f6101487b841321fe496c20590f5081e43e41ff807d0772114c92c525b803243ec20590f5080a43dc1dc840f21f2104c87f808307fe4c04a9883d8a4b3129c2fa83da8f5f1ed408943ef8fae1eea00cc0190a0d075e17d81cb040901a63d187ae803301f400c952e80cf0ee41ec401982a240fc0ab8ffd01de057486d80832a6643d40eb90f90032496c27284672a6a43f200cc49b099e019c03483ff2a62180430190f70b6e165c2d490c1059a04443d987b9104a1f541f7801903c5075e219953321ea054481f806f00ee020c1ff8e751cee100c20890f721fe138427584e507720fec87e952924b2180436c866326da18d404d81d7006e041ca955535835e3eaaa99c08307fe1034200840921fe43dc87c953187f6126c300552f87fe54cca98952f21f154c61ff8403081254c487b553387fe43fc92d840d2a630fd41ec90f4aa5f129c3499100aa5b022c05b552b83564232a94c5a507b91d668fe92290eb1549e36a86c70645549635686b52a474a2ca90d21106ad547611e81f0aa1b0a8419582d0a737039491d52e580924b9200bd2e100d61f0c40e8125002e0f9a99cc40f0af6034c99c4e218b520f826b9c73b19fa1cd455b873b0e6a32961bd8ae497470244059436786ce1cd439b877e910b12d428146c5898e210c45643f1994a0df46b943678cc6126c32484330d8a11ec2408ba30d3e091420d83f10c6a4e6c2ff836704ea091c2ec8885073a0ca43bc8b45168e2b7c1be86dd1c421d0a38dc85d0e450d9e13a805b08662fb4a86836706921c6c37a876326f64dfa9cdc663093610cc36284810c920fc431a8275013611ec5d1869f08360fdc2fa939b01ae02faa8cc8531169368e6d1850d1a81545e37586ed0dbe2fbaa89c4af095634b2a85c6ff0a22155c26c54f586fa2c6aa51d1b3235a15e487754898c0a4a2a99ec79d115549b61538606a4834cdc2cd4e21918622f442e92290e4636de35883569747198c24d84330d8a120432483f11b6d1b161f886490936198c362869f1b6e126c331843308fe126c33186490d8a1a7c120876907e210cc5d18d7f069e01f492094f49aff0c2c18390e4974709043b484330efe1cd431a82631746020414a4ba388661da43bf8735048235fc936807d29e91b1621986490936198c12286c508fe106ca85849b0866198c362847f07f62e8a16fc15505be0d425d1c7692a2d226e11082068d8b1da41f884330c92198c23a889b1746175c36287170c6a09d41cf4ba3860e09dc1cf489b8ed20fc424d86490866198c99e43f18866126c33185910b1e1b4c36383f1048a17fc20d951908f50fc6442849b0c92198c339869f0b1e164c219948907e254723eec40f1e310fc62c88ba32912528c3ee85950b1e09040f880e10b2210cca5184810ed2016c5d18bed088a1dfc1f8889b011204d47108e891d5a3ac4702803f0456103c02695209c43090421994a309021da43bf83f101c2016c22d8bed011204d42ca858f03e211140288e211c2a3c1c78c8e9d01920104205821f26393886028843317da090402d80e109021da43bf83f10112104c1128e2087e30fc4a894e2184821644a8a8ba3088a04d40aa815908b6388401e95211cfa391c0d18e10aa434c7406480d31c01547e0aa82f48fbb09042c78595088a3c547578f1f00a208942088e130192124c41d87dd03e23a6401f81cb0f32081409a82f9069d547622e841507b9528e36386cd0b2210cc23a80db29455226120843325ee11fa442c49b0c9210cc331888508fe11eca4486d30d8e546434f824125ed546e7868eaf0b763c7aa8cc769048a545428295178efe544e2a58572a913126c2198663110a11fc23d87690b6e19246db869f267b4cf439a877ea67b09143b4805517da18d404d8275017e0e7c1ce808100fa0c2c181836106d6)))) (q (q (ReplayFast.packedGroup 6 0x296e17d8e3689fb011427e4a3b9d3a38c41668eda86b3233c3fe8358941f3b6c1d38ec493fb3a342cc8ece93e3038ca3349598f3e1e2a46dc23d03e50b46376859905a120fe7388e6b059a38723dece851dbe0e9c76347a99e1e3c7426a8e4a8b5708d410a44fd81f6024c94843f38b1e164404280830bf90d2e43488cb06b10c563bc92d485d705b40b48036822b195437d928a80bb013c02e8f9080bf49d428e405d80a23eec0298fdf062a01741868fcf00be1bd42e68fe505d6106c20a8fe9022a3f72175c6f500a23eec0298fdf12d63f745078fe9022b1c7c4f889fd1f7213141758f7c80bf014c7ef805f0b9a3f9202fd2771efa01447dd805d061a3f3c18a80531fbe04542628fdd082a017a08ac0511f7625641668fb924e2169c7f4871f13f9017e93b8f7d062a014c7ef83b900be25aa02ec31500a63f7c27e84ed1fca0fcc51d8f7d00ba3f741dc896b0dea017e2d285ab1fd1017651d8f7d07e6014c7ef84fd09da3f9427c8fe7099e0c540288fbb098a236c02e895900be1ea42cb92711f720b34aab8fce80bf015c2bb85751f663f840a680e70112494c1198fcf059a3ee202ec4c51fce133c006800900ba017c16186f3022a1ee43de8821107e0f4428e84450aee3ecc2a9817b069528ee1f980531fbe13f42768fe5062a01447dd927705d60b9c37a8fb91f9e25ac7ee89f11fd2283e11c92dc93e31c7c2cc8a5a92d70ee41ee43f380a63f7c27e84ed1fca13e47f384cf062a01447dd83f30836105c20a92391fd23f847ee8fb90aea16643d484c51efa49dc37a8a3a8f53003402e805f0a3a0f54410885a89fb01447dd80531fbe49847f484fd1fca1ea40428087082a04bc7ee80f91efa13144fe871f069e3f3a3d4c4fd1fca014c7ef80511f7649847f48133062a00cc07c8f7d0b561bd41ee8fdd098a27f44f8871f0b323f3c1728fb88b570c540288fbb2aae3f3c38f89fd12d613141668fdd1f7216ac1ee44fd80a63f7c0a884fc862b014c7ef83150b9b054427684fd883214a218dc43d09010c5627e8fb3029a01447dd80531fbe386470b83150636173427ad55d02550c6e0288fbb00a63f7c70c8e1728ba00cc0188103042e13d404383fc862b13f47d9814d00a23eec0298fdf1c32385c18b831b062a0c3493984f5025913f60288fbb00a63f7c70c8e17141e13d43d484fd062e3f6a27ec0531fbe385c5078e1900a23eec2e6955d026613d627a84fd0db1283e0288fbb141e0c540ea924d289e3f3a926c3a71f8649bc7ed4a0f846a08dc7e183a71f9d1ea67f280511f76014c7ef8e191c2e4c047ee87a9247249847dc85b31fd216644f88a0f0a1e296a3d4c7a9062e0c6c186927302591ea6042808307fa49341df831b0f51576e11b8216a4d349a43d4812aa4ef052c93b55d9839a07baa85c4af2a150af615e825306dd4ffe2eb93ff0b9d575e2da823f0b5955c636f9570abab0384074845caba703649f046858d221a1431a529b8dae4a6aae8c63304a60954460548f91160ccca4788d0ab9f0e448fa558b879e562aae6c24502b20d42ae5c433093650baab3d5671155572628a9304ab8f191ca35c38728d557164558724a4130e8c39246a58e0a12bc90446a38d4a187435155c3829a04b2ae0c73f2b7f4f7c39055bd8e2653f2addc3fb29de56bc28485d7250208e40188212ab7315b43bb55b7ab3619e2adac123208956ce0a7813090ef21dc45e529b8a92110c94d55b1896a13faad7c3fb0e2a13fa9a8c70526a156b62f48720a4ab164492a54fd8e7653f2ad5d1fd25e556a63bc8752ab4f08ec14a47e3845e033405382910f461f8aad2d56f0e41568e1e293b6ab43156c9cb559fa516184c1ab44c18fd2217445282d309821c92acec7232b37217444c5599856e0dbaacbc449090e1a6aacac5f50cbe1a6aac9c66125a1564638f84c6ab1f53e4945558d90fe2192ac5c59b0892562641b8880ab0f08fc0fb558588420f82ac1c2a10f39560621083daaaff0f142245341a6820ea2abec7370e2655ee15786d8aaf3195431e84890cf155de38b86d8aaeb073410955738d960bba43dc87b112d1c6e38d88d0aae317a42cd556f90f622b2ab6c15b2ad7039c0e35569823e499aab3d1fd0ead5596374837f0e81225644a8756aac71b9c39f5561894e0374242555f859a0782aaec10502061b62aaad5550f15556e15e825306e9556620083b3022655141e85557829e08dc186834caaab1e7c1008259017d554e065803b009e03bc3cd4681884a129c34486810c695546171811caa9f109c2ff85b50c0219142ff554d8dea16d2aa4c81d0f89120e08682cd098a0bcc5f5447d88fa120a83bc053009e41daaa1c6670eed1f9e3cb87e705214eae2bd91ee90170f4440587aa97c74eac5f195418382141caa39112aa7b021ca8351f18382444a8a1d14323e1519e22c84a699bf020c66f51ed82b6071a5f1d53d284e2f8ca3391ed115206440bd9541038e0534aa18575216e06ac8405543a16206ac83e55418ce6020403f80e50c025194aa051eda8ce2f8ca9e93ab284e19ccaa1808100fe0394300954923da0a2c33b91e92a9a463ca3287132625553638f855f1729550ea338be32a7a509ca9f8673038e48ec0c880830c020a6caa0d1ed2a9219dc8d883a1231d519e9d5850697c74eac5f191f382b6519caa14be3aa82) (ReplayFast.packedGroup 6 0x49c60a09270ade7033405443e9881a0fa2a6ac58f29a95a1611c9684ac2b087cb0a555f827e044a9ecc2292abd0cd62aa83348b1b1bf49ec43b78b1a0edab41c23f2d0507ce11f81f28617052c18556478e22591aa69c21f29a555c631c9570aaa30554aa855958c8a5652a5cc717297154b6061952cade308ec0f84d2f829e34ba44ec23511392236330888c9107090444148af8e2622baabac2332ae90176026805c92d710544b556ef883e49d2aa1c70f2a854976023925caddb1c3c9ff56eb86f60a2cb7056e9834606947e5534d87020a2c9a6952eadcf0e44acc543da87a4ae2b60c2b52d8110e621c930f02ce0dd2b72c3330e455b8e3bc9234a663050c99856e1a682592ab6fc8cb11921d0ab6ed6750b9d548e302860b2a455b6e38b85d6adb3109c296531984824c62b6bc8a30fde0bf2937c30724dd5b5620780d50f155a0e2109682802f13540798124800b1c542ea400380a6135400b800500061f0c09256d3809e04f43cc54af83de52bc0f856d1810e020414a866505395b3e331829aad9b188c24056cb8ce211fa710c4211c4107ce2d481f2ad9305243cc400d8082207c3cc800d07a15b1e06d93e0ad8b1e8cb5056c384ea18d2919c24324650286050809f0c695b061598036ad7f0ee487b56bd8cc610cc324863482e305c401b56bb8c8610b42244e69829a39a29a1c7112685512e39d944aad7305ac0b39290ad6f1924219936d015702acb5ac0db01395ace28a87250d5e131a140c28b0cf509e6140862b04f15ac646787fd28e55abe15b93c8a4334b5c90c8584a5cb04dc97256ad89f204b2b55c14f061204aab54d2e110b61482b53c7a32ce15a9638f82cd17f1041e0848106ad43022cb5056a3810601fc0e356a1818602a2b4fc1cb04015a76020840925c15a6e4178490ad3311142485697903a01aa22bc033083a115c1ec56958f1620941f65693888a02a29d2c41902b64e92b48c7a501525a3e22283d8ad1b0234067932d2ce55a2e3448602ad13056c2965687904a0f9aaa4c1252a920faaabbc0310426085415d9576ad0b171410a86650c01147e28f87af10ad5a0e2d485fea4f3085c93c85cead0305741a7567f82ba5982b3ec3b307cd59ee21083dcacf3106c1fe567782ba109c29454d5855e5352b3ac3b9082a0f62292c41f0a4959ce0678447015159c604680a8acdf1c442b8964cacdb100c1f3566b848a0222b33d6671f7959a60ad966781b2071ab32d55d02590c4e18983190db10c2e07c812c86070c2c18186d8acc71c4c3b95661848a0d42a99c0532a650b0600f8025011107460e882c085cb0074011808885ab0b9416a86d8acbf01f4040852ca4931094924565d848a17fab2dc11d05ae0b9c36c56598cd2174204bc13f21e9025604a80970c69594e2749652acaf108c0a884e90a4943fe21090feabb308ccaec479b807a1e6ab2ac03d0286103c3cd43e9876616ec1f4565382a22eda41cc4090192111c045883909255946231846d0c69593e21184a6ac9b19b43bb564b86f6229ab24c6dd0e81591e2b894ccac8b0ef41ef44718aa6061491a426f88e211dc31a40ab84ca09bc31a4069815601a4a69527181e20b3408845a78b4e49c2b21c15109d204b2b20c1cb00a24c7a102c7df040958fe01a81f2a663044c998851cac7b13cc082812cac770404940522f810248bab1cc02d017d078e10f81cb03c520a6122823d0b5d001641492e1000a0f9a07ac0f301ea4f9429b523381d248cab1bc04108164b8287bc41d21ed58ceb198ee2ac6b13547274eb59d6a3adc1d38eca9d6b0e8c1d28eb4ac670e8c7664ef59dea15ec77956319e3e15dc793562f81324a42a61d4c31dd558b6731857b1cc158ae02b80592a4d58a62bd8ed6ac0f581c7468ecb059e3892b13c0c51c21589633b8e7cac4738740a18e7eac431ecc41283e89a7b178469e561f888e033c056561d847a5452b0dc2cb02820442b0cca512562298a0e1c7a503861e62b0bc3a31db530462c78591181f303c60985e11821580e0859290abff57fc78384091e314d16b0193451d39585616794d2ac271a542fc5611828e04fc717560f861a085a06bc0d72a115836065960b811a029a60ec1570a59306660e8c18ac130bec5de5607ac0e389c1648e1eac0f0b2c1668e8eac0b3b9c2bd8ee8aa3f0d24a8f834eac0708ac1128e88ac03010401f8e92abff10442068f00abfb072c98f55fba9f24ac2afbd5f70f2957e606580d31be1496e3cc87950f4a1ed492d55f78f6a045aafac45b07bd57ce68b8d1cabe300f40208e28abdf0b8c46d55ed9e3215ec78f524d80a201347024ea19d423b141108eb09d4308bc1128ea09e3b10649264f179e2e39fc74085751cf93c5e78e8f150aee3c5a78ec57b0af23c72af5ce2f0af638b2af4c15d083214b2715ce2b09aa386aaf3c085010e0d42af2cd410bb6351a60ec5db1839578e1998bc2abc3163c2c882450bfe02141a848db8b1e165446d4d9fabc2367c2f48da6abc317742f08da0abbf111c6fc55dd9da63b3c2238de6aaaf166473c4d1980a6013c7224d178b1e164468c85dd1a2d519e36386d30a0a1194281544f9e563c8c38f8edea76f19041e793b6a5bb3c242628f22a4eb163c2c983dca4c3206c3cb524d8b22164c27283fc8fe71c2c9af81ff0fe53c3e7918f1b0af63a1270cc41d07b5)) (q (ReplayFast.packedGroup 6 0x122431e883310e222642c383a50cfa19fc30885d92afd602e370884510ba1cac39285d90d5e4c8699085acb013156c9f154bb8e0252ea9f1c4ad27c5601e615977d1975601619d83331775600eaf393dab0035ba43b48fd39fa6436abffcd8318be5df46c2578189565e02875cf5121da111c87557fd8c461522bfcd7f911855fee0b7824f27a55fe642e974cab234ccc1e79590afef07e487257dbafb6131abfac8450dce1cb42c49333079e229438e84c6afd323243c888c310ba0ea4bf487228037006c3dc526d86fa49b2bf9c665073d5fc638c937aafdf053c97457edacea16b2bf5c3332dca0ea4bf4c5d9050a1a7abf3d27d28755f9694e97e38c5a1b62be7c37d2f9d4a76159929cafc319a42e757df8c2e1ad41ab57dd8c9a11729e9c2b127a552a638694a8afb717641e285acafb31044248569b882208c4b4d57d78bb62d22beac38515715f4e0a084c8afa30df437397cf8e8648dc45e57cd86fa5e8a91bd229258e0df491b57cb80b2016c2eb57a391921e4445e922911861fc41998701054e51ccbd183aaaf931b9c1be863b2f8f1d04bcdd79b117949b6380926caf8b0e04be1d7bb11861d0abe0c3332e992f1619d833317895efe0af8532af7b0cecba657bb8e020a84260425d8516195c12e83aeaf732a6cbbd8accaf6f0ac45be425d8342067c298861904b95ed6bad81a124f556c60e682148b7f194c2f086fd0b7d256638895b0860319b4ae742a985fe0c04154805112b2080abd9c0f102215ec601e804109955ebe2f086fd0e45480615b83912402573abd6c33b07515eae914835cae330ae4b8c57a982ca5d6c4019434af4f043426457a584920d6abd1c19d05fd5626ac48a7c8d73131c42486b8af4322ec176579f896a1b62bcec15f06b55e6e9639229246d5e660ce83aa85770aec01b52a98dc24aa22eac7170ba95d36370974ca94312aca5057858dc25e12978c67125e15e5e1e79570af2b084418f57938e2e08441915723aa565c8c8fb5791aa562d22954c6ff25515e3e042978d8106180abc5c61511495e260b29787aefe5d6abc2c58b0dfa5cba942c4ad0cae0924399863d2eb64a1435686b52efd5e0e333870f0ba15e0628784c8aeff1ccc4318869114a232c30b835e89831b84260520b82ca482a942c42d25095cc6b988174aefb1b841e797152ade55c2bbdc66f072a47d2058c0b1015e02fabbcc1f90ba15ddeaa685af08420f62bbac03302e921ee32b828b079e21ea927c649249d53ae38094eaaee7020c03e8294aee303840595285a50a5d6abb7d0d5211206ac81c504184820a527d6cfad035e41027d7d043035e3eba81ecfa9207a06bc878576d82025aaabb5d3e12dd13f4e7e381a320b53e1e7e99069034e3e1a7e9c1a503463f4ab74d6e921c640ec0d78fa6add35ba482f81a71f095da684590e3035640eabb3c19d20b55d960d38f82ae6b07fcb9a57639f7e068c8294c1f80fe01f41a74bc99792307c1958c7e97930ccc5e4576187264a6e12783729b8f574494d83749b7f373c6df85dd1b8d5d7e2f48dcaaebb1b242a44b7d87262df22cfc6eb079e167cbadc4ad085a14dabacd173228e0e9486d57578fda22aa43dc6390bd255c443d867a8b3f56342cf575584820d3aba9c6eb0c7217a425683cf085a166cac68536aea3195c33d56af871e5abaabfd57f0b595d3eb93973907b10eee1dd83d8a887510c1b8569bad3601aaba6c6ff0a1e1c92b9fc5d903b616ba640d73f169d2f2e5e58c2106563202ba5c05b07f200daba4c23704294fce315862f0c664fcaba3c24305395d162f08dbc97970cec1998bcaae8712b429b574181d20a721e0c3c1097d5cfe1458a9e8b8f57642e385aeae7b18042d7573b8a5205440ae831cae735c9c043842103de16bab9bd5990c5647d2b9ac6fd0ca617842df93f10e455cceb9788acae6300bc25f572f8e6212b44514bc986762f22b96c34f05e55cae14180db05395ca6ae8929b06ed5c9e2da95d703dd5c9637d87051a394b3e2b492cea7fb159c3ad5351a6a212bc2b193fd119d5c8e122841b0c0555ce35d9572ae43053c096571f849e49aab8ed0f3214e067c7ea559b8dca5c74acd9714ae3b17a4140571b8e0e47f4914928b0c264a0a0b9c4370c9205cab8cc24d04160762b8bc6fb0e0e31322cec63f0dca1672b8ac5e92dc94a7636b82b5253a1522b89c6fb0dba203c406878d23fa52243a042818cae0a02b72c7012dc95c460238079008a01dc1a782ecae1f547c17743bf806a0efcb76570d8bd25c2e38d8114ae13556c0f857078c8e223435d8752ae0b09143015703a8f218acb73535f8bba4d7ab80c37d0e8222f491487072506184ca0656ff8ace05943ae875b0c261844357920aadfb1d04943888aadf74a1ca7056f98dda17a425956f7856e0dd2aced59d0cf55036a06928a9a7b17a469e44b3865a1c0439140f5896603d2a58c73b29614cee39d933a82e71cec0b9543d8c7650f2001c4050005147e0a1851e80d3087c034565b82aa596aa47c6fb291d54c620d9530a673051c99c537b8e764dea9bfc05b26fd5b861bd96e0a8a31b9ca2842818c760a02abbd2a52aed554e09c9552aa9f0914aa755258c1a5492666c70d19994f562ab93d4a72312b49c853e38dd64f8a45dc23311755bb633396ecadeb195495c4017827a005a734c0571cd1) (q (ReplayFast.packedGroup 6 0x2b1458897730666143c1a79194af7b143c58852e38c9219843709479195e32842b288cd0a1e1bfc456872109364b8a91bd48b1226192433086e106fa126c34d85d90e86230c45e885d246e4aa46ab548b92264e72936c4ab0dfe49b296fd7df1145244e3bc8b350a9a244a65ecb112f7a2ab2489c9130dc232f4c1d8742997b244cc1d8913306a32f433086e111921e44461885d0c92522c5624cbd8dc260ec3a1866111864b7c3708cbca5bf217442887132fd60adcae783910aaa4b7c5884cbd8cc232f42b895ce997b19243308bcf0676126c2b895cb2fd21bf465e583b87022ab2c1cc37d0dc21d0c45e97cd246e317ac1ac37d0dc21d0c45e9237163d4b7eba6832906760c845fe8bf7023e143c37f92deafd73284bde8bce9227153448957cf8a1e466a936c85d10a2143c93654918ade5dea489c913307149b6a48974c922749b44898b1ea4db60dc9368b1eaad3217442286e109921c9419f8110a9230ca4ab484daa4db1b84a484913b0721b84936891329235f3c56d49139226243c3248661070a0e44c1a857f057a219c0b3816b118e00dca1d8b2d03060f5cc18526da4da60e2a45c49b2fd549b625686e1158a49b456d8385158a60ecb3785071622522c2879490b07710cc24d82b11226243c32486610e6e1da43b1936d08f602c4c1883c512d61b142c786f50a1e5af49bd8b10b0731de459a583785620e149e45835ab9e0e142aa857f02be533ac19c73f0c862bba362c6e10d8a52eac18c49b08661172c17c41d07c160b66618c2b0e864f7ca5d582b85162a5a423c387108d4ee69dc94ceb00f608c5775583b00e3222002c7850aa200125e2cbc50dc236146048da118da1cc425685890e020a84ac186ad0a1e22ac6b296e50b1a1c442ec8da70cce17440fc96d6b05307041d65827820e02840ba5583ab0652eac12d6d929dd5e361c496aeae675b64213978cadf31b845e78cbb18565be415085890e025ccaac1c6ad11554f261c993c88d5b1c04ac140058d5a001299ec733054e1c0499e94ba800b00145778aed0a2a53a2c10c2af02360d14178581d8cce173aa74c55b2b4221bc94f94e8aea31454ad0489f85165d42356c89f0d59602e20f83e08d5b2cc43568b2491770dec19d953b2c95227e44f88ba916f21ac439489f913e1ab4bc484890a2a1e1439b86e116421bc432588b70e265dec2aa857d10e22114c05832906762aac1c582af29aa0bc425497a6916f1e1435697891642192c378851515860ccc45b980b06f26036408934e913f1ab428a84890c7a227c54a48bb963e001445d980d0a1e6074bbd8571162160763709285a50a2a5ac06c4ad0f0a1b84c10980d2ef6155493d8863108a13240868b2d0de2192cc05832906762ab41c582af05e1603654b80050dc24a160b29284917722ec562489f913e575e14595d6af13145437097970bd2608443f86af11661c82bc3c2a70e0205942569786917712b437082a70e025e22002c00511762b4abbec5150dc255fe38083332afd22ee00288bb15b1227e44f878f301922ee3568adb000b1e141c480050e265b9c2bf83910c4a18bc129825502be5cdc2aa88bb15de2bb49c8c51526776064a6748bb8aaa0adc9b3816702be0e249c885152efa1bc4a7e97532676060401b91f9077a16d445d8329301621c49cb577d8a2a1554bbe981d16495df628a84890afa21cc437887f253e5e5cbad8b20abaf195c33e53918aaa0adc9b3815f0712575c37881812ea64cec58f975b10c62c442879390aea7012402385b4a7231b849c8980b078a0ca41789726abaf2cc458f9753165900160028aef15da575c1998abcabaf2af428a86e10e0255fe3929459916a46b63c795a084bb163c12e484787265c7a002c0050d5a2c943c28389000a211c35688b706662b0a45bc4890f0a192c3788515301655fca2c8c1f10520d3c042815d2359211e3568b2515865df459046ad8a2a6072002d8250d5a142c2878b31000a2c7a12ed44b056212dca58977702d607ac9bc40058f0a192c37883890dc20974af18ac50e020014456929f2eb649ec0af85552ab65d3cb9383bd2cea2c442d7c71109fd0016bd787230bb216bc2d695d92cea2c440028b2e84bb2b14199878507120ac4b8884ad0c961bc42c787370dc21c0442393d3298a2df431587630db2575c45988ad116e1f8494f87912eb6097454b55d7af5e1c8c2ec85af0b5a55d4a1485d100e652c46b1484785625c442c786e102be059c0b581812eb6517c9108863105207ac42e834f2f5e1c8c03785d9006e16b41de944b247e1c446b146ad9662609458f87850712192c37886e1095a1ab4af18ac530161c0443187252eb622b40af88432ab6131c1e297268d5b1e141c4864b0de21ab41998ac48d5b0ac421684ad0e6218f4370980b10c65d6c0af837516fa091caeb8847109222d439286ad0e0221f432b8b5eabaf0ac41ba82550dc21324263810d078a517caeb8c1f28ca02cc0cd58259662608e562977d1659608637083cf276a5e5a8d6c4a72359607e45b8791269d60762ad95a13037489c93d5459a2f245dcb27842328b16066963886d2b41605e8bd909d034206b486c8fc5302b036404e55e38676578ac09d80b302321c4ad0580f8bb253bac06c1c10b0d2dbe2ad93a090f732bc65f8cbb2f2e21e4963927b0aaa5dec43d8b6eaaff) (ReplayFast.packedGroup 6 0x322432193b3256622f459791fd23ee4b3c1fd8b108037006c28cc54f10f50aa63378c528037006cc1f82a915b6359428c8b3504921b849d988bd24524a0c56249a98ade593228cc6e1174e14645af42a9803660fc37082a9198a36e46398519af9a4eca154c2591aca21ec39c86e11ac626a46618c2b0e5a4ecc3808333305a230c464850b0a1e146c28c87f110ba1e4465096e507560ea438884b50ada08bc0688503023e0bfc15486b70d6a0a7c2ee8bcf29ae32ea6b1cb350dc24eccbe68ac498a71c44adc4b578cc21e12303cc530ada1e1433091f48037358cc1f8d6510f61b84303801b166a4ecc46188bd10ba48a456d8cbd233a2d5a303cd631aca1dfc1ce919e803735946bf8adb05861b8459a8911121a2c4454b93b30956143c37f88c3117a181c4229229055a0aac26397a52ad20f1c0b1801a9b4b10f42a44da18ade21ea6bfc7131b4a359443d8739096a15b4a6a8da11afe2b6a6d0c785052e509c8ad85f9305646ec6d085dd1b4d35fe389887b0e7212d4a6a856d1afe2cd2a52c329079e1b84411884529824ccc0ed871f05da04342664d7f8dc24ecc46288c3117a232443f884510ba48a43c894a507562cb454b93330b1a5e940d085d9165e35fc8bd54a590fe1b845968a972b22092435b8356a33b057c90a4da59aca21ec8cf87850cc215bc3bb4d63b07e359443d86e1294a4ecc461885d1ac65b746b2887b233e1dfcbbd856d1979358e370983f10f63594a5293b311862174462887f2b065d346d293332dba467c6b1919d0efe1e14aa185f50ada35826d2c7390bb254ac6b183951ad636b425a871929aa36926b1c739233e1dfc389977b0ada14ec6b194d50b1a3582ac1c87b1aca0ca4ac196dd872a2cdaac1c2af233e1dfc389977b063e499c2b6830b2f4152966dc977b072a15b428397cf1ad121ee43d8b1f0df660fc9fed58327f92f16bb190ce90f72f1443d8389307151ae1bb86cb0eed32fe32f8cbe978b2cdca359839307e21ecc1e9703246a578c1a4891330462f14330864719e2461c1e78b2ca8d72cdcc1c86f3307e21ecc1e9703294a48d4a35815f030218dc323922103b65ffc2cf8b2cab2f0e44b37487b90f62b6a94cd29924f5560e467929f0ace49ea942c5f529dd21ee43d8b1f095a32ba6abc3cf180d32fe2fa96dd0b591f3e15682ab0f0e1f3c0f04caf82ca159ca73853299132cd454b864325e92f0e2b48d5690f72cdc56d887b307260f458f838b1786578c1a4818502ca42925e1c91307160de44548b1f30822bba43dd839307a244c37092352b061aec3798bc3195e322465d8d83197e21ecb7c4d838c820f3c21686610c8e0c542aa927b10ca21fc41a959726652f0e37986bb1b062f0a678d58507c2107434d4bc3abc60d24c1e923512261b84678917d06f62f74bc38bc29b0760f491a89130dc233c46c1983d250961060b2975b10062d5ac1fc91315dd360e25688a9246a198432383150aaa05942998d8310ca0dec43f883517ba301c999842d079e1904acbc5d92b2d601e433927a9b072d5c401853299e3244c6788bfd1b060cec1bd83cf22fa4694af383e0ab0760e4c1e923512261d4c3239807191232fc43d9582b00f60f43a98647250a244c91a980716614a1648986e111522bbc58f9285166160f63bc8004b07760ac59858399226154abdec24128c935966b28ada922715442a68912a1030ac40b7944292272c7c48997bd0df62cd48409430a957229494f94aab06b198c24d869eafd70a9c1be9701aa465c0296fc7330ffa4b7abf4c5632861224e2b18892afbf197494557d1917a47f408a57c9848e0d6abe2cadb0c2e2ab2bdec913166d185e37d872f0c2d54963ff88d12b3d185e19d82a306f65ef426086172a495ef61bd833b0ffe2044468943507560684a1c57bb870a5abab6fd6df114d5cd67ea81a721e55b5ec1d8b34a9331994966548ba36a469497cc4c520314b462109274a1032cdc2b38b1e9b63159ca184dab846a0a526c3d6b726c936163248049008660c26b2c37d166931c639b866f2599317e0b794c498a71c442b68772922715344894c0b9fca068c8404c098ade4c4a489c913000a359496892f91812361c25687312bc60d243708db11dba314c62f855118162e9c63897350e020a8435696d71b5622ac0fc86672dca1c3ca4c4c5f87264602629c55119853026af18349000a1b843968edd181218ec62f84ad0e7e230c42e974d273a2fdca758c52979f2f3ca758c2a98bf1cb4af18c5f17fa1c04150952f070231b626088c298131cb4af18c0918da0e04bdd88c31b094be648980051aca4b44a4588a91b6215446618ba707220a2c97c4db1922615446d8548b800a1b84a45863b273a1cfc461885d29a25faaa45d4d1197d4b466b28913000a522c968850715b660dc14b982b2f7a45b2a45c91316614cf61c297029b0b1b843a14d658aa2244c00286e125a2141c6b284ab0a1e36146d88f21267a31c44548ba725c70a2c14b916c9b0b143c0028d85115260e26c2c29722da60acbe88d849acb35946ab97c91ad14b4648980052739244e48985511669361e2a88d8696af5e94a1a8b569227153448952378ada4b42489c72d12261b84a458507246e4b8cbef83492bc63b748ca850f17ee5f1462957df9226522c91b92e30c92198424d93650d36090c56d98370a0e))))) (q (q (q (ReplayFast.packedGroup 6 0x4e1a6bcc5dd1af10d7e32985e106bd35e69ef938690ef50ec43b935e9a4b4fc49c344f58e6e1c4436c850924ca054427a47ed8c961bc428a86e1108a21740b4435fab6e4e1a0b4d7db270d055e0ab82a70e02607c00d984526160df419988ab0fda5fe20abc333054e1c0400d984511561fb417f811f115a1ff4459887f26160df41bd8379303e525c6bc86e11a4a1c4433087370ada12d42a6816d24da1424281805b083214b403b807d02b6055c55b8af901660bb40cd81db02be15040b48c8d06be4a4459f82470c8a18d2692c01b26160df46928b29303f607c985801ab03f35e4a4b87790c8e0de43a986bb062a155400d85152f8b6114babd3ed1169525e199835305f2006ca4b877f07366102a4bc54f00363494a4b57018aaa4e5aa4bccbd16553c8612483569af31b8438082a70e66525c00d87850a2a6114692930b115a0df4b80939d0a0e3c8445184ab1aba35e42b78be2ae03006c985837d2e01501e1be94070e855c0665e8b55292f1b8465e8701054e1ccc00d8515308a22ac69294970a9e2cac9ce85071e421e742558b0ea92f153c0028782a6170cccc0f98449a4b611445687fd253e525a65eccbd309261349854d158e2a5f1265ed7010e026124945865125624c2c08a82a70666613c65e8d331a46158c68a92850e2a0feca778d310bae176436f81f92eae5b9265ec7010ab215746938d13250a1c541fd8d250bae1b7c0fc8cbd2eaf5d5c17e584f9a52156469a57018a9e5c02c26c56100356126468885d3092612ec22801ab0935c0446787fd253e153c57f94971601610e69185111a255c06c21837d2e01611e1dc83dab0471ff494f9822aff35fe417f5843b086006c69c58438eaa1dfc1a982f90736610ac22c5150dc252eac21c2f9066661060e09181220260fe60f923ab073198c23f5833890e1a7ac16c63d15f160aea778d90a64322b4455878d23fa4c8295ec6632579608ea718538b02f35249af8b8eafff0b3c26644b38dc612cab6ec2a70e66156425696dcab5b1b7cad657f982462c6ab9bc65f2e6d5bfe288857c90c3218490896feafdb0ccc17f57e18c6609f2b80c7010dba5c02be7c559274132f62ae85591a2632f469357cd8a2a006abe2c3fb0a115c061539700af43188c314869caf2f1c5433585d08ba7197c2e946b98b120f3c35c44dd87c61372a7fd7970bd24aa4677412f829604ba9e2c32d29fd213ebd08565278a213abd1c10d05d95e86380850f0aca5202bbfc0252efd5d762b7843d2eba3022bc5c10302654bc639c843d0ad648549788275049a48ac1fa82eaa9ab197ca6a55a58dc20f3cad257798cce1c3cbbc574bae96175abc0c6e12f015e1e31d873eaeff01bc08e5763a53e12b429b86152e5d5cf61fa83c28b8f1aec2e357378c8a17d4b9b56978a5a1412b36d6972cd95cdebf685d2ae070544b6c4cbf8c8e1bc465f56f9aaba04caa6ac64529a950f632a943cadbf12d42b59231242925662b68958adbb4c2ca5588d10c1a2292ad2c5e92b4a55c29e3c6e1278d48c638a83fb2b5e58ec28448b1854e1ccc25681652dba14e430c8615246222c2b6ec2a702ca5dfaaf4c6fb25ad52ae398875711a252ac46755e3a7e21632adcc5910bf23caaacfc7172fc156463bc88aeab0722944318530a71f13249c78530a9b7059439994db2efe1ffcbc58538aad31bcc1c58752a9af5ad423f54d58bea1a72a60c7130cda1dc2a52c17b2429522632285aca8231b5c15d84410a914c86a44873ea5bf0f5c1e14443a3fa48a4acf416d82da110c2a4526d8a0657a428444d98dfe143c255885110ba1364a0892a89b4f0dfcb6f4da1a4fa533a6bfc785261935960f797392e79358e2b6977a85770ae415d4cbdb01e5b9265dd1b523761c7c8be4bcf81ba4f82489d58507c2107434f487b8c82529228cc7110db1006e65d801b0a320e2c1c497c48a331464283887b0efe2f3c4898d691b72143c2b491ee9227146448986e1306622f48fe8cbb259e2c4265dc87b166d2f3e43d855512261b845778b35166e190ca7d487b90f62f3c0b78da100360e1465d8cbd0a0e578c1a481911622143c8c890a10342438265ed21510f532ee5e7887b02de15bc9004bcf979e21ec00d854f07192f3e5e7801b0716006c1bc89130dc22b6c5778b35158a5e8c9d94c73896a2d5a16cc2d90db12f3e00d83790dc214645e78adb16222ab425586ff05464b7c4568cbc979f1464389801b10f61ce448986e107162bbc59a8b11276612ac28788c3108a217426392a9079e176459694d50a7612a436086e12642187432287850edd2d5e21e8773830a1522303c77316ae1dda28cc01b10f6061490a401b8a32181c00d887b179e5b5c15897fb02de0dc41cf887b00362f3c0b796d727a618cc644860712261b846394c89896a15b42a44bcf8c0e006c43d8bcf0efe42041a495e322f92f3e30389130dc22f3c639caef166a2b1458893b306665fe25e7c01b10f605bc3038739096a15b496585490c4618cc314862d27a60d24af198168c0f146400d96af12261b845778b35152e4ecc45e91fd0c0e2cdc37d97de8c0f1b844898aef166a4ecc461885d003621ec1c887130c0e5cdc5888cbd0aaa49b25d3c16f2429181e1c886068037146400d4b5f808e011417a401b95b6006c6b287550efe467c1cd801b1aca244c3708aef166a) (ReplayFast.packedGroup 6 0x180a5d4c38f2d5e0b841ad424b8496006a5c8c6db0d764f3426c860911861cfa5b0c8c7296922e61be874284972e4493086f50db614545d48b61049615542b785d119611ffe31d95628ba307041be944684972e441258b611752145437a87ff11722c84a1386f32a861e14bbd86bb0cce5f2c93086c10d7e1af421e8549185a141c62a956f0ba20fdc1078c610d1a495c31a4c61887a12049f0807505d5315621e869309024f8406c818506fa528a616d4ef0d2650ba45cc6f515b91ffe5b08ba90a2a2e4412592610dea1b043ff8c2d19625b7c21e8507194615242af81230a4e41fa3ffc6670d821aec0ab8c612dbe10f462a85490abe057c26c87ff118622e29cfc15f2f492d8628a926103822d825d4d39f0aaa156c6c58ba8a73f145493086f5273e07049828b20a73f07049cf55c18ada362a9cfc51524c21bd42c0886f0f1a4fec9cf527d8cd256ea5b8d75b24fa4fea1adc6c30d765e52125d26106b61bec12597df119e1e349fd86f5273e2dc21adc35b172151161d0867a899b00f402084cca73f1534578435ba4c2006c1ad93218382006c28a8b618ab64c121adcb610036145493086f30f0a198412586f50d824c84124837d29ba230c45e88c711922174914878f0f220d5c1ad86b102be4e1c2ec81c10b02161c1d68555090e0a1434f97fd16414c865b086f517522b746decc5f0ed2362e36186c1070a05bc1ba86330a912eae9ef93fa97531bd45904b61a4c2092c37a86db0d76006c28a8b6117524e7c6c58bab1b7a32c445797c518c136f600d92610dea1b6c0e0801b0a2a1604438886f10ba1e342a694bb27f6322c4578c3a9b17145431d95c117c6558c6c5856d118e35b43c78db183822f425d5cc091b192ea65b0851524c21bd436086bb04920df4a6e88bd118e2324914878f0f220d6c0af81c10b020eb42aa828b0ede4b5431485491b192d8635d939f0a2a2d84930424b8496006a5cdc64929312e4637a8b4096e336c4590498786665c4c1d5424b8496261c36d92610a2a1bf437a8b410cb215843ab942b11a2233c42e878d0e4a0e8c3a1498ba64261124c3c6f51b7a1bec3f1c5150bcb1584a26424b8a2a1bd435d824b1752261cbbd94cd18ea055c56f424b8a2a498437a86f30db61b0435d86fd2b8217944c58bab0cc25d5c30395cf288a2dc42ad855f03820df45cd8b9129ba10f490a94a5118622f4464877302be060c42e92290f220d6c7a89387075a092c3f157578a2a1b6c2aa944530b60ca4bab8724a88b0e445b8837d03825114a6e585b8aaa1b0c35d8321023e616c5cd8c5317220704291585b8aaa14545b0c1c12609262e2f285152ef6261e2aa940530b5179636d92610a2a570437e86f530ba230c46388c910ba1e3c3c893870e4a17942f38b610a2a0ccc19f9837185a0df44c3898b0382161c1d6985f81aa1f9a5b0d84516c1617637a8a9930b71bd493086db0e860df41bc86c327922b72ae0c6fd0c761784ae05859aee64a3abdfc0d9017d5796a62929f2f7d498637986f5167d1c6e37d871b2bd134fe69f8d4d0bba351269ecd3d2bc9350e6a78d530bd2350a5c5cb8b306e32626e1c5e10bb6370a2f8d2610be151360e0944cb0af49ecac68c8ca8571b9c28a86fb285561561cb966eb0a719b423d585188320ff25e8c55f17a14eb632186af0d4e4eb49d0584f90de21b494f91fd2f9e1abc3ad51ffa3fe50e2c24c0e5053959ae212966ab0633f9c0d19084b01b0cec3718722afff157438292d6a8631564a1857c385421bbc45152998ab24a62bc2c28b07595d8e2ac973f8eba2334467572f8f1a1d1221bc4371911508ea118534ad9f191c3248c90abfb1a7c35186470efd098611a81d304c2084aac4c21f2bf9543606d96cf2d6945e620f804900aa036c98c5175a2da403c26291609dc3441c88984c520093b7637187e910ba5434b9f84b2999713045f94843a6660f3cac446c5895a131a260c4c10d8a5f6c1c48ae689831dfc36282f9069213041998edd0e5a0de437097c3157113063bf86c506f20be41a48c2305420ccc380801b1dc23b74260980c8d8b1b143bf82f906920ccc8be8ab907022d52362c6c50a9e3014bbe801a8d8b0be41a498312e5e1e0c00d9845116a1e3c456929f116621fc15083332fb6210c2a786c519725e149dd8ccb250a32b2362c2f90692006cc18972f0f061c0419982a1308a22b4459887f116a1e3c42186470de214543709841095a5d8c362815f078a556cb9348439086145422286e130920f3cbff9175301645e2c24c54f2ea2363abffc3cf2ffe3232b97c01b308a22b415086e106661c0476e972f3083153c595583185f20d24c18801b05421b8419987010a2a611445685510a9e33e4b9797850b123b5476e8d071a06141c9428782b06315445f353e58e624eec25793e4b03f15949d752db8936198c96d52ed849e4bb2a6cd32d2c194a0e1be9282a5134a24aec85d0a5071ff43c694d9250556e62c795b8a9331ceca4c524f8e72493a352c5590d4932363758c8cb03b1924c1853338dd64ccab83c7792e0d4f5e21393d6aaab0144aaa44838652120aa20c6e32881590601f9640889710b422557f9827e1e6abedc157197a2c32adbc6bb062955be387981ca92f126c23d53f1865a0d248ca530b8abe048c83f4d799af250ea936c64b2ea549962ee93c72ade)) (q (ReplayFast.packedGroup 6 0x15542af8c372ef6498421e8c8716f215240af9208aa87338c12f8cf78a2a092c676d40519fd30de67681572dbe30da676d6df190d338ea18825f0de61b046718c9100365f340e094e919ee33b42b79445a4c210f4283854902f6443a676c5550abe498467654318de6097ca1884cb1a2256ec67197cd003633dc36d8c412a8615540e09445277131061c8957f188156ee26586f3286234443338ce304be1b6cbe695bb246e51e4a138ced18821554666884d115652eaaddc6f32862132c6de8d10a863132ca188afaaa1f132c672825f299e54362ad801aa86350c4574824b296752cc12f54b78d821aec2b8927ca96750ec463878f28e75d4400d543195d250c4575825f0cce092c35d84d9a876230c26c94518abe006aa18c24b04be2ba4a1883912b8230e4a26d43b11862174c25543195d2097c12595430aaa50ec463878f2861511e45f943aa88b057ca62543180365f349cb542b984e4986a7795af2e063452265c25f24c2613426554178a1e502e1e793fb28165142a0ad5fb2dc94cde99b93fa89bb047c26e4c47992e32f4623526196021584265525f8cc611ea6e7c86b288936de2f682290b3934de963941691630fd423d47e18df61f82265c25f1162006c26588b191622e7e3798b0a9163097c37d824b0db61f8631f94b68d4b1becaf494f92b59132e12f86fb0a2a513212fd79516661f8412584cb26ba22f48fe825f0e0a15743ad425f8d4a097cbca824b16661f84265935d117a47f49638561111622c469b8ca88d4b097cbca824b0fc2132c9ae88bd258e18fc36d86a52dfa34dc2658b9f0d4a1b6c12597950c7e1f84b7e935d117a47f4979825f15be36a69608c309a6f5fec127838527a65abc0af8c4d299e319a5cfcb330fc21584458d79504961f84265935d117a48a48fe870a84bf5e541258b330fc2132c9ae88bd245247f412f85610e15097ebca824b16661f849ae88bd23fa34ac379825f16661dfcbca824b0fc24d7445e91fd258e2e345ba83850d4a4b3c8dc875d116215ac3089203173d22c66958b948d4b1f842b08b3289975e5459987e104be092c45886f30db61afc35e877f1a6e36a45848b27099650c43528af70e062c6433186492d7a126c219936525b62d14127824307f6543423f4da9af2a1f84125863f2ff6362c5848a9b0aaa5becab14d37a71a5e52695c65d0ac21d7267fc63f2ac533069588ade98df34541fd942f297204a495b4ba5a406219ca7b47e184be2d4a385c75d0eb6184c6db425f9666097c3f08d2b2f2a092c385837d26ba22f491486c106fa15bc21e854902be5e94a398b8d292231323f0c25f164e1c2cbca837d04964d7445e92290fc215b490a815f2f4a51ccbdc4a438856188c31f83cf279a11242ec98328fc31c2cbca837d04964d740e088c70f1e2f4458c470b95c6097c593816f24c1132ea1d88c3108a231441a84ad079e515cb5d8575098d097ebca824b04be0594bf384cb1a6e156c2efc5330d6e5052265c165299e156c599425f9612373cbca88b10dea1afc35e966f04be33042ad857128ae323cb5e8d7704ea4db212fcdcf2f2a22c412586f507260e44a1584ad1b9e5e544588661049618fc33986f50db61b0435d85550ab6290c5d28c6f1aee56eca1d8cff1b52231446183cf16e2196c38581ff10fe20d43f08887108a166cb5d84cb098e06b42e1825f0bbe050c92f542b8ae235dca1d88bd258e50aa6e7cb092f2a511c5994db58d7636f4604495987ea0f0cc0589589b5f0204a9f40b1893610cc33186c30d8260740ca8183016211fc2b984f907ea543a6bbc49b0866198c9b6847b016225acc0e4d678ad6362a6a6c4ad079e132a43ec0ef026e52ca2f8c42d095a19041e7872f0b12615c93d93e310ca218c43f883510fa2114999844d08921964265822b0822033c0a185f0976b1afc35e96bc91632ed44588d671a9a34ac32a8d772e4a1c0c63e8d469aef092c3798d532516233c3c6943a9acf359c5da8b269acf15346bb88b10ac236d46bb88b1049636bc67f93fb118a21fc99985db1b5215a463e8d669b6b35dc3798db50ac222c26bbd795049650ec4588d771b2b195445e91fd0eb935de45886f31b9e092c31f9563117a47f49798b43176a365463e94751aed31f6334843d0dea1b0435d856b2dbe0feca1795af258252e42118208976b22c4bca97c51a9a36bcbab94310ab235dc3838703119a31f45a188cf258253845da57c59162159cbe288b12f2a092c36d8d370d4a3474a1d88bd23fa4b5c97997171a8e4b04a708b8caf8b5e5445886552e7d5b7638396dcaf2b1bcc5a857578e0a5fa2a5ac6550eb922c6599824b116218fc5a986f30d7607043c2939d181252d46958d5b2ac65c4e45f8bd0a96b2c24a23c1c127aa2c629c0c78f258522c63798d5316a61e14a238d9911624e049ce8db51afa141c0e0850d222654d48b654478de61e145a986bb181122c63798d530db61aec33792ab11521dbc6698c7f0aaa22c4386939d1af94e8e2b293a2a85749ec57b4da19b42558a9e6d333266e1d02125c6f504962cf2930c6c124af15bc6d2520986fa5e94981964898c34a0c1be880f269d092e37a824b160531561be947284974984125801b18aa558c30294dd0ac21bec28a86db28561d5c468885d24113156125801b117a47f42b094388413175c2e793ff0412) (q (ReplayFast.packedGroup 6 0x315455f48778a362bfc12f8b9f049618fc05886c10ade10f42a4815f24122a422dec5dd04110d760b2835d0d6e14ca29bd77b1849146e1138ad489bb0a2c32b959c899710f44ac428186d65742113c0b11b6a1bd437982270502353c6a18785016260dc3798b8f0cae092c31c825f0db64cf4627870105160cccace42818996089c058983706a6097c12586f30db61e1499e8281171634d456588770932351468d8571284d0a06a1d85e9118a230c435885d05025c545ac44cb844e02c412f824b0de660dc5c28d291a5a566c3c2933d1889089e57f80b1070a097c37982271a7213742658d1e89bb156c0e086ff2a261444a0d887110de214494f94810a66313c0af857e899702c437984cb2b2e313a265c0b1306e1bcc12f824b05f20ccca5b8d492bc6605a24cd43b118e1e3c2ad941c844f089c58080b1049650ec463878f2b4215c4aa34227816260dc37a86f31aee154a058c4cb01622c32104c6ff264903de32d85bc81631bcc2658b55049650ec05880f70996097c46188c710ba1e3c9548a7d041235ec6e48db32f9a4e5c2ad8c7d1b2d082612f8b710e021abc53e84dd049618fc07b86db118a21fc2cd83cd0b3a00fc461885d255222f496388450162132c37a86f30d76089c30886510cae146c3bd801b2f9a1cac1048db70a9a288424c8d5f133214da510cd930ab6480a24cc3fb29de175c11c86030932109c8f491df091e5a524ccc4cb1aea31745cc8165175232b2113c25f16e21c043578a7d01ee230c42e92a9108a2314435887f0162092c16186db0a36089cbe68208844f18fc33d867901aa1674113859b079a00fc17087991076124428a8b808a37146cbe9872a8413132c37a86f30d76014c53a8a2113320feca778669258252e4104877b27dd2e0631f867b0cf203542ce82270b360f3401f969d0f2e1ee43eb81e1099200540884b7181ee1b6c12f88c310ba5f343904a7d849629f412f44dd849618fc07b86db118a21fc2cd83cd0b3a230c42e886b110e0b8405884cb04be0b0c68580b91a0e1bf432992950e4219ec33c821f0a360354b2040b181ee092c26e82e10496137405884cb04be02e46838a7d803629c637e8d7891674ccc43f88b30a2a4e1c35793b69047073c12b40b18a9a02c226ec4cb0de62d52058c0f70996092c37986db0162367431f84dd0b36208c461943a89bb132c37980b11b3a2ed407b825f04961b6c53883c50c66192424d887a84cb0f1443d40b181622ed4319862b0de609943bf849b0c921bd435f86bd09ba1a844b594d684cb126c319862b0c921bd4379887b12d611fc132877f26c902c612f950d01ee097c12586db14e2132c3798a890c922ed4319849b17da12b407b825f04961bd436d801b2f9a606429894cf0c12059466a8255049e094c6bb95a3016129c6be6801b0c7e558c46288c310fe211442e859d270e1cac0ed86af06525e8c264487b8332117226ec19930390b8699b933281ef097c12585e9099603dc1708b811a1617746e48d510bb2505c26e40f784962e0436d825f09960b8443d8a7101720b0c07b85d929de607c69040f78bda17ac2ec84ad27f6505c46188452f6203dca778a2094e317b42ee85eb0586341c53a8a711a9603de1e784ad0c7e4fec5b888c5118621fc41a88452fea5aec53e8d4d098e03dc0678143270921ee5c0824b05c218fc12f85dd09961b6c3608b911a0e364c6a583cf1b5a5f34ab1940b118635d4422885d2d6621ec21e856b0ee52e463798b910efe097c2658d3b0dea1aec32f85d90b9e25ac872824b301e3484283851123ae166492e912e97231bd435d865f0bb2173c4b58b810172092c170863f04be1b6c1e7801b2f9a558c461884510ba5acc43d8b9123ae061428384e5032242bc8ec81a1220d2e062ec8b8117224b6a61bd4470b052e46379877e9703097c12585e9099617746e486690bb253bc6bd8d5105c215346cb856517212de667f93df30891376a778d7a85cf1bfc9fb42e18de61dfc12f84cb0de63554be6801b049617a46e985dd1b9a197c2ec86bb29de4b6c6c08d110dfe157ca09429381b609a46d540b98996097c12586f30d7650c44e38ce51a2202e414989c7099602e46778ce504be50c464981571886092c3798d110c7e54ac2ec837d25524f7cb2442939926055c621863f06fa0e7426e96488173132c4e38b7919f2339412f94311926055c621824b0de6344431f89dd13be1dfc1be9649118a230c43f885d186e02e45c0919d241102e6125863f04be1b6c36186bb2a5617642cd859d03b65c6405c979306520b8417392f90e5502e6a9585f723ee106c108865f024e04a4044974b052602e4128827c986f092c26586f3138e344431f825f2862324c1be9649118a21ac67281571886342c2f4828125822e025bcc9c7099650c464986f31a22092ca1d8165117a4b1ca8744dd99de12ac37f850f118a230c43f885110ba53fc954974d1a161764194865f0b9e137493349c784be271c00d8cdb138f338ca18824b0d82271c6428b79186e3364a1d8165117a4b1c914853325fe1adca714c378ade097c4e38c3719ae14443608b790382511261bc6c10ada49825bcc5550abe498466b49c784be338c125863f0d76199cbe594310d82145467f88c3118e21743c795430aaa156c2af81c1308a161c2438b79138e339c6378c3896f3) (ReplayFast.packedGroup 6 0x3dc12f824b003612645bc824b04be03dc00d849919fe231c3c797cd0362568426e41b1816206c41f8824b04be03dc00d84990d765f342ef86f304b2362c43b44dd8496097c07b801b093229c426e83f104b206c42de80b090ef0e5c30385df8aaa33b22ded4b718c5126624c835309ba0fc412c81b130aa02c228dc433292d12660d8851b0de602c426e8c330ae212646c58c6889331bcc05880f70362137412f801b2f9a146c35d8c330ae259bc1f8825904961bd436d855b27c61264620451b8496097c07b83f10036177c2de851a8ecf19841cb8c528bbf1c042ee8d2526bd16f612f80f72f9a006c26e83f104b206c4058824b0dea1bcc35d8571296e12646b38d053012364228dc4dd07e209640d880b10de652dc6644437866610da26ec4dd0496244c0d88ac089bb1bcc58d44cd9f9e41840d190e6886f18e42f484dc87e306c407b80b104be092c37986bb07e2133421b85df289a2d6a266c0b107e21aec26692d50aaa19840d880f704be092c955851b246e006cbe685bd16f202c435d92d50aaa4aac330923704be03dc00d97cd112e16f607b824b0de633b463494e91865146e05883f10d764aac26692d50aaa06c407b825f0de61b6c2ef851b184e006cbe685d08a371aec379825f016203dc0d883f10bbe513412544cd87e216f40d880f70162097c35d84371726315c9558157194d10de9ce80b087e3092c43b863f0b7a06c407b825f0db6006cbe68cff118a230c46388c910fe21143c787910ece133421b83f102ae25f41be81c10b0e0eac1d6833d067e617a1f8c437049621dc07b825f003633fc461885d2f9a06c405882c30db61aec28d94bb18a22d6c61383f12999146e21b824b10ee03dc12f8cff11862174be681b10162097c36d86c30d7652ec5ad8c2716fa14f4a664437849621dc07b825f003633fc461885d036202c437986bb0a3615b44ac866f299a1e14c2280b10ada092c07b825f003629c40d886c1086e50ac56f44378162092c07b825f003633fc45e92291186211453897cd0db61afc1be843713020f3c26386b713334674a034981817230f221bc437249e057cbe44959849603dc12f801b14e22564b6f8b6292b3092c489c0f7289a097a28dc8770b7a06c407b825f1226146c4ac8b5d02ae2db24acc24b296603da28dc24b01ee097c00d8cff11860b0c36d89590ab6146a4acc0b10cde1b6c07b825f00365f341258cff11862114266863f118a21fc3b388c90f22231c3c7885d106a29c4c228c651852260463185d103820df42aa858707560eb419e833f050a03546168a432639244e0589837049603dc12f801b19fe231c3c78a712f9a4e5c2aa86c10d76156c93e8b9c90ef06c407b825f0de61b6c43b8b6902ae2ddc00d97cd297622d43c789132b422e82489cdbd016121de0d880f704be1bcc3c288770b9a225c3798ace912f02c412f80f72f9a006c337824b0de61b6c35f86bb0e02055ca5d88b503821e3c44b87772b42161c65b84872dbe0c6c56f827524ca493c64848978aaa16022e6c5cd18b521dec1b80b08b7b16f412f8673036203dc05886f30d761e149ce85df972e316c95585cd82ae32aa2dec6f30ce603dc3c2825f049602c400d97cd19fe2f8c463855527d90fc62aa851a844f0144ac441b184be03dc00d80b10de61aec11381b107e217342de80b10d7619843bb855504be33dc07b45cd844e06c41f8825f01ee02c412586f30b9a29c46bf85de8b9b173405845df81621aec4d48d588b9b1bcc35d85bd935235721f8d66f016106c605883950722097c07b851504961bd437986c10d76173467f8a71117a231c3e3878f038216042c38555090e177c3369313093210f418d87850a9202d49f085bd0ee6057c0bd81b12cbe0f3c08f94a30172140c1f84767879a17ac2cd45df84be03dc28a824b19fe231c3c785810aaa02c437a86f30d7612642a945cd8162089c37986bb0b9a4e746048d5c8b9b02c41ca86f50de61aec3b485cd09322be22e6c6f301621e143b48767044e0e540e0825f01ee145412586f50db61b0422283cf116617642ee85bd305635722dec43d0a9205b40bd85bd09421a3434c93e11226121488191050b9a3eb22dec43d063611ec05f896b2cbe440a113c55b044d126624c9312844f03dc058825f04961bd437982c30db6089c2de943b0a36230a2dec3910a2a4f8c2de88770ae2177a43bd4e91955177e2ef87852739177e1ca8d768b7b53a464844999aee1e12113c49901ee097c12582c30db6089c28dc515095a211426383cd099221749f1863f2876572446688bd027e21bc44b92c72752533c29880d301e2184408887b91056124c2f4867b074e1caa113c25f01ee145405886f32cde4cec0af8226893303dc058824b0de6218c46194cf19fe057cb37822782ca531465540f796022e7c125825f0a3650ec463878f117a4b1c461885d118a221c11385bd0932568464a850b044e02c412f824b0db61b042b8966f2b5e16bc56f83e30dfa177407b96e516d60e5461245bd8ab605942ef451b84962e7c31f80b104be1b0428d85bd1a4615bc21e854912b2057c9048b868b7b02c443b851b04be2e7c4ac824b0db60df40e0935d1186232442e879107560ca41998c45072a59bc1ad8d130b7a349a4accb9f0162092c36086bb135215bc21e83950a9250ec0af88bd2452)))) (q (q (ReplayFast.packedGroup 6 0x2d0458686df1166154457d4d1b884e107a66bc6270c3e1a7435087bd107f091462d441f8486256216fc3a51dc90a4e3bf82931a423caa149c2df083e0a4c66b858f0b2209142ff8d51084e20fcb0981951a9e355241fc24518b620fa16fc41f0526348466b82df1a5113f61c0837d17ad0b7e2c785911a3609142ff8c5b05be01cc27e8d5d107f189c30f883e9a37189c30f8d430482346a6a1c62f0daa0b7c775837d09fa26f40be837489fb18bc36a84fd06ea350a6a8c58f0b2209146a84d299a5234846acc77f1e55352e2c7859116a62d046a58b489a53107c0cc829319ae091431386d50b1e187c2ca86bf2bc2316c17a96f1107f1dfc350441f8526163c2ca883f1a520d0c0f88293107e34a41a18d210b1e164420f82df1ab217fc62d84211ace2d526bacde91dca111c7734d678c5a187c22e8d431bd23b94773844715f53576b098eec9ab33bac5aa8d4386fa2b9a20fc2931a42350c3bf85910d7e107caa78f2a883f163c2c8841f2cba3caa6a1c83f052634a41a18d210b1e16446a1877f1e56354621085fe9a871dfc6a14d4b9a964d726a1c83f1a520a4c1a18d211a86316c7954d438c5a187c22e8f1b1bf23c246a18d4fa5ba38ca694c2931a4257841c68b5519fa3baa41fcd290526348431786d5107e0ddc9e983092bc2393c0ce8e649a974f7c2c64d43888e3392694c2931a4218bc36a8d29070a24c4496883f06ee0c246a195e11d05350e36386d30daa1b3435f818926fa34b606c923a9a531b543178375107f24c449696b8852734a469682931a861b5435f82f3157220fc0e08b369a87065c6484cad9c6a37fc0d18e5494c308e410a42939a5a348466b829314c23a0c34a8e8494c3352c1d18edb0d2a3b7a1b1c33b2bb90a4e694962b0d8e1b5435f8363071a0f24179817f0232064c9ba8cad05250d8e5308f4b1a1634a4b158d210c5e1b542c78591070a0d8c1bb8d4f052a4bdc04080e126ea03e42ff8d429a9f090c93b8d4286c758ac36386d506c65ae418f80751b5529861bc962b1a42335c317858f071e2ebca6496b91b0a2a1c4b78a6113ba1ba431f93cd1405352e77586951dd934b66968d0b1a9305349474d4599fa2d526a1ca3b157134ee1bb838c9a5b1dfc66b86c70c4e1b5430f86a101ce34b41918d35829a071a696c6270b1e187c2c886a10d3a109411c85fe9a53335c313858f0c3e165464388131a3513b62c8859309da0ff2693ce890b323aa2692c61f0c4e346a691d6b906ed34862c78b410b222d4c2ee8b489a371dfc34e4d13883a49d2688d6b906e9342e36386d50b221654190889d2a4d0a4e14993269a0f555c7354d05ac0a39ca67fc70927c933ee11f94ec99ef0b3474c4cef9c46131475d4ce399c62d3a676ce9f1dbe0b347194ce78b1e1644040807f0bf9335e5a787832b72164466b4ce38b223cac66bd7d70b1e1644ba28dc4999319dc7634cad8d8e1b541358269063d324675a8e731ce20e847374c878b1e1654b784c859d0658947374c7d9cf237b472f80cb027e5362632c63f027e032c3cc92e1241e1e943dc93cd014e003caaf4c63820258ba62ec66907f65b6a62acc551665316e21289589837308460a85dd1835315e312862b0d39315600d8d3a989f108c2964c4588464c6a621c01b1665310630e96cc987b006c4f44c2d8df6156437097cd1a6e57125f6d7cd0e49205e1be874485770aec40b4bb58e2212d45c24a75887a29d25d4c66d086612125d0d29f0f1a4e8435493b2973f198c02d805508664b9a333c6670e1e5f2a5cec06f00e614a25ccc6630c46118434d4b97972e1b7431d86550df60454b858dcf11a52e5e31d97d12c9103de14580f72bad2e46383934897171bf49324b8580ae016c2844b8195c22cc42af816f242a2c5a5bec57521f12dde217853896e3134426a908496db0e948cf4a7b81f229ea5b5c55b0ac2366a35cc6eb0d712da625a923096c707048874b5d8a0e41fa5adc14f176d2d660e092228ff719743fd4a7d817e4f84a4d4a758cda1212538c41707f9290e39c97e30a9128860588739096a15b438897e51911271e25694209303036c14d497d8b1218fc950935c92b316442c785fe922712bca6d47fb8ff6244c355952092274a2c35387fa9197191cab4489790ce235443488cb0e1521de122834c902708fc0f846f39fa243a40d190628bbf02c417a82f1047a51922ded06b03463f52270d2ab052d137696391fd2525024e049803689b31ce4bcf43f18ce61e0a13cc47504f10f3634a94ae879302c4023804505e5097e0588079008e011403b972c8497138428341b18af246f207bc813075902e69818f2081630b0c36d824b04be06c407b80b10036155c28784ab0dfe56840e088712772148c422885110ba058409084c70992542c39083c9079a04442ee962081630fc412f80f70362143c37f80b104961aec2a6866d0172271ca2894128173097c07b81b10a1e12ac12586db09b202e41e784c7108a21c46d8801a8173097c07b81b10a1e1bfc12586db01721774390801b116a07042af942489b3143c37f863f28161cfc46188c710ba1e3c39085dd1b6233ea1f8c6f316521aec05883f104be03dc0d8824b0cce13621f8c25f01ee06c4287824b0de6006c1f88d9119fe12662af940487e3097c07b801b04961bcc5388b2881731bcc05c8d048363) (ReplayFast.packedGroup 6 0x397c6e68e791cbe176c23581a11e09176e01e85db1d5201443e08d4b1d7608846d88e79027e381c12c825b1c1a035c6db8db10bb63aa46a58ebb044201443cf803d18f936de6a58ebb0bb63aa401e80510f8208846d88e79027e3c04703825b1c1a09646db93e1010201f499c852d1e05381e7808db70f3e1f9a6e6c19f1c1936c614987c10f4636c4b05817b1cbd352e14987d10bb63aa46a58e79190e37347494d4b9c0e38347788d4b033e390cbb68e5e9c0f090497b8ef09ba7163c2ca81f09b9b06443edd6151dc91f0678080cf01a637b40c78e788f3f0ffc3ed42938526176e6bc83071de10a4e75485db1c8604dc3e0803d00a21e7c3ca82931b9a37b406680cb1d765ef473c4dcd80863aa42ed8e43026e1f0401e80510f3e1e5408686d30daa3bc46a58ebb01a2031c73c8e0d00aa02440bb96028f3f390c1ff87db107e1e7c7834d2187fe1b1c36a86cd0b221afc781840528ce34823edc58f0b2237322edc5db0fb63aea2edc6270c5e0a146e9827d0176053c7038ea90442014401e858f0b22387c73c813f0bb5387e0a781c69c0f030406881c71cf1374e6e980c1019a031c6f695091c19374e75482211de20a4c7548051007a163c2c88dd30bb71e541ff85da9ba718bc0a18f032c760e5c9e983489b9b5974aff4db78b1e164433986770bf23c1a3edc14f2eaa0a4e3ed82929aff033c3ca489b883611ea3edc3091de11f0611082251d76373478345db9afe5974783429385f23aa402887db0f8200f436386d50d9a164435f8e43064e04dc0778125099e352c75d82211b6e3c146e98293010203042ed937f0f2a383477f825b07ca226a149c293038e38340d18e789ba704dc0778125099e1b1c36a86cd0b221afc042815d26fe3c0ca948efe8bb71b1c36a86cd0b221afc04080c101ba4dfc2ed87948527071c73c80d10f2a11ac7808475052536de26785910b26134c26b8f0330a23bfa6a5c2411a964bdc7064d4b83464e6c73c4a5b80a208943ca47f781ca1fdc17d8d351c851fde3fb8dcd1e0e1c7c52d8f028fef07e4643928f1d260ca436a86bf02a6053471482f32a4e0b345e34203840604d40a2928f1cf1080e6db82030fee088c6438d4a9af700440534d4b80a23a4cb0081cb279d080e10182f905f629ec72147f78b1e16441ff8f091a96381c7218f072bfe1e7e2038eff08ca119c78281af1c19176e780829388063bfa101cdd31cf2321c3fb82fb1c8638a474982cd03960504af8822303f201446db83331e12381c3ca878b0fa21e7c6bd820305263c1c2dd85db1dfe387c20b84191e024ce47814e1f8b22164c1fe84ed099e13e47818f050aee5aa2703c58f0b220ffc6bf8d4b1e0d35fe1ff8d7f080e37fe2768efe9ba7321c3fb82fb1a92390a3fbce29028257c411181f900a23a4c0e582cd04021f6c3cf87d10fee35ec1a08db71b9a1e2c2f58f069b9f03bc9c24dcd8b1e1644b098f089b930ffc20f95fe9b6f36dc75d8dcd1c1a03247808dc91cf2030478486992a9537366e48e791de209acc2c4dc9818a034c7788f091c1a3c046e2c26b0d320a5a6dec26b2a1136de06880cd074239e46f68db5831a3b926d8c18f1bd9352e12186950bf934961d38eba9a434dfc77f4ce3818a03447034ccb8472316a5e5c5dd0bb62d2a5a4cdb5033a067c6fe42938d2a2d2208ec293023a2b423becef51ce904763be8293023a29cc6438d210daa1afc76f8eb317960bec1798a7b1ca129ce2c88595046a085a52dc15b251d254652d8e708efb29cc3bf411d852625443be8db1073604746a58385199630823beca730bb2338c692877c9b6b38dc0d48e009a9729cc6a58b5499c7189c30f869d19c5352e08e83790656352a6d9c0450b2a164c04c80fb006d36c6313862f04f625c477c4dad82ca156ca38495192a22a7a539c11d071634845398ecd023a0a4c9fa4b4999ce5d1a539c293179525c62c885950472085a08ec11d1dc634847658971169229cc9ac8d1094e70a4c6908a731d9625c44b78d1094e71b5476585910d7e29ca5a4c293073525c602b80591b590476690858f169236c4012806f26d225c408e96069b632d2455c837b125a34445734d8b80e207c25a4cd210daa1afc17882ef190e062c6484a5b94b639b2539c2ef05e248e453d8dac92a30a4c2c8859504b2086c4a883991d4e07fc5a4495192a207fc2c88b4892a31b54317895106ea16442ca829304b2086c6908ea306565f524a8c5910b2a0a4c12c821b1b160964149859112a207fc53996b89b5b390417d8ea49b57021404383469b2f365c7854d939b2639ea690cd21052654f493a47dd8fba104c2088f148fbb1f7478f4d979e3216ec7564d939cda16ec7414d91888a0f7a6accd591e55362e1cf8ea69b030b7446d4d7f881a104c7814d7b9d26078c7544d798b221654aed4d679dfe166474a4d5d9d32131470f4d299bda37cc2628dd89a4334846944d599d6616ec7894d29852634a46aac15d069e021c2964d299aaa34a403f82411d8a356477583a524763a0a6accd291e0e3c7c0cb8e31098a2c326aacd291ab234a479582930daa163c2ca86bf03e21d3ca8f4951933629dc0ff89509aa33cac78485991d3d350e13e839e99df33bc7604d118c5e1b546884d298b220a4c122858f2a0e17fa459c4272db2020c4ac42939a420a4c2c78c5516a6)) (q (ReplayFast.packedGroup 6 0x2c02995330f4a00ec3ca87b50b1e16542c9927507be021c22280a9001e04440f88cf6983301a40058d132bda39a4af580cb00761b1c72087dd00921b4c2c8857b1da61c7c1188ded1c463c2c02995330f2a1e943da8e890a1a373493a8e1100e6021c6318c190a0a365c6b84e898c4e18b49728e4700ae318c23f4e2389da002a6f6c0690016344c065962d1bda023401d858f0b2654cc3d28e229cd301a4065803b1c82002c689858f0b260f7c4b58445030258b404680a90f4a39a4a998f0d0af63c2a734ce69046258a23cfc0a92d420234709879f1cc539e66f095ef1bcd39a6118822b1da657bc74b4e6581a2032c6f24e5fad320f7a722c05300a23aaa42cc8590015390e6218b009c83051c70fc1451dad383606996269a6718b4313847e9a6334cc2ee8d30990b2ccc00d8be898fb1da41cd4c198d8e1b542c88595042a085c13b8320982f3c7cb1a8f1098231a643c24bcb8e9e1e1205ac591182230645e585e9182d01a60348c7d001501a605a800b0b1e164c700967b1a263a0c7068e6b045600fc2c885951cfa104464296ef1cfe01a47378e1f01aa39043e996d31c6e390c11b960e9c8739b4a6982c324ed39063cf8e550f4a163c2c995f507be377c222808d2de501a673e858f0b2601a406795f51bbd01a67068e6b1a4239b40e580db190a5bbc73f879f1d0639f4208822b007e015402485950b2601a46ef8091006e03e471b813d2aaa0be417d8e7102aa5d52034ce6d00a239547418e7d082239ac115803f0b1e164c04680690f2a1e8c711d69307bd01a672a808d1cda5bbc73f813d1c6e21642229277058601a2642ce831cfa104470e8e291bbe033c6428e230282050c73891791cfd388e7068e6b1a4239b40288e83045600fc2c785930f2a1e8c7118e551b2259c2711c0db0bb639d2642ce7d1c52377c0678e1d1d0610447068e6b045600fc02a80490c4e187c642869f123e388c6318e37026e38d62c785931b22483a711c91f1bbe387472a960b0f4a1e640a18e229c53164c2c795f49c475bbc73f4e1f9ce23a0c38f8e1e9c1b3a0c7068e711a265bbc73f871f190e387e313861f190a1a7c5a54e0d8b1e1654a8e4e07848a498a60cc591183230426ffc6270b1e187c2c885f9083e1a8205ac00b1a26002c05a86270c5a13b423f4ded8b1e25ac7854dcd8b1e164c1ef844508b65a846f84db18b1e16446d84db5880a5b226d8c697272533261868d7898fb36bc93a48598b1e164c1ef47a99e56332478d44ed8b1e25aa16fc7a905be13442698e4485bf3c3426b8e48852705345db409380ae04040494203883213b2005c00b1c5216441498db1099e36d47818c7d029603e427c8eff00a610140c0818b032a397c73c8ded028e00ec065960d02561e9442c8799040615ec7808f0905be3b3caf7830d247a4d126e2c6c70da636de02b805b0a0936d66d8829309d231f26d9c5710efd25c64b88b329b63002c714830b18fb390c0058e29031631f473c4d9f80aa529a6a5c42318393496211852a98fb002c714819d0346397c3cf8e0c92e3163c2c88d9e8fef03e4b2147c18d2617e23cfc0551b650ffe2c8859314e10a4e782800b1c520a4c0058e290302068472f4293831639e2101c51d2f9a1482005c00b05263b3c11682291d76321c749400b84060a4c76781410016390c077879f02221f041ff479f85263b3c2c7859505861e7a1ffc0ef009e3c041498ecf028200f42c885930f661ee43df92e107fe57fc2018eff07fa133c09282f905f625c4754400b84063c041498ecf028200f463e800b0f721fdc6928e0d009a1e543e88d4b1d260b34088801503c1024e2ca85930086024a6a5c2931d9e050400587b9021a1b5435f8db105860bc408880f1030a397a692c00b0f72015c1498ecf0282163c2ca8d251d26011c6318e5f01e2044416181f49a4b002c3dc82031e021fdc63e82931d9e050401e82cd0222002400a931e8fef0a4c76780c101aa032406780d31d7638346f68e790fee02447548269017d002e10187c10015348611a82692549002e01e82031e0231f41498ecf02824b8400580070faa1e9c9ec80a71d2637b4643818f0332324263ec3ff081e100c6ff8f0284070a4c7678141021a00f436a86bf05be080c72f80f118fa0b0c1798111190e1ee475d8d251c1a013406392e1074e39e407381c702b605346904d258526043436a86bf18fa0bcc6438ebb1d9e163c2ca80dd074e39e40e3808303e131f61498ecf18fa39e46928db51a9638326dacf091b8a3bc26a5cc7d1cf2080c0cf8e5e98fb0a4c76780e718fa1fdc7548a731a6a342a63ec2031cbe03c41498ecf028231f408887b90f4e3aec6a587db1bd9352e75d82931d9e06346a54db18b1e16540fa4d4b87423b9263ec2931d9e163c2ca879f859a07d47494203840605ec73c420385263b3c2c88595074e3c247788ebb0d322274754820304b20a5a16fc58f0b220874118822d1e0e3aec34b84250bf90a4e6a5879f1cf20a4c75d818505bd236e04580a68f3f05ec14945db84d64f82149c79f1cf20a4c3d18e5f0bb637b43ed939b1d751f6e066960a8f3f397c2ed8ded05261e8cb0645db9cbe1e7c2ed8db501e20a4c3da811105860b3c46d8e928bb705642ed80e300860a4c3e88143026e3c0c721842324a639a4754823d1d2606343ed479f9cf2) (q (ReplayFast.packedGroup 6 0x386c71c8e3f0832120a276c4ed0a3e1e7c75882fb1db51e7e09195f28a3f002c2c78d5d098a5f347188e2b0b3235ba276ced705f63aba135c00b0b1e16441358d5d0a3e546c2768f1e84d71b5435f82f30b1e16446248c4b177a09ac51d451f80161314be68e2b18b10fa60df8093019a030c06780910182002c36a86bf1cfa391c7088ebf1e2a3484756923b1da6342c17d81c702a638b464382f3098a3a5c1668bbc837f0fa404980cf012239f40ad81be89db166463a43e9818247b41f4441980160f142cc8d2713fa0bec71c43e98126033406180911c0239bc23584670122176c6908d931d0639ec71b800b078a1b1c369858f0b223a0428484d703af35b46438d06812702446ef818b012637bc0eb8df51bb602446ef83e902f637721f4c1a908ea375a0ebc0931bde376c0488ddf00ca030436386d30aaa075c8f6850283af3764077800b078a1b1c36a86cd0b22164c35f967926fe37dc20c8d291be6134c1f440939bb6024c6ec80ef03ae13b428f81af1bad147e26b800b076602446ef806100ca0304ae983e7103a37ac3e28277024a378c17d923b1bcd13b60d58ddc83af024c0488ddf03ae375c2768df101aa37946908de30a3e37646ed800b078a1b5435f815902b6321c6f38d0b1a52378417982cd2c11147e04881bf1bbd13b66fa81d708d6375a1f4cd170a3d075e0498ddb0122377c06080c9018e37c46f281d7038e176c6fb8dd90daa1afc0ac815b28ce321c6f382f31be65a946f041d7819237c40488ddf099e13546f9815b1a4906fe06081c6812702440c58dde8123032c06280912bf2375c0498ddb08d606946fa40938196024404995f90bb637dc0628dd71a42378c2338def0b76075c02a8c63037d075e005858f0b22011c52785991bc106fe06580911bba024406580c51bae57e423581a11be902460698091012638340608dbd1de5024606280910f3e024c2ca858f2de2380c02186270c5a12140df9657008602442ca80930b1e5bc40628e030f3e06fc02b8e0f0016176c70a859900ca030436a86bf1c26075c1f48e05046a33240448e090296120c6fd43e980160ecc2cc83e9104e1f443ec81e307aa0b0c26292771bf5075e049849f110603140488e130016024c2ed8e150b2a163cb788e030b321b5435f8e09090613b20dfc0c51c1e002c04985db1c2a166436386d30b1e37f40eb84231c26141426a81bf1ac1075e0628dfd00160ecc04985db1c2a166403280c10b1e16440eb8e1328ce13541f38d6d1422209c2dd87d91c0a0f545398235098a342c04481551bf5075e0628dfd0016166404980630182163c2c887c11c0a0fa42dd882d14a21f7c98c81d71c111f0602c8a732632342a3cfc093018a024420b89f10d32385a276c1951bf502460c1809084d7002c1e28d670b76349a048c093012211ac27680c10342397413580be89db024c06084ec8bb710946d844ed817e09ac77b409381a2338c73280d31d7e024c0d2846b1d85024e71e809308d639640d08ec288b70874117822b0bb50c262c785910f81025e065809705bb2accb3841c388064b82034c40725c1002e00596ef00164b440e1845b044a13b403482dd0386116c11584ed043a0c222edc58f0b2a07c474543099af20c1c6e98e9085bb0b747508e3b033a395c0d18e05092e3a9a16eccc91d423324753821d0c5e1b542c88595113a0bdcbb68309268a0b741ba8e57072e067c1358e0488b7070c10e84ed0b1e16540f8845a892f036c2ed445ba68a35e41838ef88387002c68987dd00d2163c2c9845b1e2a3c7c06981c30f3e57d493a83df1be606040408087088a398cb3887ab105e125c3398677053a3b023cfc45b1c463c340e180690016344c78a80d31e3e1f742c785932c2238bc01e95331076397a0e1c00b0b1e25ac27683290f3e33dc22d8df300d2002c6898f1501a61f745078859088a346473181c32ce134660058d130fba116c3cf8df309da0ca467b8a0f10b211140348f1501a60604b088fa288b701a468c81c500d23464276800b1a261f747118a0f028e163c2c98d71007a1e5403587a30f6a20741ef800b1a26388c034857b1e16111422d8df10152003c009955f0a1a0f9a6b8c0691a3215ec276800b1a261f747118a0f028e0ca42c785932bea0f7c6cb8cf71be21114b5387949a33002c2c785931b22002c68987dd09da388c5078069028e0ca40058d130092163c2c9927507be01cc22d95f919ee1e5403587a3105e12447858df12ce2398405496a10002384426a8c631c8d33de01e803f007639e46ec4a0f9c8a332468c479f9c52002a276c00b0b1e164c3cf84ed141e57d46fb4c1981e21e6a507c00b0f3e13b40348d130b1e164c1ef845b1be637c46f3871f0af62cca3cfc58f0b2a08743cf8231045607c4746479f9db608b41148ec5190e3a72276cc190016344c3ee84ed1e3e3c6476d8069019600ec005858f0b2649d41ef896b0102021c2228f1100a636d441d8a0f092e19cc14e44ed8016344c3cf8069019639043ee84ed1da2014c71a479f983201a4065803b1c82002c2c7859319ee35c471783df12d6111478695330f4a1e7a6cbce2d0302398267bcc1900d239040058d130fba13b467b8d718e3e2cca67bccf71e1930660348e410016344c3ee858f2bda39a4af58c191dae33dc4b58f0c99ef08c403480cb0076) (ReplayFast.packedGroup 6 0x6c20cc07700f614b420c435b80ee01e41ad441980ee01d40228049038e0704770435b869e0ccc8ca427fa12213147fa4279924609ec47d827f04f223a40ab88f084f323ec03b807b0ef201d403c977b03ae09e46c2892706b6106213cc3952ef654ac8fb82110d2a09e220cd48311ed0d6e61e97cd0dc2230c463885d0f1e16040dc835b055e0f24194974d0e4a154c37e856d14250d6e0228043071a066a13fc27b11f601dc03a8043009201e403d827f1362055c4c6977b072a075c29697cd06b60fbc53c84c3139e106432691f708ca11bc22e44c3a8ae15bc516435b82ae263403c807b0c06294ca958a650bba471213fc8fb003609ec47d807700ea010c024807900f609fc43188c30ffe0d6c30086030b2e0fbc26c977b03ae47dca488465146612b493d853113b210acbee435b84f623ec13f88c30ffe21c403b807b0a5a14541ad85e9216a130c023912d008a408403b80790f0a0d3c3a791932e220b3447244c380863dcc0468045204203c4023912d0092475403b807500f201ec0eb85810afa04fcb3987a50f6e044493882c306a2464a1adc04700921364a95835b0c6e16c448a435b86b60d7e1f7891486b701e403d8a6d14be1bf41af84190912276213fc07700f614b447d885d08ee0d6c26185e904fe136626c81570a3f26bc1f789b489b326241f78994898714543c2807700ea01e403d83ef0c06071c0e0911088ef1bf42f0938686b71454370835b08ee17642f4952b149e0fbc5364477872a5dec03c807b04121cac19484770c02471223bc07900f654ac8fb82110c060c741f784f914350d6e03c807700ea01ec0eb83952ef61454370863b2ac6231c3c7857d091211dc104872b0652130ca9591f704220d6c301831d2ea613e432689c2898715c4509447780f201ec2ec85e92a56293c20c89ca86df0abc1e4427b88ee09ec1b744838bb216cc4f7436f890625dc03b807913f60ccc1a78393003e04ac82d81232c8e278213dc07900ee11dc241834f07263fdc13d838906de26544b68a7f09b21bbc150870100ee0114024807b0a5a310cbe698451db2404c8c18ed51156130c3ce436f84f611dc3378393049e0614a35856f08ee09ec0c28d09049e19bc1c9946b0aaa0ddc36a86c307120de42418047009209fc62194dd117a4b1c2a986490b6a31c421592030a3d09ee23b83930906093c023804906de0dcc9648ce90d861b2c0af816f0aaa09ec39e827f1886154c32485b509da368428fc97f145e2de451344ed8c7e245213fc73d0f0909ee493866f00ea008403c807b0ef20fbc14e860304fe09ec23a85cf042d13664ca896d065a29fa241c713056e5abc1c98077003e01e41c283510642591c0964477a8f6280c4cb8a8309822a0c4cb825f2fb60ac44dc44558dd64eda20cc0470092193430085b0882b2eac95443ff85461bbc321841484df1c6405882af09b1075e0eb808904de0ffc20c8561188510662aa977b087a292c2af8a1f242a153c25a977b150e1b9c20c854d13b91066bbd8a8702be190c0b7877313720a0c4b782a3082b0dfca0443ff83ae02242aa977b1406075c044856113d10fbe378926c87d30e2c141c0b1055e2d7a137c1d701121554bbd892d03ae02242b3890883af1554bbd805500b6075c915843d146e156c526426b80b2015c36b86c9064d081602c80550c6618a414141d780b601542aa922b087a02ee2b385611449019e0289077209a02ec03386490c9a49741f7904b2106247c48b81d70b3241ec22a907480cf02ec83b80670c8a09ac102907b04de10547a0420580a2413405d80670c8a49748259077082e1a24c23908320ea166448b4067809a3e3c83b820504de3d0483b83ff2106075c4e883e900cd0ffe1ff826f1e8202ec2d09075082b111c47c406784de3d0483b89d1088e019c83a43ff84de3d04028904d20ee49741f7904b2106075c52a89d10b320fa4c23907487df08e420d85c90bf909be0268f8f04de035a1f4c417082a41ec223907484df01347c78051209a09dc838426ba0ea086620a9846840b119c83d40bb809a3e3c10280bb009a3e3c10280dd20f6036c03f8051209a41dc13582190b961724841869f03ae247a135c04d1f1e081406c904501b64154028904d20e20c1c1d3905e840b01347c790771c9a392c10284770139075e0eb867720a908160268f8f00a2413483b8e4d1c9609cc13741d78ce60144826804d1f1e09a411a8980837f4f641f7927081830704a2440938aaa2f8a032c6412b15018600583c51a9d005600a8195002a060c00a80910da61b54085806100ca2d2472a4065831e0052030c0430b2a164c6cf40158122002c1e28093019a06fc1f4946707fe005475e8e6f1c7a3b0426a818b19de2bf200ac3e9037e519c1ff80910182002c1e2858f0b22176c135801505f229cc91d8e371cfe3a0c6c98e7b09aa075a00ac26b0126030c04880c1002a348491d8e00802b09ac1f485db037e519c1ff809100c2019403180c10016106491d8e7f1cda364c73d83b309aa0facaa4882d002a081220cc26b0122030491d8e3684d70fa42ed81bf28ce0ffc0488d0b14e6106413584831ce109ae6858a730bb6519c1ff8c87031609aa241c5911cfe3a0c6c9871f18f110666858a7312a24a3c6858a730bb6054ca338c8707fe09ac276800b0daa163c35f8e491c9e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd7c47088e5123a0cec14585e9229d120e1c584828b6b30f4522451f83ae0a2c470448387121d643a7851f0a9e120a28fc07b07de01e42ff807706a21cf428f89b312ae2b7c19d87c4890715441c4801f003a05d43a784c309061c4c1bc939d262616d42aa87f28eb31d3c261939d0986120c389838906f230243ac84c3284e155400f801d02ea200c3f985b49007130c1f78043009201ec327981d0866500c232845c8eb301dc03a81c700f20d444d589b30eb2255a3f9c07700f614ac03a81c707de1fcc5228a3912be288c50486df05461bfc48947f380f201dc1a887f312d2285c51782a302ca12bc1a547f38fe6200c4e181650a2242da401c249085a200c35b920a90073c8440187fb885a4bfa2dac3ef03ae251c4a2894b126624dc49f89431272162436f82a30b691fce4ae875986761682241c38909860fbc0eb802100f201ec10984830e1e5e0c30183971119120e1c4807900ee0d441bc84c307de1cf403d85ff0906191c3bc86610d3a0a1426c87fb0eb2147c4d9895712e62b7c2ee87f28eb313643ac96e112a51fee03d83ef00f217fc0eb8947129625243e2c5dd23311d669a0935689070e2403c807706a21d3c3ac84d909051d664d88b4b131a055c4fb448380f60fbc03c85ff0eb2120c8cc475983ae252c4d996eb12d1120e24187c48db70adc193461783ae092447045b58dfe4f92261c1151259120e2f485dd14c90b860589220850701140239125059e405a08ac11505c216cc47289230df65f7c468885d240a5f3447d4115822a249c49182e1071623941bc86fb2fbe233c3fe88a7071223c212fc3cf23ad045617086db022a097c1c2828284bf097c47284830986233a241cd2b121d045636d81150b6a097c31d82e10906185c47846db822a16d43fd88e88b6b1b6c37386e50b6a27ba170c1d711c1045612f875905c227ec441811485c30b8462147fba87a097a3acc6dd0dce27ea261c78d2a5d120e12f863b0caa0a0c1bc84c3133e26cc37386fb28190b8612f86550eb218ec023804911a6233c435878d0ffe26fc24493b305c219e436d84828eb3097c31d865503ae5ffc6958939127624fc24493fb118a21ac33c85d903ae158497994ef1291185e99192f484bf097c47d44c384921fea12fc91d09861b9c0eb8617126a263c37d97df11a2233c42e878d2876097a30bc82d03ae185c4a589b30cba09241be8759117a537230bc1d70c2e0a0c1bc889711c1185e30b889707020df44ab461783ae24dc30b8932912f1becbef88cf0f1a5372416c2b7112e0a0c1e483790652537445e91fd12461becbef882c912f010c024889711ee231445e887f23fa5f7c95886fb14d21c1450b981d29de4a144ea85d92666296247bd4dd0702239244bc1d7129624cc19d8381105b1bec37381d700860124c0e89390c864fec461885d0e465d342ec893f29de4acc4a444c383ae1c1c37384c31296262c62144c38dce130c44b82f911ca20b44784897a5761c1c44b8922914b07fc5c8489791a22174373832d17d9221696b8883a50e5e1a3f0d003203a15ec80f435f86be249a2dac047009219342da44c38e0e5faa1f4c6550cf50dbe2ac88972f9d0b8637293b284f319142d8425f808e01244c4898d0c8a16c4aa685d909861c8a0ebc25f12461b7413c81d7172e17642f0891b2a5650f447441d784f2097c49186dd0df601dc03a8047009201e403d891d05c20dbc48a85b12a9a17642fa88e512360ceca0a872311d222ac0eb95aa86df09e412f89230dba01dc03a807900f60dbc0eb87e086df097c31f858911f609e449186dd0df61cbc4748157066623c441688e507020a84636874085c3247447d825f12461914324891511ee505c17089030bb21774a77891a84bf248c1f4892704be23941f7891506de23dc6c2891c86df0cec37182790df65c3212fc92707de09e42d98379070e23c447d8915197a097c474832906dd21961c285b284bf09e436f86fb1106097c14f88652a49220e03c807700ea01ec0eb86df04f21bec3ad88d110cb21745f643e9924e23ec1f7827900ee01d403c807b07d2296437d854f27fa28a21f4c92311f60f3c03c807707d20d3c024807b11d20ccc29697cd23050fa647d83ef04f2153c1f489232f1a2424441807900ee01d403d81d724f6218c422886510fe12b437082790df61cbc2c483cf0c82615c9e3859b1a9a22942ec82c7110924264ae861713492216a958962910726bc30b896090b3013c9df482d8562097a3eecbaf056e4b04108871723f11f162f08a4e8f8319142da479f8c865cba3ced309277517f631d874486bb4bfc30c835c8b9f06b40d490448b973ec40d58f808b670a0cb8845a18382439a26cc4c312d20cac4c744c386660cec4a9446fa11a52b481f44198abe56d21a5c34b0a6509ee0a2901284f324b413d82790832007c00e846f0ade05d2237c9fb00ee007c00e977b02ea04ac261835b08de278428889e8898701dc03d852c88df5dec4f4897700ee007c095835b2616278220cc27b04f201dc00f801d00f6248c0ba8419025614b461e97cd0ade0d6c237807700ea25ec2af81c716c511be0ab930b1345106600f801d292205d21adc711110909e613d82790832267c4f4807700f614b4337807506b6278491b89e502ca071c0e0909486b722a44bb89fb0a220d6a20cc4191666) (ReplayFast.packedGroup 6 0x10e6004843892970024b60494980124c62175c00905d5251e0049232928b0024a58494380124de249fc00926f524ee004937c927300249ba493780124a5a49ac009256d24ce004929091830024460492d8012494a493c009248d00de00480368113002404449238cc25fca356c4b30d5a22aa28cc7370a31247e1c282ee90cb1b4c36486cf0d825be2265c4b509951f3e3758864807f00fc3e741c380a6070a48ec731138d130e0ac84c29237014c6da472d8e5a25f2113c03f044d245e00d8c46922b1564c2749138e025fb2416c631105905c604f817080ef014c03b490f8e764bb2484c56b16d1240e37094a091f71bac6a648438c82210a47bc56528ed167e320859e91e31574a16400d826e0032474c0f12c352396200967c808f10fc0234045816201123eec38f0fb9238610f969e86b715b41ad44b189622dda46fc4b72e7923762b78a7491b302c4c1048a78162517a44bc0b128952236058957c85df02c417742f581620bd2178c0b105e11bde05886f680cf013c03348838ada2ed235ec6bd0d7e1b0435d965a90cb1de46c147cf85461f3a41cc385210120b631293f29007198cb5b40f58e6203d23f9d7cd30851fa63748da68d5b1b8c35647d78dc653aa37ac6f52eed008637d970a80271b7cb8a4003827a000a006c0ef0221001e223800d0f4a02a4003801300411f16b1e92688b4f02c42d34759861a4f720e1c0d303851b4688091c9034e3f6a305c78d0ffa0a8cab2860b06ad0416193831f020a5c8230bc0090c5e348a301c7152f9517deaf493612ae117b6037805b00ae01cc35d86c12d2d17ae30e862308fd16d60a381450e4916ce037806d038d166e93d958d2665147e3ff92872ffd05c6004825302e113b66ff8085084e4a3c78743efa5b64d94121849b0cc610cc23d8d87083625620e5c73b0866126c32486630b22572c1fd949907de11fa0dfc1cb037d11e623c84730c690bce05882f289b313a4a3744c3aa22071a241c14f2c7a4964095813109f6557222fc00b1bd6111c77943ef88f25ad21eac5f726a90f26004966a80ef101c03b435f8b3213145f542f7876610041ea42d18812010406981450f290ad601d80c30f150a6e22f8684851353042b9428380a6145c286966c84a315840e08dc12969078601e803b1e71075e37f85112b59045642e87f10e020cb425982fd0bb25de2051c4892776155c963886d2dfd01ee00486d1261e4b3203cd101074e460203bc03f1e8d01d605882b505e90126be68c430a1a32a2023c251017a028a022c3872441010e0048057266900e637393c32e850086020844708124fe2004c1d7007200244a380431295002601c81d71296120c37281d70072002449a80790042084c03b893706be4a0c45696e48013120c03b81d7007224dc1be8009055e0f244a583290086251c9ae88c90f220eac0e089448087120c03b81d7007224dc1be8009008e0124aa686370c8a01d430b807b2c9100e601c807711e100e6491804311b200e2021c4830012011c02486372a9a13b201cc4830dba0df41248009058601140218039008e592490488c3117a232403d885d24521e44144828706ae0a7c35882ab055a0f2419483ab0e461c94209814725c21e5c3ca87b90fae1e8c08881e12c1a3cea03dc009117a2324914879106ae0ea414f8329079101de432800880eb147c48e401f83463cb200ec63308b9002626180090a3e0072004c0091239007603d828303ae007403a80bf001201e414d801f00ee01140238a47038e07047fc90cf1f4a490c85e81af059a40e417b90ca80f7007c0eb807500f2002414d828300ee0d4403d8b4b06761e148a8407b803e0e040eb952f11921e4403d97ad129501ee00f952f117a48a4b25934d0cda007c004828306761364a8289b2803f04544b7866d003e00740eb8075017e00244b38933051601e414d807700f6257c0e381c121ae490c3b4855b12ba0c6c2a684a6803f075c499801d00ea02fc0048967051601e414d811512de01dc00f8fbf2cde04b482981a3038e433a004c8e50012130a13cc71307224cfa004c07900ee0d44241892307021ba403c807b067609e42cb863f26ba231446188c910fe1fa442e879105a217642ff87230b3a166c39586b10dfe077c20582d3098a0fbc34a86930756050c01c8009008600e47ad8f6501a215ec46f805e8013032c63280070012029c559955e87df4d744648791008600e47b494270756554c632906100a6237427c918885a30cec13c838126ba230c42e87e90dd2075c03b8075008a010c01c801d008e012405f81c7217e0b448918f67230a40547e6872b03be01342058c6485a30cec0228043007201242f685eb05a240447b18fc9027e032c026808b265d0b462f585ed06760114023859905a240247da8f310d620a9409f804d240a5f343cd4279808e01242d9827906760e041f78a3903ae251c03b8075003e007405f81c70382436c1d58769101e5ba43fe812b2c960e444d743efa73a28e403b807b0a560fbc50645b38b6a0cec33981d700ee01d4021801d009202fc0e381c121ba439c7a78fa70d2620e486f44838506249a1f7c51123290d7e08a81d7129e17642ee978312910a0e241835f00ee01e42d9892306a2239419d828322f90d7e24184c307de1cf40eb807700ea01e403d87790b66180c14d83511246)) (q (ReplayFast.packedGroup 6 0x2fea4f7c6eb0dde30524f4c567178527969d591ea93c3166407b49dda13642c433b90ba93b315842af855b1abd27562bc857723d10bf638382fc93a340cc0d18f9e939709d42318634938f18243548530937f198c18d40f7967a03dc5a08b2d0ac2272c46a878f038227424dcc6fb301926d62b094b492330acc0f848b98a4e41ca07bc0f7165908262ab82090cee5bfa07bc0f7167a153c4da8b2081ef2cfc07b8b210382156c59e95c9160503de2a680f68a9712d428c40f795e22cfc2a580f715ba24642b786128a9703dc56e8391158e2cf438083332906230c42e89b1160503de59e81c101ee2c842ad89c681ef03dc589855f117103de0e08b3d123226e454c824913aa03dc59f86dd0e861fa445e8aaf24525e744b340f793722a644df87790a962cec07b8af093ab0df44ea48b983822cf4589941b10de1e3445c89d58a9e2cfa45cc6dd1171271e0b289af1605270ea9d9434902f5e6c40b49bf967a271c56389bf0ade4e745908b2d13862c4a4e3c8a915322cf44e38add072222bc9868b3b052e17e44ea8b38938f2cb44e38b3f0e262cf44da8c091641271e1be8b2d167a26fc2aa81c1138e21bc4e8c5810a2a2c0a4dfc9d115ba26fc59e942716721c4cbbd92d515322cec2fc829713ab1784145917093a3274456383912cc5274659e8333165a2f8c59d95930eea2c4c091855f139f42146979196939750e459e49c78f1a5374581435785460dec1ab49c38666144438689b511ee2cfc42686dd2b8926fe5638b3d02ae2c0a4dcc56d0e22533456e8b032ef62b1c0ab8b3c81ef18f424480f6936b26d42568b02936b26d42a88af0936b156c9d081c1258e21b4a0d8583162612242b88711062a2cea4d9d6b12de9228e1508731095e048c45187ef2a0126c63708bec935f5f349dc49abb0364ea233fc63d091219fa356c5e90d5920de256842d079e3234c2b89a5110215d441b8448934b0f3c9da8c8c93471c1c1be82a72e36548c45e8816933f0214a30498da4ba263491c4997847e091417949918bd61a824c6c5f52911262e94592112869258ea8b8c130dde35024a6c36505de0acc109490981de586a405c0c32c15200601d80cd25c11d5e06796708ea31bec2ac87568e930dd4aad86d5057e257a305c37f0c151c2e25a92150ad600244844651885a19549a845b581a61c9439085b5287d1836308860d2b05193eb37812c8c2b59cc223880a8c2705bc4b145f183961564a0744ff83961564c0344ed8ab2072c3ad875d10ce540a1b2c2af05dd099611d82ee84871c1c0e588670ab21cbc25685310c2218543ab97c3119d072e12181cb0ab22354a1c92f31a3a351c3ad875d2e2e19749608b8c8487156446a94748397156446a943925e6231c132875b0eba222c382865d09da12b446a85590eb61a9c3ae86110a62218c42297b10cba184c38286f911160d9412181cb296a50e444084ff0aa232fc3a4864f187e26442f8464faa564b042ec8d6f266633aa27fc559287205944c544ed932a372a1b2c8d50ab250e4a5a8b4a84cb5d8c30295628487231c1bc94dd0396057c2ac88d528724bcc400870b0eb61d7444586f90e0a0994121865115bd090e2ac943925e614bc4c784330936090c4c68baf173631ec3a792db09da4d92121c98f0c920d945d987510e9e090a1b2c98f173e192439d865d132e49543a88365127e2e52132c65d0ab252d49798b43131a193c5b941cb895a156446a88c70a5e137442084ff03960de4a6e894d131e09944cf8185033206444d18755052e4e0c3c0909a93471cec24d981d078a002cb5e8361211a42a42bd875b0d4e131a4cfc1cb0ab213fc1c4894c84871cec331843309364b6c9b28243052a020406d95d513124db423f92752d7a0d9492542658a5e263c39d8559296a4bcc127898d16861924b5e843309360994005498f8712154a4c6c55928721d6c3ae888b0e0a0e244cb494d91aa50e49798adf0eb61d7444587050ca3194432e8b74839713fc2ac88d52872072c4c647498c2619744a641cb8ab2137442084ad287252d43ad875d11161a9c37c87050c0a1974bd8898f03962dd4328cda91951193e61792c1194d072e328865d0c26156439d89970396093cb578acb0c8e31644c89255250a30fc2f8c5f118ed072e39d97cb133e193c92a8b4b09362d9c5ca82b712a2072c3a486a0933f16442ac894d17262d9419a8128929b32fc4a68b7f0be22eb24cbc65d132b35f45dc92c118fd263627f898c931f15646d0498d8ab22354a70898b8ab24bcc4458adf17625abc63c44ff8ab2235440094e50ab223543ae421984325914c0584fe92c3043419482f082d314540b44681846656c204ac095016510fe21284a682531c5c33497cb18ba0feca77820f047200243678943087e50bc242842501ba026c04e86810c9a5a2a004d4ef18ba08e410783fb0e2e19a4be5896109fe34540948151126a002424249898866575406d930108fd2606898912b0b7644624bfcf431eea13547b7497dafc25b2a4bdc5a9218525de25697b092e70334110932d0fb525beb0a82cf0faa25b63dc800c801300246224969801234424b3c00914410aee00482ba92c70024b94428180120a024b0c00918dd257e00492bc92bb002497849578012371a4a9c0092821254600497f084bb002412e494f80124a720b9c00902e5) (q (ReplayFast.packedGroup 6 0xf4c33984232cbe129c22984450a5a05440ae81352d1227c426781850fb22abc02e8d4716be346450b8bf718c6007c272822f081a00023ecc46b1ac10fae1e98185032227721e9c673179501ae029879500d61f6440e83b307a60faa5afcd6108d62d7a631d035033e318c2358f9098ff10ccc29495382da254a62acd4d1abe60c24eecc7f13ba33ac0d084e91b05001e0678006820b1b5c0824c4b9f0e40f2159d46d056509ee09f827a8b9f057c2e74b2d8c7e2cb2541c183242929ce5398d84824b04dc09248b18e26312a21dc43b1161259e09f8a8291bf10d496f451b8cc6146a30bc6d50c2d220e4418966887310ec46f425d870a09721aec55b06b902a63198438800300ec3cc87a501525a8404680011f39245e599891718a9361e03c915e9b0b18b4313848085bb033c16e4d83a3d654dc8b74d7b8c66076449a4d71a10a42e40d48fe69adf2b9cbed8ad09adb5bdc1cf489585162a4a159d57504360acc177467d912a19f26b5c91903ed359e7a28f3f03563d5a6b0cc63212a411c0d5911498c7318c0ce81a12109357e0d381a51f21357637394089a9b411c88a81af1f65351e8cc938922e135064e5809c9a4f06145b44b43819a033c8b44b3d895a0d2a59dcb4316792abe5578b3a9a4710b401c4b4396865d9482a4d1d881a101c8e64d198b96173c631d035034a42e259fcb3f2edd16f62de90f285970b2c6314d17818a032c79b4d138a865cc25a0cb412219344603f83469a0f074c1094cf799ee45c2165c2cb20160b248034cad8d7e1b54369893a96932d246564aaf81a22aba67bd1370b76458a677c2fb23012da65818b6899d731fc4ee819d16262eb433b908699c750048564cbf82a232925fbcbf7033e06747c54ca596be32947d081a3206932960cf819d1f21285e50b8ca5033e06747c14ca59f4a06a481c4bad975a426a63fd24521ad31ee139809c98f319cc3c24c77919a21ba00ec625003931d629e855298e3065452c4c6fa2b243340d2905083ab175cb7681d5247d2466178891905d924ce36a86d312652fb64a582f0825f03e409742cb98c60b3c165911a9773021c041852896f300d41094b3f97da06940ce909894e73c74699472b977229ca10bc317042d1ca659f8b788d4f1ca4353872a85cb073c0fa42c185820b940ba4c6d99fa3292632c93508fd318e88e9145059a403262ecf1913c23a5a625c39128fd22de45b867c989318ecc164c479b865d7c6dd4c19827e30625fdc02d17f530b6325972696cb2d946164c4583463f5a5bccb791fd604ec7fd4c3d80a2013c81b4b6581a22d92616cb6501aa03347aa4c15805e5dd2609c00b1d8a27847454bfd886611fa12bc25717f700c40ba4933821624ca5fbcf9b034640c25fac1a71efd2ee65dc9177074a4522539d0d114e6437a5f6d02b034241525f5d05f034240b259fc13f167d2f0e050803697730e8c1d39154863b0e5418e42b5856a1eb4a96401f833a007a5dac0d91a692ece364964c9763435c7e181a320ad2eb686b819d20ad2e5e2bc857b22d527967ed9101034641ca4eac9d513c92e4e06780c31fc12dfe01e95f684f7288c13d4a7f81a629fa5bcc141027e04dc81d4b779d923b1c36c4b759ee2236c7f04b73ac3e029c0458fdc93d301544f44a2f85ca02ca237c46f145d2da686b915b074645425b3d2512d860e5a5b2cb650196034c7ae4b659e9a033c8684b3b96763e940618f4c96bf42547d981a9208d2d0e0d181a51f812d067f081a320f92cfe0a281391fd929fe0628fe0822f29fc7bc4077822e01dc3dc4b3d9f4a40e40d790d49677032c0628f3296730a2c54a4b2da6ba1b949204a9b85162a6a581c28516052c8683090a503523f3a589d0b1221a067483e4b03a6e62bc61d283a121cd2a1e09f8a8695bb18043338088839307241004ac7805a07c2557c0c7019a3cba092c0ef02492a660d18f40950f050c09b9042950704e40a38ff094ff068c7f748e38516238a53cd117074a46ea034c05300d129d606e833694e70e8487649f784ee55d23dac277072d0b463da82d08ac7158c4fb4a6d82a214aa534c4d5142914960ad852494cb1024b46461588120ecc30a4a5f8ed21dfa52cc61f0c5a117252ac317025508865298a55045e088489c4a5594a644cc112914e94a7088c118822d2269293e89d822122a1151631a8545304d2936aa282f6949713cc4324235846a084a4a8c2b712a1291e28888f6948b12b46164a3b895a17c251cd5470b0128ce38a8504865b1564912875085fb0cb40ff82fc945f40bc84681a31f3111be237819f033a3e222e7c5cb0b9e06740d08f8e8b9728bc2e785ca945f3e4c81381af212528b67e1909b0352415a514c229045a447a003c409000d22c633685711161289e30694aa866f107425342d982b2039c1e4407b8daa01ea0f3c0b105b1079619b92ba80c700343dc87a70faa079c0f280631af5288e0a1814702923fea1e0c553097e0f040ca83bd08b9288601e925a943f16a492e41698dc205a24a6d5750472253250dd317075604e40a384da8b9f067c2e74a179f2a42240d1902a93d3036c04449d993b227a46b585651b11284e87391950af6463a506c5a92b0d282643685809407016411c808893fb1bac90f975a93f712bc2568afc8ac7158c2ac855d17e9158e5fe856317ed27de6068c050aae) (ReplayFast.packedGroup 6 0x57f4075892730713836be68d9e9c13354407b4a6d8c4e187c5364e038c4e187c701869c92b301cc03889589c0720fc3504d6f9ade2d4a6ffc64908e537f6314983888e711cc331846b01561a826f9c7370cc20fce32483f30c6936a631281d3043529b62748a6c949f36a45274dc38e2a15ca536c9d114d927764ee8dc31f4e06a481d4dc3833e06747c243219b860c82677c7990f6202da675d13f19de41ca5e3c40108163c325cacbc719d62e5487040018002141a6d6d81d08664c0423f4cfb8e320c8a392c6fb2b1e1c92034c22500d1316612d8faa988356e467680b49843476c8af421b8436084a600c625268d0f563318c410d41086e1ea821a97df08c4115912094c317245304bd38dae14125ded1b7224e27848d04a9b8826102c8d14967a94631646f9413d92ce04f2543ca9b1695042e15f810a941328245de8bee89d713ac9a54a238aea434a09eca871b5a04f47f54409881237f48f3840d239d1026207840884f709ec5118dfe978f051c67d496397de30845e98c0112c65b745e34dffa1c205040a290008813102420891d49bfb102c20991d0825316440944dfb95722ab42ac8aaa9beb1c1c99592b898b315dc2ba90ec977b0ccc5de4c4d8a0e444a5fcd1b309aa41a25dfcbbf06662fe2504c32b0676313245bc32b06763162221c6fb06760a8c22195388f3b155c244879c8e4f122445b85828a1f34dc50442e78a1e0b9ca8c87269be746bc2bd90f09be3155c5e048858df61b7444244d7a8822342268c4d109ae419a6f6c05500b603426f3c2990d35377601a83fc978337745e083331801376e3828dda8e2f1b743748bf8841f1c5cacf965907ee083a6eec33b1bb9376e3838dda9bcb60148ca4ddd98020cac6334cdb95ee32f455e445b8b16116a2e6cd7d0b9a347a126c24d19b536fe15782f2988f311c6df4ddb8df631626ebc6e70dba326a269d1a9234e134c8324dcdb03a4c0428d4115854204526e3c867118e37426e1d749064d37068da906b09a646e26ded35d01ed36ee36e95bf19a136d612782949b63114450b435986b21d7215ac04d05692e665cc98389b5b259c54390009b5700f4a2d88e89b53088c11691369ad7345c0618fb29a2702c467196f894b3002c1e28a5885ab267cab541098212344a0fbcd6b05aa07da688cdab133e34442534da7847a07ba12bc6d5190e0bd204fc09f04ad367e64d85111929347668e90fa9a33346487d4c15914e30545f64d4da15641bc0d48fd893ab367c4ea8d4c9b3f275488947db8fb642da0e7c1cf2de10eee20e83ba956742e4559916e8fb745b48da91951eea1f6c8114ab39eee40948dc91970fb723a455987da9b2f039c91d4d91855e0bc26c4d17f21f60e9c8ae4d8580f20e726c1c40d0802477221fc0e90d2e10fa6afc6250c561a7a6a6d1150aea44326a3d771005a4c5269cc5110a1a33825c3cb8721d12db65b6915e9a3b466c1d1917e9a3352348554a999eae2a6479a494f929e0bc21efc3e107be021cb1f4cfb827a052481d4ceb828a04e482e4ce7893e12849314ce3816255ea15cc2b906452e5609d9042971b2e3428a850d17292e365c685111705105e20e84170785336e106827c997f1b74a7d4c7b8c4a09f2631c6fb2ace1c8a5fdc01b16012fde28693e297eb46e423291aa97972c2c2868b1a97871dfc6524ba5894a128c0444b5f8d062d7a5c3d7590742433a5afc68d012b038c04a4a178d06285a314c6230c521a8259ec9712b71078e00583c51d3e3acc6768d5103c511fe331849b08fe4d92589c2cd15492abe313861f1bfe1a6a513c559095a289a270c78509c124b615b892d064128f60ae92e8925b05741a495112bce24b436d4a178d1a18d2501d079210e16ec82749ed97f630540808bc293bb40b47cb81a32115274621384230d3d03463318484819703440658f5e8c17182c4079222938f310c69c497b93da28f41e789c888ff02ac23f481d8ace1d123ecc05500b611f2107c20f006d1ea6256938e8eaf24d42404729838215843944745919a2e944678611260d1ca62c0878f29ed173e2ad8dad0d5617422e5d1ad118d16963a289c70e85116e397870327ce4bca1f9c4510d410f4e3249834862334dc436426d9912154a131c43310f50006000867303cf17ecb2f92fb0a5906fe25a877280f3098c136863480030f4c000406b90f6154a000c001032201ac0c28e671d0a0674728406b800201e43d481910ce6108c00580412dde189c31684cf09d2080c0cb9561088a3b1c7958e851c663c4c068845b1a3a04fc0354079830a19cc000859107e6109c6738a030b1e33ec9eb81971dbe3acc74f8e67037e38ca000c1910001007e7ed9073035242b2000c18507a606640008427183a19ccb6c9733010605740a88601062232940f38b13175a007c2448b33003601e414592af04ee2e1a00fc01f03821396599801b19b5079e33984272db2020c300815102ba5ccc60e84450c9a10cc00f845d0b4a079c67143118ce6000421396d90106180438a81512e66597cb279531255e19a4326831108d614243678c7b24a90c460008cbf2db1079e6b08e5309ce4abc138847883a3079c0e84271862209c468343eb8b9e172c4e881a517e907860b28b3c803f1ca40f0910d21ae40148738f59212a411c3ab822d009e1e9453287b7220e49c44bd400187d6)))) (q (q (ReplayFast.packedGroup 6 0x16542c98241002206540c0815525d2046401b893901b6011c14a4011800e187c35f826d0ea601dc64386d50482547c17c85910b1e584c2a7855100160f146e486c70da6165412b951125d228f4bf792eb052a04d43bc8259085237bc2b9850508ea00449378df708bd004600a800b00824d144be878b00221eb46f1952d1c0910a60c18e1e84db09b4003896900ee10a42fd8a5f1c6510a600583c50b1e164468d96131e1e10a40ca8c7109ca577c78d44298daa321c178960719090d8e795800b078a1b542c785911aa20bd47178c0e84db01dc003896906c6002c1e2862d0bf61dfc3668195030231c4214826d0a0d1b362c785952de20d8c2fd8a5f04821b1c36a86bf2a3e0bd4bf783271c2634846ab45fb8c4e163c30f85910b2a1a6c7768f2b188e25c47878efb06fa3c7444e8d5915bd0d8e2c785911a36584c7878c43138e38b464b400780ee002c1e286270c5a187c0cc887b000e1d3c1c585fb25d20d8c78796d90d36079a1b1c00b078a2ccc5ee836309c9001e03b8007032e321c0c286cd1a9e1b5417986270c3e3102366c58f0b22346cb098f0f188627ac7144007830a066403b819711c234f40038d4f040118beb168e5484030904313862f0c3e1a6cb958d74800f2384643858f0b22346cb098201000d108e6f48752810f03a4211894880ef01dc0cb818b010e03ae49d8c90810f01dc0cb8969010e187c35f8753031606542a8858f0b2217e41848927192216542c7881300160f142c885930d7e553caf080eb023200dc05e839d0efa117a075c5910b1e17e4313862d02aa0914075408780ee062c04344a5884e3072043c07700160f14313862d0c3e16540c084a51a96141c60e8c71010e109c4e88553295e32243bd8e08894b12946488077094a25a4366893b8b1e57bc70746cd832a060436a858f0b2a204c366883f19960bbc459cc6d12e51b3630f858f0b2217e431386a10947297c2518e74894b065c03bc07728d201dc36a858f0b2a1294a4381f105ea600c64844a5894a01dc3a7838b30061ef2252c0770d8e1b4c36a86cd0d7e22cc252896902f6063c5578a6d2cd224ea557c6d50b1e16442fc81f505ea2fa20fac6d50b1e16546fc81f4916701dc557861f0c4e274445984a5192205746d9852a955f1e14459c4a5192222cc25289691c461b5455748b3894a01dc2c78591084e597464844a580ee22cc2528077178e304c0c28d3a982701dc313861f02ba1e144e8852c978f3824459d4871ba5129645980778daa163c2ca8077094a27a417881f52c0e283c6098d2907420d7e005858f1dae389476d835f1d19283e2c785912d4636bc2ff49e98daa389c2618e2305e9129603b8c9100ee389c711858f1c1d128e5078eb880ef27a470a8e1d08ca2f1c0cc81911bbe08040c2874f0016010431786d50b1e297c3c2837719ae154c22284a3094a01dc69d925d044239143ca87a31bd501de6ef82011b020e341618077043a3a8404483451af134ee36a8d3a9c3b1d3c313861f0d3e1e126f5cdeb2ce2397270ac9e90e9e0c246a7ccd700d534ee179862f0daa297c69d4cd78d8e297c4d4877e88bf117c2724cadabd638724f4c6270c3e27a434e8cac93d306442c8858f19ae17e2214c00b078a1b1c36a95ef02aa090497497551bde046449c8d2125ee27a419384292d5a38544f04cad80160f146a78cad2b71389e36a858f0b2a204c70bc2f52bc138560d08e5c9a7b090436386d30daa1b3435f951525ee24ea620c69b188132b62c785911a7a32b2705cd811c11355e6368d569bf3388c1784d579ce6396c0cf8e0a955f0bd46ab45fb810a2abc2fd400780160f146a780069aeb410414b8081155d34fe7418f27034e3852656c58f0b2234fa003c00b1e3637e470b800696271b541788a5900160f147138e8f1aea2c4c76549e18016163c79389e11d352fbe52c855285a30b4411882251d450b4676d82231d61080e00583c50c5a187c22e8c870daa0bcc4b480af030631b41018e5b1ce6389c7658e8f1dd63b9c5f78cad05a138ceb198e74815f02bc0c189329c6325a46364e2f9dda38cc1678e9e9aaf31b47764be998da34a25eec00b0b1e2fa46ab8bdc85d716542c9855305d6066a716c37d1dd938ae09f81451c4938a60058e851e363a7c7198e671dbe08a4168c2d124e1382600583c50b1e382270dce851c6630647334cad995a34847224e0f982634a41d28dee9bd3090434c974092e7002c0208ee91cb6383c6f48eb71d4a102c02889729bef57b46f0c9e11bc137be005858f1c35378674c857b1d2d376660983a51a53002c2c78e8f13c23baa507c3a51dc501de0058041141e2f1c3ca87a3015a002c1e28de11a5237646f780771bed377e0488e6f019a377a709cc7503062962035c00b078a18b430f806a9c2313e40984e019c0238442bd8e129c47002c1e2861f0b2a08f4a5749c58016163c4e289e3079e28425a4c05716912f1e5e3800a9c3f2e8c5a44e179d3e087c7594e0f9ce6051c7744c6d99fa31b455b4cc99c2e387c73f4cad80a6013470748e18d8e1b3402c8d21199232b2100d6112c450046028800b00821e543cb87a30fbe080447080111d2e59cc6f0406b8e9e01aa70dce6b13c23a0a70bc149028e39c24bec051009e38ea338c67112f934c6039806d094d006e599801b1a61249e32395a881d7) (ReplayFast.packedGroup 6 0x36c2275c00709d507de00381f68627001c1894635800e3612317c0071a2511fe003847e812b001c04a462d800e285a313c00719c5187e0038b5e8c2f001c4f64079800e01e20e8c00703a1183e00396648c1b001c6a04545800e15122fdc00716cd17e600389ca8a97001c2a545e7800e1f12241c00709050a6e003829a88f3001c23c45db800e243a2e7c00717351466003851884df001c13740ab800e02aa15dc007057513d600384f48b2b001c4af4593800e25722c8c0072931028600380a08b1f001c9274505800e5af2273c007100512960038896820f001c08344a3800e5942181c00706051276003868488bf001caae444f800e49a2221c00729f91106003888c8853001ca6f409d800e027207ec00701f9108e0039272883f001c925440d800e139a1e9c0070c690f0600386d887772bd4b7a8abc86c722ac2da435f86fa205a193c0072b790c56312862b0d350c26336875685fb00bc01a844111810bae4d18cc085bf1bf419e85e70e4509fe13f908e85a3055417192e885430a2c1d7428385f2048c293904484c309847d781a7034a3e32130cfe3221d09761998abe846b22dc5df421b846a086a12bc37b088509365cc847c847f0df42e742038dae254a100c2a105f907d61308da883c702946b5411d8abe5212082c6c902090466335824c81d7102c6c140b5889e0eea057c40305050246058825c810f03fc1e0401b803652aa03bc03d14c901ae38688a280c312744c440418e761d2200dc60f0c190056375883680231bac4d2400b829a55aa003c00b0b66001a005c00700de01cc296800712b201c42ca858f002207c402d805700163714020874f0aa225ec4e28c171bde005469886991bb10056005858f1bc10046003806f00e614b400a80411822001c00d804109460042020c0071b8a256402d805900ae16447918e511ab229a4789401b800e061402a8b48802b001c02a805b1a6500464ac805b00b2015c36386d30b1e16445c28b9d05be28645058a11142a1774b188d92800f163c30f85910d7e001c0088015032e062c00d8753190e584c6f7826d13c2002c2c78e430af2317200dc0070022062c00a80411a9630442ed8061003609046734061816a2cf2020c011032a010200dd44f016a2cca00ac0110316004400d80150022001c30f86bf094a065c3a983091e2e390a00ac01103160054008801b832e03aa00ac01500820c2400d40418daa1afc36980070d8e00440c08a4317dd006e00a861f0022065c2ca858f102616442fc89690302189c36a8e030d420bbc6658d4b116500560ca8011802a006c0c780108037005436a858f0b22006c020806103ea0bd407b855113d2581c55a8ab1155a2a945c58aa680c3283c00a404180361b5402081f505ea38c469440418036010400a86d50b1e165440982f500c20c24ae68e311625018600d86d50b2a163c40982f50b2217e400a80070d8e1b4c35f8e0302f6290c08c4041831e005200dc191002b001c03b8203008201846438257002a581c2a88bdd190e07046f7401584ae321c2c78591002a28f478b801b29863212030c00700ee02bc02080611822296417540618406321c7044041800e01dc101800b078a1b1c313862d0da61b542c78c8700c20bcc3b980410e9e1dbc794811d1aa233b4603855917fd010631680070da61dcc03b8c870daa018417982030b2216541c68617113a0104136806a8083002c0208e851e563acc0f180911c5610343e88a5a80c301dc6438007015e080c36386d5030a34f4470934500c20e2c1a497ef064d018636386270eee002c3bf82011d0a3cac75980870122103402880611c35080e313862d0bb6226c20f40b59e523a142bb8f22815f01dc00386c70da61b5430f86bf0332060c52180b5015e1a6422c87530aa502be03b858f0b2a5bc40cc80af2c0e001c0c180b50daa1afc36986c714860bd41018315190a07046fd8e808407001c03b858f0b2a5bc40cc823f030602bcb0386d50d7e1b4c3638a4305ea154c64282031e2d02be36a86bf0da6001c36381831486066403b80af08b200542a940af800e01dc0cc858f0b2a5bc411f86d505ea1644bf792e9015e05745d18f17003634fa05ac58f0b2a5bc411f86d505ea0b44b0380b51dd6585c74142d18b1e1654b7886d505ea4baa11fc6d505ea163c2c88d1b2c26176c78b8e2f190901de2c7823f00ee07d470740778c5a001c3698773047e01dc3a7878507a6154a11fc58f0b2a204c11f8c910daa385a11fc0770612001c31686d30ee601aa03bc0070c4e187c03b823f05a21a740fa836285a31afc36386d30daa20fc5bb8eed07423b7a11fc23f1c161ef211fc00700ee18b436986d5107e316c4cb823f0ee6046631386c70ede3ca46768dfa80ef189c30f86a1167a3ca478d85791d09001e03b8007023209b634c8c110aa24bf208cc077190e001c2ed8e08802b187c35f8422800f001c0c7818b00ee00460bd80e51a92071c49980472ee5001e03b826d190e1b54003801105de187c35f875312d2005493b8d0b18fa38ca00ac07704da321c00380110b22163c30f86bf0ea6584c2a7855112d2002c1e28dc90b2a38cc3b4889d002a066c24b839b0ae634cc27c8d0a802b0b4436a82ef2c0e2f740c18ba3249a29ccb0386d505de33241af8cad1a0a18bc70083a31b56032473e401180ee)) (q (ReplayFast.packedGroup 6 0x426c8af81012d560c3a017c1c1060a45b401784cf09e613ec27c91630266403c01e81c3080a014c0a2803500be5f34b5441c381a603148b4846b1f8500d601784f309f600d484d81330f923b2410e81c322a2293c1188a29039a45c42d3844f07820214093968503920da4138854503a2168c0fb41c98372361a0e1c7c91d92053c2418759016244dc112966122e104ce76481c2806b0c1401784f922c613ec27984cf0f923b240cf8fc322be5aac8a88133006a403c0e1ca7b0c4e49da01ac19f1f8645b401a857b0e1100d68b68145006a1c22099d151043a293c1188a29039a085c13b831722e217149ff403581a600f4202805303865aa43dc833b2f6500be017916908d61f24096814f0d7900be3e4812d029e04cc18281c9005e00d435e916d0af6034c0a7830b201e00f403e8083028a06e405f847523ee081c10b8d86840f458c02991f704b245b42078083010a0be489b8a4f0f2e486c3ef8673040e180467b41c9a2be0c148b6840f01a61f24096814f22a20c2c807803d00fa020c09982f900ae051418b9137149e01443cb92e10fbe1ee40e486bd9f86067c35e41c9a01e05140e4802d0132426c93897b3223e0b0c0f741c9817e00dc12c81c88f930c148b681012136067c7e1846b22d215ec72146d998864cc2182c1451d92054418286d922be4544b29964309d21364b1e909b006203e418c83170c4e067c8078a4f1f8600f4235847522d2458c0e187b924e2447c5dc81ee8e9b034c384c46b22d11b66182916f03421af684d830f8372349a182d15f1a5e5db4274909b034245ba0a2cec9028e051409c813f22da454482b900f14f603e4185830f060a1af427183c08dab2e4c5ba8b9316e51b360e08e428ca715ec8c845c38af215dc8c545bf83722d042bd8c0a8a67275472144e5ab6e249a26dc6470b2111e633492af07a64a9c68343e58c8e1de4ab443bba4f6218c4229857059e23ea1acc9df140a28dc2cd8a6281c30384ad342ff9f760bec7c842f382461b62154c15f1949075e22f928083671984ae74197888a0f14b3a8449085604862428a7508f5004e0cb82f280130a2c547800915f619bc009812115da075c91b41218026002457d939d00122bec29786730241004e0098abd05162a3c0048afb15d6048c0d98aed05520bfc56983931172342217fc565095e1c3409182a702ca608c3e487ef242e0e9c17f42a98012075e57d8673024206ce0d98ad300262af457b815715d106ce1458a8f00122bec0b7856f2595004e1458a8f00122bec33782852ef622a40098ad3049e4dc45d7815f036605bc57641b3adce155439b84790c6e1d3457c8da115d1004e1458a8f00122bec1ca88a90ce6004c154812195d204160028af680270a2c547800915f6004c55281d7088212a4bbd8555072a23d447c828f051a2bac08281f904222bcc329856f15de2bb40e0835907ca048444485bf15ed048643387cb0a7206cc0da8431024233ba1acc7090b862bdc44488532a15075e1ca871303ad004e0048afb05162a3c1ca871306f6004ca1a81d782ca26a45764013a452203457b920d15dd002632a883715d6004c56981d7154a0dec151886115da12d41dd8abd09b6057c4c583590e06155400444db86f6218490a8aec87770a8c1bd865506565c6c4d98df5101a5e620ebcae9106e2bac0eb826f15da12b40098caf15a5075e00986cc833305942568567304500260048af280270a2c54787550ce60664bc68abd0776234442e867315ee227400980f683330a2c547867315f231240cc8aa50dd20e04a9788bd23fa0eec3ee92b315e50666bfd8ae90daa2bb204bcaeb09ca34e428386730a9e22340eb8ce519c2336437f8557012e06640e0910f02f642cc3368557095e1bfc0dc818b2836407c438886f01e2214494f950b09b614c41f1813708561214aac985301b20cdc8e9419989ca155c2578ce10dfe34e43b487612b4221c4437885110ba4a7c26d88f7107e14cc08f8c3524ce057c6a68d2d1a31025e2a78cd9109a337491a8471032e06440cc90b72046444c04b8f74909b5164ad641d789ca2bac69c81d70a9e33d44468d0f0aae0704a7495a12772323c438815f10a2331c08e8c3e83af1394339854f111a2bac0eb85550aae33e40028be283af2bac2728d390a0e19cc2a7888d109a075c67c8c39000a22a49718b7a83af1bfc25581c129d256844d7887102be21743f681d71876340c6638c8a909b6114455884d199922761c487832469083eacf805b041d226e6b68372912f153c2b9488d95d620de3828836907f2f649038ce0906f139469c85e48e0f1ba41c087430e0e230c45e88c90fe247f43c8950111160694911450f895a15642874817a9f24e1a409c65f0bea4a2230dc5890bd2186a392c33b0e49200e6eb8c8f275e32a23e8d3e118951f169e588f6863f1b0c18f47bd98d236640ab8cb68efb02c4b87477baee65bc4baa82ee8eaf17fc34d406b8b121bb40354749870a229a391cbab2f811bae2b38caf02ca10b435794228db31c049e2437f8ace1b6493d403982ca1b9c151837f0e8200e445e86192f551b6643388d529691b5632a85672e7d1b4e59c8b248d9b336c56944d385162a42268c4d309a22fe2239cdb50939001e003847287e7001c1f946c7800e37ca35fc0071b591a860038dfe8d0b001cc0a466b800e) (q (ReplayFast.packedGroup 6 0x57a437d881684d7507c4de8157133504ee011802904d604ea227c06f00da01c40398a410f06199c56e8a670aa2274c014807313f20f645c593bd14ad108621087d90f06016c02a87690eca2ccc5a5818d09122ff44eb418d80de01b402a8057038e0632210ca810fb2155402d80590ef22ccc542842114d609cc2e9865f0bea264c3018a5d11162864468884513fe4f042a8888c88431de454286590e062ccc02d8055173e60e44eb843d14624a644ff440786760ccc4aa43df8dba1b8450043dda55e15ca139c05b00b2197cb6d420d80aa015c2378ca514be0faa08cd76917d606940ce90a281a3034468a815130490346a7796d909721b3c95787150cd25f2c034807d02ba056c068847b08fa188c49a820d0139034625c86cf0d8253bc95787150cd25f2c38583dd2b961a4c34486970ede09cc06889350232154c3a9898f0732361a139c4a304e607d21eec6cf0d8253bc95786692f1e267c219864d090a0f4c139847886bb0a5c6408016861f34346be93bb1b310c162fa978285ff0ccc1958ab485ef45ec8bb857921b10b360028c9883ab1c3c0ea40b381c602ca024c0491b3d04869808120859315e451142bb869214448ca8df123dd09c6058894b078109668ac91570aee4332113c05500b61f645d48d30844b2e042ab8cb28027004c177421fa21e0b548f242178cc2163a0f9c56129e1078e3c78bd0839318f40e441d78ac244520e8cdc72745072632b828b0e4d070e0b2855b0e8e0d744338b60832742740d59058831b43e4622906c8313157c9694187838222ea0bfc2b1070e510a0bec22d046219ea09dc7191b6e0aea09cca87002d04a684f905b03523f1a089c7350c8e1652079d45d297e1c4422f40b983ae13bca3740ad81721d02034d2c10251018e3218d2280bf0404a2e402f80be00bc7ea8057030a329202fc02f03223f5201ad383002d00be0178fb3031e00bc7d9818b1e6e0de401a8fcf00b63f7c02c8fbb00ae3e4403780271efa25bc7dc805f00c64da40f992351fd216ec8fd85d512ca0e045374063805201cc1ee8f7d00ae3e44161800d0f7220f402c8fbb12de3ee409b802f1f66016c7ef807100ba165c2d48fe9044a16ec20388010bde005c339984880bf018c161805e80c7015c7c880591f7625bc7dc806326d1017e7ee80571f223cdc00687b30f7220943d386d500b63f7c1d9840100ae3e44037805f07cd018e7ee80571f2204dc077802f1f66016c7ef80730b2e018c26296891fc9018e5268112805f009c038802f042e01647dd802f00ae3e444b7818c805f01bc036807100e600bc68b8a7f08b228ba017c2c300ae3e440318f7d001a1ee4410803d027200d47e7805b1fbe01647dd802900d23fa40568fb921fe3f740798597005e0bda079c0271b1502b616180571f22018c7be800d0f721f5402c94d31f75018e16180571f2204e401a8fcf00b63f7c02c8fbb005201cc1718fb901e6018c79b94d3044e1f4c20087a51fba5a3c056406380ae06e403140f38372015c68b806382fa329201ac05900ae3e4417f81c3039200d40318f7c806b061c79b803b00b63f7c03781891f66078c01a8407080a3fa4b6c8fe4806b070c02c80571f763e4409d803501e60e8c7d0817f1fa9062603781891faa0e849478016830f061c0c981d11f65072601380710586072410bc1ef1f71081e1d0801683a30e8c7ea41c980ae0b341648f7d1faa06240bf8ca48387015c7c8805b1fbe13547f284cf17390636bbf8f7c80c721f4092405f899e13546928fe4806b088c17d8858805f13147f2815d2db1005e0e1802f21ae005c0318a2d01b2054c0e34017805e435c03181c3145a415c84d915f1a5a45440d5916f201e00d47b0818d08ea035c8ad916304ee242489b87b305f61efc00b966922d900d601790d70322403c01790d700c6070c51690571a5a45448ad89090f661ee43df805f005e435c03190570386426c0d5916f145a59a48b680170069017e01790d700c6070c51690572136457c6969151035645bc17c82fb226e09dc235957522d22d0c88f805f0649070e017817b21ad037e06f91ec828b5db45b44133883629842e48ddc81331ebc413406381322ed469a8fc301be3d8403187a51015018e0c5900f22be5a8ca8a915102821edc031819122b502660bd909a80c75ecc47482cf22a2587488f402f837200bc5d6818103863d840dc802f175a2ec40999057034a45bc235916900be1d340278145201e018c3cc92e10f4a1ee400682c30a7a06148ad82cf223e483cb0f844522c211c41ef4063805e415c80780ef0382070c7b0809903722ec40d2916f175a11ac8b4805f0e9a457c0a28185040e45c40e8955f0f720724222844722c2085c103917122b608747b0911f059e087c03191370b2e0c1c13b8b792b0107461039171201e03bc7b081d102221ee40e48445088e085c8b0911f08420f842cb8062842f11142238e2122c1081e1158225040e447a0e8d15b201e0b3c88f81d122e20894103d137060e27da0e8d15b201e0b3c88f82c32cfe28348ba41c9905612420e1c02f0372060c5d64099a2a206e40178bad176204cc82b81a522de11ac8b4805f01321d3402a804f028a060429e8185201e30548ad89090f720c94970911f2bb2293a099c03d0076403c0be8f6080bf100c01ac47522c500be017916f0342) (ReplayFast.packedGroup 6 0x4a7c58085510a9e272493d8a248177009403780032ad6015402b83eb0006016401184870aaa4bcc9c088d480b301640178a3f004615442a789f5139a13fc515405980b6016433496da80974ca4452402f804a008c3aa805500ae16cc5e14025804a14f4012815f00de01b4038807305821554011875500b20f740178a25147e1c0c43a9423149210b42a889c8805f008c3aa800300b20f742aa848704a207cc0e083350cb2160c5cf8a2b122a2732012c15f005e015c0118003090e016c05d850100961c142b480250eb623549c08a248177008c05d850b0046000c2438e430afa21b48fe84dd287228c2025c0230006121c503856709ba21b49618a0a805f000c2a685411bda34c2012c7051125008e498804b005e03ac037806d00b60094011805500ae089c46e876902ea071c23740eb80de01b40e3877900b60094011805511ba05d4106404b805e000c013807101ea012c158838501d61a34349877d295e000c01490f681d7012c02d80250052015411388dd0ec215c425f84a4809703d4038806f068e01b40e388ed00aa015c09d402f9262199c001805b00aa4e7446e802f0936012c2a98b9d0c8e55a49b480eb1c86285450889e315d62e2c50c40eb80e6199c03885ff00520f6c721855f01d628ac4e689f517ee2942075c05b00b2450c8a0818d130214442cc8da28097000c017849b00b6015446e8645021a154a017c05b00aa23749ce8667000601bc036807100e6129c4f88227088a15442298555173a390c56e804b01d600bc53340eb973a000c0368073094e111402d80590096450c7219493005f18ec02a802f00b6016402b80eb142a278c5038a0303523682075c055005e000c243805b00ae25fc01d80c32d421e940758a2b13ea31dc90e40eb80b6016402b91411406450c0c680eb0bc65b4a025cb9d00b601645248a6f143a280428691428007012c001892100aa01b402d805900e20a7400b867111c5063602d805900ae478c8a184d5140503d6389839101e9000e001805500b6155423e4003831a012c037805b00aa015c039824d0fb2198c5cf98390bb22644215843d03ca07ec3338571251e14ac00193e90b7e0d52001c06f00e614ac02a802f00b6015c5758a19140e282c50a86dd174207048f88b41115a411c88480c92dca0b7c00141fb973e01bc02a8057150a277c51b86dd251e4ecc45e92c7055214d20f2c05500b660e421e8663132209343ec85eb0bb22e7c038807303ca04341ac86670bfd0796037805b00ae01cc544857114924a3c29593eb143906360258b9f00aa016c12685d9307210f40c681e5150227fc518945713ad0796a1c86fb07be2344467885d253e1c840f297cd13824a344f341e593b628d493d8a00831b015402d9839087a09345cf86630bd61d54037805900e201ccab4810d0bfe09cc95785d71bb60d340f285290d761d4c1c481911c8609ac509832b12c50436ab4802700521bc42a8974e8097043439e804b0efd03d615b936680971f64025806f00da071c02a876900ae14f4237404b821a1cf43c287d90ed2199c2aa806f00da016c02c804b00aa015c0398571173e60e429581c7085618cc102832d1432281c5758a0b1282285436e81c1275a515c2c5818d08de40fc86394c721f6122c07a81fb2ca90cb6037806d038e0cb41aacb3313924ec4512432d80de0094011805500ae01c42378175030a5664a64834f065a144468e432d80e201bc1a7805500ae264c09dc2ff300104363ec8421021a1dfc524806f00da01cc3b481c7038215c42958a1d0a2243ea086c7d9089e1de4086813b112d09ae0f297db137a26844d39433133907964cd8979130650cc4ba413b8ef201bc039852d0e6a155402a805700e217b409d81e5069e09ac16d82f103160604237426b871609ac47f41e580b6015c3658bd2821b1f6422787790aaa01bc02c805700e204340f2835105b60adc67d889685b701cc02d8059005209ac502895b14121bec3ad88d110ba60342ec85510ba60f644fa93bd0b1a27ca135c26b0df61d6c468885d080e26c2135c4c1133507961c48e430c8e15540378059004e00a403880730162154415883d90a9e09ac1a7877d05e206049e99709295e093cb9b85d903ca507c49841e5940a27d44bc81e5127909ae0588e430aaa01b402d838f0ae610a441684a927a6057c1358a050be2279a135c515272228dc37d85e4821b1f642278e430ef2191c39a855500b60094014805500e61d3c23880b10aa20f642a7826b097e60e421582db065a0e64157830305e20434014807307b2009c03894af0bb223fc28a86e10f52507c51b432d80b60164013805500e20f3433842db8e6a0e6c058830306c909ae323854f0aa202c4721806f00e614b439a8555005201c423c810d04d61bd416d8329069e0c0c13984a9065a145437084c9108221248fe88b5287258642c68a76865b28144f989c113ea26844f386df085a0dbc32c845b06aa0cb216dc05b00ae55cc5e9801284d700a403983d900b20094013805700e2554416d8cfb295e176413588fe88f3153c2a8806f00da016c02c802300aa01c403981c7073a0b043389771033511c6227806f00e614b43bc805b00b2015c0388351073611c467d871917a511c62278779112e1f62227c7d90aa21e0c227805b00aa23743b4800516022704244818c88bf))))) (q (q (q (ReplayFast.packedGroup 6 0x14c429a80a50872326c61284a902be011c10c833300060b5468890e28733156c08fc779023d086661281c10666442cc1f918c823f32d40028afe809315c4112802d009202f42aa8e430ade047c6558cb70a220f7a08fc779194e32cc2889398817b2d2c3bc8cd2809315bc0248e43196a15c41cc8ca8809315bc3398225000a390c57f80a30ae23252016c02d17f62ccc016cae32906231c3c788bd258e230c3f880490e7a101cbbd821907b207042c1811f090e00b401580bc87b3520c461885d0ab630a4113d84515fd047ebbd871103821cdc2c18581090e142cbe6843b023e4e8457f411f89521adc2818003023e0f7448984208433070402483d90e7a101c0b9c2250e6e48540c2844515061c443038173294a191434684cb04320aec63690ea817b02f411344078ae201260248ad687b31cf43c28224857712d40b680028093390c2678dd700924ecc46188bd118e214442e92c70f1e4eec1ec811d05765c04bbd42bb85762f421eccc9b15fe52ec2b7853685770704615422595c60f64203822511520aec6198333099e330cb5191f30a2251948ca42bb9866048c66184cf0a220704889946f208d089657184071152153c1128555099e141c721851105760d246f2442186762eea15dce432ad2232c32582bb014612242108afe857732cc21a8aca844b2b8c20384cf1152141c721851117c60aec8f788cb044910d62168565095e133c2988e4300921f121ecc3d9080e1cf421a88a91862133c2b7975d0a4e062459943d99c860f642034435886a32d42038cd30aca133c2228802886b101c4548435088630cc4278c9c888710d420386dd303d10d620388a9185232dc3918afe880f4e7420344218a2a26ac6148cb319621c04ad24407880e22a46558ca9184e328464a85070a2a10841c593f11799108691a8ca32f12329c493854f0d761f3c64f4407880e4e746544407a73a1b744548c271942520c461885d308a367ca5d43dfb0324eea1eec34921c60644636917a87b7070490294630b090f66a4188c70f1e14442af9396879b144439443c9a8b2481a1dfd7130ffd0e660e0879c86cb0c1c1b2438fa99e14d42168ae886df2cecb7483a118950d863c98534845708ac60c43598912156c96192270ff50d5624f805883af10e401b408b8382075a007c383100a201c3db87a7014e003c04581111ef50d369cd8d972bf9022615b84430646073404440bb8176443a1a3c24500850cd62b984f9307101be03790e121be15d4871432d8e5636242bd8b86862331ac2608d9a86131beca1c94f913610c1638c862685fb14346ad42e1acde551a16dc4d304d50b662a88ae884e709cc56a42c9a5d6130c86942c181ba1832154c779115109c636e8270853b1de49ce4281839613b443388cf0ffa32bc35b949484e72afc65e8b0884e30ccc630426b852e005a068c3fb01a1032e06590d5019a3d5a128c62b0c4a037404e4003800609c2089c0030225093600182fc8487000c4a7422780060c2210dc00305b108360018c64840b000c67342038006185a0fdc003040507d60018d7a83e7000c5f641eb8006184a020c003008105c6001817080f7000c03d41e580060f220d8c0031c0d0636001828082eb000c2ca41738006164a09dc00312ad043600189508123000c04840a9800602a2083c003128d03f6001894481eb000c4a140eb800624fa044c003126d01ce001893480b7000c4604037800600da02cc0030111015e02b805b0ed2532424d805880b7192433087370366016ca668073183e02749b640bb874a02865cb916480e7016ca66807301424db406b8dcc8143016ca6686610eee12940d98737077e141400182b1016209541298361006e03f417840738006016c15880b10e6e24fc2824071972e459a037c5c30ca64632036c06d238615ec8df406d8aee06c202dc0570ec6532402b849b0ec60166001825304aa317ca6283850302059c60a818305c200dc00e823d07ae07c202bc38500060ac49e4936500ae4d0c33087110162251439b97732b26107ca3c80592eaa175c4a6956e80af000c15893c90cc251e432480572ab60dd410d97730ef618ccbaa830505de08ec14a8ba52baa5a0c34d40578006015c15880b10c92198439b836b02e60f4c21a80590e1e48fc08384be80b31cdc330864906d60f4c21a80a105624f24a3c80030c925dccbaa82f105de03ec11d8037052a2e940f580810ead015e33094790eea192439b843308fe173c1c287370a0a094c0fa92db08364d9432480570e1e1dac35f81830ebd015e15880b10e6e4dfc182877a80ab4eec244885e805f435416490d0805319841e940278caa19f2012c3110af9008e8f78b7123c1000e02a802f004615442a78059000632f44ff800306a6008c02a8755122e008c02a802f0aa2153c02c8003197a2bdc27f8a308007008c02a802f0aa2153c0018d31004a1d540138b011342279c2ac89ff02fe0b6a013c023005e15442a78027135a267427f89a6804f00bc00185511a62191c014807307b20154036802700e20e2402b956905621df492494ae80af008c01780030aa234c403780730a5a390c02a854f00b21d5402d805705fe02ec16d8a450aaa15742808a0681772ad41218a3080b326144bc897509fe260a02ac05900de000cab5802f004a008c02a805701760fac2aa92f3119e) (ReplayFast.packedGroup 6 0x51c9bb8b6908d607247ea844508a65a848d2948b0f4a207c05341c9a2fa406401e91b5087e03a48dd8cbb04621e5ca3e881b291660bc19b85970ce617ca0cbc4e921e6390c9bb846b1faa060c0cf90a68087390c77784830162065c0a780f9203213a48da84f92356101402990f3018a4ddc07181e508b2060c8dd90a701e2010c00b822f233e5fe4b5584572915010e0a780e303ca46ec80c80431a8e522c1159128832f03e40cd976d233d03e60a580f909e63bbc0958195860a49da0bfc14b01f23bbc1118231045244f48dd91290b4e179a0bec40f08ca46c20b9c4050aee2fd208fc46b035646e208bc2f905f627dc89e410fa2fa088c118913d143e46ea085c05300ba11d48d540d3a032076c8be935b064a25b2062c0d3018a46c42358fd481ff05ec8534033839a03fc019917d24de467a07fc5a704763bbc07c80fb01fe55dc1348267003d00ce194802b006607ccaec40bd828600f42078d7e815b0b7487a40a7876610041e84043848210740748042811f045c7fe407b86260e5a031d3c90c9201ea025c4a50c4e0e6a01fd455112100e69ae88bd24525e94461885d118a21fc372863f015a092432d85dd05be1cb4596859d011e0ed401f4015802a15442978597002a018c053849b0cc62c34025855b181a36e4662863f0071012e6a284ad017a0594a678867118e012c151834a817b3514324859713de111466a8cc517ae26dc4dd863f0e82070446288c9260a30dc43f87910a2e144c1d68673050a035434f931d0bb2077c2ce40a78866192439d85911aee15cc05394cb08fd029e39d850504aa094c07a896b07ea13e4c0e8037032a060c08540918936198c3248de726c9018e03180658f060d72031c0630aa20052031c06315ce2ae45868b4f095a1cc4a3d858900ca37543568c8280cb16243ff88c315a21f5c5a94063961a0054031855116a9018e1a984fd0b2e27bc31f97c6808f10bc2188786802b2bec00a8ae7008e5ea4586401595f62c34032804700c6005405383ba80c71624bad859f13fa218c422809111f5005602380650c82018c00a8b3680c70f3c2568641085a1bb42c48063089a20cc42288fb098e0246163891d0e3a2d4a031c92b125e018c5aa8389079e19042168091089220c4963927b014f156c59b4091811a077c0ee815f079e12b4320842d0dda16243988411019e029c3d288190f320ce408780911082212c96387eb24f60b4c14f82a506ea1e2412383b70aca4a8c2dc83ec80c70f3c320842d0dda0e043a08063118a230c43f8835108a323422696bb0122077c0468411019e4cba032cafb161a166c2b28047017a2c3425684552f9a12b442184550dda10b403280cf0912103c9998879258e5d6c44088490122023429088570f46029a05ecb0d15f6011c999884310f24b1cbad84ad0b36115421686ed00ca15d420780cf2c161eac4178494812312b41e788fb0286131a025d43b1845011e5f9804717ce12b42cb852f27c611542b185d929de306a023cbf32f9a2ad2020c041008e012c1c380b1124e2c32025cb0115fe012c035c8670395012e57f8041070e011c0588927160201ac2b38551071e057c9e9817f021a27ea024d1530ed24562023c047160d01060238b0700922c341c4804b2d5e5c5c57f84db049e191c5808559085601040af942280972a440248b0d15fe2c042ac804b0396219c0488aa7017a1bc42a88ae927424eec254842915f902f6584865d06761c94631954701ee17642ee94ef16090246354806b8aa25f3c574404b80922bfc5538a9116122afc3718b0114122c342ac948f2a8e01ac38a8b0d29c2012c582406b80d61974586406b961a1b8ca708c6311a217643f8820117225fdc5824049808e2bfc1c48b070ef25644b718aa7157e03dc035939d15f9011e57f8047023e01244238b0105b2024432580f6812311142ad81c103921e745c48b830e220242024c389017a134c3398297023e011c0248b0115fe03dc2a88ae9091205cc18083491412156c8a641738c961bc414b87690eca0af4b9c8c2d2e9e50a41dc832703aa0d245048d65229201fc19b40bd823e2c0457f839307124a6c964815f0aaa1544574842d09120d82024c0bd0091047e0238673113a03da023c047160102f61c48ce8809319cc16d4047808e2c3416c8aff161217a436f86390e62122421680a315fa591c2698a910cfe195c44c861b10ba091cb728abf07125b9a023caff0092011a052c4330bb5012632a8b090ea217a4469886b2af20b62023caff16121b7c16c85670ca217a431c86552bd21a942fb871b11a6102c0a4886b0a3a19e40be885b091a23f4b1b402d84aa05ac1b94003805a0124bbd800318660294655870d008e390c09181c10a463272052c003044a31e4001802d1c8601240e08445199e05cc2a9404780060124721802d0abe32ac2ad8cb70382011c0b98b80808f000c63c82248007390c0018047014a157c65440a59c86089400180470a9e60f42af8c94808f000c112877900925dec721802d008e02f46178ca70e02048c0e085231931011e2228e43009208943bc80030912141c0238e0d0382087a023cca90382087c2868c9a800708943bc802d0a9e000c16680bc8007089472180490ef2111433787110e6e153c08f977b07320704216863d09124b0c439886f106a4a7c225819724f6)) (q (ReplayFast.packedGroup 6 0x22607d80f501de064c158808906ea02149c5811124d60e7c49182b1016202d44c6827d02ee0d5207ac2b101120dd4042873b060a040c1aa81e901e9040e39d830505620dd4935836503b203d60b580f481df1cec044849d05620dd493580850326248c1cf938b07a604440a2817d01de1df207dc73b01120ac41ba808501d718b43bf849f00b205f407581f503d2044a044c0b1021a093c1cf825504a652740b38037010a02c4086938b056203d4319862503261cec20b80b101f6107c1e184a100b20224081882905dd03ee1fa850081d703ec03a823d05e1023e15880e902ee36d2044c05903da040c21c4085856202c404280eb0e2a0954129810d049e023c03e8083011252740ca951f2082315cb41816703ad0226042824f016204341cf4085811e01f404282b101621cec9358375026a052c0bf839f02921c641b280890d021274a6a925c82ff0ac4042807d029605fc09a839f24d5052e158837524d65db40a588a6826b0ac4047808303261cecb57877d01de046c33282f1029e044413e849d05361184280411188d6119c28040efad5e49ac13381cd247253540f8408f856206540aa82f5029e056403e808502921a3434986990d0604d4161873b06a6126ca77877f24721cf430f819b032e093c1b580d1178a044404786f301de0e9481f4111811e1bcc08887bb10120e0a0cbc73b24d6128c6a141758e7605d412a8036832b046c45341938562352c178815d189d05fe0a48cfa82fb08dc11982ee82ef0904132417384764bda0a4c343068a016201ec04f007a373a018c14f0061051e27f8362828b187463d41418cc60fca098c19322f504b617682f5055e5a02092c64908b900a639b802880db01b487d8b7d21f90486181839e80c71984031411f8a220f2207ec71901f9045e36e88d1119e21743c694830b6900d614b8034821f0c2c5db819a82170e34636802a80b714ec02d4103893660ba07fd585305e1a8a07cc0b10606364203cc68f00f10276331809c81e71ce415d40ed912a2c5a04bc551012d031637f80c481bf09bc41c40d38e6e03ca068c63104a1033ea7792af04720fec0688501062e19a4242827704261c549a9807d2c71031637082e681871cc451340a798ea066a02fc05f014d02b68c091c70e3e472a053c371057e517204cc6bb063d023609581310972040c28c407788da0b02029c77f0c0e1c44096403383a62982015c02b20d6014c03b90f3018a00ca03bc053005641ac03b8fd5018606a40768f6a80ef05ec015906b214e06ac8dc818f00a63dac067810a80a7014c7ea802b20d6034c2de40539c8601dc8da808d237215d48d88099080a014a04cc077236a390c04691b90aea46c406e857721e600ac6e0906b01be406409b803d009e0264a45845321ee029cb3a83b10f165a1c8d5409980ee46d4721808d237215d48d884630aee43cc0158dc120d6119c23691ab0a0202641f683e711ca16dc1d891a508a6048470c811f0c8a05048534099805641ac06f901901de04dc04c40a7883a029a046c077236a03e4721807708ea46ac23591b126ee05ec06c90a7031e3dac07f80ad1c8601dc8da80df203200ac83580a701de04dc01e804f011a1e6c08783b1015d029e10e80a702b20162087c03d2da65a4207fc0d92a7d02b603b802b20d6037c80c8137234a522c22380ac81a706a407f407780ee1b34879407782b6043c8d8802b20d6037c80c8137007a013c0bd818f214e3dac0d581a9019e46e47ea919f274a4a3c69691ab002e45f4201822d01a64b8403b91290f86133c08b8124821f55b408741419dde574c23685f9233d043e879802b20d616f40d2846b2371037e0c580de81f3103c08540ed82ee429a06fd0f3005641ac0c0819d214d00ce0d291b8805700cc879802b23725cd40d0919f214e125c0a24033831600ca021c25b056900ce019800b0056010c07f91b52032133c8d8840f237215d407886d880a7119c8d540438526429c01591b9035a2ed47ea403382f6429c01591b9035a59a47ea402b805603e48be810f214e010c27487f72c8640640a093a52356014cb2b91b1006601dc06f8f6a806745f4111822d046208a489e915b237600cc894407780ee14948d240438056010c0768f6b019e002c8d8410b88d646c2021c0431ed603b60c7802a808703e48be91b50292043c853802b029a010c8d584f902fa5ab418580ed203211948d88147015a111c8d2810b014e1e6a0a3c03b22fa46d40a4948b021611d405396751faa1e5422296c4820f0c2c0ca8a7a808703e4021810f028e429a021c10f214e023407c917d00560534116823102fe029c8ad91bb0086041c8d84147a36a00ec8be891b0f4a582a087c17b005503e6015919f2d465452018c48301621aec18682370eb2384443b803124f1010e8d2948b0c2900ae02180f9021e429c8be90f31c8600ac9bb91b502e6051c02180c5061640640cd846b08b201741d3915b039210fc28691bb04623062087ce4300564ddc0218eef176e149c29e82890ae62da418b846904f222a466f8691040500ae0219653032e1fdcb2184d90056043c8be90f30336035c4548573074e1534bb8915a832f594cb8e410f808603e6697919e814f45f4114810e808743cc06284cf09d213e48d580f90086065c7b580a71c85043e0879128814f46d4202805321e6) (q (ReplayFast.packedGroup 6 0x2bfc45087ed10e2153c4ec9396829760f457f41498a9e2c9a035ce4300d6153c57f850d029101ae2a884cf111a01ac9dd40118dbe144425593c10d720044424829f029505c636f85110716045415884ab27820044424814b83b622d4a2982ee82931c142f241478586153c00e4103970e5d6408183a722a505162a787f305fa2bfa0a1c55f0ab6356a09fc13f028643ea00ac6f10c960052093c005161104461be87fd0f1a3c84355874281bb02c455a40c389120704093401b8b1633fa00ac8130b8e5cda004d7cd0d89001672181c106760024061800480130374339801505860004a34980303ce00245818b870ed2438c2ad854f00362bfa004d4693006079c865400581ba19cc1618005102a1e3c08881450aa200220a2c2c921c24b648a5411181ba12242c3400581ba19cc00a82c3028a051c24482a102220e242a78149003a48d400280408293156c09386af07b5051e06e855100120eba0a2c37b0755049e2ad93092741037600a82c301ba130c16198030382049c0a297cd0a9e2bfa093c2c33006070419d852f00e6051cbe680411c1a049c9ce414783820516093911281bb005406e81278ef22c1c2a7800481bb070419d90e728d24654061d7cd0a9e010457f807315a9006e33997cd000a4654a34800103ce2da200ac0dd0036153c020833b2f9a0b0c00a80c3165503760e0801b15ce0cec1bd818707562a7c5868d6f10225f3442e92050d4e1bf42ec97908187192c378981280e70dec0b289c280370cec2b081c104ae0c2456a801b0a9e037200dc5610a5e010437d86e3148a5f3406182c5003618443d4401d803a2b6403980dd8082390c593833b0ac20c22039c07316561c4c1c89591056e0e24663978d2dce0af40b581670da60a5c17280dd2bce5c14093820f0641049e5ad81270c9d03764589277059501ce1a48bc101ba051403987690eda0e4c2a880410282191c678918701ee0f3c576407386922f041c487352e0e0af44478765028e5d6414b9761049e059c039874b07a5051e1c497072d4661240a3817b2ec1051e5e083490da6451a06ec14507124b242728a95164a03dc59380dd158505161888b0c81ff33c41f096d101fd050614b86d3002d04562a78040803b03dc593833b06f62c7c0e0818704ae0eac54a8b2b102221742c68b23022a2b0cbbd82a9003904f60ab8afe826f2d4c1998ad0826b10940738058824303b400b4113a2f61da48b9411180062a32087cb0b06fa2b52081c32906f20e8c5c340fba1b6427c0cf8fc681eb427cbb390da81df03ac7cb90a3034e422a075c0eb1f4e06847e540eb833e06b487140e98562177a071d0a31f9606a482f40e189a62c1a06ec6df0e0210da065c40f2da502662718304812b0c1c3da407180e24352047d7cd0dc21bec2ac80c3095a291414f8d3706520bc442097a680371b8c37d872f0ab212b43a884d70d661ad400d4089ab0e4e5434e401581ee00545954087834a3cf2042c31b14e22372012c6fb0ab212b4be686e11a6e143c0a38024803b1c3c39b839523ee0844a959723063a0264bc784232d59003e24387e10af215d4800400d803a0ac4006800f18020dd460095c70e76390c4ea814118e900f609b803c803b003c158800d18020dd4351862901621cec0c082f12cee1034275925e801f003cae3801d00ae154c0c0805b85624b14058873b06e20dd4aad813b0c66016c3b583c0803b003400782b102ee571c058873b003a0b443be96af03020dc41ba955b024218943198255021a016c043401d801e0ac4a4f800d2b8e0ac41778089010a093c1b58315039e0384bb985a9003a154c06f810f19490226007818129390216158817701b64bdc6da926a801f0ac400793c9115e0ac417881772ee60d3a007c2b105ea003c1ba824f01c2066a007c2b105ea0bc40bb800d0162003c935971f2ee60a540e780812b2a0d3c340810d2e7614cc29e8572801f571c39d836b001e141463a400f85620bc4bb6849718a90036158873b001e571c00680e902ee023c23983750a8211442a9400d812a003c04281930562003462b926b06ea06045b48d2f058604f4015801703060e9453c9113200a411c7ac822f0826013c0668a20801b003c04a8b69011202142128689016a032c1718b6905620b0c0158017074a40147d991011a5e411c00687b90f4e031c7ac80e303060524a2140c7818e236a065c00f012a2da412282b1040a0bd204ac0e72ad648ec0ca400f8112021400788970efd003e04a868d0d32021400788a706160dbc05ac73b08c603742c8809c801f02543468683010a0ac4007830b0e7606041b882c107d5003e044877f0e7a064c04a80850d1a1a64161873b06a6153c2a8861f03362d6c4ec80b5183e003c04e824f0945003e065813d1896003c54c40b581121dfc04a82b10e76154430f819b05ea12841a2823d0d1a1a4c04482b10e7603ac0a48253083a52ba04ac6930d060224158818b069a0bc2044c0b5011203bc3b1816f012903be62f8088812b02d438980ef0562198402b873b06ea18940478c57012a10945b48c1f0362066a077c0b50e260ac42ef811b2ad502d639d80b105620f04044853b09764b5409d81710d1a151c014408980ae02c44938552810b0ac40588085124e015c2a58552810b128404282b101f603d4077808905de1df4baa82452f41) (ReplayFast.packedGroup 6 0x361a0eac20b02861d843b587130e1e1b2c6759239123e07548c0420b82861d8438986cb0692307c91d838527920034100414381221c4c35d80e90ec6050c0e08123222a034c84241438abe0242074c1eb01221c4410581430382048c074420b8122144404887130e22157c0918b5d28de470a074c7130d7641c406990fc812302443888b1081231c440a280910e2203a438b8713046a1aec0ff934f1022203c3c687411b7a18dc58c8edd155107fe1c08aa881231c4c04840e98e261c3c38880e91581015607e805481d360dc1c282b3038208440ff820b031603a2108d837152507fe0ff8b148417431c3b190c8807f5684437929f0f1a00fa102c0fd2739080e0e5802a8403073413541f587f228ca0f9c42702ba01620f6c37d15b1014e56d837d01b900160028052814f001405341e9800a0c3a0f3c0050f79079600285cc83bf00145e541dd800a13820edc00514bd0766002899483af0014b6b41d5800a2f220e9c00529e9073e002936e839b00149c141cb800a1dfa0e4c00516a106c60028cd2835b001465541a9800a2f520d2c0051b3106860028b8e833f00146dc419d800a372a0cbc00516a906560028928832700144924187800a36720bfc005071905f60028c0282ef001455b4171800a154a0a5c00517c905260028af8828f001454e4145800a2c6a09cc00515c9049e0028b46824300145a64117800a354a08ac0051a3d043e0028bf0821700145854067800a3272028c0050ded013e028804f00ce30f40d09028810f359c08581a1010d042e7a0819d1e91041629e896681ff001463640fd800a1e1206ec005166903160028b2881874fec4618845082a505c48185d9078a522407b40a3958a024655f80910a9a2b0c0028acf0ab623344379751159902460028abf157a154c0028093012215b425a8711159e48540af816f15760ffc5508097816203cc1fa84f4812700145678ad101262b0404b8ac30a9a2af455f86430dce4ad43858ac8812f00145688acf0ab2025c45e8abf119a558c4678605260d025e8fe84ec812700140498ad10aba1c1447388eb159e2afc373850d11e250642be875b022e2b32049c00515a22b3c28f8abe81232b0404b8acb01222b0c04985cb0143143455f40919582025c0488aca812f028456180971599028656085570146028455e40a3800a2b3c9d88acc81432b045668005159e144408f823f1542015c55d4097800a2b042888acf012e2af424c9482812f001456085110dfe1cdc56782170ade126c2738c7f0abe357c55f850707c617648b58dbb07420312049c005159e1ffc55f40918abe2afc0028acf0ffe231c3c7921d0a9a122455e4089800a31e2038c005021d0186002810a808b082c15c4041800a15842b48d68806b00143c0803480231924331801080370a5c09c4011a6ca018404840058082004400d854f273a0a745a5983d0082006c5848b07000a0f9455340418ce6153c03885511c8605140448041008a2ba2044c67300e215440a28e43095a030c00d854f020901c600d939d002101161ac8ad48023006c008854f161e2c440388b170aa22bac57e8045163101c6008801b0ef2232c55480051631006e008801b1622153c587807116320014554838b011e2bf200dce4300360d4c04480710e6a072c4338093012e154457482732f9e12a4182409781262c240028aa681270224038801b0396219c2ac84ad09fe13b429888cf0c321ff41ab80930aa22a92049c5510716023c57b401b811201c400d8ae3000a2a8c1c5808f15a9006e0388089022a13fc0e5878f2ea2006a044c0710a9e2c7c59386fb0fc62bfa038c54f16562cdc2ad8b0d095a154457d93a1258e21b4ba88b5280d71bf44d84055852e0482022c4890a9e26acc1e8092805f0ac4058818b02f603f40744015805e01c42bb80a08023390c0358011008a015400a8551000a155c2678b092a8e4f8c57b4015802a001400dc55115ed005600282c30022111407b8b532dc60e24584801515c61bbc5a282a300350156721806b002201140938005099e2d2c02a8096808b011455a8e4300d60044044804501ba15441c580a3124e2d2c57b80558a1a155c02a40a3899e141c72180890a1a01ac0088557099e028c2a7857316c5028e721806b002201140448551037214342ab94371a1d0226721806b0aa202242679546811300441ef8ae8808b1544721806b00221444051808907be0e2c26785071c86144437f806b002212bc2ab854f15d203fc0e095a129d215cc9dc88711926443c0af87ed03165a8cb84804481ff0e2c058892715e902262678e4300d6154428380a30a220044257854f01fe2ba45f38be1307a1984c0886470a221bfc422885d0fda240c9c38bdf0112166489740ff9c8601ac28883df0021028e00884cf0146025a00ec5112976546452340118aa205242a7801d01fe052400881458a9e2c9c3c1854f029500462a7877919f2363c6028d9b07161bfc0b88aff19721ccc00840ff8292133c2a79841028e05dc32388cb01fe2ffc5ed8aff028a141c12f4177899e153c0a088a902ee2ad41a48bc10a22141c8ca41778a9e133c1c58aff028a141c7928177169633cc6c686ff002105de2a7809701ee5e2459341478292051a00ec2c3003905260a484cf0a2205dc91a8191038231320bbc54f0296144437f84cf0a9e)))) (q (q (ReplayFast.packedGroup 6 0x156c0c488cf03825374ae488bd258e480c308930716a500960068025008e016c72181c10ab6070c56a95c915c5016e02d80a31c8619cc012800d0382156c04781890f2221bc9a798292b42160c1998331065e0354584855b031221bc2c1840f011e1f3437394dd28ae230c2498845107625dc3cc804dada601340db405b804a00341c881b31c8615540c4886f05c25682023c047004a03a4051805b160e2cc40e0855b2b922d2a02dc025001a18ec2fe88c5118622f4464886b0fe24b1c3c8805b1602243448880af037a06ecbda8097152e60ec44f95d72d360ea204bd647306e025c58840af801a5e1495f8a97306e2ab202dc63b001a07045ac978500b62a44c1b8aa680b70034c148b59004a156c0e093d51b42057c10280ed2f6e2aa2023c025001a016c31d85fd06be232456d8ad50f2207049ea978515ae2a34b378047072a028a02dc00d15c2070c5984047804a003431d85fd06be231445e88c711922b6c47988ef15aa221c963878f0f2207042ad93d5269e60a402d8da1095a14c4ad0858315ae0cc419786750cee0584215842f2daa59bc2b880cf015e011c56f81fd0b81025e6808aac811f21a446485a480b707142478582807300344c34025804a000e00180391c8600340e0805b1ac609bc2a6809715a637444648791011e0eaa04bc0970dd20a8c4cc4097801a2a2c5528dd1117a48a49cf9214811f2a8c19d8ae280b7390c0e08039001a016c56b855f011d016e00180972ef600e402d817f1c860034aa385072366157c55487e91525025e721803900b601840bf81c1001a1da487491f32a8e466a02dc56f000611042548e43038200e4006977b00b6157c56b8901120a2bf454986e729ba230c45e88c711922114914878f0f22153458c95470992131cbd28f210b0e0eac1d68aeb01e20f1c1e581630556035419f833d2559016e72181c10072003402d8ad7011f512456a405b9c86070402d86e72a8e174202dce4300065dec01c8ad5152204444378a38800700e4721800d014615bc04781c10006016c2af8283083243c487e91152f1621940bf87630162290a001c56f096a1c4404b854d0146390c0e0808f007200340bf90e9072e030c0018ad281870034153860b154a48543218aa702be3572047d4a50ade028c01c8e43001a52fc02d855f02460644834405b95ae09c458c403982de00bc01c8ab50ade48546d282110a9a2a9c55486c101862a9201cc6e90022390c39b866d0ade10f44d495cf031a0f4c05186370e7e23243c88b58805f05bc1c2805a804b00bc01280fd011d00965938b1f005e242c00680df01621104254802515b20384bbd8a95027a157c587806915fe2c8ca6e811100721bf446188ad01ee21143228168827b2c9c11786dd0ba22c7a070cb27045e009456c86dd163e15542e84025805e037c5938b1f0382015c0d98aed0aaa520c45f802481bf2c9c58f81c1001a2aac19d83ab001a203c3c68cd0811f22a40a0402f814600bc5558b27163e0cac006934f10222174113402f814600bc56c813d164d00be006838500562c9c58f800d066603f49a78057101e1e7c576400d801a037c0b84025845e1602006c02503da037c006801100ae60dc07480fd03ba006c0a080a3002e1c04199983b0ab64f44070400d83da390c0e580df004a0de4047800d005e51a44ec85732a8e47ba047ce4303fe037c0478b2b043e2c92047ce4303fe0de404793211619023e2ac808f110a2c1a0ffc0df164e2d4c5b58745161107b606f8381156a075c555855b0382572455341e38ae2120206fc0df03da078a06fc1ed004a0de40b7854d01625fec02d80df15f601945868b1d01862d4a0f6c02506f215343aa81ed01be07fc5778aeb079a2bda0ffc16f0276155429d84a50df21d6c467878d0c864fec65f8b0883db00941bc816f02760e040eb8aa70e5214342b581fe83c700941bc816f027614ec1c092571571024e6ca87fe804b0df456d837d004a2b8403881e315ce1ffc45e91fd136900961be8adb00e2078c1be8ae703da2b4c9fd88bd23fa088c56b8cfd004a09bc049870b05d507b61be807115b61534012c37d0ce623cc0f18ae711de07b4012938c84470df456d81e306fa2b9c1e6938c83c70df456d81c104462b4c001807127f608cc46381e315ad088e038837d15b607041118ad727aa153456c422386fa08ac111823386fa2b6c0e0822b19fa08c40f6855b2b924e32118c26f0ecd08ae115837d15c108bebe68afe84570df456d80710ce60df43ff88c70f1e07045e8820515ad08a622c819a819303240da4225877e2bfa111c5712cde1cdc0018ad30936141413a936a843f15844424219af022584ba6421783163fca109c57126d9084600880fd1811068e860904903463eda0eac67303a9082e2b78bb324ad079e00894cc83134a7c3c685a4825f079c57f40e981fa5342050c8df00a10246600829906290046721801101d204bc38980a1012104be048855f025e47bc3b591c6825f1d843b191c281d31c4428340118e22141c00880910e261c4407487630abe048c0c491ef139e04bcad9850d0e922822074c01101d1075607e801a82870e1400640118ec21dac0a180910e1e1c4436594bd0ade05c4008801b0282144436e803e8287050c3b0876b0e261c4436586bb04160754069808d0a4e020c03e83771b6a) (q (ReplayFast.packedGroup 6 0xc4c07f80510a9a0394b3a854102f6060c0c2802904f60414136810301a2096411081c121de43147d48f511536010a03dc0e918a601641ad9237096a16bc72187371a6a033405c843d02de07fc03d80ff00a200e4082816d0a9a03940dd9675104616c205cc05906b604040748c53072a04ac04181e7019a48dc69a976d096a1cdc08385af0e22390c0c280f3040203fc0378467017103ce05880f3035e0ee40b440cd81d2314c02c835b096a5db491b8d351c860434081801500de15043b983a10209016610985072cbe016406696d902a2056c25a92570ada12d45ab810d01e215b40748c53087a00a41b7827527c1016621e87370426141c38880e918a615b402c818d036651a425a94872cbe390c0dd802902de0604072805103ee04b493f80ff05ee0804bbd83130fa106ce6398506831b141c25a925680b3141c2b6863328d206fc31280e90a0e15b425a86330a920604629818d0e22521cb2f82170366015402c93db02a21424b5f84b50ada03a462987110e6e01dc0cf80b105da16b40fb42178a0e03a462994872cbe53ca109c0e9246e141a0d7c1851231069e44281ec82231c4c08840b581fa02d2046c0b108820232089c0891ac102e60898fc5034e06bc86c945d20b102660588099017106ae848910f0356410a0cfc0ff1895061e0cf855b030d084606f8262841310342b94207856202c4103854b02e1081e0008056840b137c28340a581ce0292100c2ff014500063398000818f19cca9a40358ce600d2048c091018d023e04780c680eb19cc03a405b80b6031a00dc673003507fe11880c683fb084c06341438286031a0fac67304010506339814082eb05d406340298052031a092c125018d02d605a80c680c7018c063409d813a031a03cc079018d07ce19a80c680cb19cc03241ed8ce60d7202bc057018d07ae6fe80c683c7497c0634007800e031a0efc6c7018d032e06580c683bb19ac06341cd9802031a0e2c9bf018d070e6af80c6837718b406341b78f82031a0d9c9d1018d068e28d80c6831326340634169a912031a0b1d2db018d0586b6780c682bb0fbc0634155b03a031a0a7c505018d051e45780c6827f0d9c063413d8ce6073209bd363018d048e9b280c682431dd40634111a5aa031a086c695018d040e34980c681fb1a3406340f78d16031a078c687018d03b633180c681d3198406340e78c92031a072c645018d038634c80c681bf126c06340558d3e031a024c69b018d000600080e5052d000606380e900aa05bc01780e501c2005c06f81eb0276000490a80af0322012206fc0e501c2005c3b480de80ab01540b840498ed22cfc59d8185179e012400a81d680ab03942a680fd018e0a5c0a08201003601d436e983b2f0e230c463885d0f1e08249ce805481bf004433680de81cb03f497740e18006073206fc0fd0ee101263b4905101be01240d781ab00fa3ef49f0909681bf45648288c6f035e599a06dc00d03850026370800881ab19b40f140cf896e07d2066c24503e5032e39b86a0809b157c02640c78006048202ec05d0055003e3f0800f203615dc7ff40858cda0212061d5471c8502f637d8705163101760bd9101001a00f60e080dc8063005c0678f6d01860de45b6910128d2471c77e923b1b2e03648e08fdb018e1e943d087a30f5a00f402e8017019a00eca968287184202f40658031042d00f68e0837916da4404a3491c7239215d401e40cf86f22db40c791008187081c8c040c184ee4a6a057c52710ca369204bd2e116fe1ee4bd9827e8123024406d8c0081270434acc408fa51e1a8a02dc0e700b501d607e8016807b003406e40058d9a001200cc1df1c85001687490cf001a040c0478ffd000a0d24a8880ff02ee024c15e96af14fa0b3c0a78da70345001604790cf0206066c7a980cd001a072404b800502ba43ecbe6810a800b06540e4815f220203f433080dd000a0d3c22091f50a86155406289af021500161618ffd0032087411e803d144201d481f813f2ca60012047d0cf220203f4006810302aa072404980970cc2023a04bc1cb2201024e1a880ff0692544411b96af14fa431c62c8146811f037473b80b105ae042c28a90fb1aaa141c20691f480b7039406c83d4809b003406040398d821dca001c04d000607045804003809a011c39c800d0006024c02d83ab00722c2202dc08f008e0034407880d0f1a47f490992b1259e158402d4093811e013402384b515fa4b3c580856111aa1e3ca0d8b088073097419d8627154d000e01c808f009a09cc0268719008e000c0e5800d0126080a01cc08f009a011c001800d04060e140e5803901461c64049c1912a822c0201cc70700722ad2047c04d008e000c586404d801a53740238003118e23243c78791009a023c0e08bd1163a072c0e08047000600345d3802b02fe0eac1378136811f01340238003166d013645e91fd259e011c958804d00b7023c588404d91921e44463878f117a1f1c8fe88c3108a1b9c00681c10e5226d4695856100b60eac1d685170a261d6c06a822d0d5e0a44bd887e5009a1f9a047c70b165d016e0e085610b05011e0128047166e2c0440e8b1e808f00940e0800d008e242c4838b2b15fe158404994f70e52537428b85130f1e22f4464858323fa1e4469583ab075a08b4c2f4047801a156c0c488cf008e13b45864047801a) (ReplayFast.packedGroup 6 0x72c44d80d10122075401a821f03d9004e00880ff2d5e0d24100801303ae072c2d0401381b203fcb578201069200440e58bb52d46071c830815302f6405caad80c103de44ec4b79124802300440bd801101fe000407480051ae615fcbb083490402004c01580230016034ca5f86c306ea18cc06a4023801a075c062855b004500ae34280e702e1008e59081db01c5004e016805f2f7e04a2008c0ff0002075c00280110afe5d841a48201002629ec0cd80d701de03ec0ed84d9142608a40b84013800a277408c80f503b6032c0b8401181fe05ac0b3803f057a00dc008800101d21dc4021804700460ca410088b104f25b9c0158bb7010601f410a8013041d00ae25b82bd002200040748777000a0adc049802b09f202840b84023808e060c07f816b02ce00fc15e8037002200040748777000a35ccb378049056e5b9c8fc803302e2008c06f820c8067119401983f70b56070a024c03f2cde011c02180ff000203a4008877103ae0d242938fd3016a5b1c196404781fe00040028046808703fc0b58167007e000407480110eee0014b21892d069208047e98043008f018c0b84043817e59bc917403f81fe075c6b9836b07260e441a48201007e076c021963b2cbe5daa021c001000a011a01fcd7301fe0da4008804307820e441008349072600040eb80e90ede292c102803f1425010e07f839104020d241c9836b0002075c0028d73008601240b8965f290e0a540ef404981fe000407480111ae6075c1c883490402010c3b7839314262f3c26685710a4d010e1c8839306d6000400281db0086011e03781dd02e1010e028963b01ca597c04e96e8807f2f3c266401b80020fc401a814100ca006c2ac88848077072c024403985f2003a017d5470fb500ae38c80cf064100a60e781868047053c04d80bf00fe020407380ed01be10cc0558055024a008c129836d005214f40b3803707ae0ef42ff8051247e370c1e04029829e094c07380df086604940f183b902ce05d2011c54d013d00560018196801f002400787130052011a007c009002a003c02340158012003400a834904021b34015819121cd0056721939d001200ec01180010029008e004800d007600bc0118c6701b607446188057187d00be004800d005600ec9ce8c5101b60e1461340238dba0134288803f15fd004e081824f0e2620b420d813304f20d1c36d40099c860704051802f00120004044939d1152141c00c9113018e01d41458a8d29d20682004c0091c86004c9ce87130032141c0a39313005e059401180390881008e0b2855b038242dc889802302f20dec01540139c8600bc2ad81c100120594009802306f60a8c039833b03c2045a011cab5135e043a009c02f00120d4c721803b055e008c28580192cde0e540b8966f0e6e053c0fe813f0136208c0094023888212a40b2855b274e5682004ce43005e156c0218441055e12a400483912cde0064ad095e510dd00262548e430ab600ec0e087370362019c4d797cd2b42057c438886f0046211442e929f00122dbc1e28ad302c20554108818f0432443c2b881ac8087390c02181b100ce06a4be695a10676047c43881ad10ba15c4034806b15bd010e721855b007607041c882b72cde00640218ab5022e1bbc25695a1277221c4437815f108a4a7c2bf8377098e07a43128633078a037c43d404382160e44b3782b70ab6070425689af2b42057c438886f0afe0ddc422885d253e18940048b6f078a08440a5920715d500ee002856f001e2f8a01cc109216d00be38980c50053003c60440238a0e0814a348099049605c408981a2802b070400a80db044a314200acc27077e3092007c1cb011200162b78005242a0014011820b001e00541f583170222093404281c502065e0a00ac005001e07ec38992012ef6008c1058e4300b21cdc06b921524ae1b0400a8d2f0616183c0cd808300fa05fc04e80bf0026039456340158382551c0d5400f800a008c1058e4300b21cdc0078883191208041a48623005201bc03b80ea801f0014011820b0e6e5d7405783eb001e03f403b400f800a008c05783eb2eba10f4105824d0e6e614c00783492a7a00bc1fe85fb012a03c4bc1400f800a153421e98532cea008c05783eb1746021c01d975d24ae1b5c360820b1c86016439b8119040200bc00985fb02e60624078801516ca294c0278409038204645ca820107420b0c009896705d2025c0074029a142422c2bb90a28047001401181910275008e0c880050046062c014803901fd00a636484bd031612d4ae180050d821b5c014803984860564696956b038900a60028e4300b21534261813104025dec19195d9005213442af9675026606dc5de402996320cec5544023a4ae0016011812102f6390c02c8183030a0014070806c804705ec02c8e43005200e4074816f0a7e1cdc011876f0302010c0c2977b01f2067c07f8bcf0209010e2a08e43072e01e40c2804304ea06ec08280c300f6157c05d407b801a0792021c0c304c1008e02c8029007205bc38987631c86008c00181e4804727542af8c5508ce008a01cc029176e01f4293977b27c20c5c08880e92b9e0c6402c82931c861cdc29f85410c5e0c4c01c80ff020a09b412c81c121de43147d4825b171900a6721805901d21cdc91b8c53096a0d6c2d78101020e5db403d807d2716023452a977b2b9e))) (q (ReplayFast.packedGroup 5 0x9a012c0330002071c947805b01b204dc0f5801d0c4213dc27880248067046c0ac87490069002eb518019005206e409a821b0016046c3a48033006b00840c888d8806700448e4846b003d006601994a5002a390c05e80190bc900ce00a8e430382158488a856b0a0e0064889401180224402017c01511160054979875b29c250e40ce870503b1005e93d8066800b001400b402d800a00ea00ac005002900a60028028805700141044027800a080a012c0050095008e0028634804300141cd401d800a15ca008c17900b900260e580058072009400480250002001406280231c86009400080050022045c00e811502e2008472140119c86156c01180012efa009c40a801100ae006c93d886310a2081c08e8b188023390c1008011269d009e721855b10ce214c93d811d0036008458c40239c8600940008005025e008c0d8977d00cd0086b3783930ae20c0400080e90e6e07f407380df00ae027434283490402597c037401186f2004200bc39d073605fc02281f11b7d003e0d889b903510006000800f000600840518017039200ac0bb97fb004e0312015c3332dea234442e87f105e62e4437184b3028a07e4bd785d92f2e049a013c0030392000401080a32dea23543c794730215005e00180168043000c00780212f76005a010c003001e00040bb8089039207d419d86e30fba00842f08126801f000c00780230055003e000875507e20184161800f05f209bc0208027007a19543ae88d70f22234442883ad07560a3c14681950326042c06e81450e0a1434255922d1436486420192e10cee1fe422f8340804f000432a875507e20184007826f00821d74468885d10a200d4015805300e2074c382922d07c647dc09384770391003e000802b0caa000c0ca8193021603141bf88610ace0594256930729ce28ec29c84b111a6233c46a8609086221ac0cc87cb0d620aac15687890f6220ec007828f05160e9405b81b4801f009c1f497d9037a0322000c00f002a0004015c0030271003e00a800f05f2000c011c10b0146055c0e4401d948e007419988550d561fd4a54401b8006052200bc08903e9003600680c48027006c00881cb03ae03fc0158013004605bc44d813b0aaa005c01684c330b2062ca3494a5005d00b66529277014d005e0599771002e073409e81a703a900ae0b582551135008e0b8801b8022072c0eb801301fe153400d802b057a02a40169859004500b64f286d101be07ca015c1cb01fe35cc011985902ba072c06f814f086607cc1b58ca48047072c09140138026004407f80232ba65efc04d889a804700440e581d7002603fc01196c727c2005ca888af08047) (q (ReplayFast.packedGroup 3 0x4bdc5594005800200140a18e43000e002c00d80e7024610cc0e08e8700464402003c0010032001c00281430162390c0d2812f03820abc743802b2226145457f400b800200640028143005200bc467929f1c861fec00b4007800a00540458e42800b000400c8015000e00a40b1801b0016046c0ac815b0e92001498881a50dd606c2002c019005206e4721802f11aa1e3c00284870b0500160008019003a001c005811b02b21d240a6815b01da5a8c01680e50392246405680050e320082005c0012ad6023a003c0190052002c01291c9003a00040038d4909f22ed40f5400780023bf40dc8011003e001c07b80310322) (ReplayFast.packedGroup 2 0x2400180070aaa001400c80151c8600040be81a503820cec00691fe800300040038555000a005472181c1005e234446b885d0f220a04005812302c60a142ec83ad001e0de40528012801700640b84007800a006400a80290002390c04591c900b65a8c261817b0322062c0c78d351ae2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35473 : (runProg 6 (evenMask 217) (s35473,get4 s35473 0) p35473).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z726 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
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
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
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
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3903 := (m.poolC true [21] [1, 2] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [1, 2] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [1, 2] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4131 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4153 := (m.poolC true [21, 42] [1] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4155 := (m.poolC true [21, 42] [2] 0 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [2] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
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
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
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
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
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
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h22 h31 h32 h64 h78 h86 h96 h103 h106 h110 h112 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u39 := (R u103 Z1977 103)
  have u46 := (R u110 Z2348 110)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s35473 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3595,Z7077,(R u1 Z4 1)⟩,⟨Z938,(R Z4584 u106 106),Z938,Z938⟩,⟨(R u4 Z1822 4),(R Z5394 u124 124),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2717 u124 124),Z6042,(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R u68 Z170 68),Z3782,(R Z7286 u64 64),(R u68 Z170 68)⟩,⟨Z1180,(R Z4724 u124 124),Z1180,Z1180⟩,⟨(R u103 Z2027 103),(R Z5507 u124 124),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2891,Z6338,Z2891,Z2891⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4153 u22 22) u86 86),(R (R Z7460 u31 31) u64 64),(R u65 Z424 65)⟩,⟨(R Z1366 u31 31),(R (R (R (R Z5150 u22 22) u86 86) u106 106) u112 112),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2237,Z5694,Z2237,Z2237⟩,⟨(R u57 Z3003 57),Z6606,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u110 (R u78 Z685 78) 110),Z4339,(R (R Z7704 u31 31) u64 64),(R u110 (R u78 Z685 78) 110)⟩,⟨(R u32 Z1513 32),Z5257,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R (R Z2477 u46 46) u64 64),Z5816,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨(R (R Z3314 u96 96) u112 112),Z6902,(R (R Z3314 u96 96) u112 112),(R (R Z3314 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3637,Z7165,(R u65 Z22 65)⟩,⟨(R u4 Z976 4),Z4619,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1860 68),(R Z5416 u124 124),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2739 117),Z6118,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z219 65),Z3833,Z7348,(R u65 Z219 65)⟩,⟨(R u57 Z1239 57),(R (R Z5073 u22 22) u86 86),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u103 Z2066 103),(R Z5552 u112 112),(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨Z2909,Z6402,Z2909,Z2909⟩⟩,⟨⟨(R u15 Z500 15),(R (R Z4176 u22 22) u86 86),Z7512,(R u15 Z500 15)⟩,⟨Z1390,(R (R Z5166 u22 22) u86 86),Z1390,Z1390⟩,⟨Z2267,(R Z5760 u106 106),Z2267,Z2267⟩,⟨(R Z3073 u64 64),(R Z6685 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u15 Z709 15),(R Z4384 u106 106),Z7745,(R u15 Z709 15)⟩,⟨(R u32 Z1617 32),Z5290,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2598,(R Z5839 u112 112),Z2598,Z2598⟩,⟨Z3372,(R Z6931 u64 64),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3707,Z7194,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1013 68),(R Z4660 u112 112),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 Z1914 117),Z5452,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2759 53),Z6194,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z334,Z3875,(R Z7402 u31 31),Z334⟩,⟨Z1282,(R (R Z5093 u22 22) u86 86),Z1282,Z1282⟩,⟨Z2140,(R (R Z5569 u112 112) u124 124),Z2140,Z2140⟩,⟨(R u121 Z2933 121),Z6474,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z560 4),Z4220,(R Z7611 u64 64),(R u4 Z560 4)⟩,⟨Z1418,(R (R Z5182 u22 22) u86 86),Z1418,Z1418⟩,⟨(R u110 Z2330 110),(R (R Z5776 u106 106) u124 124),(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨(R Z3180 u64 64),Z6761,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R Z4476 u106 106),(R (R Z7786 u31 31) u64 64),(R u32 (R u15 Z768 15) 32)⟩,⟨(R u65 Z1703 65),Z5319,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2636,Z5859,Z2636,Z2636⟩,⟨Z3424,Z6979,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3735,(R Z7247 u64 64),(R u4 Z152 4)⟩,⟨Z1156,Z4690,Z1156,Z1156⟩,⟨(R u103 Z2005 103),Z5482,(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u117 Z2834 117),Z6270,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4122 u22 22) u86 86),Z7439,(R u68 Z372 68)⟩,⟨Z1327,(R (R Z5111 u22 22) u86 86),Z1327,Z1327⟩,⟨Z2217,(R (R Z5669 u106 106) u124 124),Z2217,Z2217⟩,⟨(R u57 Z2949 57),(R Z6531 u64 64),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u15 Z612 15),Z4290,(R Z7666 u64 64),(R u15 Z612 15)⟩,⟨Z1475,Z5216,Z1475,Z1475⟩,⟨(R u15 Z2411 15),(R Z5796 u112 112),(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨Z3243,(R Z6828 u64 64),Z3243,Z3243⟩⟩,⟨⟨(R Z885 u22 22),(R Z4554 u106 106),(R Z7831 u64 64),(R Z885 u22 22)⟩,⟨(R Z1764 u106 106),Z5359,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2671,Z5974,Z2671,Z2671⟩,⟨Z3540,(R Z7026 u64 64),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3603,Z7084,(R u1 Z9 1)⟩,⟨Z952,(R Z4594 u112 112),Z952,Z952⟩,⟨(R u4 Z1831 4),(R Z5399 u112 112),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2724 53),Z6058,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u68 Z174 68),Z3791,Z7295,(R u68 Z174 68)⟩,⟨(R u32 Z1190 32),Z4732,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2044,(R Z5525 u112 112),Z2044,Z2044⟩,⟨Z2897,Z6350,Z2897,Z2897⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4158 u22 22) u86 86),(R Z7473 u64 64),(R u65 Z431 65)⟩,⟨Z1373,(R (R (R (R Z5154 u22 22) u86 86) u106 106) u124 124),Z1373,Z1373⟩,⟨Z2241,(R Z5702 u124 124),Z2241,Z2241⟩,⟨(R u57 Z3013 57),(R Z6626 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u78 Z690 78),Z4346,(R Z7717 u64 64),(R u78 Z690 78)⟩,⟨(R u78 Z1536 78),(R Z5271 u106 106),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z5822 u112 112),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3321,(R Z6908 u31 31),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3645,Z7175,(R u65 Z27 65)⟩,⟨(R u4 Z984 4),Z4628,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1865,Z5423,Z1865,Z1865⟩,⟨(R u117 Z2744 117),Z6138,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R Z250 u14 14),Z3854,(R Z7364 u31 31),(R Z250 u14 14)⟩,⟨(R u57 Z1250 57),(R (R Z5079 u22 22) u86 86),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2083,(R Z5556 u124 124),Z2083,Z2083⟩,⟨(R u57 Z2917 57),Z6418,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z535,(R (R Z4183 u22 22) u86 86),(R Z7530 u64 64),Z535⟩,⟨Z1394,(R (R Z5170 u22 22) u86 86),Z1394,Z1394⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z5764 u106 106),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R Z3077 u64 64),(R Z6706 u64 64),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u15 Z716 15),(R Z4393 u112 112),Z7751,(R u15 Z716 15)⟩,⟨(R (R u32 (R Z1628 u31 31) 32) u64 64),Z5298,(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R u32 (R Z1628 u31 31) 32) u64 64)⟩,⟨Z2602,(R (R Z5844 u112 112) u124 124),Z2602,Z2602⟩,⟨Z3378,Z6936,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3713,(R Z7206 u31 31),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1038 53),(R Z4668 u112 112),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z1945 u46 46),(R Z5467 u106 106),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2782 117),Z6214,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u4 Z341 4),Z3879,(R Z7422 u64 64),(R u4 Z341 4)⟩,⟨Z1299,(R (R Z5097 u22 22) u86 86),Z1299,Z1299⟩,⟨(R Z2159 u46 46),Z5579,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z2937 121),(R Z6492 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z566 4),Z4234,Z7637,(R u4 Z566 4)⟩,⟨(R (R Z1442 u96 96) u124 124),(R (R Z5186 u22 22) u86 86),(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨Z2347,(R Z5781 u106 106),Z2347,Z2347⟩,⟨(R u110 Z3196 110),Z6776,(R u110 Z3196 110),(R u110 Z3196 110)⟩⟩,⟨⟨Z811,(R Z4488 u112 112),(R (R Z7795 u31 31) u64 64),Z811⟩,⟨Z1720,Z5325,Z1720,Z1720⟩,⟨Z2649,Z5865,Z2649,Z2649⟩,⟨Z3462,Z6984,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3741,Z7254,(R u4 Z157 4)⟩,⟨Z1161,(R Z4698 u124 124),Z1161,Z1161⟩,⟨(R u103 Z2011 103),Z5486,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u117 (R u103 Z2844 103) 117),(R Z6292 u64 64),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4130 u22 22) u86 86),(R Z7444 u31 31),(R u68 Z379 68)⟩,⟨Z1331,(R (R (R Z5128 u22 22) u86 86) u106 106),Z1331,Z1331⟩,⟨Z2222,Z5676,Z2222,Z2222⟩,⟨(R u57 Z2953 57),Z6550,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u78 Z632 78),(R Z4302 u124 124),(R Z7677 u64 64),(R u78 Z632 78)⟩,⟨Z1485,Z5220,Z1485,Z1485⟩,⟨(R u15 Z2420 15),(R Z5800 u112 112),(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3247,(R Z6838 u64 64),Z3247,Z3247⟩⟩,⟨⟨Z892,(R (R Z4562 u106 106) u112 112),(R Z7836 u64 64),Z892⟩,⟨(R Z1788 u39 39),(R (R Z5375 u106 106) u112 112),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2677,Z5990,Z2677,Z2677⟩,⟨Z3566,(R Z7036 u64 64),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3616,Z7120,(R u1 Z13 1)⟩,⟨Z961,Z4600,Z961,Z961⟩,⟨(R u4 Z1837 4),Z5404,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2728 53),Z6078,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z202 65),Z3806,Z7302,(R u65 Z202 65)⟩,⟨(R Z1205 u22 22),(R (R (R Z5063 u22 22) u86 86) u106 106),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R Z2052 u39 39),Z5530,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2901,(R Z6366 u31 31),Z2901,Z2901⟩⟩,⟨⟨(R Z461 u14 14),(R (R (R Z4163 u22 22) u86 86) u112 112),Z7481,(R Z461 u14 14)⟩,⟨Z1378,(R (R (R Z5158 u22 22) u86 86) u112 112),Z1378,Z1378⟩,⟨Z2248,Z5707,Z2248,Z2248⟩,⟨(R u121 Z3037 121),Z6646,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u110 (R u78 Z694 78) 110),(R Z4359 u124 124),Z7724,(R u110 (R u78 Z694 78) 110)⟩,⟨Z1592,Z5279,Z1592,Z1592⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5830,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3339,(R Z6916 u64 64),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3671,Z7180,(R u65 Z31 65)⟩,⟨(R u4 Z990 4),(R Z4640 u124 124),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u53 Z1891 53),(R Z5428 u124 124),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2750 117),Z6162,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u78 Z269 78),Z3861,(R Z7387 u64 64),(R u78 Z269 78)⟩,⟨(R u121 Z1268 121),(R (R Z5083 u22 22) u86 86),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2100 57),Z5560,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2922 57),Z6442,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z544 u79 79),(R (R Z4188 u22 22) u86 86),(R Z7566 u64 64),(R Z544 u79 79)⟩,⟨(R u32 Z1400 32),(R (R (R Z5174 u22 22) u86 86) u112 112),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R Z2316 u46 46),(R (R Z5768 u106 106) u112 112),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6717,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R (R u15 Z726 15) u31 31),Z4406,(R Z7758 u64 64),(R (R u15 Z726 15) u31 31)⟩,⟨Z1659,(R Z5304 u124 124),Z1659,Z1659⟩,⟨Z2609,(R Z5848 u112 112),Z2609,Z2609⟩,⟨Z3385,Z6943,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3719,Z7228,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1065 117),Z4676,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u110 Z1952 110),Z5473,(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨Z2806,(R Z6230 u64 64),Z2806,Z2806⟩⟩,⟨⟨(R u4 Z351 4),Z3883,Z7428,(R u4 Z351 4)⟩,⟨Z1310,(R (R Z5101 u22 22) u86 86),Z1310,Z1310⟩,⟨Z2194,Z5583,Z2194,Z2194⟩,⟨(R u121 Z2941 121),Z6506,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4252,(R Z7642 u64 64),(R u68 Z581 68)⟩,⟨(R (R Z1446 u96 96) u124 124),(R (R (R Z5190 u22 22) u86 86) u124 124),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R u110 (R u78 Z2394 78) 110),(R Z5785 u106 106),(R u110 (R u78 Z2394 78) 110),(R u110 (R u78 Z2394 78) 110)⟩,⟨(R u110 Z3203 110),Z6783,(R u110 Z3203 110),(R u110 Z3203 110)⟩⟩,⟨⟨(R u65 Z845 65),Z4499,Z7806,(R u65 Z845 65)⟩,⟨Z1734,Z5336,Z1734,Z1734⟩,⟨Z2661,(R Z5870 u124 124),Z2661,Z2661⟩,⟨Z3489,(R Z6992 u31 31),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3760,(R Z7262 u31 31),(R u68 Z162 68)⟩,⟨Z1166,Z4705,Z1166,Z1166⟩,⟨(R u103 Z2016 103),(R Z5492 u112 112),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u117 (R u103 Z2848 103) 117),Z6306,(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4134 u22 22) u86 86),Z7450,(R u1 Z392 1)⟩,⟨Z1337,(R (R Z5132 u22 22) u86 86),Z1337,Z1337⟩,⟨Z2226,(R Z5680 u112 112),Z2226,Z2226⟩,⟨(R u121 Z2977 121),(R Z6570 u31 31),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z644,Z4312,(R Z7687 u64 64),Z644⟩,⟨Z1496,Z5229,Z1496,Z1496⟩,⟨(R u103 Z2444 103),(R Z5808 u124 124),(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨Z3259,(R Z6873 u64 64),Z3259,Z3259⟩⟩,⟨⟨(R Z913 u86 86),(R Z4567 u106 106),(R Z7848 u64 64),(R Z913 u86 86)⟩,⟨(R u103 Z1796 103),(R Z5380 u106 106),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2691,Z6006,Z2691,Z2691⟩,⟨Z3575,Z7048,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3620,(R Z7136 u64 64),(R u1 Z17 1)⟩,⟨Z968,(R Z4612 u124 124),Z968,Z968⟩,⟨(R u68 Z1853 68),(R Z5409 u124 124),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2735 53),(R Z6100 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z212 65),Z3828,Z7340,(R u65 Z212 65)⟩,⟨(R (R Z1232 u86 86) u96 96),(R (R Z5067 u22 22) u86 86),(R (R Z1232 u86 86) u96 96),(R (R Z1232 u86 86) u96 96)⟩,⟨(R u103 Z2057 103),(R Z5547 u106 106),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2905,Z6382,Z2905,Z2905⟩⟩,⟨⟨(R u78 Z472 78),(R (R Z4168 u22 22) u86 86),(R Z7500 u64 64),(R u78 Z472 78)⟩,⟨Z1386,(R (R (R Z5162 u22 22) u86 86) u124 124),Z1386,Z1386⟩,⟨Z2256,(R Z5756 u106 106),Z2256,Z2256⟩,⟨(R u121 Z3041 121),Z6666,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u110 (R u78 Z698 78) 110),Z4367,(R Z7732 u64 64),(R u110 (R u78 Z698 78) 110)⟩,⟨(R Z1601 u96 96),Z5284,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2576,(R Z5835 u124 124),Z2576,Z2576⟩,⟨Z3353,(R Z6923 u31 31),Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z35,Z3690,Z7190,Z35⟩,⟨(R u68 Z1006 68),(R Z4650 u112 112),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 Z1907 117),Z5446,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2754 53),Z6178,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z310,Z3866,(R Z7396 u64 64),Z310⟩,⟨(R u121 Z1276 121),(R (R Z5087 u22 22) u86 86),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2125 121),Z5565,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2929 57),(R Z6458 u31 31),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z551 4),Z4206,Z7586,(R u4 Z551 4)⟩,⟨(R u32 Z1406 32),(R (R Z5178 u22 22) u86 86),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2321,(R (R Z5772 u106 106) u112 112),Z2321,Z2321⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6733,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z758,Z4418,(R Z7767 u64 64),Z758⟩,⟨(R u65 Z1689 65),(R Z5310 u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2619,(R Z5852 u112 112),Z2619,Z2619⟩,⟨Z3417,(R Z6958 u64 64),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3727,Z7238,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1129,(R Z4682 u124 124),Z1129,Z1129⟩,⟨(R u110 Z1965 110),(R Z5478 u124 124),(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨(R u53 Z2817 53),Z6246,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z3903 u22 22) u86 86),Z7434,(R u68 Z365 68)⟩,⟨Z1319,(R (R Z5107 u22 22) u86 86),Z1319,Z1319⟩,⟨Z2210,(R Z5664 u106 106),Z2210,Z2210⟩,⟨(R u121 Z2945 121),Z6515,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4275 u106 106),Z7649,(R u68 Z589 68)⟩,⟨(R Z1470 u31 31),(R Z5212 u106 106),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2404,Z5791,Z2404,Z2404⟩,⟨(R (R Z3233 u31 31) u64 64),(R Z6792 u64 64),(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩,⟨⟨Z859,Z4506,(R Z7816 u64 64),Z859⟩,⟨(R Z1760 u106 106),(R Z5353 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2666,Z5958,Z2666,Z2666⟩,⟨Z3498,(R Z7004 u31 31),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3775,(R Z7277 u64 64),(R u68 Z166 68)⟩,⟨Z1176,Z4714,Z1176,Z1176⟩,⟨(R u103 Z2023 103),(R Z5500 u124 124),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R Z2880 u64 64),Z6318,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4143 u22 22) u86 86),(R Z7455 u31 31),(R u65 Z415 65)⟩,⟨Z1341,(R (R Z5136 u22 22) u86 86),Z1341,Z1341⟩,⟨Z2233,Z5686,Z2233,Z2233⟩,⟨Z2999,(R Z6594 u31 31),Z2999,Z2999⟩⟩,⟨⟨(R u78 Z681 78),(R Z4332 u106 106),Z7692,(R u78 Z681 78)⟩,⟨Z1500,Z5249,Z1500,Z1500⟩,⟨Z2463,Z5812,Z2463,Z2463⟩,⟨Z3292,(R Z6892 u31 31),Z3292,Z3292⟩⟩,⟨⟨Z917,(R Z4576 u106 106),Z917,Z917⟩,⟨Z1805,(R Z5387 u124 124),Z1805,Z1805⟩,⟨(R Z2713 u124 124),(R Z6026 u64 64),(R Z2713 u124 124),(R Z2713 u124 124)⟩,⟨Z3585,Z7070,Z3585,Z3585⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3596,Z7079,(R u1 Z5 1)⟩,⟨Z940,(R Z4586 u106 106),Z940,Z940⟩,⟨(R u4 Z1825 4),Z5395,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2718 u124 124),Z6046,(R Z2718 u124 124),(R Z2718 u124 124)⟩⟩,⟨⟨(R u68 Z171 68),Z3784,Z7290,(R u68 Z171 68)⟩,⟨Z1181,(R Z4726 u124 124),Z1181,Z1181⟩,⟨(R u103 Z2028 103),Z5508,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2893,Z6342,Z2893,Z2893⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4154 u22 22) u86 86),Z7463,(R u65 Z427 65)⟩,⟨Z1368,(R (R (R Z5151 u22 22) u86 86) u106 106),Z1368,Z1368⟩,⟨Z2238,Z5697,Z2238,Z2238⟩,⟨(R u57 Z3010 57),Z6610,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u110 (R u78 Z687 78) 110),Z4340,Z7707,(R u110 (R u78 Z687 78) 110)⟩,⟨(R (R Z1525 u14 14) u22 22),(R Z5268 u106 106),(R (R Z1525 u14 14) u22 22),(R (R Z1525 u14 14) u22 22)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z5817 u112 112),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨(R (R (R Z3315 u96 96) u112 112) u124 124),Z6905,(R (R (R Z3315 u96 96) u112 112) u124 124),(R (R (R Z3315 u96 96) u112 112) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3641,(R Z7166 u64 64),(R u65 Z24 65)⟩,⟨(R u4 Z978 4),(R Z4622 u112 112),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1862 68),Z5417,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2740 117),Z6122,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z225,Z3835,Z7350,Z225⟩,⟨(R u57 Z1242 57),(R (R Z5074 u22 22) u86 86),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2068,Z5553,Z2068,Z2068⟩,⟨Z2910,Z6406,Z2910,Z2910⟩⟩,⟨⟨(R u15 Z512 15),(R (R (R Z4178 u22 22) u86 86) u124 124),Z7520,(R u15 Z512 15)⟩,⟨Z1391,(R (R Z5167 u22 22) u86 86),Z1391,Z1391⟩,⟨(R (R (R Z2289 u106 106) u112 112) u124 124),(R (R Z5761 u106 106) u112 112),(R (R (R Z2289 u106 106) u112 112) u124 124),(R (R (R Z2289 u106 106) u112 112) u124 124)⟩,⟨(R Z3074 u64 64),(R Z6686 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u15 Z710 15),Z4386,Z7746,(R u15 Z710 15)⟩,⟨(R u32 Z1618 32),(R Z5294 u112 112),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2599,(R (R Z5840 u112 112) u124 124),Z2599,Z2599⟩,⟨Z3373,Z6932,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3708,Z7197,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1015 68),(R (R Z4661 u112 112) u124 124),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 Z1917 117),Z5453,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2761 53),Z6202,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3876,(R Z7410 u64 64),(R u4 Z335 4)⟩,⟨Z1288,(R (R Z5094 u22 22) u86 86),Z1288,Z1288⟩,⟨Z2145,(R Z5570 u112 112),Z2145,Z2145⟩,⟨(R u121 Z2934 121),Z6482,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z561 4),Z4222,(R Z7626 u64 64),(R u4 Z561 4)⟩,⟨Z1422,(R (R Z5183 u22 22) u86 86),Z1422,Z1422⟩,⟨Z2334,(R Z5777 u106 106),Z2334,Z2334⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z6763 u64 64),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u32 Z777 32),Z4478,(R Z7788 u31 31),(R u32 Z777 32)⟩,⟨Z1706,(R Z5320 u112 112),Z1706,Z1706⟩,⟨Z2639,(R Z5860 u124 124),Z2639,Z2639⟩,⟨Z3427,(R Z6981 u64 64),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3737,(R Z7248 u31 31),(R u4 Z153 4)⟩,⟨Z1157,Z4692,Z1157,Z1157⟩,⟨(R u103 Z2007 103),Z5483,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u117 (R u103 Z2835 103) 117),Z6274,(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4124 u22 22) u86 86),Z7441,(R u68 Z373 68)⟩,⟨Z1328,(R (R (R Z5112 u22 22) u86 86) u124 124),Z1328,Z1328⟩,⟨Z2219,(R Z5670 u106 106),Z2219,Z2219⟩,⟨(R u57 Z2950 57),(R Z6534 u31 31),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u15 Z613 15),Z4294,(R Z7672 u64 64),(R u15 Z613 15)⟩,⟨Z1476,Z5217,Z1476,Z1476⟩,⟨Z2413,(R Z5797 u112 112),Z2413,Z2413⟩,⟨Z3244,Z6831,Z3244,Z3244⟩⟩,⟨⟨Z888,(R Z4556 u106 106),(R Z7832 u64 64),Z888⟩,⟨Z1765,(R Z5360 u124 124),Z1765,Z1765⟩,⟨Z2673,Z5978,Z2673,Z2673⟩,⟨Z3546,Z7028,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3613,Z7107,(R u1 Z10 1)⟩,⟨Z954,(R Z4596 u112 112),Z954,Z954⟩,⟨(R u4 Z1833 4),(R Z5401 u112 112),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2725 53),Z6062,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u1 Z176 1),Z3797,Z7296,(R u1 Z176 1)⟩,⟨(R u32 Z1191 32),(R (R Z5057 u22 22) u86 86),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2045,Z5526,Z2045,Z2045⟩,⟨Z2898,Z6354,Z2898,Z2898⟩⟩,⟨⟨Z436,(R (R Z4159 u22 22) u86 86),Z7476,Z436⟩,⟨Z1374,(R (R (R Z5155 u22 22) u86 86) u106 106),Z1374,Z1374⟩,⟨Z2242,Z5704,Z2242,Z2242⟩,⟨(R u57 Z3014 57),Z6630,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u110 (R u78 Z691 78) 110),Z4347,Z7718,(R u110 (R u78 Z691 78) 110)⟩,⟨(R u78 Z1545 78),(R Z5273 u106 106),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5823,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3323,Z6909,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3647,Z7176,(R u65 Z28 65)⟩,⟨(R u4 Z986 4),Z4632,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1871,(R Z5424 u112 112),Z1871,Z1871⟩,⟨(R u117 Z2745 117),Z6142,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R (R Z253 u14 14) u22 22),Z3858,(R Z7365 u31 31),(R (R Z253 u14 14) u22 22)⟩,⟨(R u57 Z1253 57),(R (R Z5080 u22 22) u86 86),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u57 Z2086 57),Z5557,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2918 57),Z6422,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z540 u79 79),(R (R Z4185 u22 22) u86 86),(R Z7551 u64 64),(R Z540 u79 79)⟩,⟨(R u32 Z1395 32),(R (R Z5171 u22 22) u86 86),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R (R Z2293 u112 112) u124 124),(R (R Z5765 u106 106) u124 124),(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨(R Z3078 u64 64),(R Z6710 u64 64),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u15 Z718 15),(R Z4394 u112 112),(R Z7753 u64 64),(R u15 Z718 15)⟩,⟨(R (R u32 (R Z1629 u31 31) 32) u64 64),Z5299,(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R u32 (R Z1629 u31 31) 32) u64 64)⟩,⟨Z2606,(R Z5845 u112 112),Z2606,Z2606⟩,⟨Z3380,(R Z6937 u31 31),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z88,Z3715,Z7212,Z88⟩,⟨(R u53 Z1043 53),(R Z4670 u112 112),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R Z1948 u46 46),(R Z5468 u106 106),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2784 117),Z6222,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z345 4),Z3880,Z7423,(R u4 Z345 4)⟩,⟨Z1300,(R (R Z5098 u22 22) u86 86),Z1300,Z1300⟩,⟨(R Z2161 u46 46),Z5580,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z2938 121),Z6494,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4242 u124 124),Z7638,(R u68 Z574 68)⟩,⟨(R (R Z1443 u96 96) u124 124),(R (R (R Z5187 u22 22) u86 86) u124 124),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨(R u110 Z2382 110),(R Z5782 u106 106),(R u110 Z2382 110),(R u110 Z2382 110)⟩,⟨(R u110 Z3198 110),Z6779,(R u110 Z3198 110),(R u110 Z3198 110)⟩⟩,⟨⟨(R u1 Z814 1),Z4494,(R (R Z7796 u31 31) u64 64),(R u1 Z814 1)⟩,⟨Z1723,Z5326,Z1723,Z1723⟩,⟨Z2658,(R Z5866 u124 124),Z2658,Z2658⟩,⟨Z3465,Z6989,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3756,(R Z7256 u64 64),(R u4 Z158 4)⟩,⟨Z1163,(R Z4700 u124 124),Z1163,Z1163⟩,⟨(R u103 Z2012 103),Z5487,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u117 Z2845 117),Z6294,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z384,(R (R Z4131 u22 22) u86 86),Z7445,Z384⟩,⟨Z1334,(R (R Z5129 u22 22) u86 86),Z1334,Z1334⟩,⟨Z2223,(R Z5677 u124 124),Z2223,Z2223⟩,⟨(R u57 Z2954 57),Z6562,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u78 Z633 78),(R Z4303 u124 124),Z7679,(R u78 Z633 78)⟩,⟨Z1487,(R Z5225 u106 106),Z1487,Z1487⟩,⟨(R u103 Z2438 103),(R Z5801 u112 112),(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨Z3256,(R Z6847 u64 64),Z3256,Z3256⟩⟩,⟨⟨Z899,(R (R Z4563 u106 106) u112 112),(R Z7841 u64 64),Z899⟩,⟨Z1789,(R Z5376 u106 106),Z1789,Z1789⟩,⟨Z2680,(R Z5994 u31 31),Z2680,Z2680⟩,⟨Z3570,Z7038,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3617,Z7123,(R u1 Z14 1)⟩,⟨Z964,Z4602,Z964,Z964⟩,⟨(R u4 Z1838 4),(R Z5405 u124 124),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2729 53),Z6082,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z206 65),Z3823,Z7304,(R u65 Z206 65)⟩,⟨Z1218,(R (R Z5064 u22 22) u86 86),Z1218,Z1218⟩,⟨(R Z2053 u39 39),Z5531,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2902,Z6370,Z2902,Z2902⟩⟩,⟨⟨(R Z462 u14 14),(R (R (R Z4164 u22 22) u86 86) u112 112),(R Z7482 u64 64),(R Z462 u14 14)⟩,⟨Z1379,(R (R Z5159 u22 22) u86 86),Z1379,Z1379⟩,⟨Z2253,(R Z5753 u106 106),Z2253,Z2253⟩,⟨(R u121 Z3038 121),(R Z6650 u64 64),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u78 Z695 78),(R Z4360 u124 124),Z7725,(R u78 Z695 78)⟩,⟨Z1594,Z5281,Z1594,Z1594⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5831,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3341,Z6917,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3674,Z7185,(R u65 Z32 65)⟩,⟨(R u68 Z999 68),Z4642,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 (R u103 Z1900 103) 117),Z5429,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u117 Z2751 117),(R Z6166 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z277 u86 86),Z3862,Z7389,(R Z277 u86 86)⟩,⟨(R u121 Z1270 121),(R (R Z5084 u22 22) u86 86),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2102 57),Z5562,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2926 57),(R Z6446 u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z545 u79 79),Z4190,Z7567,(R Z545 u79 79)⟩,⟨(R u32 Z1401 32),(R (R (R (R Z5175 u22 22) u86 86) u112 112) u124 124),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R Z2318 u46 46),(R (R Z5769 u106 106) u112 112),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6719,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R (R u15 Z728 15) u31 31),(R Z4410 u124 124),Z7760,(R (R u15 Z728 15) u31 31)⟩,⟨(R u1 Z1663 1),Z5305,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2610,(R Z5849 u112 112),Z2610,Z2610⟩,⟨Z3412,(R Z6945 u64 64),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3722,(R Z7229 u31 31),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1067 117),Z4678,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u110 Z1961 110),(R Z5474 u112 112),(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨(R u53 Z2807 53),(R Z6232 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z352 4),Z3884,Z7429,(R u4 Z352 4)⟩,⟨Z1311,(R (R Z5103 u22 22) u86 86),Z1311,Z1311⟩,⟨Z2196,(R Z5584 u124 124),Z2196,Z2196⟩,⟨(R u121 Z2942 121),Z6510,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z583 68),Z4254,(R Z7643 u31 31),(R u68 Z583 68)⟩,⟨Z1447,(R (R (R Z5191 u22 22) u86 86) u124 124),Z1447,Z1447⟩,⟨(R (R u110 (R Z2395 u106 106) 110) u112 112),(R (R Z5786 u106 106) u124 124),(R (R u110 (R Z2395 u106 106) 110) u112 112),(R (R u110 (R Z2395 u106 106) 110) u112 112)⟩,⟨Z3206,(R Z6784 u31 31),Z3206,Z3206⟩⟩,⟨⟨(R u65 Z849 65),Z4500,Z7809,(R u65 Z849 65)⟩,⟨Z1735,(R Z5337 u124 124),Z1735,Z1735⟩,⟨Z2662,Z5871,Z2662,Z2662⟩,⟨Z3491,Z6998,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3761,(R (R Z7264 u31 31) u64 64),(R u68 Z163 68)⟩,⟨Z1167,Z4706,Z1167,Z1167⟩,⟨(R u103 Z2018 103),(R Z5493 u112 112),(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨Z2859,Z6310,Z2859,Z2859⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4135 u22 22) u86 86),(R Z7452 u64 64),(R u1 Z398 1)⟩,⟨Z1338,(R (R Z5133 u22 22) u86 86),Z1338,Z1338⟩,⟨Z2228,Z5683,Z2228,Z2228⟩,⟨(R u121 Z2979 121),(R Z6578 u31 31),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z645,Z4314,(R Z7688 u31 31),Z645⟩,⟨Z1497,Z5231,Z1497,Z1497⟩,⟨(R (R Z2450 u79 79) u112 112),Z5809,(R (R Z2450 u79 79) u112 112),(R (R Z2450 u79 79) u112 112)⟩,⟨Z3260,Z6876,Z3260,Z3260⟩⟩,⟨⟨Z914,(R Z4568 u106 106),(R Z7852 u64 64),Z914⟩,⟨Z1799,(R Z5381 u106 106),Z1799,Z1799⟩,⟨Z2692,Z6010,Z2692,Z2692⟩,⟨Z3577,(R Z7052 u64 64),Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3621,Z7158,(R u1 Z18 1)⟩,⟨Z969,Z4614,Z969,Z969⟩,⟨(R u68 Z1854 68),Z5411,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2736 53),Z6102,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z213 65),Z3829,(R Z7342 u64 64),(R u65 Z213 65)⟩,⟨(R Z1233 u96 96),(R (R (R Z5070 u22 22) u86 86) u124 124),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u103 Z2059 103),(R (R Z5548 u106 106) u124 124),(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2906,Z6390,Z2906,Z2906⟩⟩,⟨⟨(R u78 Z478 78),(R (R Z4170 u22 22) u86 86),Z7501,(R u78 Z478 78)⟩,⟨Z1387,(R (R Z5163 u22 22) u86 86),Z1387,Z1387⟩,⟨Z2258,(R Z5757 u106 106),Z2258,Z2258⟩,⟨(R Z3050 u124 124),(R Z6670 u64 64),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u78 Z699 78),Z4368,(R Z7736 u31 31),(R u78 Z699 78)⟩,⟨(R (R Z1602 u79 79) u96 96),Z5286,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2581,(R Z5836 u124 124),Z2581,Z2581⟩,⟨Z3355,Z6924,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3691,Z7191,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1008 68),(R Z4651 u112 112),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 (R u103 Z1909 103) 117),Z5448,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u53 Z2755 53),Z6182,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u103 Z317 103),Z3868,(R Z7397 u64 64),(R u103 Z317 103)⟩,⟨(R u121 Z1277 121),(R (R Z5088 u22 22) u86 86),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2126 121),(R Z5566 u112 112),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2930 121),Z6462,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4214 u106 106),(R Z7587 u64 64),(R u4 Z554 4)⟩,⟨(R u32 Z1407 32),(R (R Z5179 u22 22) u86 86),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u110 Z2322 110),(R (R Z5773 u106 106) u112 112),(R u110 Z2322 110),(R u110 Z2322 110)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6734,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),Z4419,(R Z7768 u64 64),(R u32 (R u15 Z764 15) 32)⟩,⟨(R u65 Z1692 65),Z5313,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2623,Z5855,Z2623,Z2623⟩,⟨Z3418,(R Z6970 u64 64),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3729,(R Z7239 u31 31),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1135,(R Z4683 u124 124),Z1135,Z1135⟩,⟨(R u110 Z1968 110),Z5479,(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R u53 Z2819 53),Z6254,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z366 68),(R Z3935 u106 106),(R Z7435 u31 31),(R u68 Z366 68)⟩,⟨Z1322,(R (R (R Z5108 u22 22) u86 86) u112 112),Z1322,Z1322⟩,⟨Z2212,(R (R Z5665 u106 106) u112 112),Z2212,Z2212⟩,⟨Z2946,Z6526,Z2946,Z2946⟩⟩,⟨⟨(R u68 Z590 68),(R Z4276 u106 106),(R Z7651 u64 64),(R u68 Z590 68)⟩,⟨(R Z1471 u31 31),Z5213,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u15 Z2405 15),(R Z5793 u124 124),(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨(R (R Z3234 u31 31) u64 64),Z6818,(R (R Z3234 u31 31) u64 64),(R (R Z3234 u31 31) u64 64)⟩⟩,⟨⟨Z864,Z4508,(R Z7817 u64 64),Z864⟩,⟨Z1761,Z5355,Z1761,Z1761⟩,⟨Z2667,Z5962,Z2667,Z2667⟩,⟨Z3500,(R (R Z7008 u31 31) u64 64),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3776,Z7280,(R u68 Z167 68)⟩,⟨Z1177,Z4717,Z1177,Z1177⟩,⟨(R u103 Z2024 103),Z5501,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R Z2881 u64 64),Z6322,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4150 u22 22) u86 86) u106 106),(R Z7456 u31 31),(R u65 Z418 65)⟩,⟨Z1349,(R (R Z5137 u22 22) u86 86),Z1349,Z1349⟩,⟨Z2234,(R Z5688 u112 112),Z2234,Z2234⟩,⟨(R u57 Z3000 57),(R (R Z6598 u31 31) u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u110 (R u78 Z682 78) 110),Z4334,Z7694,(R u110 (R u78 Z682 78) 110)⟩,⟨(R u32 Z1501 32),Z5250,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2472,Z5813,Z2472,Z2472⟩,⟨(R (R Z3311 u112 112) u124 124),Z6898,(R (R Z3311 u112 112) u124 124),(R (R Z3311 u112 112) u124 124)⟩⟩,⟨⟨Z924,(R (R Z4578 u106 106) u124 124),Z924,Z924⟩,⟨(R u103 Z1808 103),Z5389,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R Z2714 u124 124),Z6030,(R Z2714 u124 124),(R Z2714 u124 124)⟩,⟨Z3589,Z7071,Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3601,(R Z7081 u64 64),(R u1 Z7 1)⟩,⟨Z941,(R Z4588 u106 106),Z941,Z941⟩,⟨(R u4 Z1827 4),Z5396,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2721 53),Z6050,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u68 Z172 68),Z3787,(R Z7291 u64 64),(R u68 Z172 68)⟩,⟨Z1182,(R Z4728 u124 124),Z1182,Z1182⟩,⟨(R u103 Z2029 103),(R Z5522 u106 106),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2895,(R Z6346 u64 64),Z2895,Z2895⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4155 u22 22) u86 86),Z7465,(R u65 Z428 65)⟩,⟨Z1370,(R (R (R Z5152 u22 22) u86 86) u106 106),Z1370,Z1370⟩,⟨Z2239,Z5700,Z2239,Z2239⟩,⟨(R u57 Z3011 57),Z6618,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u110 (R u78 Z688 78) 110),(R Z4344 u112 112),Z7710,(R u110 (R u78 Z688 78) 110)⟩,⟨(R u78 Z1532 78),(R Z5269 u106 106),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R Z2479 u64 64),(R Z5819 u112 112),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨(R (R (R Z3316 u96 96) u112 112) u124 124),Z6906,(R (R (R Z3316 u96 96) u112 112) u124 124),(R (R (R Z3316 u96 96) u112 112) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3642,(R Z7171 u64 64),(R u65 Z25 65)⟩,⟨(R u4 Z980 4),(R Z4624 u112 112),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1863 68),(R Z5421 u106 106),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2741 117),Z6126,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z228,Z3837,(R Z7352 u64 64),Z228⟩,⟨(R u57 Z1245 57),(R (R Z5076 u22 22) u86 86),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2072,Z5554,Z2072,Z2072⟩,⟨Z2911,Z6410,Z2911,Z2911⟩⟩,⟨⟨Z517,(R (R Z4181 u22 22) u86 86),(R Z7521 u64 64),Z517⟩,⟨Z1392,(R (R Z5168 u22 22) u86 86),Z1392,Z1392⟩,⟨(R (R Z2290 u106 106) u112 112),(R Z5762 u106 106),(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨(R Z3075 u64 64),(R Z6687 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u15 Z712 15),Z4390,(R Z7747 u64 64),(R u15 Z712 15)⟩,⟨(R u32 Z1620 32),(R (R Z5295 u112 112) u124 124),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2600,(R Z5842 u112 112),Z2600,Z2600⟩,⟨Z3375,Z6934,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3710,Z7199,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1016 68),(R (R Z4662 u112 112) u124 124),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1924,(R Z5465 u106 106),Z1924,Z1924⟩,⟨(R u117 Z2780 117),Z6206,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u4 Z339 4),Z3877,Z7413,(R u4 Z339 4)⟩,⟨Z1291,(R (R (R Z5095 u22 22) u86 86) u112 112),Z1291,Z1291⟩,⟨Z2151,(R Z5571 u112 112),Z2151,Z2151⟩,⟨(R u121 Z2935 121),Z6486,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4226 u112 112),Z7633,(R u4 Z563 4)⟩,⟨Z1423,(R (R (R Z5184 u22 22) u86 86) u124 124),Z1423,Z1423⟩,⟨Z2336,(R Z5779 u106 106),Z2336,Z2336⟩,⟨(R (R Z3182 u46 46) u64 64),Z6764,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u32 Z778 32),Z4480,(R Z7789 u31 31),(R u32 Z778 32)⟩,⟨Z1712,Z5323,Z1712,Z1712⟩,⟨Z2646,(R Z5861 u124 124),Z2646,Z2646⟩,⟨Z3430,Z6982,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3738,Z7250,(R u4 Z154 4)⟩,⟨Z1158,Z4694,Z1158,Z1158⟩,⟨(R u103 Z2008 103),Z5484,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u117 Z2836 117),Z6286,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4126 u22 22) u86 86),Z7442,(R u68 Z377 68)⟩,⟨Z1329,(R (R Z5113 u22 22) u86 86),Z1329,Z1329⟩,⟨Z2220,(R Z5671 u106 106),Z2220,Z2220⟩,⟨(R u57 Z2951 57),Z6538,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u15 Z615 15),Z4296,Z7673,(R u15 Z615 15)⟩,⟨Z1478,Z5218,Z1478,Z1478⟩,⟨(R u15 Z2414 15),(R Z5798 u112 112),(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3245,Z6833,Z3245,Z3245⟩⟩,⟨⟨(R Z889 u22 22),(R Z4558 u106 106),Z7834,(R Z889 u22 22)⟩,⟨Z1773,Z5361,Z1773,Z1773⟩,⟨Z2674,Z5982,Z2674,Z2674⟩,⟨Z3547,(R Z7030 u64 64),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3614,Z7108,(R u1 Z11 1)⟩,⟨Z956,Z4598,Z956,Z956⟩,⟨(R u4 Z1834 4),(R Z5402 u112 112),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2726 53),Z6070,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u1 Z180 1),Z3799,(R Z7298 u31 31),(R u1 Z180 1)⟩,⟨(R u32 Z1200 32),(R (R Z5059 u22 22) u86 86),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2046,Z5528,Z2046,Z2046⟩,⟨Z2899,Z6358,Z2899,Z2899⟩⟩,⟨⟨Z440,(R (R (R Z4161 u22 22) u86 86) u112 112),(R Z7478 u64 64),Z440⟩,⟨Z1375,(R (R (R Z5156 u22 22) u86 86) u106 106),Z1375,Z1375⟩,⟨Z2243,(R Z5705 u124 124),Z2243,Z2243⟩,⟨(R u57 Z3015 57),Z6634,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u78 Z692 78),Z4354,Z7720,(R u78 Z692 78)⟩,⟨(R (R Z1548 u86 86) u96 96),(R (R Z5274 u106 106) u124 124),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z5824,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3331,Z6912,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3649,Z7177,(R u65 Z29 65)⟩,⟨(R u4 Z987 4),Z4634,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u53 Z1879 53),Z5425,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2747 117),Z6146,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R (R Z254 u14 14) u22 22),Z3859,(R (R Z7369 u31 31) u64 64),(R (R Z254 u14 14) u22 22)⟩,⟨(R u57 Z1254 57),(R (R (R Z5081 u22 22) u86 86) u112 112),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u57 Z2089 57),Z5558,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2920 57),Z6426,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R Z541 u79 79),(R (R Z4186 u22 22) u86 86),Z7559,(R Z541 u79 79)⟩,⟨Z1398,(R (R (R Z5172 u22 22) u86 86) u112 112),Z1398,Z1398⟩,⟨(R (R (R Z2294 u106 106) u112 112) u124 124),(R Z5766 u106 106),(R (R (R Z2294 u106 106) u112 112) u124 124),(R (R (R Z2294 u106 106) u112 112) u124 124)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6715,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u15 Z720 15),(R Z4396 u112 112),Z7754,(R u15 Z720 15)⟩,⟨(R (R u32 (R Z1630 u31 31) 32) u64 64),(R Z5300 u124 124),(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R u32 (R Z1630 u31 31) 32) u64 64)⟩,⟨Z2607,(R Z5846 u112 112),Z2607,Z2607⟩,⟨Z3382,Z6938,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3716,Z7224,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1062 117),(R Z4672 u112 112),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z1949 u46 46),(R (R Z5470 u106 106) u124 124),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2785 117),Z6224,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z346 4),Z3881,Z7424,(R u4 Z346 4)⟩,⟨Z1302,(R (R (R Z5099 u22 22) u86 86) u124 124),Z1302,Z1302⟩,⟨(R Z2162 u46 46),(R Z5581 u124 124),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 Z2939 121),(R Z6498 u31 31),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4243 u124 124),Z7640,(R u68 Z577 68)⟩,⟨(R Z1444 u124 124),(R (R Z5188 u22 22) u86 86),(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨(R u110 (R u78 Z2383 78) 110),(R (R Z5783 u106 106) u124 124),(R u110 (R u78 Z2383 78) 110),(R u110 (R u78 Z2383 78) 110)⟩,⟨Z3199,Z6781,Z3199,Z3199⟩⟩,⟨⟨(R u65 Z840 65),Z4496,(R Z7802 u64 64),(R u65 Z840 65)⟩,⟨Z1726,Z5331,Z1726,Z1726⟩,⟨Z2659,Z5868,Z2659,Z2659⟩,⟨Z3467,Z6990,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3758,(R Z7259 u31 31),(R u68 Z160 68)⟩,⟨Z1164,Z4702,Z1164,Z1164⟩,⟨(R u103 Z2013 103),(R Z5490 u112 112),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u117 (R u103 Z2846 103) 117),Z6298,(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨Z387,(R (R Z4132 u22 22) u86 86),Z7447,Z387⟩,⟨Z1335,(R (R Z5130 u22 22) u86 86),Z1335,Z1335⟩,⟨Z2224,Z5678,Z2224,Z2224⟩,⟨(R u57 Z2955 57),(R Z6566 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u78 Z634 78),Z4306,(R Z7681 u64 64),(R u78 Z634 78)⟩,⟨Z1490,Z5227,Z1490,Z1490⟩,⟨Z2439,Z5802,Z2439,Z2439⟩,⟨Z3257,(R (R Z6855 u31 31) u64 64),Z3257,Z3257⟩⟩,⟨⟨Z905,(R (R Z4564 u106 106) u112 112),(R Z7842 u64 64),Z905⟩,⟨(R Z1790 u39 39),(R Z5378 u106 106),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2681,Z5998,Z2681,Z2681⟩,⟨Z3572,Z7042,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3618,Z7126,(R u1 Z15 1)⟩,⟨Z966,Z4604,Z966,Z966⟩,⟨(R u68 Z1848 68),Z5407,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2731 53),Z6094,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z207 65),Z3826,(R Z7306 u64 64),(R u65 Z207 65)⟩,⟨(R (R Z1229 u86 86) u96 96),(R (R Z5065 u22 22) u86 86),(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨(R Z2055 u39 39),(R Z5542 u106 106),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2903,Z6374,Z2903,Z2903⟩⟩,⟨⟨Z464,(R (R Z4166 u22 22) u86 86),(R Z7487 u64 64),Z464⟩,⟨Z1381,(R (R Z5160 u22 22) u86 86),Z1381,Z1381⟩,⟨Z2254,(R (R Z5754 u106 106) u112 112),Z2254,Z2254⟩,⟨(R u121 Z3039 121),Z6654,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u110 (R u78 Z696 78) 110),Z4362,(R Z7726 u64 64),(R u110 (R u78 Z696 78) 110)⟩,⟨Z1597,(R Z5282 u124 124),Z1597,Z1597⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5832 u124 124),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3351,Z6920,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3675,(R Z7187 u64 64),(R u65 Z33 65)⟩,⟨(R u68 Z1002 68),Z4644,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1903 117),(R Z5444 u106 106),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2752 117),Z6170,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z281,Z3863,Z7390,Z281⟩,⟨(R u121 Z1271 121),(R (R (R Z5085 u22 22) u86 86) u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2121 121),(R Z5563 u124 124),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2927 57),Z6450,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z546,Z4194,Z7576,Z546⟩,⟨Z1403,(R (R (R Z5176 u22 22) u86 86) u112 112),Z1403,Z1403⟩,⟨(R Z2319 u46 46),(R (R Z5770 u106 106) u112 112),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6728,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R (R u15 Z729 15) u31 31),Z4414,(R Z7762 u64 64),(R (R u15 Z729 15) u31 31)⟩,⟨(R u1 Z1666 1),(R Z5307 u124 124),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2611,(R (R Z5850 u112 112) u124 124),Z2611,Z2611⟩,⟨Z3413,Z6948,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3724,Z7235,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1069 117),Z4679,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1962,Z5475,Z1962,Z1962⟩,⟨(R u53 Z2808 53),Z6234,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3885,Z7431,(R u4 Z353 4)⟩,⟨Z1316,(R (R (R Z5105 u22 22) u86 86) u106 106),Z1316,Z1316⟩,⟨Z2198,Z5586,Z2198,Z2198⟩,⟨(R u121 Z2943 121),Z6513,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4256,Z7646,(R u68 Z586 68)⟩,⟨Z1453,(R (R Z5192 u22 22) u86 86),Z1453,Z1453⟩,⟨Z2401,(R Z5788 u106 106),Z2401,Z2401⟩,⟨Z3211,Z6787,Z3211,Z3211⟩⟩,⟨⟨(R u65 Z851 65),(R Z4502 u124 124),Z7810,(R u65 Z851 65)⟩,⟨Z1736,Z5338,Z1736,Z1736⟩,⟨Z2663,(R Z5872 u124 124),Z2663,Z2663⟩,⟨Z3493,(R Z7000 u64 64),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3762,Z7269,(R u68 Z164 68)⟩,⟨Z1169,Z4707,Z1169,Z1169⟩,⟨(R u103 Z2021 103),Z5494,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2869,(R Z6314 u31 31),Z2869,Z2869⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4141 u22 22) u86 86),(R Z7453 u31 31),(R u1 Z401 1)⟩,⟨Z1339,(R (R Z5134 u22 22) u86 86),Z1339,Z1339⟩,⟨Z2230,(R Z5684 u124 124),Z2230,Z2230⟩,⟨(R u121 Z2981 121),(R Z6582 u31 31),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z651 u79 79),Z4324,Z7689,(R Z651 u79 79)⟩,⟨Z1498,(R Z5232 u124 124),Z1498,Z1498⟩,⟨Z2459,Z5810,Z2459,Z2459⟩,⟨Z3261,(R Z6877 u64 64),Z3261,Z3261⟩⟩,⟨⟨(R Z915 u86 86),(R Z4572 u106 106),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u103 Z1802 103),Z5382,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2693,Z6018,Z2693,Z2693⟩,⟨Z3579,Z7053,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3633,Z7160,(R u65 Z20 65)⟩,⟨Z970,Z4616,Z970,Z970⟩,⟨(R u68 Z1857 68),(R Z5412 u124 124),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2737 117),Z6110,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z214 65),Z3830,Z7343,(R u65 Z214 65)⟩,⟨(R (R Z1234 u86 86) u96 96),(R (R Z5071 u22 22) u86 86),(R (R Z1234 u86 86) u96 96),(R (R Z1234 u86 86) u96 96)⟩,⟨(R u103 Z2060 103),(R Z5549 u106 106),(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨Z2907,Z6394,Z2907,Z2907⟩⟩,⟨⟨(R Z490 u106 106),(R (R Z4174 u22 22) u86 86),Z7502,(R Z490 u106 106)⟩,⟨Z1388,(R (R Z5164 u22 22) u86 86),Z1388,Z1388⟩,⟨Z2264,(R (R Z5758 u106 106) u124 124),Z2264,Z2264⟩,⟨Z3060,Z6678,Z3060,Z3060⟩⟩,⟨⟨(R u15 Z706 15),Z4376,(R Z7739 u31 31),(R u15 Z706 15)⟩,⟨(R (R Z1603 u79 79) u96 96),Z5287,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2582,Z5837,Z2582,Z2582⟩,⟨Z3357,Z6925,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3692,Z7192,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1010 68),(R Z4652 u112 112),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 (R u103 Z1911 103) 117),Z5449,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u53 Z2756 53),Z6186,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u103 Z323 103),Z3873,Z7399,(R u103 Z323 103)⟩,⟨(R u121 Z1279 121),(R (R Z5090 u22 22) u86 86),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2128 121),(R Z5567 u112 112),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2931 121),Z6466,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4216 u106 106),(R Z7596 u64 64),(R u4 Z555 4)⟩,⟨(R u32 Z1412 32),(R (R (R Z5180 u22 22) u86 86) u124 124),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u110 Z2325 110),(R Z5774 u106 106),(R u110 Z2325 110),(R u110 Z2325 110)⟩,⟨Z3158,Z6748,Z3158,Z3158⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z4420,(R Z7782 u31 31),(R u32 (R u15 Z766 15) 32)⟩,⟨(R u65 Z1694 65),(R Z5317 u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2634,Z5856,Z2634,Z2634⟩,⟨Z3420,Z6972,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3732,Z7243,(R u4 Z145 4)⟩,⟨(R Z1153 u31 31),(R Z4684 u124 124),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z1973,Z5480,Z1973,Z1973⟩,⟨(R u53 Z2821 53),(R Z6258 u31 31),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z367 68),Z3939,Z7436,(R u68 Z367 68)⟩,⟨Z1325,(R (R Z5109 u22 22) u86 86),Z1325,Z1325⟩,⟨Z2213,(R Z5666 u106 106),Z2213,Z2213⟩,⟨(R u57 Z2947 57),(R Z6529 u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4282,(R Z7655 u31 31),(R u68 Z592 68)⟩,⟨Z1472,Z5214,Z1472,Z1472⟩,⟨Z2407,Z5794,Z2407,Z2407⟩,⟨(R (R Z3235 u31 31) u64 64),Z6823,(R (R Z3235 u31 31) u64 64),(R (R Z3235 u31 31) u64 64)⟩⟩,⟨⟨Z873,Z4510,Z7825,Z873⟩,⟨(R Z1762 u106 106),(R Z5356 u112 112),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2668,Z5966,Z2668,Z2668⟩,⟨Z3501,(R Z7015 u64 64),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3778,(R Z7282 u64 64),(R u68 Z168 68)⟩,⟨Z1178,Z4719,Z1178,Z1178⟩,⟨(R u103 Z2025 103),(R Z5503 u124 124),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R Z2883 u64 64),Z6326,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4151 u22 22) u86 86) u106 106),(R Z7458 u31 31),(R u65 Z421 65)⟩,⟨(R Z1363 u31 31),(R (R (R Z5148 u22 22) u86 86) u106 106),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2235,(R Z5689 u112 112),Z2235,Z2235⟩,⟨(R u57 Z3001 57),(R (R Z6600 u31 31) u64 64),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u78 Z683 78),Z4335,(R Z7696 u64 64),(R u78 Z683 78)⟩,⟨(R u32 Z1504 32),Z5254,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z5814 u124 124),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨(R (R Z3312 u96 96) u124 124),(R Z6900 u64 64),(R (R Z3312 u96 96) u124 124),(R (R Z3312 u96 96) u124 124)⟩⟩,⟨⟨Z932,(R (R Z4579 u106 106) u124 124),Z932,Z932⟩,⟨Z1815,(R Z5390 u112 112),Z1815,Z1815⟩,⟨Z2715,Z6034,Z2715,Z2715⟩,⟨Z3591,(R Z7073 u31 31),Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3602,Z7083,(R u1 Z8 1)⟩,⟨Z942,Z4592,Z942,Z942⟩,⟨(R u4 Z1828 4),(R Z5397 u112 112),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2722 53),Z6054,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u68 Z173 68),Z3789,(R Z7292 u64 64),(R u68 Z173 68)⟩,⟨(R u32 Z1187 32),Z4730,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2030,Z5523,Z2030,Z2030⟩,⟨Z2896,(R Z6348 u64 64),Z2896,Z2896⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4157 u22 22) u86 86),(R Z7467 u64 64),(R u65 Z430 65)⟩,⟨Z1372,(R (R (R Z5153 u22 22) u86 86) u106 106),Z1372,Z1372⟩,⟨Z2240,Z5701,Z2240,Z2240⟩,⟨(R u57 Z3012 57),Z6622,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u78 Z689 78),Z4345,(R Z7711 u64 64),(R u78 Z689 78)⟩,⟨Z1533,(R (R Z5270 u106 106) u112 112),Z1533,Z1533⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z5821 u112 112),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3317,Z6907,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3644,Z7173,(R u65 Z26 65)⟩,⟨(R u4 Z982 4),Z4626,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1864 68),Z5422,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2742 117),Z6130,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R (R Z249 u14 14) u22 22),Z3840,(R Z7361 u64 64),(R (R Z249 u14 14) u22 22)⟩,⟨(R u57 Z1248 57),(R (R (R Z5078 u22 22) u86 86) u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2082 u112 112),Z5555,(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R u57 Z2914 57),(R Z6414 u31 31),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z529,(R (R Z4182 u22 22) u86 86),Z7528,Z529⟩,⟨Z1393,(R (R (R Z5169 u22 22) u86 86) u124 124),Z1393,Z1393⟩,⟨(R (R (R Z2291 u106 106) u112 112) u124 124),(R Z5763 u106 106),(R (R (R Z2291 u106 106) u112 112) u124 124),(R (R (R Z2291 u106 106) u112 112) u124 124)⟩,⟨Z3076,Z6702,Z3076,Z3076⟩⟩,⟨⟨(R u15 Z714 15),Z4392,Z7749,(R u15 Z714 15)⟩,⟨(R u32 Z1623 32),(R Z5296 u112 112),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2601,(R Z5843 u112 112),Z2601,Z2601⟩,⟨Z3376,Z6935,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3712,(R Z7201 u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1023,(R Z4666 u112 112),Z1023,Z1023⟩,⟨Z1937,(R (R Z5466 u106 106) u112 112),Z1937,Z1937⟩,⟨(R u117 Z2781 117),Z6210,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u4 Z340 4),Z3878,(R Z7414 u31 31),(R u4 Z340 4)⟩,⟨Z1296,(R (R Z5096 u22 22) u86 86),Z1296,Z1296⟩,⟨(R Z2157 u46 46),Z5577,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z2936 121),(R Z6490 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z564 4),Z4230,(R Z7634 u31 31),(R u4 Z564 4)⟩,⟨(R Z1441 u96 96),(R (R Z5185 u22 22) u86 86),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2339,(R (R Z5780 u106 106) u124 124),Z2339,Z2339⟩,⟨(R Z3183 u46 46),(R Z6770 u31 31),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R (R (R Z809 u79 79) u96 96) u112 112),Z4482,(R (R Z7790 u31 31) u64 64),(R (R (R Z809 u79 79) u96 96) u112 112)⟩,⟨Z1717,(R Z5324 u124 124),Z1717,Z1717⟩,⟨Z2648,Z5864,Z2648,Z2648⟩,⟨Z3460,(R Z6983 u31 31),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3739,Z7252,(R u4 Z156 4)⟩,⟨Z1160,Z4696,Z1160,Z1160⟩,⟨(R u103 Z2010 103),(R Z5485 u124 124),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u117 Z2843 117),(R Z6290 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4129 u22 22) u86 86),(R Z7443 u64 64),(R u68 Z378 68)⟩,⟨Z1330,(R (R Z5114 u22 22) u86 86),Z1330,Z1330⟩,⟨Z2221,Z5672,Z2221,Z2221⟩,⟨(R u57 Z2952 57),Z6546,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u78 Z631 78),Z4298,Z7675,(R u78 Z631 78)⟩,⟨Z1484,(R Z5219 u124 124),Z1484,Z1484⟩,⟨(R u15 Z2417 15),(R (R Z5799 u112 112) u124 124),(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3246,Z6837,Z3246,Z3246⟩⟩,⟨⟨(R Z890 u22 22),(R Z4560 u106 106),Z7835,(R Z890 u22 22)⟩,⟨(R Z1787 u39 39),Z5362,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2675,Z5986,Z2675,Z2675⟩,⟨Z3550,(R Z7035 u64 64),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3615,(R Z7117 u64 64),(R u1 Z12 1)⟩,⟨Z958,Z4599,Z958,Z958⟩,⟨(R u4 Z1836 4),Z5403,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2727 53),Z6074,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u1 Z193 1),Z3801,Z7299,(R u1 Z193 1)⟩,⟨(R u32 Z1202 32),(R (R Z5061 u22 22) u86 86),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2050,(R Z5529 u124 124),Z2050,Z2050⟩,⟨Z2900,Z6362,Z2900,Z2900⟩⟩,⟨⟨Z456,(R (R (R Z4162 u22 22) u86 86) u112 112),Z7480,Z456⟩,⟨Z1377,(R (R Z5157 u22 22) u86 86),Z1377,Z1377⟩,⟨Z2245,(R Z5706 u124 124),Z2245,Z2245⟩,⟨(R u121 Z3036 121),Z6642,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u110 (R u78 Z693 78) 110),(R Z4358 u124 124),(R Z7722 u64 64),(R u110 (R u78 Z693 78) 110)⟩,⟨Z1590,(R Z5275 u106 106),Z1590,Z1590⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5827,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3337,Z6914,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3651,(R Z7179 u31 31),(R u65 Z30 65)⟩,⟨(R u4 Z989 4),(R Z4638 u124 124),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u53 Z1888 53),Z5427,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2748 117),Z6150,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u78 Z263 78),Z3860,(R Z7376 u64 64),(R u78 Z263 78)⟩,⟨(R u121 Z1265 121),(R (R Z5082 u22 22) u86 86),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u57 Z2095 57),(R Z5559 u112 112),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2921 57),Z6430,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z543,(R (R Z4187 u22 22) u86 86),(R Z7560 u64 64),Z543⟩,⟨(R u32 Z1399 32),(R (R (R Z5173 u22 22) u86 86) u112 112),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2295,(R Z5767 u106 106),Z2295,Z2295⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6716,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u15 Z723 15),Z4398,Z7756,(R u15 Z723 15)⟩,⟨(R (R u32 (R Z1631 u31 31) 32) u64 64),Z5303,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R u32 (R Z1631 u31 31) 32) u64 64)⟩,⟨Z2608,(R (R Z5847 u112 112) u124 124),Z2608,Z2608⟩,⟨Z3384,Z6941,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3718,(R Z7226 u64 64),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1064 117),Z4674,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1951,(R Z5471 u106 106),Z1951,Z1951⟩,⟨(R u117 Z2787 117),Z6226,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z347 4),Z3882,(R Z7425 u31 31),(R u4 Z347 4)⟩,⟨Z1305,(R (R Z5100 u22 22) u86 86),Z1305,Z1305⟩,⟨Z2189,Z5582,Z2189,Z2189⟩,⟨(R u121 Z2940 121),Z6502,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4250,Z7641,(R u68 Z580 68)⟩,⟨(R (R Z1445 u96 96) u124 124),(R (R Z5189 u22 22) u86 86),(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨(R u110 (R u78 Z2384 78) 110),(R Z5784 u106 106),(R u110 (R u78 Z2384 78) 110),(R u110 (R u78 Z2384 78) 110)⟩,⟨(R u110 Z3200 110),Z6782,(R u110 Z3200 110),(R u110 Z3200 110)⟩⟩,⟨⟨(R u65 Z843 65),Z4498,Z7803,(R u65 Z843 65)⟩,⟨Z1729,(R Z5333 u112 112),Z1729,Z1729⟩,⟨Z2660,(R Z5869 u124 124),Z2660,Z2660⟩,⟨Z3488,(R Z6991 u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3759,(R Z7260 u31 31),(R u68 Z161 68)⟩,⟨Z1165,Z4704,Z1165,Z1165⟩,⟨(R u103 Z2014 103),(R (R Z5491 u112 112) u124 124),(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u117 Z2847 117),Z6302,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4133 u22 22) u86 86),Z7448,(R u1 Z389 1)⟩,⟨Z1336,(R (R (R Z5131 u22 22) u86 86) u112 112),Z1336,Z1336⟩,⟨Z2225,Z5679,Z2225,Z2225⟩,⟨(R u57 Z2956 57),(R Z6568 u64 64),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u78 Z635 78),Z4310,(R Z7686 u64 64),(R u78 Z635 78)⟩,⟨Z1495,(R Z5228 u112 112),Z1495,Z1495⟩,⟨(R u103 Z2441 103),(R Z5804 u124 124),(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨Z3258,(R Z6868 u64 64),Z3258,Z3258⟩⟩,⟨⟨(R Z911 u86 86),(R Z4566 u106 106),(R Z7847 u64 64),(R Z911 u86 86)⟩,⟨(R Z1791 u39 39),(R (R Z5379 u106 106) u124 124),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2689,Z6002,Z2689,Z2689⟩,⟨Z3574,(R Z7044 u31 31),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3619,(R Z7127 u64 64),(R u1 Z16 1)⟩,⟨Z967,(R Z4610 u124 124),Z967,Z967⟩,⟨(R u68 Z1851 68),Z5408,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2732 53),(R Z6098 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z208 65),Z3827,Z7333,(R u65 Z208 65)⟩,⟨(R (R Z1230 u86 86) u96 96),(R (R (R Z5066 u22 22) u86 86) u112 112),(R (R Z1230 u86 86) u96 96),(R (R Z1230 u86 86) u96 96)⟩,⟨Z2056,(R (R Z5544 u106 106) u112 112),Z2056,Z2056⟩,⟨Z2904,Z6378,Z2904,Z2904⟩⟩,⟨⟨(R Z466 u14 14),(R (R Z4167 u22 22) u86 86),(R Z7488 u64 64),(R Z466 u14 14)⟩,⟨Z1384,(R (R Z5161 u22 22) u86 86),Z1384,Z1384⟩,⟨Z2255,(R Z5755 u106 106),Z2255,Z2255⟩,⟨(R u121 Z3040 121),Z6662,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u110 (R u78 Z697 78) 110),Z4366,(R Z7731 u64 64),(R u110 (R u78 Z697 78) 110)⟩,⟨(R (R Z1600 u79 79) u96 96),Z5283,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨Z2560,Z5834,Z2560,Z2560⟩,⟨Z3352,Z6921,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3677,Z7189,(R u65 Z34 65)⟩,⟨(R u68 Z1004 68),Z4648,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1905 117),Z5445,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2753,Z6174,Z2753,Z2753⟩⟩,⟨⟨(R Z304 u39 39),Z3864,(R Z7391 u64 64),(R Z304 u39 39)⟩,⟨(R u121 Z1274 121),(R (R Z5086 u22 22) u86 86),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2123 121),Z5564,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2928 57),Z6454,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4198,(R Z7577 u64 64),(R u4 Z548 4)⟩,⟨Z1404,(R (R (R Z5177 u22 22) u86 86) u112 112),Z1404,Z1404⟩,⟨(R Z2320 u46 46),(R (R (R Z5771 u106 106) u112 112) u124 124),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z6730 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R (R u15 Z730 15) u31 31),Z4417,Z7766,(R (R u15 Z730 15) u31 31)⟩,⟨Z1680,Z5308,Z1680,Z1680⟩,⟨Z2613,(R (R Z5851 u112 112) u124 124),Z2613,Z2613⟩,⟨Z3415,(R Z6950 u31 31),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3726,(R Z7237 u64 64),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1070 u86 86),Z4680,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1963,Z5477,Z1963,Z1963⟩,⟨(R u53 Z2810 53),Z6242,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3886,(R Z7433 u64 64),(R u68 Z361 68)⟩,⟨Z1317,(R (R Z5106 u22 22) u86 86),Z1317,Z1317⟩,⟨Z2207,(R Z5663 u106 106),Z2207,Z2207⟩,⟨(R u121 Z2944 121),Z6514,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4258,Z7647,(R u68 Z587 68)⟩,⟨(R Z1469 u31 31),(R Z5201 u112 112),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨Z2402,(R Z5789 u112 112),Z2402,Z2402⟩,⟨(R Z3232 u64 64),Z6790,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u65 Z854 65),(R Z4504 u124 124),(R Z7811 u64 64),(R u65 Z854 65)⟩,⟨Z1744,Z5339,Z1744,Z1744⟩,⟨Z2665,Z5954,Z2665,Z2665⟩,⟨Z3495,(R Z7003 u31 31),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3763,Z7275,(R u68 Z165 68)⟩,⟨Z1172,Z4708,Z1172,Z1172⟩,⟨(R u103 Z2022 103),(R Z5496 u124 124),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2878,(R Z6316 u31 31),Z2878,Z2878⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4142 u22 22) u86 86),(R Z7454 u31 31),(R u1 Z404 1)⟩,⟨Z1340,(R (R (R Z5135 u22 22) u86 86) u124 124),Z1340,Z1340⟩,⟨Z2232,Z5685,Z2232,Z2232⟩,⟨(R (R Z2998 u106 106) u124 124),(R Z6590 u31 31),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R u78 Z680 78),(R Z4330 u106 106),Z7691,(R u78 Z680 78)⟩,⟨Z1499,Z5233,Z1499,Z1499⟩,⟨Z2461,(R Z5811 u124 124),Z2461,Z2461⟩,⟨Z3263,(R Z6882 u64 64),Z3263,Z3263⟩⟩,⟨⟨(R Z916 u86 86),(R Z4574 u106 106),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R u103 Z1803 103),(R Z5383 u112 112),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2699,Z6022,Z2699,Z2699⟩,⟨Z3581,(R Z7059 u31 31),Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3635,Z7164,(R u65 Z21 65)⟩,⟨(R u4 Z973 4),Z4618,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1859 68),(R Z5415 u124 124),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2738 117),Z6114,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z218 65),Z3831,(R Z7344 u31 31),(R u65 Z218 65)⟩,⟨Z1235,(R (R Z5072 u22 22) u86 86),Z1235,Z1235⟩,⟨(R u103 Z2062 103),Z5551,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2908,(R Z6398 u64 64),Z2908,Z2908⟩⟩,⟨⟨Z493,(R (R Z4175 u22 22) u86 86),(R Z7511 u64 64),Z493⟩,⟨Z1389,(R (R (R Z5165 u22 22) u86 86) u112 112),Z1389,Z1389⟩,⟨Z2266,(R Z5759 u106 106),Z2266,Z2266⟩,⟨Z3072,Z6682,Z3072,Z3072⟩⟩,⟨⟨(R u15 Z707 15),(R Z4382 u106 106),(R (R Z7740 u31 31) u64 64),(R u15 Z707 15)⟩,⟨(R (R Z1604 u79 79) u96 96),(R Z5289 u124 124),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨Z2585,(R Z5838 u112 112),Z2585,Z2585⟩,⟨Z3359,Z6929,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3696,(R Z7193 u31 31),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1012 68),(R Z4656 u112 112),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 (R u103 Z1913 103) 117),(R Z5451 u124 124),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u53 Z2758 53),Z6190,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z328 u79 79),Z3874,Z7400,(R Z328 u79 79)⟩,⟨(R u121 Z1280 121),(R (R (R Z5092 u22 22) u86 86) u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2131 u106 106),(R Z5568 u112 112),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2932 121),Z6470,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z557 4),Z4218,(R (R Z7604 u31 31) u64 64),(R u4 Z557 4)⟩,⟨(R u32 Z1413 32),(R (R Z5181 u22 22) u86 86),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u110 Z2328 110),(R Z5775 u106 106),(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨(R (R Z3179 u46 46) u64 64),Z6749,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4474 u106 106),(R Z7784 u31 31),(R u15 Z767 15)⟩,⟨(R u65 Z1700 65),Z5318,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2635,Z5858,Z2635,Z2635⟩,⟨Z3422,(R Z6973 u31 31),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3733,Z7245,(R u4 Z147 4)⟩,⟨(R Z1154 u31 31),Z4686,(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨(R u103 Z2004 103),(R Z5481 u112 112),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u117 Z2833 117),Z6262,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z371 68),(R Z3947 u112 112),Z7438,(R u68 Z371 68)⟩,⟨Z1326,(R (R Z5110 u22 22) u86 86),Z1326,Z1326⟩,⟨Z2216,(R Z5668 u106 106),Z2216,Z2216⟩,⟨(R u57 Z2948 57),(R Z6530 u64 64),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z599,(R Z4286 u112 112),(R (R Z7659 u31 31) u64 64),Z599⟩,⟨(R Z1473 u31 31),(R Z5215 u112 112),(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨(R u15 Z2408 15),Z5795,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨(R Z3237 u31 31),Z6826,(R Z3237 u31 31),(R Z3237 u31 31)⟩⟩,⟨⟨Z879,Z4512,(R Z7826 u64 64),Z879⟩,⟨(R Z1763 u106 106),Z5357,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2670,Z5970,Z2670,Z2670⟩,⟨Z3505,(R Z7021 u64 64),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3780,Z7284,(R u68 Z169 68)⟩,⟨Z1179,(R Z4722 u124 124),Z1179,Z1179⟩,⟨(R u103 Z2026 103),(R Z5506 u124 124),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R Z2885 u64 64),Z6330,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4152 u22 22) u86 86) u106 106),(R Z7459 u31 31),(R u65 Z422 65)⟩,⟨(R Z1364 u31 31),(R (R (R Z5149 u22 22) u86 86) u106 106),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2236,(R (R Z5690 u112 112) u124 124),Z2236,Z2236⟩,⟨(R u57 Z3002 57),Z6602,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u78 Z684 78),Z4338,(R Z7700 u31 31),(R u78 Z684 78)⟩,⟨Z1507,(R Z5255 u124 124),Z1507,Z1507⟩,⟨(R Z2476 u46 46),(R Z5815 u124 124),(R Z2476 u46 46),(R Z2476 u46 46)⟩,⟨(R (R (R Z3313 u96 96) u112 112) u124 124),Z6901,(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R (R Z3313 u96 96) u112 112) u124 124)⟩⟩,⟨⟨Z935,(R (R Z4580 u106 106) u124 124),Z935,Z935⟩,⟨Z1818,Z5391,Z1818,Z1818⟩,⟨(R Z2716 u124 124),Z6038,(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3593,Z7076,Z3593,Z3593⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35473 ok35473)
