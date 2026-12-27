import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1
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
private def s37452 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3326247) (lf 1153025970023153712) (lf 90117)) (node (lf 1008894837821472912) (lf 1026940570868416602) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 125907571876035) (lf 9298167919530025418806) (lf 125907571876035) (lf 125907571876035)) (node (lf 15638257833) (lf 140752723509296) (lf 15638257833) (lf 15638257833))) (node (node (lf 1384601) (lf 3375457) (lf 140752253927494) (lf 1384601)) (node (lf 1400995) (lf 837769596852715574) (lf 1400995) (lf 1400995)) (node (lf 1974497) (lf 1144037459110920268) (lf 1974497) (lf 1974497)) (node (lf 13577312605488510992432) (lf 140754334580840) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14161240211) (lf 100066162434102) (lf 14161240211) (lf 14161240211)) (node (lf 33538930286629) (lf 100060658843694) (lf 33538930286629) (lf 33538930286629)) (node (lf 1794139) (lf 1022401787203895308) (lf 1794139) (lf 1794139)) (node (lf 2023639) (lf 140752253468686) (lf 2023639) (lf 2023639))) (node (node (lf 120409073868947) (lf 139647037456436) (lf 120409073868947) (lf 120409073868947)) (node (lf 9224218816401005428890) (lf 1026922976333217844) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 17248821469) (lf 140754333909014) (lf 17248821469) (lf 17248821469)) (node (lf 9408965512754617893054) (lf 1153040262198132762) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1335431) (lf 3522871) (lf 990896383974686776) (lf 1335431)) (node (lf 10773348927599102173188) (lf 1144037459715145824) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 127008023044291) (lf 1035930175722324026) (lf 127008023044291) (lf 127008023044291)) (node (lf 811083) (lf 882808889312575548) (lf 811083) (lf 811083))) (node (node (lf 11476885643) (lf 3211625) (lf 11476885643) (lf 11476885643)) (node (lf 15906250893) (lf 1080966175754420282) (lf 15906250893) (lf 15906250893)) (node (lf 14430134419) (lf 8486529212276024311894) (lf 14430134419) (lf 14430134419)) (node (lf 17248952497) (lf 8560027917512914272268) (lf 17248952497) (lf 17248952497))) (node (node (lf 118208171532435) (lf 138549069389948) (lf 118208171532435) (lf 118208171532435)) (node (lf 93696104730988573316399126) (lf 1135009369000722478) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9224371956933029609626) (lf 1044959917515800588) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 17248985273) (lf 8560027921910960783380) (lf 17248985273) (lf 17248985273))) (node (node (lf 12684894349) (lf 1144014369836744758) (lf 12684894349) (lf 12684894349)) (node (lf 4228309039) (lf 1144031961552699444) (lf 4228309039) (lf 4228309039)) (node (lf 1876069) (lf 846764697520144416) (lf 1876069) (lf 1876069)) (node (lf 3514795) (lf 1153024869437767712) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1351813) (lf 3547567) (lf 990900782289698876) (lf 1351813)) (node (lf 1035920284480454790) (lf 1144040758250029158) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 15638012101) (lf 9371927876426256826426) (lf 15638012101) (lf 15638012101)) (node (lf 2056363) (lf 1022424880303865918) (lf 2056363) (lf 2056363))) (node (node (lf 10671480971) (lf 3539313) (lf 10671480971) (lf 10671480971)) (node (lf 34637770711055) (lf 1144031963700510806) (lf 34637770711055) (lf 34637770711055)) (node (lf 52232641372183) (lf 8855464095949909688410) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007251) (lf 6051198666989325418510) (lf 2007251) (lf 2007251))) (node (node (lf 3825475609) (lf 119852807602181) (lf 3825475609) (lf 3825475609)) (node (lf 9076626847213796245654) (lf 1008926169741606958) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123710025195679) (lf 1044959917650018318) (lf 123710025195679) (lf 123710025195679)) (node (lf 1040507) (lf 1153025968144105492) (lf 1040507) (lf 1040507))) (node (node (lf 122606352326811) (lf 1080966174210916410) (lf 122606352326811) (lf 122606352326811)) (node (lf 4228358201) (lf 1135039055815114804) (lf 4228358201) (lf 4228358201)) (node (lf 9003074083391570215076) (lf 1022424878559035428) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3244303) (lf 990895283120865316) (lf 3244303) (lf 3244303)))) (node (node (node (lf 335897) (lf 3473749) (lf 990910678028714046) (lf 335897)) (node (lf 11879653543) (lf 123155906297902) (lf 11879653543) (lf 11879653543)) (node (lf 12249124496039062568972) (lf 981902372551442508) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1957999) (lf 1022439174492110918) (lf 1957999) (lf 1957999))) (node (node (lf 11879587985) (lf 3506557) (lf 11879587985) (lf 11879587985)) (node (lf 3959857203) (lf 1080990365010231398) (lf 3959857203) (lf 3959857203)) (node (lf 9076798002144061571222) (lf 9372026976508780085344) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8389566517) (lf 6936768483318561112078) (lf 8389566517) (lf 8389566517))) (node (node (lf 1270046982567772170) (lf 102263507337268) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 32439015923739) (lf 1144040757645852718) (lf 32439015923739) (lf 32439015923739)) (node (lf 9371954918371161194654) (lf 1044959918052671508) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 9445872513900345131196) (lf 7969840199041750106134) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 122608365592719) (lf 139646903238732) (lf 122608365592719) (lf 122608365592719)) (node (lf 1597507) (lf 1080963973643862070) (lf 1597507) (lf 1597507)) (node (lf 8781695141208057757862) (lf 1022435873809694758) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3277083) (lf 7010609516003201613862) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 155659) (lf 3440943) (lf 990910677089189936) (lf 155659)) (node (lf 11208532131) (lf 1135026961791287386) (lf 11208532131) (lf 11208532131)) (node (lf 125357748953220) (lf 9298185933928534933558) (lf 125357748953220) (lf 125357748953220)) (node (lf 15638241481) (lf 1022420481854636088) (lf 15638241481) (lf 15638241481))) (node (node (lf 1138699) (lf 3514795) (lf 1153043564893814872) (lf 1138699)) (node (lf 12550758539) (lf 1008906382693105718) (lf 12550758539) (lf 12550758539)) (node (lf 16175079569) (lf 1135033558256894028) (lf 16175079569) (lf 16175079569)) (node (lf 141303419363561) (lf 7969660049559096819724) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 3556974613) (lf 10604306508) (lf 3556974613) (lf 3556974613)) (node (lf 93091568025198314593337380) (lf 1026920777309929518) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12765696389844702937114) (lf 1022408384273760268) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 17114783927) (lf 7010438369321756573716) (lf 17114783927) (lf 17114783927))) (node (node (lf 10805797005) (lf 963870384741597238) (lf 10805797005) (lf 10805797005)) (node (lf 8389107771) (lf 1144016568389681204) (lf 8389107771) (lf 8389107771)) (node (lf 15101272225) (lf 828747000475746330) (lf 15101272225) (lf 15101272225)) (node (lf 17249067249) (lf 1153011675298037792) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 1597579) (lf 3359035) (lf 999920075904106552) (lf 1597579)) (node (lf 1026913085091496068) (lf 1135032459349426276) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 4899528773) (lf 8043744288718243676218) (lf 4899528773) (lf 4899528773)) (node (lf 1958125) (lf 972880880249536572) (lf 1958125) (lf 1958125))) (node (node (lf 1206973497100812292) (lf 3342697) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 15906349197) (lf 119857371365452) (lf 15906349197) (lf 15906349197)) (node (lf 5570600981) (lf 8855473100950141190230) (lf 5570600981) (lf 5570600981)) (node (lf 958547) (lf 1153018271025725452) (lf 958547) (lf 958547))) (node (node (lf 7895918115861830975622) (lf 8925904942) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 105015777091751) (lf 123151745384494) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101305051) (lf 1022399588314824718) (lf 15101305051) (lf 15101305051)) (node (lf 17248887001) (lf 1153018271562596372) (lf 17248887001) (lf 17248887001))) (node (node (lf 14832279693) (lf 102263507484730) (lf 14832279693) (lf 14832279693)) (node (lf 69823216705591) (lf 1080983764853276724) (lf 69823216705591) (lf 69823216705591)) (node (lf 59930162274341) (lf 1022435873407041568) (lf 59930162274341) (lf 59930162274341)) (node (lf 3211529) (lf 1153029267484344352) (lf 3211529) (lf 3211529)))) (node (node (node (lf 319495) (lf 3227975) (lf 8191327249606954909756) (lf 319495)) (node (lf 1384489) (lf 1135039056553410672) (lf 1384489) (lf 1384489)) (node (lf 1663051) (lf 9298167921729048674362) (lf 1663051) (lf 1663051)) (node (lf 7584194661) (lf 140752723623998) (lf 7584194661) (lf 7584194661))) (node (node (lf 2214731791) (lf 3473779) (lf 2214731791) (lf 2214731791)) (node (lf 91277957943849737030778894) (lf 1080983767940464730) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 119311441748119) (lf 9298194960918998990938) (lf 119311441748119) (lf 119311441748119)) (node (lf 2023635) (lf 1153002877996924942) (lf 2023635) (lf 2023635))) (node (node (lf 10805780631) (lf 126452763508782) (lf 10805780631) (lf 10805780631)) (node (lf 3825655861) (lf 1135026961187029038) (lf 3825655861) (lf 3825655861)) (node (lf 15101321375) (lf 1022407285298987028) (lf 15101321375) (lf 15101321375)) (node (lf 2089211) (lf 1044956069761974292) (lf 2089211) (lf 2089211))) (node (node (lf 105014166282383) (lf 1135009369739460666) (lf 105014166282383) (lf 105014166282383)) (node (lf 4228325409) (lf 8043618185729653817398) (lf 4228325409) (lf 4228325409)) (node (lf 57731273252903) (lf 1022439172210409508) (lf 57731273252903) (lf 57731273252903)) (node (lf 3195157) (lf 1153025969217847332) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1106053) (lf 3227993) (lf 140752253861950) (lf 1106053)) (node (lf 12416524453) (lf 139648580960302) (lf 12416524453) (lf 12416524453)) (node (lf 1663119) (lf 1080981565829988428) (lf 1663119) (lf 1663119)) (node (lf 8523735143) (lf 124809335472216) (lf 8523735143) (lf 8523735143))) (node (node (lf 1543675923) (lf 3408255) (lf 1543675923) (lf 1543675923)) (node (lf 3691405347) (lf 1144046257351671920) (lf 3691405347) (lf 3691405347)) (node (lf 1777753) (lf 9298240002412830916708) (lf 1777753) (lf 1777753)) (node (lf 2072821) (lf 1153022669206519822) (lf 2072821) (lf 2072821))) (node (node (lf 12550660251) (lf 119855827861556) (lf 12550660251) (lf 12550660251)) (node (lf 94905178124558541550600218) (lf 100060658843700) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1585320401457315872) (lf 1022401787874983958) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 2089087) (lf 990896381692985366) (lf 2089087) (lf 2089087))) (node (node (lf 8191210140627843104910) (lf 981902375571374166) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 13624713411) (lf 8412679167994082541622) (lf 13624713411) (lf 13624713411)) (node (lf 62129454243941) (lf 140754334040102) (lf 62129454243941) (lf 62129454243941)) (node (lf 3244321) (lf 1153025969352065062) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 548883) (lf 3375413) (lf 1153043562209460272) (lf 548883)) (node (lf 12013887651) (lf 1026943869269082208) (lf 12013887651) (lf 12013887651)) (node (lf 12027736542807803314182) (lf 9371981917422762115126) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 8855486620552901755048) (lf 124809335210040) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1812062219) (lf 3457381) (lf 1812062219) (lf 1812062219)) (node (lf 12684976293) (lf 1135007172259708982) (lf 12684976293) (lf 12684976293)) (node (lf 745555) (lf 1144052852273938508) (lf 745555) (lf 745555)) (node (lf 16175194289) (lf 7969669056758351577100) (lf 16175194289) (lf 16175194289))) (node (node (lf 47832447000599) (lf 119857371734106) (lf 47832447000599) (lf 47832447000599)) (node (lf 31339772796951) (lf 1144014369366392878) (lf 31339772796951) (lf 31339772796951)) (node (lf 122610379350219) (lf 1022420478901846028) (lf 122610379350219) (lf 122610379350219)) (node (lf 17249001705) (lf 7969714097152671875092) (lf 17249001705) (lf 17249001705))) (node (node (lf 12684845205) (lf 1026920779524898870) (lf 12684845205) (lf 12684845205)) (node (lf 1548475) (lf 125351037075508) (lf 1548475) (lf 1548475)) (node (lf 827491) (lf 1022425977399590938) (lf 827491) (lf 827491)) (node (lf 17248952545) (lf 1153018272367902752) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 7158066364012550996100) (lf 3506491) (lf 7969849227131725791292) (lf 7158066364012550996100)) (node (lf 88858040197222780681601030) (lf 1144039658738401380) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7047028805) (lf 8855401027962940342330) (lf 7047028805) (lf 7047028805)) (node (lf 1941675) (lf 138003474776124) (lf 1941675) (lf 1941675))) (node (node (lf 1155211) (lf 3457387) (lf 1155211) (lf 1155211)) (node (lf 1062952877965000844) (lf 138549069316172) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 1531287650886631444) (lf 9372026971011221946454) (lf 1531287650886631444) (lf 1531287650886631444)) (node (lf 974899) (lf 7231970430594467725324) (lf 974899) (lf 974899))) (node (node (lf 1253401) (lf 100059182383111) (lf 1253401) (lf 1253401)) (node (lf 135802102669463) (lf 139646433067054) (lf 135802102669463) (lf 135802102669463)) (node (lf 1826911) (lf 1022413881966198798) (lf 1826911) (lf 1826911)) (node (lf 1153056760913527000) (lf 7969840197942238478356) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 990879889287708812) (lf 963872583899070522) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 140200551866551) (lf 1035951066443415604) (lf 140200551866551) (lf 140200551866551)) (node (lf 130307766132933) (lf 140752723378208) (lf 130307766132933) (lf 130307766132933)) (node (lf 3326217) (lf 140752253616160) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1368199) (lf 3375437) (lf 140752253845564) (lf 1368199)) (node (lf 7046766631) (lf 1144052852273938439) (lf 7046766631) (lf 7046766631)) (node (lf 1663171) (lf 9298185936127558189114) (lf 1663171) (lf 1663171)) (node (lf 7315693645) (lf 972885279906660420) (lf 7315693645) (lf 7315693645))) (node (node (lf 3288604689) (lf 3449251) (lf 3288604689) (lf 3288604689)) (node (lf 7583703081) (lf 1035951070201561184) (lf 7583703081) (lf 7583703081)) (node (lf 135804250415255) (lf 9372081016405773746266) (lf 135804250415255) (lf 135804250415255)) (node (lf 2056371) (lf 990879888481452046) (lf 2056371) (lf 2056371))) (node (node (lf 12416393365) (lf 138547391594542) (lf 12416393365) (lf 12416393365)) (node (lf 11511025036863824265240) (lf 1135030259721961518) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 122610245099679) (lf 846758100450377748) (lf 122610245099679) (lf 122610245099679)) (node (lf 1711436586065756268) (lf 6936723451720333836310) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 105014032031895) (lf 1144016568994218042) (lf 105014032031895) (lf 105014032031895)) (node (lf 4094042145) (lf 8855274924974350483510) (lf 4094042145) (lf 4094042145)) (node (lf 108203214782563297027211302) (lf 1022413883576811558) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3162391) (lf 999920074561929252) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1646727) (lf 3359067) (lf 8191327254005001420868) (lf 1646727)) (node (lf 15637881001) (lf 117658348077108) (lf 15637881001) (lf 15637881001)) (node (lf 1826959) (lf 1035947767908483148) (lf 1826959) (lf 1826959)) (node (lf 17114734831) (lf 140754334449752) (lf 17114734831) (lf 17114734831))) (node (node (lf 10134659219) (lf 3539327) (lf 10134659219) (lf 10134659219)) (node (lf 12282388627) (lf 5100699694) (lf 12282388627) (lf 12282388627)) (node (lf 6510288921) (lf 9372026979807314968678) (lf 6510288921) (lf 6510288921)) (node (lf 8523800679) (lf 990896381156114446) (lf 8523800679) (lf 8523800679))) (node (node (lf 12550627467) (lf 125353386082356) (lf 12550627467) (lf 12550627467)) (node (lf 105016045559963) (lf 1035927976698888244) (lf 105016045559963) (lf 105016045559963)) (node (lf 15101321433) (lf 846759199962005526) (lf 15101321433) (lf 15101321433)) (node (lf 14093884496544365527102) (lf 999920073622405142) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 6509830169) (lf 1080981567239487574) (lf 6509830169) (lf 6509830169)) (node (lf 14161633475) (lf 9371909859828724056118) (lf 14161633475) (lf 14161633475)) (node (lf 13282128667113555558440) (lf 855780692867924016) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3227941) (lf 990893084902883376) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1204357) (lf 3359031) (lf 990895284463042616) (lf 1204357)) (node (lf 55528894308389) (lf 1080987064797626464) (lf 55528894308389) (lf 55528894308389)) (node (lf 14430052551) (lf 963872580610654266) (lf 14430052551) (lf 14430052551)) (node (lf 892971) (lf 855787289937690684) (lf 892971) (lf 892971))) (node (node (lf 10403029131) (lf 3424615) (lf 10403029131) (lf 10403029131)) (node (lf 11879620749) (lf 981886983952089146) (lf 11879620749) (lf 11879620749)) (node (lf 6107586627) (lf 9371927891819419615318) (lf 6107586627) (lf 6107586627)) (node (lf 16175177905) (lf 8560009903114404757516) (lf 16175177905) (lf 16175177905))) (node (node (lf 100615582834835) (lf 126454441484390) (lf 100615582834835) (lf 100615582834835)) (node (lf 34638307581975) (lf 1008908577555300398) (lf 34638307581975) (lf 34638307581975)) (node (lf 121510733373595) (lf 1022425976460066828) (lf 121510733373595) (lf 121510733373595)) (node (lf 16577798329) (lf 6125057704176870785044) (lf 16577798329) (lf 16577798329))) (node (node (lf 14832607387) (lf 1080963975187660854) (lf 14832607387) (lf 14832607387)) (node (lf 1564735) (lf 139646433067060) (lf 1564735) (lf 1564735)) (node (lf 1876195) (lf 1022407286104293408) (lf 1876195) (lf 1876195)) (node (lf 3227907) (lf 7010609512704666730528) (lf 3227907) (lf 3227907)))) (node (node (node (lf 303109) (lf 3375425) (lf 1153025970828460092) (lf 303109)) (node (lf 127004935774371) (lf 1135033558861054054) (lf 127004935774371) (lf 127004935774371)) (node (lf 14564270279) (lf 8412697184591615311930) (lf 14564270279) (lf 14564270279)) (node (lf 1958059) (lf 1130531062436134972) (lf 1958059) (lf 1958059))) (node (node (lf 1215980696489771014) (lf 3441009) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 34637904994343) (lf 1026938373388664918) (lf 34637904994343) (lf 34637904994343)) (node (lf 52232775721031) (lf 8855446081551400173658) (lf 52232775721031) (lf 52232775721031)) (node (lf 111830139851395718072385586) (lf 1153025967607234572) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5972893719) (lf 8926101550) (lf 5972893719) (lf 5972893719)) (node (lf 135801968320663) (lf 1035945568885194798) (lf 135801968320663) (lf 135801968320663)) (node (lf 69825364451415) (lf 1022425976594284558) (lf 69825364451415) (lf 69825364451415)) (node (lf 1153056760108089528) (lf 7231979442191768993812) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 990895282853150860) (lf 1026922978682372154) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 139650796044470) (lf 1135032458745249844) (lf 139650796044470) (lf 139650796044470)) (node (lf 134705543946405) (lf 1022418281489170468) (lf 134705543946405) (lf 134705543946405)) (node (lf 3260685) (lf 1153018272636338212) (lf 3260685) (lf 3260685)))) (node (node (node (lf 204805) (lf 3490125) (lf 8191237178713918963774) (lf 204805)) (node (lf 3825606697) (lf 102265185058862) (lf 3825606697) (lf 3825606697)) (node (lf 14698504331) (lf 9371981919621785370682) (lf 14698504331) (lf 14698504331)) (node (lf 1974509) (lf 140752723673156) (lf 1974509) (lf 1974509))) (node (node (lf 1187983) (lf 3391869) (lf 1187983) (lf 1187983)) (node (lf 16174686353) (lf 1035953269224816740) (lf 16174686353) (lf 16174686353)) (node (lf 135804653068439) (lf 8855473106447699329120) (lf 135804653068439) (lf 135804653068439)) (node (lf 9224480056518695862450) (lf 1153011674090078222) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14564139161) (lf 139646432821255) (lf 14564139161) (lf 14564139161)) (node (lf 1531963) (lf 1135032458745249838) (lf 1531963) (lf 1531963)) (node (lf 17114587351) (lf 882786899080019988) (lf 17114587351) (lf 17114587351)) (node (lf 14020088513050675347516) (lf 1153018271696814102) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 122608365592731) (lf 131950455947340) (lf 122608365592731) (lf 122608365592731)) (node (lf 1441185969646010400) (lf 981884780365316150) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 131407143297191) (lf 1130506871703568422) (lf 131407143297191) (lf 131407143297191)) (node (lf 3326231) (lf 990888686185218086) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1646725) (lf 3490139) (lf 140752253911108) (lf 1646725)) (node (lf 3154468875) (lf 126454441230388) (lf 3154468875) (lf 3154468875)) (node (lf 14966907023) (lf 1026943867054456908) (lf 14966907023) (lf 14966907023)) (node (lf 2089199) (lf 17181728988) (lf 2089199) (lf 2089199))) (node (node (lf 10403111059) (lf 10603577351) (lf 10403111059) (lf 10403111059)) (node (lf 33538930286643) (lf 131948911951918) (lf 33538930286643) (lf 33538930286643)) (node (lf 14564384921) (lf 124809066274904) (lf 14564384921) (lf 14564384921)) (node (lf 7986798647) (lf 1153030365788028942) (lf 7986798647) (lf 7986798647))) (node (node (lf 120407194820755) (lf 131950455947316) (lf 120407194820755) (lf 120407194820755)) (node (lf 102816351084699) (lf 102259682132020) (lf 102816351084699) (lf 102816351084699)) (node (lf 141302345490593) (lf 1022435872735952918) (lf 141302345490593) (lf 141302345490593)) (node (lf 141304358756543) (lf 990895282449776666) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 10805829777) (lf 1135024762902249558) (lf 10805829777) (lf 10805829777)) (node (lf 6778560579) (lf 9298140897932261146678) (lf 6778560579) (lf 6778560579)) (node (lf 15638257893) (lf 1022435874480783408) (lf 15638257893) (lf 15638257893)) (node (lf 3211559) (lf 990895283926171696) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 155653) (lf 3309867) (lf 990899681972748336) (lf 155653)) (node (lf 1335331) (lf 1035947767908483077) (lf 1335331) (lf 1335331)) (node (lf 109964384813188) (lf 9371954895824997842998) (lf 109964384813188) (lf 109964384813188)) (node (lf 16175145189) (lf 140749300523056) (lf 16175145189) (lf 16175145189))) (node (node (lf 1646745) (lf 3408225) (lf 999920078051590232) (lf 1646745)) (node (lf 1532075) (lf 100066161950774) (lf 1532075) (lf 1532075)) (node (lf 1843345) (lf 1080989262411497548) (lf 1843345) (lf 1843345)) (node (lf 1657386792662171696) (lf 1152999579327774732) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 7748434236364146507923) (lf 102265185673274) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 33538930286613) (lf 963870381587218478) (lf 33538930286613) (lf 33538930286613)) (node (lf 52232909840411) (lf 1022405085738827788) (lf 52232909840411) (lf 52232909840411)) (node (lf 2023607) (lf 1153043559927758862) (lf 2023607) (lf 2023607))) (node (node (lf 120409073868939) (lf 837769595309211702) (lf 120409073868939) (lf 120409073868939)) (node (lf 9224227823600260169882) (lf 1035930175722176564) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101304993) (lf 1022405086678351898) (lf 15101304993) (lf 15101304993)) (node (lf 17249067261) (lf 140752253567002) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 1597575) (lf 3178809) (lf 1153025970560024632) (lf 1597575)) (node (lf 11342749859) (lf 1035953265466703877) (lf 11342749859) (lf 11342749859)) (node (lf 15503909063) (lf 1080966172667117626) (lf 15503909063) (lf 15503909063)) (node (lf 811051) (lf 891816086956720188) (lf 811051) (lf 811051))) (node (node (lf 13624369291) (lf 3228009) (lf 13624369291) (lf 13624369291)) (node (lf 12684927117) (lf 1135009371282964538) (lf 12684927117) (lf 12684927117)) (node (lf 14698569923) (lf 8855464093750886432854) (lf 14698569923) (lf 14698569923)) (node (lf 9445818464107210014896) (lf 1153011673955860492) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 118209782145171) (lf 138549069406332) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015777091763) (lf 1144016568389681198) (lf 105015777091763) (lf 105015777091763)) (node (lf 9224362949183415074970) (lf 140752723214348) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 16443580633) (lf 1153011674492731412) (lf 16443580633) (lf 16443580633))) (node (node (lf 14832377997) (lf 1144014369366392839) (lf 14832377997) (lf 14832377997)) (node (lf 8523341879) (lf 1008926169741606964) (lf 8523341879) (lf 8523341879)) (node (lf 59930430971973) (lf 1022420480244023328) (lf 59930430971973) (lf 59930430971973)) (node (lf 3547567) (lf 990896382364074016) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1613957) (lf 3457347) (lf 8191246184813662093372) (lf 1613957)) (node (lf 8486322021408760414342) (lf 1135039055815114757) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1777865) (lf 8412724206189379584058) (lf 1777865) (lf 1777865)) (node (lf 1663147) (lf 1022435875420307518) (lf 1663147) (lf 1663147))) (node (node (lf 711647915559436422) (lf 3359091) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 91277957943850287122169894) (lf 1008926173902405722) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 103367511432038939215151174) (lf 9298185953719744233562) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2007219) (lf 7231790287708884205582) (lf 2007219) (lf 2007219))) (node (node (lf 5972959257) (lf 119855827861550) (lf 5972959257) (lf 5972959257)) (node (lf 9076653869361651826838) (lf 1026940568519524398) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101321431) (lf 140752723230734) (lf 15101321431) (lf 15101321431)) (node (lf 1007707) (lf 990899680093700116) (lf 1007707) (lf 1007707))) (node (node (lf 88521357582479) (lf 1135009369000722437) (lf 88521357582479) (lf 88521357582479)) (node (lf 4228358193) (lf 1144046255204073524) (lf 4228358193) (lf 4228358193)) (node (lf 1892455) (lf 1022425978070679588) (lf 1892455) (lf 1892455)) (node (lf 3260687) (lf 1153024869706203172) (lf 3260687) (lf 3260687)))) (node (node (node (lf 598041) (lf 3490133) (lf 8191327250706466537534) (lf 598041)) (node (lf 12416524455) (lf 126454441230382) (lf 12416524455) (lf 12416524455)) (node (lf 1495254455082844172) (lf 1008923970718318668) (lf 1495254455082844172) (lf 1495254455082844172)) (node (lf 7584211047) (lf 1044959921408114758) (lf 7584211047) (lf 7584211047))) (node (node (lf 1319057) (lf 3539325) (lf 1319057) (lf 1319057)) (node (lf 3557187619) (lf 1135033560538775654) (lf 3557187619) (lf 3557187619)) (node (lf 9076770979996205891734) (lf 9372081019704308629600) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 958565) (lf 990888684574605326) (lf 958565) (lf 958565))) (node (node (lf 1270064574753816586) (lf 102263641554996) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 94902964506261946789871642) (lf 1135039055815114798) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1843297) (lf 1044916485665652756) (lf 1843297) (lf 1843297)) (node (lf 9445872513900345000124) (lf 990895282181341206) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 7010483411371519295630) (lf 139646433067015) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 4765294659) (lf 1135007169977614390) (lf 4765294659) (lf 4765294659)) (node (lf 9076843046387410583718) (lf 1022439172344627238) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3293467) (lf 990895283255083046) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 286731) (lf 3457327) (lf 1153040263674527792) (lf 286731)) (node (lf 12013838499) (lf 1135026961925505114) (lf 12013838499) (lf 12013838499)) (node (lf 1630279) (lf 9371972910223507357750) (lf 1630279) (lf 1630279)) (node (lf 15638241449) (lf 1022421581366280248) (lf 15638241449) (lf 15638241449))) (node (node (lf 1006739467) (lf 3375461) (lf 140752388325470) (lf 1006739467)) (node (lf 11879669925) (lf 1026920781202620470) (lf 11879669925) (lf 11879669925)) (node (lf 131956429357200) (lf 1144040757645852748) (lf 131956429357200) (lf 131956429357200)) (node (lf 16175194345) (lf 990873291277369356) (lf 16175194345) (lf 16175194345))) (node (node (lf 10182836929063844724740) (lf 117658348462166) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 93091568025198314593337364) (lf 1035927976698888238) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12765696388194831515674) (lf 1022413881831981068) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 16577781975) (lf 7969669061156398088212) (lf 16577781975) (lf 16577781975))) (node (node (lf 12684894363) (lf 981884783251111990) (lf 12684894363) (lf 12684894363)) (node (lf 68723570860085) (lf 117653516156980) (lf 68723570860085) (lf 68723570860085)) (node (lf 141302345441441) (lf 846761398985261082) (lf 141302345441441) (lf 141302345441441)) (node (lf 17249067233) (lf 990883188224344096) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 1335443) (lf 3391803) (lf 140752253812792) (lf 1335443)) (node (lf 1368103) (lf 1135032459483644004) (lf 1368103) (lf 1368103)) (node (lf 5973286983) (lf 8265105217603160948794) (lf 5973286983) (lf 5973286983)) (node (lf 1941731) (lf 1022435875286089788) (lf 1941731) (lf 1941731))) (node (node (lf 9887797105876965343236) (lf 3359083) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 846773498378748044) (lf 123155906297932) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 5973254165) (lf 9298194958719975735382) (lf 5973254165) (lf 5973254165)) (node (lf 958515) (lf 7231952416195958210572) (lf 958515) (lf 958515))) (node (node (lf 7896026202252887867526) (lf 9060122670) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 105015777091735) (lf 126450682921006) (lf 105015777091735) (lf 105015777091735)) (node (lf 16980353243) (lf 1022405085873045518) (lf 16980353243) (lf 16980353243)) (node (lf 17248886969) (lf 7969822183543728963604) (lf 17248886969) (lf 17248886969))) (node (node (lf 14832607381) (lf 102259682131975) (lf 14832607381) (lf 14832607381)) (node (lf 69823216705583) (lf 1135026961187029044) (lf 69823216705583) (lf 69823216705583)) (node (lf 107598678076773038304280644) (lf 124809335013408) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3227913) (lf 990910676015448096) (lf 3227913) (lf 3227913)))) (node (node (node (lf 581639) (lf 3260743) (lf 1153040264479834172) (lf 581639)) (node (lf 2751782949) (lf 1144046255673950320) (lf 2751782949) (lf 2751782949)) (node (lf 6107537483) (lf 9371954898024021098554) (lf 6107537483) (lf 6107537483)) (node (lf 8389533805) (lf 140754334236734) (lf 8389533805) (lf 8389533805))) (node (node (lf 3288473615) (lf 3506547) (lf 3288473615) (lf 3288473615)) (node (lf 1450033) (lf 1135026963469008986) (lf 1450033) (lf 1450033)) (node (lf 122610110881991) (lf 9371981937213971415130) (lf 122610110881991) (lf 122610110881991)) (node (lf 2023603) (lf 1153003977508569102) (lf 2023603) (lf 2023603))) (node (node (lf 12416393367) (lf 131950321729582) (lf 12416393367) (lf 12416393367)) (node (lf 31339772813353) (lf 1144034160575987758) (lf 31339772813353) (lf 31339772813353)) (node (lf 140202833862815) (lf 1022408384810631188) (lf 140202833862815) (lf 140202833862815)) (node (lf 2056411) (lf 140752253517844) (lf 2056411) (lf 2056411))) (node (node (lf 122606352326799) (lf 1144016568389681157) (lf 122606352326799) (lf 122606352326799)) (node (lf 4228259873) (lf 8264979114614571089974) (lf 4228259873) (lf 4228259873)) (node (lf 61029808136231) (lf 1044959919126413348) (lf 61029808136231) (lf 61029808136231)) (node (lf 3227925) (lf 8560172045895129923620) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1187975) (lf 3277145) (lf 1153043563148984382) (lf 1187975)) (node (lf 15637749925) (lf 100066161770548) (lf 15637749925) (lf 15637749925)) (node (lf 1827015) (lf 1135024762163740748) (lf 1827015) (lf 1827015)) (node (lf 7449927727) (lf 1022439175700070488) (lf 7449927727) (lf 7449927727))) (node (node (lf 1812111379) (lf 3441023) (lf 1812111379) (lf 1812111379)) (node (lf 3691405331) (lf 1144052854421438588) (lf 3691405331) (lf 3691405331)) (node (lf 6510288983) (lf 9372026978707803340900) (lf 6510288983) (lf 6510288983)) (node (lf 2007269) (lf 7010609502809062080526) (lf 2007269) (lf 2007269))) (node (node (lf 14698143899) (lf 123154362794036) (lf 14698143899) (lf 14698143899)) (node (lf 94905178115550791936065562) (lf 981884780365135924) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 193520556818464) (lf 1022405086409916438) (lf 193520556818464) (lf 193520556818464)) (node (lf 14093884496544902529118) (lf 1153025968278323222) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 8191210140627843072142) (lf 1008923973335646294) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 14161584323) (lf 8486466144289054965814) (lf 14161584323) (lf 14161584323)) (node (lf 57731273498697) (lf 1022418282294476848) (lf 57731273498697) (lf 57731273498697)) (node (lf 3277089) (lf 1153029267886997542) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 548899) (lf 3391797) (lf 1153049059767681072) (lf 548899)) (node (lf 8338730055520019054755) (lf 1026943869403299936) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98531217821732469624815622) (lf 9298239977124063477814) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 909421) (lf 1044959920468590648) (lf 909421) (lf 909421))) (node (node (lf 2885902347) (lf 3506533) (lf 2885902347) (lf 2885902347)) (node (lf 11476967565) (lf 1144014371514466358) (lf 11476967565) (lf 11476967565)) (node (lf 680003) (lf 8412697199984778100822) (lf 680003) (lf 680003)) (node (lf 141303419347177) (lf 7231817308207136849932) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10256632912558071889926) (lf 123155906617440) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 34638441930791) (lf 102259682132014) (lf 34638441930791) (lf 34638441930791)) (node (lf 122610379350171) (lf 1022421578413490188) (lf 122610379350171) (lf 122610379350171)) (node (lf 17249001689) (lf 990879888884105236) (lf 17249001689) (lf 17249001689))) (node (node (lf 14832328853) (lf 1035927978779656246) (lf 14832328853) (lf 14832328853)) (node (lf 16980091067) (lf 126450682921012) (lf 16980091067) (lf 16980091067)) (node (lf 843875) (lf 124809334964250) (lf 843875) (lf 843875)) (node (lf 1157564759124345056) (lf 990893083829141536) (lf 1157564759124345056) (lf 1157564759124345056)))) (node (node (node (lf 1089541) (lf 3522875) (lf 990896384243122236) (lf 1089541)) (node (lf 88859811084653856798556166) (lf 1080990361923141637) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7047159881) (lf 9298122885732774887482) (lf 7047159881) (lf 7047159881)) (node (lf 1958115) (lf 999902478013808700) (lf 1958115) (lf 1958115))) (node (node (lf 1187981) (lf 3285391) (lf 1187981) (lf 1187981)) (node (lf 1062952877562298508) (lf 139648580960332) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 1531287650483863572) (lf 9372081014206750490710) (lf 1531287650483863572) (lf 1531287650483863572)) (node (lf 811091) (lf 1153024868095590412) (lf 811091) (lf 811091))) (node (node (lf 1677910037) (lf 100064618266670) (lf 1677910037) (lf 1677910037)) (node (lf 105015642841255) (lf 981902372551442478) (lf 105015642841255) (lf 105015642841255)) (node (lf 53332690034775) (lf 1022418280012775438) (lf 53332690034775) (lf 53332690034775)) (node (lf 1153056760913526968) (lf 990895282047123476) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 990895282853200020) (lf 981886982408585274) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 140200551866527) (lf 1080987063388209204) (lf 140200551866527) (lf 140200551866527)) (node (lf 130307766132901) (lf 140754333990944) (lf 130307766132901) (lf 130307766132901)) (node (lf 3178765) (lf 7010510435711887654948) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1630343) (lf 3391821) (lf 1153043563014766652) (lf 1630343)) (node (lf 3288670245) (lf 1144052852877934716) (lf 3288670245) (lf 3288670245)) (node (lf 1794251) (lf 9371972912422530613306) (lf 1794251) (lf 1794251)) (node (lf 8389501005) (lf 124809335308356) (lf 8389501005) (lf 8389501005))) (node (node (lf 9731956877) (lf 3187075) (lf 9731956877) (lf 9731956877)) (node (lf 7583703057) (lf 1080987066475348064) (lf 7583703057) (lf 7583703057)) (node (lf 122609976631447) (lf 8486529217773582450784) (lf 122609976631447) (lf 122609976631447)) (node (lf 1859795) (lf 1153009475066789902) (lf 1859795) (lf 1859795))) (node (node (lf 14563877013) (lf 138547525812270) (lf 14563877013) (lf 14563877013)) (node (lf 12416639145) (lf 1144037459110920238) (lf 12416639145) (lf 12416639145)) (node (lf 17114587355) (lf 1022420479438716948) (lf 17114587355) (lf 17114587355)) (node (lf 14020088513050675347516) (lf 7305658333195195957270) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 122606218076311) (lf 117656804573260) (lf 122606218076311) (lf 122606218076311)) (node (lf 3825606689) (lf 9297996782744185028662) (lf 3825606689) (lf 3825606689)) (node (lf 131407277777063) (lf 1022418281623388198) (lf 131407277777063) (lf 131407277777063)) (node (lf 3211543) (lf 140752253648932) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1187973) (lf 3391835) (lf 1153040265016705092) (lf 1187973)) (node (lf 1400875) (lf 119857371365428) (lf 1400875) (lf 1400875)) (node (lf 1958031) (lf 1080983764853276748) (lf 1958031) (lf 1958031)) (node (lf 1974511) (lf 124809469722718) (lf 1974511) (lf 1974511))) (node (node (lf 10403094675) (lf 138547391594503) (lf 10403094675) (lf 10403094675)) (node (lf 12550824099) (lf 119852807651374) (lf 12550824099) (lf 12550824099)) (node (lf 12691792317210438467608) (lf 9372081023002843512934) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 8523800663) (lf 1153025967741452302) (lf 8523800663) (lf 8523800663))) (node (node (lf 14698111115) (lf 126450682724357) (lf 14698111115) (lf 14698111115)) (node (lf 103916399648923) (lf 1080963973643681844) (lf 103916399648923) (lf 103916399648923)) (node (lf 123710025179297) (lf 1022420479572934678) (lf 123710025179297) (lf 123710025179297)) (node (lf 115457101795695841518534718) (lf 140752253534230) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 6509830161) (lf 1080981567373705302) (lf 6509830161) (lf 6509830161)) (node (lf 8338874188302428700867) (lf 8412697182392592056374) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 13282160193960348811304) (lf 1022424879364341808) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3260709) (lf 8191183127821809025072) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1335429) (lf 3408183) (lf 8191201146618365050936) (lf 1335429)) (node (lf 10773132748219717271556) (lf 1080987064931844192) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 15503794375) (lf 981886979388571706) (lf 15503794375) (lf 15503794375)) (node (lf 909411) (lf 1022421581634715708) (lf 909411) (lf 909411))) (node (node (lf 10403045515) (lf 3457383) (lf 10403045515) (lf 10403045515)) (node (lf 15906250917) (lf 1008908581716361274) (lf 15906250917) (lf 15906250917)) (node (lf 6107586579) (lf 8412724221582542372950) (lf 6107586579) (lf 6107586579)) (node (lf 17248952553) (lf 6125057699778824273932) (lf 17248952553) (lf 17248952553))) (node (node (lf 118208171548823) (lf 126454441500774) (lf 118208171548823) (lf 118208171548823)) (node (lf 93694038668630720082395158) (lf 1026922976333217838) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 122610245066907) (lf 1022435872064864268) (lf 122610245066907) (lf 122610245066907)) (node (lf 16577667257) (lf 7231862348601457147924) (lf 16577667257) (lf 16577667257))) (node (node (lf 10805747853) (lf 1135007170581987382) (lf 10805747853) (lf 10805747853)) (node (lf 4228341815) (lf 981902372551442484) (lf 4228341815) (lf 4228341815)) (node (lf 1892579) (lf 1022408385615937568) (lf 1892579) (lf 1892579)) (node (lf 3260675) (lf 7231970441589584003104) (lf 3260675) (lf 3260675)))) (node (node (node (lf 565253) (lf 3408193) (lf 990899682778054716) (lf 565253)) (node (lf 127005875314855) (lf 1135033558995271782) (lf 127005875314855) (lf 127005875314855)) (node (lf 15638012103) (lf 8486484160886587736122) (lf 15638012103) (lf 15638012103)) (node (lf 1859787) (lf 140750105632828) (lf 1859787) (lf 1859787))) (node (node (lf 1215997189231337478) (lf 3457393) (lf 1215997189231337478) (lf 1215997189231337478)) (node (lf 26941189316623) (lf 1035945572643422294) (lf 26941189316623) (lf 26941189316623)) (node (lf 65427317923927) (lf 9298167939321234718810) (lf 65427317923927) (lf 65427317923927)) (node (lf 2023669) (lf 990899679556829196) (lf 2023669) (lf 2023669))) (node (node (lf 2214797333) (lf 117656670355502) (lf 2214797333) (lf 2214797333)) (node (lf 7010591510958326464662) (lf 1080981565829988398) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1576329145255452758) (lf 1022435872199081998) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 1153055660596461752) (lf 990896381558767636) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 88521357615255) (lf 1035930177802911802) (lf 88521357615255) (lf 88521357615255)) (node (lf 1144019321196298398) (lf 1144039658134208564) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 9003074085041039229124) (lf 846766896543399972) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3293453) (lf 990893084097576996) (lf 3293453) (lf 3293453)))) (node (node (node (lf 204817) (lf 3539277) (lf 8560172060188781084734) (lf 204817)) (node (lf 7046832169) (lf 10603823150) (lf 7046832169) (lf 7046832169)) (node (lf 1495254455082893380) (lf 9298239979323086733370) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 16980484325) (lf 140754334285892) (lf 16980484325) (lf 16980484325))) (node (node (lf 10805715085) (lf 3416479) (lf 10805715085) (lf 10805715085)) (node (lf 131953274978448) (lf 1080989265498603620) (lf 131953274978448) (lf 131953274978448)) (node (lf 135804116066455) (lf 9298194964217533874272) (lf 135804116066455) (lf 135804116066455)) (node (lf 2007157) (lf 6936723447322287325198) (lf 2007157) (lf 2007157))) (node (node (lf 1269787) (lf 139647037456430) (lf 1269787) (lf 1269787)) (node (lf 34638710399003) (lf 1144039658134208558) (lf 34638710399003) (lf 34638710399003)) (node (lf 14967038111) (lf 1022425976996937748) (lf 14967038111) (lf 14967038111)) (node (lf 1711436585663037500) (lf 6936804516513626652694) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 105014031999119) (lf 138547391594572) (lf 105014031999119) (lf 105014031999119)) (node (lf 1441185969645944864) (lf 1008906378532192310) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 135805189808295) (lf 1022421580158320678) (lf 135805189808295) (lf 135805189808295)) (node (lf 3162395) (lf 1153018272770555942) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1253521) (lf 3539291) (lf 1153043563551637572) (lf 1253521)) (node (lf 3959775267) (lf 131951999451188) (lf 3959775267) (lf 3959775267)) (node (lf 1071978770662473870) (lf 1035951066443415628) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1974385) (lf 17181925596) (lf 1974385) (lf 1974385))) (node (node (lf 12013723795) (lf 10604306478) (lf 12013723795) (lf 12013723795)) (node (lf 31339638579221) (lf 138546787024942) (lf 31339638579221) (lf 31339638579221)) (node (lf 15101272265) (lf 1022395190134030348) (lf 15101272265) (lf 15101272265)) (node (lf 7986667575) (lf 990910674807488526) (lf 7986667575) (lf 7986667575))) (node (node (lf 102815008776331) (lf 138547391594548) (lf 102815008776331) (lf 102815008776331)) (node (lf 9224227824150620029098) (lf 963872580610506804) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15101305049) (lf 124809334931478) (lf 15101305049) (lf 15101305049)) (node (lf 9445881521099734106334) (lf 1153024869035114522) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 15100813471) (lf 1144031962157006934) (lf 15100813471) (lf 15100813471)) (node (lf 5167980613) (lf 9371927874227233570870) (lf 5167980613) (lf 5167980613)) (node (lf 16175145191) (lf 124809335144496) (lf 16175145191) (lf 16175145191)) (node (lf 3227943) (lf 8191201142220318539824) (lf 3227943) (lf 3227943)))))) (node (node (node (node (node (lf 548869) (lf 3359023) (lf 1153029268558086192) (lf 548869)) (node (lf 2617548835) (lf 1035947770123173978) (lf 2617548835) (lf 2617548835)) (node (lf 1026930679425286276) (lf 8486529194683838267446) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 132506789388489) (lf 140754334122032) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1646761) (lf 3473761) (lf 1044956074325377112) (lf 1646761)) (node (lf 1400971) (lf 963870386419318838) (lf 1400971) (lf 1400971)) (node (lf 1974417) (lf 1135032458745249868) (lf 1974417) (lf 1974417)) (node (lf 1657386792662138928) (lf 6051198665889813790732) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 1220629) (lf 102265185689658) (lf 1220629) (lf 1220629)) (node (lf 31339638464533) (lf 981884780365135918) (lf 31339638464533) (lf 31339638464533)) (node (lf 12765696389844703002698) (lf 1022407284762116108) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 17114783975) (lf 1153049057485979662) (lf 17114783975) (lf 17114783975))) (node (node (lf 8043618172539877081226) (lf 100064484229174) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1548349) (lf 1080966172666970164) (lf 1548349) (lf 1548349)) (node (lf 141302345474209) (lf 1022407285701640218) (lf 141302345474209) (lf 141302345474209)) (node (lf 141304359002353) (lf 7231862355198526914592) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 1204363) (lf 3277113) (lf 990899682509619256) (lf 1204363)) (node (lf 15369281699) (lf 1035953267547095140) (lf 15369281699) (lf 15369281699)) (node (lf 8486466154191170060422) (lf 1135009369000869946) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 614443) (lf 1022425979681292348) (lf 614443) (lf 614443))) (node (node (lf 7453250302387237781643) (lf 3260777) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 15906349221) (lf 1144016570537721914) (lf 15906349221) (lf 15906349221)) (node (lf 14698569875) (lf 9298185951520720978006) (lf 14698569875) (lf 14698569875)) (node (lf 974965) (lf 6789194529629104635916) (lf 974965) (lf 974965))) (node (node (lf 118209782210711) (lf 139648581017726) (lf 118209782210711) (lf 118209782210711)) (node (lf 101717107957927) (lf 117653516156974) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956382669815962) (lf 140754333827084) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16443580601) (lf 1153012774004375572) (lf 16443580601) (lf 16443580601))) (node (node (lf 14832607393) (lf 1144014369970962486) (lf 14832607393) (lf 14832607393)) (node (lf 8523341871) (lf 1026940568519524404) (lf 8523341871) (lf 8523341871)) (node (lf 59930430971941) (lf 1022424878290599968) (lf 59930430971941) (lf 59930430971941)) (node (lf 3383707) (lf 1153025968949411872) (lf 3383707) (lf 3383707)))) (node (node (node (lf 122887) (lf 3162439) (lf 1153030368875036732) (lf 122887)) (node (lf 1035927981128999046) (lf 1135039056419192944) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1908937) (lf 8486511182484352008250) (lf 1908937) (lf 1908937)) (node (lf 9224444023323630321834) (lf 1022439173955239998) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1187857) (lf 3391859) (lf 1187857) (lf 1187857)) (node (lf 91277957880799342247591950) (lf 1026940572411920474) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 103367511432038939215151126) (lf 9371972930014716657754) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056439) (lf 990873291411587086) (lf 2056439) (lf 2056439))) (node (node (lf 5973155865) (lf 123154362794030) (lf 5973155865) (lf 5973155865)) (node (lf 9076653868811560468630) (lf 1035947767908483118) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123710025162911) (lf 140754333843470) (lf 123710025162911) (lf 123710025162911)) (node (lf 1007675) (lf 8560172037099036901396) (lf 1007675) (lf 1007675))) (node (node (lf 105014166282391) (lf 1135009369605242938) (lf 105014166282391) (lf 105014166282391)) (node (lf 4228358177) (lf 1144052852273938484) (lf 4228358177) (lf 4228358177)) (node (lf 65428391796839) (lf 1022435873675477028) (lf 65428391796839) (lf 65428391796839)) (node (lf 3326223) (lf 7231979450987862016036) (lf 3326223) (lf 3326223)))) (node (node (node (lf 598057) (lf 3424599) (lf 1153040264614051902) (lf 598057)) (node (lf 15637749927) (lf 131951999451182) (lf 15637749927) (lf 15637749927)) (node (lf 1663175) (lf 1026938369496236108) (lf 1663175) (lf 1663175)) (node (lf 8523751535) (lf 140752723689542) (lf 8523751535) (lf 8523751535))) (node (node (lf 1450129) (lf 3359103) (lf 1450129) (lf 1450129)) (node (lf 3557187603) (lf 1144040759793533030) (lf 3557187603) (lf 3557187603)) (node (lf 9076798002144061472918) (lf 9298194966416557129828) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7852564533) (lf 1153018271159943182) (lf 7852564533) (lf 7852564533))) (node (node (lf 10671579283) (lf 8926101556) (lf 10671579283) (lf 10671579283)) (node (lf 94905178124558541550665770) (lf 1144046255204073518) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 53332690018337) (lf 140752723279892) (lf 53332690018337) (lf 53332690018337)) (node (lf 9445872513899808129212) (lf 8191201127926667378710) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 8191075032088930599054) (lf 139647037456460) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 97322144410151951708749891) (lf 1144014369366573110) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 9076870067985174806694) (lf 1044959919260631078) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3178785) (lf 1153024869840420902) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 548875) (lf 3211569) (lf 999920075367235632) (lf 548875)) (node (lf 11476983971) (lf 1144034161046044762) (lf 11476983971) (lf 11476983971)) (node (lf 56630687899719) (lf 8855473083357955145782) (lf 56630687899719) (lf 56630687899719)) (node (lf 16175145161) (lf 1022424879901212728) (lf 16175145161) (lf 16175145161))) (node (node (lf 1812045835) (lf 3391845) (lf 140753059414120) (lf 1812045835)) (node (lf 12685025451) (lf 1035927980457377846) (lf 12685025451) (lf 12685025451)) (node (lf 1728595) (lf 1135039055815114828) (lf 1728595) (lf 1728595)) (node (lf 17248952559) (lf 8559955859918876213260) (lf 17248952559) (lf 17248952559))) (node (node (lf 83572884127876) (lf 117658348478550) (lf 83572884127876) (lf 83572884127876)) (node (lf 93091568025196665124454420) (lf 1080963973643681838) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 104576584825607806998102042) (lf 1022418279878557708) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16577781943) (lf 1153003977911222292) (lf 16577781943) (lf 16577781943))) (node (node (lf 14832378011) (lf 1008906381015384118) (lf 14832378011) (lf 14832378011)) (node (lf 8389107765) (lf 119852807847988) (lf 8389107765) (lf 8389107765)) (node (lf 17248821409) (lf 1022421579353014298) (lf 17248821409) (lf 17248821409)) (node (lf 17249050865) (lf 990888685782564896) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1597587) (lf 3440955) (lf 1153049060304551992) (lf 1597587)) (node (lf 56628003266595) (lf 1144039658604183652) (lf 56628003266595) (lf 56628003266595)) (node (lf 7047028807) (lf 8412679170193105797178) (lf 7047028807) (lf 7047028807)) (node (lf 2056429) (lf 120958896332860) (lf 2056429) (lf 2056429))) (node (node (lf 1207006482449645572) (lf 3391851) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 1062952877965000868) (lf 126454441230412) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 7852302357) (lf 9371981935014948159574) (lf 7852302357) (lf 7852302357)) (node (lf 974947) (lf 990893082486964236) (lf 974947) (lf 974947))) (node (node (lf 7896026205551489900678) (lf 100059182383109) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 135802505339063) (lf 131948912148526) (lf 135802505339063) (lf 135802505339063)) (node (lf 16980386013) (lf 1022407284896333838) (lf 16980386013) (lf 16980386013)) (node (lf 17248755897) (lf 990893083023835156) (lf 17248755897) (lf 17248755897))) (node (node (lf 14832607373) (lf 102263641702458) (lf 14832607373) (lf 14832607373)) (node (lf 69823216672815) (lf 1144034160575987764) (lf 69823216672815) (lf 69823216672815)) (node (lf 107598678076773038304280612) (lf 1022439171941974048) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3260681) (lf 1153040262600785952) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1171591) (lf 3293511) (lf 999920076172542012) (lf 1171591)) (node (lf 3288670247) (lf 1144046255808168048) (lf 3288670247) (lf 3288670247)) (node (lf 6107521091) (lf 8486529196882861523002) (lf 6107521091) (lf 6107521091)) (node (lf 7584194637) (lf 1022425980218163268) (lf 7584194637) (lf 7584194637))) (node (node (lf 2214731789) (lf 3539315) (lf 2214731789) (lf 2214731789)) (node (lf 3288719401) (lf 1144034162723766362) (lf 3288719401) (lf 3288719401)) (node (lf 122610110881943) (lf 9298239996915272777818) (lf 122610110881943) (lf 122610110881943)) (node (lf 2056419) (lf 1153006176531857422) (lf 2056419) (lf 2056419))) (node (node (lf 14563877015) (lf 131948911902727) (lf 14563877015) (lf 14563877015)) (node (lf 3825639465) (lf 1035951066443415598) (lf 3825639465) (lf 3825639465)) (node (lf 14967070935) (lf 1022413882368851988) (lf 14967070935) (lf 14967070935)) (node (lf 2056379) (lf 1153049057888632852) (lf 2056379) (lf 2056379))) (node (node (lf 122608365609119) (lf 1144016568860000314) (lf 122608365609119) (lf 122608365609119)) (node (lf 4094107697) (lf 8412553067204515938358) (lf 4094107697) (lf 4094107697)) (node (lf 108203214782563847118798918) (lf 140752723410980) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3277077) (lf 1153029267752779812) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1253511) (lf 3293529) (lf 1153049060707205182) (lf 1253511)) (node (lf 12416589993) (lf 102265185058868) (lf 12416589993) (lf 12416589993)) (node (lf 1958087) (lf 1144031961552699468) (lf 1958087) (lf 1958087)) (node (lf 8523735087) (lf 1044959922616074328) (lf 8523735087) (lf 8523735087))) (node (node (lf 1812127763) (lf 3473791) (lf 1812127763) (lf 1812127763)) (node (lf 12550856883) (lf 100059182432302) (lf 12550856883) (lf 12550856883)) (node (lf 53332287348809) (lf 9372081021903331885156) (lf 53332287348809) (lf 53332287348809)) (node (lf 16980549861) (lf 990895281644470286) (lf 16980549861) (lf 16980549861))) (node (node (lf 12550627475) (lf 125353251864628) (lf 12550627475) (lf 12550627475)) (node (lf 94905178124557991190806554) (lf 1008906378532012084) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 193520556769312) (lf 1022408384944848918) (lf 193520556769312) (lf 193520556769312)) (node (lf 14093884496544902529086) (lf 990910675344359446) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 8191210140077751713934) (lf 1026938371845161046) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 13624729795) (lf 8855401025763917086774) (lf 13624729795) (lf 13624729795)) (node (lf 57731273498665) (lf 846773493613166640) (lf 57731273498665) (lf 57731273498665)) (node (lf 3178789) (lf 999920074696146982) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424565) (lf 7010609525898806263864) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 1035951066443415557) (lf 1351717) (lf 1351717)) (node (lf 12027736550504451858438) (lf 9372026953419035902006) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 893027) (lf 140752723574840) (lf 893027) (lf 893027))) (node (node (lf 5033385995) (lf 3359079) (lf 5033385995) (lf 5033385995)) (node (lf 12684976269) (lf 102265185206330) (lf 12684976269) (lf 12684976269)) (node (lf 679955) (lf 8855419057754612645974) (lf 679955) (lf 679955)) (node (lf 16175177961) (lf 7231844329804901122060) (lf 16175177961) (lf 16175177961))) (node (node (lf 10256777027746147745798) (lf 125354929856612) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 34638441930775) (lf 963872580610506798) (lf 34638441930775) (lf 34638441930775)) (node (lf 121510733439179) (lf 1022424876948422668) (lf 121510733439179) (lf 121510733439179)) (node (lf 17249001657) (lf 8560009907512451268628) (lf 17249001657) (lf 17249001657))) (node (node (lf 12684845197) (lf 1035927978913873974) (lf 12684845197) (lf 12684845197)) (node (lf 16980091067) (lf 131948912148532) (lf 16980091067) (lf 16980091067)) (node (lf 811075) (lf 1022439171539320858) (lf 811075) (lf 811075)) (node (lf 3162371) (lf 8191183119025716002848) (lf 3162371) (lf 3162371)))) (node (node (node (lf 106501) (lf 3244349) (lf 8191210156016643063868) (lf 106501)) (node (lf 88859811120682653817520134) (lf 1080990363466727526) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13490512069) (lf 9371909862027747311674) (lf 13490512069) (lf 13490512069)) (node (lf 2056431) (lf 1044938474623098940) (lf 2056431) (lf 2056431))) (node (node (lf 1171471) (lf 3375473) (lf 1171471) (lf 1171471)) (node (lf 1062952877964951692) (lf 981902377114878038) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 1761367) (lf 8412724223781565628506) (lf 1761367) (lf 1761367)) (node (lf 811059) (lf 7231979437793722482700) (lf 811059) (lf 811059))) (node (node (lf 2214797335) (lf 102263507337262) (lf 2214797335) (lf 2214797335)) (node (lf 100617327796375) (lf 1008923970718318638) (lf 100617327796375) (lf 100617327796375)) (node (lf 69825498701915) (lf 846754801915494414) (lf 69825498701915) (lf 69825498701915)) (node (lf 1153056760913395896) (lf 8560136008302017871892) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 990895282853200012) (lf 1008908580172857402) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 140200551833759) (lf 1135030259721961524) (lf 140200551833759) (lf 140200551833759)) (node (lf 134705812644005) (lf 1022408385884373028) (lf 134705812644005) (lf 134705812644005)) (node (lf 3195149) (lf 8560036937906308562980) (lf 3195149) (lf 3195149)))) (node (node (node (lf 139271) (lf 3440973) (lf 1153049060572987452) (lf 139271)) (node (lf 3825541157) (lf 10603626542) (lf 3825541157) (lf 3825541157)) (node (lf 1663115) (lf 8855473085556978401338) (lf 1663115) (lf 1663115)) (node (lf 16175177957) (lf 1022439174357893188) (lf 16175177957) (lf 16175177957))) (node (node (lf 10805715087) (lf 3219847) (lf 10805715087) (lf 10805715087)) (node (lf 11216124826914795094032) (lf 1135030262003892320) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 118211661586583) (lf 9298185957018279116896) (lf 118211661586583) (lf 118211661586583)) (node (lf 1859763) (lf 7231862345302922264590) (lf 1859763) (lf 1859763))) (node (node (lf 12416458905) (lf 139646432821253) (lf 12416458905) (lf 12416458905)) (node (lf 12416639129) (lf 1035953265466703918) (lf 12416639129) (lf 12416639129)) (node (lf 14967070879) (lf 1022421578950361108) (lf 14967070879) (lf 14967070879)) (node (lf 1711436586065756220) (lf 1153012774138593302) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 105014032031887) (lf 126450682920965) (lf 105014032031887) (lf 105014032031887)) (node (lf 11806195463340117327904) (lf 9371783759039157452854) (lf 11806195463340117327904) (lf 11806195463340117327904)) (node (lf 135805324288167) (lf 846767996055027750) (lf 135805324288167) (lf 135805324288167)) (node (lf 3227927) (lf 6789194543922755797030) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1253509) (lf 3440987) (lf 999920076709412932) (lf 1253509)) (node (lf 3154468899) (lf 123155906297908) (lf 3154468899) (lf 3154468899)) (node (lf 14966939847) (lf 1135026961187029068) (lf 14966939847) (lf 14966939847)) (node (lf 17114718439) (lf 138003609256030) (lf 17114718439) (lf 17114718439))) (node (node (lf 12013707411) (lf 10603577349) (lf 12013707411) (lf 12013707411)) (node (lf 12550824083) (lf 123151745187886) (lf 12550824083) (lf 12550824083)) (node (lf 15101272279) (lf 9372081028500401651824) (lf 15101272279) (lf 15101272279)) (node (lf 8523800631) (lf 8560172033800502018062) (lf 8523800631) (lf 8523800631))) (node (node (lf 14698373275) (lf 126452897726516) (lf 14698373275) (lf 14698373275)) (node (lf 105015911276699) (lf 1135007169977434164) (lf 105015911276699) (lf 105015911276699)) (node (lf 17248821471) (lf 1022424877619511318) (lf 17248821471) (lf 17248821471)) (node (lf 141304358953151) (lf 1153018271965249562) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 1297089471455625232) (lf 1135024762768031830) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1613893) (lf 8486484158687564480566) (lf 1613893) (lf 1613893)) (node (lf 13282160193960214593576) (lf 1022425978875985968) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3309861) (lf 1153022671488221232) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1138823) (lf 3424567) (lf 8560136028093227171896) (lf 1138823)) (node (lf 10773348921001831055364) (lf 1135030260326170720) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 14430036163) (lf 1008908577555447866) (lf 14430036163) (lf 14430036163)) (node (lf 909387) (lf 882808887701962812) (lf 909387) (lf 909387))) (node (node (lf 11476787339) (lf 3539303) (lf 11476787339) (lf 11476787339)) (node (lf 12685025421) (lf 1026922980225876026) (lf 12685025421) (lf 12685025421)) (node (lf 14698602707) (lf 8855446079352376918102) (lf 14698602707) (lf 14698602707)) (node (lf 141303419314353) (lf 7231862344203410636812) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 118209782161559) (lf 131951999623280) (lf 118209782161559) (lf 118209782161559)) (node (lf 93696104730989123407855654) (lf 1035930175722176558) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9224371956933029675210) (lf 124809334849548) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 17248985321) (lf 7305649324896429572116) (lf 17248985321) (lf 17248985321))) (node (node (lf 12684894357) (lf 1135007170716205110) (lf 12684894357) (lf 12684894357)) (node (lf 4228341807) (lf 1008923970718318644) (lf 4228341807) (lf 4228341807)) (node (lf 1859779) (lf 1022413883174158368) (lf 1859779) (lf 1859779)) (node (lf 3326211) (lf 990895282852429856) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1155205) (lf 3473729) (lf 1153029269363392572) (lf 1155205)) (node (lf 127005875298467) (lf 1144040757645852677) (lf 127005875298467) (lf 127005875298467)) (node (lf 1646789) (lf 8855419042361449857082) (lf 1646789) (lf 1646789)) (node (lf 1859755) (lf 140752723607612) (lf 1859755) (lf 1859755))) (node (node (lf 1215997189164187654) (lf 3482023) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 34637904994319) (lf 1080981568917209174) (lf 34637904994319) (lf 34637904994319)) (node (lf 52232775720983) (lf 9371954915616207143002) (lf 52232775720983) (lf 52232775720983)) (node (lf 2056437) (lf 8560262104693537964044) (lf 2056437) (lf 2056437))) (node (node (lf 3825410069) (lf 117653515911175) (lf 3825410069) (lf 3825410069)) (node (lf 9076653869361651925158) (lf 1135024762163740718) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101321435) (lf 124809334865934) (lf 15101321435) (lf 15101321435)) (node (lf 2056315) (lf 8191210134026410508308) (lf 2056315) (lf 2056315))) (node (node (lf 88521357615247) (lf 1035930177937129530) (lf 88521357615247) (lf 88521357615247)) (node (lf 139650796044446) (lf 1135033558256894004) (lf 139650796044446) (lf 139650796044446)) (node (lf 9003074085041039229092) (lf 1022420480512458788) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3162383) (lf 8560118002699601379364) (lf 3162383) (lf 3162383)))) (node (node (node (lf 335889) (lf 3375445) (lf 1153029269497610302) (lf 335889)) (node (lf 7046897705) (lf 117658348077102) (lf 7046897705) (lf 7046897705)) (node (lf 1495237412451287052) (lf 9372026955618059157562) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1941733) (lf 1022435875957178438) (lf 1941733) (lf 1941733))) (node (node (lf 11879456909) (lf 3441021) (lf 11879456909) (lf 11879456909)) (node (lf 1466419) (lf 1135032461027147876) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061571270) (lf 9371981940512506298464) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8389566565) (lf 1153012773601722382) (lf 8389566565) (lf 8389566565))) (node (node (lf 50031738707987) (lf 100064484048948) (lf 50031738707987) (lf 50031738707987)) (node (lf 34638576115739) (lf 1080990361923141678) (lf 34638576115739) (lf 34638576115739)) (node (lf 140202699579551) (lf 1022435872601735188) (lf 140202699579551) (lf 140202699579551)) (node (lf 141304224522429) (lf 7010609507207108591638) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 122606218043535) (lf 138547525812300) (lf 122606218043535) (lf 122606218043535)) (node (lf 1441185969377509408) (lf 1026920777310109750) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 9076870068535266394310) (lf 1022424878693253158) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3195163) (lf 6936804525309719674918) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1384593) (lf 3244383) (lf 1153049061109858372) (lf 1384593)) (node (lf 3959775243) (lf 138549069316148) (lf 3959775243) (lf 3959775243)) (node (lf 1843401) (lf 1080987063388209228) (lf 1843401) (lf 1843401)) (node (lf 1657386792662171752) (lf 1044959923018727518) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 14161207443) (lf 10604290100) (lf 14161207443) (lf 14161207443)) (node (lf 33538661834773) (lf 139646432870446) (lf 33538661834773) (lf 33538661834773)) (node (lf 15101272217) (lf 1022398488668962828) (lf 15101272217) (lf 15101272217)) (node (lf 2089207) (lf 1153040261392826382) (lf 2089207) (lf 2089207))) (node (node (lf 120407194820747) (lf 138547525812276) (lf 120407194820747) (lf 120407194820747)) (node (lf 9224227824150620029082) (lf 981886979388424244) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 141302345474265) (lf 1022439171270885398) (lf 141302345474265) (lf 141302345474265)) (node (lf 9445881521099734106302) (lf 1153025968546758682) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 15100813465) (lf 1008926172358901850) (lf 15100813465) (lf 15100813465)) (node (lf 6778593349) (lf 8412724203990356328502) (lf 6778593349) (lf 6778593349)) (node (lf 132506789404841) (lf 1044959919931719728) (lf 132506789404841) (lf 132506789404841)) (node (lf 3260711) (lf 1153024870511509552) (lf 3260711) (lf 3260711)))))) (node (node (node (node (node (lf 90119) (lf 3408175) (lf 1153030368069730352) (lf 90119)) (node (lf 3422904355) (lf 1080983766396960858) (lf 3422904355) (lf 3422904355)) (node (lf 125357547602052) (lf 8855464076158700388406) (lf 125357547602052) (lf 125357547602052)) (node (lf 132506789388457) (lf 846777891659677752) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 7379454317793767374980) (lf 3490145) (lf 140752254074968) (lf 7379454317793767374980)) (node (lf 12550758563) (lf 981884784928833590) (lf 12550758563) (lf 12550758563)) (node (lf 16175079625) (lf 1080990361923141708) (lf 16175079625) (lf 16175079625)) (node (lf 1657386792527921200) (lf 7231790286609372577804) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 3556941843) (lf 10604290124) (lf 3556941843) (lf 3556941843)) (node (lf 33538661720085) (lf 1008906378532012078) (lf 33538661720085) (lf 33538661720085)) (node (lf 12765696389844703002650) (lf 738667312957390860) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 17114783959) (lf 5903633724897170210836) (lf 17114783959) (lf 17114783959))) (node (node (lf 10805797013) (lf 100064618446902) (lf 10805797013) (lf 10805797013)) (node (lf 4094124085) (lf 1135009369000722484) (lf 4094124085) (lf 4094124085)) (node (lf 17248821465) (lf 1022408385213284378) (lf 17248821465) (lf 17248821465)) (node (lf 141304359002337) (lf 990882088712699936) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 1335435) (lf 3309881) (lf 1153029269094957112) (lf 1335435)) (node (lf 15369314469) (lf 1035953267681312868) (lf 15369314469) (lf 15369314469)) (node (lf 1646665) (lf 1144016568389828666) (lf 1646665) (lf 1646665)) (node (lf 109412288176133264657432618) (lf 1130512370738184252) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1155085) (lf 3309929) (lf 1155085) (lf 1155085)) (node (lf 15906152589) (lf 117658348077132) (lf 15906152589) (lf 15906152589)) (node (lf 981902380672499858) (lf 9371972927815693402198) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 958563) (lf 990888684440387596) (lf 958563) (lf 958563))) (node (node (lf 6715326495144419672198) (lf 139648581034110) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 101717107957911) (lf 119852807847982) (lf 101717107957911) (lf 101717107957911)) (node (lf 139103322218715) (lf 1022398488803180558) (lf 139103322218715) (lf 139103322218715)) (node (lf 16443449529) (lf 990888684977258516) (lf 16443449529) (lf 16443449529))) (node (node (lf 12684796045) (lf 102259682131973) (lf 12684796045) (lf 12684796045)) (node (lf 34638576148527) (lf 1035947767908483124) (lf 34638576148527) (lf 34638576148527)) (node (lf 57731139018789) (lf 1022425977802244128) (lf 57731139018789) (lf 57731139018789)) (node (lf 3178761) (lf 990899680899006496) (lf 3178761) (lf 3178761)))) (node (node (node (lf 188423) (lf 3211591) (lf 990910677894496316) (lf 188423)) (node (lf 1035927981061849222) (lf 1135039055815114759) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15638143177) (lf 8855446063959214129210) (lf 15638143177) (lf 15638143177)) (node (lf 1941613) (lf 140750239850558) (lf 1941613) (lf 1941613))) (node (node (lf 1140973581) (lf 3424627) (lf 1140973581) (lf 1140973581)) (node (lf 91277957943850287122169870) (lf 1035947771666677850) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 119311441748167) (lf 8855473103149164445786) (lf 119311441748167) (lf 119311441748167)) (node (lf 2023651) (lf 8559955861018387841038) (lf 2023651) (lf 2023651))) (node (node (lf 10268893333) (lf 125353251864622) (lf 10268893333) (lf 10268893333)) (node (lf 1515577) (lf 1080983764853276718) (lf 1515577) (lf 1515577)) (node (lf 17114603743) (lf 1022405086275698708) (lf 17114603743) (lf 17114603743)) (node (lf 2072827) (lf 1153029266679037972) (lf 2072827) (lf 2072827))) (node (node (lf 122606352326807) (lf 1135009369000722439) (lf 122606352326807) (lf 122606352326807)) (node (lf 4228325425) (lf 837769591349788726) (lf 4228325425) (lf 4228325425)) (node (lf 65427989127207) (lf 124809335046180) (lf 65427989127207) (lf 65427989127207)) (node (lf 3178773) (lf 990896382632509476) (lf 3178773) (lf 3178773)))) (node (node (node (lf 79791760605869320014184452) (lf 3178841) (lf 999920076306759742) (lf 79791760605869320014184452)) (node (lf 11879653541) (lf 138549069316142) (lf 11879653541) (lf 11879653541)) (node (lf 1827019) (lf 1035945568885194828) (lf 1827019) (lf 1827019)) (node (lf 7584210991) (lf 140754334302278) (lf 7584210991) (lf 7584210991))) (node (node (lf 1204243) (lf 3383707) (lf 1204243) (lf 1204243)) (node (lf 3959873587) (lf 1135039058096914544) (lf 3959873587) (lf 3959873587)) (node (lf 9076798001593970114710) (lf 9371981942711529554020) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 958517) (lf 990893082621181966) (lf 958517) (lf 958517))) (node (node (lf 10671579275) (lf 117656804573236) (lf 10671579275) (lf 10671579275)) (node (lf 94905178124558541550665754) (lf 1144052852273938478) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 193520556818520) (lf 140754333892628) (lf 193520556818520) (lf 193520556818520)) (node (lf 9335178535360133824700) (lf 1153024868766679062) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 8191210140627843104918) (lf 981902375437156438) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 13356277955) (lf 8043744286519220420662) (lf 13356277955) (lf 13356277955)) (node (lf 1908841) (lf 140752723427366) (lf 1908841) (lf 1908841)) (node (lf 3211553) (lf 7231979452087373643814) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 286739) (lf 3309873) (lf 140752253747248) (lf 286739)) (node (lf 12013854883) (lf 1144034161180262490) (lf 12013854883) (lf 12013854883)) (node (lf 12027664485213765386246) (lf 9298194941127789690934) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16175145129) (lf 1022425979412856888) (lf 16175145129) (lf 16175145129))) (node (node (lf 5033271307) (lf 3424613) (lf 5033271307) (lf 5033271307)) (node (lf 11879669901) (lf 1080963976731164726) (lf 11879669901) (lf 11879669901)) (node (lf 712787) (lf 1144046255204073548) (lf 712787) (lf 712787)) (node (lf 141303419363505) (lf 7231799293808627335180) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1237015) (lf 119857371717722) (lf 1237015) (lf 1237015)) (node (lf 1499191) (lf 1135007169977434158) (lf 1499191) (lf 1499191)) (node (lf 122610379350227) (lf 846753702403866636) (lf 122610379350227) (lf 122610379350227)) (node (lf 16577650871) (lf 7231844334202947633172) (lf 16577650871) (lf 16577650871))) (node (node (lf 10403094669) (lf 1008906381149601846) (lf 10403094669) (lf 10403094669)) (node (lf 1423205656064114740) (lf 123151745384500) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 9445746397716005191840) (lf 1022424877887946778) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 17249050849) (lf 8191147090228696973344) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1597603) (lf 3473723) (lf 7231979464182001549372) (lf 1597603)) (node (lf 56628540203047) (lf 1144039658134208519) (lf 56628540203047) (lf 56628540203047)) (node (lf 5973286981) (lf 8486466146488078221370) (lf 5973286981) (lf 5973286981)) (node (lf 1941707) (lf 124809335242812) (lf 1941707) (lf 1941707))) (node (node (lf 1207006482650996740) (lf 3441003) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 1062946280492531852) (lf 131951999451212) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 1531287650886631492) (lf 9298239994716249522262) (lf 1531287650886631492) (lf 1531287650886631492)) (node (lf 974931) (lf 8560117989505461846028) (lf 974931) (lf 974931))) (node (node (lf 7896026205551422750854) (lf 100064484048942) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 101717107859607) (lf 138546787221550) (lf 101717107859607) (lf 101717107859607)) (node (lf 138553499295962) (lf 1022408384407977998) (lf 138553499295962) (lf 138553499295962)) (node (lf 15638143161) (lf 7231970434992514236436) (lf 15638143161) (lf 15638143161))) (node (node (lf 846764701211852940) (lf 963872583764852794) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 105015911309471) (lf 1026943867054456884) (lf 105015911309471) (lf 105015911309471)) (node (lf 107598678076771388835266596) (lf 1044959918857977888) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3293449) (lf 999920074293493792) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1237127) (lf 3342663) (lf 1044956072446328892) (lf 1237127)) (node (lf 3825541159) (lf 1144052852743716988) (lf 3825541159) (lf 3825541159)) (node (lf 6107521035) (lf 8855464078357723643962) (lf 6107521035) (lf 6107521035)) (node (lf 8389501029) (lf 1022435875822960708) (lf 8389501029) (lf 8389501029))) (node (node (lf 3288473613) (lf 3252619) (lf 3288473613) (lf 3288473613)) (node (lf 7583703087) (lf 1026943870946803808) (lf 7583703087) (lf 7583703087)) (node (lf 119311441649815) (lf 9372026973210245202010) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056403) (lf 7231844330904412749838) (lf 2056403) (lf 2056403))) (node (node (lf 10805780629) (lf 131950455947310) (lf 10805780629) (lf 10805780629)) (node (lf 3825639449) (lf 1080987063388209198) (lf 3825639449) (lf 3825639449)) (node (lf 140202699612375) (lf 1022418280415428628) (lf 140202699612375) (lf 140202699612375)) (node (lf 2072701) (lf 7969714098252183502870) (lf 2072701) (lf 2072701))) (node (node (lf 87421577519247) (lf 1144016568389681159) (lf 87421577519247) (lf 87421577519247)) (node (lf 4094107681) (lf 8486340043499488362550) (lf 4094107681) (lf 4094107681)) (node (lf 108203214782563847118798886) (lf 140754334023716) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3293461) (lf 8560262117887677497380) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1384583) (lf 3342681) (lf 1153030369411907652) (lf 1384583)) (node (lf 15637815465) (lf 10603823156) (lf 15637815465) (lf 15637815465)) (node (lf 1630351) (lf 1008926169741606988) (lf 1630351) (lf 1630351)) (node (lf 16175194343) (lf 140752723837016) (lf 16175194343) (lf 16175194343))) (node (node (lf 3422773267) (lf 3506559) (lf 3422773267) (lf 3422773267)) (node (lf 12282388643) (lf 102258474123310) (lf 12282388643) (lf 12282388643)) (node (lf 6510288969) (lf 9298240003512342544486) (lf 6510288969) (lf 6510288969)) (node (lf 2023543) (lf 1153024868229808142) (lf 2023543) (lf 2023543))) (node (node (lf 14698111123) (lf 125351036878855) (lf 14698111123) (lf 14698111123)) (node (lf 105016045559987) (lf 1026920777309929524) (lf 105016045559987) (lf 105016045559987)) (node (lf 15101321437) (lf 1022413882503069718) (lf 15101321437) (lf 15101321437)) (node (lf 14093884496544902398014) (lf 1153040261929697302) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1318945) (lf 1035945571099918422) (lf 1318945) (lf 1318945)) (node (lf 14161600707) (lf 9298122883533751631926) (lf 14161600707) (lf 14161600707)) (node (lf 62129454227529) (lf 1022420481317765168) (lf 62129454227529) (lf 62129454227529)) (node (lf 3195173) (lf 140752253665318) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1138821) (lf 3522869) (lf 7969840217733447778360) (lf 1138821)) (node (lf 55528894275619) (lf 1035951068658057312) (lf 55528894275619) (lf 55528894275619)) (node (lf 12027736550504384708614) (lf 9372080996614564446262) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 893003) (lf 140754334187576) (lf 893003) (lf 893003))) (node (node (lf 9597722763) (lf 3408231) (lf 9597722763) (lf 9597722763)) (node (lf 12685025445) (lf 963872585442574394) (lf 12685025445) (lf 12685025445)) (node (lf 6107619411) (lf 9298140915524447191126) (lf 6107619411) (lf 6107619411)) (node (lf 17248952557) (lf 990879888347234316) (lf 17248952557) (lf 17248952557))) (node (node (lf 84023517546404981246148614) (lf 125354929872996) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 31339772698647) (lf 981886979388424238) (lf 31339772698647) (lf 31339772698647)) (node (lf 121510733439131) (lf 882782501033508876) (lf 121510733439131) (lf 121510733439131)) (node (lf 16577798361) (lf 1153009475469443092) (lf 16577798361) (lf 16577798361))) (node (node (lf 14832328845) (lf 1080963975053443126) (lf 14832328845) (lf 14832328845)) (node (lf 2072765) (lf 138546787221556) (lf 2072765) (lf 2072765)) (node (lf 811043) (lf 140747823931418) (lf 811043) (lf 811043)) (node (lf 3195139) (lf 1153022670414479392) (lf 3195139) (lf 3195139)))) (node (node (node (lf 172037) (lf 3350935) (lf 8560145037491505184828) (lf 172037)) (node (lf 100616656707747) (lf 1135033558256893957) (lf 100616656707747) (lf 100616656707747)) (node (lf 1646791) (lf 8265123232001670463546) (lf 1646791) (lf 1646791)) (node (lf 1958091) (lf 1044959920737026108) (lf 1958091) (lf 1958091))) (node (node (lf 9961448974183116652550) (lf 3408241) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 26941189349391) (lf 1008923974879150166) (lf 26941189349391) (lf 26941189349391)) (node (lf 52232775721043) (lf 8486511200076538052698) (lf 52232775721043) (lf 52232775721043)) (node (lf 679987) (lf 990896381021896716) (lf 679987) (lf 679987))) (node (node (lf 3825410071) (lf 102263641554990) (lf 3825410071) (lf 3825410071)) (node (lf 105015642742935) (lf 1026938369496236078) (lf 105015642742935) (lf 105015642742935)) (node (lf 69825498701911) (lf 1022424877082640398) (lf 69825498701911) (lf 69825498701911)) (node (lf 1108019664322756792) (lf 1153024868632461332) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 990895282450497676) (lf 1026922978548154426) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 105015844192414) (lf 1144037459110920244) (lf 105015844192414) (lf 105015844192414)) (node (lf 128108474179749) (lf 1022413883442593828) (lf 128108474179749) (lf 128108474179749)) (node (lf 3244301) (lf 990888686051000356) (lf 3244301) (lf 3244301)))) (node (node (node (lf 204807) (lf 3457357) (lf 990899682912272446) (lf 204807)) (node (lf 7046766629) (lf 100066161770542) (lf 7046766629) (lf 7046766629)) (node (lf 14698504387) (lf 9298194943326812946490) (lf 14698504387) (lf 14698504387)) (node (lf 16980517101) (lf 1044959921273897028) (lf 16980517101) (lf 16980517101))) (node (node (lf 11879456911) (lf 3375485) (lf 11879456911) (lf 11879456911)) (node (lf 16174686377) (lf 1144037461258649696) (lf 16174686377) (lf 16174686377)) (node (lf 122609976533143) (lf 9371972933313251541088) (lf 122609976533143) (lf 122609976533143)) (node (lf 1728691) (lf 990882087504740366) (lf 1728691) (lf 1728691))) (node (node (lf 14563942553) (lf 139646903238702) (lf 14563942553) (lf 14563942553)) (node (lf 101717040758936) (lf 1080989262411497518) (lf 101717040758936) (lf 101717040758936)) (node (lf 140202699612319) (lf 1022424877485293588) (lf 140202699612319) (lf 140202699612319)) (node (lf 1711436586065690684) (lf 990888685111476246) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 122606218076303) (lf 131950321729612) (lf 122606218076303) (lf 122606218076303)) (node (lf 1441185969646010416) (lf 963870381587398710) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 128108608413863) (lf 1022420480646676518) (lf 128108608413863) (lf 128108608413863)) (node (lf 3277079) (lf 6936768496512700645414) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1384581) (lf 3473755) (lf 1044956072983199812) (lf 1384581)) (node (lf 3959808043) (lf 125354929586228) (lf 3959808043) (lf 3959808043)) (node (lf 13624729743) (lf 1144034160575987788) (lf 13624729743) (lf 13624729743)) (node (lf 1958119) (lf 127558584336488) (lf 1958119) (lf 1958119))) (node (node (lf 14161191059) (lf 10604290094) (lf 14161191059) (lf 14161191059)) (node (lf 837769598262853778) (lf 126450682724398) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 14564384969) (lf 138001326563388) (lf 14564384969) (lf 14564384969)) (node (lf 7986798679) (lf 1153029266276384782) (lf 7986798679) (lf 7986798679))) (node (node (lf 102815008776339) (lf 131950321729588) (lf 102815008776339) (lf 102815008776339)) (node (lf 105015911211163) (lf 1144014369366392884) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101321377) (lf 1022425977131155478) (lf 15101321377) (lf 15101321377)) (node (lf 141304358887615) (lf 7010609509406131847194) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 10805829785) (lf 1135024762163740679) (lf 10805829785) (lf 10805829785)) (node (lf 5167947843) (lf 8855419040162426601526) (lf 5167947843) (lf 5167947843)) (node (lf 132506789404901) (lf 972874283179769904) (lf 132506789404901) (lf 132506789404901)) (node (lf 3162407) (lf 7010609521500759752752) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1204359) (lf 3473719) (lf 1153024871048380472) (lf 1204359)) (node (lf 88255274414891845003001860) (lf 1135030260460388448) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15503777987) (lf 1026922976333365306) (lf 15503777987) (lf 15503777987)) (node (lf 909355) (lf 1022424880169648188) (lf 909355) (lf 909355))) (node (node (lf 13624270987) (lf 3178857) (lf 13624270987) (lf 13624270987)) (node (lf 15906349233) (lf 1035930179480633402) (lf 15906349233) (lf 15906349233)) (node (lf 14430134467) (lf 9298167937122211463254) (lf 14430134467) (lf 14430134467)) (node (lf 16175145137) (lf 990882087370522636) (lf 16175145137) (lf 16175145137))) (node (node (lf 100615985488019) (lf 131951999639664) (lf 100615985488019) (lf 100615985488019)) (node (lf 93696104730989123407855638) (lf 1080966172666970158) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956933029675162) (lf 1022439170599796748) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17248985305) (lf 990882087907393556) (lf 17248985305) (lf 17248985305))) (node (node (lf 14832378005) (lf 1144014369366392837) (lf 14832378005) (lf 14832378005)) (node (lf 8523341883) (lf 1135024762163740724) (lf 8523341883) (lf 8523341883)) (node (lf 1859747) (lf 1022418281220735008) (lf 1859747) (lf 1859747)) (node (lf 3416479) (lf 8191201133424225517600) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1220741) (lf 3522881) (lf 7969885255928744820796) (lf 1220741)) (node (lf 819747502366670982) (lf 1144040758115811430) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 14564270277) (lf 9298140900131284402234) (lf 14564270277) (lf 14564270277)) (node (lf 2056395) (lf 140754334220348) (lf 2056395) (lf 2056395))) (node (node (lf 10671497359) (lf 3506545) (lf 10671497359) (lf 10671497359)) (node (lf 34637770743823) (lf 1135024764445753430) (lf 34637770743823) (lf 34637770743823)) (node (lf 48934106488855) (lf 8486529214475047567450) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007267) (lf 140752253452300) (lf 2007267) (lf 2007267))) (node (node (lf 5972893717) (lf 117656804573230) (lf 5972893717) (lf 5972893717)) (node (lf 9076653869361651925142) (lf 1144031961552699438) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 140202833862875) (lf 1022439170734014478) (lf 140202833862875) (lf 140202833862875)) (node (lf 1024123) (lf 8560145015501272629268) (lf 1024123) (lf 1024123))) (node (node (lf 105014166282395) (lf 1080966174076698682) (lf 105014166282395) (lf 105014166282395)) (node (lf 139650796011678) (lf 1144040757645852724) (lf 139650796011678) (lf 139650796011678)) (node (lf 9003056068993060733092) (lf 1022421580024102948) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3211535) (lf 1153022670682914852) (lf 3211535) (lf 3211535)))) (node (node (node (lf 598033) (lf 3424597) (lf 990900782423916606) (lf 598033)) (node (lf 11342766245) (lf 119857371365422) (lf 11342766245) (lf 11342766245)) (node (lf 1495254455082893324) (lf 9372080998813587701818) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 2072813) (lf 124809335324742) (lf 2072813) (lf 2072813))) (node (node (lf 1187981) (lf 3473789) (lf 1187981) (lf 1187981)) (node (lf 3691421747) (lf 1144039660281905252) (lf 3691421747) (lf 3691421747)) (node (lf 8191327264458147414166) (lf 9298240000213807661152) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1024117) (lf 6789194530728616263694) (lf 1024117) (lf 1024117))) (node (node (lf 50031738707979) (lf 100064618266676) (lf 50031738707979) (lf 50031738707979)) (node (lf 34638576050203) (lf 1135033558256893998) (lf 34638576050203) (lf 34638576050203)) (node (lf 17114587295) (lf 124809334915092) (lf 17114587295) (lf 17114587295)) (node (lf 9445872513900345131228) (lf 7305757412386998288406) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 122608365592727) (lf 139646433067013) (lf 122608365592727) (lf 122608365592727)) (node (lf 1441184869865881632) (lf 1035927976699068470) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 9076870068535266394278) (lf 1022425978204897318) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3244315) (lf 7010591501604692099110) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1646737) (lf 3318163) (lf 1153040265150922822) (lf 1646737)) (node (lf 10994520702000933650442) (lf 139648580960308) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1974473) (lf 1135030259721961548) (lf 1974473) (lf 1974473)) (node (lf 13577312605488510992432) (lf 140753059471464) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 12013756563) (lf 10604306484) (lf 12013756563) (lf 12013756563)) (node (lf 29140480991253) (lf 837769590141796398) (lf 29140480991253) (lf 29140480991253)) (node (lf 1008925627905540248) (lf 1022399588180606988) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 2023655) (lf 999920073085534222) (lf 2023655) (lf 2023655))) (node (node (lf 120409073901723) (lf 139646903238708) (lf 120409073901723) (lf 120409073901723)) (node (lf 9224227824150619963546) (lf 1008908577555300404) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 123709890961569) (lf 1044959918186889238) (lf 123709890961569) (lf 123709890961569)) (node (lf 9445881521099733975230) (lf 990910675612794906) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 15100813457) (lf 1026940570734198874) (lf 15100813457) (lf 15100813457)) (node (lf 6778626117) (lf 8855446061760190873654) (lf 6778626117) (lf 6778626117)) (node (lf 15638257865) (lf 140749300326448) (lf 15638257865) (lf 15638257865)) (node (lf 3309863) (lf 990896383437815856) (lf 3309863) (lf 3309863)))))))
set_option maxRecDepth 524288 in
private def p37452 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x394221815923a63a0414e82971a4a373c01a825723aa17d445088d50fde087410283571bd20ca487f8e4b074a251a8eac42d0862399c72d80530086021a3f8c8cf0fe1474e5168a31010d474636686350d7a180c35182970b79473e06c8086a39b0b64043509ba1360f5a8e5c159010d472684f86df0c2e1d428e3c345067a03e40a58128a38b05a4856c3912159470e3a283a9110d470613d821a8ee31d0c29a8770a37f038410051a1a3421df2432c8d110c946f60ac826d01ca021a8ddc841106546e622184dea36f207c44dc8bd113544963a283a922491dc61cf8770a36b108c2ee51b391ca20a43b6c7410eda1ac41b251b1a1be235a8d7c745073644928d6c4970a6614128d5c8db110546a637886690ed5469e31d86d30a4546962f4867ea347110404351658e9a424c1c0909505e60bd48b247db91a61f6a3d6c7ad00cd424e3a68643050e0a24849482790fe209a3d2c6650f494686365837aa33f19943b548b19162189a8cec6710ef5466e32c919988a645ea8cbc7070ef5465639f86f30edd458e3a686d705e60bd48b18524a2b31d3429481750a42147c32186d707051e7e3cf88d8a2831d0c225865322811e963a188730f4a45628c9c169230d1e96438876b0f4a1a9446b8750a323239c43851598e861424283861d22b1463e3a08770a1971d34865518d91b2236c41d518b8ce64402443c6f50edd21ce39f88e511d21e943cf88d710e6462a3d0c7a1110d462e28485070c2e1aa43a8518981f204ba893c74d05da449a262c4eb0989461e3a682ed075e0df28c2c74d07661e028c1c0b503c946063a6817f22a945fe38781250689139645a868289bf139436484dea2fb19b43a086f5075a1db28bdc6730c8945e622a8451006145de3a0875122eb44d48b9c7410de219a43b645d18b2617428b8c59b0cee108c38585e4a2df194c3adc6df0eb545b6132825f0b7922ae3d288ab0c4d45ae31382c3115a236c40351698b36167c12048798f4221e28a1c74d2285459e46d8872a2cb11648b1c457006145863b590d9a1b221ca8afc0a307e20404018515d8726197c156515b913223aa8acc6af0ed5455e2ce859f0061455624e85510a49454e46f9151917a215a8a7c17702f600c28a6c54903d1452e33f914991b2236c45b5147a13222d28a2c80511ce22d28a1c3950ecd4506474879f10e623943d288d70ea21aa4282513f8cca44f63a0876ca2770e4415651398b32197488051378e1e049419f5135a2322392899c6d709cd44c6404889991a22262897c277058544b61c8837aa1434284313512b81ba0b6a889c77322260b0a894c62710ee22f44585127875e0dea892c2e706c9448e24e870f0aa20494273476b8e821daa890c50508be447e43888e710a1447613b82cf0585446e438911991ce235a88bc8bd101544563a0827707560b243b99113901622f4476511181e20432887c051047d443603388250f5b22cc3d645d380a2174c120510b8082097c1048228a2130cac1ab501780a2098411f4f3191aa1f9a795c49d0a3d03de07b80f50db10bee36586d709b90be617c82fb05fa405a17ccf3105f23caa883c03f02a2021a87ec5d7087643f22ecc59b0bb21912882c05105020902881c26104be0ab2880c74d0506191287ec05121f943fe0288263010d43f6121802f084943ee34d848aa1f3014c21d8086a1ef23543f750f184be43c287ac00b0002086a879c155040143c60288209048543be00680070002019c20787a7108b234c42250ed8f4a43ae46b8758a1d31d1c32d86ed0ec1439e2228086a1cb43943ac88d70f4a20a446183650c461ae2872c6150c321ae41b290e3918e234441650e180f613fa0bec48f09d6130a0bcc17902fa00c286fc8e7105143763a082e70dea0db485c876ca1b7430c2b350d98f3e23a2848d0910a49435e20e8030a19f0d241ec50ab824a138241fcae119e220fc46b87a510e2239464390cf21ae427c85550d7889642ae663816b215520fe41f8cef19e21d0436f87510ca6321a41fc6e9107d4336438849107fe1e9442e84ae907f33c457087410cbe1d1c1cb90cf0ece20fc439879f11d2433286ac7470cbe0e5c3748760a19f14c486750d389d6159a868c5990b75432e1be837f0d8618c43b350c98faa233c3e050c18e1e1b62855d0c1219e1d048648ca90de642aa864d0c12192431c66350c9a182433c3a090c90d5e141430e90caa19f14d429b8cc719521d2c852c16b2149433685490cb8ee20e945ae50c98e821dac30e9096a1831d042988555198e156c65486f3092e4302863c74b214943063b5861d0a0920fe3a0852b198e14d424890c08f471e8c41f50c5887e1cc2861d099110143062958cc7190e112c28247578eae18641b250bf8e9612742a684530a3942f63a5849d0a9a114c29250bb8e8242ea85ac741216a1e9446b90b110561e7c47490bb8ede1dc435286130ea542c61b386ab216142e647490b791b620aa85ac741105223941b386b10edd42ce1708364a1630da430c8752a15f1d0443888730f4a1e7c46b88e90ea2184c3b550ad85060dfa855c76b215319b45ae50a785da0efa852c453093a1492851c62711d2428646d88aca13f1d0c84b509d87ce10d43758404a13720e484cc8e711c9425e2488504a12b148c36b8380a127148c848c4a3094a00c2847c7090f01) (ReplayFast.packedGroup 6 0x22b42d48307011e3a5450e408f92f616a41838109060a23cc01e803300ce1ea446a87b5011e0ffc25585a7015e3a62047c03d0086023c68b8eb106ca0d8e1c889c4811f16440198043011e023405783630ca2271431383911c4116a62c8803f1d0e023c2f685a70b52358c31345ed8b2200fc0218d591e8a169431343f9807a010c04580911d0e0c1c4ed83ff1d623a4c0cc8eba843340b451c8a0912f6010c8e68a29007e01042f682191e423f2c2558fcf0e4e0d347de422d92f60fe4757822c9d6b25ec757c2e1138a1cf601e804105061cf21fcc043239a28a41fc8e8f9d1e3a561ff89da9d1f00f402080431f0a033474e43f9941225ec02191cd145223cc01e80330912085c7478e95060a041c1838a1d07fe0fe425585a7002a1e6446787b7015a3a6675787271d79287674686911d1a3a640f9848114393a660218f9b1d9e0a3423486449d2b00fc0218e87019a3c3a747c03d008603240638e950b4e3a62116d1f9008647345148a09205a47f47df86db0d76122478a8e8f12a240b451c897b0086473451488f300663aac084810700ce1e9c3d488d311aa1e543da80a9007a00cc02080431d3a3a6c1fc822d00293aae01f80411d8211bc78c4e8f92a248043e8c95112f6085c4798075007a00cc02180771e5e0c14084810700ce1e9c3d488d311aa1e543e887b5002a02a41fc8eb51d5644240898e8e9e2b3cd44a84f0f9e1e169c78a520187320e9452791ff8ce21df279ac043239a28a4504902d23fa25ec36d848912423cd43de8399073a47144e24f3591e61eae3d580b88f7b23cc0198f2f0212019c3d388d30f7a02e2797c8f3007e00f4019804100863a1c05487b511aa1ea4033834f23fe0acc14189c5070e3cbc2d38f34a3ff0e141c8830b138a20443a2827711ce20a41b24e8d807a01043518639055d3a1e01f803d00863a342d38e86a3fb28e483ec0430bd60ff483e51f9a05a01a400d807704811eae01f803d0066010402187c10f7a233c46987ab0f66019c0848e851e360ffc05550718082010c2f583fd1f9540b650486bb00864734514807500f2122433785dd08d61204211919d13b628744fa84ff149e0ffc29b84eb20e13efe02191cd1f7e28a2813c66f0bbd3efe187897b00ea0104021807706920d5c8168fbf0b4e409a504c4891412293c37e919d0abe2482852d0df107128262408a1d14121bbc37f8701147227d433485370ed6425e47288e71102434a504c4890086473451484810e62282403a807909fd21c643888e71102159a504d0a513b619443a083ff23f228242259097223f447c22d51f98086153483d50a5943a14c429a85371242282485289f49e3b1c0427a87309e3300fc0208f211e3a172478c51cd8b321bac30185ba8e7b0e441594641808200f48e64489891200f4020873d0c82473634f82ae9d0322f444845cd8cd21732738c8cf0f56019a6b3c0671ace086a733c5ad0ea6385e44788d111b937a60a580869b673a042794d8186aa021a462c8d30fa11fbe27e80868d8b05543f746bd91b6231435c44898e7a473424486c50d7a385c39a869f0c1e38146c0808702aa0d546f48db29cb707d472d87d49bd31d243a683b90796392a6c0ce711c0a1b3c362804f009a01440298d811a8a37a473384e3057612fc49f47c991aa1f22244c48923f147ee03380a91a4a1ea28fcc74b0a5e39ea70bc69f0e5e47e40718e1723f638128fcc72f0d3e183c70b8e0523f2021c0ab91fb87a636ca8fcc04d00a2013c36286d10682385c7028d811a8a37a418b82bb126547de0748114a3eb053409351f399c632ec29c8c9e9e633cc43da51f189fa47be24480869b9f0e7c6e751ed98be47ae1cd8c16a3d31bc437c8c16a3cf0b841738b74a3cb0c7c8f1c8eb103b234440e51e18dca477e46888c70d71204e46d881290d3233c43451dd8fca475646987bc9d0321a472dc8cf0fd138e61cf83a317a5389e44d882e9b9f0e745b34d2591aa1ed2649c125068126e60ab87ef81c2021a39ec7ef239a1b3436286350d7a1a8c3998c9304da039439e8d25010e43fc02985df137228ea39ec73d1a4b01040218e811b9e169c72d473d81ca1af4362873304da0b2c649808721fe18d436686c50bbe014c36e864f0d7a1ccc1a387490e7a1d344dc89bd14820e241cf83d7231a1d4a4dcce811bd2172473347efa39a1b3436286350d7a1fbc8ea89b90c061a8c2dd873304da0394021808721fe34943a68e3f071a37661c489629a4b18d436686c50bbe014c3a68a3b139234941c3897c9a4b38e46ec85c91c4d26e68e686351a4a26e48edc26d0c1e1a8a8e6c6c50d7a1834515c4430e6126e68ea87ef0c8247344dc8a291456475c04349b98e9a38fc702838907a226e44db8db323b3038c04351cda3aa1fbc3a691d91c7e0e244dc89b7239947668ea8a2914564732692c7ef0d8a1af43998e3f1c2e0f3469251d781660ac28eac7ef0e9a324c71f860323aa31441c38bb8a3ab180c5c0c38d07122e02649c6c50d7a1cc40ac87328fdf1fbc6d981a51cf51fbe35e86c50fde1ccc6498e16a3a31ed446a87d299271a7c1e98e04940314d464949ff940227fc0434a119422284c0434d67a1ee1ea2692c69f1c091fbe3f7872f0c1a47447388e7b0356359c2558e5b0813010c20447efa3a21d2436286350d7a19ec351873104da)) (q (ReplayFast.packedGroup 6 0x23c02191cd0912001c39e88290d8e166c2f5882b23fe23f44908e4890571b1c1dc83b70abe46722f5c8c70bd520a639e80070b36023c02191cd091220ac44888289057023c370873d000e1b1c2cd8043239a12241c6882b128e2524327899b12ae47fc1da88f69057023c1c6873d000e1b1c02191cd091220ac8ff88f3139a0e7442b8a2c91e70e94724482b800e18f4020803d0e7a023c1c682af05961b8439f8043239a00fc1cc8d651b9a0c141eb883b11b6236441587530c82193c4db4069807a01041594007811e010c8e68489000e01a439e88c792421cfc4b6892912c2193c36e866d0712276a11fc6730d4501a6479806900ee006c463823f0be6010c8e68829905223f2481c6fb21c923f60348077003608fc02080431342255c5168a3f077227341d085910cd61be41178fe71f660e2413b85a7235e389c2e748f392fe1bf48ff83b311f9231e38185eb92fe47fc1da88fc800f023c02191cd00d2006c03b8007047e17cc2f588c711231da403a807706ae0ee4370838d124222441a49022918f01d403b83570dc20e344638947125e252432783a30f55231e1c686e1074a22441a48391203d22464c889930c9e1eaa2f5c06900ee006c003823f0be601d41ab84890e7a20a44d083b912ae28fc1d085ea90531bf48ce91ff0abe0eda405c277235d1d5639f87548c8309dc85945f38bf61bfc8134007811e1cfc02191cd0e06001c2f9873d1016251c4db8b8112421902405c1ef011e193c370873f007a01041c6892113361d4c46b88d911ce236c414883b07b60b2c157834d04e642cc4dd45f389121c0c003880b008647345168489000e1c0c2f9880b80ea01cc8ce91ff039a15dc10047b5851a19122f9c08f071a1cf447940078e06023c39f8043239a12240038947071a17cc51683a50c821cf44db46418cda010c8e6827705c20d944178833117a210440588f122e628942fd9027069a08ac16582c28be747fc1da8914869b17ec019c66f0d45001e04786410e7a1ed4490864f0b221b8439f803f007a00cc02080430cf60e344cd8f891f9a3c8c75187530276033446f88d9117a236c448883b0b5a179c2188e8d05960f5c1a685f31146229c467887f0f6e1ebc054800700cd1ed6244808f0e7a1c0c3da91ff12051ed61cc8489011e190439e8703071a215c8ce83b5071a193c2c886e10e7e1ed42f38e668f6b231c3388e8d051a119c3224641811e122432087b4900b125c29c85068f6b1c0c8ff864f0dc21cfc1c689c5100a1ed42fd8a3f129226ec1d2866d13b709dc456c753223246ca3dac38d00861ed449089da8f6b3a348ff804312ae27341ce87b5051a22b481b49dba0da169c82e49c5871a1c0c8ff864f0dc22014479899b8f5624861d2839f1269240e1c688f392ae27341ce8856915b169c817480585da0a0c89647598a721daa320c08f0c9e1b8439f8399100a17ec3208949071a1cf445689ba8c8301dc034801b100a17ec1208399011e193c38186e10e7e01cc01f801709120e343d5873d10ae46741da80c3118e1904139828d0eb2235c473882911e63ca47648f25057623da479c38d0e7e0bfc1b28902918f00fc01e8019002e06e40d785130309215e32786e10e7e27344568956900b023c42b85a71d1a0b2c1cc864f007e0e34370873f100a3d32456c27705c20d94876882890af3a3416583990c9e00fc021838d0dc21cfc7a388058ea60c143e8c8e30f7b1e8c1eb47b5947e19bc2ee90270bb311942ec47ab8e7e45d43a945ed8d2219122f5c22f06923f7a2e3c8f122e516a68db83fd85be0d2418e43d5a22e20ba047c08f0086473474a8a28845b438c35c408f8086473451486e3091225441fe808f0bce010c8e68a290d3e08b41ea43fd874a480437e8a4e87f3239c40243d5807a010415782b504e60a0c1c289c50e8a0d94170897a845b164441488e7111616ac32889da84330ffc729408f811e01046e6808f008647345148e590b4e39fa057c24b1bc9023e2448043239a28a450486bb0db63efc8168219011e02bc4bd822d07aa00f40208043018e171a1eace95147241c4479803d0082010c74e808b0f5508b68168043239a28a450484890d761b6c7df8219011e02bc4a892011d2a01cc00b80690082010c76a83d51f8902be0f78a39133625ec74682cb12a2480433583f907fa2484057822d05c227141d791c4815f3a3416580c71d0e02bc41e88bd10ae276c32883ff08c50ff60f78073007e005c03482c7100a239c41c80af07fa169c79f83d51d8d0ff6039803f002e01a40218ec307aa3ce21fcc03d008209cc13b8363056508b64bd81ef14722544335822d07f241f43de43f98fa217ac1fe8073002e01a4021905b1dea0f560e480c2845b3a344a882cb07f209e41638805100e239c46d8839115a16a4057c305060e0f52047c97b00864734514808f1d1e3abc0478219045a010c8e68a29007a0104057808b0b8f3a5474e40af843208b44a88279205a28e4335807700d2006c120808f008647345148a0923fa25ec36d86bb0b2223cc01e80330082122475581092402019c3d48e8d11aa0b2c3da82c71012234446385ed07fe12a40578ea11d36341c2e386b88bdb01040218fcc811f08641168043239a28a4504902d23fa28e44bd86bb09123ad474682cb12a219ac900827907f20b1c40388db1056) (q (ReplayFast.packedGroup 6 0x469e2ee85e30c523c8c8d3910ea35b44d43a951ab90c623828d3c2090b79409e81388e0a3431d4c8ced1b106cd465e32884eb0dc6123c8c4c3ff22db12bc22d915110c145a6296875ea2bb09948875155a2ce1412896c6df205d448632d86ed0ebd16ee30485baa2331af4474511590f2200a84ac65b2129444e1ff8fcaa223026c061510981f243f60a58126a1db09c430850eb85060e02872c26d06ad438e3d487ff046143761288e709f6719447d94fcb9f96389a859c8e922ce389a858d11b0ea5233e8b3879f119d42b61ff84eb091e1b8c25750ab822e4276462879ca12b1bb486850918a5a1d8a847c62f0ebd41f637e877aa0e3179c2748738a0db112c452505b8b5612bc4318892a06f14ac3af502f8ca61d427efc4531fbd40b633c8f2aa04f1e842b34fe9892e3f9e22585049fc719e42a3877a9fbf14a428e4fcf8dd21cca7e6c26f0c213f2e2578fc590be21d27dfc0f9024d3ef632991769f670ffc2d54f9b8dfa3e2633c877a9f0b0f9c2124f4d90f2141274cc09f0f39389e225909e9ac71d0488948e78e86448246dc73f21c91d5e39f8756813b013404e48d58b32389a469c48723e1234641991c6919f1cfc8e448cd8e964242465c73f216116ee2cc85ba91931d248d048c38cda445245ec74d212922ee1d490dc9167164c74c48b18e1e358a448c6c9112119063a28640915f011c8fb45cd8b261732362c26d0d8920163a08804915300e48e048a58e8646b2451c14b2211221e3a0888686d31d141b445ab8b2216aa085c0370215087601c821c843f00e410f421b8072086a056c035015902a601a80a8815700d40554117808e045a08ac0470229044e0238112816f011405b40b9808a02e205ec045017902ee02280ba846701241194235809208d2118c0490461088601c82208823012c20844138096104a207c04b081d105e0258416882b012c20a476f8e821dba2e7c5930b9d214e46d8852911b236c44647af91ce1eba44ac8e71129206647388188f3722cc3cd47fd91661ff23f9c8b30fe51ee645987b8911322cc45247c391661f0a425c8b310951e6646787989093233c45147fb919e1fea3eac8cf0fa91f2e46787ca9083233c42448219082208240bc841102d218e444886290b3222442c48a7917a22c21f2c8bd07c9223e45e88ba902b234440a485f91a2217a43fc8d1111d20de41b88a890df20dc437484f906e213a13fc87f04fd210e43f88a6901f21fc40747ff90fe1ffa3fac87f0fe91e5e46a87968fbb23543ee409f91a6027a3fbc8d30fed1ae646686b89007232c35c47b191921ae23d7c8c30d71189e457862687cb210c1f2427f900609fa033c7b100cd1ea63d780668f4f1ea4033479d8f4e019a00ac79d00291e6e3cd80148f331e6400a47978f2e00527a3c3ff0ca21b8c23080a7056608542d743658e8a0d921b6c74506d90d9e3a2836686d71d141b547518e7e1d423b9c7410ee514263a185088a1b1d0c28645058e861412283c7430a0d142e3a1850a8b5b16442d645af8b2216ba7a2c04f23e917ae3a485ea9e7f166c81344898e8e122279cc74d21593cd63a691c49e5f1d248ce4f2b8e92465a2e9c2610ba53c9612f910e9e4716648b64f21807e444278cc28322b93c5602791889e1f1d2c8aa4ef58e963caa76ac26521f90906028824084870144121424780a2091a212c05308491dfe3a4877e8efb1d243be477b8e921dea3c0c7490f013b3e3a4908e848b014412245218e96148228fc74b0a3d0e0e3a683828a4b1d2c292451d8e961472291c74b0a451d8e3a387628427167c10943f38b3a0fca2f2c59b0bc904a602781288257013c095412f809e04ba096c04f0259030e02680c2821b00fc0864127809e049a2dec5990b7916fe2cc85be8bc7166c2f145e18b3617822efc59b0bbd17762cd85dc8453010411444038086100a203c043080d1016021840486f71d341bd437d8e9a0df21bfc74d06fd0e063a683808b8316642e047678e8e1d9a3b2c7470ec91d863a387608ebf1d1c3af4e938e7e3a4a746c73f1d1923f602088fc9d8f19548e64ec38e96469a760c05122d11e56021909c813f1e5400a409d8186027404f864487df10942ce83ef0db13af636c81031d453ad631e8289050e1b64757c49f094200c2751c63d1d453aae7218e411aab12ac6aa4ea38c7602948ab4ea19f423a7680f83d31ff93a6e82085c91fc53a6633485ce9d2b1afc36387309d271d0c3a28c3e938b1bac2cc85bd0e6609a44e24e8f8dd6180c3984e8d8e861d046684e878e0219cc2cd85fb2369399e02984de9c4f167c31e8229055d33962c8859319c9388637886f31955358e2a290aa9ab33bcc15d8fe893370d544cd45bb8dd643142dd4d17823a26da683c70109c21b0439a4b818cda19a45af473b9f4e169c7c347398e721aec39d4a1d88aa030405247ef89f61fba504c14d02961cd24edc6cb0d862716398873302b20d5a4dbc4f909bd266e1a9808692c31c0c30783530e6523f60378021045120ce02780510689171e41988410b8d23962c9866b0df22392463c64f0dba09dc1d588c691e70d1c18448d9a3562362472c22f0b9d231e33688ad8e7e22b2448c6c109921cd242bc8e711ca45ca415c6dd0c9e1cfc87548298dba193c3a9c73f0ea517ce2cd85f28bd71bf48ff408f9f863cdc182901e800f) (ReplayFast.packedGroup 6 0x4e3476e44db80963be46a28d43272213549c5804b1df201249c38edc89ab135426d86d8a723012476e939100963be419a820f270e090a9c8c26104c63b941e98ee8a717012476e804b1df24e3476a938b271f052c39c538d86720cbc39a538b82563b5401587392713098c12153878bae176c3984f21828e3c827ebc2c11fad4e16130826f0bc50a1e179828706f54e0e2f2915d0bb94e0638a87210db117b634c85eca6ff013c02681eca6f705fc8b1937aa6fb0a241c0537b82fe0a241c151638dae458a144c643050e0a24466537987623b3a9bbc3ff0b554dd637a913ca6e700ac114525d8dd249729b8c7c30fc142be3798497215d4dbe8d6876aa6db0524094536ba236142a9b4c2df0df61eba9b3c8df111e19f28b1c52508b2458a9b2c49d09b94d8e211870b09b91d663798758a6c31c0c925535f8cba0ac29aec5e70cf9492e3a6924aa6b746ec478913ca6b305fc9535357874644f29aac55b024a137a406c25b019e02a416a8d2510194d4e89e861f06c94d46176837aa69f19c4795534da3ea100c1f384dca6973a0443b45ab8b564d2622d889390b2224a862c409088243129a3c53f0ef54d162208408a68719941cf92aea6830fd422d533f90f223843ad533da14a0f5a99dc70d0db14ce6104910ea66f1b2c1c0488d911a22da99ac1572667038c1005331a13244f2997c6c90e6d4cb6370932b87161d4a994c21505594c9e2e4908ca64b1b7c3a85323907e3362990c60f000e021a98fc48b01b211ea98ec0fb01fa1c5e39187170db14c6e1608230a6330c1410d531782564c5607e80fb0db11f16207884f0f894c4e013931181aa070c061530f829a133c094530da4561842985c2ef06ad4c26179828707014c1e2e48232a60b19742de53038b9208cc20a884f10014c062d88404a5ff1114245868b8d2a1a2c32252fd909e1f6297dc6750f014be61d2839d07422f5297bc08500fe19ec16d52cda59a1fb297ac08501060d5a979c44320154bc6072848aa5df110c90984fea5db0b6c975c085010213fa974c0dd05b60214245526581024992007c113001e08c2973c7bf25cb349405452e385b609b41378738a5c309b416d52df90720f6296ec1a1055d4b6e0d282b0a53f192c94f52d9885a39c296bc08505b54636867918d25ab192c37092d3871a1d4a899c70f024a44cc8bf43438c5e190c156433b86861b2c19d52d18046100a967c89b0f614b363fb8232a59703fc36c52c9841608a2963c57b09fd4b162da82288feb018c02f806504361fd43e787bb2587042c00480a8a5831bac2de433186620c9c36c52bf8b6e101295ec7f50f9d4aee18b820504694ae61f38f850bf21012939c10b24e6045295bc0ed02c604543ea87dea56b023405481630fb61eca3b6d09921be1db2959c83b107242dc84c876ca5631b543638340a55f1d1495688a7105e23b43b652ad8d5a1ad4955d13d255342e41b252a788a6155429252a59d5e4a1426e812121ad4a8e14190eb07220bcc15882b32543099c114529fa2961d4294ec2df06920c2294dc0e121e54a6609a928b01da4a5e3e087d50229468e02191a280231eb403387d7109e045c008840ea52b127427052938a6a2cca65ac5370a7232d2948c613227908b61168640a51f1ac41b2528d81da044a945c09101713c6e01b803b00723c6a944c32b02594a1e3d488430be94a1675784e08b9b1bc48b9915b0b994a0e36586d709c14a0613b82c69f0b10d47c2527f840a086a93ecd61060e372a64dc6e1174928066538a01193549ee36e9176a42f0ca490b50c3a31e430c2b5437f85060dfa93cc48f096149de0a4812ca4eb042c939c7c90fa549c63368772a4df2054185526d85be4892935c7a10ad149a612b87aca477194491d526785c20e1c1b3526580f60b6a931c44b08c149863748730a4bf3ad41bd525d8cbe0e4c3b0525b8de61dba92cc0f90251495e357861d0a090c7e1a482df063d4956141839106f5494e47788e124a3463c3b786130d4a1d42927c3b70ef9493632f8760a4970bb436c51c189d247026b1c66d1ac5492633b870b08461772923c62506d949161c58640a48719b48c752158dbe1d52464d21511921d82920c6e90e6948fe1778240a47b1244283523b87fe16ba867c38d219d48e68bc8644a46f1d4489a876ea46b3ad41c051b58dd646d2919c6210a0948c63298c7ca45f1bf43bf522d812e00c2915c6ff0bc948a616f86e12449487e173921e99531be437d8ca8a44f051c09351b7a36e0c72912c5930df2477a78ac5e70bbd0df63708754825f04bc78a80fb06f9488e3d788d6a44339c43e044c5891e131290fc2df1709487632182b0a4370b9c1b35219829a04b290bc2630489232631486311191485635d86c30efa18e41bd521380f6122a875c39121d548461528644a41f0524093520d8cba17028b2c17522c9482e32f83970ecd482624784aea40f1bcc275876f218615a2902c28306f5480e36f84eb0eaa23642b4520190f223bc3b751ff91d21e7c3a851fd8c9e1b743a851c5892247128fcc155010d46d637f91b4a3ef19dc36086bb0846177439184dca3eb0fac20151f18e0a19d43bd51cd8dce477a8e2c6df215f233c857850511d247128e4c88311021e7c84c87510c261daa8e3d0990a0a471630e876aa383179c39851b58bf2469a8d9c8790a0d)))) (q (q (ReplayFast.packedGroup 6 0x52c195812685270a9c149410182024b2aa1dc205046150e62218086a86f10e404354358f4e50ce69293cea8631c6c39380f6a85f1eb4435c86b09e550b64278066a85700b471547eb8f5a1fac0fa54298e3e1c4c98a5427a5b24fb63e0928a856b111c9f642ab855618c415a429385261912055c08b00be34941fd80aaa84b4bf42095423a192044a9f6c15727d94cee015910f04820bc499d54218bae090aa0fc441080950764b78228a837022c054541987ce10d42015417888613faa0ac43f09fd504e04680aaa8231c1c2ac93e69cb704d472d8114a81f09c4043540d865e502e1318356a81318bc23d525983764962a03c1c10401501604580c70171500e30194018caa1a8a9ffd315025117ae3c485ea924f073c9f7432d81e2076c0944323865a0c8c36c4925924e249404352d980964b629fec019003e021a9fdc20b05ed005e00b801d010d4b0e69292c2a7f30fa420248978d7a225c2e850fb888a160487d47ef89061fba9fbcf8527eb19dc2ef53f38886053426684fea57f110495f53f1858202da208c3e30b921042888c1d522214fbe0a69258a7db00f406d8086a7d711a42398644a7d3110c2c3848aa7cf19e43c053e3870e0e74320502d8ab240b284dc6f507460d2484d913ca7bf0fac20353d78a5e066487453cb83a649629e3c4bf02294ece0758305021516d62da910aa53300bc11444d3826a03b472d811281fb134c07e8128a1cf03e47a250e180fe4382755c24b040a087a2dec27104d216f2002c84b0f5a00142074e4581ca439a715c43d0805384e04880b69bdf440c1204deb9bd637bc1e98e089bd70f3c1e88dea9b7b026c8ab4db9897e360e06492989aa718f49d941199b06197c35f83970ec21e0c3c6878f0c7a1d9c29593e302324a841594827809e014495847cf8f9e2a941cd8a928f9f0e7c1d18a80844301c4035848a823316642ce840727c618f403486d30daa065c05980b103520a648758e2b02321f3c8ab8103044209b439688a302960d5c08f81230ac2209c6a98a6d073e29fa6a9ce450aca390a413cb7f176e0e7c75547cf80e24f22110c827027616642ce8407009e455c073810b0f9a1fcc3e780af04420f3c9eb927f1b7908861108db88f9f16642cd93de82331b542cc859d080e18f403486d30b36167c02891030486455c18780e702060cbc08c8087104e11143e74827a78e354a3e7c13b02161f343e787f3104e384c6de83cf1b71384e110825506a1088670993a304ae08826a7d3cb1b7238241838d4e9c570a649e58e2b25c2353a715d3c908864f9c1838e1f095638aa9f3cdc1095637129f1c63d0b32167c15882ad045202149e44d839b06197c1cb86bf27c61d9a9f2d0990edd4f8e31e81a327654f866a3813f1b51360e1cb865f0d7e1d8431e87671b0606a49d953df888a3f326c1c63d1b06065c9d9c2b325420ac26c1cd470b3216742038d83035e03ac9ef8d9927c24ecc6cf53e19b460c1c31e859b0b3e04f412a810b0f9a1f3c3f9882727aa0d446cd830f2206090a9efcda3053236749df83cd1b3d4ece39693b2a7bb0c0c09e810aa7b704cc0748112a7b31b1c36a81c903860d129ebc3cf1bad4f1e1e78d4e815f4f1c0578dcaa7ab0c1c93f53d3828604ec6ae53d181a6025c06153cf819a4f3604680a8a54316642cf92a0a7974f2c6a983011a914f2e18183051b794f262c093a0a78f095c1288db4a78b00ec01c8dc09acf08146b348358f9620d2961c7c925854f0e01b803b1aad37f69e18dfd049a37929e1c25b04a237429d6c43927594f0634f90ec9e63033404680a91e6207d29dfc5990b3e4e7a9dec5a71b494eee09a8114a773012c0238d76a76f1b1c36984e308d613829dac5990b3e09ac114505b8ca20ffc82d4e6f9cb212ac73753b39b4a12ac6d453b18b32167420248d580e601f406f80e511a94ebe2cc859b21da3f3470a53aba756366a9d6c59b0b3a132c21253ab8b92369a2d4c6f90742239411785a8a73300fc9cc53a99b9635841828e12a74f10f49d045c78756171c32053a59c260f4c6fe53a39b72169c7064e119b5638441e98dfaa743037c2454a2b8d8e1afc2228a2aa73f09a41144e159b6238541e98e009cd7398473584bf1af94e761308240a73709c41ab539981e602648ab53978b32166c04180810c214e561cb93938dda1d9a0b7c17302de00c29c8c6790abe3b3a9c7c5390a6a30aa9c6cc290a6e30da26dc04709b63b2a9c5c20f05ed25be32e90d08bb70534267812a89b7012476e896f065e3ba426d804b1df23c84764938b1dfa1e5437587231dee442c2ed8f04a7173c8476484ab1dee136c02587951df125be26d804b1df225bc3ca8ef692df3c84764804b1df225bc26784ab1df935161f3840492df25bc77e804b1df2012476e8ed51a8a4e3c0954d4589b603c4764804b1df21e542558ef692df012c77c80491dba3b5478284db029a04ac07887950e4e1bac7648ef71dd2442c2edced9060a169c4b744db80923b740258ef91a8a350c26d814d099e10e49c5812b005a4c542ed8424a717013c19c8335065e1ccc2eb83ee89b7136c76980491dba012c77c938b270e012476e804b1df235146a1938d005a00ac07d824309aa0214212538d8292012476e804b1df235146a1812b024e13540e2820f1de6090c13082631dca0f1c774538b8092) (ReplayFast.packedGroup 6 0x3a0416882d304fe3ecc59182cb15fa0e4446e88150dbe2c445ad929d05061974994427f8596112c8c894e70922192c36f873f28ae117c1ff83fb014e02349e687b70f7621242f8944704e609fc103922517aa302c1c8935eaabb53843c5955b071a2bf2aadd4e12ab3192caabc6df0ea2555646f9553911e554616786670d05553e36186cb0e6d55368a48752aa971bec46d554986920c2aaa3c05100a617923fec7fd0fad55160b58aa0a43f487c9125539872254e2aa1c44b08bd5486a908ffeaa830e44a4c553f84120d02a9ec209048154ee06686830c3a117aa9cc52902ea53d2a9bc0b923bb47740fa55358fca07d2a99c3c707a63e8aa98d275022554be075810aaa5b00dc01d84b2aa532c549248b1caa470b741c154e18f221e2ca709522a263164c89855238f1e33d2a70c78f29c21e2ca918bc52a523242a95c4530a7a1482a94c64d16ce549e167866727c653b441754e58dc61934a728fb2aa4b0ffc225864d22a2116aa91c78f18bd54861e48f8caa3f0e7413b83689f5712ac7d5551d8736486a449c89324c5546e99e8b64aa334cf45b34803895e218c4015517893a1b62a8ac2f10061543e285862506d144c637b91de8b9f0b0c89885ce9e2b445c44782c30cfe08ac78a51298922199c13b87450c9a539c89486ad0d6a543aa89c0f30219544653e948f14cd543e3a2887510f6477c8dd862306d9543621f8402a253112c894550b808200f4155550990760f5aa83c64d0c923212a82c1010309540e1e883c31f4554061e88ff0a25344a4a7354e18f221e2ca7054ff81f24b2aa7ecc13059e2c3aa7dcae7059e299aa7cc2ed24a920d611583fc871f20d41c754f78512458c1c054f58a3e148436b8643070153ce1c186390c861e04a78c6c90a4953be5718a91045e299aa70c58129c153ae2c986f9045e0042a70c78f29c253aaa76c88f0d05539e24894e6a9d70e443c7828307020bd41768bc5182e0d24a75810d2512053c80c8f9307a249947f854eb836607ec57554e98e0213827a3ce8122a23d1aa73c44b0a155396446867ea9c71ebc44554e182d22baa1f4c3e9080d537e333867ea9bb17e4a6dc6ff0bbd53661f48402a9af1bac2fc91b50b7f50642df4813902620eaa6ac1530219534e31b8524a9a317a46794895912a22d2a67c4910a155336027804d03d5532e1f884a6a993047c01842fb85f63d1427354c794d20e8454954c595220e8453354c382d252eaa60cc1707422d9aa5fc78b15d552f68048f270956400aa5dc2ed075e0e0a8aac3a326e91d663ac84970a72455447454b9915622d2a5bc27705ce08bca5ac31d0586445c40f54b3829604a29bec17f26f952c60788128a95f1bd484c90df227a187c8d754ad8c9e1b742d654ab8a5252a2a26c667289952a6a52816f294f147c29084a508b200c2a52c4a308ae1472a51c65929430a0c156549f871209dc41491b1235d52761c4875311ae437c1cf86f5235e187c8d6547f91ae187ca3f549b85064d428d2c2cf234952662949164a3171964229918aa3df0bb41c051ada35a44f2243c48723dd46de37c822f236e5252a4bd32d23624912a4ac5e911c9524e3cd87e102c5524617690ea912f164c44b53218c1a4c82952c55b254948d63a69234a4bf1d3492f50a38e82428a051c63f014547fe32591fea917192ca4540038856000a981c42d2605481e29b92069d6b1d3475a43ef80a60fba473c44b11cd4d6e37a935aa67b0e1c99e52098dbe4822a26c64b2899396e0768e5aa6773b0499d538da71e4e32956c61b25593f2e2488fcaa2271b8c88953758cca4dd2a30c43d28c1476602791d8a76704f49d94411886210429e3c139278d4f5612593d4a3b719648ed530784a24c1a98cc25526314ae622092b887cb16541f2546784d6519a2d8c4450b614c062229300a58b09ac962432d828e0cb29f9c57127e550861329420a4ff092c93f48d58c5623529cac65b2729354e3158d52a51305440864d4582964a22459c6f1116522be09988ae89b7011426d4435886a35129c8c3b527214bee21f93b08c5b1c1497d44898c5a1222792c2091e494d6e1d4935b2249428e2c990a322e5028e08080a30309523e1c382cf267952361c682cf0fa24b528ffd1ff26e9522e8d69374a9131e14874548782b643aa99ec39d267a4f8aa42c3970ec9520e8dd88e30ea93cbe37e8f2ea90307e40fb8086a8ff437c1b2547da8321772a3dc78d24b951e686c8772a8ef184c30c92aaa8eb1c342f251cb84da472a008c6bd10360c72002c70b0bc5000e02584bf0022001400187d7022d51ce0428083221e00ac095547184a2169ca37c205043951b62ad84dea8d71bfc2ee546989ea137aa33c5b70451519631c864308f5518e31486390559518602180df010e008c20245b18b621022a2fc70109cd51760a98157037139161378e448143028c0508644a8b7038c2454f239e460902a2cc0df0371515e32994558896116a8ecc14923b13cbe3c48f2ea8a743ac880945182e205b48ab544f81ae02728a4d1490d055136167867ea8971b0436487349123137c380889109b9512606487c1074a02eaa11d28b01da508a004d1d5118a02e40048112858f199c16354478b26198c45553938cb64e4aa22c8f1231d510e1128212a8831b0c19f543f8c964cb2a1ec285014922ee13b88baa597)) (q (ReplayFast.packedGroup 6 0x1af48ef88e911ba4a42adec7430ed623acade88e88f331c343cc430d85c20c32955c3ab0cda09dc95555f5a3be21d428245f78bee1a8a3bec7090cf21df2af9d0bf031a42f231cc639056157c632c82aeabdf1b5ca8a84570a494a469488750abdb05cc22c8524abd7196415855e98cd21742af3c539156d57961d5933086d70b8413b836aab6f0e2cadb55e385da05d487555e18e1e1274092855109c154561779514abbf0e2456a4ef582d63bd2aeec0c903e957661cf90b48eff1dfcad283710c6e5762aedc4530aaa148277ac5511de9575e28e81990a49432e0ba852b219653d43bc87630d821b0caeb55d9893a153c29255d782ea14ac1c086430a4557560ba90bcaba7154c9f354b1828e52c29c1c4230e1619dc9c155d1874a4cc2851c6692145573e859876eab9b56ec55555cb8d961e02ae4c8e1205d51f6337947ca2d7164c335822f22d545868b08e26a8fb17dca3e90d0ab8f14c488fd11f1c4d571643c8e26ab6b56d45bf838d1891570e7a59087095641e2ae0d3e316a556feaaf90eaab7b477c8b392328c471d04311549da8ee5272addc395232555c63a290b72ae14d4e29c91c4a40314e49008804a66319b489e52ad8cca192c8d646b9a662235a311c6230d72477c8dd88eb26a5188e31192ac859302d416455b9ab5e312c1d28b18ab6f520c32055b587120e1c5da55b3a09640f42558f36887710ec26f4def856608246f755b19f6240ac1e9900eab5f0e7c1ce8b52ab5b032426955ab8aae3b3a3bfc7070a9e1dfa96bc07f25ad56a62a98f88ab4f15743bf509382ea424aad2c54f1e5553ce2ab83b302fe53caab8d5710d794616383855d2309568e24789029d9f0ed476755a1887a1022acfc3ff188556761da855d1d9d566e1c9949aaa6303a40999530a13b427408a55998abe4f9aacbc16914e556560ab8200ab2719d42ee54df859e537aac8c43f0811563e1ff84aeab1b2184257558b808601042e0558983de06baac3c3b31e6956162f39248a2271244889499f8f22267aac1c209055d56069f18b4aaaff4f8c5984c938e1e324a40bc755102e238aabbc6c705da0ebca5d817b106605dc8ab556b80a63abc26a8102aabf05a41df554b85060e448938acca9c3034412d87ea933f05743c594e1133e4ca662e8bc30dbe0e243aa88d721be4ca2481c3890e7e0e6c1738902aa8318ec36c551d85ce1b7caa5499f933e1e2c0ae951ca85f10cca17551d94962934aa0499f8f16057464794e10f16057436f86530ea2235c86f8bc3133e3174994d3e316c9267ea70815d0f16333c36f86530ea2235c8c894e702b6267c1cc8f389347535c675499fa9c205743c58bc3199e1b7c329875111ae4644a73815b0ac652441c686df0ca61d4446b919129ce238c3d188dd102a237c8a8844b09221cfc60a90cf05be0d2494e922507ae0c2c10a8cf101a20424a6b81f519d61f9c1ff8d25279e11820aec15d2ad625560b5827f8a5254aa0aec9550f1609fc0ae839d16612556a70864b04fe0e2436f875311be223c0ae895526521874167868292ab0574a7086df04fe1e2c4aa895984ee2cc24aac3890c961d4c46b90df2ae2237c39f88a70cce2cc21afc10503610576a70827f0f1605741ce951d04fe53843c5899f02ba0e7436f864b07121d4c46b88df12aa46441af94e716952556381864b0e7e511c4d18b5b16c21bac32e85f921a250643ccc6770bb9057636f864b07121d4c46b90df02ba1894225836505c22eb20aec6df0c960e243a988d721be237c8a885632aee09dc13d827d2af62bf417092670dbe192c1c4875311ae464446e885f11be45445a5895512b22d6c32e84911c4e057437588db0f3214ecaba84bb16c212bc2fc955eaaef437cab8864b0e7e0d9445382e10cce2bf2a8ec44b1695268e8a8864b2af5267e13f878b133e0e6c1ce8b10933f1e2c13f94e107121b7c325875311ae437cabb91912a3a237442f88df22a21cfc2b195712afe267c4d18bfb16ee1244713815f02ba0b848ef836504f6560460586eb0f3214ecaba84bb182212bc2fc83f512dd1e6643e879907ee116aac0c6df0c961d4caaed55d11bd55fe1c482e70dbe192c3a988d721be46bc13b86df0c961d4c46e881511be1cfc57e8b4b253a124410a92252aba2d84a6b8b5aaafb17e4924557b87fe116aabcc1431e6155de312844b235e2feaa8ed51d29ce2feaabac6df0e7e55ce2479130aae3188c35a8364aadf114c290554b891e552aab5c78b04fe55acab6c39d14d155aea70864b04fe1e2c534949714fd4a563809294aac3179cab5427fa9c209fc3c59560a98f12ec8ef427fa98e09faab5c3470e6d55a6a908ff0a98f1e2ca63556797ca0e84598556597f60e845a554c787320e4479a949b298d4cbe360932e84ff15d43c5827f29c2558636f864b0ea2237c4479551164509fe13f94e10dbe192c3a888df111e1e2cab0556382fe52eaab0c64b2a7255445a5555f87ea4342aadc3f5283909fe3c5955b04fe2c8aaaed1512a770ffca2b427f84fe556ca7086df0c961d4446b91910f160bb4875815b29ce2cc213fc27f2ab64ca63c58b308f77085494e427faab6538436f864b0ea2238c3d188df111e45443c585632aba09fc1eb83db2a7605040fa87e910921a0ca2b86870cc60ffc1fd825d0be109fe36f864b0ea2235c46e88df22a2) (q (ReplayFast.packedGroup 6 0xeac8c7569387465a468b981ecad1f427c43c9252a51f463c3b7861f251d5a360ba8524ad1755748fe5687891e5a1ab44c49107fe12ca93ac0e9026649d2b43c4eb095d447e225865107fe447a412c7f310495a1635891a0ad0719241ff844b223d4d4e3799352ad0319948c748d991b2434ab3fd555205d59f67d98e170ea559ee2f4963eacf319241c49555105159c62af8f88ac8f591c3c0566b8aa657a2b33c6f52939591e0b594d2abd3114c2925505a9ce51e688d912ca81f012c02495e89fbf1074273453d8a7a3f7aa01c39f071244f489a9214900b14e4a3c8804a3af451c89e51bd91be223ca26507b8ed2267a62ccc512226309262ac6eb0ce21bf46104a9f8c9655420f6c1ed153d311621c84248a3b114c2a9851c98771c0439b4c2fa282494c3b788790d5e587a610c6550c06500c74785bb237a1cca2a5c65923ad028605095048a831114a0741ed9842599c622854b03da30bc3c785411876112cb359647189a0ffcb388c590a721d6483d8665081211fc62a5671acda152ab23c54b2cce31143c79646acd7599c2a48c448a83599c62285410a95599e0f68c2f184259ac2af85552cce3162b35c54b184207b4617966d18b259acb33d667187559ae2a5966b206f195c3c686e9206d599e22596670eb159ae610854b03da30bc62a966b110622048b3909920da4d5c61d8c590aaa59b2b35cc550a9607b4617966b1876155427585670a6e59b462c566b9842152c0f68c2f20da21e4477935718b259a62af966caaaf157c7cd53578a6e1bcc8cf4c5781de0b8c58ec44d089e59422a5cc570dbe152c46b902f1841152e62b854b188a2c7462c81ed185e1bcc29b90992cce1daa8e2c16b254d2c7662b8b1d18aa42ce2af8f2e963b192caab8b1c8a9742cc4cf90b318b2152c7cd517f8982420289bc79f225944ce2a58f2ea167308489688d7213207b461786f32cf107b60f68b8318752f3e29a91c485e30b7c37386bc83db30840f682f1188907b60f68bcf0ab659ac8598c591e5e59c2859c6f50a6a45820f6d66b272231640f6839905e231146108b83187614d4859918e970705ac85e49bd8a6a463c46788e885e312045c141ed824a156c4dd89bd226e44cc8bf841d05e20bbc0f65137824a1c3c2ad89bb137a4d5c1318237226e1b5c17884e7083a07b601880c102ce07b29abc9bd137604942ad824105de59a426f967b09ee4d5ab3dc70f024a0bbc19f81590ab626ec4de81eb017e13dc04356698e1e049419f89bd1376156c20c935703d602fc4cd53578e1e049419f81552cd1448637a935697072e0c29687010f1e1ba427a91210e6259d439a5679aba22c725c1cb1d18ae59c462c83a518aa0b3cb35870109ea1b7cb3c86c1253e179c39b8347291a2e0ab3cc6df2ce2316462a966b116247fc5e756778f3e4c929a0c5e7116e42544299340aceb1114876567386925232b38cb1d18aa1574b36955918ad59be3259324acdb1e0c7cd566bacd631543338b1cacd72c743368c590aba3cba86cc5350a124364443566983f2021ab33c66d16395996130962eacc71bf43c04d678496359a007c7d50ff6003ab30c08b016d597e09681270e024c52b2ec72709921b62b2dd00b1f533ca425590049e2f3ea47d684ab1e2d596617a8382acaf0f2c81148939f660ffc44956558956116a88ac74320da125c88a5093917a14ac8495653821a06bab28c79b0fc20582adfd5bf24a9572643c95c8ac9f52b470b91fcac9b10bca2b564b911e20baafec3892bf9591622588a6abfb42dc3cf91af0c321d4aafdc2d72bf94b3612592cca15f14d4857523b8dc648eaaf4c6f12bd1569e38395a6aaef18f4abb4fb38dc63ecaa83c64b2a0d4e7e105939e917b14ac1ca817507021b0cb2288bca11f0b9cafd880a8a8314b40b58541211d592632f9484ab271c14ac945bf9e4a16fab23c52d2241562e248848f1931196e32d958aac8b18bc3b356439106159ab20d1b1101558fe331867cac7b024495b563b87ea179c84a5639820a06cab1bc13324e558d60b581e4a4e703a4939563384ee0d928cec389233a1d52b0ec70b2c391d9629687649deb14ac77a563199be14d4666562f8502443a286d0b722ce1432b16c6b31fcd58ae3268682ac53199433e52398ce648e2aadc535246d0c8602480470641491e2f3955a8a1b491c2865627a49233bab12d0b30ee5588e2198e70ac4346ec478883110f2125c29c87730c3a1432b0fc5351fcd4b3610292cd043d587621184e6ac3745cc991508f8a3e1484360908eac33034472d549d85ce0ea4a4e56178c5e18dc351428b85160a6c322561581e653522f0c66f0bc14b3e2c992cf11c9200e2c883ff100522ee33688baac274924531561182ca04840f342e98b2e0ba43d7535f85064d7ab07c14702555836a3b91acac0f124430a4cd399a60ffc63d54f1803e581a948c55308a653c4ad447518cb21a8a35cc36523621d4a2fbc66f0bed185694886150c361ae43a8560ba92e2edaa45c665291558263258750ac0f01b4086560584da441ab01c591244647f2b00c41d07e549be93788dcabff4344a0c91a6abfb09a4a3191daabf708bc416881d063948ce46e88d723be464491955f982d6576a2fbc6550bed57de33291fea1cf05ac87350cb872a432a464c3951191439e385842326c6439c27352918e7e) (ReplayFast.packedGroup 6 0xd1c31e862b18be0abc1659518a72f53446764ec38b3e167476144fb8b32166c9cb9675272e529c36386bf09f64ebc4cf8730a75f1cb49d78e7e89f70d4c36386d50d9a16642cd86bf19ce267c73f8e9509f613d41f78e650b923b046f3557585c20e2c18454a7adca529aa79cd4d095637caa53d3970b32166cb3a93971cfe3a54a79859b0b324ebc6738bbb146228b49df8dcd09d2046467692d50dc2237442f88d5133613dc653848f2aea0bfc25853afa77e37342d392fb1cb14e5e36386d50d7e5b749cb96e32a8a1cd4a538447067a0d04b7393af2dd3071410056e78d8e1afc39a84470b124ebab72c1190f255b8e2cc859b2dc301fc03e86109d8705bc76156df8a663312b6ec6c70d7e046439987370b0e1e4aa72c5e929c95b6e0d382aead1b1b54363833d06e25a32b6bc6c70daa166c2cf8241067a5a368ad83bcabb737ac6d18d9f079a3672a79ca4b29e6317452694f58c6618ec36a862b28a553ce36386d50d7e53ccaa294f5294e1cd419e8341088e4ebc0e28ae8aa8b0464a5254f58d8e1afc39954f3a9ea53caa8dcdc70b4e394aa1acda51a2a363c066813b286953d65e183470596546aa79d4dd277e293452586d30c7a1b54315859f0b3a0abc0ca80b1034e00c4081811f15d1537631e862b277e0ab26dec0f91b79529e36385990b361afc1328735088e1842a52c99f0f25517e33b842328e93f0618183051f81473e22191cea813403c83483cb1f614d8605f80e303d545660b49158a4df19742fc92c0a2ff1514a34846f03d545661d782ed05060e0a86bd26f0ea543061c4875a93e3545486048818c1a183c043475fa1ae22044da89f100a601343c786e90af61d7c87dc6292811435e4e48881136a27c44d690d713a2161c2bd908b110226d402685890af6161c02790fb136614e47808f731f62360ca8250fb80a6013c85f89b122fe3dca86bc881136a27c42c38f9a910327c444089d11e5e158c11048818ac601b403884ff135a27c402784e921ae26cc29a8567110622048b390991fce46a4246961d03d9435e4f8907b80a6013c24e945e8a1b114c2864a19a35207b24f9c07100da13fa4f8c9f100da01c427f855b120927c62a48904913b52940bc94a68ba317eca35452784c6443a1dac3b50a6e14e465c43b5993a14d464a41838dea0e8c1fe4181876a174444e81810306149c657853719be2b9c0bf85292bb5149e1ca81750a6253d42938a190a6e27c44f994f69433286450d94f6830733d45268a4b21250606298845323022b9c3808453230242f40c0891d0306247c8ab849d0e961ba49b0907b0db122762e895d5113941ee17d805305e6435c17d489d876a2274574907b157a14dc569507bac8e174217dc6cb05f522762e883b5113a14c4526817f14965a3244ec5d102fe14c444e937f26f641ec85e89f0a0f714c40bf937f26f614dc8ac8a18913b174444e817f2a561744294889d875e05fc298889d11d21e7c83d8a19143643ea83dc5310a6e41ea87dd4f7070a485283dc17f217a48544f889f3070a53da44ec89d0a6e41ec8be90bd167541ee85e8bec913b2d3c8be8bfe8ba30ed462e85d1188e14dc6188b831541174629495452a550ed6b6b83b520f605ac94843b5a9e65b5c1d98531170630c42298679163e0ed45e883990ba211ec0ea80bf254e4a44aed848d0d9222740f690fb0bb9227637d8593045e59b462d873f2d8e2e122e8d4f32dae0ecc6238b8318620ed42e895f90a56316c27585bf189e482461145bf8dd616fa410d4dd0cba17e479292c08b7f17e42df45d188160ecc1da8bd1170630c437d8b1f073207b4335822f0ba2227441083fd17095b660b58f0eadaf2a84298891f123a05d4b46c39129ed591e0ba827ea9e753cc29893e708a61b24b4654f3954214c4a7986fd2c8d53ce29886c927cd0dde0bf94f30d961b5c1bb5537811654dab6ac3d1079640e2b69c4650c89489e0789226a86f014ca1b56d182ea3ce2401c6e31005439e24e90e6ad9f052c9e556cda0763ccc2559046ad971b9c93656c9892e44c2b63c2df0dce0d2400856b58cd65ad2456c66d115958863799620a2b70cf40e883408a1b19e423d435f814e0d7a1b6c539092e5884286836d11d2187c3b948b3a2e6456c45956c5886e1092aa0c2e10dc21ae2292c74b2a821492b61c48f0de6188ab60c6f10ee55afe364851b0ef54e2e11e9474a11f1be484746b5892247322f2c59b0e16108c33b961d0db21794092931527150b26164847a8d671154060847a88c71acc35386ad0d6a236a22ec4630c2e1172b50c6532a854aa6b5088d6915b22b4b5f86ab25515afe89e86a511595af61d49374ad77192c3a956b98ca21b743a956b790f223bc43d91bb2d355ad61d3880b045e0f5416156b38a06229a283c5090a0e18743578772ad630e84a4656af813200c293dc64f24f55ab633683a50ee5545e3a59516ac1b1adc35786a9071251fe1cf8705a8ee5834a3f87528b7f1c1433a95930b7e177ab55c0491acd0ddea69878085130ddc14456a987a615b270bce171f6552ee13994baad4f40142d38fb8ad4b574452f56a387120e7c8d6520987fe44b48d592089c2f385c89656a1a13245f2b4fc2552959471e8c891c69ac70eac13b8d62ad3b0e8c443569b873e4a3ab4cc66d074a463ab4bd135231d49e62759278ad2b))))) (q (q (q (ReplayFast.packedGroup 6 0x7cc0d28d46a29f37146ab8e4f027e394c94381f3034a36926e2c4310866393a6a4cdc51a923aac8a78de09b8b37047558ddc99bb4ff42cd8e6d04324e24abb943528c250e4a2985c90d8e1b4c396899f1b8a337472784eb195a138c0a58356a8c305441ab5435a8c239b410c93892aee50e4a2985230c564e64319826d0d4610b402480af278a005c3968dc51aae546c0d68199034a50d2a30ce6d002e06aca8d53898b36167c9c45439a7324ff43c893fd0da6005c73694390c765184aeb84370b3616742a68424a8c314bca8d54539c9a169c6e153fd802e148c31593990c661a8c14b80e504da086497a85991d2a05646e691d2802f148c36386bf002e1cc49df93990c7a18ac35082ac912725fc4494dc58b4e35266e284ab1a914e9668a8d1b095633f200bc72d02b239b49cc8523043218cc315859b0b3e167435f86a30ec24bd413680e504864ff400b8007006250dc5208e659bce17247324e6d8a4639fc39693a50c7a18ac134826d055a148c7368e570c7a18ac1368269055e148c25581a71ac14e962918e571cda0864291835702a24e92a1cc78d27314f064d28a41045e256a9ccd3bf27314ebe0729438a74b12ac6b05399aa8a4e626e6ce7f1cb2169c6e65399a732166c10c859f04da090c29185991cfe39646e68de70b4e339c605822f16b54e8e9de8daea733148c2cc8e7f1cb2373470085a719d60b3c5ad417782ee05ec8ab52fb8c7a18ac1594e6f8dc639ba6fcd4f31bf149f631e86d5294d453e2558d4a9acb16642cd8445278123560e490f2904f086431e86d50b3e16744ab8b1112b60e6c591914f0705148e10c827106ae0544397872b0b3a1664a0f8d648433046410c44fb87a2387a10cc52314a6235441384fb0c56086406f92fa8433148c4138bc506aa0d4c9df88d5043213ec31985990c564e646b0927d1c6e0a7435194610e5a4e8c72b53998a462f1452988d504324e640d3863d0daa38dc1c09321870e317a291c8d504324c8429193a4a7570e341c48b88a74b06a473b5321a6422354413859906a60d54a30532191aa209c10c84fb0c6618ac2918d611cae4c8414e86a30e5a4e8e2558e6ca643235401e82191c6e0e34449c3890c6618ec36a862b17122604a294523a642209c13888d5014e00f410c84fb0c761b4c2cc83550c1a06b40ca80b30a46266c8e98a0f13ca193c4495321a74653744134e6f8c9e59f26b2ce6f1ac9235641388d5277e0d1c31e862b055e0b2c9908c5f16ce4cf45e253a38d3e13ea990c8270c5618f49df84fb055e0b2c1a394c89b031a8431580071b014bee1aa872b264123561c8863d104e18ac9df82b2904f209c46a513b8c7a18ac1574d9f81620aca413c59b0b3e367c9ce8d9f2562209c36386330c7618f436a862b067a071489d83bd00d2514a89dd2b1038a062ca4883bc9b3f367c89d92dd8c5618f4156513b9b3e4b72707c265048137d603e8081040136de0ab87349b3f13ec51688d50b12383a516c6c70d7e1cdc34d873491ab13ec10c8a2d0d8e1afc46a87330d424e92516cdaf11ab1a7c34d8e14843313ec363859b0d7e179c10c913b0e6e1ccc2748791145a1a846db8df511aa33747078d9f1b3a0f3441488e10f4215b2707c0410886209c36386d501c6055c043825f275e0cf246ac4fb0d7e179c36387370e661e446fa84430d8e1b542cc859f0452442c46a8081067a0d04b3a96e9275537d636385e70d7e1cdc22184fb0e661a8436a859922160d04b3a86c70daa0d0419e81ef0082209c2cd95db1ba20a8cb4694d115c9374670783d31bea17246e84e0f9ba617247074db79b6e1b1c2f3913b0d7e13ec39986a10c7a18ac15692dd8c7a18ac96e4db789f61b1c35f85e722761ccc3508a2d0e6e4bec9d193bd07a636dc2d38df2aceb166c2ce84cf084955de6da85a71bb937ae2cd859f273928b610c913b0b3213ec36386bf0bce1ccc3c88cd7145a1cdc27486a12cea55dc62983892dce37acb72856c9bd714c431d86d303de37ac70895d70a5d5b9e27485672dcb220cb71c79f242959d62cc8adea27718acb3a93bf04325b8c31e96e5227600f415756e58c7a18ac4148385055944eeb3a93bf11ae437cb72862b0c7a26044ad93e322762742b72d6e511aa266ab72c47f09f55b8e27d8599145a28c446a847f13355b7621e93b0aceb0b2c1a3821909f65326315967529925b5e3508006aceb1b1c36a8599130228c4419838d07321f463e88828a99313ec3508d80a94f51441c04d81945603944cd42198bce13ec36386330c561afc5298a4f04321a8c4b08733145603946c052b18b36167c9ce92b0843308645e253bda77a3662881c19b030e3a8a10cc5e70c7a18ac10c9103277e0ab435084faa20713ec3c886bf0d8e1cdc3508a4f14a61b1c31e86d50c56110caed815701c6021c100957716ce317c1ce83871c36440c9d7d6e9068108662cc84fb0f221afc2f386c70daa167c10c8737275e08a4885808501020d0427f812515d54ebe9d78a4f14a613eca5394c9053a54660d681a11c215326363863d0daa18ac15794c905ae0d041de96d729a3047c0ed8ea2a75f13ec36386d50b320cf488593af299318f431582af05ae3b029d7c6d50d8e0cfc5278a530b3e167457580b1299108662cc8ced0b3a529c9d781ad1922101c10c54a7949e55dc57553afa77e) (ReplayFast.packedGroup 6 0x10946f94c11819e4f32212c4251b4a038c0aa8d8f043234544118d2504da0d5c9e680c71a6e013408c8d8105b510966c782191a2a50cc41142199b1e08646b993bf1b821094705825304ae37cc6b28e56884b017c608872f1cae374421684251c9a1f5c3e1846f251634da608c0df007a393c6e28c110856395c0a58e4d04e243e210cc04904324e246ee4d739bb635cc07588230f92042c18393bf1b81376e0aa80df007a208c87b813f0266393c6ba844321fe47646ee82691bb63702705cd8f01d6208c3e48da50276042c9df8dc1060e387c705829d1be5382e6d2813b1b1e00dc0688e710f82382c69b8e1305760af46ee8e4106524e22705c0371b4a04ec0688e710fd211c472a81f50aca393c3968e589a9b03ac6a64e098332394a6edc1a127aa387a601c2631d81208e3e98c0310464e22601cc031aea03a46ed87d3088610dc7048e4e9bb7300c6ba87d301d21b1c36a86cd0b361afc6ed8e4f276e0fbc704d3c71c99376e6018d750fa6056445784b5104a39546cfc57109fd10966ba859b0b3a109c608872f1cae10b472684251acf12d44574c11884e1b1c36a86cd0b361afc727842b276e3042622c3a31619300e72c8ddd180637cc126814b009200dc3958e571ba231143d380c501a2032c6d28d370b1a35760e18200988b04fc3968e4e980739641368ddd009200dc3958ddb1cae1cb41288e4f027e1e9c0628230904b12d42cd859d097a13047278c451c99208e197830f27b635d210cc049008e37741978d7480330864411830f062e0c4c70d8d751c82006400f882529ea0eda412c1c5038639044498d369047208c6e08205049e367c10dc351104a086a411c2671cb20384118c6a105b5086672c8823046204c40a08145026e36947278d750b16013c0788219038646fa118cc031ace357412780491c120a6468a80350f4e1e7469287f70462002c0544e09809237049e2820521c5359e6ae8823007e093c024863b0c7a0c3c18b83131aea390402780f1244e455c70d81db03a202946d28d371b1e0a640a08d671c264f149104d5d849e16642cd84271cb2376c6ba83171aba376c6ba806300be395c2168e4d08de34dc007c0bb001e1f026b3c0c9019a34dc68a81db012e03140614823a542208c18b8d751aae3704182813d278601246018e591ace376e2cc859b084e37446ae8e569ba3109c6e2842d2cea3932411cd57027a093c6e08205060a08c43fb882306a1367e9508dc1060a3822601c24f1ba237041028d9f1be6376c7058da50fee300c1188d750692386c07880f91aae363c9d987cd0fe649fa70dc30f062e0c4c6ba8e41029207140934e0b9bb636943f68dd11b82081493f93191c130c046ab819d1c3d376e1e780cd1c3e0a7468a4dd1a54237cc6cfc0d1019e0f346d28d151ae7068470f4d5d84de1a743084d4d8276042a6a4d38919f2383466ec3d31be530461f78e4c9807093c18b8230934b059c8ab49a187462bfa449c59b0b3e0b041238ddc904f03240688d30902f18f43158d9e843300fc88141779ade03c46a6401782ee005c1d080170732209c534417784322c4410c89a1134a005c1cc863d0daa4be41c181771525005e44980170432205c4d089a50c561afc1c287611a92305a449c0171c7a005c10c8e4907220ee200bc2190b36205c60885991816224c2f38c03070a046460b864f1052237c447801705961a7466e8c14802f18f431582190b32205c6058119182e224c2f38c03070a20a446f8e81295a085415780172a31300e4498219102e35cc2f382190b3630442cc8c0b0dba593c10a92dd05961a7460a8663253d224e10c859b102e30442cc8c0b1aba17a460a878d1126086440b89a1134a49f410c8817182e2f541c483b91c35224e10c88170b3630442cc8c0b1aba17a460a878d182e1e4460186c7002e1afc39b84e91342269436986d50d9a0e1441488e10f4215b444981ef21e20a5c6e88e11087259d40d581ad0332374e2378ebc9127086440b859b182216646058d5d0bd2305436380170d7e1cdc35084431125357610c88171aba35ce08c8c169abb086440b8599181635741c2882911be3a04a5682151ae6086400b93a916ed35ce0d58e769abb086440b89a1134a38dc6a4c38924fa2f5267cc59b0b3e09841214a3f807e167c2ce809b01e600c2449c63d0b3218ac2ce82af035a1014a8d481791260e4440b4893947e086400b83b91c160d2457e48179126386c40b82190771205e44980171c12205c1a4897f24f9205e0278051102d224e00b85991126007c03688fd130204346a748938232224c5278bc5070e49f462f4893871a224a66ec6630cfd28fe2cd859f0432091c51f83b91bb608bc00b8e0b06922efa51fc6d521d6166c2cf8219048e005c51f8dd31bb60efc1b881bf1bae0f3c6cd4a3f8432166c9e0822f147e514240bcd73062e375a291c6f90cd60e9ca5b44ad892e1bec91144a99b4e366c2e48dae8617399473f4017802e4ec421e8017a77e005c1c293990a460d1c10c86330b3218ac66e8c0b09520414a308bbb04da0b7c351878d19da1b8440b830a89534ff439693fd0432166466e8c0b0b36339c51793890a4602bc9e28017070a39b49cc867b133e335c6e2914f286a33e46ae84ad095239a43ae8ced242a17d446e88a1244a43dc16f8d48a86b12ac2788d5f250e)) (q (ReplayFast.packedGroup 6 0x642d3817700ba03142cc859b1ac234bc20885c9109a289c3ff91cb257634ca6b0c05119f2472c958482380b6017c4114c4d82ee032441386c70da6337421b846b1a7a3134270857b27421a846a14c4d8192209c21b8d3d2cea34ec00c84ab0352349a413cc4d032e013426b803d012e455c07388271af5352e1839272989b35bc026803d012e455c07381771bd635dc14c805500b6017400c803b08de31347318d7f1bca372c1f18825040a35846a5810b0f8e1f3404f87f321e9352e6b082991b960c1c14e8e36989b05dc14c80971ade11c423780c5189a37ac00c86c70c6618f436a859b1b0e36146b48d91082208146ad85c9109a1e041c18d8d03da1ffc00b83ab260d313604b804d007a455c6b780c51a96356c62680c29ab7076c0614d4b8da61b5408181a91af531360bb82991aee025c026803d22ae039c6b7847108de313436a86bf0d8e1b4c2928deb03de016c319863d0f02079c1c18017104a047c6a58d5b1bbe370c6be87f30f9a042c183829d1c4935f6a3880189a97013401e809722ae039c0bb8deb0b320a6402a805b00be00641fa83e31afa352cabb8de71b2a1f1c422840f097232d42c38de09b2b37ac14c8db5009a00f404b915701ce042c183829d1bad35f600c83e30b36172420881ed108e35f46df83ab07522c2a6bec019007616642cd82050b4e1e5c0af8cbe989b1b5435f86c70da614940bb8deb00aa006401d863d0b32166c6f18dc91b2a35f47308e7d040a0f8c2d385c908222b6465f884703b61e5c1c1815f189935de2228d769adf025c026803d22ae1b4c36a810f0206039c0d488269047208c08a4d1587c6103a413c10f00b6017c00c847108de345472f811507c6208e3eb884b081d05de06886d30daa209c704804d012e00f48ab8177021e37ec0cb81a9020505de6b784d70daa1afc36386d308e21494026803d012e455c0bb810500320fd46fc8dfb0af6208a6fec42d0f5902be6fe8299015d37ce6f98d752771382e2cc859b1c15383613891a29c1728b43084825809e209200cd6dd0031382606880cd1a1535e60a181351af137ce02580491bbd3776012811f0185355e6ab8e5e9bb747747094dd384e2441a6e8c6d30daa070c0de81029b830ea400b4da5840226960b289a49b1f1b1c35f87369b030524b744d778b32166c34f8fcc9aeb0cbc9c44d579cd212fc6bd4d159ce6397c2608d7a8feb0eac00b47db9cd61f6c25c84bd1aed1f6e72e84c11af113ee0a4925889af013c07c84fa81e704543ec886f09e5006672980f30032355c0cf8da509ae050c727857d1cb1135e00c8d57033e36940d48d150326363c9e78d250fce033407984258ac607d2079c0191aae00fc3fa80f30fb6393c6a48d75028e03c426b8e4d009610ac7298193033e06a46c78da51a2a3a8c0a18035019a07749e781270f6e39c472c84251c1a4efc197872b015d35d607987db276d35ce0668e5a9a931b1c369804f00a6138a69bc0ed02291f6e07987f5099a1f6a449c153282d03ce00c8d5701e652c43edcd751ca600646ab8193033e363c3ed8da481e71fd400c8d57007e18ec31e80f3009e051c07881c72796077c0ee91571b4a390405281a7078a387a079cd7501e635246c740f38fea00646ab803f0d8e1b540798a3f02ce07648ab8d371c8201444198ddd11260c644994d498032355c6a4819f1ca53596026922c9a93369472987db826a03b400c8d57035606a470f8d15011a4f3c3db87b30faa1fc43ed811302c20c3c1c383cf1a9238346ee93bf24fe37026a7c6a125e1209607891568feb394c00c8d570fea067c6d28e590e5a38340d583cf1c3d1fd64128e550032355c72785650fe9209600c8d57104a393c0c9819f0352363c6d295791a2928fe0268a3e99bb166c2ce96c4904b00646ab87f50032355c0d48d1502a6110c27f84b50326363c0668e5b1e4235d2411c1190a5d1fd60cf8da48b5734949e644fb8b3e167401e96ae8133349460840198132383400c8da519ba13ec6c780eb0132383409e85ab02161f343f992a11b82166c2cf939d24fe377200cc0991c1a04f42cd859f0fea00649ce8ddc8feb13ec6c780eb0132383409e85ab02161f343dc8df30fea304468a47f59be6026470681a1079a387a2d5c4fb1b1e02647068425027a041401b86c70da61b5436685990d7e0c141818dc11c3e010495093b511fa442c1518df31cae377468a80cf00924f343db8e7125b237446e98e4c89f716ac6a984fb1ae516ae27d81891b4913ee04c8e0d027a041427d80d1019a03246f98d151a6e4a8401e8195009a11c46de8d4f1caa35d4412927289f70264706813d006e166c2cf83cf07a6387c6f98297032a4e746e08d151bba0c1410287f52d5510962cc859b0492097412c8e571be61a7c2228610843319442d54099813210946d282191ca637cc0cc84fa884b08640c68e528133086441187c9084a345401e8099053206546e08e1f060e06246d2813b0216039c0749157009e35d2212c8231a4a3604212941b1a6d10966c084250432208c6b28da502764b0a6b2cd650d8e1afc0aa81bd237e16246e2c58d0e613606212821910461f2436386d300b60334063810b1b4a34dc07380e902aa06f42388d75237e04a42c4846f09b935ce0c58da4884b4efc6e083071c3e382410cc8231a4a363c10c8d151822) (q (ReplayFast.packedGroup 6 0x23da4b6c0431d8e25b44dfc38d242925b68fe896c8e7b196439e49978de2574248eca251296265c4eb88d721be25dc68d89bf22b2247268dc3ab2489275e89689d6944b289436f807300ee0b6c6828d13137d289651286df00ee006c187910f0be625240218ec7128e193c1d18d050f5624d41c282830cb201a2512d17d11d21e7c896896522fa23ac40e866d075a01dc00d830f221e1bd468d864f144a347611781829a371b7c68cc38d235928960218ec70be62892689c3912a15344616f8ca09a1b51e47134d0b8dbe194c8588e269a13467c89a96089a0b1bd41c4949c8cff199433f48938cae224a681c5352d6e587a4ffc041008627fa680c22b0be533fe1d195f699fb1994325936e99f7112c3ac4cf9808e42aa650c59123c13136325875a95b3066485e4a3f8dbe568a508cfa71f563c4a4ffc6eb2419264604580c725ce5982487c6e320b5224e3c69484904f192c8bb465b8dda196a411c52d2c911fd6487853912151e0695e93b282ef44d48fe40c58df24b3a02ac65126ed00f602a8177007a35ac0d18d7a807b05dc01e8055033606a46d5403d82ee015401e8189032e36aa01ec78102ee00f402a805b018a00641fa86d30daa040c1f787f51a8e34ac07480cb1b3a110c14c8d771ac236649d18d9b104606b46d1830702164af4755482380aa36aa3fac6d30daa040c3c0817700b6055c0d181a10fea032c2c4844309fe12d46fd82991abe38bc6a58dc68feb068c1f78d3c8f0305dc3c081a3065b39a41968d5e8f0301542cecda9065a351a1f7c03d0b3e16746b2432d895600620bbc0550c7a18ac0bb80cf065a367496d8dfa865b0fbc19680c51aee3a54254c26d04610fbe6bb8d8f065b0cb40bb80cf018e031422183ef095234c423781570d8e1b4c10081cb104d12a60bb80c7018a0cb41f784a908de35dc6a0844300a633749d68d3f1a521fd49588d3319f234bc18b878102ae1b1c36986d50d9a1afc6d28ebd033e34f23c0c0190b3201043c089908feb055c06280190c66166413691cb04020104af98d2d0b4e28444ff83570a6a567400b44a98fea224c6f58d770952208a449c7f51aee4ac467c88931047350469c85c91a5d1fd66bb84431bd61fd4411889382ae110c36386d308e2209e27384fe90474ac400c85990b3634a46a08d2f1a660c5c4ca8c051326169c4dc82671a591fd613682db0d4212a46a147818b4e34b2254c157040209b49ec835687df05dc06780c700aa34ac6ce847108de01546bb8deb095236bc6d38d6b00320fd436386d30b32166c6d684e70982328495093bc865b015419685890af636aa196c6c70da60cb42a184e0865b05dc02a8cdd07de0cb46b585831af50fbe6d485831cd10cb60678055003216642cd832d1b3a369c6bb8deb097e12a463383ff19410cb62c685831cf105de02a8d030fea34640bb8589065905de3fa8d1902ee4eb4196d3b719b905de0bb87f51a32031436386d319ba138419683ef19f6032c6858d230d424fa21f7c05300aa340c36386330c7a1b542cf859d039206f46e880c11a260e0c3c080311242005a0bbc0551a0605dc00c83f50fea34641f78d1f275a4e921f7c7f51a32015468180c50d8e1b4c29883ef2b2a13821f7c01907ea1b1c36a86cd0b361afc1f7843927491fd667f832d19fa03a43fa84c100320f8c41147f59a3e1fd42388cfa8feb0cb467f87f51a3a015468180cb1a1633f402d81a51a2249cc18392a11a091fd668f80551a0615dc25a84bf1a3610460ab9416865b01546818177833e347202ac05f003203340648177104e33ec6bb8deb1a4234242378d1907c6172402a8cff0fea3404076832d0822104c97e93ba882311bc68c84b5098212fc68f8d1b0ae2224a196c827019a015467f805f019233ec0bb8deb1a1235dc690846f1a321724196801907c60134062859b19fa104425f8d1b0886472c9508d0d25623414182831716e11fd600c846f1a320f8c51f847119fa347c2608411a84a22ba02ac0cd104e05dc6bb8d21019233ec6f58d0908de34642e4832d009a36f402a432d803216642cd80410fea289202ac827019a05dc0648cfb1bd634246bb8d2108de34642e4804d00321b1c369863d0daa16642cd8d0100aa00fc0a384111a220e040f6835b1a26076c196847109ba473c1338ad90feb169c6824411904e03340bb80c919f637ac6848d771a4211bc68c85c9003216642cd82971a0a169c20881db15b1104636386330c7a1b542cc859b1a260e0c0f68ad903ba1e043fa8b5480ab03344138d0102ee032467d8deb1a1235dc690846f1a32172402680c500321b1c319863d0daa16642cd9589052e34142d38055144a356c8ab8d13070607b456c81dd023e1e046e08c0480ab209c0668177019233ec6f58d091a0a081400c8d771a4233f4075846f1a320f8c02a803b011200544278410908f017c02e88430be1209e0648827189a05dc14c8d2d007a18cc31d847b1a4e4fcc01e882702ee0a640648d2d189a349c69c80191aee350469d8d751a5e104442390f728e134ee0bb8d771b1d349e0648d39003205dc6bb8d410b4e1b1c36985990b36167c6948d27088634ec27184bf194217249ce8d2e9a4f0324694801902ee35dc6a085a7018a16642cd8d691a764edc25f8ca113da17246978cf904c212ac958808702a2349a6b4c0c91a52) (ReplayFast.packedGroup 6 0x37940f68ddb146e19343288a3314464e541cb852d2912285451e8491070e340a6f2c97313aa376c51b84910dce54b44309151006a00ec22584610c9a51ec5194de3892254b26f0c6df092254b443091511bbf00d401d865324c5376e4ea912d11be45444ea8035007611726ebc38d07122de26e5c0ed02c1372615e8a4e934b0c5ca9847f3a7aa0c1c3f987cd0215001e00389a4904b001c4124dc3800e473a6e0c00724f936fe0038ec29103001c4404dbd800e52026dac007286d27c600389f0913b001c44e4db3800e4592144c007051131560038c549843001c6104daf800e424a6d6c0072471369e003937a9b4b001ca7b4da3800e54520bcc00702f1367600395ee9b37001cab54d99800e52aa6cac0072951364600394989b1b001c9be4487800e121a6c3c00723b1361600391ca8fdf001c3f7416f800e05ba6bfc0071c8935f600391629aeb001c9524d6f800e48d26b4c00725093596003925e9ac3001c7574d5b800e3ad26a7c00722bd266e003899a9373001c4dc46c5800e1b12469c00711a5352e00391789a8f001c8ab48cd800e23326a1c00721fd00c60038030810f001c04346d1800e1b4417a82f3050648e26a0c5910dca0b7c35e4d3fad2e5aea69dc007275d34e609b81129a67194cb3f4d3187464362697c7012cb91ad63a186b49a5b0e2caa0436d8de60db217dc6d705f520163798804985f14d46174a4b8dba292a514c649145134ae2228e0a9a531b84aba48d581aa2352693c54d21cd348e2a890c69a431b8cb4443a7874e423a085c1330215347e07593dc9a2b10a468a4d13849650ea527c0c91c250dde1d98376893f127cb00450d8aa61432525c73f2c05291636f960694731d0c9194a298cc64692512c6e12b6d283632a947c93ff54cca9049f5874652ba001c1390005028e31d80a293cf094498149e1800e111c13789b8821703a408543eb87d6507a4ebcfa10792407a4e6c79f216e0b84996861906c926ee954902e93271bcca3f498d8dd2450a4c5c6e90ecd26261ca9392930b224c48f497f8d761b04271497b874a23ea4bbce2726963eca4b2d66f226a4d5a2fec0d521e503f60a580fd0662049c09684d9262900ce2fe80328a83001c2a0495d8192376a006c7c3109602e4006840e92af094c15c943a92a309a49b99288929700d4063879c92931c0c39b4947800e1b24398944b04e247e249dc33b247e0cfa49cc7150e42040249ac4431a9d24be0669412925324a47d283c71f2d24a61e9965692430744a7f491d807249a248cc1390229245641891bb10f2238c28589078c2e1d6a03bc00700ed01e600380e500ef39148e5873280eb195430192c080170b0498d800b017901ce003804f1bd101a636f90b1299d006e8de92d4800f01e400d8007149601d4039807705b601a2453c199201d01a600d895700d2293c96a88d721be4f8c68989cc80f3001c0398079091620f637e878b1fc501d60038977125201a4aac897a800f006c003883d12fd010e1ce9496800f01a400d8043000e293a021c01b107a27841c6801b00ee01d4039807900863b1c8e9864f12ae005c370875311ae437c9f189cd2d16462c506483d80d2001e3c4800686c709dcb5a406980e601dc1cb950b0cb60b6a00dc07300ee0d8c16d88a700350106374878f212100fe32483a50cda46948a39172803700fc1b18073008201dc00d82db120e3ee200dc01b06c629141678068807f006c1b18a4500d20b3c483801b06c629140348073007e0104021807705b60e94794897b060e0c141eb89ff107a28a444786492d4e19fa483c01b06c62914034876900e601dc16d8793059e241c01f85811e4d241e00d8363148a01a416787690f2601cc03b82db0086161c48384ab0b02400a485cdb303e9241e2c0900891ef0b84955436386c6196ca8586592dad196e32b86e90cb50d8e034801b070a0e5c1b1897b05c24aac37986f113ea3a1c51c436380360d8a32dc78d0ec101a600d8951125223dc4a586570cb60e140348283070e24d232dc8f71296006c4a8865b128e010c483878d207a0ffc49c490780360e5c4a848f780e601dc33d82db00362544453c3972a151fd61c588ac8e7b53b4476401b91ee0e943fa88a712ba1b8400d8907124226ec39e96092bee235c4c690992d0214c4a9c401b8e7a192c332801b19f645dcafb89892706264a483c73d0cca47fc4c548a78fea1cf433d89850dbe2474a4547f592421fd48ac89068feb1fd489b88e88feb248439e864b0cca1d04b40913f22e61ab437989151216279c45387f492170a0cab1890a914f44b446f844b2a0a229c0ad94ba922b24848ac89192492179c2fc8e17122923de49088f70e7a24e489688d721324554497492192ca24e449a892912420b841c5873d0dbe192c8bb96c3129224ec4ff89472b0a385a4aec73d12ba26be36f95f692cb1cf4325896513530e24456496592ca0e9439e912d11ae426446f888f0dbe192c8bb913f03da1bcc4d79585289922b61d588ac92cb1cf432589a90756525c4b249bb8e7a01cc03c867b12db158c245491d870a01cc03b82db2a15174633785d0800f196400348ad84ee22b239ec91d0e7a25b446b90990dbe24848b989bb126a24a44a4838905c25b0c743893a9377426449091730cda574437989bb04ee0e243b649bb93763a1c4d748f7a2b2)))) (q (q (ReplayFast.packedGroup 6 0x1bc43798beaa3172da41738b78a2f330d42998c40a20743e48818ad6a2cb01441328086818b0b7c0625137a26e341a83ed07d0a62393a866c6e3219a539a8b1c6650de658928afc48308fa021a8abc62f0c520134029847aa29f453c29a85371735453e5d18539173945165db8bad0a662e828a1c6e30dce2eea89bc70109be10ec398842321d9440eaf38ac28b5b1b8c2d650ff8df644527e2cfc51c4d43e687c8acd0a662b0287cc5370a6a2ad221dc70108761cc287ac6f5063927562f389d4a1cf00b401782f6a1c72f5416f8b88a1b30e5402046a98c2e1aa428250b18dc20e2cb3350ab89225b1a1b4c27707560da2854c2e1070e0d92852c5551b4d424e1d885eaa12301ec1ab508f8896416e1ff934924753f8e1d186f507120b9c7e7c9f528ee235c8604d31889634c27e6c6e705c25b0a7d5c08324253e261c48f3e9e871934b1f4f3f8ca64cfc8364f138cd2500a650c2e119413b3e29b8535192d3b0e29b853919753b0665d8fe718fd3af6334866521513ad614094429d5f1c3c3868f849d5702340b04ea384da09a41554e9b818e4f3273fc035019e1eb2079c13901e539f61c093090daa0bd46d649cd87162732704c52b2415349e24e90bd0a9a38246934e738f0640b230dc61d0c3657d2736c0ed02c539ae02882091b2939962cc86eb0db139865c08535236539568ac8e549cb30d1c115915a9cab52443788e5502ea2b1c7308ae3072a3962730c6f102b61a943578787155939660208ad1155a395e5c085352b8939568ac86f1074a298a729c53517021dbc8c7887924ad393e4bb91c12225393612e969e9c9319749604e45806e04ec068879c801f09340074e4182a6505271bc3b903cd38961d592708ee71bd45c088790a6a1d0424885050c3a18843b98e0b85e223a25c0c53511de1dbc29a88ef1702463a6fcc6ff0bf21bac3994b818ac614d44778df92d021da47058b81264619b437986f51c49382e47788e10a6a49425c0ce0b1c6e2e04477853524b62cf271bcb810a6a23bc6fc8e8716be382e29a88ef24852e065c088929bf71ba42fd834d2a8e3f3c398844302b201e235bc6b706cd2e0629a88ef11c2382c71b876f231e1bcc6fd8b810cda3a1c59e4dfb9c6e37ec32d4e3791de14d4b4085631bf21da4991876f231e221c379866d1c4b2c3459d8d170ab6299270fc66d16c5382e4de8613264937ee1c2853511de5a046fc8831251e1dbc8c786f31c1637ec0f64e0b8ac614041ca852e9bf719b458a8e87163d37e633496c0995b164418382fd29c616ba572c43527be564426e46758a5a267cb24411fa722047c33a883d15a11e1e225936b205d1ace05381b08ceb14c433a8ecf23e21da43598ae50f0e52fa572c53123e219d476786b30f062b52367c6ab2d751ace29891f10cea3b3c9bc87890f162b4c54d82c514c1047e08f86b30a6219d476785331a2e1b3cb368abe8d9f14cc29886751d9e345c52e9379152e47c4162878915791ace298811f0e123e243c4867926f207b49c88a6315c20b14b368ae2858b0e246fd411f823e14d457286b3058a33cc8ac81ed073a28945df42c58d66047c2998535195a2b9429882c519e210761cb865a858b0b3c333915903da0e7413b81250e1e29045df93e3267a20bc86f8347222e20e489782c7045602d41a086d709ce10741c383db1b4607bc0b381e484df097ca9e411f8d6614d4299853104de158c68b8ac1058a107c20d870d0cee551c2458c6d08962b042b1874325e2047a15fd40501164b9a08fc0bf19621934aa888b7059e199c08f8dff1dca428413b82bf186a0ebc800411f802e158c3c987470cbe5b4c05f8281050a00c4071811f0d9d09be68b826f158111de864940484df005c68b826f08ee31b433b8659220230d41ce834d0f1a32cc3299497174109be6fc870d058a107c33b954704de00c46a5c2850162059c50e426f8e1a09bc162841b0cee551c08f8e0b1a96021a705c0bf1c1509be13782611e7d352e08f82c508361c3433b9547010211bc70f4477858a106c38686772a8e11dc2fd8f3f047a08ec6a5811f1c3f05946de81e49c370f6c85286409c170384367c16503c90b163cc85fb0ac6345c16287990cee51d49c5870d2a8e1b3c05f86db888a122a367cc6d1962099423d863f1a96111408f933b09161b6c071936103ca0e641d7815b225230d2162c67727161e642b18d170e1a551c28082c508f6353ca658445023e07942fd945a858b1b3c05f80b50f3219dca3a822b0bce158c68b84691c1609cc16285fb19610b161678667058a45143424e0b802e4bfa68bc70d0cee551ca2f8423249208f41328e091ac2115423d844501b2345c0434e09a492517c132823d08461c3433b954709ba5874091814d1a96370c23d46b38a6a14cc2988b610e1a19dcaa38b3f14d2517c2118125047a1acc6b084e68bab17548784dfb8c9655543ad4df9847a17ca6f4c7432c89379e3898a029bcb3a6c827430d8dc20c326edc6fd0e6928f636f8de32356582251bc26906ad1d5e3cf87550d561d5a519c52d1125288e1d19172940703dca6a49d5868e1ce2186c039006e0e2c186446193aa11845018ddb146e14ac50ac65f131527566ed8397146d118623089d492e700d401d80371d76069c7a1446192e600d401d844b142a118442a885f09221b9ca964a1592e6) (q (ReplayFast.packedGroup 6 0x1e9632587a4a1c7192c8a48c4c814319ec050844325e135666ac82b9057a3b7286bc3e30852104a006c8af001a1f5a56ccad90a5d02860508199014242f499650c9826a431e0768f15822a50cc3e94f0b8aba431a768c0ed277539ee85e852e86c70b3c1b146d18daa1b4269fc6651a7d131e09d84c68ae715cc96042fb85da0bea6fdd1ab21c5195e32b8dfa929701144a541178266045a6cdc13b1e15359e125946e926b161c49a42278c16089a1bbc55706ed127e228849e9a5f199c78a49a58056366a03cc44300f117962ad85e48437095410d463f8dc2435a263c0cd2a6d028627b867b274202843968e7901421c9c3968701098e39ec50144c781421cb473d863f09f24ccc050872f0e5a13dc2638ebf1f623d2c807908d019a04ec12d8f731da2359c237842d2101131e39384f91a5e0c9cb2f40a18142131c0ce95b0898f02840ce8e110cf61c0405084c70f261d2438f8de6898f1d1c08c933e86cf1bc48b0420f87420e7454040a1814218fc27c93332b61028633d84f727420282051c2370681028631f84f92666384431f84f9266606c433d871f0e0213dc27483970f261d24080848b01b242fca0885590cf20dc405080a30c62191c95e84cf098e1b6416e81b106e20e6433d87930e92056c1c291dd2422083c4d290c906cd18fe31f92698cf63fc606c927e9f6f19eca2d463f8cf6110c9d0863f0e5a3b4675f900f24d23c0231fc67b26f618fa4d2cff11e4e3edc18289a48c7f4eb4768867b0886516c93f80d90ab63c840f246358c6a18fc23d53b58aba3caa9d8c26b04254eb6768867b0362038c93f4edf8266359a273d1f52832139a752cea513223b7a768c18b1da14e9675f8f4b1e024e947b94ed19da256c29d2c477115d48fe8008f59062a3fd2771c1d1125324a491f4ed19da207549d687072b313b460c581911dc6110c33d93a1059e432474b89911da143261e993a51d593b8e33d956903a2110c25a848b01be3e347538f571dc63c9ca0290c923954ebe03e848aa75b19ec38f93a89cdb024473653a9a4161e4a9d2c2cf07a6264477353a3878e41a28f7cecf19a1451e06480d11dc532d61d2839f162528065008cb52dbe335a33fd13f228e19fa799d1ef077d3cb67998f2d06023c7a9bbc4552879089e1138e48a5b74b6c9bb8f9aa73b1ba43b045c1844a17029ccc42d1cfd4b9e973896ea727066406e538b8c965532940c44b00d13c3609d81351e190f561ea9280a71309ac96453778ae24dda9bec15909fd4dee22193a0a6f303240668e82a6ef19ec977537380fa0d5a9b7c3490f9635329b0d36120254dae331866714c54d867ed85c9200d003e065800ea6971ba49265349860e3ee292bc34926791d8e374876281bb3a8492b407781ba01da99fc6e914053e5e37e8f96a6770b3c163532d872e14ba98dc601010d175e2eb8340895b164436e91fd0e8612b298cc8cf11054c1e33c9662a607114c29752d9826e4b624d2cf27134a3d5a93ec6d50da649f297fc28111994bf6078960ea5cf49c48ee49a59fe226947ec52db8f16438433d93e8a5b30c5c00752cf9f1a3e741e68f92a583055ca035271887e536291ac14d24694086ab489ff079640823dac29f0f690d9e938856d110642dc3cf83670eb62a8a938cad5159e2a6c36e91a086e70dcc36a86330a4a0dc4b3143738e921b64938837329a6598a95ec679263d4aee8858340a5630a3c1508644a55318ac31e82b0a54b0cdc121521d8c5e487231cc6290c7148461489210a02b16442c98ce69eb73d6c80a83191fb9386e1678e1a856f0adc4c852a183620a740d952858c964d9c92fc6e12d75061601381849d0b5074964925e866700dc01c80351d09083e107833305ed49fe221848a830b00ac0c2527d8206351a939d39127a13d4e0238f52a4e31d243ba836f0db149a61678990a4bf167c36c4b718b922dc27a9c04b00923d4a92dc05104c2021a6aec0d50292357204dc09b03aa061292cc051010d495e7c88ffd079e3fd2928c7930dfa5662927c0c91cb5491602680d3010d454e8a994568d0f0c54a9841ff83fa07fc04346858d0e184c342523f9fea3e441e49000a3af1994b148beb23ad3e5e33c9557249d3a861658ea107a20f347cb4f4f82763d3a08bc0e9022d3d3e09f81331e9d3c2e09a81431e1537f60258dfca47303648ff523581f204aa094d4290251453e32e90d18dd643428a2d14f2289359e02380370f3a23146b384fe9f3f3e7c5e483ad162d3e7e1d483ab16093e563a4874b0ac13e3e7ca8f8f079a3e7a2dcc5b9081148ce34e9264a45b12fc9e392fd08290bee17a82faa4471244730400f8576003a910c2bd0632003a6dbd0f31b6e0802909c25504b23ee2906c74504ee199ca5c95508c37186cade51ff887a122a2a3c547245d30863758c209d7b3af489e51f98c9a223c8a8845b2c7619f262ac78918a937ee37f8dfaa3e31b847de51e18b1e15060aa80e30a8147762cc865d0c8942863a1844b0d0622dc8b3962d2141370e0268dc287d716dc9cf83eb0db1476606c804d02b215022e9c2090ba611042db93f90515473e07c94b2a39703a49dd51c182ae13fa4c9c2e1070e1b844c94e1b873a0e1c70d51bd84ca084a86dc4eb26ae14dc86d4fc79f8e40841828f3aa36714e471351ab85c20b9c5bb51a5966a14e45a04beb8dea) (ReplayFast.packedGroup 6 0x338c24b86f3073e1dbc47491671d813a5e74b838923e53a5e9c68c4a9cc7577c54d49178d1a245a662c65922f5284e12d8253049a3ed24ffc9ff20423e4a30dc5350922186a4eecc47073e338248bc6970c89231e339847a8ad315a47c680cf1d2d15a606880cd1d4d132e00c84310852398a1b9c54d22950d861cb8373099615a41c883608ad3153c797436189ee13e41b0856909960e1414b8d03128a01d450f875f1442231c50944cb899615a40508ad289970dcc2b4836109f213dc0508f0b0722311c5a7839d188e337c5d99231292d0dce26583950ad20dcc48989dc86e7132c2b48373122e45644ee8a1f144227f44c7877f12d5277627b84f906c2340c1b9477f8dea0e8c16f8a4486e715a4050837315a51876b4788cf0c3a23a48c74373899615a41b985690142132c8ac8bff19be1b7c65c849119c21bd41d1861505be2eca265c4cb0efe15a41b084f909ee244c68144cb872e27742ae84cb0efe17442b48f13198940de8dd944493bb0e5c4ee5029847a00c24eec3610efe15a47978e8713ba3c4e50f8a210ebe285c66bc6f11e2533163bf836113bb13e427b8d028eff02842b48397188e0e143bf8cde93030f2483449178ce246122b6d081264e3fba2b4c3910ada334c1cb8cc50ada0284816872917060e149c885688adb0e5c2b648fb824a0ee22b6ccd706c213e427b83850ada260414b8d0300ea1d7c49188fb118e245a4c0c56d19ae0d8427c84f71301265e7378a6893030b5c16c89248adb13dc27c836119ae3c2c4c0838505ae0b646818db50ebe17441cf89dd242a15b446b8943140a42644cb49dd9416395c4ee4f0b8aa241ec681498189ee13e41b08cd71a061d7c4ad8a5313020e745124d0385ae0b640434cd786c213dc978437381420dcc65c84910e862b4c2ae83b322b22d3c3168bff19b20e8437c822f0b265b1c5d9477f8dbe1d5446b90df169e4f8c5d943738e0212742a7877f0e3e0dca1b0c39106c12b661d995a686c30e5c1b08ad919a71e248164ad995b23316050838515ce485446b90df1542299465ed3e314f52b6656c836102d63c2a56cc3610aba3cbc0508385205a4e443948569a4923a4c2b486df242a237446b90df0eba124456c8cbd15f22d7458682e1244932f69f1880b16e52b665e8921f03d91d7661e8ba927c62d1a2b4cc5b16c62f046098cef06920e9a1b0c3610eba40dc2b44857873e0e9452c456995b20d861b083950eba15a41b08857197a0e14565921511ae42647438ac70de25a9265ec75d0ad20d8442b8385197a12442748ad50dbe485446e8aab10be12bc1fa83ff1d8e2b3a65ec5351d0e32f45e78d0b0de22ab265ecae306ce2ac242bc385072a32f21b0ccc50eba15a41cb885715861d0427c84f709d20d8242bc38519a62b2c54c92151d0e0e7c46b8857158d334e1c285350922334c2b68d0b1529334e5518d03156133161cb85690eba0e1465ecacd09d2124457586df242a237442f84af07ea3b1c56f968b15651aa63ad86a90ea932de1d1917d22e62d3263fc6f91005316630189c486e307ac1b881e48ad30e442b449078e821bc488c91a88d671b9c7e543678cd20d9a2b4c3970ad115b6b06839f0a6a394cb5b88e90a0a1e7c483456997063a343ae84f909ee13a4359856906c231bc65d8c370ca61b7c743839f22ee32da1b0c38509220d8436f921511ba235c42f9099095e0fd4763856d073e45cc7438cd28adb567c60e436198fe312450f8e8719b6164c33486f106c233541138cc486c3124437183ff0ca2433440184af06c237a44304569870a13a429785690ada1b7c90a88dd11ae217c84c8c59073e58348b984af07ea3b1c7438c7107fe32fa62cce8703da1bc4351d5d1162d15b61c2852f0ad213e427b8c3f073e3a1c664917311de1e8432c8673141613a462c86a30e5a12142b68087044e31d4ac88cc307fe400c1e9902498b3121444045698a6a15a44678d0b11d232d472945698a6a13dc2748c59073e2e043d0855b0ad2422c806872d07a640a262cc701184a316472b8ec70ab638e409284e68d671d741c284e9197a1d7427c84f70d663b1c113950d0046331624280868d6713a466b852f0e5a0e14ac886b319a231dc662921507fe238480190250f425aa2359c491070a45b436f921511be237446b88e122a2217c86f87a1096215b408281ef265a1accabf92bc8d67194ca82954302b61aca996cc272d16314a8b6c49119da3244371844b07fe19448b64e6f873a58ca66bc75d09f213dc1c28673090a1d447378a53110132f66718cbd0dbe124464086530ea6237442f84af07ea0ffc7638cd6a58317e48a7475d87224b0438f87930eba4ea2960c0a1072e2b649e2852f070a4cb42ad932921164b0490a839f1fc6235c9dc93c0a7ab0e8c3b953c595ce2b245748aa115a64f0e1cf93bca7834f045fb53b98ab64ee49de8fe3242a2ffc46b93c19a2e4264b0d53bd8a6a4cfa9dccc4725824cfa9d6d6b70a094dee1cf83a5163d4cfe46788e91ca54b0662392c118b94cb667a8cdf18b63334b18839f09225adc729850511d2189485b836505c22f028e9d0b91c4939be301860f0bce22048e98e6f13c94b0629a8c3c98b330fc29a8c59187d2b6656c90bea57b2e645d6953b1775289e33d848a86170c2c51351ab82ae46fa8a5c49d2bad4526325914b1899))) (q (ReplayFast.packedGroup 6 0x485c7805077885610bc8374f51a66e35ba18acf5b062a0c4c7a84f07841a560a6b7c4e11e9e1b5c6b74edb85723b6a6cdcd9b1e0d0aa614a82a90c89175e2eb89489fbf00c46b08fde9ad3137c0298d689e9f1aec36084e09e933d2484284ab20ed331e5a282cf198d3c46092811b06ad3c1e7a78f1102723c1a9f4c25b285d4c6e27c84f7010d47962fc90d0a0930e8c37a91e5224117fe2ff931a9db70af476d4fd782323f5a48ac39f12293f5e141865f0c7248743224f65a09212fc7b24ee19fae3b82848c07d2121494621b945a896f12dca63522f8abe49449174d8d8df219ac6c64da7874a0e8c57642898aaa114c9ac86731b4e4f1436982890c894f7e85b90a88caf1e343378656a06f0eac81b96329473125c2998a389d170c1474553dd8bce1cca7b0c4b909823d829ecc6eb0c12453c21f8736a78b013402988c6a78315540bf53b99696332c1178bfa988b0e9462253b18b2619ac6f442c7816a0b1a008c59305be08bc1a483a1002140a61d283a31609363611783a105be0d24a5a4c998df634425f3cc99166645f45f3441f8e1a1e649fa841f205105fe0bf8d7d1b193ffe37985391ffd4ea6332937e9cb3554c47649078b26241a41cc15b059e0e74a8f882f21be445c41c911d1cb20f5a9d2d64b2aa14abe13b83ab255d4dfe37985392c4947ae71c91eaa67749946bf441b8cee106c2ff946a8c031bfc300823927e908ee37f86010475446e13b839d267526860a59316922b0e944d048cb8dee123c11646b7ac1a0e7c48a88cb22361ada116c74505c21b9c11650438de2500a81fc6eb0e613d7e821903f097a3d7a9b9c27721454dc61fa92c0a65b179c8a753279172537a35bc6b72a1d4c361a496b0a5ff1134b2852df8cee536a1b4c3ab06d14b6636587349b4f05fc9bf8da6a57b412c7b384bd20a54aee3718054a54b123c94c49d593aa53aa5d7c6e10dba2eba94cc6e719414a1e1a482df074253aa8e9c6fb05ce477a320c3ab23a61902918c39306fd42e60f488a303c93fce4eb90389f1f3fcc7c74369a66242e41b4521f93ea0d2496f521781964b6280dc63319ba11ea11dc23b27e93fee36587329fe73fcc80d83d31ff53c466cd8f4f1e2147ce9bc80c71da51ace09986b32a5d083e1078a590736295a8f7cfab2665407612c825b2039466e97a8fab26e6122a810c6a123fd398e8108e628c0b181c3028086a30b10f4a6c4699811a024474146918d321a44a27517b81c643ca203c6732802101a051c6c90dae028a8b6c7030e6a1b0c1a0514788824592784c139027e3c227f9c3d1079e3fca392c98b0f251b6e072869f0db51c6639287190db1449e38a872102964ffa88cd6d51ffa0f1480051078d421e4a866ce6d26e24a2a85ac74b08a64bfc6624d39862a34e2111c223042541ee25c842b09e5413e39c87350dd64d122e0c65d0b81411e22293a0a0831024203808525313c4e8438f73097e4202767c47f090a441a760d0871ee6420425f93a49d2f403480485651f1937066e090668e231c7438886d892771c0c49d4e21a7624c326e0d0610aca3e8a6dfc4eb17dd1d9e5f5876e8007000c6e08dbf1c42000c35f862b0ece3a5c7174e218006370400186bf0c561d9c6df8e2f1d823b3c2cd80171c4236ac78983c5187e573c6124dbf9b7e000a7ffc66522c1328617083872ae128563a28ca080072854001489dadc21b6a001c0031b66000cafc889d0f2641447ff902187120e345364fff8f264144731caa3070e29f244ec0031b662272112c22500e9227644e95f90005227644e8a9b113a398c1de95af2065398e44e8e629f3b411c7ce856520993ed636086c90e613c2e12d9286913b000c6d98003113a411c7ce8565209a41443508ff9079640cc2aa83bc913b3c2c0018fb5113a0a046f24fb59e1615540014f0b9f6a0ef47854fb5877a540c7da86a11f193ed61e286a11ffd3e4e14080309ec73ec4843856521153c2e7d883c520d13bb6aa7870325753a9e19889489bcb1d2c8cd400380061e4c7d887931bc938c693290e49bcb41441e8900f1b734b5c9784003800636e46f2904d0cb20a0c88191270da256fa6dcc0031bca19643a682831cfa05a48818db89bcb37942b04db99b72422a6f2c74d050619643688e7d03b248126dccfaf07a21a848064d31a0da21e45c040039b72000c61f8c3318be309422587590cda2c82001cea71b723b3c7898e31208e3e74826856120a2119c23887930d421a6c23589171dda3fe48a3904f2082174412d8003192e332425f83d3079637947b190192066098c10692a480073c2c7b184bf000632cc6c18d3118d53c2e0ef83cb20653b3e7678f0b19653c4e789838717553de63818e8e9e273c4c659839f1cae31aa789c387178a0e1c1cf8b8110f241b45cb4f0b8a6647ba6dccea71b723b048238f9d20a215943c9904d08d61a6c35085d11ff207b41e583d31bca40cc90b90189d8336e41c68b7d1b720e345c4838d26a62dea6dcc38920a2411c7ce87930aca4134350856108d611c47fc90411dda0f2c81981d903be3de46dc8f629d4f3b0474b8f9d1d4e327c5da8ce30de623dc5a84ea79d4e2edc370875511ae437cae04ea7873e3f8c7539145144a4692753d033209a42d42b081df03c23d8cad68eec9d2f3a5c7538ec19856312c6249353186d3a9e1c48c9f1976) (q (ReplayFast.packedGroup 6 0x1c38b409d800e027207bc00701ed351600391008c8b001c32246d9800e1b6269ec64b2c5134ae3368491231e23b44748cdd911e459c28286172aa132b6573866522422a42091c1231ad11b362f386cc980744d4b404abb87c6104a444c0b5223521ae84c8a2a88af22244354029805200bc22b88cc945b24548b98b0a94573f8cb494a1d8cb20a0c08c49ed957e14e456548b38dc21b745c846d398ba1b4c58f489d98360b1459348258cca5a5c6264817a0ca1f6e82e84ab1e811ee61cf8a988dab4f9442e46d397a226ec61146d1800e3a9a366c22b1165030622980c111991b1e36192d88d7f1bcc55d46b797d644f234fc66d255d18f633690368c7713a474b463387121ada019d66500650a263a682888c571a7c99d459f814e47ca2cec0e520410afe06382be8b370e24aec403d8cce00f200cc4f70031166632c86d08a4b162499a44d7a282467c352844b0d5e572428244cb8c9a4282254cf4f226d10ee3728cac865b050c48541198e9a39f2057c42b245900f61ce911c80333d3c21d401781ca110c6c24007815e005c08c8187000e00642c4804f007a014c02684cb1082364c9f68d3c823318ec00380af00d601c400c80170b120cb424593c5023215cc0db432d8032005c2c48119015e001c02780710b32066c8e084b51c5e35ec6af9637060e23f46e341198032001c00b82af0b1227ca057c0170232135a00cc019065a001a00cc63d002e06940d18019015e001c31582210d420ac2057c007015e0cb66a48053009e205a00cc017000e3524029804f0aee0062057c6c70d7e1cc400b863d0c5606940d18d77056100663ed80ae800f0cb42548935065a12a43948007002e162431e862b00320ab2254c0070952005c196815701c6110c043862b0d8e18f435f80790e6609ac15644a9802e0cb40ab80e30886021c003862b0c7a1492196c5990b361674254832d1b1d12a62cf801701c612a400394dc8b3f005c36386bf0e62150439a459d8b3a005c36386bf0aee36a22cec017000e135a292c6c504d20ab200cc01907ea1b1c36986cd0b321afc74292a9016237d40cd81891a8e49f409092ea89af068c6a9430b972e0ffc5dc4007802e001c0ab82af0b12505a003c0170d8e1afc18587371d2a05542c693330342001c0ce86c70c7618f42cf8a1d1a8e49f46ba8dd1038e406a185c01701c61b1c35f84450a821cd4516858d091504660d28017802e0c2c49a811886170c2c08c86c70d7e35dc399430b8232005c36386bf0e5a0564397826d277e039460180791b6a0c2a265c01913e612d468a8e5e861700641fa85990b36373418543618af639ea08cc01706c2046439695da86c304642658db0823304641b08935002d046608c801706c21cb47084361823239e2157c4f506c1046600b86c70d7e0abc2bd8361023235dc07287330d424bb208cc0170af60d8426b872902324bac00c83f50d8e1b4c36685990d7e3a1226bc2af1c29046631581ad02310abe00b857b08860d849be41198c7a0aba00bc0170232363c2cd8599065b28b444e41958f724f3a08cc19502324efc0a88f21021a4edc0738cdd1be60cb43958deb1ad600f47348dc71cee35ec72f891d0fae4f1a196ce79032b04640d581a91af10466196859d0a4a135c08c81990329149636386bf0e6235dc08c8199099718cc7004119865a046400b86c70da61b5435f84cb0a5e1494a6e8d771d2a154c883463387a238f2265c017099635dc74a91070d8e1b4c36a86bf0a5e154c29244cb835a132a26bc0e50951065631e862b032e0ac2081c1df1a89005e00b81031b1e34ac04095130206363c695826b1aee005c31e862b032a135c15741958206363c69586bf0d8e1cd42c082650492158c01e93b71ada33746f588248207040c3c88633032920967218d54832b132c081872b00320fd436386d30d9a166435f819504d23a120cac017032a4b7240bcd57015f00642cc89d307fe27b200bc63d0c56005c0578d8f1a5635dc13596db25b902be0818791015e18ce07292e0815f02bc265d3bf227502be081872b0b02005c9df8563034e205c41293b719ba132c05741038d8e16642cd86bf02050fbe0f2890c802f1afc36380170e6a160419640178d8e16642cd86bf002e06c42c081038e6228ac24090ec802f037c72e878b0b0206cc0818053086e266c00b41039cba16040d985750f161b4c36a83ef003e040c0a5915f06a6005a1f7c63b0c660fbc23d4e5da77e1b1c31e862b0d7e1cc46bb832d035a0ab26f5ce5d003135e69df92fa815f4efc790863d0c5602bc6f582ac815f35ac01e80af1af136ae136912a9af335b46aa4d6b9af235aa6aac01900761fac6d54017802e0e441dc89151aa9390e9e993e09aab00646aa8e429b53163439891e10e6935ae6d481391ad535b602480471ad9485e0ef94b0a21f32d4598839d184d3e567ca910e806718c41068032a33318e4155921d227208a2887d1990ac1009e2338916803b009c00e8025050a36b27f0c6c312de4e7a7adc2652c5d3976214842f1cb93b8605092da928f1c0426f8f4f09c2014c21d89469db73b6c7704f5184a237f26acc0cb24410306060937682f735640df817b050e0dec3658d689ab3137c0298f50862b0c547ad8f5d062e3f82123cd5920023f6c1608ee48067443c0198246a10b3dcc7f7902b201e) (ReplayFast.packedGroup 6 0x14a474680c5063e14b42948e8d0c7e0e942a2868116ea0ba460785810c010ba62c986f122e623ac17486b48d0319346f9463f89222c3c8aa88eb0dea1c0457d86e724da34445af82eb16b10c7e3268fff17de2cf437a915507460b3c475867f103a179c18f8cab0dfe4fd41158183173d0c7e68e8b9e818b267c648831f196615145b394c10922305c5e286e7018a33cc300d3830846180431f431fa982305c18f86e717890c7e37d8b67059e199c225849109064b8c5e282df002233cc37f8099232220643d78e27063e12f46fb40998c9a214445a845b0d020ffc2f3903f19d9024e0778529012602646678c730ca6227461e8389115a2d1a44ec5290dbe31cc1fb86a3a2b22fda1fbc9bb168d0266049852901de192c04c83f713461b7c3518545024a137c44e8aad17921bc44d4842316891a8e3518bc90de627525e4c66528051a8e36f960911ae426461486f30d45268e62082c516950fde1fb809981260262369d1551791026629480990dbe1b4c67f8bd88da71b7c81495f71a662c1204ccc77225a237c4478a9f1695024e07780990da6024c99489a318461b7c9a98389073e31a43aa8545024a235c26f9099084645cc64349a397aa151409284df2a0a056c4d14bd58ca64d4c6188389115a2cea51ec8d721be25365b293e31785024e369809901de253404986df26a628f42a2812509be2f5421186650c9626a48218b2a97ab2c4c1d28423104e07b251ecb25058a3062049c5290a5a3a34049894c934711bc0f2494d8da62f5404c899f225a1c0c46f888f22a2192ca2b83ff1c021ce439a85e70dd619f43338b5a8da702641fbd15901dd02662c0809885d71bac2fc865d2bfd0ba616e95be82130bccadf40998132042417482eb17c22c345e8844b0ca60e2434f42eb8dbe3f8c36942e998ba323c60a838909221b7c329839b05ce1d4c46d88df0df24544678945707ea0ffc9608cea82130264294852d1d1a04241748be10efe2e52174c6df09220d643298de1188a4d4c896950522ee237c46b91512d42515c04683ff07ee0ba45f68c072afa3032174c6f513761854174894d05d6594231fd46d1e222242084cc8f0ca6112c36f8491182a2d941d08bc3071a0d2416f80c50c7e1d4c67888df11ba454442f88152caa4a74257821507fe268a049c6df2c12237c447889b22a2235c46e93530cca192c2b195052d42515cb14868307f60ffc12d8c110f6e21242f8940f01250266325856301320ee408489150cca41947d281430dbe4d4c51e95f72c12237c44786832c5203449f482cf126104260848bd596620b14613410982122f541628b108f0f1b7c69940998c9614a42968e8d01de05a436f8e152c12237c447809919fe554458040998dbe582446f888f22a2235c46e86650922192c2258787195a1a0cb5094572c520fec1ff825b0be202644504e158dbe38545988be507420b3c333929f0bce1ce41a3948d1731385636f8e1502131b7c0844e159a662c42084cd3308961b7c248864b0ac62bf41c692d506920b7c3c388df0c7e454408496a12caa3cc47d64df39cb24552556cd33162d03be41e80ee840f0e241c68b8481df14b429480ef040e2b2a4eac2c51665081e0778529159203bc2948aa90dbe34cc52f40c585be275406240ef8b022ab2049c66510be3784329844b0dbe12442c986f1288e477ca018093040e03bc0b096510fbe0fdc43484af0966593409f84f2995b42642c986f122e6511c8ef839904e6548a556c52d155a32b46f98ab108962b9c3268aa31cc61a7c5334e119c22389a6f9cdf3155e2a541628a5a9be7112c3298df315420e2434f8a649be737cc89688df111e194c332867d0bce1ce4700c35506a6457a6f9c65326a644b446f88d722a2223c84c945707fe38545478fe3154132b6556852d15d62a9457482c514d12ab62968e01195a37cc5588aaf14b61b7c9a98665074a0b3c4138aa7253e56145564df38a5214b42258df31c5e2b9c4f68a670c9a554445b88b510a6426422d95d107fe3954abe8adc9c5f2b9c5338e27074a384643c88ef2d0137ce17694872a0932b6700852d195a2ac45578a83074637ca656ce010a5a38447178cad15ce23b4332864d111e53ec3414e2f8ca614e4225912d11be235c8a8888f2132116c1ff8e15151e1dfc53d4e15ac52179c8aa8a8515161bac78e4e119c0214b4713887911de34346564e01956614b45758653225a237c4478ae92aa229a26f9c6df2bee2a0a1d6c3ad2c4937ae9b88b5a9bcf0e7c6f2c3871f9937466b98ea89073199c41c4dcd9ebe3d847b245ed96920b3c666401d850617b2003c0070039009e00380268d17001c3454dc7800e3e52154c0070551268600389a09b6b001c85a4719800e1c62348c0070d2136c600391268e23001c3884dad800e4ac248bc007122d36a60038de4998b001c6624d93800e4e026c7c00727fd1ed600387b49b0b001c98b4293800e0a4a6bdc007242104a600381288ba7001c2e943eb800e0faa501c007140535e60038de681fb001c07e4939800e24e2145c00705150cc6003833093e3001c4f84d77800e545a6b6c0072cbd35ae0038dac934b001c4d24d69800e513a6afc00727d5040600381009aaf001ca144323800e0c8a6aac007286117b600385ec89ab001c26a4d53800e4c526a4c0072495351e003931c8e2f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a678c3032a6105b617a816d21d528361cc8a0c99bb1bd4aad496180e24b42469c6551d8e1bac3c88e8f18b254344b0802311a532b61578c3a990f017c0fa4c7986b6372a635c0ed0632044a2e7c66b045e173a634cedd062e3b2a28ec67925225afc28e4c679aa63d12632c31f0b1d318e9788445086e564a630c57701c636da60cca091b1d03de07b928897af013c7334bc9aa9e1b4487e4b8ba8322c968dc84e6954f0fd4a0c845b089248e423d4a9f872e43a21eac39d07aa39ba4ecc78321a9232637487830dfa23241ca90cb273a43a45618aab0c5241f456748c9876623224c4d0eb214e3ce2392c7252c9123ee3808d76917b0e246264883a152189484f47bb842a34a23ccc1e911f60792310c567110a33744414095812a0e540208620883f1e64029841e8c432a7c04a86212b9a2f6a310ca9f0d9e1bcc4ec87bb227e23a44758665012a0a0c45e83950de61d042478aa71a220bc45928621131214b43ac8c6e964b010463c4aa780822e3a54fc6cf21b62762318c8bd0a5618c44c649d9812a0e543dd86cf0cb627646d78c7321b231f43798539212e1dba04ac095153e1b3c20e8b95072e010486d8b8e953f1eec6f286ce812b1b3c5898b790dd2025460e852d2415025637486f30a6e5ab447588e910ca459c9058537134e26ac37987410a56306c24786e7098a48f430d8505012a03b417192fe941b056c91147bb8ed20e8c1d2910f072a296c8c98b008d9f1b3c63589d30f1e1b3c635882313a51b3e55387bb0e9e1b3a3ddc9d3107a31b43dd8b8a93a7274c6368a9f1649274e4e986cf1716274c6358aa70f770e44370838d1e6a464c592839917ae59cc336917d18d2426c4758659059620543dd94a093a72e2c6318aa713a63064b348c6d09ca2f224e9c9d31b5e56ec6308bd7164a28341d0877318d92a7e54f8a0d18d62e2c6348667059e0e34370938a941b1e0c50644e586b21b3c59284e518d2196c32b8c65070a319c63686f111ee2e2a272c6e9059e1394636878325b632b46ed44e5859e1c0c37484e518c61e3c643864722d113963748cf109ca185c7048c610a6a12449d644e5873a0b3c33382770eda1392678c3871715321e3748c87070a4932643c667073a09dc959876d07ae22d41a393dd29bd31963c68a0c8d9f30645928c6b07121b3c632864f115a31b455396792aae1e246344a9f8f122836aab8aa68d9f31ac54f8c1907122c944e987030dd61b3c1678c6918aa2e2c63688f70de2283463346cf8d9e0e241ce8c87195b0d1c99e8b8a8d9f0e242f3860318d2513445b90b70f3e1b3c7374c878dd609dc4a48c8718da22b43258c69195a346c5c54cad8cda20bc8dd911711e245cc1618d0118cd321e4e98c5525b631a254fcc1907122c9413b89d317ae46bc41791bb111e23c46438c6522fa31b462a8a9f18d1321e5eb8b25293e30625eac78324b9202e46b90df10162c925e4cbd707523f8c63586e917161dcc7048c6093ab0ebc852463fa5f218fa48ac9d515d118fe48a863e96eb0a147c94aad8a7229c24eacabd0a722b224d1c6c30679242e8fa8e64913b15ec18f48898cb2351240cc3991e690eb637a866d07591a061c68b8c8c7f2c441cd8b22848700bc1214601a0c641642558f3c863f120404c40ef87462a1a062c5992b7d026641e809381de14a42968093018a02646688ccd187e0c7c6668b49073e18fc64b8545024a137c20594190c02108c6644601807e18042e6463f873e1bcc89f88e9254a2eaa18fc5290a5a0c7a300c5e7229e330a18fcbf919a245544769117187e2d241dc88bb2236056c05a914c8133031404980ef0a5a026467a8c8d18b60c7c1cf8601195e151409284df16c650646468601195e151409284df08163234225842319de4dcc2e686510bce453c67446019c3e4dfa18fc52d012602640628cf51826316c5b1866d04ee4d6c174c3871781026604c82e9018a024c29680ef092218046128b2f221e0b3c18f8c6b0a8a22c409286c10dae137c381863f1912175c1a3933d172d18fe378917311d24a645cb46018a5a03bc04980c505d2026431f8dcf08963ffc300864d26aa108c34086f116be1a7c1c38bbc8d03112c7ff8601024a38442988491227e23b4474911722ce4a64a73815b03ca02d488d8afa8c0319343008b3c8c7f3ffc5908c33074a151409284df0816506421181ed007e17349968c5081330ba406280930a5a317c648899f16ce0b3c333844b0e062f149f190df01310ba629680c5012603bc2948e8d05d238e41dc863f17c6309459796bd117634ac476815b0a62445c44481e88c7f14b404980c501de14a474682e90c7e38e49d483b90b021c042a285631f4a4194241814308fa4b8c9a6900120ba03441fd890a8c7f38e49d4864d08962cf461986018d3e0e1c5cf42e98772317c648899f182e47b45b3827708961934167916b19e61bfc5b382cf0cce193424192e31be222ac04c40c5812614a429680ef018a334463a82e922b22fe2174cccd22aa23b4447864d2aa22d22062c0ef012614b40628c8d22b233d460986f507462d8c336937f195e4484475881d17820ff468e822b22e233ba062c0ef22b214b407780930a523a34062849105d22f8c59783a3063e31ac5f1915511d6207437a8701172e34746888c8905d6321218fc5391a550ba629680ef0126) (ReplayFast.packedGroup 6 0x24452781e91fb60d747dc87c10ff6092c10282330df20f1421c8ff5079e387c7fe4439817a3e440488a4f03d23f6c1ae8fb90f821fec125820504661be41e283e3861e05440558356878b1efc3ee87c10f9602f47c88e031bfe3ca409d80eb2a5e4ecc0b0816309220e1c178839b2a110d7605e8f91149e1efc3ee87c10f96024410a835d1e5204ec075952f02c20e1c17086e706920e6c1eb881306110d761878f211eb20c5c7fa824182a228da0f4c0bd1f22293c3e087d503ee3d641ae81e901d609021aec0bd1f22293c3e087d503ee3d6409d82419e423ca20f4c0bd1f22293c3df87dd01221f043fd8fdb1a26058c0b087d503ee3d6469287cb02b602d4120839903d214c41e49119078a0d747908f292a5e1244373900f061206b44088ea923223f9c4974241817a3e4452787c10faa07dc7ac87bf1a4a032480082411fea0f3c7fe80bd1f22293c3df8d25201e06b4717424183be404405e8f910156017c1958b070aca402c2218073279a037c75441f7826a4a3205ec00b1eb207dc80881c1039607347ba8ee5200202441208fdb063202f43e087bf0faa1f749ed8f2918f206747fe40bd83ee40440e581c11eea073480082411fb63b94160809101790d6e25f8e5c8483090480580510156110c6de42418482002c7ac84bf200e07dc2359010848307dc80881cd2002072c7728439048201443024241848202ac6de424180163d640fb901103823dd4076835b201624643eb884b03963b9404880470156109c222843d086e4014803803b07c62aec3cd85c326c2080c120443983ee156c808435b83ee40440e6900103963b9405581570886038c04392591fb60b042ad893e83ef02ac0fb900b02ae34a40fb900b00163d64055835b0982401c02984391b790d6e0fb900b088602ac6de800b1eb2014c803835b0fae22bc7008f2886b71f0c42594051a2a39e475441f786b63dd40c381f70f8d0d6e0058f59097a03b448c87d31a4a1f743e68ea906b607244a5ce9b1dc91f1e0df9001037a3b940058f59097a13a429880ab01c62244043925917ae18167ed82c1127d02ae302800b0155182e7ba8193201d02ae7ac80ab1eea397c1a381bf030e062c91f8f2919e23ff2302c0ab1eea397c1a388a701b902ae3028e5f0492182c7c881410f8e3aa42378f91019a00d426d8ee5280a1f043df8e71283202ac80247c79cbe182c7c8894b201d182e72f800b1aba3d643058ee50392400469c87d30f921f741ad8ea90342066c7fe8d1f1e510d6e800800b1eb2023463c835a8c17397c3e68ea9201e067c7948ddb1a3e39643e346058c0a3e443058ea90f9b068c807460ba01e182c7ba808d006a397c80386051f22002c7ac80ed0f9a1f5c3e987dd026e181c0638ee50392400463c8dda8c0f012c124807d010a017c6fe87ad202610ac214900b200a5644303848a8f9b002c7ac81371a72045480084c1039a4042302c08500de01f404082491cbe401c3058f751cf63aa48078e7d1dca033401a804b00be122c23890111c7a404c13586051f721f3421584292016564480247cd819a00d40a081ef068e1eb406e87cd2766372a71ece5f03de012c1a382490102021402f842d1c7a402c06e89290356076c7214e7d819a00d40a08e7d284e404a73ec05f1102122a4a5c1ef129539ee80781ef1cbe252e1a381ad01b9182e8078e7b200e065c7548e7d1f22252c2158429085a402c80290130c16564273ecea91d0a40440ec8e7c9d0b3d642608e7d03aa3b94a0287c10faa472c0c98f289cfb07bc72f8347125139ee72f834700163b8a73cc5f7200939de025803b08521faa4a5ce5f00163d6409b8347049206f40df8ee5247e031c004894a9cd30abc06e4e5f9fea01f4042805f1cbe122a733c18f1ee9397e33991da8bef017c9d386730bed101e809805f086210b48029007274e0f9c2034e5d88d6401a72cd1d52809390e7ac8edf1e5138f60a184330aca1faa717d3cf1d51387e0d5900e9c2b050cb114dcb83563ca26aec00b1eb203b40748dcb1ee92246221843d2cb50f0638087350f2a2242005c14900be002c0e2933286b738bc7fe400b80be35747728e011e520524800800b1c2a06ec7ba80eb012238bc7fe835b02c21f7c3f087cb0f86347c7fa8091017a0b04a058fda80bb0524999400b861e40047008f291c2a06ec7ba80eb012238bc7fe835b0782387c0b08ff500ba1f7c3f0832f0ff61f0c0058fda9c5f06948074e1f86b60f040b08ff50fc20cbc3e193f11fb538560a48e0f80be4cca700c19f201d37de81495649be711148b2405fa01e017c2c18f909be309746fe4db783b6446202fc1ef00be3d64027889c80bf36dc807857b201615bc80884bd1f2204d42b18dd11e5203a48e588c50fca07d402f80f29ba3064c0d48dd11ee937960cb8f749bb706947fe4dcb830e3ca26dbc583201d363ea0c90069a570324694cdc31dc9346e0a0813502763fd47ac8f291a2303c49444d01832e403a3f6c921223117de21e94d9087a102470280df087a331414082931f720aa47fe87510b4217dc87486071c1e3f6c6b387ed23aa34048d19245009e3b947ac87f31e52066c0c78f911eea03249454d019c0a10f41548ffd0cb235140368d011b7a398a680ce0505263ee41548ffd1a023ca43f98f5902960372680ce050552054406e4cff8cb2)) (q (ReplayFast.packedGroup 6 0x17e46281168017065480580ab2022075c0a78f2902c23e440058f5900be22bc3e9900f031a34943e487dd034a068c7ba8ffd1d52023468f8c791fea400446a894a8157053c7948195201605847c8800b1eb202ac02f84bd115e1f4c80787c9031a06947ba8ffd1a3e45ec7fa414f80be05847c880ab029e4cca0ebc1611f22002c1ad419582c23e440ab80ab1c1d05860b0900b032a3dd480781931e52110c0eb8ea9019a00d468d81ef03ee3b9402680d908e211bc8089007040a3d6407484c127761f5c303808702b24e4a102c1951eea403c0f78199040a03720fbc1951eea058480580ab03de07dc7ac93ef040a39a20fbc1d71d52022c0b0900b032a3dd480781931e52033468d805f01d207dc25a84ed022907de22181ef26fa4e4a0ebc1d7201d02ee45d80ba83af37940cac1f7040a3d64076804702c2402c0ac819503ae346c02f872f2026101c261937d096a04543eb891d1f7209a49228d831dc908160b0900b015638141f141f7832a403c0d6835c832b0584805805f1d5206540a98f211eb2130c1e284fe832b3aa40b0900b04863d640ca844302c2402c02f83c526f906567fa8f2901d63aa404680ab1a36075c01a82431eb2081480281f728260fec1a587df02c61f041ff84c302c2402c02f83c509fe3eac7638acf1572065429990108697011c07587cb0faa39c46a6834b022507de3db84790faa07da121c15b02c2402c0f7805f029a090c261c16125e50f8e0a6871b0e4e30646b684c906610816754815b02c2402c0f7805f087e08147ac814d1e42090e27f82af035d08160768161201610fc1fa81d71a36017c1e292eb26fa39047fa8f29218e0f8c0898205061e3f6cac884031bf2090a23cd36f0f6d0f8e076808d0fa6231469287c90fba1f94a09816303ea14cc35943c581da346c25a8f1483af02ac06680c91d524f44772419588e24a2c772416182c206540eb81ef078a17dc0d743c5832a3ea20b0cd01078a06540eb81ef037205840ca8f2903ae3ff41f184c3269211e2261c1610a260654274805f2cb64f5c8204479832a3ca40eb96370fda3d621f1c0ab096a473c1adc35b1eb10656305900f03523aa41f181d7015607bc06e84791eb203b426183591d5606543f044c383523ff40558e6321d22544155447981e24b2a1f1c1d722310f160eb835d83de03720ebc1d7035a403a0ebcea9019a229c7ba8161201e06ac0eb84e92cb613ac277941908e210f48038ee508060f840f1c7c52515075e68d8f3082c340440558161096a12e480384bd1eb252c427481d682c340442b28d1b02c2401c215832d09e603344338ea9108a17dc68a900482c340442b2900f09d2346c05e81611eb23c840ebd4192cb505866e883e2817b1f64462886f0fca321c27940ab82c23b9423780ab2016078c7ac81611dca11e47ba81d7202212f405e8f910aca0f1475480cd06ba401a23cc1611dca02f47c883c51d5202ac80581e31eb211bc80384bf1ae615942389010878b058477284790156402c0f183c51eb111e60b08ee508f21f5c42585f708de401468a900688f3078c7ac80bd1f2222bc7688e671e510f1625e84bf202211e480340ab817a058477280ab1b86054c0ac8ff512523ca40b08ee503aa07847ba901108de078c7ac80bd1f22401c26088af2c6e1f4c18183051a4a3ff42618fb883c7058477280ab03c63ca40a38dc320160f140b08ee503ba404405e8f910aca078c7948147009a02ac06c8087084e10dc803843989720cb21e2c0bd1f22078c79480cd1d5206a480741e3817a3e4408281e3019a3aa42fb965b017a3e44055814d1a55078e0f181611dca02f47c8813b03ba40440ed80ab03ea24a42b2814b1b86402a0f1c0bd1f2204ec08281611dca077480887e910d2078c805965b0aca41ec6c741e382c23b94055814d1b8505860b08f75114e02f47c881611eea10e40e88f59078a032402f900f0326065c7948ea90116110c0f1937d096a472c276d2e50fa510e605e8f9102c23dd4453911887c722bc79443c582c23dd405e8f91201e0f1480881d9033244621e2c0bd1f22402c0a185652bba1f9c69281611eea403c064819728363aa2188d4490a7507a609a80c9061e508a0b0c161201e06a415f8ea883c702f406e416183c63d6479480bd1f2204ec0b080c90156017c94581e923aa077c45187e5202203740fa8565201622440a682af09fd07a605e80ab200224a4160814b1fb60cbc1ab41e3817a3e4404880c903c61f948ea80b883c73ca405e8f910276024406481f503c61f0405c41e3817a3e44794813b00be1f2c3ea952f1da207dc2758349096a0c3c8058ff502b24bd427f416182b602f47c880b51c0637fc52787c10f7e1f2c3ea87dd03d208ac1e28f5903c604d476881f707321bec0b08f292a5e42ac736416187c63fd405e8f91149e1efc69283cf1ffa130c9098fb9078a3d643e087d503ee0c4476886fb02b602d40f1839903ca14c407681350fba0244064804512ba39b40b08349092e10e2261c2a31c5d10e625a87f100be00e44548e7106ca13b4416900b10ca3904261842920090f8e05e8f91149e1f043ea83c51eb20f8c0fb43c59e4207a405e83c51252052ca0643c5817a3e445278f290f821f2c0f480ab066e228c7fa93b31f72442c6fc90f086bb10ac1964205862e07da0f4c0bd1f22) (q (ReplayFast.packedGroup 6 0x2cbc225822700fe01ec05f80b325e22bec1ab83490d6a3a947738ead056e189a1b1c2cf06c608bc2918fd9079e0b6c0708f8a8f7b19e49c887bd1042303a3dec60b27222c3c5c18bf90b262f8c326871188964832142c227050a0a0498d8d748cab108c8da45cf8df20b3c47285cf11321864993460b8abe1bf43058563245e561c9c886790e9219541748e93187e1c445c3479ba92a2254514471197a60d2459082cf0cce0e642b187110f363094326962b116e230442987a32a860f5c05383851b7248723cdc2df0ac647746288c250b221b948db90ff03da30cc20d8423263d1c465e982df16420b3c13982811b1a07b49c188211866314437d84970b22192437286b39a5e1ec232ac60b0ac648bc1cc9587272219e43a4873f0caa55645778aff126e2c5437082df25aa1bec46e8a39162e114c8e284a3094a12345ba8c9923ba2c6a32ac55f1f364e445c19559096a1cfc5778aff162e1b8416f834925aa124446e881d24da07b4a94917108461ca411584df021e0c6a31bc937096a07b4a9484230bfe046c26f460bab0e182c41e95591631182eac3883d189116d60c08533187915f629984ca880f15f418f42e98ac60ddc05a85b505d2309462d8b210c9a4e4491782cf2aa22f4c1cc88c106921ef2174c377016a16d40b5874505d20e749f1882d102a181c17886e7217a4e448e2929d195e123410a8c99080e535c6744607859e170c92b939117c50ba617490bd1679170e326952685e34e4460942e98e8a123c1bb8b2f09d64e4458782e70df6200c5ac85bf16be164c17480b50b6a4e442e18c2518b62c845e9864d0df60bc4302c8b72aa1170e2e188b705c21d2c2298679245e0e64302882d0c0e182c5f18c1329fa199cb15460b8df608b2303cb0f0df64732302c2e127c642a45878b2f04e61bec275880323ba2d622e1d0b727c62c3c37d82f08b6b2e1c5cb8bc115f619349c88277073a55448f3964b06c90ba629482e88a3b1b9cab9440798b62f046778b630b26232a1f1c53f0a42147c31b86c9268d0ba63c5851c816b02d42da95b4816b0e541f1840705d2158c1c283871cc605ac5cb864d0b86155c7cd956f15f6554445a83f9223602d40b591c50a1a1294928843727923eacb2945c387c60e1c1ca84071cc62e5c0b582e90b860e7c33284531e1e2e7c29b935711da223cb1583d12185001e32c874b000e36d22fbd2c90e21101e1f18387080d170e2cf8bc487c7398c1ca89c9170e1d2c4aa816b2b6a114c2aa92a7217a00a424684a5186630945ba84eb1b52316c86d8c5f0cf24e4496d91dd17a6568462882df0df60ffc7288802872b0e241c68e6312aa56d40b583e32756101c85e839521b62dea1f1c389071a1b7c1f183951bae34cc57743e387120e342a989630e96196400383e31b6916d64aa8e628b3f4eac990453ba7562f12276c16b2a55130e6eb8b96880f101c23ccdd912f9101e3a58659000e0f8c6da85551cc50fee7d181891d6d0f8e0b58e62878b16d436c4395840e2f021adc65518b10d2e248844b23110c9e0d981b70603036c100424b864e13820fbc2eb2591075e63384d1243106562a792da82c306540b0841d15a505860ca816113b22b5a0b0c1d7032a1ba40b08a9b073e199489e88e91c122b0c248929914e9075e0ca81f715ae1bc4568865715a61bd454486f3156e075c3748e0915862aac1258e1083ef27640ca41d794c205841ce8a9a832b29840b08a9b073a298456a816115362aac329949714e905860b088c903ae2b4c3c481f7060206549488ac2860307dc36190ea832b0584464891303ae2b4c62a8acf1e5e14c43c486fd032907de0b088c915aa244c0eb8ad318aa2b3c3278f2f0a621b7c0fb887911c21d4c1c68a74832b393c555416192262b5c0b08ad303ae0e546d786e915862aac7ff8ab70e0226240ca887911de455454482ed1aca29841cc95d12d023954125c5311a2d05864c4839102c1090e329928082c305d4561815b0cb6058456a41f782b605d491e8ac283af29d41c8828315562b5496a88d7232206541c082ed15124c34530419582b605d4a738ac282c35414555411781f2483a010c02102c23bbc0d28f00804305847778ed3022e00840eb4117a6f2034414e800a8043013c76580e9006e04d408b830f022600843eb4117822e3ba4036806f06ad05860b08ed911fa53c476489611dee045c7748195229d05860b081d7a9e23b220b0c0511dba013c3f98eca8043013c7658133022e3ba40298ef900a23b740108f511e0a0584397824b1dfa3b64255835a82c3014476e80531df2013c76581331ea23c1408b8ee909b61eb42158160822f01440278ecb18d2090c08b81d703ee3b220ebc3011d0600d40298ef9004601c41a58ed30b3e075c21484031ded075e1218051009e3b74765813703ae03b41e78ecd03223bba1a5c19f1e010c060cd81a706963b4a08bc3011db2045c15182991dde0d761e6800a822f00841808ed9048601440278c691dba093c765813700a63be426d8e83006a53c4764811706061f5c77782970016033c73f8dfd08523c141add4671ded0d2e1e78eee86030c141808ec91dde06ac780424380a63be40278ecb097e3bf4038806d096a13046cf8f02840b0b6c00541f7a4ea045a0ebc24f062e33e20cac4ab02c31cbc77e414f860e042a055c04921b9) (ReplayFast.packedGroup 6 0x144520867724550fa6026804f03f658d21edd1710ac10d8e02980510cde51d2102c67b00d601bc167820486a3554452a432d8dfa1e0c92043218dfa1e0c93042f1836a58540dc42b189ea1c2c33b95472492111c8b88265056258740a68d170bf61c8c39486551b86431498f8635093e11546a381d70e2e00c417985e485634924223917104ca1c2c33b954705e2021c15780e51b86037c87d946505610bc626489b685d349248b8826517ae04748af42858abe0a12164c55f0cf60a12163c55f21660a16b3680be834f129c36c40bfab0e4e4403f81a7170602fc1428bd1161a2fdc13b8389242a237c5f086532d164ec460385bf18190a1605f81a7170601fcac382c7050a0b24b458b2c8593561c03f81a7170602fc1638285293e5a2c61142c7987a0b1c5a34285817e561c0d38b831d2601fc9c8941107320a141638c4f18461b7c24885bf225a07b446e926d17090b1e36f8389056f59043aa4285963e2d5c17383890dbe12442df88db0df22d7205fd5870abe19e40d38f2b17063a4ca08839900fe4e443b48b6318b60bc4666827705ce267c24880bf19d216fc67785930df208bc14240bf99be333424883990b421b8c05f844907d214bc64683ff0ca20adc847907509d2159410a80550e7611940e284de856f200c48786f90bce589a05fcb63056e33bc0ce8423017e11ea15bc66b0df208bc44b92250816202416441a780fe561c9c8883d034e16fc15b8c5b05e232bc66f8ce90e8a0b9c37d848f09d6200c64642b7a72220f40d385bf00fe561c15b8c31188e313c2da88d923f90ade9c881a70b7e01fc15b8b3b17da527c65142b7a72220f40d385bf00fe28fc5ff8c0709d648245f041a7907a48bc1cc807f2b0e069c5b18c5b05e232bc67787451952164c117848f050b5b1c5e041a7907a48bc03f95872722069c1c4828516762fb4b209214850b0e6436f848f12062c345128b72847354c426241a78e7e2f4458f8c3103da32a424786df00222e1203fc60b00fe0b142af86792cc60e6441e81a700fe182c1c49391050a22f446f88d711c63a0444790df0f460f5c1ed8141056e2c244968931160e39340f990e30d0a187c2f7910d04710ade1c4864b235e187c34142858abe19e4b318399107a01fc30583890c964e4445e88df11ae223c86f8285160e0adc8d7861f05d2547459a428580fe182c45e88dd10be069c9c88285058e2c24580968b215a2c145c18b02858f22f446b90df11be223c1c4864b235e28fc30f8625058e0ba69ae9248858f237c8a8864b05d10a1603f860b117a235c86f88df111e454446e81a70712192c3a29391050a0b9c8d78a3f0c4a0b1c5c182e9901655ec59b42c7858e2d54595968b198d0b1e36f922509222d0c59385e91c2d0a16584967b1615069e03f860b0abe4e4433c8749034e4c1c1cc883d0dfa3e6c2df86eb059e0b1c585828505c22bb2142c6df0712192c35c827316020a1439492e6858f22f446b90df11be454446e86df059e0e24325874505ce46bc90d861f04fa09ec1638b2b15ee2a9c9969284858f056c40e86f9244a0c842468491092a124c953894129250ade41e83890c961d149c88b07169a22f436f82e711ba4684912815b091a12449538b40850b0e2462688df11ba223c40a8f430bce1cdc98283470f762bb211cd0a9235e0d420d3c07f0c160e2432581a72aaa1d4c35593a51cdd069e305807f0712157c33c966307321bf43258239034e1bac9c88749050a09cc30f91490bce4b9c39b42858712313446b90df06ca46bc3558b0b0cc64e2a11cc389068e0f5c41d879f2181069e9c885be80ff08e4174860b00fe4b6c2b1855f1f3648bc1cc8775034e1bac14282b7065a0b3c13b8667272216fc163432d859e173cab08522858f3324644857d19550ade305807f04720a1416782770cce4e445f782e917f214cc2658be2850b08e42b1807f167a157c96d82e9169214cc275852f210508e611c883d16a108e63059391107a0b3c60092571769069e03f860b0e8a157c9c88679107a1bf4b318399034e30045a88cd5193e0a141738277059e164432486fb091e1b8c35941a780fe182c3a282e904720b9c0d38b3d16b22d2437d848f09d61b8c2c885330d7a590a0d3c2e900fe0adc6528cc3091e13ac0d342b78472182c17382e9107a01fc3a285910c920adc64b871113a50ade37d848f0c92164437186bd0c0908e6174807f27222fbc5878dbf17f2123c0d3c5330c4101fe41e807e833b4e0c8b88423083608e492c811b136d01fe2af86791e5601fca0883991706182c9c8819d034e4e0c8b892490e52137c0ed90fb18c6411c78341a7aa0e33940d382b716be2cbc5ac866329c90ade13b8667241a1a0c22488b508f60fe4163419d970601fc2118419034e4bc40ce428598022d4466d879b19a9069e2f682cf16be2cbc5ac844b0bd24aea0cec55f0cf23cac5c1807f2b4214bc25a860b2006069c1429009085e0674ad090031ff20e1c18542858e921c7c6bc41a7896a52f47938ee1099e3fe47ab83872c6d06760ce81a71f1a18ec2b4832c80ff20f411087490cf24e442af8707170620f432a8227048a1ef4305852f050a0d8c03f8b48850b2d7c3038bbc80ff195411382450dd60b9c3a285930cc61be41b18b2f0c9a01fc142931b23ba2bec22a86b51aea215455385c080ff)))) (q (q (ReplayFast.packedGroup 6 0x2ec004806d003e0814086806b00a216341a5420580a202ec03880050012060c2c4858d0835060e026804f03ca248c9a98910817701442ba85710ade106a038c051001209fa035c39703650146035807109161074028406f9126069432d405180de02ec0288a3b040a060c002420580de248a0c1c6f112fa254cae888e9216e4f8c4e4870307d102ee110806f000a26741d1897d147645cc475881d0a46060a037c00501760884037835906c60f8c37090b105c208c44ca406f844201bc05d800500120a244ba896312be1d3410283a324f625c4763860321d60a0c4ed9185122d0a2600280bb06420da411086e105122654002898712660e947de4205844202ec00287690f260812110c67704410a261c686e1000a0e8ca4583db07f64484b4e86610a6214d41108a05146a07b48ab828887b70e8c223436980a625ac4c786e1071a0e8ca458a1b0ba2285c4a28cb723c63472190c0bb000a014c47f86e1071a24041d1948b123e174448d91f1121102ee38183210176258c1f488fe81771c0c028832106d200143b483db07d202ec223d17307f723a43cf89be87d30ebc24943db86420024a48890486d307b424983af12350c860288009000a0c841b18369142e264c9e189ef1a4628121b4c00500a20d8c17086e106b20f8c118436399ae25d2190c35907c6001447f86e105c2246c118c6f128fd014602980510cee51d20f4c1e91edd088602980512455002600482210ae215bc2ba82310836150c486423180121524110c23102d205ac004853102b6001411083211366166c50543218a620c844e487a510e6111c4e0969d03da0d8c4c14321873e18cc1fc855b13f1088611088930332196a118c0090a62056c002876900a208c448883db123646a447491670a12112c48442318a62056c002851302ea24141cf859b124608c48dd88f12d022612118d26711fd0026036806b00a6013c00481ef030e06341188321037e149410084df0b1a106c486432180a6013402783fb1e76419c7b4905f1de2022c06380e90266130494b80b8846300144bd81690ed202ee1d2849480130014004897b001200143b480bb122205d419083bd04610c8629485190ad108c6029804f20ce3da482f84c1217e243205dc00902b6001405d922302c102ee029804f017651a448640bb800a20143328481123d00260ad800500a6013ca66816b02d20e64004875f1366137c4d88497100a398433289b509022702004d4cd02d6056c0048199017614b432d822081770e640028053009e02ec23c857b09be0fe419040bb8732282c1c4894306d21a94358919c801353341cc8005001246ec47880bb07d211e44fe8a0b22e6166c1188a0487d3120405d91bb11c60014029804f08f651a41f4447b941622f450343e9ac420c8205dc0bb0f1e0d2a05dd1bb11e2001405d89fd22e62814118968121160fa4503423180a214dc8b889e8817746ec47880512c4202ec29a89eb22e245cc50b40bba37623c441888790a0d0026a668399000a01ac028804d009e01bc05d800908f211ecb2484a71fda3dc477f8faf026a003c118900c894f001429a926712d511ee90d838522ae262a23cc3990c66488c50f40bba4ce25a2004c56308f20014026804f00423ec47b980c9026a07d43f291d50176002223cc00500a6013c2c384df07f2499c4b343f98de64802190c63313f10016002899f07f20c84510800500a60134027807122ae519423c8a0f04422794350869b0f1a294c23d89fb0e02139c868968b146111ee3298533092e3cfc4738385014e57aa23cc57d07f30c8400283f904421a343c68a530a6201b4035806f00e2119c49285550ab6222423d43e980a6014434d85e0864300143c5878904410016002883d06410816037806d06ae01ac16d805108f2081451a899912f2253c1c68349045e0e447ee420580de01b41ab8205072224ac499838d07d111e60288a49133a25f41a489530a460b3c7ea43e388f20f8c1c389c887d301440278f67062f3f9418b901e87c70e3423c432d8a520f8a190c0051046001419685710ade0c8420d89fa865b294c196800500da01ac026804f00de01c449283e903ca283c0ad950513c90d2e8ab9484865b0014036806b00de01c40fd8924864301b4035806f00e2151449240238ca20d2a002c0050ada01b4029801f00460134816850d044214bc4f984a70e921ba419683210bd60c8c9cd45b5a632434a2b6c56d205a555c486456d896a27cc20dc053009e3c4a002ca210bda00142da89fa800b16fc50785e514a60014518968b13c900162f28a530bda00142f386df00a642040278f7300a23fbc02680210836421c39783f90c0640ac2e58a4d026e0c5c007929e883701b4035806f00e213a420d8bd6800b014c02880050ada29022f6c5bf0a5e17962df8a0f1442014c028802300e22794201844b153e28c48a183ff232e01547f5906f13f617248b88a408b7f01b400f802300e215f42a685bf14a614ac20189f3021a570a2dfc9e50afa15344fd85311442236489645b589d627cc843457d88a615a60358071278a122a291c953147608bc4ce449592b60e7c49b449385da20ca23dc47b1442283c4e889e51f1227ea23dc6f10cd246a4a0189b3228226b2223c59b235221cc4d9442fa5aa1b8416f8a388837156c49242a383660a8c0d843f980a6) (q (ReplayFast.packedGroup 6 0x197c0fb82e505c61d7c52f85c314e50b96326866522e623b4474888f216e5544b3d8af316860ed485442e3974e170c5a2403f872e197c9a5878f0c6a07dc01f8c1b186e193486d8a9918522c5c1d29551116a42648b9841c807f1a1401f82e503ee199439282e303d91c9692485f9152a5a0c54e4685807e0b941cb865f03ee1994171841d8ebe07b2172c1f70cca02542258e270eb221dca92862718590b8e24885930de246a48b088eb11d2269c4d58b790d6a459c17182e5247a2c74282403f872e197c9a5878f03ee19942988535271e058460e844b0d8a07b4378803f188647e43b488ed2b7244f201fc03f16310ed631291f883ef0e5c020865f03ee1c9420e839713b233843428741197231f4248875d22b22d3c62295bf17fe2ecc16e8349075a1b9ca7585310e760ed23aeccb919c2311c4ee875d17651d7e2ad86c48ebb124437382e1070e3f343118c9d0de2156c39dc6c519b11c961cb804103ee058238bc149237d1c2e7a7846b12fd1b5623286448d7b44146f7451d85020bbca9f82ac87f7127c1b441f7883a07da17cc169050604620fbc3970c421af41fd856303ee0e5c32f849105f2147436a8e27247a323c385815b1702394c3d088eb0ace156c6a58c8f09d21c0436280bb26464c243788c23142a2e5236ac2f90d7a07dc43c86d5191e1c2c5c046d590ee1aae8a8844b07fe194422d451d85f21af41fd911f0d550be635e83fb0a3a12d417c8fc50d5514760fb86bd0a3a12443a183fb0ac61b546478cb11c4e1c0443a887b23761c5c4a68c5c8e2f4564adf8c1505d62f0c16e93230dce489236ac1f70d7a0e5c1fd85630cbe1b54367870b1ca623ac40e855b0d8a2cb45ca9323080e3474611915917c11c2e1cc839f1e6a308a36ace5707320e7c1d28f35163d14766758c831cae0e641cf8f35189d0be635e83fb072e12d43558e2710f223bc17c8ceb2d322d5a17cd34b1c4e21e4477865f05f22f0cb4c8af885f3389c43a84eb0e86158c3738fcb24f20fd408292c121a24c8c394872b05f2147235ec3fb0ac607dc3428ccf0e821c5c35e8cc10e16325424786f30ede23ac474885f17521b9c9529687187a0fd48ac92c1168e2fdc00893228d7b07dc2b18685199e1c5c63983fb0d7a325437986d521591c5e1cc839f1e6a30f2385c56303ee1af62ad86850d7a333a1fdc56303ee1a1429886b307f614d435ec685072e197c36293230d7a23ac474881d216e1c2cadd875c8e172fdc5d48d1d168d1c1e2cc80ba8d8b45c49248d17033a3c947ad80b305651af637886b9aba22d1a1fdc56303ee1a143598531072e197c3a38ccf191e1d0c22584910dd24d2c3808d4b07f613a405d82810d722e2c2e08ceb0dc60ffc3288219211e179c10a8737056636ac15646b985021c04647844b0236049435c85c119d61b8c1ff86510432423c2f382150e6e439415646b98e022b949a692f527b10fee6a58701191e158c1fd81251aa6305435c8ae505d64c8c5e186f90dce00445b246b9893e1ae401843fb9a961c0464785631716127c35c80bb0afa021c39482b102da0fec86893231bf6305463f8cea8d730a042e08ceb0dc60ffc7a3958c8d67158c1da8ccf0a6632c2355c095191d1a16295863a8cf3021c732463b872e197c39241f783ee2b2431ac6e91c1107de0fb83970c422abc574937b1cad07de1cb865f0e8e0a0c5ea898d0c6a056c0cb8fd70566099c55794e710f223bc5748bd50a6a395c8d48399107e566c92a86ff03ed18d61cb8bd5050648c41c0839905da2a3c31a8c8f0ee62e5231ace5715d118ce37f82ea8c5714bc8454627889647e2310c7832695181e37086531a310ba621185430c0e0ba426f460b810e0fea303c5430563108c158409d81b20272302c14d08f504a6157814d025117fe3369694880f0b841c3863c87270a0c1c98f33246100160028406800f001400345ed800a31922f2c00513a917860028b748133001404c431f800a0c7a049c0050125031600280c48b97001444e45bf800a2872014c0050051030600280c0802f001400b4541800a15022cdc0050bfd1666002931a8afb00147ef4575800a35ba0bfc00502fd15c600293c08adb00143154569800a36d2291c0052c0914360028ece800700140014507800a340a03bc00500ed07fe00281fe894f00146104495800a457a08cc0050231124e0028e0c890f00142cc447b800a34ea23cc00513c101e60028078888f00146e9442f800a220220dc0051b790fee00289f087df00146d943e9800a31521f1c0051ad50f6e0028da486d300146d14179800a05e21b1c0051b390d2e0028d98864300146ca42b5800a3642144c005090d09fe00287ee8463001415a416f800a05ba110c0051afd08160028d7c830700148d140bb800a35d2043c0051ac101c60028d5a80db00146a7406b800a266a029c0051371014600286c4809f00144664031800a00c2026c005010d008637d842e803f007c548883d02c21bf43c18e732cda56a45428531150e13ac541887120d9007e52b878715050026324967a800b00140288009003e008402681fb12190136026804f07dd00860288005003e1524486401f80a2150c0268051003e008400285630012014c02784df0b1215ec7c18fb1249e3dca00fc5870aea2f5a002c0bb00e201440048005003e160c2968182803f) (ReplayFast.packedGroup 6 0x1204049899f06390e5e00886e50b2212442d385a506b232441c5875311ba217c25783fb0c4a0e5a1fdc2e10e8612443d7838b0ea623748c885e7213e12dc6368959115617149248c8a86cb0d9413b8b3106ca189430c905a86cb0d9410c888b24760fea20ec38b22dd0fee154838b10550d9610c82e121be10740088c9107160fec1b2441d8896194482d43fb86b2443a037c5ab0f4d01561ff86510dca0e348a987528037015410c806f1662004400d8c90872f443c69643938722528a1b5c0a72d4101be03780550902323a037c055191e32041b584e909d601bc63642a980223242037c2190e0201bc372850115660044648852f071a193c3a988df11ae3a048c886730ab6352c2d6909f209a39d405d821508921ed415482812be10dae02a8c8f00de32040088c91119e590a037c219002232042d095a100de32443278ab30a6631b424886e50b221d0c8fe964f11be237446b885f21be12c41838e87191649b45f29159184e2cc433582772d660daa037cc81156614cc63684910dca1d0c27485651d0e322c0378c9123fa193c46e926d17ca45645988043184d01be3c688930cb601bc0d58f1680ab0864372844b00a908665cc82190d5616848a188df0ca229fc89683931789086610c8b990b42450c011421997322edc2d0914307fe112c27484eb17421c04b458219178a179c37492490e622efc3c685e917850e4e1ff844b0a5a267c0fd95c7063b163c274802285d72ab453942e58a6a0582171caa32a222b9a11bd26b170101fe1718a5905d62c7c1728b15046e2c6403f8b231d0e07b43788bcf06390bae1728b1514b20bac18ecb83162d0bae57782e3046e2c6403f8b230a6a0b9458a8a590dc234242ad86f50de207b468b8afe85cb01fc5918237163214dc0088b210de60b9458f864b233e59dc47442e580fe2c8c11b8b1900222c8452c82e5215e2c5c0b585551a9615a2172c6e115dd08de11b82e380222c8213cc38d1a7d08de52c81fb04f22c542408b1f0c9601fc59184f514b215242e590bf090608dc5898b170c6e237c2259151111e116cb3d962907ea4cb458d427980fe2c8c52c81fb0b9613b49a98b16846f44b4589407f80fe40b47398789017e296203fc237163e09e43c1807f14b109e637e967114b108de1f48b1b046e2c5c41e8b19162a14cc2759113162508de52c85571e5e2c7cb36807e844708dc11142758a62345c88141f78d76510204acbfd2c3e2fca020c67b1b7100fe9248bde80230e5c31083970cbe262c02081f70cf614b4974803f0082065c918839903ee14b40b680b1072e4c2487582ed0d961b0c1c980b3014e00443328f1904f2025432682e3044e0bac13a42e3a5924e7c13592eb2a9d09e698480310d9609e4820849e84f3089c38342758d6e23b48a891d7248e1172042c6650e7a1ada020c03f050607dc33d83970cbe1d1c7eb82b325ae499413380e50099004601f80412b7e004413a81f70cf619d49648085275d09d60fb867b0cea00fc1cb865f1b725282020c03f2b7626240fb867b072e197c3a390d90082262a008c03f03ee19ec1cb8747272a14b400895bb131201060cb8db91fad004602087430c6609d45f28b991916124437386f900222cc213ac1f7007e0e5c020844b2b7e1b2c17582750c9a1d1c13c954308b6029c1fa8fd70ada425213cc74310aa216445f955116222d8424896ca84eb193457e8b77177e55441d093410b9d010601f81f70c622eb40208bfb05be0d245fd8c770c9a56fc5a58df70d96554417588b919964ee440e86f90639010601f86312b762b3201fc3970c4200fc33a8041007e07dc33d863b0a5631dc6208bad0b862d2a020c03f072e09d413c8621072e0104640427984ea00fc0fb827913b22e6459893e3291e20bc418834706922acc88b87a117ca00f41158d4b05c6139429990d285c71c0c0928c930ab62e2c1fd427984ea00fc1cb8621184d09d6280803f03ee0e5c225864d05c60b944ec89cb139e2c8caa88275116e45e44298aa508b6352c1fa83ff18a61bb487485c1212a1c0439480ba84eb1934aa888b722ce0b3c333844b09963f9c284827504f2126424d965085cb0e5c32f86211896267c3b242e3807e07dc1cb865f26961e3c31082e305ca2bf417081f7072e1884374844b0e86197c3a384910dce29a420e8b610b26198c31a8b5b0c4e21dc3d88e2720da1bbc37c8531167e2c446a581251716127c2e0860a8c6b17a402a441d883a21dc836875f167d1076326844b22a254946f5845a85cb193428085c30cce0b3c13b87110996164c2989145177e1b1453f42e38c9a112cadc8bb716a61b9c9f1948f1c3644a4417834f1e62454422f403f83ee0e5c32f86650c6a4d2c3c7803f05c60e7c20e87590d0a193472b84911c22058417282770d3e0e1c5ce90a30ebe2ec2172c39f234a2bd43af86e705c20e1c1728b4c8d0b0e7c04a8491076a2ca45c78aab059e0b841c3855b24ae4aac5ed86f11a2e31ea20ec39f072e197c9a5878f03ee199431286170896025420e877122e62aac3af8c7a883b0e7c47688e9111e42dc854955115e10ed629a8f4d17010b96378862285c707dc33282e3012a2e3459382e1070e09dc203935b255614c45ec86f11a2e31c2171c39726961e3c0fb864d05ca436c1718b9b0b862cca172cba32a4e2d02171c39f072e))) (q (ReplayFast.packedGroup 6 0x48d412482671b16045c6dd41f1837607bc71684e9063e1b6c2ce873882bf06ec70380f91c52057c2b1859d1c7503e60a68605044209241338e3501f236ea0ddc26d03e1057e21e815f096a06ec10c84331c6a088408d82168433015c27942179aa2015c67b80650856388c1f3846d2602085c6dd813f21ee1f9caee8d691a69085e1f392be837721b442181370ada38d20afc4b501ca015c0a38523044201347038e350492099c6dd80f91c5210cc22b8136822f1e0409f40f98072164c2c8805b01aa211c4264061822e3754030814b01f209441268e35044237b207cc0f91c3a01840af8269037637b40f8c43d01ca01ca0ddc06102be09a407c8e1d0656386421e8d87079636820afc30f0b2e164c08b8dd5046a1fe487b85911ace36ea0a2c4ab1c5101860308e291e4235440a284ab1c39051670381171baa093c18785970b2608d43fc90f71e42354409f8dbb00c238a44008837026e38d422085b728ce00bc202413f8b2e1644182821e826f164c2c8825d086617c208bc3371c320cbc70380611c520f241e38da11bda3c840a480e104c2354402684ab087a387207cc06101e338a425580639e423542030ccf700c603c46ea832f1c0e018412e825504b21b0471a8dbb1bda442c10485d30b66479479140f180c6093c1288e070e5e38d2031cf211aa200dc0a6830f00ae165c2c980631baa012411a87f70fca03c46d080f9022e34d4064879d084e13fc2b180572bb9045e07c80f11e42249c0a681b3020f110c96340f9861e165c2c980631baa08d4400884f0b2a03e2078c30f0b2e164c0318dd5046a2004427859501e203e625a84cf082e388a078c30f0b2e164c0318dd5046a1fe40248f211aa200dc2ca84fb1b1603ac3cb808901224c4469a4063865e0cdc7038e19029a0f1c03140d5899e388c025805700b610b4a1640639bda098423d406199ee093c12e82551baa38d46dd833506720f1202dc5950b2612d42678e23085a104a02bc0571b4204d46b8813b1aa205046888e0680af035402b80591ae204cc0c38d5080b306ec08b405781aa016c03185951b16015c7038145027a04dc7148d511ae2489c97e81c3096a133c69a81e31c45015e6c580f11aa204cc6b8813f1c5203ac02c805700c2165c2ca80f91a1e036c0f8889f0fee027c0488d350386041c0af8dd483e31cbc71a806300c2164c2c885f081f3362c0788d51027e38a43978e3501d6016402b806300c2165c2ca85930b2202343cb88a10be1035606a8e29027e3544078c19f1c59035606a8d710266354402d805900ae165c2ca81870336362c68780ed011a027c3d993cc81ab035409281fb08210356187805900ae01842cb85950b26035469a81f101ce03e40788d8b1aa2024409e87971c0e1fe419782351ba907c6187806300c2165c2ca859326da4c3c25a8e23082621343ff823503e1035603180610b2a164c06a8ddd26da4c3c25a8e23082621343ff815f03e337541978e071e4204f46a8415f8b2e164c11a830f018600947a24107865e4c4c29340ad893a4d94271855101f9024e1a781f107b101562cf853a80470e3453f401b863a05b41c88283002202b422584910036179c10c85a100460bb4875815b02e2539c43b815f1e8e196420f939719e9008e17f8219092202b437283ff00360c741b284b3020e378c00886510896008c2f385910e8601541cb8093182e19dc92482df0dfe1774659840b26d2326437d888b10a221d43d8923b24c6539c1f28217011a59421cbd68b0159015610c80ad0022015467942ff892202b410c86e507fe006c18e836509660e4414180110ca2112c2c887430bd20e5c21d83df1d023d1c91d865905fe33d435a88dd2d710f7e372859111be1ec48b782df182d0e5e00d85e9063a0e4400880ad092208648f486f902be3054a73815b0b7d0d961c8828300220ffc328844b0922179c37285910e86218442e885f1d0245447a3919111ba48ec93186290cb2539c10a80a702b60aac875930905ba1b2c17687af202e177c1b285e90df230521b2d12d19e50c7605682190022008c02a8c5e82bf0ffc372887710ea21e4740885f11c248ec259830722dd02b6011801b0432309c05685a70b46004464886e5071a1d4c46e8815253a2f948ac8ab2815b008c613801b04321b94056885f11ba057c00892d31921057e32782a8815b1b940088c910c9e02b42d7887f11ba4b4a056c0111922193c1c884910dca12cc08384af05061d344ef89e30bce16442808217060e0bfc3a988dd0d6a1bbc18e8449089e057c3d98cc5015a323c2f48c8b0cee1774a0c903b1d6214bc0d185ca863b0044648864f0ea6235c8c888dd02da0e4427484910b4216443a18501299e14140ad8531096e43ac79c8c6d2a9e2b942ba92cb207607142e5852e82bf1134227809e8047006c10c86e506ca169401188d702be00449958c9082bf008c428801b06ca169c2d294548127004452840238432006c1b2839723220b8437285910e86124471387af012612ec01140938432006c1b283970dca008c10c801b05c20d942d285a7072e464471386e50b221d0c24887af00221bbca73815f0a62112c86f85e70b421404274845b10aa216c8a8885f0f46237c690841d020a0c141838aeb19662b94049852f19c65b342b28a11249206849f183df272e203475d409383f6) (q (ReplayFast.packedGroup 6 0xcbc4eb40fda09610ac7d0804b022e044c09681032b663e84089904b0286045cb678f7b03ea1f948ea903901fa07747778dc903763ff207ece3f025603f2096d5b3025a02be80f8255015d04b68258f37006e3e840a187ea822f133426c8f21022e04b2057c0af1f8504de80f8f37006e1b6c072905504ba1ea442195b32b4247fc2d0867b0be904b682795b282571bacad041178ab63c842668fa1022e002c1e59039259650acad94117837656ca089c0c908e23bba085c1df1fe502762158565208a11ac829409781c6122c02f8eb3006a11bc822847120a6130423980471c7e03b408a87d7012e407c08586910016033c6f8809d0d2a4152085c46f208a11c482984c101da04543eb884b1a2a40f40e4903901861b6c82a842d01f3103c069c3e11c55030e1e3800a812f150402890550016096c9cc405f80be068c828405f81ce002c069809708e638fc23482931f86094c237904508e2414c0618fa101a2042c02f903d01f2158c73b81351b6e3d9a07ccff101f2412a085c00b1f420344238905308e61d4407c904b23b23a8207cc565085610e202fc0d308e247fc02f80f18132163a02fc0d323fe158c04b8011018602fc073843d08e2414c23790450af6017c0a9804d044e102202fc00b1f42034479b81b30276073c888816903ea3d9c81c863f0fca1304187805e81cf38fc14782a11abd03567d0901f028200dc3d387c90f3a23140a68f6701d2042c7b38fa1203e05041a48112815f407c71f824f04b209747f28ffd0ba6415204fc1c9037a40e47bd831918d61ff44ab407d833e4142032d4051ddd018e0ff945a80c319ec7d5405b9d5e4fda029c26700a501162218589238100060008d71008a3544074805b1c52018470e8593015e01f2022c0611c3a0114715802d29a901160308e1d000235c471480651c5a5064711842b00c6067c4278da10fb23b44022407da832388a032c0011ae212f425f8e3308d6388a031c5950b2612fc209406180b638a42558d511c5a067c6d080011ae2064c6c580ed0b2602bc711846f08d634d471984bd1b05016e221805b1b42055c2c4945b09fe38b432d818d06c1016e02d8e070e5a38ea02dc3d31bda24d471d40458326362a00ac15308f5000603180650292000470e84ab1c5238b408380011c3a165401d806100ca01646c580eb00b6070c69a80450b2e02442558e29002a213c2c984b5099e435c71140658002387401d85970b2a36840328f211aa201f471981dd03be074c69a8e191b160114064809101d659443cb87bf073a384a03ec09f00fa36840308cf70aca38a471d814d1aae04aa04fcf211aa201f40328da1000238740308593096a048404f8e330aca38a471d85db1c46012c2148abb108a24d43948ded1c6a096c722409f9e4235440008e1d099a051203ec0011c3a03c40a6807d020e38b203ec4b5099a133c7198e23013e362c03e8e2c813f000470e84290b262aec420887d00ca36840e781d11a6a0c4470c407d82b600441b0406580c2489c6a8805b800238740a2806119ee057c7a2400181f237b4030843d000238a40328da11b0e01641248d8b00fa07140e18e191a6a0af40658091016e1f0442087f10ff604b46ea826304be09947038dbb1c6a04fc02d92fd1aa101f6a158f4480cb0004714814d00c233dc0f8941901f237b406880011c5201842c984d11c761cb439495910e3e38d480e91a708c20352000c43d01f237b408b8da100fa0194000809f0296039a04fc061244e01347df80df035d019601b80351aa2343c0a3805781be0132000c0011c6a10cc07c8ded04b6045c6d080d1013e388c2358e330aca015c2378d35008a1faa000c1171b4203e46f6806119ee01940008dd5026e388c106809f04b2094c7038dbb04124b142ea83ea841b00e41068dbb005e519a04fc04b01a2015c2ca85930f3a211420984b91c66077c04f420d80724afc6dd413787ce11b4980813680030934000406581f237b408b8da101a2018402b8cf700ca10ac71183e708d611b49808e330aca04dc6ea812d0fee54d209bd421041a1b52096c5970b2604da03ec0f91bda045c6d0807d025a38d413880e6826f08cc15c82bb1c32076c69a412d849210cc0008dd504c6039e1e98e068003034402b80011a6a076c04fc3cb1c31000602485970b260aec11987f70ff61e743e08001016d01f6124808100fa045c6d0843d01f237b403085970b2a3efc093812d244e362c01280e701f6354409b80371c0e124c6a18e351baa10cc02480c31c8a34d4048809e822f10f407c8ded00c2015c2cb85950292361c02c80e30492362c08b9277241e489c01280e701f6354401b81371c0e124c6a18e351baa10cc02480c31a6a032c0488e98826f354401282490b26164409b8e3504d637cc6dd8dd5060a4b3415d80c31a6904de6a88025096a10f467b85950b2610cc09b889f1142211487b8413027e388c6dd85b91349045e03080591b1609240a480f91bda165c2c981c50386386469a80cb057a384c3e087fb109208cc6ea8263228e381c09b8e3481f301842cb8593087a03940dd8e07022e36840a48d870442496c12482671c6a37546dd80f91c5204dc44f88a10fee43dc11a813f0626354470c81c5244d03e60a4806119ee03e40f8c12b02bf355c71d41178376381c030815f25fa35440f88e290c0a) (ReplayFast.packedGroup 6 0x3f61d482e70dea3f3a07cc6f3092e471c46b875b0c26185c3ac40f388460ac4a3640e983f6151407840e78af6160c04c40d59ef2019a069d003204a0f4c7d340c9a0ee41cc214907e818f1b744dd40c38d863fea056c74b015902f61c882f881731d148e940af8e022e2a055c3892d35027e1ac91ea803f0b1c00f409d8e9e0e5204bc74d1fad02461408222800b1614002408f85624d8a03cc6ff0bad01ce3a1861a80cf33b400d8cd080cb006c56f405fa0c23cec255905680b33d2c181902a80971b1c36186cb08f21cca01bc6bb1345004e38082af0e690036006804b001a017c0098f6700ce3cdc09990512b6606340d18f7b1d66031c7778583087a025a006c0371dde017c82580131ece019c79b806500b2411425f800c80b300dc02c856300be412c033846b20a6159404e8fa080cb01cc02c403780be412c02c847120a603642b28fa100264af47b380671e6e03a40998037008e24643eb80730f5a56cc21e806480e7017c277904a80cb092405781550099016602f904b00ca411421580671e6e01640098f6701d203ca032c05f00ce5064ad9405980be412c0098f67097e411425a806700b256ca02fc09100263d9c0338f370266110c0328f7b00e607bc0d7805f1dde03249458d8328461f0425a87cb1a9a0d249be901e80e701947bd905100263d9c0338f3701d204cc7d081a31d66011425a81150fae1f0c03c80732072072477780c7251501e62928fa080e7110c0718157009a004c7b380671e6e04cc039801700d6350c51b800b1fca3f0c6ac809f1ddd01ce0098f6700ce3cdc80f8687011e099c061406580ca0634828406580e612d40098f6700ce3cdc0748133022a1f5c42587c30fa634947d08079088601940558eb3019a506c777847108de4d3c8228d1520a240f429784e702ea05ac38787cf076e40e2055c19720a1019622193a11fe20194759407980e612d40098f6700ce3cdc07481330ec6196c0cb8ff11d663bbc23b811480e701cc32d92ee80e701cc03c80e30ae501e622184ff26fa01e482a807d8ada037203cd01f1f42044c0338f3700263d9c023825d01aa10b409f4073a0a2065c7599053031a01cc8229419207a065c7598fa1019a110c0338f3700263d9c71f810726fa407c03c9055017a0f4ca98930308da002c145808e80f3407c0338f3700263d9c023843104ba0352039cfa1019a004c7b3844300ce3cdc0748133006e13049dd87d726fa407c06e8df10ada4152033c07d1f4201cc03c80671ef641440d48eb32096004c7b380ab097e04fa055c01321923d9a03cd05102a6041c7d080131ece064c7bd84b51da21f4c0d48d25279e3aca039cfa100263d9c82980730ac61594828904b0886064c0a984ff1ef612d46c18eef1fe2196c1b040739f4202ac0098f6700f2134c039407980f202e425a905300263d9c260904501a63e8409a80ab008e039c3f58e3f017a415412e901f1aaa4a22069c03b01a5039e05e90550862034ea0c903c817b0c3c0098f670e5e3b5418b40b980263d9c7d080ab1cb601ca03cc013257a412c7d080131ece04d405e8ed100e73dec033c19320a1012e0558fa08027012c0098fa100e6414c033856520a2412c0a6810680cf012c033904b029a505c03380912095019e0098fa1028613a4025807320a63c84ad98059208a10ac25c907b10ce211407c40599f0a1e5495c938725bd012e02580591e4256ca02cc05900263e84025904b028601cc8298565096a10ac2798867108a345420780d32079012e2679045099203f425a80131f4201cc08180e720a201e4055804b085a10a482a903d0e4616c43b0852f02d657a2025c14d00263e8402590550e5e088474e404b8886012c0a680131f42019c80f8d11002e3cdc005825b1c8a43bc8ea91190172076c777406784ba012c0098fa100ce0f4c4278ffd082a039492d85c91fc901e671f84c9029a004c7d084430216407c79084d1099e411403c872320aa0f4c7fe860501ca496c9c282671fca023c2e48a7880f305340098fa100f204b2085c7270662075a081c0371e423cda07ec01300e602442f640e780263e840a0813b203e344479b40ab81a203340648ffd1d66039c77740918af6414202ec56502c1004e009807301c602ac828805d0386067c048405d8156017205bc43d269902ae2c1905080df0b44037409d81c60246ad9918523fe50644634059a8324112009c0450026048429240138886361c04e80591ef6011426884cf096a052409381c3038a40e4009807d1e6d004e777809101c6110c82281050156002c15e80cb016e004c3e0842d0f9641542a0826b203e4ecc7e140aba08a09b423c925b00a64e1480f90551fca023c1898b70802700dc77780910492012c05c81e30f82004c738813d203e09c4136826320aa3b6c4f38fe4813b0114092852480e701cc0e3857700b901ce7d08113022e03f49f9904b013a042cb6781031ef640e4238814b0286136c77783cb1ffa09b40dd80e5044201cc81e9055007604ac70987c1015638547f28257065e4ce47e1412b858204ac7f2410b8216407c7d080fd0ac64fcc825809d0286045c08994b108e2136c1e981371ff903f607e813f88d64112096c3d3001503f69f980fc82570cbca3940fd822e3e84825814301fa051ca58921725fa4f2c0ee90391ef63bbc4ae82c11fca))))) (q (q (q (ReplayFast.packedGroup 6 0x1f3c1dd90311fee3e647ae80d101f6364c287805d206903ee1dd87cf0a02084417b823501fe4f447bb90cd1dd503d634b868d08a63512056c2330d2e1d2c34684530c8a1e2428087150e421cb425a88fb015a0844124824b08de35143e782f707763bac81880f501fe03ec7848f772c7a3d72125cf0f2302439c0bc4249802202d41bc90bc846b0bdc07a80ff035d08ce119848500d508ce3c88789002211fc3c9418387e212940c1409185de0242118c01115cd03ce07991712492046c132849480c7018c7964223802253ba110c6e1074a09e210fc01115962b3454c80fd150d049e19b8126843300445754217a1325a42106c01b177508162f7867c83ff19b403f41f584ce4b220f8c54d2529078e832906b0aca3e920eec14d1b0902e624786e3017100ce24485f30ba200cc2ec410b8de2042a0edc0a12bc100262f48fb3111a002205dc2f30175075e84c81d3aba201fa0e8c39f074a01fa0e7ce8b1d3d07165508abd1f9a29ea0dfd5d114c901a622584910dbe01a43a9815b11be23748a8885f08be0d7c25841bb893e00c20d4c529217d067e27a854529d1036e42b80da827b064409e419d84ea2b1a0c1c459006102560c18c07012a30240ce8be9033e302c3388785276a2a2a0cfca8b0306301c0cf848117f9067e04a8c09033a2fa477a8bf30306301c29a8657180a0d9c5ee40958352302c0c18c07090202545fe419d833e30240ce81a9012a302a0d4c2c71515067e0c18c070cae301437b859311260674295947b16de2fcc5ee8bcd0dce0b8488a419d97fa06745f98a8b0306301c0cf91331815067e0c18c0726a628cc604419d97fa255454541839516060c1638c0a8337081487541838022060c5e68b6f1812066ca1f418383062ff404a80111811060e0c188e90f3e2dbc96a90d91811060e54588190305066e46b90991516060c1d28b0883071994b409173227a14c460286f317d2349c5f9853517fa120c0ce4095812a2f340c18bf302ea1b7c85e8be90a6e1bcc27591c90acd060e29a8a8b03060e6430e4183812a3cd45e6409597ba1b7c545902f11ae42648c8856303062fcc04a90af0a6a12345f491a90ab6023c602418382d640bc46b9099217a2fa429b85ff161103a627a80e882f71a243498644825704ac29b929282bf5164026414b9e820c1c7e4414585ca019209fc6fd0f1256a2096cccf003633aa091c90b0811036eab68aa4812f1b5c12540639f823eec183901880b3018c1418097028a0e041768113076607140e4801103f6068c02c82a7028e3c9484281190f250166031811303f6016406d839324fd01660088113012e07140a283b300c604b4091828302f60e040cd82ed07b607ec29791450b7e00348cd8058825b044c0fd812d028a0f6c315412d812e044c0a283b302470a0c09186590231048e0fd879282270a0c0a283810d86018c36582ed01b6044c0aa90f3273614946e241138226528432e864706860e4c0a2930905060e0417a8063016200c400882ed241e1b0c36586d707b6025c1cc80db027e050427087370bce4d141f9840b24a207f43c5859b0246267c3b385cd11d21e7c9928ae2824704b448a8123133e19945f5860705d505062c59594827f14943634113850605141c082ed00c6051c0a0814505060e04176814700c61b0c36581130102055c0fe92c90e6e180c8234113850605141c082ed028e018c36186cb0dae036c100858b0e6e04fc13581830225051e0aa8a3682831b1c0a080c2828b06240314097812e018a0a0c26b0461025e0c4837e80c7018c0ba83da80c7018c0a0809709fa05140a3858b02d206d20a3c28300c6050404b84fd23264d7c1558a370295025e031814728ba050400282832bd6025c8c9935f055628dc3c9814b82d20e049c480c2828f025c29741458afe05b40b496528283025c03181410a5e149417841418a4a161c06e8ea304fd04de2c0879280c7001414195eb012e018c09b81410e7216343c9414185564d7c14195eb026e038c751939f02aa0dec1c0804d037e11f48f7413780c6001414195eb012e04dc997873902821c042708f210f2602640dc414180c604dc1418739000a57ac04b879300c604dc14195eb01320aac9af954f070205a40a281411dd905160318283026e553c1c080052abe0dea09bc005050657ac9af82ab0e9a4e7c1bd8381124204dc0a28939251206e20a2c58f0952000a09bc28326be0aac9cf83812bd6025c04c813680c7001414195eb012e487431c935f05561d3413584450c22018c0a28793263e108c0018147273e1c6409a8380828f1b1c09b8380828b0aac14195eb26be018c04c858f027e1b5c1c081690e9a4d7c155826b088a0a0caf586110dfe001403180990b1e1c7409f86d706f61cac31c910b233238841df834109aa0506a5881b8827f09ac3a685f680c711141358062827b064c001412382462aca002c6fd000904d628b852e800b18e43bd878b050657ac09a83b323de18e414182ab26be025caf58135000a1dec3c58283070204dc0dc8fab2a2504de0ba852e800b0ecc1ba82f5259202040028df52ca500163bd8005021a06da09ad5cb240904ce0a89512825b27b4575412b969614cc59f41238d9e14e455441178cb20aca08ac5070ea10096012802b0e1e048a089c227229e18240ff410b8bd219fa081c55b01e5) (ReplayFast.packedGroup 6 0x4e4023908d20f23c047c1800b086600ec06580ed04b64272090c43700a100e61ca8f73023604847d88039205604344c08f7303be0f04ae14039872a3ec484381431ee6049408d84b5146e502c872939b1fa63fbc005908d0072012406893e91ec6077ca0443959ee6048408d81c70e0204341ca86c10dd6137421a95c2872b1cd42a0873086ff1a3c6d6437b8e7e48a2008c011098504de0088136826b004409a40d580220352033c01100cd0b8e00882e286f30044a5240558022015205ac01101690c2e008830a86d300446e7409f8022027a1b3c011272d0d960088e6286c70044ada436180223b0a1afc0112c610d3e008950686970044a7d4345802253121a1c01119c90d060088e8c867300448f34337802238e219ac0110f250cce0088cd486630044521432f802233b2195c011181d0c9e0088bd2864b00445fc432380222fba190c01116910c760088b5e8633004457d431780222afa189c01116790c4600889f686130044533430780222a42180c01119bd0bfe0088cba85f3004461942f780222e1a17ac011138d0bbe00889c285d7004456542d1802230fa160c011192d0af60088cc8857700445e042b980223002159c01117690ab60088cda854f004467142a180222c3a149c011182d0a3e0088c4884ff004464f427980222a8a138c01115c509be0088b5084cb00445b34261802232ca12fc01118bd09760088cf284b3004465742578022304a12ac01119d109460088b62849f004467a424d8022316a125c01119a109260088ccc8483004467742358022291a119c0111789084e0088a7c842300445cf420b80222eaa104c01117790716008852e836f0044646418f80222cba0c1c011156105ce0088c7482df00445f140ff80222e5a07dc0111849033e0088c88817f004466140b180222b72056c011190902a60088bb880bf013c0b5805f254d0226373830880bf004402784a50946178402f8da9017e04da02fd5f9009d017606791fa809f1d2c0278d9305ba017405683850e56017c03d855301b600440448aa514fe2bac052ca2514d10226008853101122a8c536807f137e44d4b4c40898a6218f40088a5514ce379c373960d14ba241cb09407b85de575caf683210a320d8a02fc0110e96013c6c982dd00ba02b41c2805f0f9e025c03d88d7242a2a8c5758a910dea4aaa03dd09921be58cc552917d1501017e3c480fb009f0224027835500f6020c39087150e9603dc25180ad0e5a100c02f878b0f1225b40b0405f8f9e0eec02f4089809e0d5425180ad094a178438a874b0a2a03fc1db95d2809f128c02e80ad094a178439087150e9603dc24e8db10dae0e14396872b0162069428a8529033206b42878d9b01fe1e24ae987771af60044199839902c20d1c11a82e3076e4854187832911c2238c10987a10f46013c1eb83d9011202940688a1308de3d4c98f84271ce21eb43db87d70152434c2b28e8927b63a4207fc011122e04da058c0110946017405684a50bc21c8438a874b01ee127436b83850e5a0d1c058810102de0ca411e826f01fe036c0b98791133e0b8c36f81c50c964ab43d586be82e700440b087930cb2371c6e081a1237e57c20b7c74b1b621c541a28213077a0a943bb815f88a61912080ca372816084a058c4a3094a17840b78183064200c405881b1014a15e42fe40f585ea00c2056c39100b9025e008807f14d2295c52a90b114cd017604b80f50f1604040af805d02aa02b48df8301055502b60b5956e80bb0044080815f01ea1e2c05680b500ba1cb47ce80bf02c1057e2a980f4820303d42a980f500ba03ec00880f502020d5404b805d02be068c05f878b237e0aaa0afc0110a2e127407a810106a61c8438a874b01ee02b405a805d0e5a0d1c0d79273217236c411a8dcd086e4f22080c0f50f1601748cd40fb8f161d2c38a87212336154c19193e681eb004439087150e9603dc02e81370f26025c07a81b7036615e428f852106961b5c317864304260ab4131912a81eb004402e879308fa025c07a818900a20aaa07ac0110266017409b81b90022017409b80ad016a1d2c396818f01ea364c25184032d9903d6008805d0f261b5c29e4097802202b402e874b0e2a1c84395826901ea040404b8793026e05cc07d820b273e3f849fd836906420d54200857901ee057a07dc01101ea05ac02e8097026e1c543a58721015a02d46c98d770a3639ac07d83bd11a103ee3e783bb2065025e00887150e961c8407a8101015a02d402e872d0e560d1c07d85170a26364c7f093fb064a0cc404b93f71b9a05ac11a40fb8aa6004439680f502d61e2c05680b522f63e740b040f580ba1c5439080f501f60844104853f0aae06cc0aa832684231d2c07b420980221e4c2bc81b281f7004407a85210a3e060c10484a525121b5c05680b50e5a3ad482096cc81eb004407d805d026e08443bb8233048256ac07a4241802204dc3bb82330b0257a4252928922f606ba11aca5d157a2a5ca478a7084671d2c22982928423004402e813701ff1c54ae940fb802201742a9813681eb051c12081ae815b0fbc008805d026e05d41ed877906fd017602e816b0d1a1a5c229874b0c8a02b425284a30bc102b6953805d80221a5c346845300ba351405a405d8f221cb4056878922f6000c390871504661d2c4d086970d1a114c32286a101ea)) (q (ReplayFast.packedGroup 6 0x3206ec0b311ae42640898e8701b9044e05988d7213214d48d4969d1d0e2a3206ecac714462a1a063d0bd02ea028a059c0232429028e05180c711d1028e0b0802301ba02cc05187690f9e394c10f40a382c21da413a80a281bb215c0119173242a235c86f849d0a9a42f4047815b03da499c53c40c780465b8a059c0b300461ee456380bda2ea4852059c0230a6a0c7c9e188e91431028e3b480db267e2a641e08a5e813b50643878b24805338ac01481c481231c0c469405991c623c485d403190f6238c354402782b64672011c027016602741c683850062056c0b4802305060f4c04882e50f4a01645ca4091871a065404e9597006300c4048802383fa008a048c031032a0e34539809d00623ce41cc802701660e341728a6f00b3135c6178bb2806307f40598027066a065404e8031070a464c79a90eb0122028c0e680588147466c06e40918d861c04718926500964b5c3638077038a0bc2018c385013a464c0fe80b3004e0cd40ca838d1e6a43ac1cc82dd0d9600c432e8227138a024471882db21c21b1a048c385208e4d7a018c0310789009e04e8027010f196405e403180622ebc5c78b6d13762bd2018c0310d022dac57980c7174900c661788b317222da43278cdc804f0b5c0fe80b3013a0e1414182d9006205048798201004e0524089869d1312553c0c495bf022e0774776403185ae00c438f87130e5a0e1404e828305b205b40fe80b3032a1d341c6898902e20244a6a95bf0db204d40dc817b0b321324051808682f71cb48a285611f1e532c1bf4091890e0272018c1fd016606541c28031038a000a018c09d03fa0b5c013809102da0a0c3a689892b7e05c436186d705e64a0c5e482fb00620fb40bd4091870a027416b802705060b640b6874d0e0219641f1809108fe0134035811d1e9e0f62013c2830e9a009a1ecc51d2466252216bc09d05ae19cc233888885af0e1404e8195016607f41ec82d705060b641c683e103fa02cc0ca809d071a0e140e28f63176e2e8c17283d30c390f862cc81c5228a422a16bc2d72bf6037216cc2d90a950f6632c8df507b2044c38b929b235626243638739031256fc2fd86bd22d90f6632c82831b8e19cc38088890b7e121c242847518c249542b98d8112fd07f604e81fd1e5e17ac1d98531032a0e345398d0d14dd07f604e9587071a29ecb3788df111e192c1c68350816720f404e838507b205a48c981fb0b960e140da81b302da56fc05994d5021a1b2c040815103fa1e4416d92cf079e54021ecc38d14fe02741418195071a0e141e98a6f14e61b7c89693530ca645dc538955d14f20ba43198a7687a70e641d1935114d50f165d08143177612b45bb4195813a0e341e283d30ca602740ba90eb0d961b0c1e28195070a0fbc1ed8511071a1b7c89688df1d020f8412d85e71f662eec89c86030cc20ec41ec43e1813a0e141f7817507b6143cb3543c5878a1da404e83df82ea26221e4d66f17290f1604e838507de05d41ed85110a620ad41c691872302369c1e283c92d3a23a43cf912d171e13ac367419589d202741c2817507b60ad41c683c507a606542df83d8832b13a42988195176e409c89643d99786561c53d43d39732561c53743c5813a05d487582ed2da20e641c283db0a620e349298863078a0f24b4e88e90f3e44b45c8966f0cba29bc05e8b948793081c2df8b72878b193c36e92370d5e1bd4ac78b688713343407d4207980659ba01dc1c5007502761c4809d040e03ec3c3807e813b0e241c6809d078a0154240836300fe074433689bc83af075c46b43c587120e341638a6c8173164405c40f98a7203e21e0c3890cda0e4ca0188d70d4a1d521d8d367205d0e2e4e688e907164a3c8d890ba875714d429b82c0865b1e2c196439384ee0eac336876c863f459c3cf86a8847b4424b2c90fc83ff0ec4a7c41fd872243ac0bcc6c30d8e1cc484892f52736111c0fe831f036505de3c58546813b02745be40fb952a0f245c180fb07920e4c1e28c2681f703ec6eb83d30726309c1e483c1184605dc5e381ff0de61bc436781ed224617cc210823d02f2348a1e9c6df01f507fe07d8393184e07fc3b588e90f3e1d521e2c6cf0a6e0f121e4c393184e0f046118c1b079214d42408c1c8793306c07d8393184e32d430e41ff872607fc61343c18726309c07d83c10d9e25949a98c1b152a0f164aa8c1c878303ec36f8393184e192c0bb8bc707820ba40f68cb522ed0f0654a8c1d01f61b7c0bb8bc70726309c2ad8d1703da1bc41e28b83183505de1e08c1f0726309c07d8177078f45f403f43c18726309c07d8b790dc2375c1d1948b184601d410a929d1022205484c88dd07810f1629a8d0887831d4c3099120872f23a43cf966e872b1b7c8d64393858e2a5212dc73700be1cc20a1cbad04960e340a1839104b60de4006425b84b6092c0a18c770ca60e34370875311ba238c40a87a30556552c5fd42ab86924a741eb821505960e4a12dc14307323cd456641dd8dd6180c4a4414398825604125838d0dc2520a090c2df2a9103b6157803b210d015ea3182ab2bf61d442228056801f04e400740e18e9a05a40ee81e4807700ec0f7855b1ec500ee01d8fb10072043c07680e10ab6251a076c00b0a8200e40878d07205607349d1403b8072043c38084b50e721cc44bf8f4f0f2a3ec40e581c10242) (q (ReplayFast.packedGroup 6 0x34329813b0722317209dc02b16ca010c5e1412d92aa00ac09d812d028e053c4cf8c5d147e03a4658414f8056008c36f93531a0a485461888d70a9203cc435414780562f4460a83c1161904b60158023027604b460a9353242a2fb446b854901e642646229173181904b60158023027604b45b2921526a60e8c37a88d7167642642a480f31d7904b60b4813b03f60e840158023072243ac16e86cb028e267c0968bc302f2089c1a485cb09fa0d5c80c41478dea291209dc02b0dbe333c5fb83f718e5044641e802b00462ba40519215157a235c3799099037d032e065828502c1032e0658c47005633841e08b4e819700ac63e912d11ba032c0ff8bff02c20ddc1d98cb9176612440888d0c81970cd4065411186f614c43168cd8819700ac05cc023022500ae118802b073204ec18080cb04920a141278e57036d00ae118814702ce00ac09d81110172053c2ae9035055e419c0d580290c01051e0a3824d0276044405c824f066a0e7c835855b0461059e0a3824d070e0aea015c0b90276053c0b394110055059e118814f02760c0408880b90ab640d40cc818b055e37020a7c147049a0e741284147828e08c2047c559011d051e09d81472b0e0cd20a3c0b922b2095c09d83010196092456c824f07461dcc15d413b8222032c124813b0f16061c1278251248623a48b38e27036d04ee05c80e904610446065813b049e08c41af8531017213d408891591a2e22c40c3824d04821234378917311d24a6415d41118172032c124813b049e08c41af853104ae1bd415d82df01e609042c98a230d6a23aa065c0cb046100ae19a802a81972e0c05cc0b90276093a05cc23104b202e412b9159049a379c15d40b9817208c40659587049d032e12882590196092429c83ad036d032e05c8231072215c205cc2590276093c12681470602053c47688eb1136219429b86fb061e0cc411a84c502fa02e4088840b04aa46d41288241045e358c472840d1186032c785414f849e0c0429b91c30499051e0db813b04b208c41278147049a0ea437d89552b9e09220a3c53912aa092209dc285046104e63b4802302e10396119820b22c603fa06bc4f50a8603c202ec25300b9033606b92e281330f2c1e1920280a30b1452f402f851e0e7c153402b82723e941e79023005604cc028402b806a3e941e7902304da392c1c2802f00560a1c05a809901064bd49858703019a13dc07240cda0ca41a421e81930fb502661c28287016a061401a8fa5079e408c04c80170199039639381a6819b15242f64099870a0a1c14080351f4a0f3c811826d1c960d8c04c81e301ca01342338cc524c9026601a8fa5079e005c81140519e8200d41c280cd024e0c0c133829b0452408c04c8051028e1c0c2dd4099870a00d404c80cd024e0a640dc8387016a03ec0e28385006a02640668127053206e47a083032046099c01180b5070e0b4417e815b1c8e05dc2b7805529ce0fe443a82f906ca1ad4b088f1102ce1bbc2be40cd819a065c83440cd813202d47a083851d7204e47d281b90276033496187e7084a071209cc18d20d1026601a83850132408c1e78fa50096481204cc385006a05d40b483591e82008c9028283293608f47b580991f92049c1c7814e813343940ac81550d960a640fa81b906b602649eb4035834607341c291191f4a055401a8ea3092900d601a81cd070a44648bd8fa4806b002c0d18eb9039a0e1488c8fa5008a41940fc803520d607040e181bd1ed63df425e81391822474469b41c1857e3bca01aceb9006a01148328155001607040e581c71efa136c77986991ed6264409c82cd048e01742138d4283470e1488c8fa5034641a20e6c35d204506ee1a0814300ce124400d820d0dbe302c5ad928719cd055eac380c480271c0c01b833b0026306203dc6eb00cd015e36b807a808b162402280e324fe1cb4157844301c6055c0268269002e015a0cac36900fe0e9412f4187849e0e94128401180220e1c07d417b8ac607120b8c0c70431052e0518ab4827b008c006412782960032077c1870279031e063834b01de223c11883090cce58ac0c140ef81de20f40b040ef903e05c429880ef03fe05ec09382eb031305d40cd4127868a0c1c29880c70a660c5c0c4808f04e21be41fe8212811f158c047842322e20ac425084df1f56049a0c4c22b22e2088a0bdc6fd0a624f9a077c82f01de09e20b8c17104f2221443b856709d60c5caea82eb1c4e060a0b8c82f01df0c249f1821281bb1bec3d840c7827e0bac66983170902031c13c816104260c249f1883110f241b40c140c784261b9c09f82eb09221d0c338909306120c1c94382710ba219642328d44817b0edc0bb40a3814602f40d480230ed2031c0778a870dbe599ca458a99018a2b22063c0dd017a031c3788023242a235c84c8a232ba2295a06ec0a3017a008c24092490bce485446f8e81111e195469e8adb1f662aba063c0bd151a1dfc53c40bd8146008c17480bd242a235c84c80dd074a0f0406381ec81bb02f406e41418b8206ea05ec0230de2335c05e81d7242902f601180bd073253e206ec0a305d2298a063ce55014645cc89f848115c1028e3b480a3018e02cc46b909901ba05040a482751caa5a920a4d69914bd05060b080a301ba0bb429a933f0732495206ec161018e028c011876901ba045e19a81138722) (ReplayFast.packedGroup 6 0x2240b8819f0352379c18b41098d9a09c2058c279006a578c044c03502e20bac044814702c202c413c82ed07220a0c9028a0d070102c6044814702c20bac0b8839f1cae060a044c18301120bac01a80b104f20bb4875815b0612539c43c88ef10ee223c326803502e20e94a6f93310bce492472a40b1861205c41ac81830c9a0bac22583650d3d022617580890896060a044c31705d605c43ac866d061100d61838089016200d418b848f0212084a01ac089016200d4183821302121244aea82ea821305c437a87411a8223a40b883a30dea4cc41844089811200d432e82830e9a031c0b6810903e902261838089030605c437a83a3227e23c43d182130692088c0eb83dc8447193437a83a3227e23b4447866507a21a0a044c171060e1bd41d1913f11d6205401a821305be0d2433282230cba426c16594a1042a0222111c391006b00d40eb8307006a0d940b886652136084a01ac30704f20b9c0b886f5006a4aac1844035860e09e417380c7077605c41d1822305960f34142803521ea064c40e816111d6221c8b98537050f09c40e18316844709e4183817107461bd4184866d2bca23b488b912f0456088a142c22b03ae088e0db8222825b02a407f911320e225da066c67b0259007e33d801e800b19ec00240918cf60332000c0910001055e0ab800083bb077400042758cf60f22133c8d3000109661558000806700cc000423f847e000212bc67b25c103c633d80f0826f19ec09b4115822a000209fc13f0001035606a800081cf19ec0734087810e000212ac67b05c5094633d8378800f001c000401d803a0002062c0c50001093e67f8000849b1a2c00042499b8e0002123c67b24a1090e33d8e30848319ec8cd4225844a000211ec50d000108e66d48000846b231c00042318cf64e82114c67b23fd089e253800082330464000421fac2e000203ac07500010866217800083ff174400041fd87d200020fac3e30001075e33d834a839b0a2400041cb9e5e00020e3c67b24c9070e743800083833b1c00041bf8bd600020dec34d000106de2f98000834f122400041a38c0600020cfc67b0669066e2fd8000832f1e2400041938f2200020c6c69b0001062e34b800083131a3400041878ce600020c2c67100010606337800082f7196400041798c1e00020bbc60d000105d6350800082cf1214000414f88fe00020a3c481000104f65ad801b169504ee59a9353168104e60f790ce825f3cd41d983af018a3cd4096c39102d200040978665000a0ebc1cc812d066a003409e82a104de4dd487588ed11de063c36b888f0f4258ac1e89359064214d42b5412d82d200040978665075e0e6415a812d05420c64190937505be0d24474904922ce43ac087818f0dae067c8d98312825b008c325866502722bb45828b010dc2135c67d91770a6204b45814139a9164dd437088e915e21e7c8b7412f800a0ebc1cc800104ca2c44011816915fa1b8492f918d072223740f7813d102a0cd42c09639024104b60798b0a803f007c09680a3061104b60028a68803f00145348005003e023e534853914b9007e52f8a5d0a6e591c0b04005ab0e04bc41e801f025a00141658769000205c40b08a5b14be04e401590e314ba023c9b540f585e603d2002c005003f05d41c8855307b50016096813b0ed200041c8801f02e2296c52f966f027a237c3bc915106d6001209dc3b3025f0e4400fc01f2b0e04e200fc01f02ee07fc8cd401f83fe000400f82c70dfa4f9c2ac812f062a4b6c143920522ba553a096c001059e04b4ac380010cce04e4871412d8ed2561c0b8410b8c92042a065c387019503062aa80c08223008c3e840d78902035a074c48101d10376332917311da223c88b82c30c321a0a065c3a3243d013e17380dc8057008c79f4001809e00ac0008a650166235c86f8cbc815739bc9f186b10471013e000802b009e0a140558ccf07822d1a055c0cb050a000401586df00461d5446b90df00564f0c4a6404f850a00ac36f80230eaa000451e802b01961b7c011875511ae437c84c85630ed20e7c1e080ab22e614dc9918d27167500060158023009e056c0888001030204b4550802b0196485447087a10336153c8698abc825b0a140884001822200041428aa080030444ac38000822f123c9b440018222013c0ad802b0dbe2b2490a849111ba235c0ff839100024c2453d8a8f00561cfc936936915c24e0c55e41118056032c2b186df066a1d5400688d7213204441c880cb187a317429a812c822300ac36f875511ae42640c0812d0196158c08b404f8056032c2b186df0222060402783350eaa003446b9099072204b603f969918b9013e1428111030200ac5508a65242a235c84c969915d2013c2a78188809f00ac90a88d70dbe1cfc55e848f03fe05d45478a7b26d20d246cb804f1b110446088812d027600ac06585630dbe1d5446b9191247a0a1419a86b301da003209dc02b0222090c557412d82f6032a088cc3d168e00ac36f875511ae42645648111199e45f43514111850a2b22065c0cb022220f4096813b028e255401580230dbe1d4c46b909902ce45640a78c3107262cea0b3c02b00461d4c46b915905d207443d581ed07262d720a7d3530de61ae20a3c0cb0276044441e812d0056194c3098619004648548ac88d718460e7c3b6413b907a267c0158023191e)))) (q (q (ReplayFast.packedGroup 6 0x1c8439587410ed2067c09b848300d603dc004403f8e5a137c20c80510e56492402f839900ae0194241815d00d61b7c04a839722e62fd401f955d2c11019601b805080af01441cc89af02ba00da004c3430012019402b8f4880130254195800902dd01969ba86f51c15015e10485e9015101460cb814f02ce014403583b880a30a0c390872d0e2a06240c5805102ce053c0cb81931abe191422a845101ea1b6402b8155000207941b881350005015e228845501ea01ac0cb8721009a04042de806d070604641df837103424a8a028d28309be01c436a4037833e00d61648000803f157c2a48002802705a4000c01300ae000400f808f152d007e028803507bd000602b8035006e007c000814702c2008c560921509d6237442f968707ea070456f92091565015e02880350002004c0518aa500ae578c5494057806a00040518a690046007c90a88e30f46237440a8a7f00262a9401b83a104b1014601a8037003e00040a381610026008c05988dd10be20540328aa514fe050c02b874d038201d41fa82152d0e4a745608a930e020bb402840658002007c0a381610166235c84c8035006e028c881969914ba42bc0a44057806a01940a14035803e051c0b08013032e072c0fe853101122a7402b8001004620a447087a1003e061400995a5006902260008023003e065c089401f803e024c00282510002008c00683910125007e0008023003e02241d280970dc233f437980c6812f02241d28a548113007c1038000803f034400f8089012e1bcc53840898002192c01186e125aa4ab446f86f3111e022204bc6650002192c0118395003f024c1d2801e812700040098a6d25aa237c447864b2aa2004c03f408f811e235c84c80130de6074a047c0b300010226aa88a5c80af004c0008389153100d68698a9680630fd40e040138062015c01a80010046004c4cf83c101f22972018c057006200d404480010046050c1cf8013156a1b7c37992ad028d015e01880b080a3093c03282250cf100c60448001006201440cb8034806300c42ac8035011e14c43c5816114ba16d40004031806a023c52a80350002008c02b8093006246ec1be88d723221c249f383991105024e3c5816100021c2401193e70732023c47a88f914aa1b8417089cd06fa467441d88b711be235c281809322a2437c85481970c3e02f2047c001058a065a01ac08f00ae0224052877d0732000438480db006a29545388097028e05840158a6e806b022404780570e12000401180a50efa0e6406d873f0dc20b840758a5d092e00d4b5d88dd11ae44c48c8811f1fd2296a01ac0010046051c01a816081d7289400040db800229cc52f94970c9e192c5628185044d0296816808f8002022405880a5028e1994a0186f30296029400080b10046051c1cf88250782023c068c0a3000102c602b80890162029653f82e10002008c05240b182c20004011839f278629cc37082e107161c14378819c814b0df446b90df132d02260008089014a4b5446b90df27c602c45348993018f028c52e40b180ae1c240448001014a4b5446b90df27c6237440a830d11c61e8c46f888f22a2192c17086e1004623e405891a12152056c30f8625065a058404980bd94b6192cb1583b108b6117c169806e81630e64ae940a5811202940588399037d02c6000802306fa235c86f90a904e608e2052c08905c20004370835901b602944c9802707822972052c0a5000102260008023011204fc53f8a6f0ca622b452a4097858a0002044c0010046313446f888f0c960d4202bc001004600dc02b839b05ce02243aa82b708c6467446e88d702b6205404b8501065a058452a80a78046437c8d7827b04fa187c30c95fd116e20ec40d82e707361cfc1a490cf0126048494e830d07ae0344075825302c61f7c3f187e10fe2203c10e82d5022e081495b87ad00920c6a04bc08906b2025c05e8160812f00040118057006e0adc04b8a5480df10c4037409780ae000401b839b2bfa20ec173919d00461d5446b90df235e186431280970ac6237440a88df22a20adc867812103de029caa18a5a814f04140ad80a7038a06c204bc00100461d5446e881511be45445398349219e04841eb80d101d64ad422f8aa88113015c000803700460d6415b8096804f009c85e4057800229ac02b8a931326028c542405794d6000402b92d511ae437c9f18a5680af0d640cb8f96806f1b7c00040358002297452d8f3f14bd004e00080a3133d00060588359018e0ef4058821305c206a41c2808902e200041a3805f002600dc184863d267a015c29882cb062e087c8a5401380020d1c058835904a90006109817101620e7c0d480350002004c02b8317055e060c38190230e6a3f2418281f71e423d0202bc21302e2379c0584013816206a4109838502e2004c6f38317061223dc20386f10a6247dc1384013806e02c40d48213070a05c465683170de6004a01bc0b10352084c0b88385033609c4378801391ee0c22000c213035202243a580350e060004885833d006e004c19d86d72592060c09481790da100060d48291054a084c044874b006a1c0c0638109030600040ee82af0252092402b833e82131bac0b880b1073e06a4044874b006a1c0c6fc801302121cca0d4c21301620d641b2800d02e2060c0c981610612101c47b85370de20a1a0c1c0c70162) (q (ReplayFast.packedGroup 6 0x1c4050855b0046192c3ad88d721be0d646fd8e6f11c61e8c58880590c7e04e40474025a7860b246a5802300e200a43258051024a02842ad80591e9e51b40128043027a50640a040518046192c3ad88d721be464446e93c30592067c038802900b2010c0288b3f02562d844528625215204f404c926f052e002a02cc2c515f9014639f86e105c2010cb648b3e8053019401182c900e2067c02895f9034a06b40d58065033e05ac22980612db203042aa91c5020e0a0401486c10dae1b2402c88170e621cd403688a3001101661e58f1680a3008c005828d053e438c3a5866102bd013e02881b4800b00142b1819f017101060208261007e003c275848f0002471436086c904b6179c0d1890f065d0106130800f049641b443d91bb04be08cc9f18264807f00d401f856304ca067c02040398ac600e4087946d0ab6091c7b1403f806a00fc3338264807f00d401f82a7000200d412f809f0526003c032824b08961d14326826504ee0b3c8b5825d00b2098424b8633065e16443719525009d00fe01a82a7000200fc02cc99f01d100fe01a82a700ca092c130849704ca097c0078369059e00fc2c885930d4e1ab4197825d0e1a08cc65088070bf244bc960822b00b6178a01fc27700ca092c3268de9105e4f8c119400f800200fc00782c7055100fe008800f00b2000401f956680b30044007805917ca000401fc03f012d0166008800f0166238c3d1802317320d2400083d7007e03ec008800f16620b3c043403f801e00441ac910f166228945cc4011858e0002007c0010ed2004401f83af001e031201fcf350021003e0008011001e009e1d2812e801f009c0008531001e1b7c0088059007e0e440bf40598a62003c36f80110a6a14e436795f7104e45645ed80f317bd00fe008800f0046522c8ac8bd8804f081c00740118002009c00880fb001e1da40fd803f0d9e04942a286df028e51a4332864b22fe11bc1cc879902b6008cb4296a2807f009c03280fb001e4d4c1e08b26804f03ec1cf802701f6003c011805923765a6c3ab88e8804f14c401386cf002200fc29a800100f2345c5c18c7080f3003c66b80fa807f03ec00783c11651009e07d800f0de6009c29c853718de00048e2848d0dbe18541708b8e804f003c9a986f30ede23a43cf80fb07162e3405a9214802303ec007802721620044b5e88e90f3e09d2008c0fb001e009c8588079171e1bd400881c303fe1b3c2058537238623ac432817c802303ec0078027216200fc5c683a9172645cc47490b7047209cc008912480f303ec0078027216200fc0328b8c807f03ec007802707521bd401f8a44804f00fc07d8b69001e009c5ed81470c961fd45804027801e264c367839f0dc24f0c0138bd8801f03fc0c7800f00f205bc1d186f5266223ac40e83fd1a3a08ac049400f801e01e43b4819f014601c404880fb031e56fc16786c30d96002c121804b00fa1cca051c07902de19941c280ff21360b3c0c740798ed2003c03c819f031e01061678041001501e60008079012f456407d407980f21b3c6f380fe80f301e437881c3019d01e68ac80fb002203fc47b818e801f01e4367806502e614e400780fb0de6063c71288e9216e4f8c07f400f812e003c0b74079831e03fc0a3809702de0004092854522b203ec008948f11ee0d1c37884f528d2033c9418f4f00f1025e04b86cf0002151407980cf028e063c1d1822f059e037204bc1470cca03fc187834905be0e8c37987690e82455482488e9021e000403281fb02e6125c6a08549015a197404b8e3703ca1d341418d5e812f056c0b4836d01f5024e0db80ce81230d64008408f8c7e0ee40f14089a13227d41e34085825a082a038c19f001901b613591bc80cb255400040578a8a03ca024cee7057e3ab201fc0fb05c2462a007c28329860002004c009007e0064022800f0b0645ec0368fb6801f000400c81c9007e038c022800900920c3c194825700163dcc8438fef001e3c02024c019007e4bd40fd8fb680330004004803f0032039c2c78017001611f4241806b1f36012471b82cf019901262c787270e36075406b8f9b01c20ee200cc009007e015c02480011ec600640f2846f01223ec47b98f131f06586400540198012015c024803f00023e6c0ea801901be019405781332b85019600181912b8650647604019944e08a400c80ef2b8501260008057001200fc032835300da289c06c8049217101b62228fb5238a0712032c241007d015e2218009007e49a4118800103ca014600080491e020afc75f404982d6071201fc167029e01ac01f40478092011c7aa403f8002021c01bc001058e0ee2004c0090e9a1d241dc801386aa0d4c24a819f029e059c035400980a200241aa8353092a00da004c051007e00140cf8013001100fe02880370f160ee2004c47d090601ac3c5858d001238dc1dd4009872211f4241805101ce16340048d4302a206ca004c03f00a20d3c23e848300d61e2c2c680090e560e6496f80011c6e033402b878b08fa120c035834f00ca0d1ca4682cf02222eea032c05706ce097411985a90525015e1678084807f014401b80510e2a1c84395858d01ce11f4241806b01ee25bc201812321ce0dd41b781b280131cb439584df001250648a740098e5a137c20c94e9091a01443959249073210d401f8009133e0192004c7150e5a) (ReplayFast.packedGroup 6 0x4f205bc011037502ce00881428163004410640ad80220512054c01101a9019e00880668037004400d405580220152052c0110189028e0088e36813f004404f40038022000a050c0112029026e0088dfa8133004487c40978022562a049c011140102460088a2e811f00441974089802230d2043c011167d02160088ba080ff00441dd407d80222fc203cc011175901de008829280e30044132406f80220982036c01104bd018e008825c80c30044125405b802208ca02cc0111711014e0088c52809f0044653404980222d6a023c011177501160088ce680870714845403987fe003a019c49d238a000200bc017005b001400380008043061c0b3814f0432045200bc011005a0d64adc8017000a00cc01c8011054e0ab4137827706b256e48b988e9216e008201cc005038500ce0198038807f0704092809c807300445a98a25176d00ce1e080390cd200ca01cc3c128061bc4019c1c3169900b60088017000a00bc62595b9051e008c90a88d70386085a00bc017005a00bc6158c3726a60a3a016c017005a00cc1e0813a806709fc1b0826f0de61904159402d86b20d8a00bc011054e00bc6258bb716a656e45124015800a000400a80078aaa05ac0034015800200d40028017005e071400a844309fe47040a98033038201d4938950d28320a8c01689ff03b2026c11a4033806a005422191c1038a003c01780172b2200440ca806701a60ffc1998e57017d00560028033053200d414e801100ea07149758017002a05d40319145010900ce01a8001005e001400881950886071401c959121c24bac00b84ff238204c40a9814d03724a8414b806700860ee436d870302ca06e414682971a9605ec0198175034e030c0fa915b040600fa021d0571f8e0c2a019c17b083e05d4019403f848a0c3c49d81d92222012401f821b039e0c1415f8ec4807f3f4478f8ed71f0e3a7c1d584c68073070403a843f00a60a5c1784035800a051a013c0270001005e3968035000a069c393871b02b201143978443020e005c27f800b0ac607341a9826304d2423483c8fb11342280c0238f1b08623c34a7040358e3600140ac843f09fe099cac8402f800a021c0004005800a0002014c45306e5008615990a9051d001601a8021005200141538065028612441a0823300ce1b9c01f823322b204bc3198293250e0972010c029000a00bc01c82b3001e01941058fff0042084201cc02f005200d4002803905660bdc1088065073e082c29c80e4807300bc00282f7000a00bc01c839f0ab6010c079800f04121934378810b0cfe02a42f3865d21a21c0427a80b6808700a400282b3005f00a401a8005008645640278065016a0a3c01780711f9a076c13f404f8086456433280390052001402782d105fe379c170838703f60b042a2870f024a13d4190928307aa20e48c1404f8922010c8ac86e7005200d4002804f051e00bc1b18de705c2188c13f86f1024a040c156404f8086456401c8035000a003c326844b1ffe01640ca804e80b30be41c3934304ee0c4a027c5490cca03cc027873d22e5013e0f6831d070e1a7a021c0430052001415c8065064a013c0078fff00420c8a027c2b900ca0c9424886e7066e0c9c19c8de7070e0c8c31185450de203cc19540438cca00e48aa83a30692426c47887a307ba088c0074039859e00a401a800500860da4132826f063201943738de705c20e1c19083130922156c31186f50de20a8468b831c805300140148359007200fa025ce57001d00f61d58313080e084201cc03d00520e7c01a8563033e001400781c51cae436c1608039088602849348fb70462013a01ec029000a05ac85e800f21b60c4c2e18210805300d42b1819f00860b3c00592f7038e00a40b491592b7e0e440b68243021a1b0c36586c7009601dc0d74029806a010c167800504be0654014805705a2114c01e405789220ed2014c449007a00a4168403d82d63c3c86d82f88053185c33385350e7a490a010cd4b02d243ac38084f50175001636f82c9004600840388029000a050c32596bb11be235c88b909922aa009c89f8d3f22ee0e44379853100a200948b88d1704562c1401e86d2804b4e344d48b32804300a4164800502861b7c01380230c9600848bb802522b2015c028cb45115a07b2013c02703a1009601196bb11be223c332864b235a1bccaa88b328043008cb5d88d7213245542a49029160a4cc401086f301e62f9a010c0230c96522c8bb8bf4800b0014aac812e800b0014010854903f6008c32585cb004a03c400784e900d1009616482508043199401190e3001e0014167844b0046192c3ad88d72322074484c913f0d5e142c0ad91730112135c298866519f60b240108b03127a2ce411d82d30046192c3ad88df22a2377c44784952c525a84a2b813100dd00860fd879900ae13d423793551459001616480230c96067c0388021004a1d6c46f888f00860014167944d0016179c14b805103a24ef2028c01b1c92314a012c02105920094021c12f00fd009601180710c960e445bf8c4b2b721b84986822122ee2f2c298938f1a2e07b2010c2c90046192c1ac80212b7200942ad8043115a582a021caf516a61b848589177160e345c5a64025858a2cd49a98b5280430d6416480230c964f0c3ad88d721be00946fd8e6f00862c4402c8021167d010e01182c9033e))) (q (ReplayFast.packedGroup 6 0x1bc402b86e7247a315c03940018002001c5c1800d001e001400180172786001c0e18cd7174d003e0028003002e00349e1839f0002001c1c589cd216214c44749173038600a401f8bf4801b00140058017000601445be8007038607b40078003004e47c2005c0011706001a004c0b5070e082a003c007001e000c00b802322de235c84c80090a6e009c8ca4009800e000c00b8051000e00b4007802322de235c84c865300060024017802480135a645994007801e00b40018017000e0b040138e56800f000c01680170756071400784eb0002001c00a9083004e481c83081f303b2077c0f08f7f1eda433477d40078006005c0138d308007002c00480110046005c90a88d721be237442f86df000e1c0c001800d2d0e00042f2803900aa011a006c0070012002c042800d2bc60222006c0110046485446b90df0019000e002800300be00440118017242a235c86f88dd10be1b7c0e086eb03ba0fd42749687095e02142468d49011200369f18086801700140048003000e0c3c059802f0016006c006801303b900360088023002e485446b90df11ba219442f86df009e014c0498049015649e2005c005001202cc04b80110046005c90a88dd10be1b7c27484af001e0fd41ff802b0382013a004c001000a002c01980b3000e004436f8023242a237442f84910036235c86f800d03820fd425784e90ab60022006d15900a64f8c05c400b800a00cc0038001024a01e40e0855b0139001e0008005000e004401180170dbe485446e885f001a01f4b4383f50382002c04a400d800a0044011921511c61e8c46e88150dbe001c0068169025e0e8400c82590109006600283a10022008c00b921511ba217c36f848f2d0e1bec1fa81c100320b748754019800a2074008873f23be292c0508047106a06da006c0050022008c00b921511ba205442f88d70dbe1cfc04d800d147e123cb43805919320fd40e08052801b001486f80110046005c0428089253a0e6c231919d27c6085405380750036013a005d0ad001d001e0088023006602cc000855b001213a400281c300221b7c90a849111ba217c25783f50382006c04a804506f602c2001c001000a001c0028017001600bc001801d0e06061c1138005030e069c011800d004e05ec9de801903fe06f423287b4803b000c00b800b00a200140058023030e000c0178f9f242a235c84c9173003a07fc37f9419044e003c0e2907907fe30e407e8094803b28ac5fa40038006002c011800d055e02cc030800e800700140018020801700c40168011002e0004005801d0756010a00ec4e90076005a005c005001e00040d3803109d200b40088017030e156c00584670e72007c0a7823f04da059c11e801d00d601040338d310f6a0a2c01b81270415007e002817a801700140bb817902ce013409881a70ada119c126847108d6000420d81a30ab600c4274802d002e071404f95a1003e25cc14882951fa63c04064800b1d7e022c02e4031800200b4008801700c600f403491591a2e019429a803080d300f4031802d002e001400880650a6a082c192802f05a20e1c0658021001a07bc08d80ed0332028a032c005211213e4010403d80c6019402d802d0022005c1d58211058241ac01e93d5064500f600883af0079018e032805b005a004400b85310ab60b040338015046e018c8324067800a00440ab803d807a0be2032c00f005a005c008805b1a62082c0178de705a1018e0ec81e103be3e040f48efc80b7009c008405580a64f8c0244051804e4ef2018c2bd04160b44378838711ee0c8200cc029003245cc93d861911d22e949ef8c388053008c65f864f00a100663788669004646b493d8c9a80130014001803303861c04004801909c2137c20c80290432013499780af06a6070405b401980120064014c1f90001006600280090e02053c9a681c1000600cc0e18201024a02da004c017006607147b1800503861c0400b8011217e02cc0a7818d02ea003c9a68e970ca60704058801b264a3434a828de109220114048802311be2374056837b00d2454404a84f10aca13bcaa1812500263bb47c3808d00b9000e00b8003001257cc229854d03e25b64aea8029023a083c03f8055206a3e642b290308013003c00280030e02005c0e2805b003214c47b1818d0002046ca36870b08de1cdc00481ea803302cc6868010800702040418017001e0064001841b0061000e00c81c5001e000c1c280b300c30014030801128ae0fd40e0844b0ca6342cabd809280c300448a888df22dd006600280810106000420d91c50aaa05ac36086c904b60634a258a090032079a02dc0830102106c0004031802202cc04c8d0c80230014018805b03020044410405b800a00440318071014a016c0088077069201b402a83a6806300bc008805b00da010402a8067006200cc0374031802201dc04785910df6123c1168070802300c4af1803100ca005c030801500210186019803181520014030803100de01ec248835900b6019c02a86e705c2070403a81a307ea08540008125001e02bc2988fe71f9621d4274881511e630ea054c00122b201b2018c4b5002a00140188017032602a2018c0310dce016a018c00500c214cc275800f22263f2c018808e813f13ac1884079816201e2020c337013e01b2008c011008101ee008807a8027004400940b98022) (q (ReplayFast.packedGroup 1 0xc0e1800f0416002415e85c70641003e001804b002d003600280170002002c1688003001a000402d400d8a6a0bdc17a82ef000e2e0443c81c303da) (ReplayFast.packedGroup 0 0x35005e000c006839f000a00340058001000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37452 : (runProg 6 (evenMask 217) (s37452,get4 s37452 0) p37452).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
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
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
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
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4055 := (m.poolC true [14, 22] [2] 0 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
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
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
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
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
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
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5935 := (m.poolC false [43] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5975 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z5999 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 33] [60] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 51] [60] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [48] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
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
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6539 := (m.poolC false [29, 33] [60] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6611 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h42 h46 h64 h78 h86 h87 h90 h96 h102 h103 h104 h106 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u22 := (R u86 Z1076 86)
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s37452 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3506,(R Z7659 u64 64),(R u1 Z4 1)⟩,⟨(R Z809 u96 96),Z4628,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1741,Z5492,Z1741,Z1741⟩,⟨(R u124 Z2701 124),(R Z6490 u64 64),(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨(R u68 Z171 68),Z3758,(R (R Z7829 u46 46) u64 64),(R u68 Z171 68)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R Z4952 u15 15),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R u104 (R u103 Z2064 103) 104),(R Z5692 u102 102),(R u104 (R u103 Z2064 103) 104),(R u104 (R u103 Z2064 103) 104)⟩,⟨(R Z2882 u40 40),(R Z6712 u64 64),(R Z2882 u40 40),(R Z2882 u40 40)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4064 u15 15),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1299,(R (R Z5210 u87 87) u102 102),Z1299,Z1299⟩,⟨Z2295,Z5966,Z2295,Z2295⟩,⟨(R u124 (R u121 Z3028 121) 124),(R (R Z7033 u46 46) u64 64),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨Z644,(R Z4312 u90 90),Z644,Z644⟩,⟨Z1498,(R Z5334 u90 90),Z1498,Z1498⟩,⟨(R u104 Z2494 104),(R Z6232 u64 64),(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨Z3263,(R Z7391 u64 64),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3579,(R Z7701 u46 46),(R u65 Z26 65)⟩,⟨(R Z890 u22 22),Z4672,(R Z890 u22 22),(R Z890 u22 22)⟩,⟨Z1805,(R Z5527 u102 102),Z1805,Z1805⟩,⟨(R u53 Z2731 53),Z6539,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z218 65),Z3794,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u86 Z1118 86),(R Z4975 u15 15),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨(R u121 Z2125 121),Z5802,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u104 Z2905 104),Z6804,(R u104 Z2905 104),(R u104 Z2905 104)⟩⟩,⟨⟨Z532,(R Z4114 u15 15),Z532,Z532⟩,⟨Z1367,(R Z5233 u87 87),Z1367,Z1367⟩,⟨Z2345,Z6022,Z2345,Z2345⟩,⟨(R u124 Z3091 124),Z7093,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u78 Z692 78),Z4366,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u32 Z1558 32),(R Z5389 u90 90),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2560,Z6309,Z2560,Z2560⟩,⟨Z3337,(R Z7452 u64 64),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3620,(R Z7750 u46 46),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z966 u87 87),Z4708,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u68 Z1860 68),Z5565,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2750 117),Z6570,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u103 Z322 103),Z3832,(R u103 Z322 103),(R u103 Z322 103)⟩,⟨Z1146,(R Z5028 u15 15),Z1146,Z1146⟩,⟨Z2207,Z5824,Z2207,Z2207⟩,⟨(R u121 Z2933 121),Z6887,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4221 u87 87),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1391,(R Z5285 u87 87),Z1391,Z1391⟩,⟨Z2431,Z6094,Z2431,Z2431⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7144 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z735,Z4408,Z735,Z735⟩,⟨(R u32 Z1607 32),(R Z5413 u90 90),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2611,Z6370,Z2611,Z2611⟩,⟨Z3385,(R Z7527 u46 46),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3712,(R Z7787 u46 46),(R u4 Z155 4)⟩,⟨(R u68 Z1002 68),(R (R Z4930 u15 15) u87 87),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z1949 u46 46),(R Z5672 u102 102),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2806,Z6642,Z2806,Z2806⟩⟩,⟨⟨(R u68 Z377 68),Z3878,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u57 Z1242 57),(R Z5047 u15 15),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2238,Z5849,Z2238,Z2238⟩,⟨(R u57 Z2953 57),Z6972,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R Z4258 u90 90),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1464,(R Z5306 u87 87),Z1464,Z1464⟩,⟨Z2450,Z6162,Z2450,Z2450⟩,⟨Z3206,Z7252,Z3206,Z3206⟩⟩,⟨⟨Z751,(R Z4510 u102 102),Z751,Z751⟩,⟨Z1659,(R Z5450 u102 102),Z1659,Z1659⟩,⟨Z2662,Z6430,Z2662,Z2662⟩,⟨Z3446,Z7588,Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3539,(R Z7678 u46 46),(R u1 Z12 1)⟩,⟨(R u65 Z840 65),Z4642,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1764 u102 102) u106 106),Z5497,(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨(R u124 Z2706 124),Z6494,(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨Z175,Z3763,(R Z7847 u64 64),Z175⟩,⟨(R u117 Z1069 117),(R Z4959 u15 15),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u104 Z2076 104),(R Z5700 u102 102),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z2890,Z6743,Z2890,Z2890⟩⟩,⟨⟨(R u42 Z456 42),(R (R Z4076 u15 15) u102 102),(R u42 Z456 42),(R u42 Z456 42)⟩,⟨Z1310,(R Z5216 u87 87),Z1310,Z1310⟩,⟨(R Z2319 u46 46),Z5978,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u121 Z3038 121),Z7044,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u78 Z680 78),Z4334,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u32 Z1504 32),(R Z5339 u90 90),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u104 Z2498 104),Z6249,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨(R u124 Z3295 124),(R Z7410 u64 64),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3589,(R Z7727 u46 46),(R u65 Z30 65)⟩,⟨(R Z914 u90 90),Z4686,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u4 Z1822 4),Z5551,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2737 117),Z6549,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R (R Z249 u14 14) u22 22),Z3800,(R (R Z249 u14 14) u22 22),(R (R Z249 u14 14) u22 22)⟩,⟨(R u86 Z1122 86),(R (R Z4994 u15 15) u102 102),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R u42 Z2145 42),Z5807,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u57 Z2917 57),(R Z6828 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z541,(R (R Z4190 u87 87) u90 90),Z541,Z541⟩,⟨Z1372,(R (R Z5251 u87 87) u102 102),Z1372,Z1372⟩,⟨(R u78 Z2378 78),Z6034,(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨(R u124 Z3095 124),(R Z7117 u64 64),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u78 Z696 78),(R Z4374 u102 102),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1566,(R Z5393 u90 90),Z1566,Z1566⟩,⟨Z2579,Z6330,Z2579,Z2579⟩,⟨Z3352,(R Z7467 u64 64),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3645,Z7760,(R u4 (R u1 Z91 1) 4)⟩,⟨Z970,Z4716,Z970,Z970⟩,⟨Z1871,Z5570,Z1871,Z1871⟩,⟨(R u53 Z2754 53),(R Z6598 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z339 4),Z3839,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1155,(R Z5032 u15 15),Z1155,Z1155⟩,⟨Z2219,Z5830,Z2219,Z2219⟩,⟨(R u121 Z2937 121),(R Z6900 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4234 u87 87),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u32 Z1395 32),(R Z5290 u87 87),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u103 Z2436 103),Z6114,(R u103 Z2436 103),(R u103 Z2436 103)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7168 u46 46),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z739,Z4416,Z739,Z739⟩,⟨(R u32 Z1612 32),Z5423,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2623,Z6390,Z2623,Z2623⟩,⟨Z3413,(R Z7538 u64 64),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3727,(R (R Z7793 u46 46) u64 64),(R u68 Z159 68)⟩,⟨(R u68 Z1010 68),(R (R Z4936 u15 15) u87 87),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u104 (R u103 Z2007 103) 104),(R Z5676 u102 102),(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,⟨(R u53 Z2817 53),(R Z6674 u46 46),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u1 Z389 1),Z3882,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1250 57),(R Z5053 u15 15),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2242,Z5858,Z2242,Z2242⟩,⟨(R u124 (R u121 Z2973 121) 124),(R Z6991 u64 64),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R u78 Z628 78),(R Z4284 u90 90),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1471,(R (R Z5315 u90 90) u102 102),Z1471,Z1471⟩,⟨(R (R Z2477 u46 46) u64 64),Z6170,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3211,(R Z7261 u46 46),Z3211,Z3211⟩⟩,⟨⟨Z755,Z4592,Z755,Z755⟩,⟨(R u65 Z1692 65),Z5475,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2667,(R Z6448 u64 64),Z2667,Z2667⟩,⟨Z3471,(R Z7604 u64 64),Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3563,(R Z7686 u64 64),(R u1 Z16 1)⟩,⟨(R u65 Z854 65),Z4650,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1788 u39 39),Z5502,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2715,(R Z6518 u46 46),Z2715,Z2715⟩⟩,⟨⟨(R u1 Z186 1),Z3780,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u86 Z1107 86),(R Z4964 u15 15),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨(R u57 (R u42 Z2089 42) 57),(R Z5707 u102 102),(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨(R u104 Z2895 104),Z6759,(R u104 Z2895 104),(R u104 Z2895 104)⟩⟩,⟨⟨Z503,(R Z4092 u15 15),Z503,Z503⟩,⟨Z1344,(R Z5221 u87 87),Z1344,Z1344⟩,⟨Z2323,Z5990,Z2323,Z2323⟩,⟨(R u124 Z3083 124),Z7077,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u78 Z684 78),Z4346,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u86 (R u78 Z1534 78) 86),(R (R Z5357 u90 90) u102 102),(R u86 (R u78 Z1534 78) 86),(R u86 (R u78 Z1534 78) 86)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6266,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨(R u124 Z3307 124),(R Z7433 u64 64),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3595,Z7736,(R u65 Z34 65)⟩,⟨Z938,Z4692,Z938,Z938⟩,⟨(R u4 Z1834 4),Z5555,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2741 117),(R Z6556 u46 46),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u86 (R u78 Z262 78) 86),Z3806,(R u86 (R u78 Z262 78) 86),(R u86 (R u78 Z262 78) 86)⟩,⟨(R u86 Z1126 86),(R (R Z5000 u15 15) u102 102),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨(R (R u42 Z2159 42) u46 46),Z5813,(R (R u42 Z2159 42) u46 46),(R (R u42 Z2159 42) u46 46)⟩,⟨(R u57 Z2922 57),Z6840,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z546,(R Z4195 u87 87),Z546,Z546⟩,⟨Z1377,(R (R Z5257 u87 87) u102 102),Z1377,Z1377⟩,⟨Z2401,Z6054,Z2401,Z2401⟩,⟨(R u124 Z3099 124),Z7132,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u78 Z700 78),Z4388,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1592,(R Z5398 u90 90),Z1592,Z1592⟩,⟨Z2598,(R Z6346 u64 64),Z2598,Z2598⟩,⟨Z3359,(R (R Z7485 u46 46) u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3671,(R (R Z7765 u46 46) u64 64),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z980 4),Z4731,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 (R u103 Z1909 103) 117),Z5575,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u53 Z2759 53),Z6611,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z351 4),Z3861,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u32 Z1200 32),(R Z5037 u15 15),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2225,Z5837,Z2225,Z2225⟩,⟨(R u121 Z2941 121),(R Z6942 u46 46),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4246 u87 87),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1418 u60 60),(R Z5296 u87 87),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2440,Z6129,Z2440,Z2440⟩,⟨(R (R Z3179 u46 46) u64 64),Z7217,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z743,Z4420,Z743,Z743⟩,⟨(R u32 Z1620 32),Z5427,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2639,Z6402,Z2639,Z2639⟩,⟨Z3422,(R Z7561 u46 46),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3733,Z7809,(R u68 Z163 68)⟩,⟨(R u68 Z1016 68),(R (R Z4943 u15 15) u90 90),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u104 (R u103 Z2012 103) 104),(R Z5682 u102 102),(R u104 (R u103 Z2012 103) 104),(R u104 (R u103 Z2012 103) 104)⟩,⟨(R u117 Z2834 117),(R Z6688 u64 64),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u65 Z415 65),Z3886,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1277 121),(R (R (R Z5196 u87 87) u90 90) u102 102),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u42 Z2255 42),Z5865,(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨(R u57 Z3010 57),(R Z7005 u46 46),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u78 Z633 78),(R Z4292 u90 90),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1476,(R Z5322 u90 90),Z1476,Z1476⟩,⟨(R u104 Z2485 104),Z6193,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨(R Z3235 u64 64),(R Z7287 u46 46),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u32 Z777 32),Z4606,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u65 Z1703 65),Z5480,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2690 u60 60),Z6457,(R Z2690 u60 60),(R Z2690 u60 60)⟩,⟨Z3491,(R Z7639 u46 46),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3572,(R Z7693 u46 46),(R u65 Z21 65)⟩,⟨Z879,Z4658,Z879,Z879⟩,⟨(R u103 Z1796 103),(R Z5523 u102 102),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u53 Z2725 53),Z6533,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z206 65),Z3787,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u86 Z1114 86),(R Z4971 u15 15),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R u57 Z2100 57),Z5795,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u104 Z2901 104),Z6791,(R u104 Z2901 104),(R u104 Z2901 104)⟩⟩,⟨⟨Z522,(R Z4102 u15 15),Z522,Z522⟩,⟨Z1358,(R Z5228 u87 87),Z1358,Z1358⟩,⟨Z2330,Z6002,Z2330,Z2330⟩,⟨(R u124 Z3087 124),Z7082,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u78 Z688 78),Z4356,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨Z1553,(R (R Z5362 u90 90) u102 102),Z1553,Z1553⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6294,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3321,Z7444,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3614,(R Z7740 u64 64),(R u4 (R u1 Z38 1) 4)⟩,⟨Z947,Z4702,Z947,Z947⟩,⟨(R u68 Z1853 68),Z5560,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2745 117),Z6564,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R (R Z303 u15 15) u39 39),Z3828,(R (R Z303 u15 15) u39 39),(R (R Z303 u15 15) u39 39)⟩,⟨Z1134,(R Z5023 u15 15),Z1134,Z1134⟩,⟨Z2194,Z5819,Z2194,Z2194⟩,⟨(R u57 Z2929 57),(R Z6855 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4206 u87 87) u102 102),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1387,(R Z5280 u87 87),Z1387,Z1387⟩,⟨Z2413,Z6074,Z2413,Z2413⟩,⟨(R u124 Z3103 124),Z7137,(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨(R u78 Z704 78),Z4400,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R (R Z1601 u87 87) u96 96),(R Z5406 u90 90),(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨Z2606,Z6358,Z2606,Z2606⟩,⟨Z3376,(R Z7511 u64 64),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3677,Z7773,(R u4 Z149 4)⟩,⟨(R u4 Z987 4),(R (R Z4923 u15 15) u87 87),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1917 117),Z5580,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 (R u86 Z2783 86) 117),(R Z6626 u64 64),(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩⟩,⟨⟨(R u104 (R u68 Z367 68) 104),Z3874,(R u104 (R u68 Z367 68) 104),(R u104 (R u68 Z367 68) 104)⟩,⟨(R u86 Z1224 86),(R Z5042 u15 15),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨Z2234,Z5843,Z2234,Z2234⟩,⟨(R u121 Z2945 121),(R Z6958 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4251 u87 87),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1447,(R Z5301 u87 87),Z1447,Z1447⟩,⟨(R u103 Z2444 103),Z6139,(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨(R Z3183 u46 46),(R Z7237 u64 64),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨Z747,(R Z4500 u102 102),Z747,Z747⟩,⟨(R (R u32 Z1629 32) u64 64),(R Z5446 u102 102),(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨Z2658,Z6412,Z2658,Z2658⟩,⟨Z3430,(R Z7574 u46 46),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3739,(R (R Z7814 u46 46) u64 64),(R u68 Z167 68)⟩,⟨(R u53 Z1039 53),(R (R Z4947 u15 15) u90 90),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u103 Z2021 103),(R Z5687 u102 102),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u117 (R u103 Z2846 103) 117),(R (R Z6698 u46 46) u64 64),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4055 u15 15) u87 87),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1289,(R (R Z5204 u87 87) u90 90),Z1289,Z1289⟩,⟨(R u124 Z2278 124),Z5935,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u57 Z3014 57),(R Z7021 u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z638,(R Z4300 u90 90),Z638,Z638⟩,⟨Z1490,(R (R Z5328 u90 90) u102 102),Z1490,Z1490⟩,⟨Z2490,Z6214,Z2490,Z2490⟩,⟨Z3247,(R Z7358 u46 46),Z3247,Z3247⟩⟩,⟨⟨(R u78 Z786 78),Z4616,(R u78 Z786 78),(R u78 Z786 78)⟩,⟨(R u42 Z1720 42),Z5486,(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨(R u124 Z2694 124),Z6474,(R u124 Z2694 124),(R u124 Z2694 124)⟩,⟨Z3500,(R Z7648 u46 46),Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3524,(R Z7663 u46 46),(R u1 Z5 1)⟩,⟨Z811,Z4629,Z811,Z811⟩,⟨(R (R Z1760 u102 102) u106 106),Z5493,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u124 Z2703 124),(R Z6491 u64 64),(R u124 Z2703 124),(R u124 Z2703 124)⟩⟩,⟨⟨(R u68 Z172 68),Z3759,(R Z7843 u46 46),(R u68 Z172 68)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R (R Z4954 u15 15) u102 102),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R u104 (R u103 Z2065 103) 104),(R Z5694 u102 102),(R u104 (R u103 Z2065 103) 104),(R u104 (R u103 Z2065 103) 104)⟩,⟨(R (R Z2883 u40 40) u64 64),(R Z6730 u64 64),(R (R Z2883 u40 40) u64 64),(R (R Z2883 u40 40) u64 64)⟩⟩,⟨⟨Z436,(R Z4066 u15 15),Z436,Z436⟩,⟨Z1300,(R Z5213 u87 87),Z1300,Z1300⟩,⟨Z2310,Z5970,Z2310,Z2310⟩,⟨(R u124 (R u121 Z3029 121) 124),(R Z7035 u64 64),(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩,⟨⟨Z645,Z4316,Z645,Z645⟩,⟨Z1499,(R Z5335 u90 90),Z1499,Z1499⟩,⟨(R u104 Z2495 104),Z6234,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u124 Z3291 124),(R (R Z7394 u46 46) u64 64),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3581,(R Z7704 u64 64),(R u65 Z27 65)⟩,⟨(R u86 Z891 86),Z4673,(R u86 Z891 86),(R u86 Z891 86)⟩,⟨(R u103 Z1808 103),(R Z5528 u102 102),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u53 Z2732 53),Z6541,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z219 65),Z3795,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u86 Z1119 86),(R Z4977 u15 15),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R u121 Z2126 121),Z5803,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2907,(R Z6805 u64 64),Z2907,Z2907⟩⟩,⟨⟨Z535,(R Z4116 u15 15),Z535,Z535⟩,⟨Z1368,(R Z5234 u87 87),Z1368,Z1368⟩,⟨Z2346,(R Z6026 u64 64),Z2346,Z2346⟩,⟨(R u124 Z3092 124),(R Z7094 u64 64),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u78 Z693 78),Z4367,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u32 Z1560 32),(R Z5390 u90 90),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2572,Z6310,Z2572,Z2572⟩,⟨Z3339,(R Z7457 u46 46),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3627,Z7751,(R u68 (R u65 Z65 65) 68)⟩,⟨Z967,Z4713,Z967,Z967⟩,⟨(R u104 (R u68 Z1862 68) 104),Z5566,(R u104 (R u68 Z1862 68) 104),(R u104 (R u68 Z1862 68) 104)⟩,⟨(R u117 Z2751 117),Z6582,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z328 u87 87),Z3833,(R Z328 u87 87),(R Z328 u87 87)⟩,⟨Z1151,(R Z5029 u15 15),Z1151,Z1151⟩,⟨Z2210,Z5826,Z2210,Z2210⟩,⟨(R u121 Z2934 121),Z6893,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4224 u87 87),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1392,(R Z5286 u87 87),Z1392,Z1392⟩,⟨(R u103 Z2432 103),(R Z6098 u64 64),(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7148 u46 46),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z736,Z4413,Z736,Z736⟩,⟨(R u32 Z1608 32),(R Z5414 u90 90),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2613,Z6374,Z2613,Z2613⟩,⟨Z3386,(R Z7530 u64 64),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3713,Z7788,(R u4 Z156 4)⟩,⟨(R u68 Z1004 68),(R (R Z4932 u15 15) u87 87),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R (R Z1950 u40 40) u46 46),(R Z5673 u102 102),(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,⟨(R u53 Z2807 53),Z6646,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u104 (R u68 Z378 68) 104),Z3879,(R u104 (R u68 Z378 68) 104),(R u104 (R u68 Z378 68) 104)⟩,⟨(R u57 Z1244 57),(R Z5049 u15 15),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2239,Z5852,Z2239,Z2239⟩,⟨(R u57 (R u42 Z2954 42) 57),(R Z6978 u46 46),(R u57 (R u42 Z2954 42) 57),(R u57 (R u42 Z2954 42) 57)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z4260 u90 90),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1468,(R Z5308 u87 87),Z1468,Z1468⟩,⟨Z2454,Z6163,Z2454,Z2454⟩,⟨Z3207,(R Z7253 u46 46),Z3207,Z3207⟩⟩,⟨⟨Z752,(R Z4511 u102 102),Z752,Z752⟩,⟨(R u1 Z1663 1),(R Z5452 u102 102),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2663,Z6438,Z2663,Z2663⟩,⟨Z3447,(R Z7593 u46 46),Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3540,(R Z7681 u64 64),(R u1 Z13 1)⟩,⟨(R u65 Z845 65),Z4644,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1765,Z5498,Z1765,Z1765⟩,⟨(R u124 Z2707 124),Z6498,(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨(R u1 Z176 1),Z3775,(R (R Z7850 u46 46) u64 64),(R u1 Z176 1)⟩,⟨(R u86 Z1103 86),(R Z4960 u15 15),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R u104 (R Z2082 u102 102) 104),(R Z5701 u102 102),(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,⟨(R u104 Z2891 104),(R Z6744 u46 46),(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4086 u15 15),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1311,(R Z5217 u87 87),Z1311,Z1311⟩,⟨(R Z2320 u46 46),Z5982,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u121 Z3039 121),Z7048,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u78 Z681 78),Z4338,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1507,(R (R Z5354 u90 90) u102 102),Z1507,Z1507⟩,⟨Z2499,Z6253,Z2499,Z2499⟩,⟨(R u124 Z3296 124),(R Z7419 u46 46),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3591,(R (R Z7729 u46 46) u64 64),(R u65 Z31 65)⟩,⟨Z917,Z4688,Z917,Z917⟩,⟨(R u4 Z1827 4),Z5552,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2738 117),Z6550,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R Z250 u14 14),Z3801,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u86 Z1123 86),(R (R Z4995 u15 15) u102 102),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨(R u42 Z2151 42),Z5809,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u57 Z2918 57),Z6831,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z543,(R (R Z4192 u87 87) u90 90),Z543,Z543⟩,⟨Z1373,(R (R Z5253 u87 87) u102 102),Z1373,Z1373⟩,⟨(R u78 Z2384 78),Z6042,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R u124 Z3096 124),Z7123,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u78 Z697 78),(R Z4375 u102 102),(R u78 Z697 78),(R u78 Z697 78)⟩,⟨Z1568,(R Z5395 u90 90),Z1568,Z1568⟩,⟨Z2581,(R Z6334 u46 46),Z2581,Z2581⟩,⟨Z3353,(R Z7479 u46 46),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3647,(R Z7762 u64 64),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z973 4),Z4718,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u53 Z1879 53),Z5571,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2755 53),(R Z6600 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u4 Z340 4),Z3840,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1182,(R Z5034 u15 15),Z1182,Z1182⟩,⟨Z2220,Z5831,Z2220,Z2220⟩,⟨(R u121 Z2938 121),(R Z6916 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4238 u87 87),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1396,(R Z5291 u87 87),Z1396,Z1396⟩,⟨Z2437,Z6118,Z2437,Z2437⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z7169 u46 46) u64 64),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z740,Z4417,Z740,Z740⟩,⟨(R u32 Z1614 32),Z5424,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2632,Z6394,Z2632,Z2632⟩,⟨Z3415,Z7544,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3729,(R Z7795 u64 64),(R u68 Z160 68)⟩,⟨(R u68 Z1012 68),(R (R Z4937 u15 15) u90 90),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u104 (R u103 Z2008 103) 104),(R Z5678 u102 102),(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,⟨(R u53 Z2819 53),Z6678,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u1 Z392 1),Z3883,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1251 57),(R Z5056 u15 15),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u42 Z2243 42),Z5859,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u124 (R u121 Z2974 121) 124),Z6992,(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R u78 Z629 78),(R Z4288 u90 90),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1472,(R Z5319 u90 90),Z1472,Z1472⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),Z6174,(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,⟨(R Z3232 u64 64),(R Z7264 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z756,Z4596,Z756,Z756⟩,⟨(R u65 Z1694 65),Z5476,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2669,Z6450,Z2669,Z2669⟩,⟨Z3472,(R Z7611 u64 64),Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3564,(R Z7687 u64 64),(R u1 Z17 1)⟩,⟨Z859,Z4652,Z859,Z859⟩,⟨Z1789,Z5504,Z1789,Z1789⟩,⟨(R u53 Z2721 53),Z6526,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u1 Z192 1),Z3782,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨(R u86 Z1108 86),(R Z4965 u15 15),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u57 (R u42 Z2091 42) 57),Z5790,(R u57 (R u42 Z2091 42) 57),(R u57 (R u42 Z2091 42) 57)⟩,⟨Z2896,Z6771,Z2896,Z2896⟩⟩,⟨⟨(R Z514 u15 15),(R Z4096 u15 15),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1346,(R (R Z5223 u87 87) u102 102),Z1346,Z1346⟩,⟨Z2325,Z5994,Z2325,Z2325⟩,⟨(R u124 Z3084 124),(R Z7078 u46 46),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R u78 Z685 78),Z4350,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u86 Z1535 86),(R (R Z5358 u90 90) u102 102),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6278 u46 46),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨(R Z3314 u96 96),(R Z7440 u46 46),(R Z3314 u96 96),(R Z3314 u96 96)⟩⟩⟩,⟨⟨⟨Z35,Z3596,(R Z7737 u46 46),Z35⟩,⟨Z940,Z4693,Z940,Z940⟩,⟨(R u4 Z1838 4),Z5557,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2742 117),Z6557,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u86 (R u78 Z268 78) 86),Z3823,(R u86 (R u78 Z268 78) 86),(R u86 (R u78 Z268 78) 86)⟩,⟨(R u86 Z1127 86),(R (R Z5001 u15 15) u102 102),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨(R (R u42 Z2161 42) u46 46),Z5816,(R (R u42 Z2161 42) u46 46),(R (R u42 Z2161 42) u46 46)⟩,⟨(R u57 Z2926 57),(R Z6847 u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4196 u87 87),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1378,(R Z5277 u87 87),Z1378,Z1378⟩,⟨Z2402,Z6058,Z2402,Z2402⟩,⟨(R u124 Z3100 124),(R Z7133 u46 46),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R u78 Z701 78),Z4392,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨Z1595,(R Z5399 u90 90),Z1595,Z1595⟩,⟨Z2599,(R Z6348 u64 64),Z2599,Z2599⟩,⟨Z3372,Z7492,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3672,(R Z7767 u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z982 4),Z4732,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 (R u103 Z1911 103) 117),Z5576,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u53 Z2761 53),(R Z6614 u46 46),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3866,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u32 Z1202 32),(R Z5038 u15 15),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2228,Z5838,Z2228,Z2228⟩,⟨(R u121 Z2942 121),(R Z6945 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4248 u87 87),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u124 Z1429 124),(R Z5297 u87 87),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R u103 Z2441 103),Z6130,(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨(R Z3180 u64 64),Z7220,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z744,(R Z4480 u102 102),Z744,Z744⟩,⟨(R u32 Z1623 32),Z5429,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2646,Z6406,Z2646,Z2646⟩,⟨Z3424,(R (R Z7563 u46 46) u64 64),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3735,(R Z7811 u64 64),(R u68 Z164 68)⟩,⟨Z1023,(R (R Z4944 u15 15) u90 90),Z1023,Z1023⟩,⟨(R u104 (R u103 Z2013 103) 104),(R Z5683 u102 102),(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,⟨(R u117 (R u103 Z2835 103) 117),(R Z6690 u46 46),(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R u65 Z418 65),Z3967,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1279 121),(R (R Z5200 u87 87) u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2267 u60 60),Z5868,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u57 Z3011 57),(R Z7008 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u78 Z634 78),(R Z4293 u90 90),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1479,(R Z5323 u90 90),Z1479,Z1479⟩,⟨Z2487,Z6194,Z2487,Z2487⟩,⟨Z3237,(R (R Z7289 u46 46) u64 64),Z3237,Z3237⟩⟩,⟨⟨(R u32 Z778 32),Z4608,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z1706,Z5482,Z1706,Z1706⟩,⟨(R Z2691 u60 60),Z6462,(R Z2691 u60 60),(R Z2691 u60 60)⟩,⟨Z3493,Z7640,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3574,Z7694,(R u65 Z22 65)⟩,⟨(R Z885 u22 22),Z4660,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u103 Z1797 103),(R Z5524 u102 102),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u53 Z2726 53),Z6534,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z212 65),Z3789,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u86 Z1115 86),(R Z4972 u15 15),(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨(R u57 Z2102 57),Z5796,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u104 Z2902 104),Z6793,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨Z526,(R Z4104 u15 15),Z526,Z526⟩,⟨Z1362,(R Z5229 u87 87),Z1362,Z1362⟩,⟨Z2334,Z6010,Z2334,Z2334⟩,⟨(R u124 Z3088 124),Z7087,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u78 Z689 78),Z4362,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u32 Z1554 32),(R Z5382 u90 90),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6298,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3323,Z7445,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3615,(R Z7744 u46 46),(R u4 (R u1 Z39 1) 4)⟩,⟨Z952,Z4704,Z952,Z952⟩,⟨(R u68 Z1854 68),Z5561,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2747 117),(R Z6565 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R (R Z306 u15 15) u39 39),Z3829,(R (R Z306 u15 15) u39 39),(R (R Z306 u15 15) u39 39)⟩,⟨Z1135,(R Z5024 u15 15),Z1135,Z1135⟩,⟨Z2195,Z5821,Z2195,Z2195⟩,⟨(R u121 Z2930 121),(R Z6859 u46 46),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4218 u87 87),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1388,(R Z5281 u87 87),Z1388,Z1388⟩,⟨(R (R Z2426 u15 15) u39 39),Z6082,(R (R Z2426 u15 15) u39 39),(R (R Z2426 u15 15) u39 39)⟩,⟨(R u124 Z3104 124),(R Z7141 u46 46),(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨Z732,Z4402,Z732,Z732⟩,⟨(R Z1602 u96 96),(R Z5407 u90 90),(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨Z2607,Z6361,Z2607,Z2607⟩,⟨Z3378,(R Z7518 u46 46),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3679,Z7774,(R u4 Z152 4)⟩,⟨(R u4 Z989 4),(R (R (R Z4925 u15 15) u87 87) u102 102),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R (R Z1945 u40 40) u46 46),Z5582,(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨(R u117 Z2784 117),(R Z6628 u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u68 Z371 68),Z3875,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R (R Z1233 u87 87) u96 96),(R Z5043 u15 15),(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨Z2235,Z5845,Z2235,Z2235⟩,⟨Z2946,Z6961,Z2946,Z2946⟩⟩,⟨⟨Z599,(R Z4252 u87 87),Z599,Z599⟩,⟨Z1450,(R Z5302 u87 87),Z1450,Z1450⟩,⟨(R u103 Z2445 103),Z6142,(R u103 Z2445 103),(R u103 Z2445 103)⟩,⟨(R (R Z3184 u46 46) u64 64),Z7238,(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩,⟨⟨Z748,(R Z4506 u102 102),Z748,Z748⟩,⟨(R (R u32 Z1630 32) u64 64),(R Z5447 u102 102),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2659,Z6414,Z2659,Z2659⟩,⟨Z3441,(R Z7577 u64 64),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3741,(R Z7816 u64 64),(R u68 Z168 68)⟩,⟨(R u53 Z1041 53),(R (R Z4948 u15 15) u90 90),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u103 Z2029 103),(R Z5688 u102 102),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2859,(R (R Z6700 u46 46) u64 64),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4056 u15 15) u87 87),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1291,(R (R Z5206 u87 87) u90 90),Z1291,Z1291⟩,⟨(R u124 Z2285 124),Z5954,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u57 Z3015 57),(R Z7027 u46 46),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z639,(R Z4306 u90 90),Z639,Z639⟩,⟨Z1495,(R Z5331 u90 90),Z1495,Z1495⟩,⟨(R u104 Z2491 104),(R Z6218 u46 46),(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3258,(R Z7361 u64 64),Z3258,Z3258⟩⟩,⟨⟨(R u78 Z788 78),Z4620,(R u78 Z788 78),(R u78 Z788 78)⟩,⟨(R u42 Z1723 42),Z5487,(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R u124 Z2697 124),(R Z6478 u46 46),(R u124 Z2697 124),(R u124 Z2697 124)⟩,⟨Z3501,Z7649,Z3501,Z3501⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3536,(R Z7666 u64 64),(R u1 Z7 1)⟩,⟨(R u1 Z814 1),Z4632,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1762 u106 106),Z5494,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2704,(R Z6492 u64 64),Z2704,Z2704⟩⟩,⟨⟨(R u68 Z173 68),Z3761,(R Z7844 u46 46),(R u68 Z173 68)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R Z4957 u15 15),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R u104 (R u103 Z2066 103) 104),(R Z5696 u102 102),(R u104 (R u103 Z2066 103) 104),(R u104 (R u103 Z2066 103) 104)⟩,⟨(R (R Z2884 u40 40) u64 64),Z6734,(R (R Z2884 u40 40) u64 64),(R (R Z2884 u40 40) u64 64)⟩⟩,⟨⟨Z440,(R Z4068 u15 15),Z440,Z440⟩,⟨Z1302,(R Z5214 u87 87),Z1302,Z1302⟩,⟨(R Z2316 u46 46),Z5974,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u121 Z3036 121),(R Z7036 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z651,(R Z4322 u102 102),Z651,Z651⟩,⟨Z1500,(R Z5336 u90 90),Z1500,Z1500⟩,⟨Z2496,Z6238,Z2496,Z2496⟩,⟨Z3292,Z7403,Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3585,(R Z7708 u46 46),(R u65 Z28 65)⟩,⟨(R u86 Z897 86),Z4674,(R u86 Z897 86),(R u86 Z897 86)⟩,⟨Z1815,(R Z5530 u102 102),Z1815,Z1815⟩,⟨(R u53 Z2735 53),Z6542,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z225,Z3797,Z225,Z225⟩,⟨(R u86 Z1120 86),(R Z4978 u15 15),(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨(R u121 Z2128 121),Z5805,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2914 57),Z6818,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z538,(R Z4118 u15 15),Z538,Z538⟩,⟨Z1369,(R (R Z5249 u87 87) u102 102),Z1369,Z1369⟩,⟨Z2347,(R Z6028 u64 64),Z2347,Z2347⟩,⟨(R u124 Z3093 124),(R Z7106 u64 64),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u78 Z694 78),Z4368,(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R u32 Z1562 32),(R Z5391 u90 90),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2573,Z6318,Z2573,Z2573⟩,⟨Z3341,(R Z7460 u64 64),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3642,(R Z7753 u64 64),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z968 u87 87),Z4714,(R Z968 u87 87),(R Z968 u87 87)⟩,⟨(R u104 (R u68 Z1863 68) 104),Z5567,(R u104 (R u68 Z1863 68) 104),(R u104 (R u68 Z1863 68) 104)⟩,⟨(R u117 Z2752 117),Z6590,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z334,Z3835,Z334,Z334⟩,⟨Z1152,(R Z5030 u15 15),Z1152,Z1152⟩,⟨Z2212,Z5827,Z2212,Z2212⟩,⟨(R u121 Z2935 121),(R Z6897 u46 46),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4228 u87 87),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1393,(R Z5287 u87 87),Z1393,Z1393⟩,⟨Z2434,(R Z6100 u64 64),Z2434,Z2434⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7150,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z737,Z4414,Z737,Z737⟩,⟨(R u32 Z1609 32),(R Z5417 u90 90),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2618,Z6382,Z2618,Z2618⟩,⟨Z3390,Z7531,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3719,(R Z7790 u64 64),(R u4 Z157 4)⟩,⟨(R u68 Z1006 68),(R (R Z4933 u15 15) u87 87),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u104 (R u103 Z2004 103) 104),(R Z5674 u102 102),(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,⟨(R u53 Z2808 53),(R Z6650 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u104 (R u68 Z379 68) 104),Z3880,(R u104 (R u68 Z379 68) 104),(R u104 (R u68 Z379 68) 104)⟩,⟨(R u57 Z1245 57),(R Z5050 u15 15),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2240,Z5855,Z2240,Z2240⟩,⟨(R u57 Z2955 57),(R Z6981 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u78 Z626 78),(R (R Z4266 u90 90) u102 102),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1469,(R Z5309 u87 87),Z1469,Z1469⟩,⟨Z2461,(R Z6166 u64 64),Z2461,Z2461⟩,⟨Z3208,Z7254,Z3208,Z3208⟩⟩,⟨⟨Z753,(R Z4512 u102 102),Z753,Z753⟩,⟨Z1680,(R Z5453 u102 102),Z1680,Z1680⟩,⟨Z2665,Z6442,Z2665,Z2665⟩,⟨Z3469,(R Z7596 u64 64),Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3546,(R Z7682 u46 46),(R u1 Z14 1)⟩,⟨(R u65 Z849 65),Z4646,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1773,Z5499,Z1773,Z1773⟩,⟨(R u124 Z2709 124),Z6502,(R u124 Z2709 124),(R u124 Z2709 124)⟩⟩,⟨⟨(R u1 Z180 1),Z3776,(R (R Z7851 u46 46) u64 64),(R u1 Z180 1)⟩,⟨(R u86 Z1104 86),(R Z4961 u15 15),(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨Z2083,(R Z5703 u102 102),Z2083,Z2083⟩,⟨(R u104 Z2893 104),Z6746,(R u104 Z2893 104),(R u104 Z2893 104)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R Z4088 u15 15),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨Z1313,(R Z5218 u87 87),Z1313,Z1313⟩,⟨Z2321,Z5986,Z2321,Z2321⟩,⟨(R u121 Z3040 121),(R Z7052 u64 64),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u78 Z682 78),Z4342,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u32 Z1513 32),(R (R Z5355 u90 90) u102 102),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u104 Z2500 104),Z6258,(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨(R u124 Z3301 124),(R Z7430 u46 46),(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3593,(R Z7732 u64 64),(R u65 Z32 65)⟩,⟨Z930,Z4690,Z930,Z930⟩,⟨(R u4 Z1828 4),Z5553,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2739 117),(R Z6553 u46 46),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R (R Z253 u14 14) u22 22),Z3803,(R (R Z253 u14 14) u22 22),(R (R Z253 u14 14) u22 22)⟩,⟨(R u86 Z1124 86),(R (R Z4997 u15 15) u102 102),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨(R u42 Z2156 42),Z5810,(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R u57 Z2920 57),(R Z6835 u46 46),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z544,(R Z4193 u87 87),Z544,Z544⟩,⟨Z1374,(R (R Z5254 u87 87) u102 102),Z1374,Z1374⟩,⟨(R u78 Z2390 78),Z6046,(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨(R u124 Z3097 124),(R Z7124 u46 46),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u78 Z698 78),(R Z4376 u102 102),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1571,(R Z5396 u90 90),Z1571,Z1571⟩,⟨Z2582,Z6338,Z2582,Z2582⟩,⟨Z3355,(R Z7482 u64 64),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3649,(R Z7763 u46 46),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z976 4),Z4720,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u53 Z1888 53),Z5572,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2756 53),Z6602,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z345 4),Z3841,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u32 Z1187 32),(R Z5035 u15 15),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2222,Z5833,Z2222,Z2222⟩,⟨(R u121 Z2939 121),(R Z6931 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4239 u87 87),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u32 Z1405 32),(R Z5293 u87 87),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R u103 Z2438 103),Z6122,(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7172 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z741,Z4418,Z741,Z741⟩,⟨(R u32 Z1617 32),Z5425,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2634,(R Z6398 u64 64),Z2634,Z2634⟩,⟨Z3417,(R Z7545 u64 64),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3730,(R Z7796 u64 64),(R u68 Z161 68)⟩,⟨(R u68 Z1013 68),(R (R Z4938 u15 15) u90 90),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u104 (R u103 Z2009 103) 104),(R Z5679 u102 102),(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,⟨(R u53 Z2821 53),Z6682,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u1 Z398 1),Z3884,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1274 121),(R (R Z5193 u87 87) u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2247,Z5862,Z2247,Z2247⟩,⟨(R u121 Z2977 121),(R Z6997 u46 46),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u78 Z631 78),(R Z4290 u90 90),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1473,(R Z5320 u90 90),Z1473,Z1473⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z6182,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨(R Z3233 u64 64),(R Z7283 u46 46),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z757,Z4600,Z757,Z757⟩,⟨(R u65 Z1698 65),Z5477,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2670,Z6453,Z2670,Z2670⟩,⟨Z3488,(R Z7627 u46 46),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3566,Z7688,(R u1 Z18 1)⟩,⟨Z864,Z4653,Z864,Z864⟩,⟨(R Z1790 u39 39),Z5505,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R u53 Z2722 53),(R Z6530 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u1 Z193 1),Z3784,(R u1 Z193 1),(R u1 Z193 1)⟩,⟨(R u86 Z1110 86),(R (R Z4967 u15 15) u102 102),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u57 (R u42 Z2093 42) 57),Z5792,(R u57 (R u42 Z2093 42) 57),(R u57 (R u42 Z2093 42) 57)⟩,⟨(R u104 Z2897 104),Z6785,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4098 u15 15),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1347,(R Z5226 u87 87),Z1347,Z1347⟩,⟨Z2326,Z5998,Z2326,Z2326⟩,⟨(R u124 Z3085 124),Z7080,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u78 Z686 78),Z4352,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u78 Z1536 78),(R (R Z5359 u90 90) u102 102),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6282,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3317,Z7441,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3601,Z7738,(R u4 (R u1 Z36 1) 4)⟩,⟨Z941,Z4696,Z941,Z941⟩,⟨(R u68 Z1848 68),Z5558,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2743 117),Z6561,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z281,Z3826,Z281,Z281⟩,⟨(R u86 Z1128 86),(R Z5021 u15 15),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z2189,Z5817,Z2189,Z2189⟩,⟨(R u57 Z2927 57),Z6848,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4198 u87 87),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1381,(R Z5278 u87 87),Z1381,Z1381⟩,⟨Z2404,Z6061,Z2404,Z2404⟩,⟨(R u124 Z3101 124),Z7135,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u78 Z702 78),Z4396,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1598,(R Z5401 u90 90),Z1598,Z1598⟩,⟨Z2601,Z6350,Z2601,Z2601⟩,⟨Z3373,Z7499,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3674,(R Z7768 u64 64),(R u4 Z144 4)⟩,⟨(R u4 Z984 4),(R (R (R Z4921 u15 15) u87 87) u90 90),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 (R u103 Z1913 103) 117),Z5577,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u117 Z2780 117),Z6618,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u68 Z365 68),Z3868,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1205 u22 22),(R Z5040 u15 15),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2230,Z5841,Z2230,Z2230⟩,⟨(R u121 Z2943 121),Z6951,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4249 u87 87),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u124 Z1430 124),(R Z5298 u87 87),(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨(R u103 Z2442 103),Z6134,(R u103 Z2442 103),(R u103 Z2442 103)⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z7226 u64 64),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨Z745,(R Z4493 u102 102),Z745,Z745⟩,⟨(R u32 Z1627 32),Z5430,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2648,Z6409,Z2648,Z2648⟩,⟨Z3425,Z7567,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3737,(R Z7812 u46 46),(R u68 Z165 68)⟩,⟨(R u53 Z1036 53),(R (R Z4945 u15 15) u90 90),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u103 Z2014 103),(R Z5685 u102 102),(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u117 Z2843 117),(R Z6692 u46 46),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4053 u15 15) u87 87),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1280 121),(R (R Z5201 u87 87) u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u124 Z2274 124),Z5871,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u57 Z3012 57),Z7014,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u78 Z635 78),(R Z4296 u90 90),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1485,(R Z5325 u90 90),Z1485,Z1485⟩,⟨(R u104 Z2488 104),Z6202,(R u104 Z2488 104),(R u104 Z2488 104)⟩,⟨Z3244,(R Z7342 u64 64),Z3244,Z3244⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),Z4614,(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨Z1712,Z5483,Z1712,Z1712⟩,⟨(R Z2692 u60 60),Z6466,(R Z2692 u60 60),(R Z2692 u60 60)⟩,⟨Z3495,(R Z7642 u64 64),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3575,Z7695,(R u65 Z24 65)⟩,⟨(R Z887 u22 22),Z4666,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u103 Z1802 103),(R Z5525 u102 102),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R u53 Z2728 53),Z6537,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z213 65),Z3792,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u86 Z1116 86),(R Z4973 u15 15),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨(R u121 Z2121 121),Z5798,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2903,Z6798,Z2903,Z2903⟩⟩,⟨⟨Z529,(R Z4106 u15 15),Z529,Z529⟩,⟨Z1363,(R Z5230 u87 87),Z1363,Z1363⟩,⟨Z2342,(R Z6014 u46 46),Z2342,Z2342⟩,⟨(R u124 Z3089 124),Z7088,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u78 Z690 78),Z4364,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u32 Z1555 32),(R Z5383 u90 90),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6302,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3327,(R Z7449 u46 46),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3617,(R Z7747 u64 64),(R u68 (R u65 Z62 65) 68)⟩,⟨Z958,Z4705,Z958,Z958⟩,⟨(R u104 (R u68 Z1857 68) 104),Z5562,(R u104 (R u68 Z1857 68) 104),(R u104 (R u68 Z1857 68) 104)⟩,⟨(R u117 Z2748 117),(R Z6566 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R (R Z307 u15 15) u39 39),Z3830,(R (R Z307 u15 15) u39 39),(R (R Z307 u15 15) u39 39)⟩,⟨Z1137,(R Z5025 u15 15),Z1137,Z1137⟩,⟨Z2196,Z5822,Z2196,Z2196⟩,⟨(R u121 Z2931 121),Z6876,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4219 u87 87),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1389,(R Z5283 u87 87),Z1389,Z1389⟩,⟨(R u103 Z2429 103),(R Z6086 u46 46),(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨Z3105,Z7142,Z3105,Z3105⟩⟩,⟨⟨Z733,Z4404,Z733,Z733⟩,⟨(R (R Z1603 u87 87) u96 96),(R Z5410 u90 90),(R (R Z1603 u87 87) u96 96),(R (R Z1603 u87 87) u96 96)⟩,⟨Z2608,Z6362,Z2608,Z2608⟩,⟨Z3382,Z7520,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3707,(R Z7775 u64 64),(R u4 Z153 4)⟩,⟨(R u4 Z990 4),(R (R Z4928 u15 15) u87 87),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R (R Z1946 u40 40) u46 46),Z5583,(R (R Z1946 u40 40) u46 46),(R (R Z1946 u40 40) u46 46)⟩,⟨(R u117 (R u86 Z2786 86) 117),Z6634,(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨(R u68 Z372 68),Z3876,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1235,(R Z5045 u15 15),Z1235,Z1235⟩,⟨Z2236,Z5846,Z2236,Z2236⟩,⟨(R u57 Z2951 57),(R Z6970 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z618,(R Z4254 u90 90),Z618,Z618⟩,⟨Z1459,(R Z5303 u87 87),Z1459,Z1459⟩,⟨Z2446,Z6150,Z2446,Z2446⟩,⟨Z3200,Z7248,Z3200,Z3200⟩⟩,⟨⟨Z749,(R Z4508 u102 102),Z749,Z749⟩,⟨(R (R u32 Z1631 32) u64 64),(R Z5448 u102 102),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2660,Z6418,Z2660,Z2660⟩,⟨Z3443,Z7578,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3753,(R Z7817 u64 64),(R u68 Z169 68)⟩,⟨(R u53 Z1043 53),(R (R Z4950 u15 15) u90 90),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u104 (R u103 Z2061 103) 104),(R Z5689 u102 102),(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,⟨(R (R Z2880 u40 40) u64 64),Z6702,(R (R Z2880 u40 40) u64 64),(R (R Z2880 u40 40) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4058 u15 15) u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1294,(R (R Z5207 u87 87) u90 90),Z1294,Z1294⟩,⟨(R u124 Z2287 124),Z5958,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R u124 (R u121 Z3026 121) 124),(R Z7030 u64 64),(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨Z640,(R Z4308 u90 90),Z640,Z640⟩,⟨Z1496,(R Z5332 u90 90),Z1496,Z1496⟩,⟨Z2492,Z6222,Z2492,Z2492⟩,⟨Z3259,(R Z7369 u64 64),Z3259,Z3259⟩⟩,⟨⟨(R u78 Z797 78),Z4624,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u42 Z1726 42),Z5488,(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨Z2699,Z6486,Z2699,Z2699⟩,⟨Z3503,(R Z7651 u64 64),Z3503,Z3503⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3538,(R Z7672 u64 64),(R u1 Z8 1)⟩,⟨(R u1 Z828 1),Z4636,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R (R Z1763 u102 102) u106 106),Z5495,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2705,Z6493,Z2705,Z2705⟩⟩,⟨⟨(R u68 Z174 68),Z3762,(R (R Z7845 u46 46) u64 64),(R u68 Z174 68)⟩,⟨(R u117 Z1067 117),(R Z4958 u15 15),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u104 Z2073 104),(R Z5698 u102 102),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R (R Z2885 u40 40) u64 64),Z6740,(R (R Z2885 u40 40) u64 64),(R (R Z2885 u40 40) u64 64)⟩⟩,⟨⟨(R u42 Z450 42),(R (R Z4074 u15 15) u102 102),(R u42 Z450 42),(R u42 Z450 42)⟩,⟨Z1305,(R Z5215 u87 87),Z1305,Z1305⟩,⟨(R Z2318 u46 46),Z5975,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u121 Z3037 121),Z7038,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u78 Z679 78),(R Z4324 u102 102),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u32 Z1501 32),(R Z5338 u90 90),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u104 Z2497 104),Z6242,(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨Z3293,(R Z7407 u46 46),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3586,(R Z7711 u64 64),(R u65 Z29 65)⟩,⟨(R u86 Z903 86),Z4676,(R u86 Z903 86),(R u86 Z903 86)⟩,⟨Z1818,(R Z5531 u102 102),Z1818,Z1818⟩,⟨(R u53 Z2736 53),Z6544,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z228,Z3799,Z228,Z228⟩,⟨(R u86 Z1121 86),(R (R Z4993 u15 15) u102 102),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R Z2131 u106 106),Z5806,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z2916 57),(R Z6825 u46 46),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z540,(R Z4120 u15 15),Z540,Z540⟩,⟨Z1370,(R (R Z5250 u87 87) u102 102),Z1370,Z1370⟩,⟨Z2377,Z6030,Z2377,Z2377⟩,⟨(R u124 Z3094 124),(R Z7114 u46 46),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u78 Z695 78),(R Z4373 u102 102),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1564,(R Z5392 u90 90),Z1564,Z1564⟩,⟨Z2576,Z6322,Z2576,Z2576⟩,⟨Z3351,(R Z7464 u46 46),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3644,(R Z7759 u46 46),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z969 u87 87),Z4715,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u68 Z1864 68),Z5568,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2753,(R Z6597 u64 64),Z2753,Z2753⟩⟩,⟨⟨(R u4 Z335 4),Z3837,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1153,(R Z5031 u15 15),Z1153,Z1153⟩,⟨Z2217,Z5828,Z2217,Z2217⟩,⟨(R u121 Z2936 121),Z6899,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4230 u87 87),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1394,(R Z5288 u87 87),Z1394,Z1394⟩,⟨(R u103 Z2435 103),Z6110,(R u103 Z2435 103),(R u103 Z2435 103)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7151 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z738,Z4415,Z738,Z738⟩,⟨(R u32 Z1611 32),(R Z5419 u102 102),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2622,(R Z6386 u46 46),Z2622,Z2622⟩,⟨Z3412,(R Z7535 u46 46),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3725,(R Z7791 u46 46),(R u4 Z158 4)⟩,⟨(R u68 Z1008 68),(R (R Z4935 u15 15) u87 87),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u104 (R u103 Z2005 103) 104),(R Z5675 u102 102),(R u104 (R u103 Z2005 103) 104),(R u104 (R u103 Z2005 103) 104)⟩,⟨(R u53 Z2810 53),(R Z6652 u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z387,Z3881,Z387,Z387⟩,⟨(R u57 Z1248 57),(R Z5052 u15 15),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2241,Z5856,Z2241,Z2241⟩,⟨(R u57 (R u42 Z2956 42) 57),(R Z6988 u46 46),(R u57 (R u42 Z2956 42) 57),(R u57 (R u42 Z2956 42) 57)⟩⟩,⟨⟨(R u78 Z627 78),(R Z4280 u90 90),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1470,(R Z5312 u87 87),Z1470,Z1470⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),(R Z6168 u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,⟨Z3209,(R Z7256 u64 64),Z3209,Z3209⟩⟩,⟨⟨Z754,Z4590,Z754,Z754⟩,⟨(R u65 Z1689 65),Z5473,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2666,(R Z6446 u64 64),Z2666,Z2666⟩,⟨Z3470,Z7597,Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3550,(R (R Z7684 u46 46) u64 64),(R u1 Z15 1)⟩,⟨(R u65 Z851 65),Z4648,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1787 u39 39),Z5501,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u124 Z2710 124),Z6506,(R u124 Z2710 124),(R u124 Z2710 124)⟩⟩,⟨⟨(R u1 Z182 1),Z3778,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R u86 Z1105 86),(R Z4962 u15 15),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R u57 (R u42 Z2086 42) 57),(R Z5704 u102 102),(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨Z2894,Z6756,Z2894,Z2894⟩⟩,⟨⟨Z493,(R Z4090 u15 15),Z493,Z493⟩,⟨Z1341,(R Z5220 u87 87),Z1341,Z1341⟩,⟨Z2322,Z5989,Z2322,Z2322⟩,⟨(R u121 Z3041 121),Z7074,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u78 Z683 78),Z4344,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R (R Z1525 u14 14) u22 22),(R (R Z5356 u90 90) u102 102),(R (R Z1525 u14 14) u22 22),(R (R Z1525 u14 14) u22 22)⟩,⟨Z2503,Z6262,Z2503,Z2503⟩,⟨(R u124 Z3302 124),Z7431,(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3594,Z7733,(R u65 Z33 65)⟩,⟨Z935,Z4691,Z935,Z935⟩,⟨(R u4 Z1833 4),Z5554,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2740 117),(R Z6554 u46 46),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R (R Z254 u14 14) u22 22),Z3805,(R (R Z254 u14 14) u22 22),(R (R Z254 u14 14) u22 22)⟩,⟨(R u86 Z1125 86),(R (R Z4998 u15 15) u102 102),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨(R (R u42 Z2157 42) u46 46),Z5812,(R (R u42 Z2157 42) u46 46),(R (R u42 Z2157 42) u46 46)⟩,⟨(R u57 Z2921 57),Z6837,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z545,(R Z4194 u87 87),Z545,Z545⟩,⟨Z1375,(R (R Z5256 u87 87) u102 102),Z1375,Z1375⟩,⟨(R (R Z2395 u102 102) u106 106),Z6050,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u124 Z3098 124),Z7129,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u78 Z699 78),Z4386,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1591,(R Z5397 u90 90),Z1591,Z1591⟩,⟨Z2585,Z6342,Z2585,Z2585⟩,⟨Z3357,(R Z7483 u46 46),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3651,(R Z7764 u46 46),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z978 4),Z4730,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u53 Z1891 53),Z5573,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2758 53),Z6610,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z346 4),Z3854,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u32 Z1191 32),(R Z5036 u15 15),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2224,Z5834,Z2224,Z2224⟩,⟨(R u121 Z2940 121),Z6938,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4240 u87 87),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u32 Z1406 32),(R Z5294 u87 87),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2439,Z6126,Z2439,Z2439⟩,⟨Z3158,Z7197,Z3158,Z3158⟩⟩,⟨⟨Z742,Z4419,Z742,Z742⟩,⟨(R u32 Z1618 32),Z5426,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2635,(R Z6400 u64 64),Z2635,Z2635⟩,⟨Z3418,Z7559,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3732,(R Z7802 u64 64),(R u68 Z162 68)⟩,⟨(R u68 Z1015 68),(R (R (R Z4940 u15 15) u90 90) u102 102),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u104 (R u103 Z2010 103) 104),(R Z5680 u102 102),(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,⟨(R u117 Z2833 117),(R Z6686 u64 64),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u1 Z404 1),Z3885,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u121 Z1276 121),(R (R Z5194 u87 87) u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u42 Z2253 42),Z5864,(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨Z2999,(R Z7000 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u78 Z632 78),(R Z4291 u90 90),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1474,(R Z5321 u90 90),Z1474,Z1474⟩,⟨(R u104 Z2482 104),Z6186,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨(R Z3234 u64 64),(R Z7286 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z758,Z4604,Z758,Z758⟩,⟨(R u65 Z1700 65),Z5479,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2678,Z6454,Z2678,Z2678⟩,⟨Z3489,(R (R Z7629 u46 46) u64 64),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3570,Z7692,(R u65 Z20 65)⟩,⟨Z873,Z4656,Z873,Z873⟩,⟨(R Z1791 u39 39),Z5508,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u53 Z2724 53),(R Z6532 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z202 65),Z3786,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u86 Z1113 86),(R Z4970 u15 15),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨(R u57 Z2095 57),Z5794,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u104 Z2899 104),(R Z6789 u46 46),(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨Z517,(R Z4100 u15 15),Z517,Z517⟩,⟨Z1349,(R Z5227 u87 87),Z1349,Z1349⟩,⟨Z2328,Z5999,Z2328,Z2328⟩,⟨(R u124 Z3086 124),(R Z7081 u64 64),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u78 Z687 78),Z4354,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u86 (R u78 Z1546 78) 86),(R (R Z5361 u90 90) u102 102),(R u86 (R u78 Z1546 78) 86),(R u86 (R u78 Z1546 78) 86)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6289 u64 64),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3319,(R Z7443 u64 64),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3613,Z7739,(R u4 (R u1 Z37 1) 4)⟩,⟨Z945,Z4701,Z945,Z945⟩,⟨(R u104 (R u68 Z1851 68) 104),Z5559,(R u104 (R u68 Z1851 68) 104),(R u104 (R u68 Z1851 68) 104)⟩,⟨(R u117 Z2744 117),Z6562,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R Z302 u15 15),Z3827,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1132,(R Z5022 u15 15),Z1132,Z1132⟩,⟨Z2190,Z5818,Z2190,Z2190⟩,⟨(R u57 Z2928 57),(R Z6852 u46 46),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4200 u87 87),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1384,(R Z5279 u87 87),Z1384,Z1384⟩,⟨Z2407,Z6070,Z2407,Z2407⟩,⟨(R u124 Z3102 124),(R Z7136 u64 64),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R u78 Z703 78),Z4398,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R (R Z1600 u87 87) u96 96),(R Z5402 u90 90),(R (R Z1600 u87 87) u96 96),(R (R Z1600 u87 87) u96 96)⟩,⟨Z2602,Z6354,Z2602,Z2602⟩,⟨Z3375,(R Z7508 u46 46),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3675,(R Z7772 u46 46),(R u4 Z145 4)⟩,⟨(R u4 Z986 4),(R (R Z4922 u15 15) u87 87),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1914 117),Z5579,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2781 117),Z6622,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u68 Z366 68),Z3873,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u86 Z1221 86),(R Z5041 u15 15),(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨Z2233,Z5842,Z2233,Z2233⟩,⟨(R u121 Z2944 121),(R Z6955 u46 46),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4250 u87 87),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R Z1441 u90 90) u96 96),(R Z5299 u87 87),(R (R Z1441 u90 90) u96 96),(R (R Z1441 u90 90) u96 96)⟩,⟨Z2443,Z6138,Z2443,Z2443⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z7234 u46 46),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨Z746,(R Z4498 u102 102),Z746,Z746⟩,⟨(R (R u32 Z1628 32) u64 64),(R Z5445 u102 102),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2649,Z6410,Z2649,Z2649⟩,⟨Z3427,Z7568,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3738,(R Z7813 u46 46),(R u68 Z166 68)⟩,⟨(R u53 Z1038 53),(R (R Z4946 u15 15) u90 90),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u103 Z2016 103),(R Z5686 u102 102),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u117 (R u103 Z2844 103) 117),(R Z6694 u46 46),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4054 u15 15) u87 87),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1282 u90 90),(R (R Z5203 u87 87) u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u124 Z2276 124),Z5914,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u57 Z3013 57),(R Z7015 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z637,(R Z4298 u90 90),Z637,Z637⟩,⟨Z1487,(R Z5326 u90 90),Z1487,Z1487⟩,⟨(R u104 Z2489 104),Z6206,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3246,Z7353,Z3246,Z3246⟩⟩,⟨⟨(R u78 Z785 78),Z4615,(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R u42 Z1717 42),Z5484,(R u42 Z1717 42),(R u42 Z1717 42)⟩,⟨Z2693,Z6473,Z2693,Z2693⟩,⟨Z3498,Z7643,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3577,(R Z7696 u64 64),(R u65 Z25 65)⟩,⟨Z888,Z4668,Z888,Z888⟩,⟨(R u103 Z1803 103),(R Z5526 u102 102),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R u53 Z2729 53),Z6538,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z214 65),Z3793,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u86 Z1117 86),(R Z4974 u15 15),(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨(R u121 Z2123 121),Z5800,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u104 Z2904 104),(R Z6802 u46 46),(R u104 Z2904 104),(R u104 Z2904 104)⟩⟩,⟨⟨Z531,(R Z4108 u15 15),Z531,Z531⟩,⟨Z1364,(R Z5231 u87 87),Z1364,Z1364⟩,⟨Z2344,Z6018,Z2344,Z2344⟩,⟨(R u124 Z3090 124),(R Z7091 u46 46),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R u78 Z691 78),Z4365,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u32 Z1557 32),(R Z5388 u90 90),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6306,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3331,Z7450,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3619,Z7749,(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z964 u87 87),Z4706,(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R u68 Z1859 68),Z5564,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2749 117),(R Z6568 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u103 Z316 103),Z3831,(R u103 Z316 103),(R u103 Z316 103)⟩,⟨Z1143,(R Z5027 u15 15),Z1143,Z1143⟩,⟨Z2198,Z5823,Z2198,Z2198⟩,⟨(R u121 Z2932 121),(R (R Z6880 u46 46) u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4220 u87 87),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1390,(R Z5284 u87 87),Z1390,Z1390⟩,⟨Z2430,Z6090,Z2430,Z2430⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7143,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z734,Z4406,Z734,Z734⟩,⟨(R (R Z1604 u87 87) u96 96),(R Z5411 u90 90),(R (R Z1604 u87 87) u96 96),(R (R Z1604 u87 87) u96 96)⟩,⟨Z2610,Z6366,Z2610,Z2610⟩,⟨Z3384,(R Z7521 u64 64),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3710,(R Z7778 u46 46),(R u4 Z154 4)⟩,⟨(R u68 Z999 68),(R (R Z4929 u15 15) u87 87),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R (R Z1948 u40 40) u46 46),Z5586,(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨(R u117 (R u86 Z2788 86) 117),(R Z6638 u46 46),(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨(R u104 (R u68 Z373 68) 104),Z3877,(R u104 (R u68 Z373 68) 104),(R u104 (R u68 Z373 68) 104)⟩,⟨(R u57 Z1239 57),(R Z5046 u15 15),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2237,Z5848,Z2237,Z2237⟩,⟨(R u57 (R u42 Z2952 42) 57),Z6971,(R u57 (R u42 Z2952 42) 57),(R u57 (R u42 Z2952 42) 57)⟩⟩,⟨⟨Z619,(R Z4256 u90 90),Z619,Z619⟩,⟨Z1461,(R Z5305 u87 87),Z1461,Z1461⟩,⟨(R u103 Z2447 103),(R Z6154 u46 46),(R u103 Z2447 103),(R u103 Z2447 103)⟩,⟨Z3205,Z7250,Z3205,Z3205⟩⟩,⟨⟨Z750,(R Z4509 u102 102),Z750,Z750⟩,⟨(R (R u32 Z1632 32) u64 64),(R Z5449 u102 102),(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨Z2661,Z6422,Z2661,Z2661⟩,⟨Z3445,Z7579,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3756,(R Z7826 u64 64),(R u68 Z170 68)⟩,⟨(R Z1044 u22 22),(R (R Z4951 u15 15) u90 90),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u104 (R u103 Z2062 103) 104),(R Z5691 u102 102),(R u104 (R u103 Z2062 103) 104),(R u104 (R u103 Z2062 103) 104)⟩,⟨(R Z2881 u64 64),(R Z6710 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4060 u15 15) u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1296,(R Z5208 u87 87),Z1296,Z1296⟩,⟨(R Z2290 u106 106),Z5962,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u124 (R u121 Z3027 121) 124),(R Z7031 u46 46),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨Z641,(R Z4310 u90 90),Z641,Z641⟩,⟨Z1497,(R Z5333 u90 90),Z1497,Z1497⟩,⟨Z2493,Z6226,Z2493,Z2493⟩,⟨Z3260,(R Z7388 u46 46),Z3260,Z3260⟩⟩,⟨⟨(R u78 Z799 78),Z4626,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u42 Z1729 42),Z5490,(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R u124 Z2700 124),(R Z6489 u64 64),(R u124 Z2700 124),(R u124 Z2700 124)⟩,⟨Z3505,(R Z7656 u46 46),Z3505,Z3505⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37452 ok37452)
