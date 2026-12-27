import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s23621 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 95663551791109) (lf 548871) (lf 548871)) (node (lf 15637881001) (lf 8265069173412979130398) (lf 15637881001) (lf 15637881001)) (node (lf 132506252353737) (lf 124809334865934) (lf 132506252353737) (lf 132506252353737)) (lf 7852564565)) (node (node (lf 10403029131) (lf 1008919575289135182) (lf 10403029131) (lf 10403029131)) (node (lf 34638307581975) (lf 138546787336236) (lf 34638307581975) (lf 34638307581975)) (node (lf 138553499295948) (lf 990888684440387596) (lf 138553499295948) (lf 138553499295948)) (lf 3293453)) (node (node (lf 7748434236364146507923) (lf 125351036813340) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 13624713411) (lf 138552290541646) (lf 13624713411) (lf 13624713411)) (node (lf 108807751488355205353373736) (lf 990893083023835156) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3227975)) (node (node (lf 4228112407) (lf 1080989262411497500) (lf 4228112407) (lf 4228112407)) (node (lf 12248998395249496195084) (lf 112156226519116) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 15906676941) (lf 14765293604) (lf 15906676941) (lf 15906676941)) (lf 3391869))) (node (node (node (lf 1335443) (lf 737285) (lf 1335443) (lf 1335443)) (node (lf 90673421238059478307651596) (lf 1134993975838195742) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 48933972254741) (lf 16845668388) (lf 48933972254741) (lf 48933972254741)) (lf 136356019618006)) (node (node (lf 112159649513604) (lf 1008923973201428566) (lf 112159649513604) (lf 112159649513604)) (node (lf 33539064487963) (lf 95663149203502) (lf 33539064487963) (lf 33539064487963)) (node (lf 193520556769360) (lf 114358605185036) (lf 193520556769360) (lf 193520556769360)) (lf 3277079)) (node (node (lf 7895918115861830975622) (lf 15435874332) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 56630687948871) (lf 15435874394) (lf 56630687948871) (lf 56630687948871)) (node (lf 136905372803241) (lf 6125057705276382412822) (lf 136905372803241) (lf 136905372803241)) (lf 3227993)) (node (node (lf 1843345) (lf 1116979577059901470) (lf 1843345) (lf 1843345)) (node (lf 130306960629901) (lf 1008919572671840334) (lf 130306960629901) (lf 130306960629901)) (node (lf 16040911023) (lf 103365904662576) (lf 16040911023) (lf 16040911023)) (lf 229381))) (node (node (node (lf 1171591) (lf 16912523388) (lf 1171591) (lf 1171591)) (node (lf 105015240155279) (lf 13825065004) (lf 105015240155279) (lf 105015240155279)) (node (lf 972895731106496662) (lf 15235268670) (lf 972895731106496662) (lf 972895731106496662)) (lf 1121530463204868280)) (node (node (lf 7600842271574581174406) (lf 1117015860944044039) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 68723570860077) (lf 13690830902) (lf 68723570860077) (lf 68723570860077)) (node (lf 107598678076771388835266596) (lf 6125057700878335901710) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3326247)) (node (node (lf 1515673) (lf 1026922976333217820) (lf 1515673) (lf 1515673)) (node (lf 4899528773) (lf 138554572243056) (lf 4899528773) (lf 4899528773)) (node (lf 614443) (lf 7010510430214329516058) (lf 614443) (lf 614443)) (lf 3506533)) (node (node (lf 125355399856260) (lf 117658348077086) (lf 125355399856260) (lf 125355399856260)) (node (lf 114912858267791) (lf 1008923970718351446) (lf 114912858267791) (lf 114912858267791)) (node (lf 1085498367919390896) (lf 7969849227131725791292) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 963857190602063902))) (node (node (node (lf 1646727) (lf 102263507550266) (lf 1646727) (lf 1646727)) (node (lf 11879702697) (lf 112155823800364) (lf 11879702697) (lf 11879702697)) (node (lf 136903762043081) (lf 16846225512) (lf 136903762043081) (lf 136903762043081)) (lf 909375)) (node (node (lf 1450129) (lf 86867055984668) (lf 1450129) (lf 1450129)) (node (lf 12819226783) (lf 125356808634426) (lf 12819226783) (lf 12819226783)) (node (lf 131407277777063) (lf 107761669537806) (lf 131407277777063) (lf 131407277777063)) (lf 3309881)) (node (node (lf 15944730714125) (lf 138546787287068) (lf 15944730714125) (lf 15944730714125)) (node (lf 15638012101) (lf 8265060181606887161914) (lf 15638012101) (lf 15638012101)) (node (lf 9224444023323630321834) (lf 14765211674) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3457393)) (node (node (lf 3825541159) (lf 1035914782559354910) (lf 3825541159) (lf 3825541159)) (node (lf 101553310987325458780586000) (lf 1135043453861691482) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2056439) (lf 127556100358206) (lf 2056439) (lf 2056439)) (lf 113258623778860)))) (node (node (node (node (lf 286739) (lf 1135002772535476270) (lf 286739) (lf 286739)) (node (lf 3959791659) (lf 1008893184392724510) (lf 3959791659) (lf 3959791659)) (node (lf 8855378520966094717072) (lf 15234924564) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 138555110105316)) (node (node (lf 11476787339) (lf 117653516222471) (lf 11476787339) (lf 11476787339)) (node (lf 66524279136297) (lf 1117019159478976556) (lf 66524279136297) (lf 66524279136297)) (node (lf 6510272591) (lf 101164465455116) (lf 6510272591) (lf 6510272591)) (lf 3260687)) (node (node (lf 83572884127876) (lf 11677319196) (lf 83572884127876) (lf 83572884127876)) (node (lf 1613893) (lf 15301640276) (lf 1613893) (lf 1613893)) (node (lf 128108608659625) (lf 990896381558767636) (lf 128108608659625) (lf 128108608659625)) (lf 3440973)) (node (node (lf 12819095707) (lf 1117019159478976540) (lf 12819095707) (lf 12819095707)) (node (lf 114912724082885) (lf 9298167931624653324364) (lf 114912724082885) (lf 114912724082885)) (node (lf 925807) (lf 101166210285606) (lf 925807) (lf 925807)) (lf 3506557))) (node (node (node (lf 106501) (lf 15033491552) (lf 106501) (lf 106501)) (node (lf 34637904994347) (lf 9150611968144450551838) (lf 34637904994347) (lf 34637904994347)) (node (lf 5973401683) (lf 16845684774) (lf 5973401683) (lf 5973401683)) (lf 13872496543863466164280)) (node (node (lf 81604190059559036492267526) (lf 1117010363385823239) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 11584834534455803985946) (lf 8264979110216524578862) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 123709823844560) (lf 127552744914956) (lf 123709823844560) (lf 123709823844560)) (lf 3195163)) (node (node (lf 3825410071) (lf 113254932594716) (lf 3825410071) (lf 3825410071)) (node (lf 127007083520195) (lf 125359358771296) (lf 127007083520195) (lf 127007083520195)) (node (lf 9150634525732254580904) (lf 101165136543766) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3391835)) (node (node (lf 11208532131) (lf 7527055295275178770462) (lf 11208532131) (lf 11208532131)) (node (lf 8707854109071898132620) (lf 1135020364117262414) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129856716849) (lf 107763951239216) (lf 62129856716849) (lf 62129856716849)) (lf 5637373957))) (node (node (node (lf 204807) (lf 9060384822) (lf 204807) (lf 204807)) (node (lf 131403384938639) (lf 15033172012) (lf 131403384938639) (lf 131403384938639)) (node (lf 1108003719927611542) (lf 124809335324742) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 208915598835820)) (node (node (lf 3288473615) (lf 1080989263820882020) (lf 3288473615) (lf 3288473615)) (node (lf 16912982202) (lf 737334) (lf 16912982202) (lf 16912982202)) (node (lf 130307497435301) (lf 91268994875406) (lf 130307497435301) (lf 130307497435301)) (lf 3408175)) (node (node (lf 32437673631771) (lf 1008918473160097820) (lf 32437673631771) (lf 32437673631771)) (node (lf 5436416069) (lf 1008919572671742006) (lf 5436416069) (lf 5436416069)) (node (lf 2056429) (lf 990893083426488346) (lf 2056429) (lf 2056429)) (lf 3457383)) (node (node (lf 88858040197222780681601030) (lf 126454441230366) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8781587041621250719886) (lf 8855446079352376918102) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 958547) (lf 8560172059089269456956) (lf 958547) (lf 958547)) (lf 86870479028254))) (node (node (node (lf 1646725) (lf 927853682350473292) (lf 1646725) (lf 1646725)) (node (lf 16174686353) (lf 963883575726948396) (lf 16174686353) (lf 16174686353)) (node (lf 1008925627905540248) (lf 78074720927756) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3482023)) (node (node (lf 1543675923) (lf 1026907583170199580) (lf 1543675923) (lf 1543675923)) (node (lf 12819341489) (lf 113263388508236) (lf 12819341489) (lf 12819341489)) (node (lf 135805189808295) (lf 114358739402766) (lf 135805189808295) (lf 135805189808295)) (lf 3473723)) (node (node (lf 1279055281468424204) (lf 1080981565829988380) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 1663051) (lf 8855364999165921312826) (lf 1663051) (lf 1663051)) (node (lf 7584194637) (lf 990888686051000356) (lf 7584194637) (lf 7584194637)) (lf 3424627)) (node (node (lf 3825606697) (lf 7600896314765679738910) (lf 3825606697) (lf 3825606697)) (node (lf 132505178595533) (lf 8855473106447699329120) (lf 132505178595533) (lf 132505178595533)) (node (lf 2056419) (lf 14765555780) (lf 2056419) (lf 2056419)) (lf 6040158213)))) (node (node (node (node (lf 1335429) (lf 12483354682) (lf 1335429) (lf 1335429)) (node (lf 12550758563) (lf 8412679154799943008286) (lf 12550758563) (lf 12550758563)) (node (lf 5839167571) (lf 1022425977131155478) (lf 5839167571) (lf 5839167571)) (lf 8121147447)) (node (node (lf 7453250302387237781643) (lf 123151745449991) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11511308765289750265880) (lf 11677630510) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 745559) (lf 7231979437793722482700) (lf 745559) (lf 745559)) (lf 3195157)) (node (node (lf 84022336846697872777953286) (lf 442396) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 125907840311491) (lf 16912449620) (lf 125907840311491) (lf 125907840311491)) (node (lf 136904835915977) (lf 990906277163565076) (lf 136904835915977) (lf 136904835915977)) (lf 3244369)) (node (node (lf 87421577519247) (lf 10603560990) (lf 87421577519247) (lf 87421577519247)) (node (lf 121509793849485) (lf 963883575726997582) (lf 121509793849485) (lf 121509793849485)) (node (lf 7449927727) (lf 990896382766727206) (lf 7449927727) (lf 7449927727)) (lf 3441023))) (node (node (node (lf 1155205) (lf 15435874309) (lf 1155205) (lf 1155205)) (node (lf 34637770711055) (lf 11677319212) (lf 34637770711055) (lf 34637770711055)) (node (lf 5839052823) (lf 15235153968) (lf 5839052823) (lf 5839052823)) (lf 136905775325369)) (node (node (lf 113811198713999) (lf 125351037190149) (lf 113811198713999) (lf 113811198713999)) (node (lf 103916399583387) (lf 8265069182209072152622) (lf 103916399583387) (lf 103916399583387)) (node (lf 1892579) (lf 81373390077966) (lf 1892579) (lf 1892579)) (lf 3440925)) (node (node (lf 5973155865) (lf 126450682740764) (lf 5973155865) (lf 5973155865)) (node (lf 118211393151171) (lf 138553498501216) (lf 118211393151171) (lf 118211393151171)) (node (lf 893027) (lf 990896381692985366) (lf 893027) (lf 893027)) (lf 3539291)) (node (node (lf 12013854883) (lf 8412499010814847860766) (lf 12013854883) (lf 12013854883)) (node (lf 5436465223) (lf 123151745499220) (lf 5436465223) (lf 5436465223)) (node (lf 13577312605488510795824) (lf 14765391920) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 123154362794012))) (node (node (node (lf 598033) (lf 9060433974) (lf 598033) (lf 598033)) (node (lf 8781505959783715651726) (lf 16643981356) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 66526963769431) (lf 15235416144) (lf 66526963769431) (lf 66526963769431)) (lf 1711436585663037500)) (node (node (lf 5436219409) (lf 1135039056419192944) (lf 5436219409) (lf 5436219409)) (node (lf 4228341807) (lf 16107044918) (lf 4228341807) (lf 4228341807)) (node (lf 9003056068993060733092) (lf 990888684574605326) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3260721)) (node (node (lf 85231410240267290920763402) (lf 113255738097692) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 7047094345) (lf 125351037190198) (lf 7047094345) (lf 7047094345)) (node (lf 2056431) (lf 990895282449776666) (lf 2056431) (lf 2056431)) (lf 3441003)) (node (node (lf 783718705347707014) (lf 837756396002263070) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1712209) (lf 1135030259721961562) (lf 1712209) (lf 1712209)) (node (lf 811059) (lf 118759872987196) (lf 811059) (lf 811059)) (lf 1116979577059786757))) (node (node (node (lf 1384601) (lf 1008918475643289676) (lf 1384601) (lf 1384601)) (node (lf 12550824099) (lf 125351037141036) (lf 12550824099) (lf 12550824099)) (node (lf 6107521051) (lf 7010438364923710062604) (lf 6107521051) (lf 6107521051)) (lf 3211529)) (node (node (lf 10403094675) (lf 95660598984732) (lf 10403094675) (lf 10403094675)) (node (lf 12685090993) (lf 125358016593996) (lf 12685090993) (lf 12685090993)) (node (lf 9076870067985174806694) (lf 7010438369321756573716) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3309887)) (node (node (lf 17044242358287) (lf 125351037190172) (lf 17044242358287) (lf 17044242358287)) (node (lf 13893214411) (lf 1008908577555562554) (lf 13893214411) (lf 13893214411)) (node (lf 7315693613) (lf 101166076067876) (lf 7315693613) (lf 7315693613)) (lf 3375481)) (node (node (lf 11879653543) (lf 8264979101420431556638) (lf 11879653543) (lf 11879653543)) (node (lf 132506252353743) (lf 15234859020) (lf 132506252353743) (lf 132506252353743)) (node (lf 1728691) (lf 118760544075846) (lf 1728691) (lf 1728691)) (lf 131950321729580)))) (node (node (node (node (lf 1597575) (lf 688133) (lf 1597575) (lf 1597575)) (node (lf 26941055082509) (lf 1008893184392773662) (lf 26941055082509) (lf 26941055082509)) (node (lf 117661905731730) (lf 16845553686) (lf 117661905731730) (lf 117661905731730)) (lf 7986798647)) (node (node (lf 81000833945388945089052676) (lf 136347495596039) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 136351858360472) (lf 126455514972206) (lf 136351858360472) (lf 136351858360472)) (node (lf 712735) (lf 7674728317161321299980) (lf 712735) (lf 712735)) (lf 3326229)) (node (node (lf 118207768879251) (lf 14362001436) (lf 118207768879251) (lf 118207768879251)) (node (lf 1026930679425286276) (lf 136353804124246) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 132506789388457) (lf 14765162516) (lf 132506789388457) (lf 132506789388457)) (lf 3424597)) (node (node (lf 1302673) (lf 963857187447603230) (lf 1302673) (lf 1302673)) (node (lf 121510062301325) (lf 8265105228598277226574) (lf 121510062301325) (lf 121510062301325)) (node (lf 16175194343) (lf 101166881374256) (lf 16175194343) (lf 16175194343)) (lf 136348368306183))) (node (node (node (lf 122887) (lf 16643981317) (lf 122887) (lf 122887)) (node (lf 97318524510375) (lf 95663551791148) (lf 97318524510375) (lf 97318524510375)) (node (lf 135804250415255) (lf 16845832248) (lf 135804250415255) (lf 135804250415255)) (lf 1121531563521933528)) (node (node (lf 113811198828687) (lf 136347495645189) (lf 113811198828687) (lf 113811198828687)) (node (lf 9224218816401005428890) (lf 1026916379263713326) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 57731139018789) (lf 6493947546356924235790) (lf 57731139018789) (lf 57731139018789)) (lf 3309861)) (node (node (lf 14563877015) (lf 102260219002908) (lf 14563877015) (lf 14563877015)) (node (lf 8486466154191170060422) (lf 138553766936676) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 909387) (lf 114359276273686) (lf 909387) (lf 909387)) (lf 3375461)) (node (node (lf 10773096719422698307588) (lf 102265185058846) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 5302181903) (lf 1135030259721961556) (lf 5302181903) (lf 5302181903)) (node (lf 132506789224625) (lf 104465953177656) (lf 132506789224625) (lf 132506789224625)) (lf 86870478733342))) (node (node (node (lf 1106053) (lf 131950321729590) (lf 1106053) (lf 1106053)) (node (lf 26941189365777) (lf 6040240172) (lf 26941189365777) (lf 26941189365777)) (node (lf 103972048137830297584074776) (lf 1802339) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 1139548161054703804)) (node (node (lf 14026940559) (lf 86865042718748) (lf 14026940559) (lf 14026940559)) (node (lf 4228243487) (lf 12482936890) (lf 4228243487) (lf 4228243487)) (node (lf 108203214782563847118798918) (lf 990895281644470286) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3473719)) (node (node (lf 86871821664394) (lf 6040485916) (lf 86871821664394) (lf 86871821664394)) (node (lf 14564270279) (lf 1080987063388209206) (lf 14564270279) (lf 14564270279)) (node (lf 1859755) (lf 990906277566218266) (lf 1859755) (lf 1859755)) (lf 3285391)) (node (node (lf 1035923583015338118) (lf 963857187447685150) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 53331750395977) (lf 1080990361923141722) (lf 53331750395977) (lf 53331750395977)) (node (lf 2056437) (lf 108864402407486) (lf 2056437) (lf 2056437)) (lf 8925921324))) (node (node (node (lf 1006739467) (lf 113255738097669) (lf 1006739467) (lf 1006739467)) (node (lf 34638441930791) (lf 123151745499180) (lf 34638441930791) (lf 34638441930791)) (node (lf 15034196172) (lf 8559982881516640485388) (lf 15034196172) (lf 15034196172)) (lf 3326217)) (node (node (lf 12013723795) (lf 5637505052) (lf 12013723795) (lf 12013723795)) (node (lf 104466222612656) (lf 13825163342) (lf 104466222612656) (lf 104466222612656)) (node (lf 66528037642343) (lf 7010510426915794632724) (lf 66528037642343) (lf 66528037642343)) (lf 3260741)) (node (node (lf 2080595983) (lf 1026943867054456860) (lf 2080595983) (lf 2080595983)) (node (lf 13893197963) (lf 8486511182484352008250) (lf 13893197963) (lf 13893197963)) (node (lf 16175177957) (lf 7969849213937586257956) (lf 16175177957) (lf 16175177957)) (lf 3473785)) (node (node (lf 12416524453) (lf 9297996769550045495326) (lf 12416524453) (lf 12416524453)) (node (lf 132505178579145) (lf 1022413881966198798) (lf 132505178579145) (lf 132505178579145)) (node (lf 8121131109) (lf 127557308317776) (lf 8121131109) (lf 8121131109)) (lf 95666571755566))))) (node (node (node (node (node (lf 155659) (lf 95666572050478) (lf 155659) (lf 155659)) (node (lf 8560118009301034123428) (lf 8412643126002923978782) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 132506252353681) (lf 15234875406) (lf 132506252353681) (lf 132506252353681)) (lf 16980582645)) (node (node (lf 11476770955) (lf 1080977169192976462) (lf 11476770955) (lf 11476770955)) (node (lf 93696104730989123407855654) (lf 1026943867054456876) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6510305367) (lf 8560081960708442816524) (lf 6510305367) (lf 6510305367)) (lf 3162383)) (node (node (lf 10182728842672787832836) (lf 126450682658844) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 14161584323) (lf 14362001492) (lf 14161584323) (lf 14161584323)) (node (lf 132506789404901) (lf 101165002326036) (lf 132506789404901) (lf 132506789404901)) (lf 3260743)) (node (node (lf 4228112399) (lf 1117018059967332380) (lf 4228112399) (lf 4228112399)) (node (lf 12249124497688531386380) (lf 1135019264605585484) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 16980484301) (lf 6936768496512700645414) (lf 16980484301) (lf 16980484301)) (lf 3416479))) (node (node (node (lf 1597587) (lf 1089626) (lf 1597587) (lf 1597587)) (node (lf 90673421238057828838834188) (lf 8855446048566051340318) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12544308436063486623812) (lf 1130512369261789222) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 2039929)) (node (node (lf 112159850864772) (lf 1008923970718318599) (lf 112159850864772) (lf 112159850864772)) (node (lf 34638576115739) (lf 95663551856686) (lf 34638576115739) (lf 34638576115739)) (node (lf 15101305049) (lf 990910674673270796) (lf 15101305049) (lf 15101305049)) (lf 3293463)) (node (node (lf 963853893275631750) (lf 16107044892) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 98530627489893313900199942) (lf 16107044954) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9150666052579048063176) (lf 90170020102166) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3277145)) (node (node (lf 123155906756752) (lf 95668115193886) (lf 123155906756752) (lf 123155906756752)) (node (lf 8707854109071898132676) (lf 1026933971449757774) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040714415) (lf 7674701315354766327856) (lf 16040714415) (lf 16040714415)) (lf 1089564))) (node (node (node (lf 1237127) (lf 112159112134710) (lf 1237127) (lf 1237127)) (node (lf 131403519221903) (lf 688172) (lf 131403519221903) (lf 131403519221903)) (node (lf 1108004270019068054) (lf 15235317828) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 2072827)) (node (node (lf 7600842271574514024582) (lf 1135030259721961477) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 68723570860061) (lf 13825065014) (lf 68723570860061) (lf 68723570860061)) (node (lf 130307766132933) (lf 90169483231246) (lf 130307766132933) (lf 130307766132933)) (lf 3375405)) (node (node (lf 1777817) (lf 1116994970222805020) (lf 1777817) (lf 1777817)) (node (lf 5436416071) (lf 1008908577555300406) (lf 5436416071) (lf 5436416071)) (node (lf 13355938164704931299370) (lf 91269800181786) (lf 13355938164704931299370) (lf 13355938164704931299370)) (lf 3359079)) (node (node (lf 125355601207428) (lf 10603937822) (lf 125355601207428) (lf 125355601207428)) (node (lf 131405666967695) (lf 1026938369496268886) (lf 131405666967695) (lf 131405666967695)) (node (lf 1085498367650955440) (lf 990896384243122236) (lf 1085498367650955440) (lf 1085498367650955440)) (lf 963857190736281630))) (node (node (node (lf 1187973) (lf 1026922978548154426) (lf 1187973) (lf 1187973)) (node (lf 11879702673) (lf 112156226453548) (lf 11879702673) (lf 11879702673)) (node (lf 136903762043033) (lf 6124958620587021942796) (lf 136903762043033) (lf 136903762043033)) (lf 210014640652350)) (node (node (lf 1712273) (lf 963857187447488540) (lf 1712273) (lf 1712273)) (node (lf 105015911243935) (lf 131953878499386) (lf 105015911243935) (lf 105015911243935)) (node (lf 135805324288167) (lf 990900779202691086) (lf 135805324288167) (lf 135805324288167)) (lf 3359035)) (node (node (lf 33537051025429) (lf 117653784674332) (lf 33537051025429) (lf 33537051025429)) (node (lf 14564335817) (lf 8855355991966666555450) (lf 14564335817) (lf 14564335817)) (node (lf 1941613) (lf 127553684439066) (lf 1941613) (lf 1941613)) (lf 3482023)) (node (node (lf 7046766631) (lf 1080950779504148510) (lf 7046766631) (lf 7046766631)) (node (lf 101553901350691461298454544) (lf 8486529217773582450784) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2023651) (lf 990900782826569796) (lf 2023651) (lf 2023651)) (lf 5637505029)))) (node (node (node (node (lf 548899) (lf 1089590) (lf 548899) (lf 548899)) (node (lf 3959808043) (lf 1080950779504394270) (lf 3959808043) (lf 3959808043)) (node (lf 8855446076609906966672) (lf 1130494776001740822) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 991351)) (node (node (lf 13624270987) (lf 6040485893) (lf 13624270987) (lf 13624270987)) (node (lf 66524279136281) (lf 11677384750) (lf 66524279136281) (lf 66524279136281)) (node (lf 794711) (lf 7010609501709550452748) (lf 794711) (lf 794711)) (lf 3293455)) (node (node (lf 83572884127876) (lf 95661135872028) (lf 83572884127876) (lf 83572884127876)) (node (lf 55531042086981) (lf 15435874388) (lf 55531042086981) (lf 55531042086981)) (node (lf 136905372803303) (lf 8560145015501272629268) (lf 136905372803303) (lf 136905372803303)) (lf 3457357)) (node (node (lf 10671546511) (lf 1135033558256893980) (lf 10671546511) (lf 10671546511)) (node (lf 114912724082829) (lf 8486529206778466173004) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584210991) (lf 990895283255083046) (lf 7584210991) (lf 7584210991)) (lf 3359103))) (node (node (node (lf 172037) (lf 15301640197) (lf 172037) (lf 172037)) (node (lf 34637904994343) (lf 9150620975343705309214) (lf 34637904994343) (lf 34637904994343)) (node (lf 5973401671) (lf 1130512369932877872) (lf 5973401671) (lf 5973401671)) (lf 13872496543863466033208)) (node (node (lf 81605370651179753903570950) (lf 1135024762163740677) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 11584825526706189451290) (lf 8855274920576303972398) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 827491) (lf 6124985643284297842702) (lf 827491) (lf 827491)) (lf 3244315)) (node (node (lf 5972893719) (lf 117653515976732) (lf 5972893719) (lf 5972893719)) (node (lf 118211393167559) (lf 126458870415456) (lf 118211393167559) (lf 118211393167559)) (node (lf 9150666052579047833768) (lf 7010609507207108591638) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3440987)) (node (node (lf 11476967587) (lf 783713202218582046) (lf 11476967587) (lf 11476967587)) (node (lf 8707854107422429315212) (lf 8855446074954330406990) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129454063665) (lf 108863462883376) (lf 62129454063665) (lf 62129454063665)) (lf 117656804573212))) (node (node (node (lf 598023) (lf 117656670355510) (lf 598023) (lf 598023)) (node (lf 7010555477762724118670) (lf 15301640236) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1777753) (lf 15235334214) (lf 1777753) (lf 1777753)) (lf 1711436585663037500)) (node (node (lf 5435957263) (lf 1135032458745249797) (lf 5435957263) (lf 5435957263)) (node (lf 1564735) (lf 15033172022) (lf 1564735) (lf 1564735)) (node (lf 9003074085041039229124) (lf 6936768483318561112078) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3440943)) (node (node (lf 50029859676187) (lf 1035940071326973980) (lf 50029859676187) (lf 50029859676187)) (node (lf 5973286981) (lf 123151745450038) (lf 5973286981) (lf 5973286981)) (node (lf 1941707) (lf 101165404979226) (lf 1941707) (lf 1941707)) (lf 3309929)) (node (node (lf 88859811084653856798556166) (lf 131951999451166) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1071971074416656526) (lf 9298167937122211463254) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 958515) (lf 107764756545596) (lf 958515) (lf 958515)) (lf 1008893186875850782))) (node (node (node (lf 1253521) (lf 112159112200268) (lf 1253521) (lf 1253521)) (node (lf 1080961229026295952) (lf 113255738097708) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 1117012018962432152) (lf 6051198665889813790732) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 3514795)) (node (node (lf 1812111379) (lf 1080950779503951900) (lf 1812111379) (lf 1812111379)) (node (lf 1564861) (lf 13690896460) (lf 1564861) (lf 1564861)) (node (lf 9076870068535266394310) (lf 118756785979406) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3506491)) (node (node (lf 10478020865789331144716) (lf 1117010363385823260) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 5302231115) (lf 1008908577555513402) (lf 5302231115) (lf 5302231115)) (node (lf 7584194605) (lf 8560081973902582349860) (lf 7584194605) (lf 7584194605)) (lf 3473779)) (node (node (lf 7046832169) (lf 837756397747126302) (lf 7046832169) (lf 7046832169)) (node (lf 114912858316945) (lf 9298194964217533874272) (lf 114912858316945) (lf 114912858316945)) (node (lf 2056403) (lf 127556503011396) (lf 2056403) (lf 2056403)) (lf 8926216236)))) (node (node (node (node (lf 1138823) (lf 13690830853) (lf 1138823) (lf 1138823)) (node (lf 12550758539) (lf 8855401012569777553438) (lf 12550758539) (lf 12550758539)) (node (lf 6107603027) (lf 1130512368188047382) (lf 6107603027) (lf 6107603027)) (lf 974951)) (node (node (lf 1155085) (lf 125351037140999) (lf 1155085) (lf 1155085)) (node (lf 1405189058262794264) (lf 117659421818926) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 745551) (lf 990896381021896716) (lf 745551) (lf 745551)) (lf 3227925)) (node (node (lf 84023517438318590189256710) (lf 12482723868) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 125907840344261) (lf 14362034262) (lf 125907840344261) (lf 125907840344261)) (node (lf 136904835915945) (lf 114359142055956) (lf 136904835915945) (lf 136904835915945)) (lf 3260753)) (node (node (lf 105014032031887) (lf 86865042833438) (lf 105014032031887) (lf 105014032031887)) (node (lf 121510062301381) (lf 113255738146894) (lf 121510062301381) (lf 121510062301381)) (node (lf 909391) (lf 104464745218086) (lf 909391) (lf 909391)) (lf 3473791))) (node (node (node (lf 1220741) (lf 15436128358) (lf 1220741) (lf 1220741)) (node (lf 91277957943850287122169894) (lf 95661135872044) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 119311441748167) (lf 16845766704) (lf 119311441748167) (lf 119311441748167)) (lf 136905641238745)) (node (node (lf 96217938911371) (lf 126452897726554) (lf 96217938911371) (lf 96217938911371)) (node (lf 9224227824150620029098) (lf 1080959575597416494) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1859779) (lf 990874390923231246) (lf 1859779) (lf 1859779)) (lf 3490077)) (node (node (lf 10268893333) (lf 131948911968284) (lf 10268893333) (lf 10268893333)) (node (lf 127008023109831) (lf 126459138850916) (lf 127008023109831) (lf 127008023109831)) (node (lf 893003) (lf 104463671476246) (lf 893003) (lf 893003)) (lf 3318163)) (node (node (lf 8338730055520019054755) (lf 8855220868584682405918) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535523106831) (lf 131948912263252) (lf 44535523106831) (lf 44535523106831)) (node (lf 132507192074449) (lf 127555160834096) (lf 132507192074449) (lf 132507192074449)) (lf 86870344433694))) (node (node (node (lf 598041) (lf 123154228576310) (lf 598041) (lf 598041)) (node (lf 8781505959783715618958) (lf 16912449580) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 66526963769429) (lf 16846028880) (lf 66526963769429) (lf 66526963769429)) (lf 139104664395965)) (node (node (lf 9731956877) (lf 86864371630108) (lf 9731956877) (lf 9731956877)) (node (lf 4228341791) (lf 16643981366) (lf 4228341791) (lf 4228341791)) (node (lf 9003074083391570215076) (lf 96766553096206) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3309873)) (node (node (lf 85232590831888008332066826) (lf 1008919572671741980) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 7047159881) (lf 131948912263222) (lf 7047159881) (lf 7047159881)) (node (lf 1958091) (lf 103364428267546) (lf 1958091) (lf 1958091)) (lf 3457387)) (node (node (lf 8486285992611741450374) (lf 918821190502891550) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 53331750412365) (lf 1035953265466703962) (lf 53331750412365) (lf 53331750412365)) (node (lf 679987) (lf 14765490236) (lf 679987) (lf 679987)) (lf 1116979577932939294))) (node (node (node (lf 1646745) (lf 1035940073407561804) (lf 1646745) (lf 1646745)) (node (lf 12550824083) (lf 131948912214060) (lf 12550824083) (lf 12550824083)) (node (lf 1558295504352788506) (lf 82472767504396) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3227913)) (node (node (lf 12013707411) (lf 360476) (lf 12013707411) (lf 12013707411)) (node (lf 1548473) (lf 126457528238156) (lf 1548473) (lf 1548473)) (node (lf 1908841) (lf 82473304375316) (lf 1908841) (lf 1908841)) (lf 3350935)) (node (node (lf 34636696870935) (lf 131948912263196) (lf 34636696870935) (lf 34636696870935)) (node (lf 13758980291) (lf 1035930175722438714) (lf 13758980291) (lf 13758980291)) (node (lf 8389501005) (lf 7010609514903689986084) (lf 8389501005) (lf 8389501005)) (lf 3408249)) (node (node (lf 12416524455) (lf 8412553054010376405022) (lf 12416524455) (lf 12416524455)) (node (lf 123709085573265) (lf 16845471756) (lf 123709085573265) (lf 123709085573265)) (node (lf 9224480056518695862450) (lf 14765572166) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 136347495268359)))) (node (node (node (node (lf 1204363) (lf 1089620) (lf 1204363) (lf 1204363)) (node (lf 33538393350157) (lf 1026907583170691102) (lf 33538393350157) (lf 33538393350157)) (node (lf 48933972369477) (lf 1022420479841370138) (lf 48933972369477) (lf 48933972369477)) (lf 16712130791)) (node (node (lf 81000834017446539126980612) (lf 117653784674309) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1531963) (lf 138550143057966) (lf 1531963) (lf 1531963)) (node (lf 647199) (lf 8560172032700990390284) (lf 647199) (lf 647199)) (lf 3162391)) (node (node (lf 118208171548823) (lf 737308) (lf 118208171548823) (lf 118208171548823)) (node (lf 1026932878448541828) (lf 138552827412566) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 136904835899593) (lf 127553281785876) (lf 136904835899593) (lf 136904835899593)) (lf 3490133)) (node (node (lf 15100797073) (lf 86867458752542) (lf 15100797073) (lf 15100797073)) (node (lf 130306155323533) (lf 8412679181188222074958) (lf 130306155323533) (lf 130306155323533)) (node (lf 16175194319) (lf 7010609521500759752752) (lf 16175194319) (lf 16175194319)) (lf 138547525812229))) (node (node (node (lf 188423) (lf 16644087928) (lf 188423) (lf 188423)) (node (lf 97318524510351) (lf 442412) (lf 97318524510351) (lf 97318524510351)) (node (lf 118211661586583) (lf 1022435875286089788) (lf 118211661586583) (lf 118211661586583)) (lf 1121531563521933496)) (node (node (lf 6420178585566483398790) (lf 136348368306266) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 9224227823600260169882) (lf 1135002771931217966) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 107598678076773038304280644) (lf 7010456380421731205134) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3162407)) (node (node (lf 1253525) (lf 963872580610506780) (lf 1253525) (lf 1253525)) (node (lf 8486466157489772093574) (lf 131956831289446) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 909355) (lf 118757322850326) (lf 909355) (lf 909355)) (lf 3391845)) (node (node (lf 92370051022980) (lf 112160789856286) (lf 92370051022980) (lf 92370051022980)) (node (lf 114912858300615) (lf 1135032458745249876) (lf 114912858300615) (lf 114912858300615)) (node (lf 1085498367919587536) (lf 118759604551736) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 927828389891653637))) (node (node (node (lf 1187975) (lf 136347495350279) (lf 1187975) (lf 1187975)) (node (lf 62125695688749) (lf 927843783054671916) (lf 62125695688749) (lf 62125695688749)) (node (lf 123709622509769) (lf 1859804) (lf 123709622509769) (lf 123709622509769)) (lf 1139548161054572732)) (node (node (lf 1187981) (lf 837756396002066460) (lf 1187981) (lf 1187981)) (node (lf 11732412989545260630046) (lf 117660227125306) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 108203214782563847118798886) (lf 103363622961166) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3211577)) (node (node (lf 102265185853586) (lf 123151745450012) (lf 102265185853586) (lf 102265185853586)) (node (lf 15638012103) (lf 1135030259721961526) (lf 15638012103) (lf 15638012103)) (node (lf 2056395) (lf 114359544709146) (lf 2056395) (lf 2056395)) (lf 3375473)) (node (node (lf 1384489) (lf 86867458834462) (lf 1384489) (lf 1384489)) (node (lf 62127843418185) (lf 1135033558256894042) (lf 62127843418185) (lf 62127843418185)) (node (lf 2007267) (lf 114361960628286) (lf 2007267) (lf 2007267)) (lf 9060139052))) (node (node (node (lf 1812045835) (lf 113258623877198) (lf 1812045835) (lf 1812045835)) (node (lf 34638441930775) (lf 125351037190188) (lf 34638441930775) (lf 34638441930775)) (node (lf 16913268957) (lf 90169349013516) (lf 16913268957) (lf 16913268957)) (lf 3195149)) (node (node (lf 14161207443) (lf 117653515894812) (lf 14161207443) (lf 14161207443)) (node (lf 1597507) (lf 123159127523406) (lf 1597507) (lf 1597507)) (node (lf 66527500754985) (lf 91269397528596) (lf 66527500754985) (lf 66527500754985)) (lf 3342661)) (node (node (lf 4228112411) (lf 1080987063388209180) (lf 4228112411) (lf 4228112411)) (node (lf 1679437) (lf 8855446063959214129210) (lf 1679437) (lf 1679437)) (node (lf 16980517101) (lf 990896382632509476) (lf 16980517101) (lf 16980517101)) (lf 3187075)) (node (node (lf 15637749925) (lf 7896125284738862252062) (lf 15637749925) (lf 15637749925)) (node (lf 132506252353741) (lf 1022420479036063758) (lf 132506252353741) (lf 132506252353741)) (node (lf 8121131093) (lf 14765719640) (lf 8121131093) (lf 8121131093)) (lf 918829990421299246))))) (node (node (node (node (node (lf 286731) (lf 1008901983103090734) (lf 286731) (lf 286731)) (node (lf 1400875) (lf 9150512888952648220702) (lf 1400875) (lf 1400875)) (node (lf 8855446076609906966728) (lf 16845488142) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 16712114405)) (node (node (lf 13624254603) (lf 1117005965339246599) (lf 13624254603) (lf 13624254603)) (node (lf 93696104730988573316399126) (lf 1135030259721961516) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 6510305359) (lf 96766418878476) (lf 6510305359) (lf 6510305359)) (lf 3211535)) (node (node (lf 83418980732527781374738436) (lf 131948911886364) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 13624729795) (lf 737364) (lf 13624729795) (lf 13624729795)) (node (lf 136904835916005) (lf 990895282047123476) (lf 136904835916005) (lf 136904835916005)) (lf 3342663)) (node (node (lf 10671579287) (lf 1135032458745249820) (lf 10671579287) (lf 10671579287)) (node (lf 12249124496039062568972) (lf 963882476483821644) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1957999) (lf 990888686185218086) (lf 1957999) (lf 1957999)) (lf 3441021))) (node (node (node (lf 1597603) (lf 1106010) (lf 1597603) (lf 1597603)) (node (lf 1433647) (lf 9298167906335885885470) (lf 1433647) (lf 1433647)) (node (lf 12544308434414017740820) (lf 124809335062566) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 66527500640313)) (node (node (lf 1171471) (lf 1035945571099918422) (lf 1171471) (lf 1171471)) (node (lf 11584834534455804051498) (lf 1008901980485500974) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 15101305041) (lf 118756651761676) (lf 15101305041) (lf 15101305041)) (lf 3326231)) (node (node (lf 963857191877664902) (lf 16643981340) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 98531217821735768226848774) (lf 16643981402) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9150666052579048063144) (lf 91269531746326) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3342681)) (node (node (lf 2617548835) (lf 783713200205316126) (lf 2617548835) (lf 2617548835)) (node (lf 8117504253868195217548) (lf 1035941170838716494) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1974385) (lf 990896383437815856) (lf 1974385) (lf 1974385)) (lf 229383))) (node (node (node (lf 1368199) (lf 113258623778870) (lf 1368199) (lf 1368199)) (node (lf 105015105904783) (lf 14362001452) (lf 105015105904783) (lf 105015105904783)) (node (lf 9076770979996205891734) (lf 16845930564) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 2056379)) (node (node (lf 1187857) (lf 1135030260326170720) (lf 1187857) (lf 1187857)) (node (lf 68723570745373) (lf 688182) (lf 68723570745373) (lf 68723570745373)) (node (lf 134705812644037) (lf 6936723447322287325198) (lf 134705812644037) (lf 134705812644037)) (lf 3440941)) (node (node (lf 14564139161) (lf 927853678659469340) (lf 14564139161) (lf 14564139161)) (node (lf 5973286983) (lf 1008918473160097846) (lf 5973286983) (lf 5973286983)) (node (lf 1958125) (lf 990888685379911706) (lf 1958125) (lf 1958125)) (lf 3408231)) (node (node (lf 1368103) (lf 123155906297886) (lf 1368103) (lf 1368103)) (node (lf 1071971074416656582) (lf 1080981565830021206) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 1085497268139327664) (lf 8560145037491505184828) (lf 1085497268139327664) (lf 1085497268139327664)) (lf 86867458637829))) (node (node (node (lf 1253509) (lf 1116994970222804999) (lf 1253509) (lf 1253509)) (node (lf 16174686383) (lf 1008918473160097836) (lf 16174686383) (lf 16174686383)) (node (lf 136904298930377) (lf 7010402336126691033100) (lf 136904298930377) (lf 136904298930377)) (lf 3416479)) (node (node (lf 14027202705) (lf 86867458637852) (lf 14027202705) (lf 14027202705)) (node (lf 105015844126878) (lf 136351925076026) (lf 105015844126878) (lf 105015844126878)) (node (lf 128108608413863) (lf 108861181181966) (lf 128108608413863) (lf 128108608413863)) (lf 3391803)) (node (node (lf 33537051025421) (lf 1008923970718318620) (lf 33537051025421) (lf 33537051025421)) (node (lf 15638077641) (lf 927843783860142138) (lf 15638077641) (lf 15638077641)) (node (lf 7584194661) (lf 6936723459416915230756) (lf 7584194661) (lf 7584194661)) (lf 3359091)) (node (node (lf 3288670245) (lf 1134993975837900830) (lf 3288670245) (lf 3288670245)) (node (lf 101553901350691461164236816) (lf 8855464099248444571744) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 2023635) (lf 990906280384790596) (lf 2023635) (lf 2023635)) (lf 8926167084)))) (node (node (node (node (lf 1138821) (lf 12482723845) (lf 1138821) (lf 1138821)) (node (lf 11745452195) (lf 963857187716382750) (lf 11745452195) (lf 11745452195)) (node (lf 8855446076609906933904) (lf 1130500273559961622) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 8121147495)) (node (node (lf 11476885643) (lf 8926216276) (lf 11476885643) (lf 11476885643)) (node (lf 1405154423445192728) (lf 102266258800686) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 794703) (lf 990895281510252556) (lf 794703) (lf 794703)) (lf 3326223)) (node (node (lf 10000416900) (lf 95663551791132) (lf 10000416900) (lf 10000416900)) (node (lf 97926090784102505085681668) (lf 16107044948) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 132506789404873) (lf 104463537258516) (lf 132506789404873) (lf 132506789404873)) (lf 3490125)) (node (node (lf 12819095703) (lf 1117024657037197340) (lf 12819095703) (lf 12819095703)) (node (lf 121509793849541) (lf 9150611993433217990732) (lf 121509793849541) (lf 121509793849541)) (node (lf 909415) (lf 103365233573926) (lf 909415) (lf 909415)) (lf 3383707))) (node (node (node (lf 303109) (lf 15301910628) (lf 303109) (lf 303109)) (node (lf 26941189316623) (lf 9150666011339979096094) (lf 26941189316623) (lf 26941189316623)) (node (lf 5973401623) (lf 1022431476434206768) (lf 5973401623) (lf 5973401623)) (lf 136905775456473)) (node (node (lf 81605370723245044590043142) (lf 123154228576346) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 11584834533905444192282) (lf 918829987535618094) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 843875) (lf 7010429358823966933006) (lf 843875) (lf 843875)) (lf 3277083)) (node (node (lf 3825410069) (lf 6040240156) (lf 3825410069) (lf 3825410069)) (node (lf 127007486189767) (lf 131956428636256) (lf 127007486189767) (lf 127007486189767)) (node (lf 9150666052578913616040) (lf 990895282181341206) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3473755)) (node (node (lf 12013838499) (lf 783713202621235230) (lf 12013838499) (lf 12013838499)) (node (lf 8707854109071898083468) (lf 9298167932724164952142) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 13577312605488510992464) (lf 114361021104176) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 6040027141))) (node (node (node (lf 204817) (lf 6040240133) (lf 204817) (lf 204817)) (node (lf 8781505959783715651750) (lf 15435874348) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 53332287348821) (lf 16845946950) (lf 53332287348821) (lf 53332287348821)) (lf 208915598835772)) (node (node (lf 3288473613) (lf 1135032459349426276) (lf 3288473613) (lf 3288473613)) (node (lf 34638576148527) (lf 15301640246) (lf 34638576148527) (lf 34638576148527)) (node (lf 9003074085041039229092) (lf 7010555459613533536270) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3457327)) (node (node (lf 50031738724379) (lf 1080976068271767580) (lf 50031738724379) (lf 50031738724379)) (node (lf 7047028805) (lf 1008923970718318646) (lf 7047028805) (lf 7047028805)) (node (lf 1941675) (lf 7231970438291049119770) (lf 1941675) (lf 1941675)) (lf 3359083)) (node (node (lf 127005338443943) (lf 136350046027806) (lf 127005338443943) (lf 127005338443943)) (node (lf 1071971074416623758) (lf 1026943867054456922) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 974947) (lf 108864268189756) (lf 974947) (lf 974947)) (lf 1026907583170199557))) (node (node (node (lf 1384593) (lf 112156226453509) (lf 1384593) (lf 1384593)) (node (lf 1466419) (lf 1008919572671741996) (lf 1466419) (lf 1466419)) (node (lf 9150593986187843141784) (lf 8559955859918876213260) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 3383707)) (node (node (lf 1812127763) (lf 1116979577059786780) (lf 1812127763) (lf 1812127763)) (node (lf 1564857) (lf 13690945612) (lf 1564857) (lf 1564857)) (node (lf 9076870068535266394278) (lf 14765113358) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3522875)) (node (node (lf 1279055281468375052) (lf 1135024762163740700) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 6107537483) (lf 963872580879171642) (lf 6107537483) (lf 6107537483)) (node (lf 8389501029) (lf 96768029491236) (lf 8389501029) (lf 8389501029)) (lf 3539315)) (node (node (lf 7046897705) (lf 7896044219945569435678) (lf 7046897705) (lf 7046897705)) (node (lf 123709085573321) (lf 9298240000213807661152) (lf 123709085573321) (lf 123709085573321)) (node (lf 1859795) (lf 990906280519008326) (lf 1859795) (lf 1859795)) (lf 123154228576300)))) (node (node (node (node (lf 1204359) (lf 13691297868) (lf 1204359) (lf 1204359)) (node (lf 837765199679471754) (lf 9150548917749667250206) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14430134467) (lf 1022435872735952918) (lf 14430134467) (lf 14430134467)) (lf 974903)) (node (node (lf 42334217805837) (lf 126452763508820) (lf 42334217805837) (lf 42334217805837)) (node (lf 16711622825) (lf 11677679662) (lf 16711622825) (lf 16711622825)) (node (lf 745503) (lf 8560145011103226118156) (lf 745503) (lf 745503)) (lf 3277077)) (node (node (lf 84023517546404981246148614) (lf 13825064988) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 918844288368394372) (lf 123159664394326) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 136905372803301) (lf 990910675210141716) (lf 136905372803301) (lf 136905372803301)) (lf 3342673)) (node (node (lf 855771350710796430) (lf 837756396002181150) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 130306155323589) (lf 1135020364117213262) (lf 130306155323589) (lf 130306155323589)) (node (lf 909359) (lf 14765309990) (lf 909359) (lf 909359)) (lf 3539327))) (node (node (node (lf 1351813) (lf 15436144742) (lf 1351813) (lf 1351813)) (node (lf 91277957943850287122169870) (lf 837765192095219756) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 119311441748119) (lf 1130512370469748792) (lf 119311441748119) (lf 119311441748119)) (lf 136905641107641)) (node (node (lf 113810124955787) (lf 131948912263173) (lf 113810124955787) (lf 113810124955787)) (node (lf 9224227824150620029082) (lf 1135002771931168814) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1859747) (lf 82472901722126) (lf 1859747) (lf 1859747)) (lf 3195173)) (node (node (lf 1253527) (lf 138546787041308) (lf 1253527) (lf 1253527)) (node (lf 7896134315035445444742) (lf 131956697071716) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 892971) (lf 990900779739562006) (lf 892971) (lf 892971)) (lf 3490145)) (node (node (lf 1351717) (lf 9150368773764572102686) (lf 1351717) (lf 1351717)) (node (lf 5436465167) (lf 138546787336276) (lf 5436465167) (lf 5436465167)) (node (lf 132507192074417) (lf 990895284463042616) (lf 132507192074417) (lf 132507192074417)) (lf 10604290078))) (node (node (node (lf 598057) (lf 125353251864630) (lf 598057) (lf 598057)) (node (lf 8781505959233624260750) (lf 102258474139692) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 66526426865737) (lf 15235481688) (lf 66526426865737) (lf 66526426865737)) (lf 139104127525053)) (node (node (lf 1187983) (lf 783713199668314140) (lf 1187983) (lf 1187983)) (node (lf 4228309039) (lf 112162668904506) (lf 4228309039) (lf 4228309039)) (node (lf 1892455) (lf 101164599672846) (lf 1892455) (lf 1892455)) (lf 3408183)) (node (node (lf 102815008776339) (lf 1080977167783411740) (lf 102815008776339) (lf 102815008776339)) (node (lf 13490512069) (lf 138546787336246) (lf 13490512069) (lf 13490512069)) (node (lf 1958059) (lf 990896381961420826) (lf 1958059) (lf 1958059)) (lf 3506539)) (node (node (lf 1035920284480454790) (lf 927828389891850270) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 62127843434573) (lf 1080989262411497562) (lf 62127843434573) (lf 62127843434573)) (node (lf 13651122103079349665842) (lf 127555966140476) (lf 13651122103079349665842) (lf 13651122103079349665842)) (lf 360453))) (node (node (node (lf 1646761) (lf 1135019265209892940) (lf 1646761) (lf 1646761)) (node (lf 102266595197074) (lf 138546787287084) (lf 102266595197074) (lf 102266595197074)) (node (lf 139103322218701) (lf 6493947545257412608012) (lf 139103322218701) (lf 139103322218701)) (lf 3260681)) (node (node (lf 14161191059) (lf 3624239132) (lf 14161191059) (lf 14161191059)) (node (lf 1548465) (lf 131955086458956) (lf 1548465) (lf 1548465)) (node (lf 62129454243941) (lf 8559982885914686996500) (lf 62129454243941) (lf 62129454243941)) (lf 3547567)) (node (node (lf 2080595991) (lf 136347495645212) (lf 2080595991) (lf 2080595991)) (node (lf 13758980235) (lf 1080966172667232314) (lf 13758980235) (lf 13758980235)) (node (lf 8389500973) (lf 990895283120865316) (lf 8389500973) (lf 8389500973)) (lf 3424633)) (node (node (lf 15637749927) (lf 8486340030305348829214) (lf 15637749927) (lf 15637749927)) (node (lf 132505178595473) (lf 1130485979371716622) (lf 132505178595473) (lf 132505178595473)) (node (lf 2007157) (lf 127556637229126) (lf 2007157) (lf 2007157)) (lf 138547391594540)))) (node (node (node (node (lf 1335435) (lf 688135) (lf 1335435) (lf 1335435)) (node (lf 33538124849165) (lf 1080950779504443422) (lf 33538124849165) (lf 33538124849165)) (node (lf 48933972369429) (lf 1130511269615927332) (lf 48933972369429) (lf 48933972369429)) (lf 16712130775)) (node (node (lf 79174300680324) (lf 117656670388310) (lf 79174300680324) (lf 79174300680324)) (node (lf 34638710399019) (lf 837765192095285294) (lf 34638710399019) (lf 34638710399019)) (node (lf 1843297) (lf 107761535320076) (lf 1843297) (lf 1843297)) (lf 3211543)) (node (node (lf 118208171532435) (lf 15033171996) (lf 118208171532435) (lf 118208171532435)) (node (lf 1026932878649892996) (lf 15033172058) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 136904835899561) (lf 990876590483390486) (lf 136904835899561) (lf 136904835899561)) (lf 3178841)) (node (node (lf 1843359) (lf 1008893184392396830) (lf 1843359) (lf 1843359)) (node (lf 121509793800333) (lf 8486466157483194499150) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175194287) (lf 990895283926171696) (lf 16175194287) (lf 16175194287)) (lf 86863432089607))) (node (node (node (lf 319495) (lf 16643981319) (lf 319495) (lf 319495)) (node (lf 97318524477583) (lf 12482723884) (lf 97318524477583) (lf 97318524477583)) (node (lf 135804116066455) (lf 15235252284) (lf 135804116066455) (lf 135804116066455)) (lf 1121531563521802424)) (node (node (lf 7600770206283894702214) (lf 138546787336197) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1548349) (lf 9298167915131978907694) (lf 1548349) (lf 1548349)) (node (lf 107598678076773038304280612) (lf 990876589946519566) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3227943)) (node (node (lf 12416393365) (lf 102260621656092) (lf 12416393365) (lf 12416393365)) (node (lf 8486466157489704943750) (lf 136354877866086) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 811083) (lf 14765178902) (lf 811083) (lf 811083)) (lf 3424613)) (node (node (lf 1026913085091496068) (lf 113260301500446) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 114912858300559) (lf 1135033558256894036) (lf 114912858300559) (lf 114912858300559)) (node (lf 1085498367919587504) (lf 14765457464) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 927828393717252126))) (node (node (node (lf 1253511) (lf 138547391594550) (lf 1253511) (lf 1253511)) (node (lf 11216124826914795094032) (lf 102260621656108) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 136904298930391) (lf 2056412) (lf 136904298930391) (lf 136904298930391)) (lf 1139548160517701820)) (node (node (lf 11879456909) (lf 918821190502694940) (lf 11879456909) (lf 11879456909)) (node (lf 12819325103) (lf 12482986042) (lf 12819325103) (lf 12819325103)) (node (lf 108203214782563297027211302) (lf 990896381156114446) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3227961)) (node (node (lf 102265185853578) (lf 125351037141020) (lf 102265185853578) (lf 102265185853578)) (node (lf 14027399365) (lf 7600977394952135344186) (lf 14027399365) (lf 14027399365)) (node (lf 2056363) (lf 990910675612794906) (lf 2056363) (lf 2056363)) (lf 3408241)) (node (node (lf 2751782949) (lf 1008893184392478750) (lf 2751782949) (lf 2751782949)) (node (lf 62128917192781) (lf 1117024657037197402) (lf 62128917192781) (lf 62128917192781)) (node (lf 2007251) (lf 118760007204926) (lf 2007251) (lf 2007251)) (lf 112155286667269))) (node (node (node (lf 1812062219) (lf 113258758094926) (lf 1812062219) (lf 1812062219)) (node (lf 31339772698647) (lf 131948912263212) (lf 31339772698647) (lf 31339772698647)) (node (lf 138553499295948) (lf 7010510422517748121612) (lf 138553499295948) (lf 138553499295948)) (lf 3244301)) (node (node (lf 12013756563) (lf 6040158236) (lf 12013756563) (lf 12013756563)) (node (lf 4765294659) (lf 125358150811726) (lf 4765294659) (lf 4765294659)) (node (lf 66528037642341) (lf 990888684977258516) (lf 66528037642341) (lf 66528037642341)) (lf 3162439)) (node (node (lf 34636696838159) (lf 1135030259721961500) (lf 34636696838159) (lf 34636696838159)) (node (lf 44535388872717) (lf 9298167921729048674362) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175177933) (lf 104464611000356) (lf 16175177933) (lf 16175177933)) (lf 3219847)) (node (node (lf 12416589993) (lf 7896134291938117009438) (lf 12416589993) (lf 12416589993)) (node (lf 123709085556881) (lf 1130512367651176462) (lf 123709085556881) (lf 123709085556881)) (node (lf 8389566565) (lf 15571058792) (lf 8389566565) (lf 8389566565)) (lf 927837189810274350))))) (node (node (node (node (node (lf 548875) (lf 1116988373152940039) (lf 548875) (lf 548875)) (node (lf 3154485291) (lf 9298086841542593069086) (lf 3154485291) (lf 3154485291)) (node (lf 8265082710607389065360) (lf 124809334915092) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 16980549861)) (node (node (lf 10403045515) (lf 1135020364721520718) (lf 10403045515) (lf 10403045515)) (node (lf 1515577) (lf 1080989262411497516) (lf 1515577) (lf 1515577)) (node (lf 794715) (lf 990893082486964236) (lf 794715) (lf 794715)) (lf 3244303)) (node (node (lf 10182981044251920580612) (lf 138546786959388) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 8338874188302428700867) (lf 15033172052) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 128108608659657) (lf 103364025614356) (lf 128108608659657) (lf 128108608659657)) (lf 3375437)) (node (node (lf 10671579279) (lf 1080990361923141660) (lf 10671579279) (lf 10671579279)) (node (lf 12249124497688531337228) (lf 1135019264605634636) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 7584211047) (lf 96768163708966) (lf 7584211047) (lf 7584211047)) (lf 3473789))) (node (node (node (lf 7158066364012550996100) (lf 15033475168) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941189349415) (lf 8486529181489698734110) (lf 26941189349415) (lf 26941189349415)) (node (lf 1761367) (lf 15235072038) (lf 1761367) (lf 1761367)) (lf 13872496543863466164312)) (node (node (lf 43433863667727) (lf 1080981567239487574) (lf 43433863667727) (lf 43433863667727)) (node (lf 11584834534455804051482) (lf 837765194242801710) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 15101272273) (lf 14765096972) (lf 15101272273) (lf 15101272273)) (lf 3162395)) (node (node (lf 1677910037) (lf 16912449564) (lf 1677910037) (lf 1677910037)) (node (lf 118210990497987) (lf 16912449626) (lf 118210990497987) (lf 118210990497987)) (node (lf 8855486620552901755048) (lf 96767089967126) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3359067)) (node (node (lf 2886000675) (lf 6862972508620426952734) (lf 2886000675) (lf 2886000675)) (node (lf 8707800064226900869260) (lf 1117005965339344974) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 62129856913489) (lf 104465416306736) (lf 62129856913489) (lf 62129856913489)) (lf 1105948))) (node (node (node (lf 1630343) (lf 113258757996598) (lf 1630343) (lf 1630343)) (node (lf 105015105872015) (lf 737324) (lf 105015105872015) (lf 105015105872015)) (node (lf 1108004270018969750) (lf 1022435875957178438) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 2072701)) (node (node (lf 1140973581) (lf 1035953267547095140) (lf 1140973581) (lf 1140973581)) (node (lf 16980091067) (lf 14362001462) (lf 16980091067) (lf 16980091067)) (node (lf 128108474179749) (lf 990883187016384526) (lf 128108474179749) (lf 128108474179749)) (lf 3457325)) (node (node (lf 1269787) (lf 112156226453532) (lf 1269787) (lf 1269787)) (node (lf 7047028807) (lf 113255738097718) (lf 7047028807) (lf 7047028807)) (node (lf 1941731) (lf 96767358402586) (lf 1941731) (lf 1941731)) (lf 3424615)) (node (node (lf 56628540203047) (lf 125354929586206) (lf 56628540203047) (lf 56628540203047)) (node (lf 936862535504150670) (lf 1135024762163773526) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 974965) (lf 104466221613116) (lf 974965) (lf 974965)) (lf 86870344810526))) (node (node (node (lf 1384581) (lf 1135009369605242938) (lf 1384581) (lf 1384581)) (node (lf 16174686377) (lf 1026932871938015276) (lf 16174686377) (lf 16174686377)) (node (lf 136904298930329) (lf 990869992742436876) (lf 136904298930329) (lf 136904298930329)) (lf 3449251)) (node (node (lf 1204243) (lf 1008893184392282140) (lf 1204243) (lf 1204243)) (node (lf 12819341497) (lf 138550948364346) (lf 12819341497) (lf 12819341497)) (node (lf 131407143297191) (lf 990906276760911886) (lf 131407143297191) (lf 131407143297191)) (lf 3440955)) (node (node (lf 33537050976269) (lf 1026938369496236060) (lf 33537050976269) (lf 33537050976269)) (node (lf 15638143177) (lf 8265069188806141919290) (lf 15638143177) (lf 15638143177)) (node (lf 8389533805) (lf 7010510435711887654948) (lf 8389533805) (lf 8389533805)) (lf 3391859)) (node (node (lf 3825541157) (lf 7527109338470707314718) (lf 3825541157) (lf 3825541157)) (node (lf 123709085573325) (lf 9298185957018279116896) (lf 123709085573325) (lf 123709085573325)) (node (lf 2023603) (lf 114362363281476) (lf 2023603) (lf 2023603)) (lf 5637505031)))) (node (node (node (node (lf 1204357) (lf 12483338298) (lf 1204357) (lf 1204357)) (node (lf 12550791339) (lf 8265105202209998159902) (lf 12550791339) (lf 12550791339)) (node (lf 8855446076609772716176) (lf 1022420479572934678) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 8121147479)) (node (node (lf 13624369291) (lf 123154228576340) (lf 13624369291) (lf 13624369291)) (node (lf 11511308765289750265880) (lf 113261375242286) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 794655) (lf 103363488743436) (lf 794655) (lf 794655)) (lf 3178773)) (node (node (lf 10201768068) (lf 1008901980485435420) (lf 10201768068) (lf 10201768068)) (node (lf 97926681115941660810297348) (lf 16643981396) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 132506789404841) (lf 107762072190996) (lf 132506789404841) (lf 132506789404841)) (lf 3178833)) (node (node (lf 12819095695) (lf 1135039055815114780) (lf 12819095695) (lf 12819095695)) (node (lf 112713566560397) (lf 9150621000632472748108) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449927759) (lf 7231979452087373643814) (lf 7449927759) (lf 7449927759)) (lf 3408255))) (node (node (node (lf 565253) (lf 15301640199) (lf 565253) (lf 565253)) (node (lf 34637904994319) (lf 9298275992726942973982) (lf 34637904994319) (lf 34637904994319)) (node (lf 48934106488855) (lf 124809335144496) (lf 48934106488855) (lf 48934106488855)) (lf 136905775456441)) (node (node (lf 113810124972175) (lf 123154362794074) (lf 113810124972175) (lf 113810124972175)) (node (lf 103916399648923) (lf 927837186790375470) (lf 103916399648923) (lf 103916399648923)) (node (lf 1876195) (lf 990873291411587086) (lf 1876195) (lf 1876195)) (lf 3375389)) (node (node (lf 5972893717) (lf 123151745204252) (lf 5972893717) (lf 5972893717)) (node (lf 127008023060679) (lf 136354475212896) (lf 127008023060679) (lf 127008023060679)) (node (lf 909421) (lf 103364159832086) (lf 909421) (lf 909421)) (lf 3490139)) (node (node (lf 11476983971) (lf 8264925058224903012382) (lf 11476983971) (lf 11476983971)) (node (lf 1695823) (lf 1135024762163740756) (lf 1695823) (lf 1695823)) (node (lf 13577312605488510992432) (lf 118759067680816) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 9060433948))) (node (node (node (lf 335889) (lf 8926216246) (lf 335889) (lf 335889)) (node (lf 8781442908838841073806) (lf 16107044908) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 66526426882133) (lf 124809335406672) (lf 66526426882133) (lf 66526426882133)) (lf 208915598770236)) (node (node (lf 5435957261) (lf 1135033558861054054) (lf 5435957261) (lf 5435957261)) (node (lf 4228341815) (lf 15435874358) (lf 4228341815) (lf 4228341815)) (node (lf 8707908163813707907236) (lf 7674638246268285353998) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3178801)) (node (node (lf 50031738740763) (lf 1117004865827602460) (lf 50031738740763) (lf 50031738740763)) (node (lf 5973352521) (lf 123151745499190) (lf 5973352521) (lf 5973352521)) (node (lf 1958115) (lf 7969840201240773361690) (lf 1958115) (lf 1958115)) (lf 3391851)) (node (node (lf 127005338427555) (lf 138549069316126) (lf 127005338427555) (lf 127005338427555)) (node (lf 1071970524325265550) (lf 1080987063388209242) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 974899) (lf 114361826410556) (lf 974899) (lf 974899)) (lf 1080950780913909790))) (node (node (node (lf 1646737) (lf 112159112249420) (lf 1646737) (lf 1646737)) (node (lf 3959873587) (lf 6040485932) (lf 3959873587) (lf 3959873587)) (node (lf 1117015867454455960) (lf 6124994649384040972300) (lf 1117015867454455960) (lf 1117015867454455960)) (lf 3178761)) (node (node (lf 10134659219) (lf 1134993975837704220) (lf 10134659219) (lf 10134659219)) (node (lf 1564849) (lf 123158993305676) (lf 1564849) (lf 1564849)) (node (lf 9076843046387410583718) (lf 127552879132686) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3277119)) (node (node (lf 1302559) (lf 123151745499164) (lf 1302559) (lf 1302559)) (node (lf 6107553867) (lf 8265105217603160948794) (lf 6107553867) (lf 6107553867)) (node (lf 7315693645) (lf 990893084097576996) (lf 7315693645) (lf 7315693645)) (lf 3252619)) (node (node (lf 11342766245) (lf 837756398149779486) (lf 11342766245) (lf 11342766245)) (node (lf 132505178595529) (lf 1130511268005314572) (lf 132505178595529) (lf 132505178595529)) (node (lf 1859763) (lf 114362497499206) (lf 1859763) (lf 1859763)) (lf 125353251864620)))) (node (node (node (node (lf 1335431) (lf 13825515598) (lf 1335431) (lf 1335431)) (node (lf 33538393350181) (lf 9298122870339612098590) (lf 33538393350181) (lf 33538393350181)) (node (lf 14430134419) (lf 124809334931478) (lf 14430134419) (lf 14430134419)) (lf 7986798679)) (node (node (lf 80999653353768227677749252) (lf 131948912214021) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16711622809) (lf 123156980039726) (lf 16711622809) (lf 16711622809)) (node (lf 712783) (lf 104463000387596) (lf 712783) (lf 712783)) (lf 3293461)) (node (node (lf 84023517546408279848181766) (lf 688156) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 8412634141899923931268) (lf 131955757547606) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 132506789388489) (lf 118757188632596) (lf 132506789388489) (lf 132506789388489)) (lf 3375445)) (node (node (lf 1302681) (lf 918821190502809630) (lf 1302681) (lf 1302681)) (node (lf 114912724033677) (lf 963883575995449422) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449731119) (lf 990893084902883376) (lf 7449731119) (lf 7449731119)) (lf 9060433925))) (node (node (node (lf 1613957) (lf 16107217008) (lf 1613957) (lf 1613957)) (node (lf 91277957943849737030778894) (lf 95663149137964) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 119311441649815) (lf 15235219512) (lf 119311441649815) (lf 119311441649815)) (lf 136904835801273)) (node (node (lf 113811198697611) (lf 131950321729626) (lf 113811198697611) (lf 113811198697611)) (node (lf 9224227824150619963546) (lf 1008901980485795886) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1876069) (lf 6125012664882062114830) (lf 1876069) (lf 1876069)) (lf 3260709)) (node (node (lf 12416393367) (lf 918836583665713180) (lf 12416393367) (lf 12416393367)) (node (lf 8486430125394151096454) (lf 136354743648356) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 909411) (lf 108861718052886) (lf 909411) (lf 909411)) (lf 3514795)) (node (node (lf 55528357437477) (lf 10603642910) (lf 55528357437477) (lf 55528357437477)) (node (lf 43435743043599) (lf 1080987063388209236) (lf 43435743043599) (lf 43435743043599)) (node (lf 132507057856689) (lf 103366441533496) (lf 132507057856689) (lf 132507057856689)) (lf 86870344515614))) (node (node (node (lf 79791760605869320014184452) (lf 125353386082358) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1450033) (lf 112155286749228) (lf 1450033) (lf 1450033)) (node (lf 103971162662587912732344344) (lf 16846094424) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 1139548161054703836)) (node (node (lf 11879456911) (lf 10603446300) (lf 11879456911) (lf 11879456911)) (node (lf 4228309023) (lf 113262180548666) (lf 4228309023) (lf 4228309023)) (node (lf 57731273252903) (lf 7010609502809062080526) (lf 57731273252903) (lf 57731273252903)) (lf 3424567)) (node (node (lf 102815008776331) (lf 1135020364117164060) (lf 102815008776331) (lf 102815008776331)) (node (lf 14027399367) (lf 1035951066443415606) (lf 14027399367) (lf 14027399367)) (node (lf 1859787) (lf 104463939911706) (lf 1859787) (lf 1859787)) (lf 3539307)) (node (node (lf 1035923583082487942) (lf 86867056181278) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 62128917192783) (lf 1135032458745249882) (lf 62128917192783) (lf 62128917192783)) (node (lf 2023669) (lf 107764890763326) (lf 2023669) (lf 2023669)) (lf 1089580))) (node (node (node (lf 7379454317793767374980) (lf 963883579015348302) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 34638441930803) (lf 117653784674348) (lf 34638441930803) (lf 34638441930803)) (node (lf 138553499295948) (lf 990876589812301836) (lf 138553499295948) (lf 138553499295948)) (lf 3293449)) (node (node (lf 10403111059) (lf 102258474057756) (lf 10403111059) (lf 10403111059)) (node (lf 1515697) (lf 13825114190) (lf 1515697) (lf 1515697)) (node (lf 66527500755045) (lf 84672327663636) (lf 66527500755045) (lf 66527500755045)) (lf 3195205)) (node (node (lf 34636696870927) (lf 138546787336220) (lf 34636696870927) (lf 34636696870927)) (node (lf 13893198019) (lf 1135009369000984634) (lf 13893198019) (lf 13893198019)) (node (lf 7315497005) (lf 103365099356196) (lf 7315497005) (lf 7315497005)) (lf 3449251)) (node (node (lf 11879653541) (lf 8855274911780210950174) (lf 11879653541) (lf 11879653541)) (node (lf 123709085556937) (lf 1130494775464869902) (lf 123709085556937) (lf 123709085556937)) (node (lf 8389599349) (lf 14765654096) (lf 8389599349) (lf 8389599349)) (lf 11678031918)))) (node (node (node (node (lf 1597579) (lf 14362386518) (lf 1597579) (lf 1597579)) (node (lf 90673421238059478307651620) (lf 1116979577060278302) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 46734814781461) (lf 15235055652) (lf 46734814781461) (lf 46734814781461)) (lf 16577781975)) (node (node (lf 918813498284261508) (lf 117656804606038) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 34638710399003) (lf 918829986595913774) (lf 34638710399003) (lf 34638710399003)) (node (lf 6510288977) (lf 990906276626694156) (lf 6510288977) (lf 6510288977)) (lf 3227927)) (node (node (lf 711652314142883974) (lf 15301640220) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1630279) (lf 15301640282) (lf 1630279) (lf 1630279)) (node (lf 136905372803273) (lf 84672461881366) (lf 136905372803273) (lf 136905372803273)) (lf 3211609)) (node (node (lf 1843353) (lf 1026907583170314270) (lf 1843353) (lf 1843353)) (node (lf 130305886822541) (lf 9298122896727891165262) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040911055) (lf 8560136023695180660784) (lf 16040911055) (lf 16040911055)) (lf 86870478536732))) (node (node (node (lf 581639) (lf 16912449541) (lf 581639) (lf 581639)) (node (lf 131403519221927) (lf 13690830892) (lf 131403519221927) (lf 131403519221927)) (node (lf 1108004270019068102) (lf 16845865020) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 1121531562716496056)) (node (node (lf 7600842263877932630150) (lf 138547391594586) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 33539064438813) (lf 12482723894) (lf 33539064438813) (lf 33539064438813)) (node (lf 107598382910851810972958756) (lf 84671925010446) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (lf 3260711)) (node (node (lf 14563877013) (lf 1008908577555300380) (lf 14563877013) (lf 14563877013)) (node (lf 1646665) (lf 136355548954736) (lf 1646665) (lf 1646665)) (node (lf 811051) (lf 127553416003606) (lf 811051) (lf 811051)) (lf 3457381)) (node (node (lf 1026913085091496068) (lf 10603888670) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 131405666967751) (lf 1135039055815114836) (lf 131405666967751) (lf 131405666967751)) (node (lf 8892402629997261095088) (lf 7231979464182001549372) (lf 8892402629997261095088) (lf 8892402629997261095088)) (lf 963857187447488517))) (node (node (node (lf 1384583) (lf 918836587491065914) (lf 1384583) (lf 1384583)) (node (lf 11216124826914660876304) (lf 1008908577555300396) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 123709622509721) (lf 15571116136) (lf 123709622509721) (lf 123709622509721)) (lf 9335178535360133824700)) (node (node (lf 14026940557) (lf 927828389891653660) (lf 14026940557) (lf 14026940557)) (node (lf 12819325087) (lf 123157785346106) (lf 12819325087) (lf 12819325087)) (node (lf 131407277777095) (lf 104463134605326) (lf 131407277777095) (lf 131407277777095)) (lf 3277113)) (node (node (lf 102264984453258) (lf 131948912214044) (lf 102264984453258) (lf 102264984453258)) (node (lf 14564270277) (lf 7896125300132025040954) (lf 14564270277) (lf 14564270277)) (node (lf 1663147) (lf 118757591285786) (lf 1663147) (lf 1663147)) (lf 3441009)) (node (node (lf 3288670247) (lf 1026907583170396190) (lf 3288670247) (lf 3288670247)) (node (lf 62127843418129) (lf 1135039055815114842) (lf 62127843418129) (lf 62127843418129)) (node (lf 2007219) (lf 14765506622) (lf 2007219) (lf 2007219)) (lf 112159112134700))) (node (node (node (lf 9597722763) (lf 1008919575154917454) (lf 9597722763) (lf 9597722763)) (node (lf 34638307680295) (lf 136347495645228) (lf 34638307680295) (lf 34638307680295)) (node (lf 16913244364) (lf 7231871351402665394188) (lf 16913244364) (lf 16913244364)) (lf 3260685)) (node (node (lf 14161240211) (lf 123151745122332) (lf 14161240211) (lf 14161240211)) (node (lf 13356277955) (lf 131955220676686) (lf 13356277955) (lf 13356277955)) (node (lf 66528037642281) (lf 96766955749396) (lf 66528037642281) (lf 66528037642281)) (lf 3211591)) (node (node (lf 2080563215) (lf 1035953265466703900) (lf 2080563215) (lf 2080563215)) (node (lf 12249124497688531386436) (lf 927853679062138956) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16980484325) (lf 114360215797796) (lf 16980484325) (lf 16980484325)) (lf 3375485)) (node (node (lf 15637815465) (lf 927828390697353246) (lf 15637815465) (lf 15637815465)) (node (lf 132505178579089) (lf 1022431474152505358) (lf 132505178579089) (lf 132505178579089)) (lf 8389566549) (lf 963865986829303854))))))
set_option maxRecDepth 524288 in
private def p23621 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xdc0a2850b09e62ce4255855b0aa219142e083a70e8e15b42fe82650ff61f9643087e510d6225444682c1041216341b68e748ff717f4322865110e6217c3ef886f0ff6184c160841305a2389413788428ca317f42b68031006a00dc255830b09762fbc60e873d0eee1e14328874f843a1f5a3a3c257095622fc43388cf10ea184c2c682650ade0db43fa880904120b442a187510e9e1ddc3c187470d9219cc11a831f092602941e488868ce7163426c45d98ede19cc02b455d87c63aa402b44038bb2178475681450a42154420185c10aba21da5fbc13700ed21de63087fd0c791c7638e869b8ef61a6a423c46700ed1ff60a08c448abb15442ad8041008e0f242ae86370ffa21dc42347678f061d9c2ea487798a631341d98c04908f17ac02180470bc2111443b8c57085e31323fec043183115762ad80410aa2011c1e480430aba30643fe827d18711ff60228c288abb214424988468807051475684030bc217643fe863d0b7238a462b8c330bd617842ae855100860104022804718323014614824f189a1114116842f0ffd2fd638f86918efa1a423fec7fd0807100c1ff8eae8ffb18dc2dc85210aba154475f846707e2117475a8e3b00860104022824f17ee2ff46068bf5182608b41dc87fc97fb01046118c0b17f9308e5fb8c23181710c46054c23808a15442ae8041049e30ac7618c34981721dc249889e97ef0114020804317ee302c6118431077221da75fceaf07d23afc2a880410aba01141278043187230cc60c8c0518523b0e13e822d0ff13b0607481129d7f01dc2318ebb1d7b121c248849317313aee75d8ba1092e2f0275dc48b091a2e5a75cc22504b93ade09c811e9d6b119c758c40300ed1b5e3bb86d68ed31ddc3b485d48e431dbc39046838ef61a0a33dc77d0cf52f2e2488bca98c3050c622c0e100ed051659c8ead0aa216f42dd8145006a00dc6308c210972311241ac2c10fad051607285d90bc218ec0fe81450bd2154403b8e43008e13b441a8c611852135c6264b399d5a17a42f085510bb23ac459c85150b7a16ec265863b099a07f4072803700ee005c0fe81ba9d5b17842a885d90a3e16ec1b1863896733ab43228b389d67038c03b4eb19d5a19140a28515167330fc59c8ae10582292a0a2c5e10bb218e40a2863a9d5f11dc62e46d59c0a1b52756c645059119d602b86750e453aa675486729d571c84754c76f0e213a9e06c807682bb051403b415b82ba006c0ad4ea584d2099c03b4e718b3a094237ac27304e239c2376c6ed0dea1cc2751c0e500ed38be0a68e2e9d431bd437646d98db239663b1874895cb0b3c72c46e58dca2b923c5c78b0dc6173e33185cf05493a7e70d877e9c2f191470b4e9d858e196a190c32109b1385e70b82b28cb315ec32c4e9b812a0c2c1c24e9986e20e8a70ac36100ed196e322865b0cba177c70a46a78ef61a9a74bc67500ad1b763b786dc8dc31ccc3704e9589ca14a2336c66d0d853a4e2be85ba9d23050414c4e8f8b3a17023a9c7530a853a362ce824c8f0317fc58746658cca1e02745c645041e0b7415b4e89841e1582743c5ef04e209cc73885609d0b02e41e547278f1a1c9a39ac06f00e6068a335c66b0e6938062ba8e00888f121c5924441888e17942204e838b2a185416a86629d030de41bb80269cff19243348e7d8c26163433144dd895a137273dc4b10b3e0ccc30f84f09cf307d40f784cc9cef12c425a81d28e9b19b43a685429ceb1944739c5430efe1e343a6472f8cd61cba394c7830e51273624a89cc9ce30dd41b980269cdf008c0ac4e6d9cbe1e42735c4b3096a009a385c7630e1539a623a85830cb9399e336878b0cc53996292875a9cc716243314e6183620762569c0b9041e0b8c12846e5859e2b4a334ce4f0f150ede25686e50dd2199433486c90e8a1d4c11b84dd076e150a365c6cb1cbf1ddc3a34e5d840e096c1194e5b8a861cb43b187529cb309bc1524e57841609bc1564e558a9e151430384cc9ca71c9c3c687069ca31c9c727c78d0efd39363b186cc8ceb1d6433a4e4b85fe0cda11fc04509c208fc0e941bd806a07bc0de40f581ea03cc2f9410f8066043a724c5e70be210fa71ec4e506b638f20dec1a90379391e2cf8e4586e2158271ec0451c79390e02281f300ed042607881089c8307a41464e3f80de01b402d8e3d83aa009419c4e3b808e0d6c03b409d8062027271cc2ed05ee369a35ac77d0d6938d60228e349c6f07bc02281a903a938d60ea801100ed38ce02281f103ad1bf63bd86fc87ef0fdc03b4e318cda1dfc3284e2f855638b62e984729c57190c2bf86070cb138a614a829700ed389e1b280769c4b3894328877f0cda1b8c3b282a50a7e1752712c5310a6a17541528e238ed21ddc3734e2181de0432333c30b0c02025425584c10e7a199c362c6c50e12387e111854107091d5638685430cd61d525ecc48717b138762d183ce9c371e343714e1984de1854156840b9c0e198a202c40500de102a70bc5df0cb1088e2bb82229c2b153415947178e4e104c185866d0e2e108a709c4af0995384634f876f0d0d383e16981491c1b0afc10482a89c170d7c31c4e098c86196a703c78f1c0b1e0c3724223812a088a701c6430cb11c3e341877b0e1d38062ca82070cc6150c3c787830e9d37fe17f83550c0a0c62292c78d0f15148e29180750a49) (q (ReplayFast.packedGroup 6 0x397633287729caf04dc08f4e4f80460cda725c1a11c5138f610085269c6317e427b86289c5f0944129820d03a9389609e810a9c47083c1594e2181ea042a70cc6770da609723bac56f0ee937fe728864a9b8b15d43254dbf83da07843b24d8f822a1a6c3374d678c0e384a6b2c5830cad348604380bc99830f9c1b883c484c7098c130807698ff15cc3244c7b858e38aa637c5831c052fbe07181a28ffb07dc0e1478d8c0618ea3c1c1ff0a4d1df607b811e8ef719dc369825e8eef110421f8417023d1dd618584ba8edf07fc29543c78aa60f1a3b6c2ff0671157601f855c81170104045461786da38ba190c6170641199e2bb86668ed70b3c70c4765895a2fba366c5e50d991d8e01d8ec08ce712b4339476183fa1ff23acc58b1cb91d461668e56897712ac25d41038056040a26cc4ad09b106e601681b8861b00bc186430f805e0c3a04dc0290135025e0148096813300a404c411580760452089c03b0225045e01d8116822300ec08841078056041a054c039015102ae01c80aa815b00e405641cb807a072a0e4c03d039104160158104864700fc1914325807e0c9226dc4ad09b51cee3c1873a8e871e343a847378f1a1d0a37cc7590df11afe3ac86be8d6f1d6435b467f8eb219fa368c7590da11a263ac86888e271d6438947038eb21c0a35ec76f0d791a7e3b7869e8d271dbc34947018ede1c0238dc7370e351c3639b870c8d671cdc35947538ec61d4a3a5c7630ec11cf63bb87748e331ddc38c46fb8eee1cf2379c6f30df51c9637987248e2b1bcc38a47058de61c12399c7330e951bc639986f08da71ccc36946b98e661ae237bc77d0ded1aa63be86a88d771dec35d45d58eda17523abc76b0ba91d463b285d48a871d5c2a146798ea2150a02bc67900ad19de33b80568ce319c402b466f8cde015a25ec4ab097912fe25584be898312ac2604305808e0c121ddc0470775315e0218eb6909f0fa442747478afa1d1a0a2c64302891966321865898a70114730423f83e208fa626c0dd013931162578e789873011c7254ad38b462b4a61ac6431cd130ae0fa8e3c821300cc0844c29810202720e8c04503a1074e02281d283ab01140ea41d9808a076219cc04706710cf6023833c866f011c19b4335808e0cd219dc0470675075e02281d68577191415d40a1806202820d9c4b503650c1e2598306821b00cc08640bf808202fa061c041018513c625884f0984700cc710412180860482091c0430245049602181248183010406040bb808202ea05ec0410179027e018809e814700c4051410b8066042a08fc043023d133625784cc89a312bc26844ef896213ba276c4b109d913ae25884ea837700d40dd41c3806a070a0dfc035037d070601a81c0862f00dc18b4315806e0c5218dc03706350c6601b8318863b00dc18e42b38c8a0aca15ac64505690ade32282b68573191415c44cf895e133a269c4af09a5197e321865e8cbb190c32e46578c86195a1dec0410779100e2bc84029843011473b4c1d806e37fa60cc21b042e31ea2aec0d106861572045c0bb0112022c2b04c139b6636bc3128d9897fb17cc0808bfc981b156410982110be6302e20a8417004d2ff62ac8557012239aa5f7c58d09b50ef606c83bd17dd0eee1dd8305860a0cda5f9c5db0bc618e25f7c08b0179093e0208045049d2ce6467848f090e2882467cbd1092a2892462c047088122fe66f822d1b2519064468640912b187422185dd0c7922362468887890e2ea2320cbad09262f4231fc63f0bae1902423c465108d21ce09c81370c79213e2cd837107951d26009801502b11d1e2cd83e90b810fd62cd83f50b810166034806700c6019442080590996142c3a4874700b2210401b84030fae20b4031806700ca132c28580690e92203c40582cf109d21862928738909f15d42fe880f041220cc2c6878a8e9309942ce820f05ba38d412646e3895a164430c874880b3210402c803708061d1c3fb882d101e15b42fe820b05a21b8a41ac20910c11d260e384da8e8f20d440746e38b2a1e2a336c66d0dc51b362ee84350c79016602c8067002207443a3803708061b34405805900ce00440e88031006a00dc3eb86150fee20b44198595040e0b5425581c71b1e359c63e84b90432136c365c6cb04651b3602c8067002201940e88747006a00c4031800f001a0b7c05d811f109e1b343eb87f70f6a20cc0e387491a4205fc6604749843a31bc0bf8c628d9b00dc201882d00ce004402c803503a21d1c30a82cb0ada17f43eb87f7106616540e388730d9a1d8c3c3864a8d9b081c2558031006e1b343a4823309b6086425c8c7e90eb17f42b6864a909f0b7c3db8495109d1d1e258874690e70bac6b246c78ec61b1a438c59b07e20f321dbc5910c32071c1db47478a16186c3a3486f8b360fc42e0486b8a1621a62cc85bc8f17192c727878a90cf371425c8dbe90c30a9471886e290bf082c16682a49087393437448099c4617523fdc59b07e216ea3a3c59909d9194630e845d0c71132e2ce82650b79100e25786050a2a132a0a2c403028a2ce43a385b90ca20fa440487e58fc2124c3f546518a161fec32888bf0fca0fc424988868fcb121c46246518ade13cc25586450bfa19443f24809806200d4404473f8ec61cfa404cc33184208645f947fb90de121c43883f1092621a23a3c4030062) (ReplayFast.packedGroup 6 0x330c010849f09720004210810d1961000600080490096115c18786f90e4510f621d803d199200fc6728c2b19de10f467584e900e601d41aa81250246338401080ef03aa32c4273842111322224228819d112113a621e8ceb007e339401e8cc9185633bc2748135024513a621d803f19ca008c01080ef067232c42738137807a332409b8cd50c4a20f2273c03f19ca00f466484e70bae30743028fb319c2330c21084b9112510f601f8ce5007a33246158cef087604e41ac846b183a181467081bd198612e4417443b807a332401f8ce5180a300c21d8139086e0d6409180231eb613a419c443b807a332421d81f303ea18fc66a8ceb19de18940f88c03180a00fc6728e3f19be04d442d8799087a3d6c08f819d059e0b544608865100e123456988848f3300f4664843b03e607d431f8cd519d633bc3128899026a0494454819d089a228a21dcc03180a00fc672803d199204d43cc8cd50876048c0108f5b09d2075221dc03d199200fc6728c05180610ec0d881d51f6e04da71fc135031a049408f80f908751e6609a803d199200fc6728c0518061e6471f843d1eb6066408f4e3f824638fc2748f5a8f3304d401e8cc9007e33946028c030f32075401081b10876048a3cccceb007a332401f8ce50086301460184e509d23edc6778f5b0c4a048c3cc832f00ed10ee21d843d0be53ee60f981d4914733ac01e8cc9007e33944518891089e23047db876d19c21084658813381de04cc0914fb789ca13a431c4fb5835206ea6c1c2311b0513be0f881ff09dd3ece0df81bd03f613b27d8c27104220aca7d7c4f11d5a13aa7d6c4d303f6384a7d5c13f02113dc62fc8f709f5303547304fa7808601040ca4fa58b863e8e17b863e9f4338a403b85210c7d3e7e30a86629f3b0dc41f48ec28d5b1a2435645c59d4a170e2e285450b850c8625683209f37180c32c4f99826a048272ec6491cba189a7cbc3331dfe3e4422484f118ae07d401081d09f2b0c7c1e883c49f271cdc3bf4f918666187c21f4f8f89f216b27c6c3d109e616b27b5cf6b121a243a7c5c4fd0c4d3e2627e86289c8f12c47234f878f221cf43134f858cc614ec1524f838a0616642dd4f818c4a108a3abc7530ead24364868495033a23527bfc73f0e593df617b863c9ef71c343a04e0b863a0d847054f7983f6070a7bbc20911e13dd627982570b5d3d962c4860b09fa3d943314e9987ce3a627b6cf6d0f2528de2b3864f0c920b142ff8a369ee7179c15c473b8e761d72792cf250f213dc627e84ba9edf13d425d4f6d8e9616ba7b5c48712193da62b386489ecf121c5534f659cca16b27b1c5ff0c913d865ec8be89ebf101420780d9079d03ee07c80fb1ebb18cc31685f28233008400d81191e453d6e07d80f90be53d6603f80d301393d5e191868d8e0a1a327aac20d039e16841264f538042062c7694f5188423d3e0748106875b15142a983a6874b0eb42a583a487230e841c885609e9b09c410882b88d83040c14686e10d2d04de09b81f30531072e26b81cb064a1c143604e4586320c542c08e44898700a4067866e872b130c1ca83169e9715342af83a89e93050406a8e149e8f15e429443cd8e0a1a921e3c3c707993d16072840e9e870e642074f4181be1032004c1110012072279fc5450aa60ea269dc4311a7511b60a1846c9e7b01d4036840c87170e2c1cd856081fb03f42f94f3b81d204120d6c1ad037d1ae60f781d08d03131c296405380a6014402a81b90d721a5c3408f398206000c04b4f37886e048a79ac42708d13cce040809e9e6301e405580990cf61a12797c1031e22044a796c07f01a602f22e7c5251c36173a795c5cd0ea61ba43c985ce8b9b17342e88f298cc6381e70382a49e1f3a047874e15806e3852793c4c706393c9639e86288e6714bc331467780fa02aa280c6770e661402791cc0b08853c862f385f108851db61aa876c9e3f1cf43c84f1d834a06e278dc13f021d3c660a1846900de068a78bc0db01453c5609a81249e27040c788c6910d393c3e2cf85609e1b034c0514f0b8a9a0ae2784c2c51b8b17fc6e24ef78ade3bda783c67f0d293c161b683849e071c9c3574c0d81fe106400f815896d330341594b6396d20f4c5b14f01836a0c242694eff8b3e187c19984ea9dfb0d9c2964efb8bfe193277cc60d0ed12a1e2b68575150d3bde18584c09deb2bd41e98afe855f0abc2f94ef3981a0ae2778c3e706e23b0e2cf8ec2988b18146224eef80fe009a776c5750c913bae2fb86489dd304cc08f4e6d9cda1b8a773c61f09d91b6630c81c70dc61b641414ee5895a18643b44ee384260ada770c4f309d93b7e2ec86869dbb01d4038846e9db709bc1534ed9827204925a0cb4105862b8a76bc1f303ad3b56036807103453b4e09a811e9da31a443384ecf80d611ba766c5330c913b2e3c786650c913b262b685fd0c91030e04480c29d8f020c04e4ec5828201da622c61b18893b0e19983c49d8317cc18183149d6b0b747114c458a0a13ac27785450b42311475a81d08cd319a43254ebf8b4213aa75bc1ad03751c6e38d87889d6b06a42664d6588ea3592757c4650a2218e2756c1f503a1278e4f1849516a53aa618f83c49cf317fc63f46f3861a1bcc02b4e778afe181c32b4e7586b20d6c31c4e698c4e1cdc3b843138b020c4c7094d678afe359a730c0870175))) (q (ReplayFast.packedGroup 6 0x416e29584cc89c307bc2708e54a0b33eb403a83610376133282bc4130ecd3eb62698fad03753a162be859b06e2213c1e28f5900920e9a30bc5a31d090b8e10782e30575150e1b685430ea63a843968616a0ab020405050539afa087464b44bd8e7e1d2c25e82170b5d3dd62d0824d1eea13b2057c0af078d414604482b887fb095c2e143f787fa0fda47cc2c3058223e2824d04b1e993c9627e8f250df11b2e0e386cb20913db62c485650df213f47b6504d89ee1b8a825c01d00420562716c59504160b443a986e90e5a38b41564f1f9e3e1be2334c6690cc53ac62008eb09417282c24a8bb2a09313d43714f0f89623c3a779c6451de52da63228b68a07b159c82550378ace4122379c3410de51b0609686c083970d1c0e5440b8c2a102a817c06b02113f461a7902e8ceb05c47e844e98cea13a208cc06502313ba60778ee88b9b14dc2e6500184de41327cfc5891f3d3ace0218eb29faf04b47e34631819618c27e9c0cb1fa513860fa84e09f930d547eb4f8382563f22798c0c71e613d261008f489ea304ac7a84eaf8c363aba718c60d1c613dc61ad9036872b0d941ca43bf86b60efa340c1fb0d013c760fa90009b7f077478e458f8aca3dc2190c58f06412f8e2bc8f82950f184c6df47658ace2a1a3b1c6130ec91b3e09387628ce7184c339425d819209745f186ce81a7034c81e400180720002024c3550091330e0698cc28a930d7c44c43bb86ae0eea0a2c549028930e61aa8c38a09f168c05c825488170b3c2058ae4a09b082416782a4a0973b2c7cf50498cd23e7a5fac12f17e90c4e28b83128a5f14bc29a8f28a08f0d9c237415d83fa0572822c1f70375410e0ff852ca01f0c548078318a0830d3c068866ea07f037c051503d80fe3cb42d180ba887b10ac24f903d087a115a81ec42b07620c8a81dc03b0256176281cc605099940de2728336a06b152c1e5503388ba1102818c5a307913c9e1b08f26a05f127c1da83e0a007400c085502d81ba30a2387c70f07c108fe00e823f0105389e2aa855f079d023e0ff8e26811b023c046856089bf038c20743bf89be0efc19b46b983521ae2815c0d9080d40a62cd8371204f15f42b050258ae60db41bf4eb3826a3aca36ac26f050a1b54152423b8afa0dc4427823b2047035c045502186d60dfa80fc6031ac940162ee85e50c791b36220861d0d9a10fa7e8cfd101da4012129c6830d3602ac00181108497094c2aa824a8cbf15fc32f501d8f0e1cfc2604f6f8aca3dba80dc0d51a4140661328e70a02f036c614501584161daa809c09d07491a9e0a986a70d1d3d0e0748f429fbf0d2417e83b11fbd3cee0938f3a8e473a5c3918458a0230c547fa8301078903f607f80fca01f16042664ff185fa3fc2806c1a50391402e01783491d2d18d61ac80768c6301f47e940f58c6218d407a4edf9dbe19da804c4a3200f050c23750059c220442270c4e103a61674295500380360272800c4e503a93ffe0b08ff29ffb0d8418c4ffb86b60ce27fcc0db073a027a7fbc0db01393fd617f835506293fce03d80989fe30d0c1914fef840201da7f6c12903da04441488fc18dc21a8a7a1c1271f823d0a7f5c54b079d3fa6063837d076a3cc27f3c079018e02aa7f2c5150af216f27f1c35906693f8607b81229fbf10c41914fdd83f638ea009c00d002601da7edc34307620f827ecc301062d1bce01f82fd0de53f5e17f876d066a3f562cf84ec8107020c04285609f6b08c405441ef83de3ed27e9c3b301553f460b886769e6f00ac79b4193832639827e7c8df092623927e6c03101b601da7e5c3030635090e2bc87fa847708ec12185609f9310bc0894fc781d6040a340c3610d012fd60828bf508ad3f1600f80be827f04fc0854fc3840207e42664fc19e2204127dfc40d080e3ef62be83aa9c4f03947134fbb86ba0e4c18a4fb780fa02a27d9c12d02053d960938f4381d204425c7c4f5171d3ce625784b1166f2ccc59b84f916693cde74b869502093a56069807f017539d674b86250dbe0a4a71fc07b012d2ffe06880c917fd2cf659f8b3c9c6f036403f8399013d19c62ec86710cfa1a4479c4ceb8026016c04f4ce18bb6380a661c07f017d32c63508112910b221462f4c378aca3d92442c4af09622212615c13b021d301635986ea9313044c38e845681e303c40864885910a26244bfc4f909fa25fa59fc4f5167d300e0638e9697c71a0c054481d895e12d440e4b6f96de2f8c27e8be896df13dc27c8be4931b317c62a8625186d262625784b1130e13dc4c048c1855622a62a084729147310c2108c54913312bc259831891271e8c3d3807691230e4c444c35d062d201e0198806910b12bc25888659306263427a8988827b04f4087485b86ba037c1cb840e907b037c7a1482f8bc6176c73a481d83f206fa403c0f1010239aa3ccc07300e2149a153c7311d420a9a32fc6070cbd1be62c4860b0cc519d6248848716dd13a65b6848b16e1012e1ad804a800300ec0008cb489cf19d422b44c58a8a1534128443d8e061c8a21dc1b104e90c3e09c8f36826f0d642354001887600fc672843d086e33ac000830f19c2307402484c5026e33ba187cc23196200fc672843d086e33ac210881c809707d474a404985fe0c62000c03f19ca10f421b8ceb084e00f46648075065e0d6c1ab83551c6e07546778ce919c2) (q (ReplayFast.packedGroup 6 0x1dac0a689788a0f0a8456f8bcf092a288c167826f040a190c5a484af0c0e15fc86a8be9092612445d58bc90b3e0a8c30f8eff0666141c7d784f1004a1ae40d78e4509a52d2615085fb15be182c5e78be5082609bc25587690e561b9c16788a912f52d1615f900092f325ec4bc8745a1f21be2150cacb0c1608141508adf0bf61d1471582bd04de2cac58e8a49095a104c40490008e8b2b7c137860b054217ec3a28b2b163a2ca45778a49082615c41b6820921ed1d1656f82a104de2cac58e90d1165242043a3874504ca413454b4b158412102a141c1c70dce1b5c14142a195960a84330cb1509222c72150cadf059e166425882050af6190c30f866121a23bfc199850309e23ebc7ce81af0ac20da430585fb152e2c745778b29082615bc25582a08cc3198415190d08cc308142bd859904ca170456f82cf14020fa43308aa5892a2712330ca1912de056c23c81491aa90a8e05c8f44840b434c10285fb059e2d6c5a7841305a20b4c2498aa513ba12443308b491dca2d3405c87870f0a1dfc7a2874b0e4e2d5c77c82a320c241c42998369168a185c1f483d11f1e2d62772d0eb125d3a4e3c387851cb21cf48854e7387d23a4a102c4e91686434c16a8aa905ae27c45be86110bf62dc486684130cc202e47a28b79095a08145bd856709f219243c2873d1dca09dc31442058b460994427825116c208141b685731ce631fa7a2c5a31dfe0ccc70e8e27078e0dc4128836504ca3d12885c5a704f2427a08dc11b208d43c616190f121d544262659107849607d4717474d8af21d3281ec589207922a60a688a905593a7e5b8826f169d106e2fd84fd0835371610482c11b8a3a7c1524d4586d63512882c1f503ad1d9e0e3909e8e671d9c3b4878f0f0a1cca26cc4f909b1440e13287469d0b0fa474242ab857e08242b582aaa20312c42918c5ea1ff0d5c20743fd812a0c2c2b8873f0e161b1c3ba8387044213cc1e883fca1fb0f44707c2651d1d30160a48e0f180a05aa794c2d10b2a082c79450fb89fa15942c487930e96292454b825b0b5d43e627e84ab0c1617ec3c987910e7e1cf420d8768a1ef12b42c68756a1eb15ec32e474d8a0616f22cbc59706d61d32879c16f16711cce3998648a1e31dfc2928e1b1f0943be3248575149143b627b876289bb163426e4a0f8922283a766c7290cca3b3483050eb858619326e2c2c11b89416e0dd905920b543a682c90b500ed1d963b28648a1cb439457750e79ba237543128db6a1cb2cb41ea8afaa1c715ec32b50e186ba0f12795c3330c3e167c7d74e2d86663eba150c20b0b2a38b479582a10ead218637c886121252f0624c8bc0a1bf34646fd84211bd1437656f8b1d04de436e20985cca1b311ec6de50b19c0a42c2620c5950cc509062d1823b04823102733ce670efd435e37390d68b9b17342ea87691d42435e3c88f84a1ab39f4840878e8b9b14fc2e64a019402126c24a8ba0a1a711ec6ef50d1963a433e2498afa940328642498a009d13167474450cd96e2124c5b350cb9ba2372c2108d06933b267424a8a78813701e4063809a915f22bc2498880a1930d7c23750c786b6110211dc23b0e8d43162be8037006242fc45690c3892621fa120c7470482213a860ccdb02fe34ba858d0b10ecd41de2be83e920ed42fe1f48f1386e20e9a07ec0e9024e3c4a046c08d01f942f60a68f7ea117411c1b3908aa1770d7c18e50b98eaa408285bc6070afe134a85ac037006a134a045c0d50115108e38c84229f031dd41858f80a1670fc430b4ef9895a3be2839c3530e450aae83982aaa16314fc2e882a4a15f18147d650ad86a21762855c3e720d542a630d84eaa14f1b44350458f829a0dba20dc6270836163a2a0ce1b0e4e104c0a68540a14b011402384f0a147072435f86a099fb161c67e50a18d52054272bce5708851d660e38758a13f161c27c860d09b53c4e7898110a13b00ac01784248b4f13e430686288ad309b415d437f86161804255836d0ad21cfc38587530eea169c1bf509b8ae212ea84ccf7b1e09425e0a690910ddb1bb41544311804a0c447d650958e5238142a0c4730a820aa2307c5fb0c1d42062fd9080a1270c2c2c75091829a41c2460c7271c362302847c5a3078903f607e815ea11b01cc845c0710a593c0e8388f0302d5422683f90878dce4216239853d0ed1420e209814d20fe41c2770ce4d0e9608cc2d781c51dc119e637d8678a10312b43069056a0ff1cac39887691d4214fc156507d86be0c521b7c41306de11ca72dc36d1cb541ee181907986c20c5283bc371075141d6185873aa0e717443a94221812a15dc1104e5b9cb641c26a2c5770ea515761d8855c99fb13e42d74c81841e0ada1cfccfd1a8a0584640438f871e0e7c2b05071882641be1b684728e77159427e858f0e7616ba836c7430e7141ae1b88616a0d3037405150678a8a154c1d1430186020c6a832c35f06313a662c18e989eff18042b284fd08260c2c1b684bb1efe11ca2c5c58b0b5d39be30d84ec9a033eb482c83148e2b007c737462b86020c52282c0570e2a0f82266c6050a0a311426684d106aa0bfc2c083148c1f183c227862a8eb734046a48161190d1cde39b875a9a43093412585a31a41418e09c8120a0c3104c2394e559c92315c224476f8c0e15fc82c876f208a395282fc27120960aea82ec0870495) (ReplayFast.packedGroup 6 0x14d430885fb0c9a1d3429f83f104de1d447948aba8e9b0b3c76d9001029a2a0229fc26f0dce1bac39785351752126c3a642238bf60af41678611044614fc43f878f0df225cc24a819d11d521fe167826f1c0a42c4800841311f914fe2fd82cf0c2209bc43f86e70dd63a8439787950df22c8c29ac413029a4212111c57b044612f617a886e8447088c1c2c9150926246a111c2bd0af60b3c29f865308ea12f445486e90dd61c2c363872f0446124c8488ae88447291c57c8aed041202542bb822306d63c041c244bd859e12f437387091db64004572814d14f629ac29a820b1472298c707830b07a2408225ec5fb0c2212f229fc2cf0a7e22a676d9001029a05240ce899a8a7f39dc2fd861104de1b9c29f84ab0ed2104c57c849b110306744e1453f963e124c57e44bd859e09bc29f87690826291c58f84bd15d914fe255853f163e425c578487f859e3b6c800814d148d19363088372883708243268b4486e709bc167852f0c960dcc20d476f8b12102a399c54b0aa616f2336c06d00d60a62326c66d044114ee2be8e0e8a6f1384399853716da126429d45378c9a2ddc29b8b750bf606744f78a5d127a2ddc2ba82c51cfe374c24d8b7308fe3e745b2476587f6170a399c61109c217ec399826f059e43c46e288fc8ea3383c2bc857d15022f5c5c382bf097913ae286861f0b320cbc27547338e661d360ce8a208e6725dc0b7814902b6354c15f8a808e572a045a289768cbf165480a45378a6e193616b853b833a27ba29bc5fb207913861028aca84831cf42fd84ab048112f65a2820907fa1ba220dc52f0cd10e36209838c86e71dfc29d8e1b15c90ba60a58d60854341fc84388a88483106c3b442058482081416f837284830ba43088205059617ec1208adf04de0dcc17084bd040a0b2c487897905423ca225ec26f163a2a5c209814d21121d421b9caa516390b964f8849516e10a8615e8e2a84831844102824105c22a5c283878f1c0a247456f8751029a2c72120c2e90c86184410282cb0bf60b94500824108f20a8487a42e9840a0ba41b982df119e081416585fb207a2f3c24a8a2286e70ba410282cb06e62df44be8bed0df21e3c7028b4515090dce2fd820505961844174837304de12f2174c20509c20b7c16e82e90bf6193429b88ce8c9b18443bf85250a0e1d9455b453798fe3bb453244e189c22f441748611040a0b2c2fd85370efe149470d896f16e23a7c32f453798fe19344a482c316c10ba63088205059617ec174872b05ba0b7c5f4853712fa052c512472b85d2138630882050bf61cac5be84e117951cae20982cb071a125413789f105c21d32174cbd1040a0ba416e86110bf62adc283878f0cca3bb453c42e98e56081439982e90e8e0b8450c849b17411cce399872b8c222dc45e88e9f0e551d3655485070f1e19947768a5e8e6708141708b7117a2286423d896f02b60b0c0a48d508e572adc4b782c31e51197e1618f848ba3166c11d45698c3e38b229bc41317ca0e342388495133a174470089ae8a6316643a644e184de184410282cb0bf62f44879841321aa28945f582e1157a141c3c8876909562f9c2818eff0c8112f681e838d08262f3a1c6c7330a6214dc733864886e740f45bd43118b1240da10bc4fd097908165658623040a15a410b82c71f620dcc303857f0cbe0e3415b82b50aaa084c2f3827308f242d4188872a871b08142b482c706e6197c3b7826d08f2051c1028623042e0dcc1c68b2d0c2217ec270815717921be43c78b1d10531ca420984730a7a415a3b7c2050ad20b1c1b9865f0566084c23c84e1840a0b1c1b9857f0c0e42d47d88311163a12544e281551052009a1c6c2c71f62197c322820f1d163ad413984790afe181c7d69059095e0e342b085a10ede138482e8bcc86e7081410b8373165a2a5c308850721f62ca21b9c205058e3ec410b8e8b1d6a051c2f78273165a0dcc58e8aef1efe2ca21b9c20f0c8a160c58e8495138a055c24983730ac2168c57d437386e20dcc440887f004d085e1638fb10af638ac70b81c10426083c54b82d51b8e35f45249053042e31346d34765892a26ba2b4c56908f6377c16a8a968e573b945e64569963a184410285fb08f615a462c8bab08263a2c75a814704da1da4395878520e243bc5c445698ad212bc58e847b0c2208142fd858118b21d945d5c47b1bbe0b5c4e28b31040a11ec62c8ddf082618442fd849321de1e143b4827715f643641788ad28ecb083c20986451d163ad40a3826d0ed21cac3c2849308e614cc1b486490ac2168c5d6456988f6081410785691d0e2eac5244569963a11ec102820f082618442fd8ddf18b22cc43b28ecd0f0a051c2b487689d9b104c30885fb1d9a1d943b987850ed209dc5948f8916593a1e58e847b040a083c20986450bf609942ce857d218a09441278f5920ee28047a28e8705753d161078645028e021c0aa8e6b0ac20da4239872f0f1243bc5984ee5a14a009a5f4cbe516710c1e198830697cb125476689af0f1e141a5e6c581216a416c188805f004d2f2616b82d5135d2eae132859d049a09446d881bd1e1a36045adc219194d2d5e0a081a2969b00dc01883aa969311bc222450785aa3102102cacb0c162b7c2fd82cf040a0a8615e90dc840b08147158adf04de141c16786f921f21e3c2c4860b054217ec5e690570a7e)))) (q (q (ReplayFast.packedGroup 6 0x159c7b1411b9dfe3e4408d82229497167c7cb4a39a0e2394473c403d807e00f426e4a25891e286a198c3310891288e3068e690ec52846306856709f239724fac567213e3e4c32449af927a0814496499d8a2a170a19cc35906712626106824c92fb0d947f746bd92fa2dcc0ce86bc930b050c03b835906c60f1a4bec9f5092a2dca4b9c30b1bd525c619583c68d7b121c5bc423983e206bc11c81d080131a7c35e800892c301e4054495f86f63fd24aec125023e18747ad49578c06195a483cdaf19fe10846d4490184e60aea47fc01f003a340247cc77506164262362c0950aee1b12477c0a120aa084c15c443d868a10f2474c57d05c617bc37a888c8c2315f430848e1895e4402446c6451d11221e108905e9103032c7e8411980ba0462309c6011ded137630984dc90bf15f485f47758c021dd23f3c0411e911e4671d807700820f1a395c06d0a591ca61858e0f09960f4427990211ef61dd2141c26f05060f6a32fc20b1eed18461fd85c08b9b095c110453989f213dc59a45378afe42d2283c06f1d9d0dae1b590b887b709bc42f431781d23cba111c61f04450a2e5d98487176d085e17f8316840b0b3c3088217040a127414585071cfa0f6c243888d09162ce45ed82a3178d141e10b820505161e3c70284870e55107e2c98d4488373bfc50843df890e2c9a1edc507090e2aea145c90705160b0c47e848704090e162438972840b081416783850df21e3c702821707b62a145a2897c87b70e1410282cf0bee0f7c188438d82562622150c03d00760a12102c2cf070a085c102861104de0a6c20d85fb0a6e1254150838d07b5106e16786f90f1e381420d85f711f20c4220dca75168a25821efc2c3051623fa1c2c38508360b3c308826f0bf60e341ef441b842e081414d8537070b0e1410b8a7511f2241a1c2c41b070a0a2c10b83df17722efc4b08b83029a0fec2be865f1c1e2ad220dc38506f60a2c10b820508fe106c4b082bf1ba5106e14583df842e0b3c308826f09c2125415083db833a23ba1c2c28b042e081414d853717690a2e1608906842f0a2c10b8385090e2c1a1c2cb050517085c2708487051623f414582cf0c2209bc52382a1829a0a82145c217040a38ac27084530a7215ec87a84790516121c48d428b8bf60814167861104de0afc79485cd083e104c1c98e0f1529085e10282cf0c22127461a8e2b070a1be43c8873d0836085c5378a610fce1f8c53885f91e4a30dc43f849105160a241ed83df09cd085e16786f90f1e38142d2826f041215ac10b8b45055a23840a7895888370b3c37c878f0e5208147158c3504de1d1420d8a7b12024244533441b859e09bc3a286f90f1e38141048b45055a25c40a7819d11d10e161028611070a106c53982cf04de257c505441b840a30d420d476b892a25ca2fac1491439106e2fd82cf0c2209bc4ab4385910e0e145218205186a106a1c2c19d070a12f6523849513210e161028c351c5619642fa8881095618443b5895d097a0e123b5c2050cb217d47158c351aa61dac15f838584ca22a41c2495d8cb217d44ae84bd121925761378f290a0e0afc3c790571235221e14d819d02b51dae308888109561dac105820914611dae167826f055a1dac37385950ed2104c54a4881859e1844137888090ff17e47c5476f87ba2ba229cc4530bf60b3c308826f0ede257480090d70b9a3a8439e84110f2a189c279887e883715ec167861104de0824443852f081614e42c2841a92bb243c15f8984883f17346e88dcb1e36107c6834217840a0b3c308826f0412257c2c486f908161e4c15f895d0bf2085a4afc95f057e3ca46e382e1156526163a2891e8edf0b3c137876f121e1d144bcca4b057e247a20dc91714862bac15f841a854317ec20982a092af2bd449190831645243e52782bf1245221e15f89169103247c58f908315e112f60a681491101081615e8205120e12f444384871501221e15e8205120e18441378f29093a12f4104840b0b1a164c2458487110e2ce45e38abb05462f6a29dc499178d14c61fd853a88530b841264205897a081415e8907177210a45df85890816082453a4429897a081415e861104de3ca44838ab5059e435c39e826514ea0824205858d0b262ef45ca853107e221bc5dd85c30a9617e42798ec30b9a189c2148bae920f18442fb8372915315ec437441ba0021ba4385841b012a095c1c183d10b8119362438b228a6b291c2438a4885470b8415144bd857a08145218b050412102c2c48b0d090e2c1c2bd84bd15ee124c582422386661122102c5350446081430885fb08a60af4167826f21ae1cf431384f30b9a1044209864d11522a045e382091dfe102c2c68bda919f166c73948a98c2217ec167826f0b9a104c3268a81175208242c9840a8a6b088c10286110bf6114c15e82cf04de435c39e862709e6173420884131e5214d43a8876f10fe1e3c7029001148d21fe37c8e7d162e3bfc5ec476f859e18443b7878f1c0a40042468a408edf1be4331859315fd1d462bd84ca8a6b28c45498209081616342c98a991dfe2a3a111c2bd0bf61934167861104de088c29a90db15022f7c3a6c2090edd14d611182bd0bf61934308826f0a6a25dc483841320021b9c3b48ef90956262c4c28be309260fc44ab453f8926255a29ac223057a17ec326861104de1d3437386eb0e5e) (q (ReplayFast.packedGroup 6 0x16741328205049a083c431431f8f0a1cf43c38e5919361f4c73e85f70c1618a43b1831f04f2126c24687b7033a223a425c035006e13cc27c84cf0af220da18fc7850e7a1e1c72c8c9b0fa639f4165806300ce019403484d51c6a17dc305800f0c52189c339876308960c7c2158279109621142208e73023d1f4e45d8487165e12540ce87d29937326c4204a738c2a29ca64dcc9b1d9a205461a8e869d9b0b1c41d8e23901e3726102880a9937210476d883b0fae202c40d8205061614dc018803700ce01a440782dd058e388c2ef86590a5a20dc766858920ea326c10d8dc89db72104767c53710593b3641684fd106d3b0e01d8d8e9d4f121c44e4e9f8af2134a748c3ab06e21032739c0b91c4e413a42ec8550a6e21725a6c56d0aea1fba151c19d05c20a8c71a904f0abe2d34207861690f739cc456848d10f53a2640b849310453a1e4138487104539ce24390c29cd7159c73f4e57892a1f0229bc6070a6d21f622e86031cae18f23e4c7bd092a126c43e47bd8f7a124c3e447c18f8e12443e04e6985fa015c3828f350645085e1aa82169ccf055413982e29cc303641ab83c11f8a0cda601c0290072300a70cc5ab06a2386272ac1771f6d24fe5df895a927b24fc49e8495033a236a49fc93f090e24f2728c431022538b61cc847c9a030bcc159815a993b228c5828491160530b618d830911452ffe2a385db05ea380a5fccbff17f2032c6164c55806212d42598d00988f04ec0d1404d809a0144623811298a30bf41914c4ba1460442623c6a10e060c8a621c3471d2d30567088f64973f080470a4b9d8086327259fc34f07c23aac22b4b3d9256081449d4b3b89623ce459e8b3f09fa2cea5cdc0ed0719152615f8abe8637310c5ce8b9b18b615242f1854f0aae17b42578049087e0f146258c5118aa0ec418d4b9d988615246218b9d17362e7a59ec4b1167a3ce25cdcb9b18852e7e2a78547173d30462dd8884862f049c18b4bfd875e123450048a597fa22925eec54f0aae0f2a04bc67f012d2e7e2dd8bf311092e7625784b31ff92e6e1ae8898884b10442124b99931a210c448cc5f17ba314218dc42b093e0c6a25dce110d9d0c6e62188910a922e6418d8b9f09760b14534464b8c9610ac2168c108c97311c2188c148b8f04d47f044bb8a9e12bc2a384b117362e745cf856d0bfa192c3c3873f097613cc27a84f70b762fcc2e34b71808603dc5b84e078286068a700c0db034537160c281a28d5b1ab40a94d458bc617b4021804708891fe614087f89a0301047774ce185e62f9a12ec22f04b92dbe25784b116dd32760778e6a98ff151c63f4be9825209f45f482910d7e1b7a63fc5db0cad316606f8399014531361cc8478986f03540d14c3188ae2a3c22c4b71896a12cc0188b708d6f01ec066809683730a3c35b81b897d3078413e81c897c7153c2a38be918622f8c2de4c319862151c2658e0f03ea2f2a618c5e30bb630246184b3f89ee2cfa618cc310c750956020804504a92f6e2a78559095e12c4618824d04ca148c2f184af0962176c5ed863a906b09bc41a4c31896212d4613c1f503a910a62a78559085130862a38ce0863712bc25985db1aca0c6a448c4af096622425fecbfd18bd307e2b685fd203a3b22604c4b1096a3ee25fecc2709ae312a25ccc5f188612e460f48778402178c25784b10bb638f443b8bec8027004c04e4bf184022f2a5f6c54f0a8e1702451c8a31811074e0fa81d297d312c425a8be897d71bf41914be984ce09940e94be78bc6176c31e4be5983e30c410c8bf097c707d461045e98bc617b42f785e90bb606340c48bfc97bf12bc258806f00da149a5b5c4b109662daa5eec5ab18612f6e31e83670f052f662f184af0962176c29181f50c7a2f5e1b3852697a3141c5e6c36308192f2e1b28662979315342aa85bc978f0d8c7534bbf89c22cba5decdad1afe08646504bbb8a8a40d2447c4e1111d2ee6162889296b700c401a8d8116b636c25dac36120212ece28f852100ed2ebe2a28fea975b33a41dc8dee942317dc5084bab86b20d8c1e24ba1806a3f7219ac359061e10dc0118334972b010c02384489713179c72a4b87876a3cc231ac0470c692d362af854d169928b6243848f143d210e5ee84870b8d1e2e61c84408b8f171c516849517b916462c888428b8f067459745338582082416885950b8d13c605d8e611dc50a0e30c8282887712c430f83330b3e088c2f984f11eb610ea1c3c77f0c9d0e061c385330701198e25884af0a51171e3c585c70b96381a2e3c6630b8e1e2a5c1c2cf1f3d2df62b3864a96f318547c24843859a0f6c0e3884304652dde0f98e9096e7080414c41bf83f606fa108c27104220aea5b8c081004d27b64f6820513b10dae255836a96db27bc10289da96d70d6c19b4b658f0a39e25aac55f07452d2e6d484b91ad92ce6041809c95fb061c80d4a9f85ae2a7a43fc60b10fd2af63c387851cb21cf487682791c612ad65a3820516c921fe78f887e91f315bc04a88f895672dac1028b4a9533166c1e24a9396ee08145aa4a8f88a61382542c2d905aa23624f2c20513c90dce1608372950311fc254436b861615bc1b5486790ce35ca53ac5dd0bae11221b5c3d306d5184e18590990c251ade35b86de94e709bc4048ae494e313d45154a67812a3272190c4f5064129962268dae94c3) (ReplayFast.packedGroup 6 0x7fc6304743830a3ba2081c0e90205001e0bf812701d210c40038cb080b3127c02c46b795ba121c56f464783ee0be2314c041008e0f1c3e4460f9a7a05c467645d58c060174023804300c2175c2ee8b4887cf0c2c6f24017802e017c0dd806281a70f9c66083c701a63cfa1f4c8cf07d20dc42cd84b309620c6c7fd830907923d6442f423b801a233c3a381ff07d2166c1b8884f078a08ec06b835b1c76176c2f685e30cc6118c43984428ba7058c7d9421b8a1e21a2060c21b02ca1ada05ec00d1c5102261de80c1017a103420380890b3a409a238c00d12f90ab620986150b120b3c2ea87571d4211c415640078d121c0c05580070645173e096828c8b6300a4063866e8b230f0405e45698aee05341048e5a8a6f00342f28639200a0804762452d8b06180c31f82f11c05140e2fb8780899f125c24d8a0c822f0a447e08116889f08bc1168d90863f3344663822b19b9087e2b5820704b6087a188c01f0046057a151c0c9019a319a13bc9dd059e27c211ac12b022508561ee83d516cd057630184f309ea18e430d86bc814f083c1264069801a01dc0ae81ff0c75019e00680e5011e057431d40638af2145481c4059825e10b40bf8c310e3a1b3a01bc00d00862fda01ac27b1ec900ce2ff8dff20c100c62af83a680233684642821d1ad9003e1058590801b0a8c01980a700660c7c02c8ecf00c6003c033826b0a6e190c018800d002200d401b806910761f5c3018d6d190a2d2c10e8db31b42149c1638311042a20542c18d651c8e21ea02cc31f0a6e01644168033054608d4053c0a7106d08d601982a305aa3db441b40599c460c7c02c8067006601a429b86230a5a0b1c11a8063001e09ac13b885d006200d427e8d6b19061d3c6cf42778066216211ac03310b209dc15140a784b61f5a032c1611a8d00ce02c884100661f5c0188065014e086464782c705461654227880e814f1f5c0198065054600d46bb82c7101e0b441758d7c80cb00c401a8c18806700cc15e831f1f3614dc15187d7040e16540078031002200d4416883b00ca203c4058e8305aa1e4c8298e4d1cb20b7c11a904d0f6a029c4198499102e16642b4881e80cb00cc3eb806500c6019c03482bf11250c7e02c8840806701644208065006600dc0348537063e3e6c6838dcb105a206c1858421102a374461a846e863f1f5c163831f102a0c4615182070b2a1e8c407831104410c7e018803710be3a22188c2d10b9e1b0a151c00f0fed016600787f700b20b54405405980b2202c40d85ff207909de12d87d883230f746fb40599036202c41b800f0fee17fc01880371d061e3c3328e891cf23bb442f87de801f003c1888823104e124c40b90ab092a1ed2007c823092a064402c85a50622003c323806500c6019c034847710f609dc15187ca832306740c8881b001e191c0198037063e117423f90de80b3019c032806300d2003c3238059116e125424984910f9e220c453847f05450166188800f0c8e064401b840304ca01645a6854b104612542498503099e214c42290b30f6d140e0c8800f0c8e01642a583110fda1ecc85987e0899f206c00785ff0a06203c16e84c51d1202e43da4311801e191c24e84cf090e22dc2d8831108ed16c626788b704ca2d6c3f54311801e191c1888190899f127443d84cf001e191c24e85b108ee1694032806300ce01a415182768b63003c40d8a610f0e1d2c2b38589093a191c018803706e2133c17080b90ba60f442d88257098a11ec1d545d3a0d6133e24784870f8d113e58a880a862315f402c400f908214dc41683110322180c1638e030b061964745881b001e003440a830b089e1fc43a1819d02b1113e40d82c70322180c7018583102a0c2c0328063006200dc033806914ce224a188c80f101618a418888410322180c32c8836862318a41678191057a174c8008ea10f2a0c4426785371192113c73e88c686230af480086e704de185440d84ab0c020c422e9c629103600c401b87f50c1e1fc43a884f30ba61ce43ba87df10be1f92314c6290fad1d0e3ef85a500c600dc03487ed081e19a61ee8de68c532e0c032806300ce01a43c78e05168a224a307c7f50a6e1fba2e9c81b0c0212ac13786151c361d0c80084130fd50dce30a83728b2716242d745818af6255a281c2cf058220d2268c5771d35133e01b88cd08062342227c50b0ea10c7e3e08e570932227213bc2771d4e228213bc48b092222b20c8c81b10161f5c64d806500c6019c0348bb919361f4c2fb860b032212ac43a8785063e09dc188c7690826208a13bc7d30322326c43a87850e321e1c39f860b0fae15d42fb8031006e174c13b83110cd220dc2c9881710be3e0440a431f8fa6064464d88750f0a1cf430585f70c5238c430784f31066207c77f8e88832320b43e98dc9193600d401b819109a2133c2ef854d0b02206c407881505ba0aec0a38a39104506463b187850e7a326c3e985f70c1613cc3138191089e206a0c8c7630f0a1cf464d87d30bee182c279862708961dfc29287870e960c7c3eb85750022202c419880f103e1684281820f05ba187c41b85890b5e1be47ba825705ae3c7412887b51c9211040c882e28ec7326c3eb85751dd61f4a18fcc9b0fae15d43e985f71d96326c3eb85750fa617dc32487d31cfa0b2c031806700ca01a426a8e35063e13e442588c910aa))) (q (ReplayFast.packedGroup 6 0x16047cd82bd04de0a9437484c1152a2c84576800f07261f120e3ca470d6e08dc105825907d23e6c15e814d0552071c51d42378ad215ec28a84cb1461071e35b85690a2a15ec26581c7041628c20e3c57b0ad214542658a3107d21b9c36b86b704de185415086e90c463e6c327816b057a169452685950c2a396472681c70506003c37186d5046e13740f6812901920d1c3bd42598ad214542bd84cb0d6e0fa47cd82bd0c9e197c12c88f511e2240c30a83db0b2a071c141800f0dd21b5414382571c9a39643c68fe5046e137430e859b077210c453442598af615a428a84cb1f361adc32f83e9057a0964152826f122109662b485150af6132c35b83e90c463e6c327816b057a169437486e71cb21b5c488890912421e941378615038e0a0c00786e309ba0a145438259068e04a4280458d925e121c49645698ad22c222a1c2090aee150a2b4c91f0c9e3e6c15e83e90d6e1eb43018569163e121c5944569841235942b48bd3212e2e2a2b4c4ad0b1a2c7c2b48af08d6f1f4428a8f9b058e2b843e884f30e523e6c1638603147a244c35b87d59aca2b5447c8adc8fa33e6c163857b0fa21e3430e8add09222b6a3e8c2f10b7a166c56e849315ad1f363e682f1208a18fc012907c8f9b170c2de835d0b360c54203802500da06ea3e2c25713391d060d287b6848b09141de85608e533e6c1638ad88e1b2a3416c89b887d31f1416882cf05a61c34550884907d2275a386c7c505a60b3c16882cb0af6193c32187cd0fa21ca4386901f1516147e28f859d04ca383c883910307fe010440b80bd17b6065c044472985a60b3c3ed87bf13251c36560857109e61dd43a0870d0faa2364485859d04ca441c39480b912511f561858095070243f454547d18a2a277c42b87be8f9b15ec2658a8a8f8b1f147cd82c7157d1f1616b8f9b058e20443ca83e91371174616882cf14650fa63df8750847708ec1f485d08f7f065c0cc88168f77346478d8dfa8f5b1eb453d8495033a267a200c1a1033e100440b8465094e1712200c1a1033e1fd440b84011f491eb6541848714f507160e28e7a8f530b1c3d0c47921e90556139815505691e6e0e881f303ea18ea1b0ce090cba177c785430386c20c0c18c479780f605940a84795859e0b54546471d81d23eca38dc029019a3a5a38cc12b08b21c7411a46ed819e3ffa362c4af0c0a17ca004c1eb1c31000e0ef80090d0e02a40018005189502b61da80ac8d63083c16e82508d5f0d5c1e0902a8ccf0534706464f9f3615ec3274651858e2b8a327c61b0a1621ac178878c8c27085c7e590bb087d034e3ca804901a517fe1638c348b971bb41b745c9a1421a122c5ce111fcd15be1b2840e8a3706640cb8076898315dc363870b012a387a212c25b0b1505b60858021037505ae212816b057a05b44618487117905b60b685750fa905b632787890d6605b43d0416b857a0b1c0b5416d805200ac0b6416b904220643d0816b101912fe2ff882d0e363da20b5c029005605342e485cb02d5125e3008f6e884b184c41884bf09821094465856f0c0a1e6c22e861d0ca2199c31e44258a36184c41884c1092e1abc36280370d6222d438c842521562004445884d05aa17fc73547198f8a126444d4425806e226c445842510d9146e30984c10d5e00dc2488495033a1efa01bc60508ba187431c863d0a36147414b8037008e1f8201bc61d08ba40cc3bb819b006d1b1643c8495033a1eea358c51504851abe4588495033a1f3224bc4c1092e124c45844978c26125c357849311351abe35784930f2d1abe22e861d0c0a18f431c86678a361f82309c8b9092a06743e844258bfe109438c8b64884b00bc0158424898320c425f84c1107d15be455849111791306016802f183d12fe41c8821097e1abc014802b10561e8440c8e2b057a0b1c781814d101912fe80f84bf0ade15c43ee44bf805200b435784bf0fd2184c3f144bf8d5e00b425f82bd058e1ac4333888b005a00bc36286fb0982172440646b1805200b435844bf8d5e3e6c25f46b18f5a184c3d444bf904200a4016802f1e0a184c38488970df612fa357d01f102512fe016802f09ea12fa2e5c6b108261c6484e45c98b961724014802b029a05ac46086ae905b104c84e482782e604a413d87c11f82390207ec27d01f9208e0eb81d900ea009419b400d801a2e7240fc00d178d17a600685e89037003443b4817801a2eca31ac00d0c69171600685c4902b0034474480f801a26123c8c00d0f210fde00683f69017003475847f7801a3aca047c00d011d1fd60068fa08fe3003478747ef801a3bca3f6c00d1e451fae0068b688fcb00346054263801a098a3f0c00d1c951f7e00688468fb300346304761801a1d8237ac00d0de91f5e0068ea48fa7003474047cf801a390a3e5c00d1c75009e006802680ef003403b47c9868239a22fccc8f043235da2b6c56d0bf23b2455e8e7e8f8f00341b18ea28f8304a40884059869e01623dbc1e117d11ed62f88b8889c3138455947b3826a3712309c56f0c250b362fb89f485070b341414103824e040a2e9c0eb0ba5164606c85908f470d0462841dd83ba4032183c415060d1e5623a8e988f03031c4b04769830e3ea2394c6010e510ff630083fc8ec70afc60246cb8b0e1b2a3abc8991c891bce30f8a4a83c700bc37941cb83c6072a3a7c00d06ce) (q (ReplayFast.packedGroup 6 0x2c4c590841120da125a20ec41d02ba14b47158b1f160a0c2c05c8dd6883b057456e82090a5a38ac58f8b0506161804255800f052e02e43018e030ac615146378ac9083e0b844e1891b012a0afc0a4876314e6353420e90bb1a9d107e56486151646162456e8209152a096c3658b210c36398c770879282bb0a5c3018e030a9a057415b82b905be179c2f88273090e125424889c510fa27020aec52d0172003c0ae8b0d15c60824491890f212d057629680b91c5613740ae8209083e2c2448f8979212d107e2558423083e245a211c4ab041202e43018e030ac618041bf86e90cce1734488415d86da180c7158adf15c22b6420986010616244c3ea84d102ba1c2422584228a5b14b414b86031c06158c2a68e2b18de003c5788a3f15ea2bac56084ab0c02186456a82b705be12544dd46198412173613782ac8a5b180c6378aec8a4f180438b9070852f180c7048c6f08f2180c70484a3052d137624e84dc852f149c3018e030a9a152c2a2852d0b9a0a5c26e43f385ba056a14bc297052a06740ad83ed07960bb404382b304e605621f6c3f307da01da2e6c54b0a8a010402383ce8b1f1984243848b1625160630e8441076e18e41998e3c87fb0ff42c08bc11431160624a8a0e8487090c7e7452d8c0613742938297052a0a1c05c8e030a9a151c32182ed05ee06740d08afd098a25743a4815b00ee0acc75783b704da179c2968639099e13cc5d28b470db22aba293c6031c12380c2a2854b0c7a187431f852706b60d946378479078a15c60ce85688a4f003c715863f0c0618f430d87990c3a380c2a585451c12149c3c1806d05f206240d18715094a3fec1e285698a5a133c5cb849913fd14b62488495092627f228fc3dd07a625521eac97b12920f544a94277894611a20e3c2d51ed5070e57182cf15a106de1698276817302e40e1860318de380c2a38e2b1c12190c26e81c7036e06740cf895d138e060469741b79856341c6bb802d1e2e323c28f81b705ee128c0ce84a5033e36dc6e8895d1b9e04b4697834f019e10b401d80e904f6363a28fc19d14760c8616b8990838f13743018e090946180c6378e2b1c061534165800f0172071c1908ae30566179c7be43218c06003c7018c6f1c5602e426e8e090596071c2a6832115c20acc2f384a31ef90c8630184dd1c12128c165860318de3c5c0e184dd001e380c71580b9038e14b42b1854d0a9615147d18f7d04ae179c30e861b05661e0c35e836506b6161c28f83c50b5e1d7c72f8ad706420f545af452d8c0638241658e030a9a13cc251863902ba0a762f382b2838f243c4bc84ab053e0a742b185690a5a071c16785891cb629622b4c2bf059e2442296c2cf1589147e6508d7f1b9e087451e44e98ebe164a260c795157d1066037807504d502e63018e03059615346378e09001e147c05c80e3094a15bc26f83630c72179c30e82b309d102e63018c6f1c1202e410ac19d08f102e616580b90c06380c2a6815b056609cc0ac8087098a0c4a05cc51f05960be414b82950386180c6378e030a8a15342a38e09001e190c15b80b912ba14b410a84a303420a9412a824d017a3abc1db81d5004a00840d884190be618bc2808ae2842b0b2c0d180d5098a0a9205cc54d05960adc78b819d01720b2c0ce854d056e0be42a2854b177a08542608199033a010405e83c5065613a210ac21516c62dea10ac21516c20f5c5ae40b985960bc452f84c50172123452d452d8a3e14b22a1c99514ba052c47b452d82f626e228fc4dd033a0b4c16789b68a03351c6ad85ab1ac51376301828398de0a0a260c3cb079e12de07190fe83870b2c71581c3052a191a20fc589057e150a1fec48f0916121c50643e98302347a1dbc61d076d0f6e674878119410ede863863884ab15342a2825486270c4c54582d9136d0c4e16a82d713450bc651a82d514a90a9615282d505a20b644e842a585420b3c54542a1934e0b5c54e428588f239da141c4791c11071e1678a56802f1234561400f838e003c35b83e91f360af42bd864f002e0a0c5218a4711e6293451d8601082642440a6826f0c3241fa141c20905061ba439682a504de2b14488909115910a0e363828505062bdc48b85cd10dd0a0e39f877507fa13cc3fd8914802f005c00784ab0d6e193c51f820915e62bac5608aed05061804137861908262022142c4ab083d0a0e00b8f9b0d6e0fa415e82a504de2b0212cc4a308f1090e24d8914838f005c23c8580802f003c25b8e85038e407c00786b707d23e6c15e857b0c9e190c121851f0c9e3e6c15e83e90d6e003c80f8016848708dc1708017802e090c53c848d14d5090e243849314d9005e2b88017090e433a00bc209152a2c8457c8017076e2b2211bca0117fa121c24789fe838f407c7cd81c705e61e3430e8ebc841701d40388468838f15ec2658603203e1adc7cd82bd0c9e3aec30e878d050e0a5417885c307fe071c31c829706c601da0e3c80310a20a0c459401784122b94564400f8d6e0fa432785810af6180c2b485151ace132c12c81c7001e082c80f8313119e0e4c00b899d0fae14b42318ebc84171adc0e383e904b2193c7cd85810ad215ec28a84cb001e199c375872f057a359c1848063036a1ba4260820b046e124c5bf42378a2a018c12187cc8417163c23c824315d1003e56482090a2a359c1848063036a) (ReplayFast.packedGroup 6 0x200600e809c8feb3b1c15b47e9971e2e323edc7db1bd91f563ea8d5a899b13345d647e386c6129c7a046718ce233a46f78d391b5a032400347e181960344669471b868e1c6a27ac4f50f591f7606680cf1b5919ae066866a8eb3003c164403386da00ca202c5a5080a1d623edc3b919cd1f560bc8ce88793358468c8161194d085e10b8fd907911f467a18cfe8f9b11ec79f47c591da236410288da8f6b049c0968d288f370dc4818479988f61cc23c8c01111a51e360b08163191d1e0e67a816718f11dee69f8d270b5634e23bac5ab1bc11dbe67d8d931b1200d46924763850209f46dc475f9a66349413c8d288e830c7c6c08dbd1b2a1d0469e475988ee1cc23a6cf31194d06460c8860f8c1e3582034c0dd00d1064646e819111cd1d266428ca90b56328239cccff1a3616ac68947319bee36c42d58dfc8e5f0d8c207472d8b4a12c42578bd711211bae06b8068889f144c03b431f889e0c7c3758da48e53344464f81611ab1000e0948002806315340184717807634d2384c5470aae0e8a2cbcfb102aa165a383c213004d1bae1188d84800709f400146618cc20e92227c44f063d1ba6809809e8a3f13f427c8b8a87af169437443d58b4a0f5428f83d712891ba64bf88648d9709cc013420d841a17ca29cc5a50a7213f459941ad837606b436546e78b4a43941eb876e8dc700ac016802918d519861b186608db31b6451484f9144d1b6627e8a708daf15345aa46d5886203b402646cb896a17ca26bc4d7159d1b2602281f100ed1b1e7f3867718e918be0f6862e8d87011403b46b784fa0a3a338c6711bf20d1c6f7467186a20d0c6fa466b818e033c667466999a618c46d546678fa63872330ce91081d0d56023835500ed13d627e84f51511197e10c87ac8ca303a408a464f807e310a323c0d9092d18be1a98e748c3708ac1178caa8c33037c207461786f63ffa300c6cf1e223cea2fccab5174d17862f585e1026a050c22143b3876618c434687a287a7033c33785d90d0619f47f383d3013107962fc8d9703ca35ba2fcc1e703d235a20efcd8903be36622e8c1ed2159173631a83671d7d172e0f38292879b10bc7c183cd064916a60f881d0806b049c13d8035051b3f0414645979dc6009a2c0c2730f6915d62ba89d305aa26a22bac2d9153d15065df8bb68a7b3ec416f9048800708b400140078772001a299c3430762001a296cdf7194e0df46f444dd99a60ecc6d544cd876a0ec467244c783ce07a46b64011802230642fc406580ca3212250c48712c5125e1ae840e88e711f46e944698282038c238441f9c36149413782cf16f1102e2ba853284130824160840a883b39b474143e78082207a0d5c1ab03750e0e076834f17362a3c38c4381805619c21b5c397207d087e1ce8f32837b131c0de41b59eb63e62041c14308d1003e041800f01732464248891a801f180c1f38d65001e02e415e82c70b1206d45608ad5162a28fa0dac0b9058e020c0da8ac7148a0e0456d41b581720b1c1b58383036a003c05c82bd043e2b241c0c381001d0f9e041858e836b003c05c82c715b2290c15e81b4801f003c0418b1709222c8a1c1c491148d0e0605c82bd0e990dfe300891e86d7124456e420d803a0832178c5d105e10ab60d881d4855705344fb42a992ca12444b742a7815e1e4214bc4c71ef10a1633584a084eb056c6ab42219f4e065406a8076841b006c13a4083810602e41638ad9010602e415e800f14862c340dac74d1589020e05c81b50106003c57a82c715aa0a9c15e841c81070a9c05c800f0aee0884142830b0106248c3288095041a3c14591420d8e0e386c14b4083801e02e415381b5041a187430182211c160a14041830b0c020b1c15e83dd055202541c087090df6426c24b84f31dfe1af43a68ace855302e415382c7057a14b2041c30b093a1014334849d080a0c2c18d86431246194457f809504120f4c1b58c9907ce1614050865501050a1615380b9058e0af40078b3515c21d345664221841a12740da8284841b02e4163820d15be117405c861d0c06107a106c61d0172180c106845d083d087e04a856b04120db4848814d0e5a1cc438586c71d420e0c11085a9055508361538209036a0834577891d08f22c7473b909116520dfc396420d801e2cb20dac00f203e137459684dd0172407c1638adf09ba407c58e84dd203e06d41678aca836b407c26e80b9057a16042c18957082605341538495138a08242b586430a820aa42e590950d861bac57d86c90e5e0dc42398acb0a7a09bc1568601165212bc0da8a970b46185c1068560836b2b2c10f8759036a1334595458189ba407c48e420d872608348574563808a07d403b452d92261d3448844dd81720a9c163800f0c9a0af421184870b122c545644423890e2b7220fc2f30c790a9e05c82c7057a180c4798a3d083e29246b28a3f147609bc1678a4721220534153441f890e291a20ec589162a2b02208c21721c20c7214bcb4515a105762c08894817302e45238487092a29240ce8990817314b414b80b90c06380c2b1854d0a8a38ac007815d163e2c8c2558b0508220adc7a682b91d160b7c56485e7152a270c3cd825b040e1b2c59084ed09e61dd439c859709322be47958b12882314b4715815d163e2c1418586010956003c591860318de2b74564861504de1074705861d0c36))))) (q (q (q (ReplayFast.packedGroup 6 0x1674884456b86860d246f1448d8b360f3a201cdf319da0ee42c543df95262f821d6c36706c6170a031c57d00c500c6007803108f6316a1b7c041008e0f1a173c3ad0b7500c617a8030850b27dc16889b2828b123c3ba4063875a1702018c00f0c9a051424080630062170c81f8b07090e329c5c08959012a29ba031c2e7028a118430e864d00c60af422580310b860f44142891d0c821e1c3858b2908062bba142cefb050a1e22018c14508c218743268063001e120423186230062112c290850b0c6e3de43dd8db11b7a36040f4812d0ad6186436f856303ae1b440628eb885cf003c598800f07bd05163268747028a2c1c243848d17250516326857d10d61d1c3ac861d08c6118415e81450d6a170c5e484cb07fe0e6c41086db06de0a5417380bd1dae0f9c18f880486df18ec2ef86050c821dfc3938a0105be0aec0a38afb06de2c7236dc487091a2be235ac64d08c6118429087470afa003c35a85c107aa1f3235ac3ff0dd5190678488750f5918666de8db11b2a186414986db0d6a36fc10c8ca707ab036c00941458c9a003c3a3864080c70514302857900c63f0c1ea47c99e2e329a326c0310c9a2cb23ccc2d915551dd62438a1c88070c2c8128b1c80c7018c30284031d6e3b02375c817115e121c412460f96ea0b3c5a9460380821baa1bac375017d17a613d8d0289eb180c237403185ea00c2150c9db090e2772024c2cf05aa0a82018c0310c1e16942f4889106c6012441e84af096212d400781c118be2f9427a474d904e2ac42498ab6897722fc115822f19910f6e68983db097634e23a0c181030632d2397cd991a4e33fc01a8da6806300c42f4c1430bd2411a346cd0d192e05846ab406580ca33fa338c66b0ce205cc0bb8cb48ce332fc0be8d1e8cd7337c69981711aad18660f481de8a0f1f4c84740318bd20124018820d86c64022018c03108f20122018c0310092186421c84350bd2141c23d82c70c86194c106809c8c3300c461187390e9219ac0c2818d0316140441b86188cd717a4330416b82c21402018c03102d617a428382eb1eb230a40ca460f88f60122018c5e90cc205bc02487490ef6109c804835906be00c41d6868d1f56061c39c866b099a1b3c338860f0d4216ac3448fe719a51a3602485010f32190c32a8f1b0ac21ce41b886188cc3141c703461982c22082307cca91bea37ac67787a300f21a3405545e980920e6e007847a813712344ea404998b60124330809a855f17a41cd416b81b6381a04dc73102d6012604d87410c66118c0248c5d12b906466ef8d3d02fa33b204dc0490c3a18643a084630346036c06a84271e36026c31982af08661fa204dc09b0792064204dc37b0c1e1cbc6538db1013633b23a0c619001e1e62397cd190d9e34f22f4c48f092a25ba2e5c18f0bd115ae09685ca815b032c05644258ad610922d8c0390b61133e24984ce8b9f079c2e746fb824e3d3a328c1270ca10dde09d8e00860f0ddc183406786c6019a120c6fb0481002606880088373079c0dc47179b4e05ec6a3461988c601245f7455185b20b4c15044058eea376a157c2af02b50e6e472848711cd0126179804886070ebc2c540499e360124181883302d70d8c803404980923d6402482eb06061d0406d846308c2188c0b7816b0f32158c18f8df71a3236f46d88d6119da377c6ca87e1025a07a47db82790d0e1b74148416b80920bac3a0846308c2188c2d2885b0c321f8c1cd83af1f4e06547e6843703b6389c05a8e4702d6154468c8dbd1b6233b46f984051bd1154601f803919c5101609680c90f910c0e63f86430092003c283814308de0d8c1af8ec7013a3c5c83383750b0615820d9c03f0e2d02d62a8855b079d012678d80490e82063c0c58812809302d402483af02de109c1e384370b15012605a81b300920c0c20286618286411a181c3a506be401a024c0b50e820c0c23184610cc202d43a083a5031e062c02482208cc302d43a08303016a1d041bd816f1bee33b465383c9170d0f56302851d0c7506ce05a85a51cee003c0d943039bee0f241ea41b3a1161cc205ac7410b4a0d8c41582eb1f4e050c071846f00ee1cbc30e8303031602d41e08049089219842ee85f10fca153431d856303f606ca181c74110561694071872f06f60ebc0b783c90e99012630e88310c7614741818048906f0f1c21b8194881b038c2064741830e1d0241acced076a37da3a0c7410a0e30a43a08507106a050c237806100ea203a024c049089120d62d28741106a39dc8458bd10e6113862708b2e906b3eac0b78427106a0ebc0c2858a906b1d042d28bd11067050c82387988e83405c3a08185075e3eac0b784270b17329c68c8ced1a7a162c36748318c3a177460e84488e830614007882b08c611843118fab031206643cc85630e822e843f4482d9b4e349c13d8d98905716940718bcc855f19141574827891a121c557409b8d3a1a8433d86890136096c3c048219042123424389509043254c249896e903f08b463e462d86ce18b42354819876236aa409cd191b7a36c469e8ddf1ac203ac413474d8e9a33b23f4cdf71a3233b46f98db11a7a0324299451f8a3e1fa22c9ce631cca164a408c5450a9a0932250ca6304b62ab2154c2a909161282406cec705751b2e16482110d9515962b2856b0f5920260aa810a900732bc63381611979) (q (ReplayFast.packedGroup 6 0x16cc83341e58a5e02cc0ec824b18561d1c0ce861b0a5e02cc0ec819d0746003c2708747032e0e642e19047049621b20ecc197033a0634175865901e721a41d684f4816706640cb819d0a5e079417c86d10082062c3df80f30eb6093c164821103b20b8c05985e70be218643f68449064e11ba0ecc1d91d5a13ac79584070b85093e17c857d107503ce297819d03ca1b4402087bf05f2222c0cb824f1e1a0b241e4810b1cce084408580f305762f2442c83a8904b35ec6d2821919250ea66ef8d951b7a36c46538d8104f208ac10c8a32849f14bc1cf8747104a0b242be818b0082065c0ce824f075239841fc846f0881209643a8cc28da3079417c81990da22f8c412887b10f920960cb81e50da21d6c44585a502de09723adc2f902161d6c079854d104920ee1648211049e1fba3adc10b10e6399c41d425d84ba1d6a43ec2c91d8e191410880850b320762439c10b00421fbe3f781d08da307944458873032a308c36883c890e70794445819d10e5080e10185c28f7f0be401887bf0c7d21ce1258445863e1d321cfc59910ee3b9a101c20307fd0a8e0ce861d00624014222863f008e1efa0f2c88b0a5e1694213816f031e0b7c0c682eb05c221cc43e888f0d720b0c0f28d9d1aa234b46ba8c8d054604a4076811304320e7a447c88b111d224e2cd8bbb0b8121ce78b887305c2222c0cc81970afa0fe44478045070e20040ec488f831a063c3c1487385c206340c7888b0332170c43987829117067423d461b80ca186c3a6486d8e9a12ec436849f1b5d220e2e085c30b3244123f7c21b03b11e0e0b780039a7a36546de8db1000633b2198cf7306610f7e3c1816302ca31b20e9c4e503a50e7e853825e85830b0424383de8663110c43485f10fdd084e30e8118817f0ad42f382b704263a2c7d38195066202fa12ec6b5073e200c0f4856f04ba01e463b487d9b6a35240b28c8687533d2c1d486f5057521ee7638e708e6f09ec3128fec87bf1cdc1ef48798c3e075243bc61f09d64294287851a90b708ac42d478ba1921e2a43acf59049521ce4008eac90db1e546d1486b84f2173a08bc129022d1e563ca80168a7b0b8c107824b04a20ab2198c53d02aa009c3f283308fdb110402387ec82bf06240c2815f088521a62eb85dd0885212e1da86768ddf32344258d50822f09ec08b46bf8d7e1bba0afc5f1082e057a433c27b1d851f6e3ed83b1076a338a432c4870bf1218e31290728c2b30a43fa4375845609e416d430598720dd41d3806f0609075e0ec81d7003a01b405f42c385861852365c4e10d96111c242883e8c1f183c421485f947a29441028a3a86eb3c4c1ba83a689830bc415f84c08c9b121c564460f8c9a121c307485d857e14d2372c34f07c23aac429453988c6118403b444f8a22113a0e1c1c30a721b92365c38f090e2be230cc2c90d96186242dc22f198921660fd81ba90af362c6e1823119b1057e04082b302bd0236258808c90ab0d3c2734119821e043478d811890a70d3c22c46e78dce4392428cedd0c6921366c18cca8dcf12743738ef4874303741d0484b82c23412424cd031a96058464448479aa61e34683484582c23452420c6bd040a2b3a41fcadd040a2b2241ece5309a120ee13282e110570b2417c472790562dd2161c2c30e4d20e654d82c3151920ce4198b1a8c2b1854573442589f21092368c59b1eb2213c36848378bee3da2419c2c514890fee1fd857d075120c61628a4684a31684128482b840a2d4a40ac3c706b6154a3b3cca71ba6059c68c4615857e294a196c59f065a14448544411839a144c737430186021042297c19d0b1d107e3058c40870f01dc3eb821a84df185413782c3059e107c29783868e6f0b0c56e44258ece1cdc212470f8bce18f2127c20f0b3a0994127881487470b7c16382b50bbe19621c8c0cb0e1e19da1c7cbbf160d037e6e8842d1a5d0216051809d01be0e441c7857d010a0e8a001c0c90005209e2cd836f0aa62eac2e245538a96154c2dd465f8cbe366a262c4c51d1d1d266858167192910162028da687430e8459c416b8e7205ac3a4482585760b22302c0c70ce911460f081e91b0d05ce0b98cdd1a6205c46aa41738c0a32f40b98cb2889b1144229844d163111465818451161d207e64084f08dbf1b7c4da40c18182357a32fc8671ae6197c64548178a32145c03b462b86ba18aa402c07b00fa31a2060cdaf1ba236ec65280c11a2d15be03e817704b903062e98f070181039607285b90add1a9e07586a71f8d1fa613d87c08717247459882c5149106de0db89f105ae2d0a160cb3115be0b0452440df81be0e2a3cdc1ff0f961e6c135438ba07e3b1c1c5442f9bf634f42178df28fc7243c57147d3967a25aa3e6ca851ed5102e20588fa8f332d04491472b80de1caa3bac9ed142918be098862e8eb3083c16e90188e4f0b1451e470b8582244a36bc6d7145d1c1e4f589f30616279a1ffc3ff07f201da375c1eb1d2d1b7e4d28205134d1b6e2a585530b811b5e4f289f88da33d64050903f010a0f2a35acd091aaa0584649464d96f608145ac4285850a0b4c3cc461b8c361934115822f18c5193640f8c648c37186c0b0864d045608bc65b464d997608b46a0461b8c3633e41168cac8c8315f42af82130dae0eac1ff809c8c33040410887070575022606c80888c0b05dc0be8d1c8b17) (ReplayFast.packedGroup 6 0x2fc109801705e6003c0ce847b0ece02fc007819d0332005c1798c2903ad02fe00b82f305da03cc0af865b017d057e00b80f305da0bcc059815f02aa38943b3415f802e0b0c07982f31ba503ce445801705da067417981410a5e0a6476e80bf041a11e40c280f318dd02fe297801705e60bb417b8141053201d40f9815f027a07e4059801105e202fa0afc8110496062c10d41578b2e055c013411b90b62132059c0db002e0bcc08d80b30cba160c05140b3802e0bb417980db0c2a005c08d819d05e602ca08dc01702820a6403a8f17201214bc00b82f305da057c4458141053201d42c183990436061400b81410532080417b85c3033a138409e82f302361ce4280816304a9046e00b82ed033a046a0afc0db02be06143fa42559ba2093e24f8dce841b21a4701854d0419086e32e8e03201221a210ac02b005e343a0e1c2811b11057e76381c303120a740af420d838606240ab8fb10566179c3f641c38882011c19840f38bbe0ad2042c6cd0f9618fa00bc19d002d006659d88e0802f0064297819703320bbc17a8017010a003c32d847918de177c10d818505690216615801905ea0bbc079847b030a34f46de8ddf04f6193456540179856006417a82ef0332065c00b852f084e05bc0428185030e070c007821b18de380c704902d017e0854260822504c2095428d825d08822ebc106824e84bb14bc213816f096e0cac127c6e707b5070e615801905ea070c23d87668387006481680858a5e065c0cc801905ea30ac079800f0506086c0c5811d0bba175c71582ef1f4e005c2708085108e1a340e18edd061e11bc1b1880f099a21920e1c52f087e130413082630f960cbc0e183de810b14bc00c82f5185603cc007819703320a0c10d818b05de3e9c12780851dba203c365424f8cba160c78b40858a5e006417a8c2b01e60a0c00784e1032e066410d818b002e11e41cc86cb088e1e6c04290e6843721a44288a74842b36dc66d8d2f191e341c063807904f61b3c35186a10dc21a242e78fb5040735dc0f78d8c83b3373c65081651ab5075e61580f388f6023200cc19d0032003c07982f9058e13842238487107d046e42184e10516183c2298ddc81e700640cb819d0a5e0634175828310d229d41ac84f4803330ac0cc8197033a14bc07982f90236187401880190d9a18fc31e818b183a1f2c1cd81f504960c7c86f8a90823703cc615816f023606144458ddf1a3236c46de8d3d03d200d208dc19d002e03cc61581d71116046c5698ddf079236c46b08dbd1eb207a4125853d19da07d479e87310add046e44580f30a5e075c14d819d185606640b78ddf079236c46b08dbd101a3d642f88ced019208bc72a874d0d16046c3788c5306ea36520ebc82b01e730ac0ce818905d603cc1cd808c81e70bac16f819d08f602ce1608dd2811b34646b081631ba5018e0948866809707946d6402580363fda00bc017030a14bc025802504ce09a40cb82f50cb221a431a8a74804b005c01282f9009615ec297819d032e03cc32b800f058e066461484790af603cc32b8187109e0c44046878b0166018c1068440811b15ec321861f0b320232059c78b066e0fe4031404b8096075c02383590166099c3ec41d7833a005c0c3804b0166005c8168fab0a5e109c0b7847b080502fe6868c9702ce371a059c04b0a5e009417c82a3033a065c1d6846e8097005c078819d017e4154240804b05ea1d9a025c52f112a005c0788441033a06640c380bf1fea120482a8869084e05bc059875903ae1ae474f804b0b861ccc1ab83031f7d075e00b8187033a02fc2408782817f14bc2208017032e0664023857d017e099c1aa87cb07fe405c17340bf802e14bc0128441032e061c427857d033a011c059875908f61114441882304360ffa059c82b004b062400b40198062225200bc52f002e099c1328269003201047ac818f05ea06740cb818b0a3602fc2758c2b03ae15ec71590f50cb211e47428a7507fe0c1200cc01704d209942978197004a005c0ce82f500321e8400b801920d20bbc0cb819d05ea02cc404847d0ecd02ce0ce82c308e5006600b819d05ea006400783a318560214423801704ca06741778019001e0e8c04282f509c22ffc32182691d8e40a43ca8dc6810b138442e84228033005c1778197033a0bd413380850166075c10882b7056a41142ef847b1e9619042dc83f907fe006480741d78586211a059c01705de067417a826904ca1fd4161884f08f6215c3a64085802e0bbc04240259c6613ac36440178a5e06740cb80b30af600940c580f30cae11e4059857b032e009402081990e8e005c0ec83f9070e158c26581d683b3383c44140178a5e0e7c059819d0746003c012818b032e07642708747185601047ac878b00c60ffc0ed816f0d1a21243b78279002d009629780b303b216940b780251e2e080c615825c8407009410a41e59b56334c6d483b31a8d02166118194804b14bc05981d90af606640cb80850406079473b87ef1106009400e83f91fee158c18c87331f79080e3a884c507f2158a0f2c52f016607642bd81e50ea2167443b858a83cb0664059857b0a5e076404281e5033a0e8c00784e118561d1c3ca868c83cb21ec1cc8882810b02cc615852f03b2190c0ce8199032e16940b781e521c631fc73b85d504ba3b1c7fb8085003e00740e082031ffa))) (q (ReplayFast.packedGroup 6 0x4fc68c441b8082035429c417d82fa0a0460a8fb48823081451541d78586075a198c33118ad0b4616886ce8807010c46243f99d5219ca1e7c3cf0c8e0f121edc3f907b50ffe16390f487f312545d843db9412005c4ad43758eb2383c1de837487a714bc4fd849517090f3625d8da6876f12544ba414f829a053c46a41d783ae249a1d4c5f71cb90e8e0f98d20874312444e041cf8742073c50943a18932124450e430393b612444ec41cf892a0c0a0e0c417039e01ca0dfc1bf05b207020afc55102bd0e7e2798a0308361b621c4c00f0f890aae2bb89c7134612ac2688595040e1d5206ec14b0555003600680dc811700340454245801a09120dac00d036902260068088870f00344ae4375801a223219ec00d204508fe006823e866f003471040f5801a03d2198c00d1eb503ee00680fa865f00347ae4327801a158218fc00d0be50c6e24a8310863305344f443118926281a187cb6d143d0c163938842860712645e242f18a9a15542dd4283939e005c14142e185ae3e7a0aec17102b9075e38588f282af3ec40ab41c185ae2a8a0dfc9db05aa26b20b8c4950932258a0aec8e50922238a090c4950a7504665108491142d04062c384d881a727ac10289d6817b177c387407386de141a022c0730089004e0948012816716842084091871218aa034c02f1cd100e601c83d280c321a40ae405f88ea034a022c0750b9900661a283cc8027078435b400d98b6004c2f185ed001a018400c84a3172a11b200cc00d1a8a004c02f8047008a010c258864b1149003600c85e3001a04641548019001a178c08c801707f9006603485470bb6380c17a801880d3003423d40198032308403481010a9e151c2de812080d300642a381c1095e004c2588523001a153c2e082f117963b542e582f88033004c2a7854700d216f400c4069801a01a425784b5037e05c2034c0130a9e151c17980db18b202442df80bd00d202cc70341c1801a004c2a784af0a8e12c40e080910b7e22444218f6118be2dbc24384f717a907060068e2c82e32f9429a412198be004c18d8309095e12c425c8b36820312bc25a81c0801b1294251800c8123004c2a784af0a8e12c42e08522801b151c2ed800d03ae380a034c013095e12c42918884801b040403481210e8600342ab85590122062c7744069824203c408081d70bda178c22180130ab217bc25884b3057201a417b8c3d0586249459e898d1ff6192a090c013095e12c46168b0b16122c44587856d158904062ac81d70bde04045b882b90bda04d42f18ff71eb2006c5ee819d024210fc5b58c3d058605c2080c5e30bda110c080880706360c2464e4101820208b609d80db2005075e17982f5017904062f685e3088617bc25884b3020231545ee833d0c96075c29784ce83af0c6c18488a3172101a6009854f095e151c25885c1017a148c03441718026153c2a38c10817b004c2a784af0a8e12c42e085231731019e3d884870f5d004e03380130f4d019e0b88303094e050c5f780bd01c60d8c03b822d060a004c2f185db00ce18ec17c81f505c2063c0eb8908860b05c4252839a86072f9c05ec17101c60c0c1b180bc860705040b880e308e22fca0b8cc5b0606178c2ed8171060a1d3c31d43058606128c0b881430026178c2a785470962176c31d85c109e62f7c5ec81a308522444490841d121105c617b81708607176c2f1863d18b60c0c11685db0a8e380c23d43038aae178c2ed8639103620bc2a783c5002609de0ce8242845b178c2ed822d05e618ea116cce106ce316c018814304ed075e6178c25045a30020b8c63717da224440e801306360c2425784b9130100c622e803080d3207418d8309095e0c0a009c01300d2050c0b8801717dd05c60348143002605c4070824c82e3004c034830502e2153c2a385c100d2004c18d83090bc615642f784af096212d42ed801703823b547038bd70e5a035431d82ed1c5e0acc0eb43058286036c126c017034505c603480130062178c2ed82f30c760d9c04140698bc6176c31e806900de016c071881b17e501a600985e30bb618f400b8b568027316c007831b0612004c2ab8547094a0e9c23f401386360c24009846700d2042c00d817101b6129c374406982e212c4259801308ba0ce4232846706360c242f185db01b6129c38486e90a5e33ac786801b00d230046278c071892418c5fc8349000e305a0b8c4a3002717b42f1801316e2110c2ac85ef0bb618f4176852f1a01004e24e86230bc6153c2f685590bb618e431e820101b6050418287cb087e14bc17982f718120bb478a824d0c963a5441980131876306c6078bfb067e03b40b88718860b407c0514015802a017408540dd81ba0e8405142a3940a0a8c4ea430389722f943d642f18a9e151c17885bc80bf018402f866285e32fc42e042e7992e35f410c8da685c73fec28787ca85a33c4437d42c58ebe09ec0e142c184f634f2151c20513d10a7665188451ab9077e22881de85170384135428596020b145204283858a2642134cd930ec634ca12ec01f20f109560398075053106460c888388377170c7a385c0803b00740dd419185a21c32001c1910005084e2718522841b26544c98205134107e606d8b5683af005c14287e30cbd057e36f82d505a22742079c84313c608144fb40bf8c3a11044348443008e0edc29b40178a5e) (q (ReplayFast.packedGroup 6 0x1a43378683076a1b1a034c3491fea36a2028c02f02220a1c0ed807102de005478686af190a36b401487dd0072063c6938da7105a00ec09480ed0fd21a8c35086e120163a5c1488da9069e188c8648dae805f05bc6d5802f00d2351c08880391a4e03b40f286a10d1201446428db11e1a316466986311b5901460348d47005204446d580391a4e03b40f286a10e0604a4017806d00ea005410b80510fba101c1d7843106461e8c17d83151b51085e01f81db00da01d400a864f1d2e36cc1a28341068636bc6d48dad2176146420741e58072349c094816f1ca101a60178dab00e201b400a8f33190a01a41a28341068e36bc6d48db32192147485d41e39f5633fa0cdc3971b5100be0178db0809b0bac6d0402f9b5600fc08881db02de00bc64280290072349c094804d1b5a1f741a18e970cde01a435086831a8e18c40768cd30fd2063c6d3404d822200e46938129005e3214014837b1b560a1c038807502de00541c98da906820bf40348d4701da066c0638cd3031e369c21887e9009a1a741d786f7081a0c340f1810f120d078e0388075041611bc53a85210c3a18ea0cdc341007e076c00a8e970d423e0c0898daf084e082a034c1110072349c094828703b605bc0c3818919a620b406385b10772094a017c37b07320e746d68da91b560bf4088816f0072349c0948819005e1f840c386d51a8d00be01f8349005e076c33786fd03c601c403a80151fe214140348a648223366401c8d2700da01d403887cf1b0e38e4140801712210196038801517de00e4693806501da03a46a380f119fd01960b780391a4e01c403a80e30ac6361c13e812903b60a340884039802a010c09a8c2319fe00e46d680e30f662fbc6a3818b031a03ac0008cd302a201dc0ed80651b6205de1cd846e80cb33fc6a380eb02a2369c6d88daf00ca351c03e8cff01d605bc00a8c59190a031c0bb8907072611e20bbc12f020a3cdc34783530d0636cc7da85631b0d01960328c591b61054667f833f06c60d741ab8daf1b52241c6d5812f05fa0ee421583230dfe1a44099c017020901be30e863d183a1b3201ccc2319fe04cc1798d99025a0bac6d3807f1a8e00ac09a8043002a00e40d1816f0316000466987e1076a19dc34386dd0ba236cc03781f503f6361c4358d6c80df01dc70a87cb06ce07946d5842b1b5d00e66118cff02660bcc6cc812d05d6369c03f8d4707a200ac00a806f01aa036c0cc842319a62014642806502ee3cc447388df06f60df41ee83d91b5223ac01c83f50b36131c2648216826704cc0c6813500fe351c00a815102f230dc6694151984604cc0c68cff1b4201fc6a3816311ad04ce6118cff00fe351c6d0816301d6369c14f813302de062c66987e100fa0ed42e486768267368403f8d47026a047c07c82b51b4e0a7c6118cff02c624f2051c4991625020635680aa802b00546d8401983da193a00ac015094636ba00ac0151a4e129400c8427085636ac09980151a4e171c6a38dad069e127467f812f0102321406d8f5919a60ed405140818056005469385c71a8e36b409a87dd02c202040b7819b0316000466983b50cee3fa43438da90bb2076c1aa4081802a3c546934019802a349c09a8019030a1df200cc081094a08b400c8d47190a01ec3ee8dad0896127467f812f02a21c5c17582ed1b4236642e986950d3219fc3928e3f0132214c008809d1825054600a8d27026a12746d6834f19fe04bc0758bf50896241c1848cd301aa062c03d87dd00521e741f0867d0d5602640a8837b05360e2454043e1869e00546938043093a1c0439085d910a6076c1aa8e151b5636cc1d884fb06490c261da81791fce1a1c180c6931f8d08b66a38081094a36b47ac8cd30fc20ed403e817901561a1c349801919fe04bc7e34081802a349c2528dad069e127411680db1eb2334c1da80811a8e028e0bc839106f6028a040c0f7010206140ac422d802a349c00c806500ff03dc0c28ed2803300546118d26802b127420e8dad0602351c0768db1094636bc0ba842d069e0e3411a86a10d12005467f8907003232147fc839d00fe3fd4334401982c20c5a00acdb1094636bc21683011a8e03b40ba82350d421a2424e841d1b5a04ec00a822d190a1f7400c80d51096334a00cc34f025600ec21682350d36130c0ed86a10e261c64184837d1b520d5470a8dab1b660ec427d80188613076c7ed83e51b5613fc3e58db2860336c40788cff061236a420e8dad093a128c6d7842d069e0c0466987e102fe001c3678dab0d423fd4389837b11010c060788cff1b5a061c7ac876915fa32142d183af0fba0f841bd830102b631ec23f43e1869e10b40748127005600ec1f085050dca1c4434f8115046a0a240c08d9905da369a184c30901e20fbc48384a31b610fbe0788cff024e10746d6841b093a10a42198f59190a1f746d884a307de36ba219c41d1b5a03c467f842908360d2424e87e107c21c4434986fa88530ebc57e8423876a334a20dc37b06fa106a20ec4a51b61106e82a8c84882b05d40788d46869b0d346d9409d86f60df47938da8803b007404e43ef885a2cfa1b8c3ef102906ce0d0819f00ed04fe21a8433082a105c2f584610c3a118c301803108ba109c1d783c50a96157c1b88e030eae11dc6fb8db11be637a469e81b30ad603443d1802f0e0a106c0ed8057024e) (ReplayFast.packedGroup 6 0x17402d824c80f3011c021842e803b04a400e406780ce1e7c24a87ae80cf06740334075893612542fc40718546124c187406b8c163e1c37c40658c3e167c73d8eff214a07d41b3806508be01ac1f6807710e20f1406b86da80cb01c411181391dfe411c30f859f214a3bfc1b38e7b03ea01c4111813900ee142c319806500ea0fac1f38e0b1ebe02d4183837901f60cbc0138271087501d61e280af0ab60e1a038ceff06ce39ec0fa861f0b3e42940a1904700ee142c03883eb09bd01c62ee813f078d01ae77f83671cf607d430f859f214a1174660845f1dfa0fb41538077078a0f1c5da854b01621bcc35c85dd09a501a63b683ce80cb0ccc62240599f1a3bfa028cb25124a005c4e6404d8b461ac2025c1e903da16ba01cce7b1dfe1cac2b14033866210e476c402f8ae600ca00ec1e104fa3b0a00ac0391a4e005400e81751a8d007600a80391a4e05fc0c08cd31b4e3d6420a8c8519fe00740b3804c803b00e4693801502fe334c20a8cff01d206046d382ed1b321da41238d8704fa077c36040158072349c0258daf025600bc00a801d19fe04ec1bb8c4717de321406a8dad19a60d3c0288da105e60bac6cc8da7105a03c40858d470046039c30287c10e6e0ebc26e86a11b663dc40ef8c0280a30054017801d19fe311c1bb8c85057a01440b2902f1a8d014600a802f003a33fc1bb8791002a00bc09d8ed502d90076017801d1b4201640288c8480b300bc00e8da101b6235c61481631a8d007601c8d2701d200ac01780151daa012c6d782f305d636646d3882d0e6e1fa43dc8db30d461a8437085cf1ada0164035801d05e60bac01c882d1a4e03a46cc8da70fd21a8c37085cf1ada32140328dad00e201a466940718072349c0748d991b4e1fa4350868900f2031c0be87811b0e089435c4069805e0054179803905d620b439a804b1b5e349c61980890782110421689d880cb00bc179803905d620b46cc8d2701d2369c3f486a30dc2173c6b686a10d121a7433d86f1009636bc39b8db3005604ac01d834f019e3a5c0ef81a900ca334c0348d470ed2089416d829b02b501a604e86ec80cb01e47e987811b5608940e940598d1200bc00a87351daa00e4693804b1b5e04ac01d8bef03463f346d680c501aa32141a78cd31d2e01e47e9878103be36ac11281a903a5012e01c8d27005e00540a1804b1b322fbc0d18dad01aa036c6698c851e3633fc074805902ce36841758da70fd21a8434483b51fcd016601780150e6a050c237805900623c6202cc0391a4e050c01780150346036c0258d990f2203f40f78d86809730cc00a802f009633fc0fc82f3190a3684028c16711ad012e08680f50cc101067ab8676805f00e4693802f02de01446d7814300b2351c076804b19a6010406a83e7031e18d403b8dad1b4e36ac1af84311b523f7c38286a50fd21b3c6cc813d19fd012e0288daf0072349c00a804b084e10c46d583590105012e052805900a236bc0b7806506c60d7c1ac804a80cb00bc28d8059007202940ca8d271a8e03b40b780471b560ee403286a103ca0bb46cc40658d121c0c7f386310f4632146d6836b1b5101660288daf03c6061c66980591b5a1f840288daf0072349c01785331b56011c1ac851a80b306246d3818719a601446d781430072349c01780e306c61b0c03b8d87049608c43fc40518072349c216816f002a01446a380ed046a1a7435480651b5a01641768da7032a0bcc6d08db1053e1e5c71b8c8480b3366400a816f0072349c0288d4700ca36b4071842d032e03b411a86a10e06112c01780591b420be46d8818f19a601a41ae83571b5236ac1dc87a280d301dc62c84030f5605946424065885a127c1c140598072349c2168051032e05bc6a380ed046a1a94392812b005e00540cc82eb00ca369c110849f0e6e36b41b28db280a300e4693818719a60144027805500b204ec0a08cff1b32077c00381ed098e36ac6d981a91e39014601c8d27085a01446cc814100b303c402c40658896163c6188403067e01da02cc1891b4e061c66980391a4e10b4225802f002a33fc07480591b5a038c0a880770d86100c6c3824b04621ffa028c1891b4e00e4693816f002a09ec08b8a8f002e03c43e8402f82de076c088828700a200bc01c872e805f00bc0c48d4680a300bc6a38071021100be028811102de005401780391a4e04a407680650b1e109c08986a50e4a01a46d78383186236b41a5819a80d300e469380ed02de044409480150b1e109c089869d0d2200bc0a3807480cb00e469380ed022204a40178051028e05bc032842702261a7434880691b5e01d603a82eb1b42174c78d8cfe80eb3d640ca4065805e01440328daf00d3127c6d883991b59019600a820a805f0194642807b00a20dec017811102de005401c818f1a4e369c07687e90d3a19ec00b80990fba0f044104065990a01ec014805106f604440ed816f0002334c06380391a4e04a4076806518061764350867d0fd202646d381650099019601c8d270252031c038806d00ea01946d683511b66158c6c3827d076a19d2032c0651b520e4c6d8406580ca0d32028c05119a600040a380691e2e3212034c1110072349c094806d002a00bc0ed807502de00a406380691b5a101c1d78ff51fce36a43438065069a1762034c0c7012600a408880391a4e04a401781db02de)))) (q (q (ReplayFast.packedGroup 6 0x1a1c00585d9025a36dc10081fd03e6375408d81cb1b19008e03f8d53004a10dc6e684271b9e0d0c011816f0316047466d80cb0c620ecc02086851b960bec33d8dd3021a069c6838c8f0c2e41f2011c025086e37346e783b1068601fc01f84350872109c09a8c3f18ae3ba401180f91a0e00ac03d82ef002a03440408dcb0f461c141768db701ca04b402b408186be4194362846e80f737346e783b11aa6371c15a817b036e020403d83c68103026c16789e8804b04d409180251db101ee06a8e06804b171c6a98025191e01ec0778d070f1a039c0b7818b031a055466d80c7010103b61d783b9066a3732040c91d032a1224241808081cb36dc0f081e7040500a603f8d52803336dc0f381bd1aed0046071840f1e1a323c1e08dcd086200ec076817502261a840e28db7075e0f046e6843101da05d408986a10e061e8c6e586a30da61694786801101ca37541a3832305f606fa008cc8f0052005406681e90032097c6ea82970021071609c80671baa00540f5871a837b36dc0f081ed1b1a06f46ea402d9a0e00b46db81e71fae1e9476841bf86ba0c520d7c4a51ba5069e1ce825883370bfc1df83951e3a13940d783bb064d02c60ff80b08207128c703407783e201da020c3b90081025e678817f1959014e695817f19ad001601d81e70702040c0298695000a025a0cac19512da24ec0cd89670bfa23ec1b9892a8337066c4b4893b034e14543e941a78af2102c2658f6a8337162449d819512da23ec104892a832b2cf4007896a831f11d46b0417d80ca3e4209fc13f160a05f40ce8495137d05f609f8b05001e121c1c7413f827e05160078050827f02e40078145177e31ec1638c350aca04fc2c48195031e05f47b6907504da3ad42ba418f858e02e40078145177e31ec61a8565032a063c09f8257033612544d184ab0b12096c4cb886106da424c1148678832b063c05c8c7b027e1eb40ca825704b6066c24a89b083370b1c00782dd041e385c17c8b77102106560c780b90bf6182c0078c7b058e159409f8589032a3ad4745826d028e20a42488493092a1d741cf85ae832b003c05c818f18f604fc3058565092a26c44ef82d50922164c249839e831f02e463d813f0b1216940cd81bf031e1be40ca8a1b16a22ae43c9825b040e109424d84991c9a08cc5e98ba3038a2f0a0cdc0b918f60b1c09f81a682fb182c27e824109d1051609f80b9058e31ec0a2817d0336069e75a826d13862b2458f82d70e89066e63d80b9031e28920bec49d0331051609f800f145904fe007819d071e121c00b891a817304fc05c85ff02fa005c0a2417d8bfe190c00b823b046d04fe05c85ff058e003c49f83851c563a1441040b9817204fc0be819d11ae1dac0ce8c7b058e15ec32c83750bba069c121417d827e31ec16380b9002e066c2bd865906ea17742ef88ef034e05f458281c9892a06ce24989bc834f15ec00786431152166c1f887fb0de6099c19e89710a5105f663d82c70cb2175c309857b002e0dd425e817d034e2c7a0bec017034e2a5457689c305b20c2c04a849b192205f457c41a7802e12544dd836d0555066e00b819b16462bd452789cb166a104c1b6814b107a41ba0cdc017141504fe00787a90a8204fc00b8384827f1ea40a240b98c86163c05c80170ad2073c454859b07e215ec1ba8267027d028e0cd80a31385066e24a83a0831f06fc0c74145833205145e74199890e2a920cac00f14fe1eb453e818f8df21e4c39f8f6d10fe063c5478b04831f0b1c61a8b05212612820c4caa71ece2aa424a819d134d061e0ad868c82fb0bbc4544151853605bc169814904e901ae035815107e209da0a8c17d02a201ac22f845b00b6182c48b85fb089603d427986270ef21dcc3b88e590cca149473c818f030e06220c7c0150c1614c4308890d0b0a1664741841f0456136c4984189928e124c4a241878db601942cd874707f2252a0a8c15102da25da035c91b02a205f430589170bf6112c0c3898f031201944c584f900d6189c5118773210209fc49a418982a214fa0c3c493092a235c48a818702fa245c2fd845f08b6112c032818f031224340e38e83207a1e3c3328eed1209063e4998a111261062604c8ad282a3061c48b845b08ba112c2ff82c718f60dfc25183ff1d3a0d841658147031205444c1894f0a4e25d20c4c4a3030e3a7416f8065048505460a883d700d5061e0ce88d7092a26bc0bec45d12ea05b624a8157833a235a0a8c94d130e0c74291898109ee25ca032c33300c904fe19e83cb06e2010e02181b28277010c0ab4139808611a2095c043089d04a60218538822f010c40b41118086199a084c043080104060218b9e81fb010c3e340fb80861d3a07ac0430b89035e02190e8818b010c1fb40b58086202a047c043011d02c60218e14815f010c3f840a580861faa04ec0430fc90266021826280f3010c3ef407780861f62033c0430ec1017602186f480b7010c3eb40278086009a025c04300ed011e2fb85670c921e1439e87870e963964256858709f20b34508860d19fa169c023804b0b5a04c41b490410ea61aec11381a70391011e2c384f902023e542d64043813a02643de836f00ce017402d824d013a011c02184a7094a11042978078813b011c021809d0882126424a889e813b05bc02e805b0346129c314407980f21f0a04cc19d00ce) (q (ReplayFast.packedGroup 6 0x1f2c2528025033a0bbc2db85b500ba057c0eb86430116056c1e3866b00e101760ff80430a2e1694070819f0162129417a82ef0c2a02e432285b70c120c7c23f805d074d00fe01f8d3280d336e46ee86251bc1019e3b3803480c70ad41398ed280af248c0288f6d123d01560eb800080a7355c0b18d0c809f325c0b38d0c8083014c04b816718ca05fc638403f84fa364a01dc12102310096132819d05ea0bbc12b80251c5630d40078023027e1f8c01d88d70b1200fc4a18939128241d449b403f92f20b4c7b683b680771f8c028803b057e0544106403b95c2162439d8707092a2b72016c2fd087900a60148034804b09840cf8099033a0bd4177802303ae3ec475a8e8b00fe179c2f88273004a00b201ac8d711e6414c16b8910805b110c0ae802990661264141402588b603f41ac80730ad1008e17a8000803b02cc09580790c7d00667ac800a802703742fa8b748023150c0a681491335002e61583c8800f0d9c2b14001800e000466d80c7191e032c6e78c591ba500067ac8007191e03346d08c2b000234bc68382f71b6e013c1778dc7030200d2003c0131ba2001c127800b000e127400980011a5e30ac68380df2182374c071804105a1002e003849d0026374461f849f1b9e0064005833f068a026c044400b8032004c6e88007093e373c06c8dd30002037c24e8d2f1856341c093802b007630fc00890cb06ba0e4c7dd800b01123fd417d866f075e2fac6e6401180263744003849f1b9e00641de80d91ba6000406f849d1a5e30ac68380e9024e00ac01d801d075e0f041e18dcd0882008c19283230f46135417d8dcb06ba0e4c00580691112004433785791aa61a6c0128234804700046978c2b1a0e03a409386ff0d22041a00ecc2b1a0e00046978afd1e5a354c3c681750c0100660098dd1000e127c6e780d90002037c6978c2b1a0e03a4093802b007605bc11a869d0d421a440168e970016432c099400b86ba076c00c81410095001e009800101be004c6e880011a5e30ac68380e9005a0074003800b0719001e01f801d005a00a438880131ba200046978c2b1a0e03a48658dd300161c6454784a51b9e001c0118cda800f004c6e88c2b1a0e000469780071102257c6e640238fce008a005c001001634ba01fc01d005a004c6e880011a5e30ac68380e9024e00ac01d866f0d36002c11a401d805a004c6e880011a5e30ac68380e9024e00ac01d8db7003a363401f866f00c61a6c6e38235218205d406a82470326354a01fc0131ba200046978c2b1a0e049c00c8dcb2196115c38f86911ea100b60098dd1000234bc6158d0701d2049c02a834f06960d4c1a28dcf1b9637546e681391b6e00b408a86a30d3a1b8434886fb08aa0a3a016c0011a5e30fc13e819b1b1900a60098dd11856341c0008d2f187e1a7c328802d069e0d2c1a983451b9e372c6ea80291b9900b60008d2f1856341c34f86510026374407482350e42049c015903b08b20a246db800b85da002a014c19b1b1a09f409c8db6804737540f582f71b41004e011801302de1984007847b1ba5004e01480011a5e30ac683801306be0d646e6802d08621b3a016cdcb1b9e000469786a10e063f7a009c0291b9e00046978c2b1a0e03a40938143010611bc213862302261a8c35086e1005a36dc0098d8d00ee00540f48292805b00046978c2b1a0e049c015803b00ce18dc00a8dd501a20d4437540299ba60d8c0a18176804b05bc0008d2f187e2bf43b483c3048a002e0c08dc6801312945f740019846002c6e880251b9e0d3c24f8d07005a002466d83b5000205bc0c28d530f1a0e441bd8f16800300946e7800919b6002c6e8849f000227140bc8028800300946e7800919b60ed400584a903420002004c02d1a0e3d6401f400180163744683812f005600946e7834f093e02042138135187e000466d80cb00ae323c03d8dc70306002417b800d1b6e151404890cb10aa2cfc0f681e106f637546c6823f0141024610f80191dbe354a004cdc703063744683812f00560d3c24f801505f208bc05680090d0e375439081012196115a03dc00b1ba2341c097802b004a373c1a7849f0102109c17682ef1b6e00540f484e70e46141486590e706f609747fc4057805a341c0b08028807f1e34014402d80fe354c02b802d191e3d6466d817902ad00b60058081084e37440128dcf069e127c683807f1aa603ac5fa90cb00ae04bc01580cf01223fcc1bd8ff51b9a00fc1d8819d11ae01ec0bd87111b8e0f8c17685a51b6e01bc016801910c635dc3408dd4812319f403dc00b1ba2341c097807f0602354a02bc00b1ba200946e7849f12390096040800b1ba2038c0d780911aa6374c03d818b023a04346838041025e03ac1ed8057020a1a4c0128c4d191d01ee0d7807a81370f046e6402582de062c0128cda812306bc07187b2810314bc78a407b826a2fba02bcc590f190106865809106ba0e4c24b84071fea1232012c07d0d0e1aac7f3848502a5002e00580238946374a005c135004a008c005811d17dd002e01183630fee01fc6a98025087210dc2138135023e062c0c68cdb1b8e03b4005810d1a0d002e66d807d02de038c1b18dcd0082005411780c90152002c34383470d26375409c8db7002e3f5a020cdcd03fa03ec36484ef1b6e37546c6827909ad002e0158cdb00fa076c01f80ab0082) (ReplayFast.packedGroup 6 0x7e4002805f05e6036c17687f5000204f43cc873902c6140202fc0db002e0024062809f0036042c0464049802e00440fc800500921d9478b4049802e00440fc810916e5008600b8011009207e2008c05f01aa0bcc00882ed0002005c0eb80210ce200b202fc05d00220bcc176805e8097010400b8ed500c601261798011186a3c5a020c2f300020bcc17690170096012409f802d0ed203c403f801706260102031c2950cda0bcc176800100bf005c0eb802d0042207c338401185e6005c002800f04aa0a643368ed503e6080461a810f0002017c008816b027e1f8a008ce2b002e002420483611c1200442eb8fd480bf43d400480f48023075c00b80050fc6148c0b583df0012004428f405d85e60002025c01705da0014024820f00be0a6402e804b0495017e03683a280bb005c00282ed0532003c06a805f00ba3484107803e80bb017414c405f8532003c025803e80bb003c745803e809700141768fb103a207541078e8b04a22bf406a832d0095016e20886bc80af14b4575405588ea39dc02f405380a6125424c8a7680a7266c2488998809f246c243891d02da246a022c19f0342001408b85c2802301140278095002e358409f8010809f03c4022809300920b1c3b34049802e056a022c37b0f9100fe1648054806b0064401402d802e0a0a014c00505f100960948084800b00a4016802505ea00140008283091e0e2a002c13f05ea00040028549147500b600b8029800a00942c6400598560012011cddf058236f2006c2c504d1001601482f505ee0bbc000800d000a0b1403f802302c6350c13c8d4a80470bbc17b800d000a0b1403f82f5005a3a2c0e34005800a0bd400b82ef0472008c159802d80ae0032011c2f5000a003400b80e1032e1b240f88001004a0bbc2f385f103620ab42d480450046055409d8329087e163a011c5df03ae016c704400d85ea0004002819702de00a407082ef004607c400681851a6600b418b902d009d00b621684311bba18d46ec400d80520bd400082ef000a05bc01280531aae24740068d3309160c5a006c2f705de36e4012816f123a04b40c5800d19bd008e01482f500020bdc1778db9025a00140b7802504d201fc0c580531aae337c48e800d80fa121c353400580520bd417b82ef004600347d88021000236e43da8d3304d208e42d4823d03de0adc66f8d7d202e325c0279053018e0012010c07f00c500360068265004a1cd4010802d05ea38ac0079042805b0bd402a402181c20094703802305ee0bbc31f8034801b008c01282f501c20bdc17780211c56003c0d187351c0e04d41c7800d211a00d2006c00f05ea38ac17b82ef21ea1ff4028806910be15ec32185b5001a086c64b844d1b8208746bc402180460bdc1778db905ea0004012802115be123c4dc4021805204b401182ef007e1ae42d48d7d0042079c7698d33009200b201fc12d1b2600fc0f0807f1aae174c024c6970dc20814149402d85861c72011c2f501c20bdc1778023005a0124000805d00fe3b4c00d80f901760ad46c48d4b19aa0a7c118818880bb0bbc17b82f5004600b402481c31a5101262d48fb1009100b617a800100460bd417b82ef005a0c847d88e8b208a405c6b8821d1911008e17a82ef04f60c4c011805d005a3ec47459045202e0c84691821d18e5017603f8e8b005b0b5c16789b8805300a401682f704f2340a014c02919f5016e23d813f00af0b3c49e402980520094177805b00ae343202dc0e1026a093202bc2f5000200a403f8cf7053e0bbc11c82b7122500b61778d0c80530bbc6868cf305ee17a2012c0250052042414582ef0052003c0cf810f004a067417a80e105ee07fc31f810308ba3c5402a84f10c2a000402d815d00820a0a014c19f021e00940ce82f505de095c014802d00ce01cc0f8805d00aa38ac61a865d1c1241a40af815b0a8a175c276805100ae210437787e309f21d22039c02d004a0a2a033c0fb011e12a202ec2ef05ea3ec4014819f021e06740708615208a019c000405b8ece1f32016c029033e067402d8267016a12a422d80fb104e15a2014c4a3005a00a4012819d05ee0bbc0af803580d20142014c02d09461294012819d05ea038417786451f6213c42d4805d00e600d403b85df04e63b4c2218fc900f62eec709802903ee06b2014c19d05de0bd407084a5094600b402e8073006a01dc139813f1da6110c30a8029000101ee0398035005a0bd4177819d00ba128c252807704e63b4c221856880ef009417a82ef1f6216a40ce80e109e2191418f82b5056601fc2aa855f05e221a427683cb08320cea01ac2ef05ea0674070802509e23ec425285d70bce0acc82286150a9a15542af8e030796000401a828309360a12039c4a305ea0bbc03b85e7056a01cc03f844080ef0bbc17a84a3033a017421f8073833a0bbc17a80e1004a13c425283c70ae101762ee85f10bca0294039402d8946067c0ce82f501c20bbc0ff87cb00ba17c42f28777005a01ce60682b4805b00940ff82ef01c200b202ec1ff00860384012805d0a1a09aa016c19f0f9602c425184a5021e067417b802c80bb03840ff819f0f9602c425184a5021e00940ce82f505ee0bbc02e8f1500fe392415a802d82be36e46868ddd1bae37646ed8131084200b202ec2f50002128c07081ff033e1f2c2208621004a09ac0ff80e1033e))) (q (q (ReplayFast.packedGroup 6 0xfc038845d11ae0094016805f0342025c000807f017a01bc175880d057602642a6855f0082019a038c9c10922270a02ac1991385010e0d581ef00e10066002804300a9002e00580188043008400c40719d1a0062035ca990031018e0dd801880c31b6c00c405f8b4a018202bc10900310156308801880a71694295404b8a1a0062022c59d0031010e2cd801880670fc400c40318b860062011c023135a3dac0428a370efe14941708aa2804712544d140199646125401c89ca800f1cd476a8023026a068c1ea80d5000e0194051809911ad001e01181350346035439a8ed507aa1fdc6118019000a0bb40038031071e030424f87d503b2235a018c00700460bb439a8ed5026a0f543fb8c2300ca04940378056800f008c09a81a301aa1cd476a87f7000e10dc03283c70fb6018c4de402380ca029446b80191856023200cc3fd0062068c09a800f05e60bac76a8735000a019405f85e108820064011817307820222011c023136d006615782370032224c199852b013900c600782eb01c6036c6158065006201c41574031923a271401a81830d6900be5ab802880570fa46ab401fa0a202ea009c03901aa3b4c00d80ba801f001c01c800300621982003c00700060aa2003c01707fa000e0d0800f00f2188c00984a3033a000c62e8c2b094e001404b8143002a36f468c812d039e1cc4003862d0c6607ec6ca81b51b02069469e827d0f6e096c0dc400f800630ac25184a7093a001404b814308d604dc1b3835f0e6200546fb8dbd1a3237cc10a81e9001d004e0018005028604241d6846a8007007c0358003033a128c253800502b60064031845d0896014400a8df71ac2015430580130ace16ac1d4401f894601ac0ce800302b6006425380051126007c0258082803f0064031400d830632fa001cc2b001a01ac22e80050c8a06740d084a3094e025c00f85c3008a001c03e803300be0bac001401f812e003422d804303b601ac002819d0342128c253849d002a017c175801f0e62001c001843700fe160440680988007000c40982b11a421da200fc44b13c6007c21b8022803f1eec6fb8dbd1be600ac007c12d0ab90036006819d02b900360ce84a30286001425381a11856023c175801f07921c541588f15012e15a4029800f039e1cc400a83670ac6096c690800d00f62692007c1a1001e00bc54c401f811e0bac322819d0342129c6148ff71eb23b1c108801f0036026c7f180a1099a26f2050c19d0141023e2518c2b033a017c0ae40778dde00b424c808e80bf017c0464073816e01ca017c005033e0b8c2e1400b8152002c00283ad094e170c36d804303f601dc7ac8893005d01de6c0801507f6329c10c8996805f20d44de400b938602ac0548005094e170c1d68143057a0dec00a81a105d60bcc00580430ac6377c6de81fb1b2a360413c822b00ee053c01740ab86f6235c055876720aa0232055c37b0f9200040b280f11ac102a64e184a907e206ca005c2650b8614c470781a11e2e040c00388d710220fcc005408393d2020c4ea826f11ad015622e8054805f26b44d5802f1351029669e81751ac1028e0518cbd02f63372051c18302f23552050cf150ce1017e80b87668093012402f409f8bee3da4749903c8097012c41a409d802a33b46ef8dfd1ac236f439881ed0add026e1e38bbb015e0ce204ccee90791025e008804e8127083c061407783ba1afc16d4009801201da01dc009007502460048b26807f002401f402d801200b2047c0091065022e0048a80810b002455d40838012281a040c009139d01f6004860880cf002423f40639ac205e467640078286001a02dc05b13c1015600486d6804b117430e819f034200443bb80bf004a18fc1ad811f0a26393a025cafd003101260be8e7b06660702004c00900c5008625285c0801300240108145027e013c00b805500ce125402480d30096005c4dd90bd1371019e0278017004215ec002886f03910156010813f009e005c0ad847505d20152010c13f107e0512007c4a90db6154c0a18066801339dc61584750c0e38ac2bf804f001e04fc00b88ff0142067c00482eb0042061a03dc16f014501de03b849b06362ea203bc311144101d62d189a480e70c1c0134071853a127c394406d810e12740ad904b02b203dc07f80051daa1da406a82dd041e34842c788790885019623d80638072051409f806300ca08144e2848713dd0196150806380c6123c0cc8b4e80c704fc0a28205091e0b9202fc33300ca3cac1e38f530881017604385910881015e86f83a500ad015600b813f00aa005c0ad84930632063a025c0171395012600b89c6802305040084041874e12941d54039802e013a010c13f0549002678b86550ca60bac23c84a3002e04fc0ad810f0012001470780390082168c010816b0a462ed47d690b703522622020c07500e100e600b80051eaa383c78b81a1027e056c0878041004205ac024804b061e028c03a861f0eee0cac01c404b892212540388775016e02740be40498a12035a020c5a1000a3d541258251039a157c06b83cb1e2e005c09f815b021e0014010816b0f96084c3bb856880430c1424a80f2802301040088f59002e001417680490496004406d802105e61fd402f805c8093004406d804900960f5440082990a223ee202fc191079a20e2024c0210022012402582f3002e) (ReplayFast.packedGroup 5 0x21c3b48d2103de0054004861f1eaa1fb2001c0030002377a001c00700fe00640038003034230a4002816f110e129403f80010ed2083c69081ef006e3c74220801585ce34cc6ee842d148900263718053002a0b9c64b8db91bba01a46f080cd0fe618ba000c04f002e0004005800905961da400c804f002e0082004c005005a003c01c80090596083c012801d0036007c000402780c600c4272806a803f01b41c7401d859600b40078009009e004401c820f004a22541fe4009805a0684001819f0596083c012804f057a002401c800b0002051c8258d210e2a0074281801b15fa021c124802701fe00cc252802b184e3c742b1817d009633045be801f0f120f4c3598169012a2912019c1811a79006e01c801a805b0b2c00940098072013c00882cb0052003c443800b041e00940028001001200ec2d1804d0882029c02e8f1d005700f4018402580720102011c66d16ad007616e820f033e001404b81a10c7e02f400e82bb184e3482010c07f0001007e0128d37085a37c200dc00b00331d0466f817f1a65004e04b8028801b056c000400782de0006005800d02ea05e40098cb50002001c0098003007e006404985691e420aec17582b88033000c00c80330115004e00d800d001605ec0bc803f0026337a00dcee9000e0004002800d001605e4175803f1da6006c07c8ff7057215342aa80210055000601f8005000e0684006800b02f605e4000801f005a19c47748041195a083c763802318ca096c0b0849511f9007e000800d001605ec0ba80131a65000600381a1033e000c00582eb0002007c139811f1e4201ea000c007006a1294175800b001a05d40bc8cb51da603e415c85550abe0f2c1218009029620c4000403585d6001c0d0819f001600340ba8179009200d47748cb5003e177c2f38336806b0bac00381a10006002c006817502f200d465a8f59003e3c8403b8170806b003400581791da6006c7fb802b806a013a006c00b00aa00ac005805500ae00346ab405780aa00fc009c013041e010200fc2dd003d0156175800b00a3000424a804f10620242024c645007d011e1de8060808301fc4808ed2807b1dec0c08037880a00c2016cccd02f632e2012c42b1a75002e00589c3137e0094028860b0102124425f883703661e1c3bf874b0a4a398c165803d006e00b4741802300e2015444389c902fa0ccc77f8ef1082e41ec0398110805b16240408567060600b44f0403d8c16020441b877f0a4a398c3c3874b1cb2159c01e809f213e33f4023822b00e900de2c480810ace27b402d802d80b20122005c9c300aa06cc00c80550102019c005402580e2015401b805500ae)) (q (ReplayFast.packedGroup 2 0x194412848f14910026002800700fe006c0078007202e01fc004800302de000400982b11daa1cd400c876915fa011c69080450086009c02e80148027000c0b780230051002600e8009001f003c009401d800e01fc00dc0d500310026001816f005e001c001901700fe05bc00082b105e603c476a87350032) (ReplayFast.packedGroup 1 0x9e005c005800d00020bac028400182de221c0038009009e004400180050002003c31f901710b2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23621 : (runProg 6 (evenMask 217) (s23621,get4 s23621 0) p23621).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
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
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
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
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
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
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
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
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6076 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h26 h46 h47 h63 h64 h78 h80 h86 h90 h91 h96 h106 h109 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u16 := (R u80 Z758 80)
  have u32 := (R u96 Z1606 96)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u63 (R u57 (R u53 Z3116 53) 57) 63)
  have u127 := (R u63 Z3211 63)
  have good : Claims4 f s23621 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4221 u109 109),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u68 Z1016 68),Z5005,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2073,(R Z6086 u46 46),Z2073,Z2073⟩,(R u57 Z2954 57)⟩,⟨⟨(R u65 Z206 65),Z4528,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1358,(R (R Z5170 u86 86) u109 109),Z1358,Z1358⟩,⟨(R (R Z2400 u78 78) u106 106),(R Z6825 u46 46),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,Z3378⟩,⟨⟨Z436,(R (R Z4762 u78 78) u86 86),Z436,Z436⟩,⟨(R u65 Z1692 65),(R (R Z5371 u26 26) u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2692,(R Z7124 u46 46),Z2692,Z2692⟩,Z3645⟩,⟨⟨(R u47 Z724 47),(R Z4890 u78 78),(R u47 Z724 47),(R u47 Z724 47)⟩,⟨(R Z1946 u46 46),(R (R Z5664 u106 106) u109 109),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u117 Z2785 117),(R (R (R Z7563 u46 46) u64 64) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4281 u26 26) u90 90) u109 109),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1100,(R Z5034 u109 109),Z1100,Z1100⟩,⟨Z2151,(R (R Z6400 u64 64) u128 128),Z2151,Z2151⟩,(R (R Z3050 u91 91) u127 127)⟩,⟨⟨(R (R Z279 u78 78) u86 86),Z4594,(R (R Z279 u78 78) u86 86),(R (R Z279 u78 78) u86 86)⟩,⟨Z1453,(R (R Z5212 u91 91) u106 106),Z1453,Z1453⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R Z6873 u64 64) u128 128),(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,Z3427⟩,⟨⟨Z541,(R (R (R Z4794 u26 26) u78 78) u90 90),Z541,Z541⟩,⟨Z1782,(R (R (R Z5392 u26 26) u90 90) u109 109),Z1782,Z1782⟩,⟨Z2710,Z7202,Z2710,Z2710⟩,Z3727⟩,⟨⟨(R u96 (R u80 Z804 80) 96),(R Z4918 u86 86),(R u96 (R u80 Z804 80) 96),(R u96 (R u80 Z804 80) 96)⟩,⟨Z1970,(R Z5725 u109 109),Z1970,Z1970⟩,⟨(R u117 Z2845 117),(R (R Z7651 u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩,(R (R (R Z3985 u26 26) u78 78) u90 90)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4306 u26 26) u90 90),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1163,(R (R (R Z5077 u26 26) u86 86) u90 90),Z1163,Z1163⟩,⟨(R Z2237 u111 111),(R (R Z6598 u64 64) u128 128),(R Z2237 u111 111),(R Z2237 u111 111)⟩,(R Z3104 u128 128)⟩,⟨⟨Z332,Z4663,Z332,Z332⟩,⟨Z1509,(R (R (R Z5315 u26 26) u90 90) u91 91),Z1509,Z1509⟩,⟨Z2585,Z6946,Z2585,Z2585⟩,Z3506⟩,⟨⟨(R u80 (R u68 Z589 68) 80),(R Z4820 u78 78),(R u80 (R u68 Z589 68) 80),(R u80 (R u68 Z589 68) 80)⟩,⟨(R u4 Z1822 4),(R (R Z5413 u26 26) u90 90),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2735 53),Z7323,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3782⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R (R Z4943 u26 26) u90 90),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z2010,(R Z5789 u109 109),Z2010,Z2010⟩,⟨(R Z2909 u128 128),Z7736,(R Z2909 u128 128),(R Z2909 u128 128)⟩,Z4086⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4382 u106 106),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u96 Z1213 96),(R (R Z5128 u86 86) u106 106),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2276,(R (R Z6712 u64 64) u128 128),Z2276,Z2276⟩,(R u63 (R u47 Z3231 47) 63)⟩,⟨⟨(R u80 (R u68 Z377 68) 80),(R (R Z4741 u78 78) u106 106),(R u80 (R u68 Z377 68) 80),(R u80 (R u68 Z377 68) 80)⟩,⟨(R u96 Z1587 96),(R (R Z5334 u26 26) u90 90),(R u96 Z1587 96),(R u96 Z1587 96)⟩,⟨Z2646,(R (R Z7015 u64 64) u128 128),Z2646,Z2646⟩,Z3586⟩,⟨⟨Z657,(R (R Z4866 u78 78) u106 106),Z657,Z657⟩,⟨(R u68 Z1860 68),Z5525,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2752 117),(R (R (R Z7394 u46 46) u64 64) u128 128),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3829⟩,⟨⟨(R u4 Z978 4),(R Z4961 u91 91),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2052,(R Z5835 u109 109),Z2052,Z2052⟩,⟨(R u121 Z2935 121),(R (R Z7796 u64 64) u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩,(R Z4146 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4246,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u53 Z1032 53),(R Z5014 u106 106),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2079,(R (R Z6166 u64 64) u128 128),Z2079,Z2079⟩,(R (R Z2998 u90 90) u106 106)⟩,⟨⟨(R u65 Z213 65),(R Z4555 u106 106),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1403,(R Z5184 u86 86),Z1403,Z1403⟩,⟨(R u47 Z2406 47),(R (R Z6838 u64 64) u128 128),(R u47 Z2406 47),(R u47 Z2406 47)⟩,Z3386⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R (R Z4768 u26 26) u78 78) u90 90),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1712,(R (R (R Z5376 u26 26) u90 90) u106 106),Z1712,Z1712⟩,⟨Z2696,(R Z7141 u46 46),Z2696,Z2696⟩,Z3674⟩,⟨⟨(R u80 Z734 80),(R Z4895 u78 78),(R u80 Z734 80),(R u80 Z734 80)⟩,⟨Z1951,Z5691,Z1951,Z1951⟩,⟨(R u63 (R u53 Z2808 53) 63),(R (R Z7587 u64 64) u128 128),(R u63 (R u53 Z2808 53) 63),(R u63 (R u53 Z2808 53) 63)⟩,Z3878⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4288 u26 26) u90 90),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1131,Z5044,Z1131,Z1131⟩,⟨(R u47 Z2190 47),(R (R Z6448 u64 64) u128 128),(R u47 Z2190 47),(R u47 Z2190 47)⟩,(R Z3074 u64 64)⟩,⟨⟨Z302,Z4611,Z302,Z302⟩,⟨(R Z1471 u61 61),Z5228,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R (R Z2501 u111 111) u128 128),(R (R Z6883 u64 64) u128 128),(R (R Z2501 u111 111) u128 128),(R (R Z2501 u111 111) u128 128)⟩,Z3443⟩,⟨⟨(R u4 Z554 4),(R (R Z4802 u78 78) u91 91),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1794,(R (R Z5397 u26 26) u90 90),Z1794,Z1794⟩,⟨Z2716,(R (R Z7247 u64 64) u128 128),Z2716,Z2716⟩,Z3735⟩,⟨⟨(R u65 Z840 65),Z4925,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1974,(R Z5730 u109 109),Z1974,Z1974⟩,⟨Z2869,(R (R Z7666 u64 64) u128 128),Z2869,Z2869⟩,(R (R Z4009 u78 78) u106 106)⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R Z4332 u91 91) u106 106),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1174,(R (R (R Z5081 u26 26) u86 86) u90 90),Z1174,Z1174⟩,⟨(R Z2241 u111 111),(R Z6638 u46 46),(R Z2241 u111 111),(R Z2241 u111 111)⟩,(R (R (R Z3179 u46 46) u61 61) u64 64)⟩,⟨⟨(R u4 Z340 4),Z4678,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R (R (R Z1551 u78 78) u86 86) u90 90),(R (R (R (R Z5319 u26 26) u90 90) u91 91) u109 109),(R (R (R Z1551 u78 78) u86 86) u90 90),(R (R (R Z1551 u78 78) u86 86) u90 90)⟩,⟨Z2605,(R (R Z6970 u64 64) u128 128),Z2605,Z2605⟩,Z3538⟩,⟨⟨Z602,(R Z4842 u78 78),Z602,Z602⟩,⟨(R u4 Z1831 4),(R Z5457 u91 91),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2739 117),(R Z7349 u46 46),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3789⟩,⟨⟨Z938,(R (R Z4947 u26 26) u90 90),Z938,Z938⟩,⟨Z2026,Z5798,Z2026,Z2026⟩,⟨(R u57 Z2917 57),Z7746,(R u57 Z2917 57),(R u57 Z2917 57)⟩,(R Z4092 u109 109)⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4470,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u96 Z1228 96),(R Z5139 u86 86),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R Z2290 u106 106),(R (R Z6730 u64 64) u128 128),(R Z2290 u106 106),(R Z2290 u106 106)⟩,Z3335⟩,⟨⟨(R u1 Z389 1),(R Z4745 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u96 Z1634 96),(R (R Z5352 u26 26) u90 90),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2659,(R (R Z7026 u64 64) u128 128),Z2659,Z2659⟩,Z3594⟩,⟨⟨(R (R Z676 u16 16) u46 46),(R Z4872 u78 78),(R (R Z676 u16 16) u46 46),(R (R Z676 u16 16) u46 46)⟩,⟨Z1871,Z5538,Z1871,Z1871⟩,⟨(R u53 Z2756 53),(R Z7508 u46 46),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3837⟩,⟨⟨(R u4 Z987 4),Z4968,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2059,Z5843,Z2059,Z2059⟩,⟨(R u121 Z2939 121),(R (R (R Z7814 u46 46) u64 64) u128 128),(R u121 Z2939 121),(R u121 Z2939 121)⟩,(R (R Z4157 u86 86) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4260 u26 26) u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u117 Z1067 117),Z5023,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u57 Z2086 57),Z6206,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z3003 57)⟩,⟨⟨Z225,(R Z4563 u106 106),Z225,Z225⟩,⟨(R Z1419 u32 32),(R (R (R Z5198 u26 26) u90 90) u106 106),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u63 (R u47 Z2413 47) 63),Z6848,(R u63 (R u47 Z2413 47) 63),(R u63 (R u47 Z2413 47) 63)⟩,Z3413⟩,⟨⟨Z514,(R (R (R (R Z4784 u26 26) u78 78) u90 90) u91 91),Z514,Z514⟩,⟨Z1744,(R (R (R Z5380 u26 26) u90 90) u106 106),Z1744,Z1744⟩,⟨Z2700,(R Z7159 u46 46),Z2700,Z2700⟩,Z3691⟩,⟨⟨Z742,(R (R (R Z4905 u26 26) u86 86) u90 90),Z742,Z742⟩,⟨Z1959,(R Z5708 u106 106),Z1959,Z1959⟩,⟨(R u53 Z2819 53),(R Z7601 u46 46),(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3883⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4293 u26 26) u90 90),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1146,(R (R (R Z5057 u26 26) u86 86) u90 90),Z1146,Z1146⟩,⟨(R u47 Z2207 47),(R (R Z6490 u64 64) u128 128),(R u47 Z2207 47),(R u47 Z2207 47)⟩,Z3088⟩,⟨⟨Z317,(R Z4625 u109 109),Z317,Z317⟩,⟨Z1481,Z5261,Z1481,Z1481⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6900 u64 64) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3454⟩,⟨⟨(R u4 Z566 4),(R (R Z4808 u78 78) u91 91),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1802,(R (R Z5401 u26 26) u90 90),Z1802,Z1802⟩,⟨(R u53 Z2722 53),(R Z7261 u46 46),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3741⟩,⟨⟨(R u65 Z851 65),Z4931,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u47 Z1982 47),(R (R Z5761 u106 106) u109 109),(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R Z2883 u64 64),(R (R (R Z7684 u46 46) u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩,(R Z4024 u78 78)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4340 u91 91) u109 109),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1179,(R (R (R Z5085 u26 26) u86 86) u90 90),Z1179,Z1179⟩,⟨Z2248,(R (R Z6670 u64 64) u128 128),Z2248,Z2248⟩,(R (R Z3183 u46 46) u61 61)⟩,⟨⟨(R u4 Z353 4),Z4714,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u63 Z1568 63),(R (R (R Z5323 u26 26) u90 90) u91 91),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨Z2610,(R Z6978 u46 46),Z2610,Z2610⟩,Z3548⟩,⟨⟨Z620,(R (R Z4851 u78 78) u109 109),Z620,Z620⟩,⟨(R u4 Z1837 4),(R (R Z5482 u91 91) u109 109),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2743 117),(R Z7358 u46 46),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3805⟩,⟨⟨(R Z964 u91 91),(R Z4952 u91 91),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z2030,(R Z5821 u109 109),Z2030,Z2030⟩,⟨(R u57 Z2927 57),(R (R Z7762 u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩,Z4109⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4486,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u121 Z1279 121),(R (R Z5151 u86 86) u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u47 Z2310 47),Z6755,(R u47 Z2310 47),(R u47 Z2310 47)⟩,Z3352⟩,⟨⟨(R u65 Z418 65),(R (R Z4751 u78 78) u86 86),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u96 Z1643 96),(R (R Z5357 u26 26) u90 90),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2665,Z7044,Z2665,Z2665⟩,Z3611⟩,⟨⟨Z716,(R (R Z4877 u78 78) u109 109),Z716,Z716⟩,⟨(R u117 Z1900 117),(R Z5559 u109 109),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2760 53),(R (R Z7521 u64 64) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3858⟩,⟨⟨(R u68 Z1002 68),Z4972,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2064,(R (R Z6026 u64 64) u128 128),Z2064,Z2064⟩,⟨(R u121 Z2944 121),(R (R Z7826 u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩,(R Z4174 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z4273 u26 26) u90 90) u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1088,(R Z5029 u109 109),Z1088,Z1088⟩,⟨(R (R Z2131 u106 106) u109 109),(R (R Z6232 u64 64) u128 128),(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,(R u57 Z3014 57)⟩,⟨⟨Z250,(R Z4579 u106 106),Z250,Z250⟩,⟨(R (R Z1444 u90 90) u91 91),(R (R Z5203 u26 26) u90 90),(R (R Z1444 u90 90) u91 91),(R (R Z1444 u90 90) u91 91)⟩,⟨(R u63 (R u47 Z2420 47) 63),Z6857,(R u63 (R u47 Z2420 47) 63),(R u63 (R u47 Z2420 47) 63)⟩,Z3420⟩,⟨⟨Z523,(R (R (R Z4790 u26 26) u78 78) u90 90),Z523,Z523⟩,⟨(R Z1762 u106 106),(R (R Z5387 u26 26) u90 90),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2705,(R (R (R Z7169 u46 46) u64 64) u128 128),Z2705,Z2705⟩,Z3710⟩,⟨⟨(R u96 (R u80 Z792 80) 96),(R Z4912 u86 86),(R u96 (R u80 Z792 80) 96),(R u96 (R u80 Z792 80) 96)⟩,⟨Z1965,Z5718,Z1965,Z1965⟩,⟨(R u117 Z2833 117),(R (R Z7642 u64 64) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3963⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4301 u26 26) u90 90),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1156,(R (R Z5065 u86 86) u109 109),Z1156,Z1156⟩,⟨Z2225,(R (R Z6532 u64 64) u128 128),Z2225,Z2225⟩,(R Z3099 u128 128)⟩,⟨⟨Z327,(R Z4637 u109 109),Z327,Z327⟩,⟨Z1498,(R Z5286 u109 109),Z1498,Z1498⟩,⟨Z2576,Z6920,Z2576,Z2576⟩,Z3495⟩,⟨⟨(R u68 Z581 68),(R (R Z4816 u78 78) u106 106),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1815,(R (R Z5406 u26 26) u90 90),Z1815,Z1815⟩,⟨(R u53 Z2728 53),(R (R Z7282 u64 64) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3775⟩,⟨⟨(R Z885 u26 26),(R (R Z4938 u26 26) u90 90),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u47 Z1995 47),(R Z5772 u106 106),(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨Z2904,(R (R Z7704 u64 64) u128 128),Z2904,Z2904⟩,(R Z4064 u91 91)⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4354 u91 91),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1185,(R (R (R Z5094 u86 86) u91 91) u109 109),Z1185,Z1185⟩,⟨Z2267,(R (R (R Z6697 u46 46) u64 64) u128 128),Z2267,Z2267⟩,(R Z3206 u128 128)⟩,⟨⟨(R u68 Z367 68),(R (R Z4736 u78 78) u91 91),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u63 Z1573 63),(R (R (R Z5330 u26 26) u90 90) u106 106),(R u63 Z1573 63),(R u63 Z1573 63)⟩,⟨Z2634,(R Z6997 u46 46),Z2634,Z2634⟩,Z3577⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R (R (R Z4860 u78 78) u106 106) u109 109),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨(R u68 Z1853 68),(R Z5490 u91 91),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2748 117),(R Z7384 u46 46),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3823⟩,⟨⟨(R Z969 u91 91),(R Z4957 u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z2041,(R Z5828 u109 109),Z2041,Z2041⟩,⟨(R u121 Z2931 121),(R (R Z7781 u64 64) u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩,(R (R Z4130 u86 86) u91 91)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4521 u109 109),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1346,(R (R Z5165 u86 86) u109 109),Z1346,Z1346⟩,⟨(R (R (R Z2396 u78 78) u106 106) u109 109),Z6777,(R (R (R Z2396 u78 78) u106 106) u109 109),(R (R (R Z2396 u78 78) u106 106) u109 109)⟩,Z3359⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4758 u78 78) u86 86) u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R u96 Z1654 96) u128 128),(R (R (R Z5365 u26 26) u90 90) u109 109),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2671,Z7098,Z2671,Z2671⟩,Z3637⟩,⟨⟨(R u47 Z720 47),(R Z4883 u78 78),(R u47 Z720 47),(R u47 Z720 47)⟩,⟨(R u117 Z1913 117),Z5567,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2780 117),Z7534,(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3862⟩,⟨⟨(R u68 Z1010 68),Z4977,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2068,Z6054,Z2068,Z2068⟩,⟨(R u57 Z2948 57),(R (R Z7842 u64 64) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R Z4196 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4224 u109 109),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1018,Z5006,Z1018,Z1018⟩,⟨Z2076,(R (R Z6098 u64 64) u128 128),Z2076,Z2076⟩,(R u121 Z2973 121)⟩,⟨⟨(R u65 Z207 65),Z4538,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1363,(R Z5172 u86 86),Z1363,Z1363⟩,⟨(R u47 Z2402 47),Z6827,(R u47 Z2402 47),(R u47 Z2402 47)⟩,Z3382⟩,⟨⟨(R Z461 u26 26),(R (R Z4763 u78 78) u86 86),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R u65 Z1694 65),(R (R (R Z5373 u26 26) u90 90) u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2693,(R (R Z7127 u64 64) u128 128),Z2693,Z2693⟩,Z3647⟩,⟨⟨(R u47 Z725 47),(R Z4891 u78 78),(R u47 Z725 47),(R u47 Z725 47)⟩,⟨(R Z1948 u46 46),(R Z5670 u106 106),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2787 117),Z7568,(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4282 u26 26) u90 90) u109 109),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1101,Z5038,Z1101,Z1101⟩,⟨(R Z2157 u46 46),Z6424,(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3052⟩,⟨⟨(R (R Z280 u78 78) u86 86),Z4595,(R (R Z280 u78 78) u86 86),(R (R Z280 u78 78) u86 86)⟩,⟨Z1459,(R (R Z5214 u91 91) u109 109),Z1459,Z1459⟩,⟨(R u80 Z2493 80),(R Z6874 u46 46),(R u80 Z2493 80),(R u80 Z2493 80)⟩,Z3428⟩,⟨⟨(R Z543 u91 91),(R (R (R Z4795 u26 26) u78 78) u90 90),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1787,(R (R (R Z5393 u26 26) u90 90) u109 109),Z1787,Z1787⟩,⟨Z2713,(R (R Z7214 u64 64) u128 128),Z2713,Z2713⟩,Z3729⟩,⟨⟨(R u80 (R Z806 u78 78) 80),(R (R Z4921 u26 26) u90 90),(R u80 (R Z806 u78 78) 80),(R u80 (R Z806 u78 78) 80)⟩,⟨Z1971,(R Z5726 u109 109),Z1971,Z1971⟩,⟨(R u117 Z2848 117),Z7654,(R u117 Z2848 117),(R u117 Z2848 117)⟩,(R (R (R Z3986 u26 26) u78 78) u90 90)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4322 u91 91),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1165,(R (R (R (R Z5078 u26 26) u86 86) u90 90) u106 106),Z1165,Z1165⟩,⟨(R Z2238 u111 111),(R (R Z6626 u64 64) u128 128),(R Z2238 u111 111),(R Z2238 u111 111)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨Z333,Z4665,Z333,Z333⟩,⟨Z1510,(R (R (R Z5316 u26 26) u90 90) u91 91),Z1510,Z1510⟩,⟨Z2598,(R (R Z6958 u64 64) u128 128),Z2598,Z2598⟩,Z3527⟩,⟨⟨(R u80 (R u68 Z590 68) 80),(R Z4823 u78 78),(R u80 (R u68 Z590 68) 80),(R u80 (R u68 Z590 68) 80)⟩,⟨(R u4 Z1825 4),(R Z5424 u91 91),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R (R u53 Z2736 53) u61 61),(R (R Z7331 u64 64) u128 128),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩,Z3784⟩,⟨⟨(R (R Z916 u86 86) u90 90),(R (R (R Z4944 u26 26) u90 90) u109 109),(R (R Z916 u86 86) u90 90),(R (R Z916 u86 86) u90 90)⟩,⟨Z2013,(R Z5790 u109 109),Z2013,Z2013⟩,⟨(R Z2910 u128 128),(R Z7737 u46 46),(R Z2910 u128 128),(R Z2910 u128 128)⟩,Z4088⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4398,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u96 Z1216 96),(R (R Z5130 u86 86) u109 109),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2278,Z6718,Z2278,Z2278⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R u80 (R u68 Z378 68) 80),(R Z4742 u78 78),(R u80 (R u68 Z378 68) 80),(R u80 (R u68 Z378 68) 80)⟩,⟨Z1593,(R (R Z5336 u26 26) u90 90),Z1593,Z1593⟩,⟨Z2648,(R Z7018 u46 46),Z2648,Z2648⟩,Z3589⟩,⟨⟨Z658,(R (R Z4868 u78 78) u109 109),Z658,Z658⟩,⟨(R u68 Z1862 68),Z5528,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2753,(R (R Z7397 u64 64) u128 128),Z2753,Z2753⟩,Z3830⟩,⟨⟨(R u4 Z980 4),(R Z4962 u91 91),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2055,Z5838,Z2055,Z2055⟩,⟨(R u121 Z2936 121),(R Z7799 u46 46),(R u121 Z2936 121),(R u121 Z2936 121)⟩,(R (R Z4149 u86 86) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4254 u26 26) u90 90) u91 91),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u53 Z1038 53),(R Z5017 u106 106),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2080,Z6184,Z2080,Z2080⟩,(R u63 (R u57 Z3000 57) 63)⟩,⟨⟨(R u65 Z214 65),(R (R Z4557 u106 106) u109 109),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1404,(R (R (R Z5193 u26 26) u90 90) u91 91),Z1404,Z1404⟩,⟨(R u63 (R u47 Z2407 47) 63),Z6839,(R u63 (R u47 Z2407 47) 63),(R u63 (R u47 Z2407 47) 63)⟩,Z3388⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R (R Z4769 u78 78) u91 91),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨Z1729,(R (R (R Z5377 u26 26) u90 90) u106 106),Z1729,Z1729⟩,⟨Z2697,Z7143,Z2697,Z2697⟩,Z3675⟩,⟨⟨(R u80 Z736 80),(R Z4896 u78 78),(R u80 Z736 80),(R u80 Z736 80)⟩,⟨Z1954,Z5693,Z1954,Z1954⟩,⟨(R u53 Z2810 53),(R Z7593 u46 46),(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3880⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4289 u26 26) u90 90),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1134,Z5048,Z1134,Z1134⟩,⟨(R u47 Z2194 47),Z6468,(R u47 Z2194 47),(R u47 Z2194 47)⟩,(R Z3075 u64 64)⟩,⟨⟨Z303,Z4613,Z303,Z303⟩,⟨(R Z1472 u61 61),Z5231,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6888,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3445⟩,⟨⟨(R u4 Z555 4),(R (R Z4804 u78 78) u91 91),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1796,(R (R Z5398 u26 26) u90 90),Z1796,Z1796⟩,⟨Z2717,Z7248,Z2717,Z2717⟩,Z3737⟩,⟨⟨(R u65 Z843 65),(R Z4927 u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1975,Z5734,Z1975,Z1975⟩,⟨Z2878,(R (R Z7672 u64 64) u128 128),Z2878,Z2878⟩,(R Z4016 u78 78)⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z4334 u91 91),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1176,(R (R (R Z5082 u26 26) u86 86) u90 90),Z1176,Z1176⟩,⟨Z2242,(R (R Z6650 u64 64) u128 128),Z2242,Z2242⟩,(R (R Z3180 u61 61) u64 64)⟩,⟨⟨(R u4 Z341 4),Z4685,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1553,(R (R (R Z5320 u26 26) u90 90) u91 91),Z1553,Z1553⟩,⟨Z2607,Z6972,Z2607,Z2607⟩,Z3539⟩,⟨⟨Z603,(R Z4844 u78 78),Z603,Z603⟩,⟨(R u4 Z1833 4),(R (R Z5466 u91 91) u106 106),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2740 117),(R (R Z7352 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3799⟩,⟨⟨Z940,(R (R Z4948 u26 26) u90 90),Z940,Z940⟩,⟨(R Z2027 u111 111),Z5800,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u57 Z2918 57),(R (R Z7747 u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩,Z4094⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4474 u106 106),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R Z1231 u86 86),(R (R Z5140 u86 86) u109 109),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨(R Z2292 u106 106),Z6734,(R Z2292 u106 106),(R Z2292 u106 106)⟩,Z3337⟩,⟨⟨(R u1 Z392 1),(R Z4747 u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u96 (R u80 Z1635 80) 96),(R (R (R Z5353 u26 26) u90 90) u106 106),(R u96 (R u80 Z1635 80) 96),(R u96 (R u80 Z1635 80) 96)⟩,⟨Z2660,(R (R Z7030 u64 64) u128 128),Z2660,Z2660⟩,Z3595⟩,⟨⟨(R Z677 u46 46),(R Z4873 u78 78),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u53 Z1874 53),(R Z5544 u106 106),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2757 53),Z7510,(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3839⟩,⟨⟨(R u4 Z989 4),(R Z4969 u106 106),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2060,Z5845,Z2060,Z2060⟩,⟨(R u121 Z2940 121),(R (R Z7817 u64 64) u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩,(R (R Z4158 u86 86) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4265 u26 26) u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u117 Z1069 117),Z5025,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u57 Z2089 57),Z6208,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u63 (R u57 Z3010 57) 63)⟩,⟨⟨Z228,(R Z4567 u106 106),Z228,Z228⟩,⟨(R (R Z1420 u26 26) u32 32),(R (R Z5199 u26 26) u90 90),(R (R Z1420 u26 26) u32 32),(R (R Z1420 u26 26) u32 32)⟩,⟨(R u63 (R u47 Z2415 47) 63),(R Z6852 u46 46),(R u63 (R u47 Z2415 47) 63),(R u63 (R u47 Z2415 47) 63)⟩,Z3415⟩,⟨⟨Z515,(R (R (R Z4785 u26 26) u78 78) u90 90),Z515,Z515⟩,⟨Z1750,(R (R (R Z5382 u26 26) u90 90) u109 109),Z1750,Z1750⟩,⟨Z2701,(R (R Z7162 u64 64) u128 128),Z2701,Z2701⟩,Z3692⟩,⟨⟨Z745,(R (R Z4906 u86 86) u91 91),Z745,Z745⟩,⟨Z1961,(R (R Z5709 u106 106) u109 109),Z1961,Z1961⟩,⟨(R u63 (R u53 Z2820 53) 63),(R (R Z7604 u64 64) u128 128),(R u63 (R u53 Z2820 53) 63),(R u63 (R u53 Z2820 53) 63)⟩,Z3884⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4294 u26 26) u90 90),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1151,(R (R Z5058 u86 86) u91 91),Z1151,Z1151⟩,⟨Z2217,(R (R Z6492 u64 64) u128 128),Z2217,Z2217⟩,Z3092⟩,⟨⟨Z321,(R Z4632 u109 109),Z321,Z321⟩,⟨Z1495,(R Z5273 u106 106),Z1495,Z1495⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6913 u46 46),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3456⟩,⟨⟨(R u68 Z574 68),(R (R Z4809 u78 78) u91 91),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1808,(R (R Z5403 u26 26) u90 90),Z1808,Z1808⟩,⟨(R u53 Z2724 53),(R (R Z7264 u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3756⟩,⟨⟨Z859,Z4933,Z859,Z859⟩,⟨Z1984,(R (R Z5764 u106 106) u109 109),Z1984,Z1984⟩,⟨Z2891,(R (R Z7687 u64 64) u128 128),Z2891,Z2891⟩,(R Z4050 u86 86)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4342 u91 91),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1180,(R (R (R Z5086 u26 26) u86 86) u90 90),Z1180,Z1180⟩,⟨Z2254,(R (R Z6672 u64 64) u128 128),Z2254,Z2254⟩,Z3203⟩,⟨⟨(R u68 Z361 68),(R (R Z4733 u78 78) u86 86),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u63 Z1569 63),(R (R (R Z5324 u26 26) u90 90) u91 91),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2611,(R (R Z6981 u64 64) u128 128),Z2611,Z2611⟩,Z3550⟩,⟨⟨Z621,(R Z4852 u78 78),Z621,Z621⟩,⟨(R u4 Z1838 4),(R (R Z5484 u91 91) u109 109),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2744 117),(R (R Z7361 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3806⟩,⟨⟨Z966,(R Z4954 u91 91),Z966,Z966⟩,⟨Z2032,(R Z5823 u109 109),Z2032,Z2032⟩,⟨(R u57 Z2928 57),(R (R (R Z7765 u46 46) u64 64) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩,Z4110⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4494,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u121 Z1280 121),(R (R Z5153 u86 86) u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z6763 u64 64) u128 128),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3353⟩,⟨⟨(R u65 Z421 65),(R (R (R (R Z4752 u26 26) u78 78) u86 86) u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u96 (R u80 Z1644 80) 96),(R (R Z5358 u26 26) u90 90),(R u96 (R u80 Z1644 80) 96),(R u96 (R u80 Z1644 80) 96)⟩,⟨Z2666,(R (R Z7052 u64 64) u128 128),Z2666,Z2666⟩,Z3613⟩,⟨⟨Z717,(R (R Z4879 u78 78) u109 109),Z717,Z717⟩,⟨(R u117 Z1903 117),(R Z5561 u109 109),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2761 53),Z7522,(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3859⟩,⟨⟨(R u68 Z1004 68),Z4973,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2065,(R (R Z6028 u64 64) u128 128),Z2065,Z2065⟩,⟨(R u121 Z2945 121),(R (R (R Z7829 u46 46) u64 64) u128 128),(R u121 Z2945 121),(R u121 Z2945 121)⟩,(R Z4179 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4274 u26 26) u90 90) u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1090,(R Z5030 u109 109),Z1090,Z1090⟩,⟨Z2138,Z6254,Z2138,Z2138⟩,(R u121 Z3027 121)⟩,⟨⟨Z251,(R Z4589 u109 109),Z251,Z251⟩,⟨Z1447,(R (R Z5206 u26 26) u90 90),Z1447,Z1447⟩,⟨(R u63 (R u47 Z2421 47) 63),Z6861,(R u63 (R u47 Z2421 47) 63),(R u63 (R u47 Z2421 47) 63)⟩,Z3422⟩,⟨⟨Z526,(R (R (R (R Z4791 u26 26) u78 78) u90 90) u109 109),Z526,Z526⟩,⟨(R Z1763 u106 106),(R (R Z5388 u26 26) u90 90),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2706,(R (R Z7172 u64 64) u128 128),Z2706,Z2706⟩,Z3713⟩,⟨⟨(R u80 Z793 80),(R (R Z4913 u86 86) u109 109),(R u80 Z793 80),(R u80 Z793 80)⟩,⟨Z1966,Z5719,Z1966,Z1966⟩,⟨(R u117 Z2835 117),Z7643,(R u117 Z2835 117),(R u117 Z2835 117)⟩,Z3966⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4302 u26 26) u90 90),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1158,(R (R (R (R Z5073 u26 26) u86 86) u90 90) u91 91),Z1158,Z1158⟩,⟨Z2230,Z6550,Z2230,Z2230⟩,(R Z3100 u128 128)⟩,⟨⟨Z328,(R Z4638 u109 109),Z328,Z328⟩,⟨Z1499,(R Z5290 u109 109),Z1499,Z1499⟩,⟨Z2581,Z6923,Z2581,Z2581⟩,Z3498⟩,⟨⟨(R u80 (R u68 Z583 68) 80),(R Z4817 u78 78),(R u80 (R u68 Z583 68) 80),(R u80 (R u68 Z583 68) 80)⟩,⟨Z1816,(R (R Z5408 u26 26) u90 90),Z1816,Z1816⟩,⟨(R u53 Z2729 53),(R (R Z7286 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3776⟩,⟨⟨(R (R Z911 u86 86) u90 90),(R (R Z4940 u26 26) u90 90),(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨Z2004,(R Z5777 u106 106),Z2004,Z2004⟩,⟨(R Z2906 u128 128),(R (R Z7726 u64 64) u128 128),(R Z2906 u128 128),(R Z2906 u128 128)⟩,Z4077⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4359 u91 91),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1186,(R Z5104 u86 86),Z1186,Z1186⟩,⟨Z2273,(R (R (R Z6698 u46 46) u64 64) u128 128),Z2273,Z2273⟩,(R Z3207 u128 128)⟩,⟨⟨(R u80 (R u68 Z371 68) 80),(R Z4737 u78 78),(R u80 (R u68 Z371 68) 80),(R u80 (R u68 Z371 68) 80)⟩,⟨(R Z1574 u32 32),(R (R Z5331 u26 26) u90 90),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2635,(R (R Z7000 u64 64) u128 128),Z2635,Z2635⟩,Z3582⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R (R Z4861 u78 78) u106 106),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨(R u68 Z1854 68),(R Z5492 u91 91),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2749 117),(R (R Z7387 u64 64) u128 128),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3826⟩,⟨⟨Z970,(R (R Z4958 u91 91) u109 109),Z970,Z970⟩,⟨Z2042,(R Z5830 u109 109),Z2042,Z2042⟩,⟨(R u121 Z2932 121),(R (R Z7786 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩,(R (R Z4132 u86 86) u91 91)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4522 u109 109),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1347,(R (R Z5166 u86 86) u109 109),Z1347,Z1347⟩,⟨(R (R (R Z2397 u78 78) u106 106) u109 109),(R (R Z6805 u64 64) u128 128),(R (R (R Z2397 u78 78) u106 106) u109 109),(R (R (R Z2397 u78 78) u106 106) u109 109)⟩,Z3373⟩,⟨⟨(R u65 Z428 65),(R (R Z4759 u78 78) u86 86),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1659,(R (R Z5366 u26 26) u90 90),Z1659,Z1659⟩,⟨Z2675,(R (R Z7106 u64 64) u128 128),Z2675,Z2675⟩,Z3641⟩,⟨⟨(R u47 Z721 47),(R Z4885 u78 78),(R u47 Z721 47),(R u47 Z721 47)⟩,⟨Z1924,Z5568,Z1924,Z1924⟩,⟨(R u117 Z2781 117),(R Z7535 u46 46),(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3866⟩,⟨⟨(R u68 Z1012 68),Z4993,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2070,Z6062,Z2070,Z2070⟩,⟨(R u57 Z2949 57),(R (R (R Z7845 u46 46) u64 64) u128 128),(R u57 Z2949 57),(R u57 Z2949 57)⟩,Z4206⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4228,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1023,Z5009,Z1023,Z1023⟩,⟨Z2077,(R (R Z6100 u64 64) u128 128),Z2077,Z2077⟩,(R u121 Z2974 121)⟩,⟨⟨(R u65 Z208 65),Z4543,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1367,(R Z5176 u86 86),Z1367,Z1367⟩,⟨(R u47 Z2403 47),(R (R Z6828 u64 64) u128 128),(R u47 Z2403 47),(R u47 Z2403 47)⟩,Z3384⟩,⟨⟨Z462,(R (R Z4764 u78 78) u86 86),Z462,Z462⟩,⟨(R u65 Z1698 65),(R (R (R (R Z5374 u26 26) u90 90) u106 106) u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2694,(R Z7133 u46 46),Z2694,Z2694⟩,Z3651⟩,⟨⟨(R u80 Z732 80),(R Z4892 u78 78),(R u80 Z732 80),(R u80 Z732 80)⟩,⟨(R Z1949 u46 46),(R Z5672 u109 109),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2806,(R Z7574 u46 46),Z2806,Z2806⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4284 u26 26) u90 90) u109 109),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1129,Z5040,Z1129,Z1129⟩,⟨(R Z2161 u46 46),(R Z6434 u46 46),(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3072⟩,⟨⟨Z281,Z4604,Z281,Z281⟩,⟨(R Z1469 u61 61),(R Z5215 u91 91),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u80 Z2495 80),(R (R Z6877 u64 64) u128 128),(R u80 Z2495 80),(R u80 Z2495 80)⟩,Z3430⟩,⟨⟨(R Z544 u91 91),(R (R (R Z4796 u26 26) u78 78) u90 90),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1790,(R (R (R Z5394 u26 26) u90 90) u109 109),Z1790,Z1790⟩,⟨Z2714,(R (R Z7226 u64 64) u128 128),Z2714,Z2714⟩,Z3732⟩,⟨⟨(R u1 Z814 1),(R Z4922 u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1972,(R Z5727 u109 109),Z1972,Z1972⟩,⟨Z2859,(R Z7656 u46 46),Z2859,Z2859⟩,(R (R (R Z3987 u26 26) u78 78) u90 90)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4326 u91 91),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1169,(R (R (R Z5079 u26 26) u86 86) u90 90),Z1169,Z1169⟩,⟨Z2239,(R (R Z6628 u64 64) u128 128),Z2239,Z2239⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨Z334,Z4666,Z334,Z334⟩,⟨Z1520,(R (R (R (R Z5317 u26 26) u90 90) u91 91) u106 106),Z1520,Z1520⟩,⟨Z2600,Z6961,Z2600,Z2600⟩,Z3530⟩,⟨⟨(R u68 Z592 68),(R Z4838 u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u4 Z1827 4),(R Z5447 u91 91),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2737 117),(R Z7339 u46 46),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3786⟩,⟨⟨Z917,(R (R Z4945 u26 26) u90 90),Z917,Z917⟩,⟨(R Z2024 u111 111),(R Z5792 u109 109),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R Z2911 u128 128),Z7739,(R Z2911 u128 128),(R Z2911 u128 128)⟩,(R Z4089 u109 109)⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4411,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u96 Z1217 96),(R Z5131 u86 86),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2285,Z6722,Z2285,Z2285⟩,Z3331⟩,⟨⟨(R u68 Z379 68),(R (R Z4743 u78 78) u109 109),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R (R Z1605 u91 91) u127 127),(R (R Z5337 u26 26) u90 90),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨Z2649,(R (R Z7021 u64 64) u128 128),Z2649,Z2649⟩,Z3591⟩,⟨⟨Z660,(R Z4869 u78 78),Z660,Z660⟩,⟨(R u68 Z1863 68),(R Z5534 u109 109),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2754 53),Z7491,(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3833⟩,⟨⟨(R u4 Z982 4),(R Z4964 u91 91),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2056,Z5839,Z2056,Z2056⟩,⟨(R u121 Z2937 121),(R Z7804 u46 46),(R u121 Z2937 121),(R u121 Z2937 121)⟩,(R (R Z4150 u86 86) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4257 u26 26) u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u117 Z1062 117),(R Z5021 u109 109),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2081,Z6188,Z2081,Z2081⟩,(R u57 Z3001 57)⟩,⟨⟨(R u65 Z218 65),(R (R Z4558 u106 106) u109 109),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R (R Z1415 u26 26) u32 32),(R (R Z5194 u26 26) u90 90),(R (R Z1415 u26 26) u32 32),(R (R Z1415 u26 26) u32 32)⟩,⟨(R u63 (R u47 Z2409 47) 63),(R Z6844 u46 46),(R u63 (R u47 Z2409 47) 63),(R u63 (R u47 Z2409 47) 63)⟩,Z3390⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),(R (R Z4776 u78 78) u109 109),(R (R (R Z491 u78 78) u90 90) u106 106),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨Z1734,(R (R (R Z5378 u26 26) u90 90) u106 106),Z1734,Z1734⟩,⟨Z2698,(R (R Z7144 u64 64) u128 128),Z2698,Z2698⟩,Z3677⟩,⟨⟨(R u80 Z737 80),(R Z4898 u78 78),(R u80 Z737 80),(R u80 Z737 80)⟩,⟨Z1955,Z5695,Z1955,Z1955⟩,⟨(R u63 (R u53 Z2817 53) 63),(R (R Z7596 u64 64) u128 128),(R u63 (R u53 Z2817 53) 63),(R u63 (R u53 Z2817 53) 63)⟩,Z3881⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4290 u26 26) u90 90),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1135,Z5051,Z1135,Z1135⟩,⟨(R u47 Z2196 47),Z6470,(R u47 Z2196 47),(R u47 Z2196 47)⟩,Z3086⟩,⟨⟨Z306,(R Z4622 u109 109),Z306,Z306⟩,⟨(R Z1473 u61 61),(R Z5250 u109 109),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6892,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3446⟩,⟨⟨(R u4 Z560 4),(R (R (R Z4805 u78 78) u91 91) u109 109),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1797,(R (R Z5399 u26 26) u90 90),Z1797,Z1797⟩,⟨Z2718,(R Z7253 u46 46),Z2718,Z2718⟩,Z3738⟩,⟨⟨(R u65 Z845 65),(R Z4929 u109 109),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1976,Z5736,Z1976,Z1976⟩,⟨(R Z2880 u64 64),(R (R Z7677 u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩,(R (R Z4017 u78 78) u109 109)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4337 u91 91) u109 109),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1177,(R (R (R Z5083 u26 26) u86 86) u90 90),Z1177,Z1177⟩,⟨Z2243,(R (R Z6652 u64 64) u128 128),Z2243,Z2243⟩,(R (R (R Z3181 u46 46) u61 61) u64 64)⟩,⟨⟨(R u4 Z346 4),Z4686,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1564,(R (R (R Z5321 u26 26) u90 90) u91 91),Z1564,Z1564⟩,⟨Z2608,Z6973,Z2608,Z2608⟩,Z3540⟩,⟨⟨Z609,(R Z4845 u78 78),Z609,Z609⟩,⟨(R u4 Z1834 4),(R Z5474 u91 91),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2741 117),Z7354,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3801⟩,⟨⟨Z950,(R (R Z4949 u26 26) u90 90),Z950,Z950⟩,⟨(R Z2028 u111 111),(R Z5817 u109 109),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u57 Z2920 57),(R (R Z7753 u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩,Z4097⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4481 u109 109),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1235,(R Z5141 u86 86),Z1235,Z1235⟩,⟨Z2293,Z6746,Z2293,Z2293⟩,Z3341⟩,⟨⟨(R u1 Z398 1),(R Z4748 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u96 (R u80 Z1638 80) 96),(R (R (R Z5355 u26 26) u90 90) u109 109),(R u96 (R u80 Z1638 80) 96),(R u96 (R u80 Z1638 80) 96)⟩,⟨Z2661,(R (R (R Z7033 u46 46) u64 64) u128 128),Z2661,Z2661⟩,Z3596⟩,⟨⟨(R (R Z678 u16 16) u46 46),(R Z4874 u78 78),(R (R Z678 u16 16) u46 46),(R (R Z678 u16 16) u46 46)⟩,⟨(R u53 Z1879 53),(R Z5551 u109 109),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2758 53),(R (R Z7511 u64 64) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3841⟩,⟨⟨(R u4 Z990 4),Z4970,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2061,Z5848,Z2061,Z2061⟩,⟨(R u121 Z2942 121),(R Z7819 u46 46),(R u121 Z2942 121),(R u121 Z2942 121)⟩,(R Z4162 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4266 u26 26) u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1070 u86 86),Z5026,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u121 Z2123 121),Z6214,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u63 (R u57 Z3012 57) 63)⟩,⟨⟨Z248,(R Z4570 u106 106),Z248,Z248⟩,⟨(R u96 Z1438 96),(R (R (R Z5200 u26 26) u90 90) u109 109),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u63 (R u47 Z2417 47) 63),Z6854,(R u63 (R u47 Z2417 47) 63),(R u63 (R u47 Z2417 47) 63)⟩,Z3417⟩,⟨⟨Z517,(R (R (R Z4788 u26 26) u78 78) u90 90),Z517,Z517⟩,⟨(R Z1760 u106 106),(R (R Z5383 u26 26) u90 90),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2703,(R Z7163 u46 46),Z2703,Z2703⟩,Z3696⟩,⟨⟨(R Z757 u111 111),(R Z4907 u86 86),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨Z1962,(R Z5715 u106 106),Z1962,Z1962⟩,⟨(R u63 (R u53 Z2821 53) 63),(R (R (R Z7629 u46 46) u64 64) u128 128),(R u63 (R u53 Z2821 53) 63),(R u63 (R u53 Z2821 53) 63)⟩,Z3886⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4296 u26 26) u90 90),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1153,(R Z5059 u86 86),Z1153,Z1153⟩,⟨Z2219,Z6508,Z2219,Z2219⟩,Z3094⟩,⟨⟨Z322,(R Z4633 u109 109),Z322,Z322⟩,⟨Z1496,(R Z5275 u106 106),Z1496,Z1496⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z6916 u64 64) u128 128),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3489⟩,⟨⟨(R u80 (R u68 Z577 68) 80),(R (R Z4811 u78 78) u91 91),(R u80 (R u68 Z577 68) 80),(R u80 (R u68 Z577 68) 80)⟩,⟨Z1813,(R (R Z5404 u26 26) u90 90),Z1813,Z1813⟩,⟨(R u53 Z2725 53),(R Z7274 u46 46),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3762⟩,⟨⟨Z864,Z4934,Z864,Z864⟩,⟨(R u47 Z1986 47),(R (R Z5766 u106 106) u109 109),(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨Z2892,(R Z7693 u46 46),Z2892,Z2892⟩,(R (R Z4058 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4346 u91 91),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1181,(R (R Z5088 u86 86) u91 91),Z1181,Z1181⟩,⟨Z2256,(R (R Z6686 u64 64) u128 128),Z2256,Z2256⟩,Z3204⟩,⟨⟨(R u80 (R u68 Z365 68) 80),(R Z4734 u78 78),(R u80 (R u68 Z365 68) 80),(R u80 (R u68 Z365 68) 80)⟩,⟨(R u63 Z1571 63),(R (R Z5328 u26 26) u90 90),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨Z2613,(R (R Z6991 u64 64) u128 128),Z2613,Z2613⟩,Z3574⟩,⟨⟨Z637,(R Z4855 u78 78),Z637,Z637⟩,⟨(R u68 Z1848 68),(R (R Z5486 u91 91) u109 109),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2745 117),(R Z7366 u46 46),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3808⟩,⟨⟨(R Z967 u91 91),(R Z4955 u91 91),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z2033,(R Z5824 u109 109),Z2033,Z2033⟩,⟨(R (R u57 Z2929 57) u61 61),(R (R Z7768 u64 64) u128 128),(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩,(R (R (R Z4125 u26 26) u86 86) u90 90)⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4506,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R Z5155 u86 86) u106 106),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2388,Z6767,Z2388,Z2388⟩,Z3355⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4753 u78 78) u86 86) u91 91),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u96 (R u80 Z1646 80) 96),(R (R Z5359 u26 26) u90 90),(R u96 (R u80 Z1646 80) 96),(R u96 (R u80 Z1646 80) 96)⟩,⟨Z2667,Z7066,Z2667,Z2667⟩,Z3620⟩,⟨⟨(R u47 Z718 47),(R (R Z4880 u78 78) u109 109),(R u47 Z718 47),(R u47 Z718 47)⟩,⟨(R u117 Z1907 117),(R Z5562 u109 109),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2762 53),(R Z7527 u46 46),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3860⟩,⟨⟨(R u68 Z1006 68),Z4974,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2066,Z6036,Z2066,Z2066⟩,⟨Z2946,(R (R Z7832 u64 64) u128 128),Z2946,Z2946⟩,(R Z4182 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z4275 u26 26) u90 90) u106 106),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1093,(R Z5032 u109 109),Z1093,Z1093⟩,⟨Z2140,Z6372,Z2140,Z2140⟩,(R u121 Z3028 121)⟩,⟨⟨(R (R Z275 u78 78) u86 86),(R Z4590 u109 109),(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,⟨Z1449,(R Z5208 u91 91),Z1449,Z1449⟩,⟨Z2454,(R (R Z6862 u64 64) u128 128),Z2454,Z2454⟩,Z3424⟩,⟨⟨Z532,(R (R (R Z4792 u26 26) u78 78) u90 90),Z532,Z532⟩,⟨(R Z1764 u106 106),(R (R (R Z5390 u26 26) u90 90) u109 109),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2707,(R Z7184 u46 46),Z2707,Z2707⟩,Z3725⟩,⟨⟨(R u96 (R u80 Z794 80) 96),(R Z4914 u86 86),(R u96 (R u80 Z794 80) 96),(R u96 (R u80 Z794 80) 96)⟩,⟨Z1968,Z5720,Z1968,Z1968⟩,⟨(R u117 Z2836 117),(R Z7648 u46 46),(R u117 Z2836 117),(R u117 Z2836 117)⟩,(R Z3975 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4303 u26 26) u90 90),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1161,(R (R (R Z5074 u26 26) u86 86) u90 90),Z1161,Z1161⟩,⟨Z2235,(R (R Z6566 u64 64) u128 128),Z2235,Z2235⟩,(R Z3101 u128 128)⟩,⟨⟨Z329,(R Z4641 u109 109),Z329,Z329⟩,⟨Z1500,Z5296,Z1500,Z1500⟩,⟨Z2582,(R Z6928 u46 46),Z2582,Z2582⟩,Z3501⟩,⟨⟨(R u68 Z586 68),(R (R Z4818 u78 78) u109 109),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1817,(R (R Z5409 u26 26) u90 90),Z1817,Z1817⟩,⟨(R u53 Z2731 53),(R (R (R Z7289 u46 46) u64 64) u128 128),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3778⟩,⟨⟨(R Z913 u86 86),(R (R Z4941 u26 26) u90 90),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z2007,(R Z5781 u106 106),Z2007,Z2007⟩,⟨(R Z2907 u128 128),(R (R (R Z7729 u46 46) u64 64) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩,Z4080⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4362 u91 91),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R Z1207 u32 32),(R (R Z5107 u86 86) u109 109),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2274,(R (R (R Z6700 u46 46) u64 64) u128 128),Z2274,Z2274⟩,(R Z3208 u128 128)⟩,⟨⟨(R u68 Z372 68),(R Z4739 u78 78),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u96 Z1581 96),(R (R (R Z5332 u26 26) u90 90) u109 109),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2639,(R Z7005 u46 46),Z2639,Z2639⟩,Z3583⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R (R Z4862 u78 78) u106 106),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨(R u68 Z1857 68),Z5521,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2750 117),(R Z7388 u46 46),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3827⟩,⟨⟨(R u4 Z973 4),(R Z4959 u91 91),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2044,(R Z5832 u109 109),Z2044,Z2044⟩,⟨(R u121 Z2933 121),(R (R Z7790 u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩,(R Z4141 u86 86)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z4524 u109 109),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1349,(R (R Z5168 u86 86) u109 109),Z1349,Z1349⟩,⟨(R (R Z2398 u78 78) u109 109),Z6809,(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,Z3375⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4760 u78 78) u86 86) u109 109),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u1 Z1663 1),(R (R Z5367 u26 26) u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2677,(R Z7114 u46 46),Z2677,Z2677⟩,Z3642⟩,⟨⟨Z722,(R Z4887 u78 78),Z722,Z722⟩,⟨Z1937,Z5570,Z1937,Z1937⟩,⟨(R u117 Z2782 117),(R (R Z7538 u64 64) u128 128),(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3868⟩,⟨⟨(R u68 Z1013 68),Z5003,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2071,Z6076,Z2071,Z2071⟩,⟨(R u57 Z2951 57),(R (R (R Z7851 u46 46) u64 64) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩,Z4212⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4243,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u53 Z1027 53),Z5010,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2078,(R Z6154 u46 46),Z2078,Z2078⟩,(R u121 Z2977 121)⟩,⟨⟨(R u65 Z212 65),Z4546,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1394,(R Z5179 u86 86),Z1394,Z1394⟩,⟨(R u63 (R u47 Z2404 47) 63),(R Z6835 u46 46),(R u63 (R u47 Z2404 47) 63),(R u63 (R u47 Z2404 47) 63)⟩,Z3385⟩,⟨⟨(R Z464 u26 26),(R (R Z4766 u78 78) u86 86),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨Z1706,(R (R (R Z5375 u26 26) u90 90) u106 106),Z1706,Z1706⟩,⟨Z2695,(R (R Z7136 u64 64) u128 128),Z2695,Z2695⟩,Z3671⟩,⟨⟨(R u80 Z733 80),(R Z4894 u78 78),(R u80 Z733 80),(R u80 Z733 80)⟩,⟨(R Z1950 u46 46),(R Z5685 u109 109),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u53 Z2807 53),(R (R Z7577 u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4286 u26 26) u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1130,Z5042,Z1130,Z1130⟩,⟨Z2189,(R (R Z6446 u64 64) u128 128),Z2189,Z2189⟩,(R Z3073 u64 64)⟩,⟨⟨Z301,Z4606,Z301,Z301⟩,⟨(R Z1470 u61 61),(R Z5227 u109 109),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u80 Z2498 80),(R (R (R Z6880 u46 46) u64 64) u128 128),(R u80 Z2498 80),(R u80 Z2498 80)⟩,Z3441⟩,⟨⟨(R u4 Z548 4),(R (R (R Z4797 u26 26) u78 78) u90 90),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1793,(R (R (R Z5395 u26 26) u90 90) u109 109),Z1793,Z1793⟩,⟨Z2715,(R (R Z7237 u64 64) u128 128),Z2715,Z2715⟩,Z3733⟩,⟨⟨(R u1 Z823 1),Z4923,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1973,(R Z5729 u109 109),Z1973,Z1973⟩,⟨Z2865,(R (R Z7659 u64 64) u128 128),Z2865,Z2865⟩,(R (R (R Z3988 u26 26) u78 78) u90 90)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4328 u91 91),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1172,(R (R (R (R Z5080 u26 26) u86 86) u90 90) u109 109),Z1172,Z1172⟩,⟨(R Z2240 u111 111),Z6634,(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3158⟩,⟨⟨(R u4 Z335 4),Z4674,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u96 Z1530 96),(R (R (R Z5318 u26 26) u90 90) u91 91),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2602,(R Z6967 u46 46),Z2602,Z2602⟩,Z3531⟩,⟨⟨Z599,(R (R Z4841 u78 78) u109 109),Z599,Z599⟩,⟨(R u4 Z1828 4),(R (R Z5456 u91 91) u109 109),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2738 117),(R (R Z7342 u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3787⟩,⟨⟨Z935,(R (R Z4946 u26 26) u90 90),Z935,Z935⟩,⟨(R Z2025 u111 111),(R Z5794 u109 109),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u57 Z2914 57),(R (R Z7740 u64 64) u128 128),(R u57 Z2914 57),(R u57 Z2914 57)⟩,(R Z4090 u109 109)⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4414,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u96 Z1226 96),(R Z5132 u86 86),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2287,(R Z6727 u46 46),Z2287,Z2287⟩,Z3333⟩,⟨⟨Z387,(R Z4744 u78 78),Z387,Z387⟩,⟨(R u96 Z1633 96),(R (R Z5338 u26 26) u90 90),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2658,(R Z7023 u46 46),Z2658,Z2658⟩,Z3593⟩,⟨⟨Z669,(R Z4870 u78 78),Z669,Z669⟩,⟨(R u68 Z1864 68),Z5535,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2755 53),Z7492,(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3835⟩,⟨⟨(R u4 Z984 4),Z4967,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2058,Z5841,Z2058,Z2058⟩,⟨(R u121 Z2938 121),(R (R Z7807 u64 64) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩,(R (R Z4151 u86 86) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4258 u26 26) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u117 Z1064 117),Z5022,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2082,Z6194,Z2082,Z2082⟩,(R u57 Z3002 57)⟩,⟨⟨(R u65 Z219 65),(R Z4562 u106 106),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R Z1418 u26 26),(R (R Z5197 u26 26) u90 90),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u63 (R u47 Z2411 47) 63),(R (R Z6847 u64 64) u128 128),(R u63 (R u47 Z2411 47) 63),(R u63 (R u47 Z2411 47) 63)⟩,Z3412⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),(R Z4777 u78 78),(R (R (R Z492 u78 78) u90 90) u106 106),(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨Z1736,(R (R (R Z5379 u26 26) u90 90) u106 106),Z1736,Z1736⟩,⟨Z2699,(R (R Z7151 u64 64) u128 128),Z2699,Z2699⟩,Z3689⟩,⟨⟨(R u80 Z739 80),(R Z4899 u78 78),(R u80 Z739 80),(R u80 Z739 80)⟩,⟨Z1957,Z5699,Z1957,Z1957⟩,⟨(R u53 Z2818 53),Z7597,(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3882⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4291 u26 26) u90 90),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1137,Z5054,Z1137,Z1137⟩,⟨Z2198,(R Z6478 u46 46),Z2198,Z2198⟩,Z3087⟩,⟨⟨Z316,(R Z4624 u109 109),Z316,Z316⟩,⟨Z1479,(R Z5260 u109 109),Z1479,Z1479⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6897 u46 46),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3451⟩,⟨⟨(R u4 Z561 4),(R (R Z4806 u78 78) u91 91),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1799,(R (R Z5400 u26 26) u90 90),Z1799,Z1799⟩,⟨(R u53 Z2721 53),(R (R Z7256 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3739⟩,⟨⟨(R u65 Z849 65),Z4930,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1977,(R Z5759 u106 106),Z1977,Z1977⟩,⟨(R Z2881 u64 64),(R (R Z7681 u64 64) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩,(R (R Z4020 u78 78) u109 109)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4338 u91 91) u109 109),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1178,(R (R (R Z5084 u26 26) u86 86) u90 90),Z1178,Z1178⟩,⟨Z2245,(R Z6658 u46 46),Z2245,Z2245⟩,(R (R (R Z3182 u46 46) u61 61) u64 64)⟩,⟨⟨(R u4 Z347 4),Z4702,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u63 Z1566 63),(R (R (R Z5322 u26 26) u90 90) u91 91),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2609,Z6976,Z2609,Z2609⟩,Z3545⟩,⟨⟨Z615,(R Z4846 u78 78),Z615,Z615⟩,⟨(R u4 Z1836 4),(R (R Z5481 u91 91) u109 109),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2742 117),Z7357,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3803⟩,⟨⟨Z956,(R (R Z4950 u26 26) u90 90),Z956,Z956⟩,⟨(R Z2029 u111 111),(R Z5819 u109 109),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u57 Z2922 57),(R (R Z7758 u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩,Z4106⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4482 u109 109),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u57 Z1248 57),(R (R (R Z5149 u86 86) u106 106) u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2294 u106 106),Z6751,(R Z2294 u106 106),(R Z2294 u106 106)⟩,Z3351⟩,⟨⟨(R u65 Z415 65),(R Z4749 u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u96 (R u80 Z1640 80) 96),(R (R Z5356 u26 26) u90 90),(R u96 (R u80 Z1640 80) 96),(R u96 (R u80 Z1640 80) 96)⟩,⟨Z2663,(R (R Z7036 u64 64) u128 128),Z2663,Z2663⟩,Z3610⟩,⟨⟨Z705,(R (R Z4876 u78 78) u109 109),Z705,Z705⟩,⟨(R u53 Z1885 53),Z5552,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2759 53),(R Z7518 u46 46),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3854⟩,⟨⟨(R u68 Z999 68),(R Z4971 u109 109),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2062,Z6000,Z2062,Z2062⟩,⟨(R u121 Z2943 121),(R (R Z7822 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩,(R Z4166 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4270 u26 26) u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1087,Z5027,Z1087,Z1087⟩,⟨(R u121 Z2125 121),(R Z6218 u46 46),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z3013 57)⟩,⟨⟨Z249,(R Z4573 u106 106),Z249,Z249⟩,⟨(R u96 Z1439 96),(R (R Z5201 u26 26) u90 90),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u63 (R u47 Z2418 47) 63),(R (R Z6855 u64 64) u128 128),(R u63 (R u47 Z2418 47) 63),(R u63 (R u47 Z2418 47) 63)⟩,Z3418⟩,⟨⟨Z518,(R (R (R (R Z4789 u26 26) u78 78) u90 90) u106 106),Z518,Z518⟩,⟨Z1761,(R (R Z5386 u26 26) u90 90),Z1761,Z1761⟩,⟨Z2704,(R (R Z7166 u64 64) u128 128),Z2704,Z2704⟩,Z3707⟩,⟨⟨(R u96 (R u80 Z790 80) 96),(R Z4909 u86 86),(R u96 (R u80 Z790 80) 96),(R u96 (R u80 Z790 80) 96)⟩,⟨Z1963,(R Z5717 u109 109),Z1963,Z1963⟩,⟨(R u53 Z2822 53),(R Z7639 u46 46),(R u53 Z2822 53),(R u53 Z2822 53)⟩,(R Z3942 u109 109)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4298 u26 26) u90 90),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1155,(R (R Z5063 u86 86) u106 106),Z1155,Z1155⟩,⟨Z2224,(R (R Z6530 u64 64) u128 128),Z2224,Z2224⟩,Z3098⟩,⟨⟨Z323,(R Z4634 u109 109),Z323,Z323⟩,⟨Z1497,(R Z5285 u109 109),Z1497,Z1497⟩,⟨Z2560,Z6919,Z2560,Z2560⟩,Z3493⟩,⟨⟨(R u68 Z580 68),(R Z4814 u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1814,(R (R Z5405 u26 26) u90 90),Z1814,Z1814⟩,⟨(R u53 Z2726 53),(R (R Z7277 u64 64) u128 128),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3763⟩,⟨⟨Z877,(R (R (R Z4937 u26 26) u90 90) u91 91),Z877,Z877⟩,⟨Z1990,(R Z5770 u106 106),Z1990,Z1990⟩,⟨Z2898,(R (R Z7696 u64 64) u128 128),Z2898,Z2898⟩,(R Z4062 u91 91)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4348 u91 91),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1182,(R (R Z5090 u86 86) u91 91),Z1182,Z1182⟩,⟨Z2264,(R (R Z6688 u64 64) u128 128),Z2264,Z2264⟩,(R Z3205 u128 128)⟩,⟨⟨(R u68 Z366 68),(R (R (R Z4735 u26 26) u78 78) u90 90),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u63 Z1572 63),(R (R Z5329 u26 26) u90 90),(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨Z2623,Z6992,Z2623,Z2623⟩,Z3575⟩,⟨⟨Z639,(R Z4857 u78 78),Z639,Z639⟩,⟨(R u68 Z1851 68),(R Z5489 u91 91),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2747 117),(R (R Z7369 u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3809⟩,⟨⟨(R Z968 u91 91),(R (R Z4956 u91 91) u106 106),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z2038,(R Z5826 u109 109),Z2038,Z2038⟩,⟨(R u121 Z2930 121),(R (R Z7775 u64 64) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩,(R (R (R Z4126 u26 26) u86 86) u90 90)⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4520,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1342,(R (R Z5157 u86 86) u109 109),Z1342,Z1342⟩,⟨(R (R Z2395 u106 106) u109 109),(R Z6775 u46 46),(R (R Z2395 u106 106) u109 109),(R (R Z2395 u106 106) u109 109)⟩,Z3357⟩,⟨⟨(R u65 Z424 65),(R (R Z4754 u78 78) u86 86),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u96 (R u80 Z1649 80) 96),(R (R (R Z5363 u26 26) u90 90) u106 106),(R u96 (R u80 Z1649 80) 96),(R u96 (R u80 Z1649 80) 96)⟩,⟨Z2668,(R (R Z7067 u64 64) u128 128),Z2668,Z2668⟩,Z3633⟩,⟨⟨Z719,(R (R Z4881 u78 78) u109 109),Z719,Z719⟩,⟨(R u117 Z1909 117),(R Z5564 u109 109),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2763 53),(R (R Z7530 u64 64) u128 128),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3861⟩,⟨⟨(R u68 Z1008 68),Z4975,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2067,Z6052,Z2067,Z2067⟩,⟨(R u57 Z2947 57),(R (R (R Z7839 u46 46) u64 64) u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4190 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4278 u26 26) u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1098,(R Z5033 u109 109),Z1098,Z1098⟩,⟨Z2145,(R (R Z6398 u64 64) u128 128),Z2145,Z2145⟩,(R u121 Z3039 121)⟩,⟨⟨(R Z277 u86 86),(R Z4592 u109 109),(R Z277 u86 86),(R Z277 u86 86)⟩,⟨Z1450,(R Z5210 u91 91),Z1450,Z1450⟩,⟨(R u47 Z2459 47),(R Z6870 u46 46),(R u47 Z2459 47),(R u47 Z2459 47)⟩,Z3425⟩,⟨⟨(R Z540 u91 91),(R (R (R Z4793 u26 26) u78 78) u90 90),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1765,(R (R (R Z5391 u26 26) u90 90) u109 109),Z1765,Z1765⟩,⟨Z2709,(R (R Z7187 u64 64) u128 128),Z2709,Z2709⟩,Z3726⟩,⟨⟨(R u96 (R u80 Z803 80) 96),(R Z4915 u86 86),(R u96 (R u80 Z803 80) 96),(R u96 (R u80 Z803 80) 96)⟩,⟨Z1969,Z5723,Z1969,Z1969⟩,⟨(R u117 Z2844 117),Z7650,(R u117 Z2844 117),(R u117 Z2844 117)⟩,(R Z3976 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4305 u26 26) u90 90),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1162,(R (R (R Z5076 u26 26) u86 86) u90 90),Z1162,Z1162⟩,⟨(R Z2236 u111 111),(R (R Z6568 u64 64) u128 128),(R Z2236 u111 111),(R Z2236 u111 111)⟩,(R Z3103 u128 128)⟩,⟨⟨Z330,(R Z4642 u109 109),Z330,Z330⟩,⟨Z1508,(R (R (R Z5313 u26 26) u90 90) u91 91),Z1508,Z1508⟩,⟨Z2583,(R (R Z6931 u64 64) u128 128),Z2583,Z2583⟩,Z3503⟩,⟨⟨(R u68 Z587 68),(R Z4819 u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1818,(R (R Z5412 u26 26) u90 90),Z1818,Z1818⟩,⟨(R u53 Z2732 53),(R (R Z7292 u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3780⟩,⟨⟨(R Z914 u90 90),(R (R (R Z4942 u26 26) u90 90) u106 106),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z2009,(R Z5784 u106 106),Z2009,Z2009⟩,⟨Z2908,Z7733,Z2908,Z2908⟩,Z4085⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4374,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R Z1208 u32 32),(R Z5108 u86 86),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2275,(R (R Z6710 u64 64) u128 128),Z2275,Z2275⟩,Z3209⟩,⟨⟨(R u68 Z373 68),(R Z4740 u78 78),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u96 Z1582 96),(R (R Z5333 u26 26) u90 90),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2645,(R (R Z7008 u64 64) u128 128),Z2645,Z2645⟩,Z3585⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R Z4864 u78 78) u106 106),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R u68 Z1859 68),Z5523,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2751 117),(R (R Z7391 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3828⟩,⟨⟨(R u4 Z976 4),(R Z4960 u91 91),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2046,(R Z5833 u109 109),Z2046,Z2046⟩,⟨(R u121 Z2934 121),(R (R (R Z7793 u46 46) u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩,(R Z4142 u86 86)⟩⟩,⟨⟨⟨(R u65 Z202 65),Z4526,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1352,(R (R Z5169 u86 86) u109 109),Z1352,Z1352⟩,⟨(R (R (R Z2399 u78 78) u106 106) u109 109),Z6810,(R (R (R Z2399 u78 78) u106 106) u109 109),(R (R (R Z2399 u78 78) u106 106) u109 109)⟩,Z3376⟩,⟨⟨(R u65 Z431 65),(R (R Z4761 u78 78) u86 86),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u65 Z1689 65),(R (R Z5369 u26 26) u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2684,(R (R Z7117 u64 64) u128 128),Z2684,Z2684⟩,Z3644⟩,⟨⟨(R u47 Z723 47),(R Z4889 u78 78),(R u47 Z723 47),(R u47 Z723 47)⟩,⟨(R Z1945 u46 46),(R Z5653 u106 106),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2784 117),(R (R Z7556 u64 64) u128 128),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3873⟩,⟨⟨(R u68 Z1015 68),(R Z5004 u109 109),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2072,Z6078,Z2072,Z2072⟩,(R u57 Z2952 57),Z4220⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23621 ok23621)
