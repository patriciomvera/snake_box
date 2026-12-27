import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s33912 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3162391) (lf 1153009475872096282) (lf 90117)) (node (lf 10805829777) (lf 1144026463994478599) (lf 10805829777) (lf 10805829777)) (node (lf 55531042086981) (lf 17046683732) (lf 55531042086981) (lf 55531042086981)) (node (lf 108203214782563297027211302) (lf 1022407285298987028) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 1006739467) (lf 3375437) (lf 990910676283883556) (lf 1006739467)) (node (lf 12416589993) (lf 1080958479173025836) (lf 12416589993) (lf 12416589993)) (node (lf 44535388921869) (lf 8855473082258443518004) (lf 44535388921869) (lf 44535388921869)) (node (lf 2056363) (lf 1022431475763118118) (lf 2056363) (lf 2056363))) (node (node (lf 3422740499) (lf 3375485) (lf 999920075904106552) (lf 3422740499)) (node (lf 12282388627) (lf 131951999451220) (lf 12282388627) (lf 12282388627)) (node (lf 1080978823360118984) (lf 1135009369000935482) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 974899) (lf 5903624713299868942348) (lf 974899) (lf 974899))) (node (node (lf 10671579275) (lf 688133) (lf 10671579275) (lf 10671579275)) (node (lf 833265998702641304) (lf 8855419034664868462636) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 9224371956933029675210) (lf 125352379449428) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1711436586065756268) (lf 1044956069359321102) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 1204363) (lf 3260709) (lf 1153012774809681952) (lf 1204363)) (node (lf 55528894308389) (lf 131950455947348) (lf 55528894308389) (lf 55528894308389)) (node (lf 12027736546106405347334) (lf 16107110512) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 62129454243913) (lf 1022425977131155478) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 9887797105876965343236) (lf 3277145) (lf 8191291208715307974694) (lf 9887797105876965343236)) (node (lf 26941055131661) (lf 819754098831573044) (lf 26941055131661) (lf 26941055131661)) (node (lf 8117504253868195217548) (lf 8043699250522946633782) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16175177933) (lf 1022424879901212728) (lf 16175177933) (lf 16175177933))) (node (node (lf 10182836929063844724740) (lf 125353386082309) (lf 140752253911108) (lf 10182836929063844724740)) (node (lf 101716973625493) (lf 1144040759793533030) (lf 101716973625493) (lf 101716973625493)) (node (lf 48933972369477) (lf 1144016568390189114) (lf 48933972369477) (lf 48933972369477)) (node (lf 1859763) (lf 7305739392490930634764) (lf 1859763) (lf 1859763))) (node (node (lf 14832378011) (lf 16912539772) (lf 14832378011) (lf 14832378011)) (node (lf 105015911276715) (lf 131953475846196) (lf 105015911276715) (lf 105015911276715)) (node (lf 17114587355) (lf 1135026961187274842) (lf 17114587355) (lf 17114587355)) (node (lf 14093884496544365527102) (lf 6789194534027151147028) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1105927) (lf 3375413) (lf 990896382364074016) (lf 1105927)) (node (lf 10846928731713944436742) (lf 1035953267681312868) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 7047028805) (lf 7527109350565335220276) (lf 7047028805) (lf 7047028805)) (node (lf 1080992019110461640) (lf 1022439171539320858) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 113810124955787) (lf 3457381) (lf 1153029268558086192) (lf 113810124955787)) (node (lf 11611185293) (lf 1026920781202620470) (lf 11611185293) (lf 11611185293)) (node (lf 114912858300559) (lf 8412697182392592056374) (lf 114912858300559) (lf 114912858300559)) (node (lf 17114734831) (lf 124809335308356) (lf 17114734831) (lf 17114734831))) (node (node (lf 10671546515) (lf 126454441500774) (lf 140752254074968) (lf 10671546515)) (node (lf 93696104730989123407855638) (lf 11543707692) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16577667223) (lf 8486529206778466173004) (lf 16577667223) (lf 16577667223)) (node (lf 16443547829) (lf 140752253452300) (lf 16443547829) (lf 16443547829))) (node (node (lf 1810573) (lf 98964099989511) (lf 1810573) (lf 1810573)) (node (lf 8523341883) (lf 113262180548666) (lf 8523341883) (lf 8523341883)) (node (lf 193520355377184) (lf 1022398488668962828) (lf 193520355377184) (lf 193520355377184)) (node (lf 3162371) (lf 8191291198819703324692) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1187975) (lf 3350935) (lf 1153049058693939232) (lf 1187975)) (node (lf 3288670247) (lf 1135039056553410672) (lf 3288670247) (lf 3288670247)) (node (lf 6107537483) (lf 927840487338524724) (lf 6107537483) (lf 6107537483)) (node (lf 811051) (lf 140752723378208) (lf 811051) (lf 811051))) (node (node (lf 5436219409) (lf 3539313) (lf 1153025970560024632) (lf 5436219409)) (node (lf 131953275011216) (lf 981896879556739148) (lf 131953275011216) (lf 131953275011216)) (node (lf 5436465229) (lf 1144014369366933558) (lf 5436465229) (lf 5436465229)) (node (lf 132507057660081) (lf 140754334384208) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10805780631) (lf 1144008872278605868) (lf 10805780631) (lf 10805780631)) (node (lf 9076653869361651826838) (lf 837764094328520748) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8120901717) (lf 9298140911126400680014) (lf 8120901717) (lf 8120901717)) (node (lf 66528440295481) (lf 7674638246268285353998) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 122606218076303) (lf 1144014369970962486) (lf 122606218076303) (lf 122606218076303)) (node (lf 175926021652528) (lf 138552156323916) (lf 175926021652528) (lf 175926021652528)) (node (lf 107598678076771388835266596) (lf 1022398488803180558) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3244301) (lf 1153022669743390742) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 155659) (lf 3293463) (lf 1153022670011826202) (lf 155659)) (node (lf 2886000675) (lf 1035941173053407310) (lf 2886000675) (lf 2886000675)) (node (lf 125907840311491) (lf 14630715482) (lf 125907840311491) (lf 125907840311491)) (node (lf 135805189808295) (lf 1022425976996937748) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 2885804043) (lf 3490125) (lf 7674638259462424887334) (lf 2885804043)) (node (lf 1400875) (lf 12215107638) (lf 1400875) (lf 1400875)) (node (lf 12249124496039062568972) (lf 1080962874669400116) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7584194661) (lf 140752723427366) (lf 7584194661) (lf 7584194661))) (node (node (lf 10403094675) (lf 3473789) (lf 1153049060304551992) (lf 10403094675)) (node (lf 1482805) (lf 1035947771666677850) (lf 1482805) (lf 1482805)) (node (lf 1080978823360086160) (lf 8855419042361449857082) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 2023669) (lf 1153006176397639692) (lf 2023669) (lf 2023669))) (node (node (lf 14698111123) (lf 14630821978) (lf 14698111123) (lf 14698111123)) (node (lf 101717040758936) (lf 9371972904725949218860) (lf 101717040758936) (lf 101717040758936)) (node (lf 9224371956382669815962) (lf 1135033558256894036) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1711436586065756268) (lf 5903633724897170210836) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 1597587) (lf 3227943) (lf 7969786161343779700768) (lf 1597587)) (node (lf 88255274414891845003001860) (lf 139646903238740) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13893165251) (lf 17046683768) (lf 13893165251) (lf 13893165251)) (node (lf 62129454227529) (lf 1044959918186889238) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 11610988683) (lf 3473755) (lf 1153043561538371622) (lf 11610988683)) (node (lf 90673421184014633310388236) (lf 98966650388532) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 8707854109071898083468) (lf 9298077847537477845046) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906676909) (lf 124809335210040) (lf 15906676909) (lf 15906676909))) (node (node (lf 12147925139) (lf 1294469) (lf 1153040265150922822) (lf 12147925139)) (node (lf 9002839869819446395028) (lf 139648580960376) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12544308436063486623812) (lf 8855365009061525962828) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 8389599349) (lf 8191183108030599725068) (lf 8389599349) (lf 8389599349))) (node (node (lf 1269901) (lf 819754097153851444) (lf 1269901) (lf 1269901)) (node (lf 1532085) (lf 102266795671606) (lf 1532085) (lf 1532085)) (node (lf 140202699612319) (lf 9371981942711529554020) (lf 140202699612319) (lf 140202699612319)) (node (lf 141304358756543) (lf 1153018271562596372) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 581639) (lf 3506485) (lf 8560172043696106668064) (lf 581639)) (node (lf 10847144912192639614982) (lf 1135032459483644004) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 13490512069) (lf 8486340042399976734772) (lf 13490512069) (lf 13490512069)) (node (lf 1080992019110232232) (lf 1022407286104293408) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 927828394321764486) (lf 3424615) (lf 8191291214212866113584) (lf 927828394321764486)) (node (lf 8707655931444491223180) (lf 1135007172259708982) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 122609573945487) (lf 9298140897932261146678) (lf 122609573945487) (lf 122609573945487)) (node (lf 17114718415) (lf 1022431477910601798) (lf 17114718415) (lf 17114718415))) (node (node (lf 1253401) (lf 138549069406332) (lf 140752388325470) (lf 1253401)) (node (lf 105015777091735) (lf 7527082324569524437036) (lf 105015777091735) (lf 105015777091735)) (node (lf 16577716423) (lf 1035940072535146572) (lf 16577716423) (lf 16577716423)) (node (lf 8121147495) (lf 1153002877996924942) (lf 8121147495) (lf 8121147495))) (node (node (lf 105014166282395) (lf 1144013270459334708) (lf 105014166282395) (lf 105014166282395)) (node (lf 140200551866551) (lf 126456320278586) (lf 140200551866551) (lf 140200551866551)) (node (lf 843875) (lf 1022407284762116108) (lf 843875) (lf 843875)) (node (lf 3416479) (lf 140752253517844) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1187973) (lf 3522881) (lf 7674638258362913259556) (lf 1187973)) (node (lf 3825541157) (lf 138547525812344) (lf 3825541157) (lf 3825541157)) (node (lf 6107521091) (lf 1026919677798547508) (lf 6107521091) (lf 6107521091)) (node (lf 1958125) (lf 1022418281489170468) (lf 1958125) (lf 1958125))) (node (node (lf 14026940559) (lf 3506547) (lf 1153029269094957112) (lf 14026940559)) (node (lf 3691421747) (lf 1135019266887614540) (lf 3691421747) (lf 3691421747)) (node (lf 7583965261) (lf 8855355991966666555450) (lf 7583965261) (lf 7583965261)) (node (lf 141303419117745) (lf 140752723837016) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 12416393365) (lf 12080701492) (lf 12416393365) (lf 12416393365)) (node (lf 31339772813353) (lf 9371783753541599313964) (lf 31339772813353) (lf 31339772813353)) (node (lf 8120901657) (lf 9298194954321929224270) (lf 8120901657) (lf 8120901657)) (node (lf 13872496543863466033208) (lf 7305739393590442262542) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 122608365592727) (lf 981886982408585274) (lf 122608365592727) (lf 122608365592727)) (node (lf 1597507) (lf 125358150811726) (lf 1597507) (lf 1597507)) (node (lf 134705543946405) (lf 1022408384407977998) (lf 134705543946405) (lf 134705543946405)) (node (lf 3162383) (lf 1153030366324899862) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244315) (lf 1153035864151556122) (lf 77978150488493595035746308)) (node (lf 11476967587) (lf 1135020364721520718) (lf 11476967587) (lf 11476967587)) (node (lf 1026930679425286276) (lf 131956697071716) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9076843046387410583718) (lf 1022439171136667668) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 10403045515) (lf 3244369) (lf 7674674288259443916838) (lf 10403045515)) (node (lf 10994520700901422022666) (lf 1294420) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 112713566560397) (lf 7600896327959819272246) (lf 112713566560397) (lf 112713566560397)) (node (lf 8389501029) (lf 1022435874480783408) (lf 8389501029) (lf 8389501029))) (node (node (lf 12013723795) (lf 3383707) (lf 1153035866567475262) (lf 12013723795)) (node (lf 11363716797751741530132) (lf 1144034162723766362) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 5704933395) (lf 8855464078357723643962) (lf 5704933395) (lf 5704933395)) (node (lf 2007219) (lf 7674566187574735667212) (lf 2007219) (lf 2007219))) (node (node (lf 102815008776339) (lf 15435874311) (lf 102815008776339) (lf 102815008776339)) (node (lf 32439015923739) (lf 1144008871808794668) (lf 32439015923739) (lf 32439015923739)) (node (lf 16980353229) (lf 139646433427540) (lf 16980353229) (lf 16980353229)) (node (lf 17249050845) (lf 1153006176934510612) (lf 17249050845) (lf 17249050845)))) (node (node (node (lf 106501) (lf 3244331) (lf 7231952427191074488352) (lf 106501)) (node (lf 125906229469349) (lf 1026940570868416602) (lf 125906229469349) (lf 125906229469349)) (node (lf 8486430125394151096454) (lf 7600878312461798129716) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 108807751488355205353373736) (lf 1022407285701640218) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 13758734477) (lf 3375457) (lf 7969822198936891752496) (lf 13758734477)) (node (lf 97318390292621) (lf 1080962877219536948) (lf 97318390292621) (lf 97318390292621)) (node (lf 61029271347279) (lf 927841586850152502) (lf 61029271347279) (lf 61029271347279)) (node (lf 1957999) (lf 140752723574840) (lf 1957999) (lf 1957999))) (node (node (lf 10256632912558071889926) (lf 98966650126343) (lf 1153040265822011472) (lf 10256632912558071889926)) (node (lf 34638441930791) (lf 102266124582956) (lf 34638441930791) (lf 34638441930791)) (node (lf 12544308436063486509076) (lf 1035940071327039564) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 8389566565) (lf 1153025967607234572) (lf 8389566565) (lf 8389566565))) (node (node (lf 1319061) (lf 918833285130780679) (lf 1319061) (lf 1319061)) (node (lf 2072763) (lf 119858981978166) (lf 2072763) (lf 2072763)) (node (lf 140202699514015) (lf 9298240003512342544486) (lf 140202699514015) (lf 140202699514015)) (node (lf 9408965512754617893054) (lf 990893083023835156) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1630343) (lf 3424567) (lf 990906277968871456) (lf 1630343)) (node (lf 127005875298467) (lf 1080990363332509798) (lf 127005875298467) (lf 127005875298467)) (node (lf 14027399365) (lf 7600977391653600460852) (lf 14027399365) (lf 14027399365)) (node (lf 1007725) (lf 1022421579755667488) (lf 1007725) (lf 1007725))) (node (node (lf 2214731791) (lf 3391851) (lf 999920075367235632) (lf 2214731791)) (node (lf 7583703085) (lf 981886983952089146) (lf 7583703085) (lf 7583703085)) (node (lf 131405532684431) (lf 9371972910223507357750) (lf 131405532684431) (lf 131405532684431)) (node (lf 13577312605488510992432) (lf 1044959921408114758) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 5972893719) (lf 11543830572) (lf 5972893719) (lf 5972893719)) (node (lf 105015642841255) (lf 8855247897879028072492) (lf 105015642841255) (lf 105015642841255)) (node (lf 1108007568621060294) (lf 9372026965513663807564) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 7986798647) (lf 6493974567954688507918) (lf 7986798647) (lf 7986798647))) (node (node (lf 122606352326807) (lf 1035927978779656246) (lf 122606352326807) (lf 122606352326807)) (node (lf 139650796044470) (lf 139650460008506) (lf 139650796044470) (lf 139650796044470)) (node (lf 1892579) (lf 1022425976460066828) (lf 1892579) (lf 1892579)) (node (lf 3178761) (lf 6789122477532624715798) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1253521) (lf 3195205) (lf 990893084097576996) (lf 1253521)) (node (lf 7046897705) (lf 1144052852273938439) (lf 7046897705) (lf 7046897705)) (node (lf 14698520779) (lf 1144013269855010868) (lf 14698520779) (lf 14698520779)) (node (lf 1941675) (lf 1022435873675477028) (lf 1941675) (lf 1941675))) (node (node (lf 14027071633) (lf 3408249) (lf 7969930289725995352120) (lf 14027071633)) (node (lf 3959873587) (lf 1026933975342153806) (lf 3959873587) (lf 3959873587)) (node (lf 101553901283135817486237712) (lf 927843783457488954) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 9445818464107209818288) (lf 17181728988) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 14564139161) (lf 12483338298) (lf 14564139161) (lf 14564139161)) (node (lf 3825639465) (lf 927836089292013612) (lf 3825639465) (lf 3825639465)) (node (lf 52232909905947) (lf 9372026966613175435342) (lf 52232909905947) (lf 52232909905947)) (node (lf 1040507) (lf 8560117990604973473806) (lf 1040507) (lf 1040507))) (node (node (lf 8191210140627843104918) (lf 1135009369739460666) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 13624713411) (lf 138552290541646) (lf 13624713411) (lf 13624713411)) (node (lf 9003056068993060733092) (lf 1022425976594284558) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3293455) (lf 1153040261929697302) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 1138823) (lf 3424547) (lf 1153049058291286042) (lf 1138823)) (node (lf 12013887651) (lf 1144027563506122759) (lf 12013887651) (lf 12013887651)) (node (lf 56630151028807) (lf 131956831289446) (lf 56630151028807) (lf 56630151028807)) (node (lf 66527500755045) (lf 1022405086409916438) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 13624369291) (lf 3391829) (lf 1153025969352065062) (lf 13624369291)) (node (lf 12550758563) (lf 16107421808) (lf 12550758563) (lf 12550758563)) (node (lf 130306155323533) (lf 8486340043499488362550) (lf 130306155323533) (lf 130306155323533)) (node (lf 8389500973) (lf 140752723509296) (lf 8389500973) (lf 8389500973))) (node (node (lf 7748434236364146507923) (lf 3506559) (lf 1153043563148984382) (lf 7748434236364146507923)) (node (lf 12148170917) (lf 1144039660281905252) (lf 12148170917) (lf 12148170917)) (node (lf 1728707) (lf 1035930176930496570) (lf 1728707) (lf 1728707)) (node (lf 2023603) (lf 7674638245168773726220) (lf 2023603) (lf 2023603))) (node (node (lf 120409073901723) (lf 1089656) (lf 120409073901723) (lf 120409073901723)) (node (lf 11585104749883086422042) (lf 112162266251316) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 8523604059) (lf 9371972930014716657754) (lf 8523604059) (lf 8523604059)) (node (lf 69826438225983) (lf 6789140490831622602772) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 1155205) (lf 3457325) (lf 8191183119025716002848) (lf 1155205)) (node (lf 8412526037914533249156) (lf 1135026961187028999) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5973286983) (lf 8486322028001467220020) (lf 5973286983) (lf 5973286983)) (node (lf 132506789404873) (lf 1022424877887946778) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 9961593089371192508422) (lf 3514795) (lf 7674701315354766327856) (lf 9961593089371192508422)) (node (lf 11879686309) (lf 918834390145531958) (lf 11879686309) (lf 11879686309)) (node (lf 100949364644900102929465414) (lf 1035927976699134006) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8523735143) (lf 140752723623998) (lf 8523735143) (lf 8523735143))) (node (node (lf 100615985504407) (lf 112160790339660) (lf 1153043564356943952) (lf 100615985504407)) (node (lf 34638307581975) (lf 119858310889516) (lf 34638307581975) (lf 34638307581975)) (node (lf 14967054535) (lf 8412697194487219961932) (lf 14967054535) (lf 14967054535)) (node (lf 7852564533) (lf 990906276626694156) (lf 7852564533) (lf 7852564533))) (node (node (lf 1810593) (lf 98965106884660) (lf 1810593) (lf 1810593)) (node (lf 2072749) (lf 12214796342) (lf 2072749) (lf 2072749)) (node (lf 6376005665) (lf 9372081023002843512934) (lf 6376005665) (lf 6376005665)) (node (lf 17249059068) (lf 1153025968144105492) (lf 17249059068) (lf 17249059068)))) (node (node (node (lf 598033) (lf 3440955) (lf 999920074293493792) (lf 598033)) (node (lf 1035927981128999046) (lf 1135033558995271782) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 15638077641) (lf 927840484922605620) (lf 15638077641) (lf 15638077641)) (node (lf 1007727) (lf 1022435873407041568) (lf 1007727) (lf 1007727))) (node (node (lf 3288473613) (lf 3408241) (lf 1153049059767681072) (lf 3288473613)) (node (lf 132503030833321) (lf 102265185566778) (lf 132503030833321) (lf 132503030833321)) (node (lf 8781650092566125297806) (lf 9371981917422762115126) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507192074449) (lf 1022439175163199568) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 3825475609) (lf 1035922481355735084) (lf 3825475609) (lf 3825475609)) (node (lf 7010591510958326464662) (lf 8855256905078282829868) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1108007568620961942) (lf 1080977167783460942) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 2023655) (lf 1153009475066789902) (lf 2023655) (lf 2023655))) (node (node (lf 87421577519247) (lf 100064484589622) (lf 87421577519247) (lf 87421577519247)) (node (lf 4228325425) (lf 125358016593996) (lf 4228325425) (lf 4228325425)) (node (lf 59930430971941) (lf 1022439170599796748) (lf 59930430971941) (lf 59930430971941)) (node (lf 3293449) (lf 7674638250666331865110) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1646745) (lf 3162439) (lf 1153030367264423972) (lf 1646745)) (node (lf 15637749927) (lf 819749700785061932) (lf 15637749927) (lf 15637749927)) (node (lf 13893197963) (lf 8855464075059188760628) (lf 13893197963) (lf 13893197963)) (node (lf 1958059) (lf 1022413883576811558) (lf 1958059) (lf 1958059))) (node (node (lf 1812111379) (lf 3506553) (lf 1153035866164822072) (lf 1812111379)) (node (lf 12148170915) (lf 1135020366399242318) (lf 12148170915) (lf 12148170915)) (node (lf 132505178595529) (lf 9298086856935755857978) (lf 132505178595529) (lf 132505178595529)) (node (lf 958547) (lf 140753059471464) (lf 958547) (lf 958547))) (node (node (lf 50031738707979) (lf 13691314252) (lf 50031738707979) (lf 50031738707979)) (node (lf 8120639513) (lf 1035922479140995116) (lf 8120639513) (lf 8120639513)) (node (lf 12765696388194831515674) (lf 1080983764853276756) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 2089211) (lf 1153030365788028942) (lf 2089211) (lf 2089211))) (node (node (lf 1318945) (lf 1080976069815566412) (lf 1318945) (lf 1318945)) (node (lf 1613893) (lf 15435874388) (lf 1613893) (lf 1613893)) (node (lf 65427989127207) (lf 1044959917650018318) (lf 65427989127207) (lf 65427989127207)) (node (lf 3227925) (lf 6493974574551758274586) (lf 3227925) (lf 3227925)))))) (node (node (node (node (node (lf 90119) (lf 3211543) (lf 1153018271965249562) (lf 90119)) (node (lf 88521290481808) (lf 1144026464598868044) (lf 88521290481808) (lf 88521290481808)) (node (lf 97926090784102505085681668) (lf 125358956118106) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 135805324288167) (lf 1022413882368851988) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1812045835) (lf 3391821) (lf 140752253648932) (lf 1812045835)) (node (lf 15637815465) (lf 94568604172332) (lf 15637815465) (lf 15637815465)) (node (lf 44535388872717) (lf 1035926878395613236) (lf 44535388872717) (lf 44535388872717)) (node (lf 1663147) (lf 1022435873809694758) (lf 1663147) (lf 1663147))) (node (node (lf 5570224147) (lf 3391869) (lf 1044956072177893432) (lf 5570224147)) (node (lf 12550824099) (lf 10604183636) (lf 12550824099) (lf 12550824099)) (node (lf 941365585509941392) (lf 1144016568389894202) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 811059) (lf 6051198665889813790732) (lf 811059) (lf 811059))) (node (node (lf 12550660251) (lf 1089620) (lf 12550660251) (lf 12550660251)) (node (lf 101717040857256) (lf 981879284820557868) (lf 101717040857256) (lf 101717040857256)) (node (lf 9224371956933029675162) (lf 1144039658134208596) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1711436586065756268) (lf 140752253468686) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 1335435) (lf 3309861) (lf 6789194540624220913696) (lf 1335435)) (node (lf 55528894341157) (lf 8053751815) (lf 55528894341157) (lf 55528894341157)) (node (lf 13893181639) (lf 138554572243056) (lf 13893181639) (lf 13893181639)) (node (lf 66527500755017) (lf 1022431474689376278) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 81000834017446539126980612) (lf 3359067) (lf 1153035864956862502) (lf 81000834017446539126980612)) (node (lf 24741897609229) (lf 837768497341087796) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707800064226900869260) (lf 8486421108292781178934) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16175177901) (lf 1022431476971077688) (lf 16175177901) (lf 16175177901))) (node (node (lf 10182981044251920580612) (lf 8926461959) (lf 1153043563551637572) (lf 10182981044251920580612)) (node (lf 134702591025301) (lf 131951999516784) (lf 134702591025301) (lf 134702591025301)) (node (lf 48933972369429) (lf 9372080998813587701818) (lf 48933972369429) (lf 48933972369429)) (node (lf 1728691) (lf 7674674273965792755724) (lf 1728691) (lf 1728691))) (node (node (lf 10403094669) (lf 17046741118) (lf 10403094669) (lf 10403094669)) (node (lf 105015911211163) (lf 12080578612) (lf 105015911211163) (lf 105015911211163)) (node (lf 14967070879) (lf 1144034160576233562) (lf 14967070879) (lf 14967070879)) (node (lf 115457101795695841518534718) (lf 7010555462912068419604) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 122887) (lf 3391797) (lf 1153025968949411872) (lf 122887)) (node (lf 10847144904496058220550) (lf 1080989263955099748) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 5973352521) (lf 7600896326860307644468) (lf 5973352521) (lf 5973352521)) (node (lf 1080992019110461608) (lf 1044959918455324698) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 711647915559436422) (lf 3506533) (lf 990900781484392496) (lf 711647915559436422)) (node (lf 15906218149) (lf 1035927980457377846) (lf 15906218149) (lf 15906218149)) (node (lf 122609573945543) (lf 8486484158687564480566) (lf 122609573945543) (lf 122609573945543)) (node (lf 16175194319) (lf 1022439174357893188) (lf 16175194319) (lf 16175194319))) (node (node (lf 12282159251) (lf 131951999639664) (lf 1153043564893814872) (lf 12282159251)) (node (lf 105015777091763) (lf 138550008840236) (lf 105015777091763) (lf 105015777091763)) (node (lf 14967005383) (lf 8855464088253328293964) (lf 14967005383) (lf 14967005383)) (node (lf 138554908639412) (lf 1153043559793541132) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 990879889287708812) (lf 1135006071204577332) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 8523341879) (lf 12482936890) (lf 8523341879) (lf 8523341879)) (node (lf 193519952724000) (lf 1022399588180606988) (lf 193519952724000) (lf 193519952724000)) (node (lf 3195139) (lf 8560226080294565445652) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1253511) (lf 3375425) (lf 7674593222366639472676) (lf 1253511)) (node (lf 3825541159) (lf 1144046255204073477) (lf 3825541159) (lf 3825541159)) (node (lf 5302214723) (lf 9298086853637220974644) (lf 5302214723) (lf 5302214723)) (node (lf 1007659) (lf 140754333990944) (lf 1007659) (lf 1007659))) (node (node (lf 9731956877) (lf 3359091) (lf 7674728341350577111096) (lf 9731956877)) (node (lf 131953274978448) (lf 1035940075085283404) (lf 131953274978448) (lf 131953274978448)) (node (lf 62127843434573) (lf 9372080996614564446262) (lf 62127843434573) (lf 62127843434573)) (node (lf 141303419314385) (lf 124809335472216) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 12416393367) (lf 1144008871808172039) (lf 12416393367) (lf 12416393367)) (node (lf 9076653868811560468630) (lf 8043618180232095678508) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5973385241) (lf 8855464089352839921742) (lf 5973385241) (lf 5973385241)) (node (lf 66527500640313) (lf 990888684574605326) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 122608365592731) (lf 918836587625283642) (lf 122608365592731) (lf 122608365592731)) (node (lf 175926021652512) (lf 139651667968076) (lf 175926021652512) (lf 175926021652512)) (node (lf 130307766132901) (lf 1022399588314824718) (lf 130307766132901) (lf 130307766132901)) (node (lf 3260685) (lf 7674701301061115166742) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 286731) (lf 3326231) (lf 1153029267081691162) (lf 286731)) (node (lf 3422871587) (lf 1080977169192976462) (lf 3422871587) (lf 3422871587)) (node (lf 125907840344261) (lf 138553095848026) (lf 125907840344261) (lf 125907840344261)) (node (lf 9076870068535266394310) (lf 1022431474555158548) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 9597722763) (lf 3359055) (lf 990888686185218086) (lf 9597722763)) (node (lf 3959791659) (lf 12483543098) (lf 3959791659) (lf 3959791659)) (node (lf 12249124497688531337228) (lf 9372026952319524274228) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 8389533805) (lf 1022418282294476848) (lf 8389533805) (lf 8389533805))) (node (node (lf 12013707411) (lf 3506557) (lf 990899682912272446) (lf 12013707411)) (node (lf 31339638579221) (lf 1080983767940464730) (lf 31339638579221) (lf 31339638579221)) (node (lf 1080978823225868432) (lf 981886981401952314) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 2056437) (lf 6051252709085342334988) (lf 2056437) (lf 2056437))) (node (node (lf 12550627467) (lf 14630838362) (lf 12550627467) (lf 12550627467)) (node (lf 101716906541208) (lf 1035922480349102124) (lf 101716906541208) (lf 101716906541208)) (node (lf 139103053766861) (lf 1144040757645852756) (lf 139103053766861) (lf 139103053766861)) (node (lf 141304224719069) (lf 6789077440436839301140) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 1597603) (lf 3260711) (lf 990888685782564896) (lf 1597603)) (node (lf 95119098552483) (lf 139646433132551) (lf 95119098552483) (lf 95119098552483)) (node (lf 127007486173379) (lf 139654889193596) (lf 127007486173379) (lf 127007486173379)) (node (lf 66527500738633) (lf 140752723296278) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 13758472331) (lf 3490139) (lf 1153049059096592422) (lf 13758472331)) (node (lf 11068532859376786292748) (lf 981883685417205812) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1695823) (lf 9371864823832450269238) (lf 1695823) (lf 1695823)) (node (lf 16980484301) (lf 120958628094008) (lf 16980484301) (lf 16980484301))) (node (node (lf 12147957909) (lf 1294343) (lf 140752253927494) (lf 12147957909)) (node (lf 1499191) (lf 1144052854421438588) (lf 1499191) (lf 1499191)) (node (lf 12544308436063486623764) (lf 927853681478058060) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 8121131109) (lf 8560117989505461846028) (lf 8121131109) (lf 8121131109))) (node (node (lf 14832328845) (lf 819754097288069172) (lf 14832328845) (lf 14832328845)) (node (lf 16980074677) (lf 112162400469046) (lf 16980074677) (lf 16980074677)) (node (lf 17114587343) (lf 9372026978707803340900) (lf 17114587343) (lf 17114587343)) (node (lf 9445881521099734106334) (lf 7010591491709087449108) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1171591) (lf 3522869) (lf 1153029267484344352) (lf 1171591)) (node (lf 100616656707747) (lf 1144039658604183652) (lf 100616656707747) (lf 100616656707747)) (node (lf 14027399367) (lf 8855274923874838855732) (lf 14027399367) (lf 14027399367)) (node (lf 1080992018976014504) (lf 1022408385615937568) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 927828394254614662) (lf 3457383) (lf 1153035865627951152) (lf 927828394254614662)) (node (lf 1450033) (lf 1144014371514466358) (lf 1450033) (lf 1450033)) (node (lf 131405666967695) (lf 9371927874227233570870) (lf 131405666967695) (lf 131405666967695)) (node (lf 1974385) (lf 1022435875957178438) (lf 1974385) (lf 1974385))) (node (node (lf 1677910037) (lf 139648581017726) (lf 140753059414120) (lf 1677910037)) (node (lf 135802505339063) (lf 7600869300864496861228) (lf 135802505339063) (lf 135802505339063)) (node (lf 14966907031) (lf 9298194953222417596492) (lf 14966907031) (lf 14966907031)) (node (lf 8121147447) (lf 1153003977508569102) (lf 8121147447) (lf 8121147447))) (node (node (lf 122606352326811) (lf 837769595309211702) (lf 122606352326811) (lf 122606352326811)) (node (lf 140200551866527) (lf 131953878499386) (lf 140200551866527) (lf 140200551866527)) (node (lf 811075) (lf 1022418279878557708) (lf 811075) (lf 811075)) (node (lf 3514795) (lf 1153043560330412052) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1253509) (lf 3547567) (lf 990888686051000356) (lf 1253509)) (node (lf 7046766629) (lf 139646433427463) (lf 7046766629) (lf 7046766629)) (node (lf 6107521035) (lf 1035926877187506228) (lf 6107521035) (lf 6107521035)) (node (lf 1941731) (lf 1022424878559035428) (lf 1941731) (lf 1941731))) (node (node (lf 11879456909) (lf 3539315) (lf 7674737348549831868472) (lf 11879456909)) (node (lf 3959857203) (lf 1144026466142371916) (lf 3959857203) (lf 3959857203)) (node (lf 5436448785) (lf 918836586618650682) (lf 5436448785) (lf 5436448785)) (node (lf 9445818464107210014928) (lf 140754334449752) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 14563877013) (lf 12214902838) (lf 14563877013) (lf 14563877013)) (node (lf 66524279136309) (lf 8855355984270085161004) (lf 66524279136309) (lf 66524279136309)) (node (lf 12691900403601361141784) (lf 9371981930616901648462) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 13872496543862660726840) (lf 7674674275065304383502) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 122608365592719) (lf 1080966174076698682) (lf 122608365592719) (lf 122608365592719)) (node (lf 4765294659) (lf 126457662455886) (lf 4765294659) (lf 4765294659)) (node (lf 9003074085041039229124) (lf 1022413881966198798) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3211535) (lf 990906277297782806) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1138821) (lf 3277083) (lf 1153040262198132762) (lf 1138821)) (node (lf 12013838499) (lf 1135020364117164039) (lf 12013838499) (lf 12013838499)) (node (lf 1026932878448541828) (lf 15301804132) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9076870067985174806694) (lf 1044959918052671508) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 11476787339) (lf 3260753) (lf 8560118003799113007142) (lf 11476787339)) (node (lf 11611234467) (lf 14631026778) (lf 11611234467) (lf 11611234467)) (node (lf 121510062301381) (lf 837769591886659638) (lf 121510062301381) (lf 121510062301381)) (node (lf 7315693645) (lf 124809335144496) (lf 7315693645) (lf 7315693645))) (node (node (lf 14161207443) (lf 3408255) (lf 990910678028714046) (lf 14161207443)) (node (lf 11363716796102272647188) (lf 1035953269224816740) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 6107586627) (lf 1026922977675739194) (lf 6107586627) (lf 6107586627)) (node (lf 2056439) (lf 990879888347234316) (lf 2056439) (lf 2056439))) (node (node (lf 120407194820755) (lf 15436144742) (lf 120407194820755) (lf 120407194820755)) (node (lf 11585104751532957909034) (lf 9372080991117006307372) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 138553297944780) (lf 1144052852273938516) (lf 138553297944780) (lf 138553297944780)) (node (lf 16980484317) (lf 6493974571253223391252) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 172037) (lf 3375405) (lf 7674674284960909033504) (lf 172037)) (node (lf 125906229502117) (lf 1080983766396960858) (lf 125906229502117) (lf 125906229502117)) (node (lf 1646665) (lf 819754093865517108) (lf 1646665) (lf 1646665)) (node (lf 132506789404901) (lf 1022413882771505178) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 7527046280383705464964) (lf 3408225) (lf 990893084902883376) (lf 7527046280383705464964)) (node (lf 11611234469) (lf 98966650683444) (lf 11611234469) (lf 11611234469)) (node (lf 52232238784527) (lf 9298086854736732602422) (lf 52232238784527) (lf 52232238784527)) (node (lf 7584211047) (lf 1022424880303865918) (lf 7584211047) (lf 7584211047))) (node (node (lf 1252013892092182534) (lf 98966650806324) (lf 999920077514719312) (lf 1252013892092182534)) (node (lf 34638441930775) (lf 112161729380396) (lf 34638441930775) (lf 34638441930775)) (node (lf 14967054547) (lf 112158239785036) (lf 14967054547) (lf 14967054547)) (node (lf 8389566549) (lf 7969876222341210996748) (lf 8389566549) (lf 8389566549))) (node (node (lf 14832378005) (lf 927840484519739399) (lf 14832378005) (lf 14832378005)) (node (lf 1482925) (lf 125356540198966) (lf 1482925) (lf 1482925)) (node (lf 1144036915530023070) (lf 9372026979807314968678) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 141304359002353) (lf 8191183112428646236180) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 204807) (lf 3178809) (lf 1153035864554209312) (lf 204807)) (node (lf 819747502366670982) (lf 1080990363466727526) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 14564270277) (lf 8855355988668131672116) (lf 14564270277) (lf 14564270277)) (node (lf 893003) (lf 1022424878290599968) (lf 893003) (lf 893003))) (node (node (lf 3288473615) (lf 3457387) (lf 1044956071641022512) (lf 3288473615)) (node (lf 7583703081) (lf 1026922980225876026) (lf 7583703081) (lf 7583703081)) (node (lf 8781650092566125297862) (lf 8855473083357955145782) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13577312605488510795824) (lf 140752723689542) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 2214797333) (lf 94567060373548) (lf 2214797333) (lf 2214797333)) (node (lf 105015642841239) (lf 9371756731943835041836) (lf 105015642841239) (lf 105015642841239)) (node (lf 999917878626533526) (lf 1144026463994839116) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 17114783975) (lf 6789122473134578204686) (lf 17114783975) (lf 17114783975))) (node (node (lf 105014166282383) (lf 1035927978913873974) (lf 105014166282383) (lf 105014166282383)) (node (lf 1144019321196298398) (lf 113263388508236) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1859779) (lf 1022431474018287628) (lf 1859779) (lf 1859779)) (node (lf 3211529) (lf 1153009475603660822) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1384593) (lf 3227973) (lf 8560118002699601379364) (lf 1384593)) (node (lf 11342766245) (lf 1144052852877934716) (lf 11342766245) (lf 11342766245)) (node (lf 13758980235) (lf 8855419039062914973748) (lf 13758980235) (lf 13758980235)) (node (lf 1958115) (lf 124809335046180) (lf 1958115) (lf 1958115))) (node (node (lf 14027202705) (lf 3424633) (lf 990906279579484216) (lf 14027202705)) (node (lf 3959840803) (lf 1035941174596911182) (lf 3959840803) (lf 3959840803)) (node (lf 114912858317001) (lf 8043708259921224646714) (lf 114912858317001) (lf 114912858317001)) (node (lf 9445818464106941382832) (lf 17181925596) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 7969822190145161576596) (lf 12482723847) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 3825639449) (lf 9298086849239174463532) (lf 3825639449) (lf 3825639449)) (node (lf 12765696389844703002698) (lf 1135020364117508174) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 1007707) (lf 1153022669206519822) (lf 1007707) (lf 1007707))) (node (node (lf 8191210140627843104910) (lf 1144016568389681157) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 14161584323) (lf 139651802185806) (lf 14161584323) (lf 14161584323)) (node (lf 9003074083391570215076) (lf 1022431474152505358) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3326223) (lf 140752253534230) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 1204359) (lf 3178789) (lf 6789140497428692369440) (lf 1204359)) (node (lf 8338730055520019054755) (lf 1144027564110495822) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 56630151012419) (lf 15436021862) (lf 56630151012419) (lf 56630151012419)) (node (lf 57731273498697) (lf 1022407285433204758) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 7453250302387237781643) (lf 3424597) (lf 1153029267886997542) (lf 7453250302387237781643)) (node (lf 12550758539) (lf 1294456) (lf 12550758539) (lf 12550758539)) (node (lf 121509793800333) (lf 8855274924974350483510) (lf 121509793800333) (lf 121509793800333)) (node (lf 7315497005) (lf 140749300523056) (lf 7315497005) (lf 7315497005))) (node (node (lf 1220629) (lf 3539327) (lf 1153030369411907652) (lf 1220629)) (node (lf 12148170901) (lf 1080990365010231398) (lf 12148170901) (lf 12148170901)) (node (lf 1728659) (lf 9298194943326812946490) (lf 1728659) (lf 1728659)) (node (lf 2056419) (lf 990888684440387596) (lf 2056419) (lf 2056419))) (node (node (lf 8043618172539877081226) (lf 1106040) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 94905178124557991190806554) (lf 113261777895476) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 8523604047) (lf 9371981937213971415130) (lf 8523604047) (lf 8523604047)) (node (lf 14093884496544902529118) (lf 7231862348601457147924) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1220741) (lf 3522861) (lf 8560118000500578123808) (lf 1220741)) (node (lf 8412526040113556504708) (lf 1135026961925505114) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7047028807) (lf 8855256909476329340980) (lf 7047028807) (lf 7047028807)) (node (lf 132506789404841) (lf 1022431474957811738) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1216014781417381894) (lf 3375461) (lf 990896383437815856) (lf 1216014781417381894)) (node (lf 97318390243469) (lf 927841589400289334) (lf 97318390243469) (lf 97318390243469)) (node (lf 100949364644900102929465358) (lf 1080963973643927606) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7449927759) (lf 1022425980218163268) (lf 7449927759) (lf 7449927759))) (node (node (lf 10671562903) (lf 113260301967438) (lf 1153049061915164752) (lf 10671562903)) (node (lf 65425170161703) (lf 125355869110316) (lf 65425170161703) (lf 65425170161703)) (node (lf 16577716441) (lf 8486484170782192386124) (lf 16577716441) (lf 16577716441)) (node (lf 7852433461) (lf 1153035863212032012) (lf 7852433461) (lf 7852433461))) (node (node (lf 1220749) (lf 1035926879402246196) (lf 1220749) (lf 1220749)) (node (lf 138550948823212) (lf 138550679928886) (lf 138550948823212) (lf 138550948823212)) (node (lf 5973352481) (lf 1135039055815180400) (lf 5973352481) (lf 5973352481)) (node (lf 141304291885296) (lf 7674728321559367811092) (lf 141304291885296) (lf 141304291885296)))) (node (node (node (lf 598041) (lf 3473723) (lf 1044956070567280672) (lf 598041)) (node (lf 1035927981061849222) (lf 1144040757645852677) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15638143177) (lf 8412643138097551884340) (lf 15638143177) (lf 15638143177)) (node (lf 909387) (lf 124809335013408) (lf 909387) (lf 909387))) (node (node (lf 5435957261) (lf 3441009) (lf 7674701319752812838968) (lf 5435957261)) (node (lf 132503030833297) (lf 1135009371282964538) (lf 132503030833297) (lf 132503030833297)) (node (lf 8781650092566125265038) (lf 1080963974181027894) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507192074417) (lf 1044959922079203408) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 5972959257) (lf 1080958476085460999) (lf 5972959257) (lf 5972959257)) (node (lf 9076653869361651925158) (lf 9371765739143089799212) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1108007568218308758) (lf 113257751412814) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 16577781943) (lf 6789140487533087719438) (lf 16577781943) (lf 16577781943))) (node (node (lf 105014032031895) (lf 100064618807350) (lf 105014032031895) (lf 105014032031895)) (node (lf 4228325409) (lf 126457528238156) (lf 4228325409) (lf 4228325409)) (node (lf 57731139018789) (lf 1044959917515800588) (lf 57731139018789) (lf 57731139018789)) (node (lf 3326217) (lf 990888685111476246) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1646761) (lf 3227975) (lf 8191291207615796346916) (lf 1646761)) (node (lf 11879653541) (lf 837764099294576684) (lf 11879653541) (lf 11879653541)) (node (lf 14698504387) (lf 1026919679140855860) (lf 14698504387) (lf 14698504387)) (node (lf 1859787) (lf 1022418281623388198) (lf 1859787) (lf 1859787))) (node (node (lf 3422724115) (lf 3539321) (lf 990910677626060856) (lf 3422724115)) (node (lf 12148170899) (lf 1144027565653999694) (lf 12148170899) (lf 12148170899)) (node (lf 132505178595473) (lf 9371873833230728282170) (lf 132505178595473) (lf 132505178595473)) (node (lf 958515) (lf 140754334580840) (lf 958515) (lf 958515))) (node (node (lf 1270046982567772170) (lf 13825515598) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 94300641405253634983526424) (lf 94566053740588) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 104576584825607806998102042) (lf 119854821228628) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2056411) (lf 990906276760911886) (lf 2056411) (lf 2056411))) (node (node (lf 270361) (lf 112159246712908) (lf 270361) (lf 270361)) (node (lf 55531042021443) (lf 16107044948) (lf 55531042021443) (lf 55531042021443)) (node (lf 57731273252903) (lf 140752723230734) (lf 57731273252903) (lf 57731273252903)) (node (lf 3277077) (lf 6789122479731647971354) (lf 3277077) (lf 3277077)))))) (node (node (node (node (node (lf 155655) (lf 3227927) (lf 7969822186842263846938) (lf 155655)) (node (lf 1335331) (lf 113258758045774) (lf 1335331) (lf 1335331)) (node (lf 97926681079912863791333380) (lf 126458467762266) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 128108608413863) (lf 1022418280415428628) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 2885787659) (lf 3440973) (lf 1153049058962374692) (lf 2885787659)) (node (lf 15637881001) (lf 1144008873956327468) (lf 15637881001) (lf 15637881001)) (node (lf 12249124497688531386436) (lf 9298194940028278063156) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 9224444023323630321834) (lf 124809335062566) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 3422773267) (lf 3416479) (lf 140752253812792) (lf 3422773267)) (node (lf 12550824083) (lf 139648580960340) (lf 12550824083) (lf 12550824083)) (node (lf 8855378520966094717072) (lf 8412697184591615311930) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 679987) (lf 1153002877862707212) (lf 679987) (lf 679987))) (node (node (lf 14698143899) (lf 688135) (lf 14698143899) (lf 14698143899)) (node (lf 101717040857240) (lf 9298140892434703007788) (lf 101717040857240) (lf 101717040857240)) (node (lf 9224371956933029609626) (lf 1080990361923141716) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 208915598884980) (lf 1153043559927758862) (lf 208915598884980) (lf 208915598884980)))) (node (node (node (lf 1597579) (lf 3162407) (lf 7305703374689027883040) (lf 1597579)) (node (lf 88253503491431971867082756) (lf 9060679764) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 127007486189767) (lf 139654083887216) (lf 127007486189767) (lf 127007486189767)) (node (lf 66527500754985) (lf 1022435872735952918) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 9887797121270128132100) (lf 3391835) (lf 1153040263003439142) (lf 9887797121270128132100)) (node (lf 26941055082509) (lf 918833290633904180) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707854109071898132620) (lf 8855355989767643299894) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16980484325) (lf 1022435875017654328) (lf 16980484325) (lf 16980484325))) (node (node (lf 83418980840614172431630340) (lf 94568604295212) (lf 990906280519008326) (lf 83418980840614172431630340)) (node (lf 12148056213) (lf 1144046257351671920) (lf 12148056213) (lf 12148056213)) (node (lf 48933972254741) (lf 8412643151291691417676) (lf 48933972254741) (lf 48933972254741)) (node (lf 9224480056518695862450) (lf 7969822179145682452492) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1269909) (lf 17046683655) (lf 1269909) (lf 1269909)) (node (lf 9224227823600260169882) (lf 138550545711156) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 140202699612367) (lf 9372081016405773746266) (lf 140202699612367) (lf 140202699612367)) (node (lf 141304358953151) (lf 7674638249566820237332) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 188423) (lf 3424565) (lf 7305793446681575456800) (lf 188423)) (node (lf 88859811120682653817520134) (lf 125352379449351) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7047094345) (lf 8043618184630142189620) (lf 7047094345) (lf 7047094345)) (node (lf 8855486620552901755048) (lf 140752723329050) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 7600770206283894702214) (lf 3539301) (lf 1153030368069730352) (lf 7600770206283894702214)) (node (lf 130303739076749) (lf 1080963976731164726) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912858267791) (lf 8855419040162426601526) (lf 114912858267791) (lf 114912858267791)) (node (lf 17114718439) (lf 1044959921273897028) (lf 17114718439) (lf 17114718439))) (node (node (lf 12282224791) (lf 10604290168) (lf 1153049062452035672) (lf 12282224791)) (node (lf 101717107957911) (lf 139649520484396) (lf 101717107957911) (lf 101717107957911)) (node (lf 14967005335) (lf 1026932873280389196) (lf 14967005335) (lf 14967005335)) (node (lf 2023543) (lf 1153049057351761932) (lf 2023543) (lf 2023543))) (node (node (lf 88521357615255) (lf 1144013269854748677) (lf 88521357615255) (lf 88521357615255)) (node (lf 69823216705591) (lf 119859250413626) (lf 69823216705591) (lf 69823216705591)) (node (lf 1859683) (lf 1022401787203895308) (lf 1859683) (lf 1859683)) (node (lf 3227907) (lf 1153035863748902932) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1384583) (lf 3408193) (lf 1153012775078117412) (lf 1384583)) (node (lf 7046766631) (lf 1144046255204073479) (lf 7046766631) (lf 7046766631)) (node (lf 6107553867) (lf 9371873829932193398836) (lf 6107553867) (lf 6107553867)) (node (lf 614443) (lf 1022408385884373028) (lf 614443) (lf 614443))) (node (node (lf 10805715087) (lf 3391859) (lf 990899682509619256) (lf 10805715087)) (node (lf 1080961228892078224) (lf 1080976071359070284) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 7583965263) (lf 7600977394952135344186) (lf 7583965263) (lf 7583965263)) (node (lf 141303419314353) (lf 1022439175700070488) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 14563877015) (lf 1144008872412823596) (lf 14563877015) (lf 14563877015)) (node (lf 1515577) (lf 8412553061706957799468) (lf 1515577) (lf 1515577)) (node (lf 66526426865689) (lf 9371972923417646891086) (lf 66526426865689) (lf 66526426865689)) (node (lf 13872496543863466164312) (lf 1153018271159943182) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 105014031999119) (lf 927843786880041018) (lf 105014031999119) (lf 105014031999119)) (node (lf 175926021586976) (lf 13825114190) (lf 175926021586976) (lf 175926021586976)) (node (lf 134705812644037) (lf 1022405085873045518) (lf 134705812644037) (lf 134705812644037)) (node (lf 3293453) (lf 1153025968278323222) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 548875) (lf 3162395) (lf 1153030366593335322) (lf 548875)) (node (lf 87650737709102135901454371) (lf 1080977169327194190) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 918844288368394372) (lf 139652607492186) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 9076870068535266394278) (lf 1022435872601735188) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 11476770955) (lf 3457359) (lf 8560081975002093977638) (lf 11476770955)) (node (lf 3959775267) (lf 13691502668) (lf 3959775267) (lf 3959775267)) (node (lf 121510062301387) (lf 1135006070466347060) (lf 121510062301387) (lf 121510062301387)) (node (lf 7584194637) (lf 1022424879364341808) (lf 7584194637) (lf 7584194637))) (node (node (lf 14161191059) (lf 3539325) (lf 1153030369009254462) (lf 14161191059)) (node (lf 31339638464533) (lf 119857371611226) (lf 31339638464533) (lf 31339638464533)) (node (lf 1728595) (lf 9298140900131284402234) (lf 1728595) (lf 1728595)) (node (lf 2007267) (lf 6493974566855176880140) (lf 2007267) (lf 2007267))) (node (node (lf 14698111115) (lf 15301910628) (lf 14698111115) (lf 14698111115)) (node (lf 1531963) (lf 9371981911925203976236) (lf 1531963) (lf 1531963)) (node (lf 14832853197) (lf 131949449314388) (lf 14832853197) (lf 14832853197)) (node (lf 17249050869) (lf 7674521155976508391444) (lf 17249050869) (lf 17249050869)))) (node (node (node (lf 7158066364012550996100) (lf 3309863) (lf 8560081971703559094304) (lf 7158066364012550996100)) (node (lf 125905692565667) (lf 139647037456468) (lf 125905692565667) (lf 125905692565667)) (node (lf 15503777987) (lf 6863008549512073887796) (lf 15503777987) (lf 15503777987)) (node (lf 66527500738601) (lf 140754333909014) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 112711552835723) (lf 3539291) (lf 7010591507102250238000) (lf 112711552835723)) (node (lf 11068532857727317475340) (lf 1026919681690992692) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 52232238784583) (lf 927841584434233398) (lf 52232238784583) (lf 52232238784583)) (node (lf 16980484269) (lf 1044959920468590648) (lf 16980484269) (lf 16980484269))) (node (node (lf 810731505810817156) (lf 1294471) (lf 1153043563685855302) (lf 810731505810817156)) (node (lf 34638441930803) (lf 98967589650476) (lf 34638441930803) (lf 34638441930803)) (node (lf 102762974708232082422267924) (lf 9298086866831360507980) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 8121131093) (lf 1153022669072302092) (lf 8121131093) (lf 8121131093))) (node (node (lf 1810587) (lf 837768495797583924) (lf 1810587) (lf 1810587)) (node (lf 1532077) (lf 113261912113206) (lf 1532077) (lf 1532077)) (node (lf 14966972575) (lf 1135032458745413732) (lf 14966972575) (lf 14966972575)) (node (lf 9445881521099734106302) (lf 7231952420594004721684) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1237127) (lf 3359031) (lf 8560181050895361425440) (lf 1237127)) (node (lf 127004935774371) (lf 1144039658134208519) (lf 127004935774371) (lf 127004935774371)) (node (lf 14564270279) (lf 837768494790950964) (lf 14564270279) (lf 14564270279)) (node (lf 909421) (lf 1022413883174158368) (lf 909421) (lf 909421))) (node (node (lf 1187857) (lf 3309929) (lf 990910677089189936) (lf 1187857)) (node (lf 3288703017) (lf 927843788423544890) (lf 3288703017) (lf 3288703017)) (node (lf 113813078204559) (lf 8486529194683838267446) (lf 113813078204559) (lf 113813078204559)) (node (lf 62129454063665) (lf 124809335324742) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 2214797335) (lf 139648581034110) (lf 1153049062854688862) (lf 2214797335)) (node (lf 101717107859607) (lf 810742496564248620) (lf 101717107859607) (lf 101717107859607)) (node (lf 16577716375) (lf 9371981929517390020684) (lf 16577716375) (lf 16577716375)) (node (lf 8523800679) (lf 1153006176531857422) (lf 8523800679) (lf 8523800679))) (node (node (lf 88521357582479) (lf 100064618512438) (lf 88521357582479) (lf 88521357582479)) (node (lf 140200551833759) (lf 12483231802) (lf 140200551833759) (lf 140200551833759)) (node (lf 811043) (lf 1022421578413490188) (lf 811043) (lf 811043)) (node (lf 3547567) (lf 1153049057888632852) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1384581) (lf 3359043) (lf 8560081973902582349860) (lf 1384581)) (node (lf 3825606697) (lf 139647037456504) (lf 3825606697) (lf 3825606697)) (node (lf 13893214411) (lf 98964100251700) (lf 13893214411) (lf 13893214411)) (node (lf 2056429) (lf 1022425978070679588) (lf 2056429) (lf 2056429))) (node (node (lf 14026940557) (lf 3252619) (lf 8191246182614638837816) (lf 14026940557)) (node (lf 3557187619) (lf 113260301549646) (lf 3557187619) (lf 3557187619)) (node (lf 7583965257) (lf 9298077849736501100602) (lf 7583965257) (lf 7583965257)) (node (lf 9445818464107210014896) (lf 124809469722718) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 12416458905) (lf 12214919222) (lf 12416458905) (lf 12416458905)) (node (lf 3825655849) (lf 918828890037256236) (lf 3825655849) (lf 3825655849)) (node (lf 14564262040) (lf 1080977168320561230) (lf 14564262040) (lf 14564262040)) (node (lf 13872496542763149099064) (lf 990893082621181966) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 7010483411371519295630) (lf 1080966174210916410) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 97322144410151951708749891) (lf 131955220676686) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 9003074085041039229092) (lf 1022418280012775438) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3244303) (lf 8191291199919214952470) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1204357) (lf 3293467) (lf 140752253567002) (lf 1204357)) (node (lf 11476983971) (lf 1135020364855738446) (lf 11476983971) (lf 11476983971)) (node (lf 1026932878649892996) (lf 138553766936676) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1908841) (lf 140752723279892) (lf 1908841) (lf 1908841))) (node (node (lf 13624270987) (lf 3342673) (lf 1153022670817132582) (lf 13624270987)) (node (lf 12550774955) (lf 15302115428) (lf 12550774955) (lf 12550774955)) (node (lf 114912724033677) (lf 8043618185729653817398) (lf 114912724033677) (lf 114912724033677)) (node (lf 7315693613) (lf 1044959919931719728) (lf 7315693613) (lf 7315693613))) (node (node (lf 12013756563) (lf 3441023) (lf 1153040264614051902) (lf 12013756563)) (node (lf 11363716797751741415444) (lf 1080989265498603620) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 6107586579) (lf 9298185936127558189114) (lf 6107586579) (lf 6107586579)) (node (lf 2023651) (lf 1153009474932572172) (lf 2023651) (lf 2023651))) (node (node (lf 102815008776331) (lf 16107217008) (lf 102815008776331) (lf 102815008776331)) (node (lf 11585104751532957909018) (lf 100067638165556) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1826911) (lf 8855464095949909688410) (lf 1826911) (lf 1826911)) (node (lf 9445872513900345131228) (lf 6789122476433113088020) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 303109) (lf 3391789) (lf 7969822190140798730272) (lf 303109)) (node (lf 6641602578041397330052) (lf 119855828107354) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4899528773) (lf 8043600170231632674868) (lf 4899528773) (lf 4899528773)) (node (lf 128108608659657) (lf 1022418280818081818) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1171471) (lf 3440993) (lf 8560118009296671146032) (lf 1171471)) (node (lf 95119232770189) (lf 1144013272002838580) (lf 95119232770189) (lf 95119232770189)) (node (lf 52232104501263) (lf 9371873831031705026614) (lf 52232104501263) (lf 52232104501263)) (node (lf 8523751535) (lf 1022431477373730878) (lf 8523751535) (lf 8523751535))) (node (node (lf 1252030384833748998) (lf 100066162434102) (lf 1044956073788506192) (lf 1252030384833748998)) (node (lf 65425170178103) (lf 113261241024556) (lf 65425170178103) (lf 65425170178103)) (node (lf 14564352199) (lf 1135019264605585484) (lf 14564352199) (lf 14564352199)) (node (lf 8389566517) (lf 1153029266142167052) (lf 8389566517) (lf 8389566517))) (node (node (lf 1319053) (lf 927840488345157684) (lf 1319053) (lf 1319053)) (node (lf 16980025517) (lf 126456051843126) (lf 16980025517) (lf 16980025517)) (node (lf 6376071249) (lf 1135033558257041510) (lf 6376071249) (lf 6376071249)) (node (lf 141304291885296) (lf 8560117993903508357140) (lf 141304291885296) (lf 141304291885296)))) (node (node (node (lf 598023) (lf 3359035) (lf 990910676015448096) (lf 598023)) (node (lf 1035920284480454790) (lf 126451891093511) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 15638012101) (lf 918833288083767348) (lf 15638012101) (lf 15638012101)) (node (lf 892971) (lf 1022425977802244128) (lf 892971) (lf 892971))) (node (node (lf 5435957263) (lf 3285391) (lf 140752253747248) (lf 5435957263)) (node (lf 7583703057) (lf 1035930179480633402) (lf 7583703057) (lf 7583703057)) (node (lf 8191291231262545068174) (lf 1035927977907241014) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13577312605488242360368) (lf 1022435876628267088) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 3825410069) (lf 981879282806915077) (lf 3825410069) (lf 3825410069)) (node (lf 100617327796375) (lf 6863008545114027376684) (lf 100617327796375) (lf 100617327796375)) (node (lf 1108007568621060246) (lf 9372081008709192351820) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 2089207) (lf 7674566188674247294990) (lf 2089207) (lf 2089207))) (node (node (lf 122606352326799) (lf 1080963975053443126) (lf 122606352326799) (lf 122606352326799)) (node (lf 139650796044446) (lf 13690896460) (lf 139650796044446) (lf 139650796044446)) (node (lf 1859747) (lf 1022435872064864268) (lf 1859747) (lf 1859747)) (node (lf 3227913) (lf 7674593214670058078230) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1646737) (lf 3260741) (lf 7674728330355460833316) (lf 1646737)) (node (lf 11879653543) (lf 11544018988) (lf 11879653543) (lf 11879653543)) (node (lf 13893198019) (lf 981883682867068980) (lf 13893198019) (lf 13893198019)) (node (lf 2056431) (lf 1044959919126413348) (lf 2056431) (lf 2056431))) (node (node (lf 1204243) (lf 3449251) (lf 8191291218610912624696) (lf 1204243)) (node (lf 3959840787) (lf 1080977170870698062) (lf 3959840787) (lf 3959840787)) (node (lf 132505178595533) (lf 8855364999165921312826) (lf 132505178595533) (lf 132505178595533)) (node (lf 9445818463007429755056) (lf 140752723886174) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1269787) (lf 12483354682) (lf 1269787) (lf 1269787)) (node (lf 8120639541) (lf 9371873825534146887724) (lf 8120639541) (lf 8120639541)) (node (lf 12765696389844703002650) (lf 1144027563506466894) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 1007675) (lf 1153025967741452302) (lf 1007675) (lf 1007675))) (node (node (lf 8191210140627843072142) (lf 1144016568389681159) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 13624729795) (lf 14630469716) (lf 13624729795) (lf 13624729795)) (node (lf 1892455) (lf 124809334865934) (lf 1892455) (lf 1892455)) (node (lf 3178773) (lf 1153043560464629782) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1335431) (lf 3195173) (lf 990882088712699936) (lf 1335431)) (node (lf 1351717) (lf 119855827861588) (lf 1351717) (lf 1351717)) (node (lf 12027628456416746422278) (lf 138553901154406) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 57731273498665) (lf 1022413882503069718) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1155085) (lf 3473749) (lf 1153030367398641702) (lf 1155085)) (node (lf 837764100167843978) (lf 16912728188) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 130305886822541) (lf 837769594302578742) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175177957) (lf 140754334122032) (lf 16175177957) (lf 16175177957))) (node (node (lf 46732801122323) (lf 10604306437) (lf 1153035866970128452) (lf 46732801122323)) (node (lf 12416622757) (lf 126454441377894) (lf 12416622757) (lf 12416622757)) (node (lf 14698569923) (lf 9372026955618059157562) (lf 14698569923) (lf 14698569923)) (node (lf 2056403) (lf 1153018271025725452) (lf 2056403) (lf 2056403))) (node (node (lf 10805797013) (lf 16912523388) (lf 10805797013) (lf 10805797013)) (node (lf 12819325099) (lf 12080283700) (lf 12819325099) (lf 12819325099)) (node (lf 69825364451407) (lf 1080983765390327898) (lf 69825364451407) (lf 69825364451407)) (node (lf 14093884496544902529086) (lf 990882087907393556) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1351813) (lf 3260721) (lf 1153022670414479392) (lf 1351813)) (node (lf 8412526040113757855876) (lf 1144034161180262490) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 5436416069) (lf 9297978767246163886132) (lf 5436416069) (lf 5436416069)) (node (lf 132506789388489) (lf 1022435873004388378) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1216014781350232070) (lf 3391845) (lf 1153025970023153712) (lf 1216014781350232070)) (node (lf 11879686285) (lf 100066162016310) (lf 11879686285) (lf 11879686285)) (node (lf 100949364644899552838074382) (lf 100063611879478) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8523735119) (lf 1022431477776384068) (lf 8523735119) (lf 8523735119))) (node (node (lf 12282175639) (lf 10604306516) (lf 999920078051590232) (lf 12282175639)) (node (lf 93694038668630720082395158) (lf 126455380754476) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14967054487) (lf 8855419052257054507084) (lf 14967054487) (lf 14967054487)) (node (lf 16980549861) (lf 1153040261258608652) (lf 16980549861) (lf 16980549861))) (node (node (lf 14832279693) (lf 1080962875676033076) (lf 14832279693) (lf 14832279693)) (node (lf 1564735) (lf 139650191573046) (lf 1564735) (lf 1564735)) (node (lf 193520355442768) (lf 9372081028500401651824) (lf 193520355442768) (lf 193520355442768)) (node (lf 17249059056) (lf 1153029266679037972) (lf 17249059056) (lf 17249059056)))) (node (node (node (lf 598057) (lf 3506491) (lf 140752253616160) (lf 598057)) (node (lf 1384489) (lf 1144040757645852679) (lf 1384489) (lf 1384489)) (node (lf 1663051) (lf 8486430114392524308532) (lf 1663051) (lf 1663051)) (node (lf 909355) (lf 1022439171941974048) (lf 909355) (lf 909355))) (node (node (lf 3288604689) (lf 3457393) (lf 990896383974686776) (lf 3288604689)) (node (lf 97318323159184) (lf 1144016570537721914) (lf 97318323159184) (lf 97318323159184)) (node (lf 8781650092016033906830) (lf 9372026953419035902006) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507191877809) (lf 140751447810128) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 5973155865) (lf 94567060668460) (lf 5973155865) (lf 5973155865)) (node (lf 9076653869361651925142) (lf 7527109346167288709164) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1777753) (lf 1144027563506171982) (lf 1777753) (lf 1777753)) (node (lf 2023607) (lf 1153011674090078222) (lf 2023607) (lf 2023607))) (node (node (lf 122606218076311) (lf 1135007170716205110) (lf 122606218076311) (lf 122606218076311)) (node (lf 4228259873) (lf 131955086458956) (lf 4228259873) (lf 4228259873)) (node (lf 107598678076773038304280644) (lf 140752723214348) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3178765) (lf 1153018271696814102) (lf 3178765) (lf 3178765)))) (node (node (node (lf 7379454317793767374980) (lf 3260743) (lf 8560226089090658467876) (lf 7379454317793767374980)) (node (lf 12416524453) (lf 927836091842150444) (lf 12416524453) (lf 12416524453)) (node (lf 14698504331) (lf 9298185932829023305780) (lf 14698504331) (lf 14698504331)) (node (lf 1859755) (lf 1022424878693253158) (lf 1859755) (lf 1859755))) (node (node (lf 5570207763) (lf 3187075) (lf 8191327247407931654200) (lf 5570207763)) (node (lf 12550856883) (lf 119857371365460) (lf 12550856883) (lf 12550856883)) (node (lf 132505178579145) (lf 1035930175722389562) (lf 132505178579145) (lf 132505178579145)) (node (lf 974947) (lf 6051171644292049518604) (lf 974947) (lf 974947))) (node (node (lf 1270064574753816586) (lf 13825064967) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 101717107974313) (lf 1144008871808499756) (lf 101717107974313) (lf 101717107974313)) (node (lf 122610379350219) (lf 1035953265466703956) (lf 122610379350219) (lf 122610379350219)) (node (lf 2056379) (lf 1153035863346249742) (lf 2056379) (lf 2056379))) (node (node (lf 270353) (lf 1135019265344110668) (lf 270353) (lf 270353)) (node (lf 46734412161093) (lf 983124) (lf 46734412161093) (lf 46734412161093)) (node (lf 108203214782563847118798918) (lf 140754333843470) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3293461) (lf 7674566195271317061658) (lf 3293461) (lf 3293461)))))) (node (node (node (node (node (lf 548871) (lf 3277079) (lf 8191183115727181119514) (lf 548871)) (node (lf 2617548835) (lf 981897977524863054) (lf 2617548835) (lf 2617548835)) (node (lf 97926681115941660810297348) (lf 131956025983066) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 131407143297191) (lf 1022424877485293588) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1812062219) (lf 3457357) (lf 6789194543922755797030) (lf 1812062219)) (node (lf 8560118009301034123428) (lf 12080889908) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 12249124497688531386380) (lf 9371981916323250487348) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1941613) (lf 1044959919260631078) (lf 1941613) (lf 1941613))) (node (node (lf 10134659219) (lf 3441021) (lf 1153043562746331192) (lf 10134659219)) (node (lf 6863008549520194945170) (lf 1026940572411920474) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1080978823360118928) (lf 8486484160886587736122) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 111830139851395718072385586) (lf 1153003977374351372) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12550627475) (lf 1106004) (lf 12550627475) (lf 12550627475)) (node (lf 833265998702641304) (lf 9371927868729675431980) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 9224362949183415074970) (lf 126451891093588) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 208915598884972) (lf 1153049057485979662) (lf 208915598884972) (lf 208915598884972)))) (node (node (node (lf 1335443) (lf 3211559) (lf 7674638256163890004000) (lf 1335443)) (node (lf 88255274378863047984037892) (lf 138547525812308) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15503794375) (lf 16912449656) (lf 15503794375) (lf 15503794375)) (node (lf 66528037642341) (lf 124809334931478) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 9887797121270329483268) (lf 3440987) (lf 140752253665318) (lf 9887797121270329483268)) (node (lf 11068532859376786292772) (lf 927840489888661556) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 8707854107422429315212) (lf 918834387595395126) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906676941) (lf 120958627897400) (lf 15906676941) (lf 15906676941))) (node (node (lf 10182981059645284720644) (lf 1294341) (lf 1153035867104346182) (lf 10182981059645284720644)) (node (lf 134702322458773) (lf 138549069316216) (lf 134702322458773) (lf 134702322458773)) (node (lf 64327403610133) (lf 8486430127586663841868) (lf 64327403610133) (lf 64327403610133)) (node (lf 2007157) (lf 990893082486964236) (lf 2007157) (lf 2007157))) (node (node (lf 14832328853) (lf 17046757502) (lf 14832328853) (lf 14832328853)) (node (lf 12550840493) (lf 139650057355316) (lf 12550840493) (lf 12550840493)) (node (lf 122610245034143) (lf 9298194966416557129828) (lf 122610245034143) (lf 122610245034143)) (node (lf 141304358887615) (lf 990888684977258516) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 319495) (lf 3473717) (lf 990899680899006496) (lf 319495)) (node (lf 10847144912192706764806) (lf 125353386246244) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 7047159881) (lf 8412553066105004310580) (lf 7047159881) (lf 7047159881)) (node (lf 1049465172316979368) (lf 140754333941786) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 927820697673220230) (lf 3359079) (lf 990906279042613296) (lf 927820697673220230)) (node (lf 15906218125) (lf 100066162311222) (lf 15906218125) (lf 15906218125)) (node (lf 131406606508239) (lf 981884782378696758) (lf 131406606508239) (lf 131406606508239)) (node (lf 16040911055) (lf 140752723673156) (lf 16040911055) (lf 16040911055))) (node (node (lf 6715326495144419672198) (lf 10604306552) (lf 1044957174105440350) (lf 6715326495144419672198)) (node (lf 105015777091751) (lf 6862999537914772619308) (lf 105015777091751) (lf 105015777091751)) (node (lf 14161600663) (lf 8855473095452583051340) (lf 14161600663) (lf 14161600663)) (node (lf 8523817079) (lf 7674512145478718750734) (lf 8523817079) (lf 8523817079))) (node (node (lf 88521357615247) (lf 1144013269854748679) (lf 88521357615247) (lf 88521357615247)) (node (lf 105015911309471) (lf 125356808634426) (lf 105015911309471) (lf 105015911309471)) (node (lf 827491) (lf 1022405085738827788) (lf 827491) (lf 827491)) (node (lf 3260675) (lf 1153040261795479572) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1646727) (lf 3440961) (lf 6789194542823244169252) (lf 1646727)) (node (lf 3288670245) (lf 1144046255808168048) (lf 3288670245) (lf 3288670245)) (node (lf 5302214667) (lf 981883680853753908) (lf 5302214667) (lf 5302214667)) (node (lf 109412288176133264657432618) (lf 1022413883442593828) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 11879456911) (lf 3424627) (lf 8560172056890246201400) (lf 11879456911)) (node (lf 1466419) (lf 112160790216780) (lf 1466419) (lf 1466419)) (node (lf 5436448841) (lf 8412634134196832010298) (lf 5436448841) (lf 5436448841)) (node (lf 132506789224625) (lf 1044959922616074328) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10805780629) (lf 12080685108) (lf 10805780629) (lf 10805780629)) (node (lf 3825655861) (lf 837764096744439852) (lf 3825655861) (lf 3825655861)) (node (lf 8120901705) (lf 1035941172046774350) (lf 8120901705) (lf 8120901705)) (node (lf 13872496543863466164280) (lf 7231952417295469838350) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 122606218043535) (lf 102263641767994) (lf 122606218043535) (lf 122606218043535)) (node (lf 175925618933792) (lf 119860592590926) (lf 175925618933792) (lf 175925618933792)) (node (lf 128108474179749) (lf 1022407284896333838) (lf 128108474179749) (lf 128108474179749)) (node (lf 3326221) (lf 1153029266813255702) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 286739) (lf 3195163) (lf 8191291202118238208026) (lf 286739)) (node (lf 11208532131) (lf 113258758340686) (lf 11208532131) (lf 11208532131)) (node (lf 8412634141899923931268) (lf 126459138850916) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8781695141208057757862) (lf 124809334915092) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 13624254603) (lf 3211601) (lf 1153018272770555942) (lf 13624254603)) (node (lf 3959775243) (lf 13825720398) (lf 3959775243) (lf 3959775243)) (node (lf 114912724082829) (lf 1144013269855305780) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584194605) (lf 1022431476434206768) (lf 7584194605) (lf 7584194605))) (node (node (lf 10403111059) (lf 3359103) (lf 990906279982137406) (lf 10403111059)) (node (lf 11363716797751741530148) (lf 1135026963469008986) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 6107603027) (lf 9371927876426256826426) (lf 6107603027) (lf 6107603027)) (node (lf 2007251) (lf 6789122472035066576908) (lf 2007251) (lf 2007251))) (node (node (lf 14698373275) (lf 15436128358) (lf 14698373275) (lf 14698373275)) (node (lf 34638576115739) (lf 9372026947921477763116) (lf 34638576115739) (lf 34638576115739)) (node (lf 16980353243) (lf 1144046255204073556) (lf 16980353243) (lf 16980353243)) (node (lf 17249050861) (lf 1153003977911222292) (lf 17249050861) (lf 17249050861)))) (node (node (node (lf 1089541) (lf 3326247) (lf 1153018272367902752) (lf 1089541)) (node (lf 125906229436579) (lf 1026940570734198874) (lf 125906229436579) (lf 125906229436579)) (node (lf 15503843527) (lf 7527091336166825705524) (lf 15503843527) (lf 15503843527)) (node (lf 108807751488355205487591464) (lf 1022405086678351898) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 13758505101) (lf 3318163) (lf 7674674293757002055728) (lf 13758505101)) (node (lf 11879686315) (lf 1035926880945750068) (lf 11879686315) (lf 11879686315)) (node (lf 44535523106831) (lf 8043708257722201391158) (lf 44535523106831) (lf 44535523106831)) (node (lf 15906480301) (lf 140749837197368) (lf 15906480301) (lf 15906480301))) (node (node (lf 1237015) (lf 98966650126341) (lf 990910679236673616) (lf 1237015)) (node (lf 31339772796967) (lf 100067101294636) (lf 31339772796967) (lf 31339772796967)) (node (lf 12544308434414017740820) (lf 1026932871938080844) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8121131061) (lf 990896381021896716) (lf 8121131061) (lf 8121131061))) (node (node (lf 10805747853) (lf 918833285130780677) (lf 10805747853) (lf 10805747853)) (node (lf 16980074669) (lf 12214501430) (lf 16980074669) (lf 16980074669)) (node (lf 17114587295) (lf 1144039658134372452) (lf 17114587295) (lf 17114587295)) (node (lf 9445881521099733975230) (lf 7969822183543728963604) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1368199) (lf 3408183) (lf 1153030366995988512) (lf 1368199)) (node (lf 127005875314855) (lf 1144039658738401380) (lf 127005875314855) (lf 127005875314855)) (node (lf 15638012103) (lf 9371783757939645825076) (lf 15638012103) (lf 15638012103)) (node (lf 893027) (lf 1022418281220735008) (lf 893027) (lf 893027))) (node (node (lf 1140973581) (lf 3342697) (lf 1153040263674527792) (lf 1140973581)) (node (lf 3288702993) (lf 102265185271866) (lf 3288702993) (lf 3288702993)) (node (lf 122609439662223) (lf 8855464076158700388406) (lf 122609439662223) (lf 122609439662223)) (node (lf 13577312605488510992464) (lf 1022439174492110918) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 3825410071) (lf 11543814188) (lf 3825410071) (lf 3825410071)) (node (lf 135802102669463) (lf 8043591158634331406380) (lf 135802102669463) (lf 135802102669463)) (node (lf 16577519767) (lf 1080976068808933452) (lf 16577519767) (lf 16577519767)) (node (lf 8523800631) (lf 6051252710184853962766) (lf 8523800631) (lf 8523800631))) (node (node (lf 105014166282391) (lf 1026920779524898870) (lf 105014166282391) (lf 105014166282391)) (node (lf 105015844192414) (lf 138550948364346) (lf 105015844192414) (lf 105015844192414)) (node (lf 1876195) (lf 1022424876948422668) (lf 1876195) (lf 1876195)) (node (lf 3383707) (lf 1153006177068728342) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1646725) (lf 3178821) (lf 1153018272636338212) (lf 1646725)) (node (lf 7046832169) (lf 1144052852743716988) (lf 7046832169) (lf 7046832169)) (node (lf 13758980291) (lf 1135006070466052148) (lf 13758980291) (lf 13758980291)) (node (lf 1941707) (lf 1022431475628900388) (lf 1941707) (lf 1941707))) (node (node (lf 11879587985) (lf 3375481) (lf 1153030368606601272) (lf 11879587985)) (node (lf 3557187603) (lf 981897979068366926) (lf 3557187603) (lf 3557187603)) (node (lf 7583965201) (lf 9371864826031473524794) (lf 7583965201) (lf 7583965201)) (node (lf 8892402629997261095088) (lf 127558584336488) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 14563942553) (lf 12482723845) (lf 14563942553) (lf 14563942553)) (node (lf 8120639543) (lf 9371864818334892130348) (lf 8120639543) (lf 8120639543)) (node (lf 1794139) (lf 9298239990318203011150) (lf 1794139) (lf 1794139)) (node (lf 1024123) (lf 8191183109130111352846) (lf 1024123) (lf 1024123))) (node (node (lf 8191075032088930599054) (lf 102263642062906) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 13356277955) (lf 13825409102) (lf 13356277955) (lf 13356277955)) (node (lf 8707908163813707907236) (lf 1022424877082640398) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3260687) (lf 1153035863883120662) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 1335429) (lf 3359011) (lf 1153043560733065242) (lf 1335429)) (node (lf 12013854883) (lf 1144027563506122757) (lf 12013854883) (lf 12013854883)) (node (lf 1630279) (lf 139653278580836) (lf 1630279) (lf 1630279)) (node (lf 62129454243941) (lf 140754333892628) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 11476885643) (lf 3375445) (lf 7674701309857208188966) (lf 11476885643)) (node (lf 11611234443) (lf 15436333158) (lf 11611234443) (lf 11611234443)) (node (lf 121510062301325) (lf 8412553067204515938358) (lf 121510062301325) (lf 121510062301325)) (node (lf 8389501005) (lf 140749300326448) (lf 8389501005) (lf 8389501005))) (node (node (lf 14161240211) (lf 3473791) (lf 140752253861950) (lf 14161240211)) (node (lf 101716973740181) (lf 125354929750116) (lf 101716973740181) (lf 101716973740181)) (node (lf 1794259) (lf 9371972912422530613306) (lf 1794259) (lf 1794259)) (node (lf 2023635) (lf 1153011673955860492) (lf 2023635) (lf 2023635))) (node (node (lf 120407194820747) (lf 16107233392) (lf 120407194820747) (lf 120407194820747)) (node (lf 11585104751532957843482) (lf 102266661453876) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 6376087631) (lf 1026940569861783642) (lf 6376087631) (lf 6376087631)) (node (lf 2089087) (lf 1153009475469443092) (lf 2089087) (lf 2089087)))) (node (node (node (lf 565253) (lf 3440941) (lf 990893083829141536) (lf 565253)) (node (lf 8412490009117514285188) (lf 1135026961187028997) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5436416071) (lf 8412535051706494795828) (lf 5436416071) (lf 5436416071)) (node (lf 128108608659625) (lf 1022421579353014298) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 1215980696489771014) (lf 3490145) (lf 1153022671488221232) (lf 1215980696489771014)) (node (lf 11611234445) (lf 837769596852715574) (lf 11611234445) (lf 11611234445)) (node (lf 61028197523471) (lf 981884780365381686) (lf 61028197523471) (lf 61028197523471)) (node (lf 7584211023) (lf 1044959920871243838) (lf 7584211023) (lf 7584211023))) (node (node (lf 100615582834835) (lf 102265185689658) (lf 140752254009424) (lf 100615582834835)) (node (lf 31339772698647) (lf 11543412780) (lf 31339772698647) (lf 31339772698647)) (node (lf 14564352151) (lf 1144026463994544204) (lf 14564352151) (lf 14564352151)) (node (lf 7852564565) (lf 1153030365653811212) (lf 7852564565) (lf 7852564565))) (node (node (lf 14832377997) (lf 98961684070407) (lf 14832377997) (lf 14832377997)) (node (lf 2072757) (lf 131953610063926) (lf 2072757) (lf 2072757)) (node (lf 6376071201) (lf 1144040757646000230) (lf 6376071201) (lf 6376071201)) (node (lf 141304291885296) (lf 1153022669609173012) (lf 141304291885296) (lf 141304291885296)))) (node (node (node (lf 204817) (lf 3391803) (lf 1153040262600785952) (lf 204817)) (node (lf 8486322021408760414342) (lf 126452897874022) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14564335817) (lf 9371864822732938641460) (lf 14564335817) (lf 14564335817)) (node (lf 909411) (lf 1022431475360464928) (lf 909411) (lf 909411))) (node (node (lf 2214731789) (lf 3375473) (lf 1153043562209460272) (lf 2214731789)) (node (lf 11216124826914660876304) (lf 1080966175754420282) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 8781587041621250719886) (lf 9298194941127789690934) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 13577312604388730732592) (lf 124809335406672) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 5972893717) (lf 981879282806915079) (lf 5972893717) (lf 5972893717)) (node (lf 105015642742935) (lf 8043600165833586163756) (lf 105015642742935) (lf 105015642742935)) (node (lf 1108004269683425430) (lf 1035941170838667342) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 17114783927) (lf 990879888481452046) (lf 17114783927) (lf 17114783927))) (node (node (lf 122608365609119) (lf 1080963975187660854) (lf 122608365609119) (lf 122608365609119)) (node (lf 139650796011678) (lf 119860458373196) (lf 139650796011678) (lf 139650796011678)) (node (lf 1876069) (lf 124809334849548) (lf 1876069) (lf 1876069)) (node (lf 3260681) (lf 1153012774138593302) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1384601) (lf 3342661) (lf 7969876235535350530084) (lf 1384601)) (node (lf 12416524455) (lf 810742501530304556) (lf 12416524455) (lf 12416524455)) (node (lf 14698537163) (lf 8486529193584326639668) (lf 14698537163) (lf 14698537163)) (node (lf 1958091) (lf 140752723410980) (lf 1958091) (lf 1958091))) (node (node (lf 1543675923) (lf 3473785) (lf 8560226100085774745656) (lf 1543675923)) (node (lf 12282405043) (lf 113260301844558) (lf 12282405043) (lf 12282405043)) (node (lf 114912858316945) (lf 927843785873408058) (lf 114912858316945) (lf 114912858316945)) (node (lf 974965) (lf 140754334498910) (lf 974965) (lf 974965))) (node (node (lf 50031738707987) (lf 13691297868) (lf 50031738707987) (lf 50031738707987)) (node (lf 8120639529) (lf 1026915279752036396) (lf 8120639529) (lf 8120639529)) (node (lf 12765696389844702937114) (lf 9372081009808703979598) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 2072827) (lf 1153029266276384782) (lf 2072827) (lf 2072827))) (node (node (lf 8191210140077751713934) (lf 112159246417996) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8338874188302428700867) (lf 15301640276) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 65427989127239) (lf 1022439170734014478) (lf 65427989127239) (lf 65427989127239)) (node (lf 3195157) (lf 1153049058022850582) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1597575) (lf 3227941) (lf 1153011675298037792) (lf 1597575)) (node (lf 55528894275619) (lf 131950321729620) (lf 55528894275619) (lf 55528894275619)) (node (lf 12027736542807803314182) (lf 139653412798566) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 66528037642343) (lf 1022424877619511318) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 9887652990688889487364) (lf 3490133) (lf 990906278371524646) (lf 9887652990688889487364)) (node (lf 1417261) (lf 17046945918) (lf 1417261) (lf 1417261)) (node (lf 8707854109071898132676) (lf 7600977392753112088630) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16980517101) (lf 1022421581366280248) (lf 16980517101) (lf 16980517101))) (node (node (lf 46732801155093) (lf 8926167047) (lf 1153040265016705092) (lf 46732801155093)) (node (lf 12416622741) (lf 1135033560538775654) (lf 12416622741) (lf 12416622741)) (node (lf 14698569875) (lf 1135009369001230394) (lf 14698569875) (lf 14698569875)) (node (lf 1859795) (lf 7231952416195958210572) (lf 1859795) (lf 1859795))) (node (node (lf 1319067) (lf 16912449543) (lf 1319067) (lf 1319067)) (node (lf 12819325083) (lf 119858847760436) (lf 12819325083) (lf 12819325083)) (node (lf 14967070927) (lf 9372026973210245202010) (lf 14967070927) (lf 14967070927)) (node (lf 14093884496544902398014) (lf 1153011674492731412) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1613957) (lf 3309873) (lf 7674701306558673305632) (lf 1613957)) (node (lf 1368103) (lf 1035953267547095140) (lf 1368103) (lf 1368103)) (node (lf 5973286981) (lf 9371765743541136310324) (lf 5973286981) (lf 5973286981)) (node (lf 132506789388457) (lf 124809334964250) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 113810124972175) (lf 3424613) (lf 7969876242132420296752) (lf 113810124972175)) (node (lf 15906250925) (lf 981884784928833590) (lf 15906250925) (lf 15906250925)) (node (lf 122609573945547) (lf 1144014369366638646) (lf 122609573945547) (lf 122609573945547)) (node (lf 16175194343) (lf 1022435875822960708) (lf 16175194343) (lf 16175194343))) (node (node (lf 100615985488019) (lf 119857371734106) (lf 1044956074325377112) (lf 100615985488019)) (node (lf 93696104730989123407855654) (lf 131952938975276) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14564253847) (lf 981896877006602316) (lf 14564253847) (lf 14564253847)) (node (lf 16980549813) (lf 1044956069225103372) (lf 16980549813) (lf 16980549813))) (node (node (lf 1810581) (lf 98964972961844) (lf 1810581) (lf 1810581)) (node (lf 4228341815) (lf 112162668904506) (lf 4228341815) (lf 4228341815)) (node (lf 193520355442720) (lf 1144052852273938552) (lf 193520355442720) (lf 193520355442720)) (node (lf 17249042672) (lf 1153030366190682132) (lf 17249042672) (lf 17249042672)))) (node (node (node (lf 79791760605869320014184452) (lf 3522875) (lf 1153043561135718432) (lf 79791760605869320014184452)) (node (lf 2751782949) (lf 1144040758250029158) (lf 2751782949) (lf 2751782949)) (node (lf 5302231115) (lf 8855364995867386429492) (lf 5302231115) (lf 5302231115)) (node (lf 811083) (lf 1044959918857977888) (lf 811083) (lf 811083))) (node (node (lf 5436088337) (lf 3482023) (lf 8560145035292481929272) (lf 5436088337)) (node (lf 131953275011240) (lf 927853684028194892) (lf 131953275011240) (lf 131953275011240)) (node (lf 1712209) (lf 1135007169977974838) (lf 1712209) (lf 1712209)) (node (lf 132507057856721) (lf 140752723771472) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10268893333) (lf 1144008871808172037) (lf 10268893333) (lf 10268893333)) (node (lf 9076626847213796245654) (lf 7600896322462261133356) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5973385289) (lf 981897976518230094) (lf 5973385289) (lf 5973385289)) (node (lf 66528440295513) (lf 1153012773601722382) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 105014032031887) (lf 1144014369366392839) (lf 105014032031887) (lf 105014032031887)) (node (lf 3825606689) (lf 13691191372) (lf 3825606689) (lf 3825606689)) (node (lf 107598678076773038304280612) (lf 140754333827084) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3195149) (lf 7674674279463350894614) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1138699) (lf 3342663) (lf 1153035864822644772) (lf 1138699)) (node (lf 15637749925) (lf 981879287370694700) (lf 15637749925) (lf 15637749925)) (node (lf 1679437) (lf 9371972909123995729972) (lf 1679437) (lf 1679437)) (node (lf 2056395) (lf 1022425978204897318) (lf 2056395) (lf 2056395))) (node (node (lf 1812127763) (lf 3219847) (lf 1153040264211398712) (lf 1812127763)) (node (lf 12282388643) (lf 126454441230420) (lf 12282388643) (lf 12282388643)) (node (lf 132505178579089) (lf 102262635135034) (lf 132505178579089) (lf 132505178579089)) (node (lf 974931) (lf 1152999579327774732) (lf 974931) (lf 974931))) (node (node (lf 10671579283) (lf 13825531982) (lf 10671579283) (lf 10671579283)) (node (lf 101717107974297) (lf 8412697176895033917484) (lf 101717107974297) (lf 101717107974297)) (node (lf 122610379350171) (lf 1080989262411497556) (lf 122610379350171) (lf 122610379350171)) (node (lf 2072701) (lf 1153040261392826382) (lf 2072701) (lf 2072701))) (node (node (lf 10805829785) (lf 1144026463994478597) (lf 10805829785) (lf 10805829785)) (node (lf 55531042054213) (lf 16912449620) (lf 55531042054213) (lf 55531042054213)) (node (lf 108203214782563847118798886) (lf 1022405086275698708) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3326229) (lf 8560009910810986151962) (lf 3326229) (lf 3326229)))))))
set_option maxRecDepth 524288 in
private def p33912 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3c2c01c803d1dfa035c7a74f0b807200f478552a98d821eb2785c0d1019e3c2a81dc6bf0c1940c62d7923aa03700f401f901b2076176c81852a7a322218a451c8a3122222c42de52a591be230205dc04301754a8e35c85fc8fab23b43ea805ea50b4a1402f528780be4a1c11247838e621a442e38329043a177c3c192a1917e23d4483529f8a7214fc0fa480191fa2002472c90511ca1c1a3ebc7d700bd1fde47f87f6a53b017c04f929b8fbe1f4a94cc0f702654a5e0b2814690a323d442852958e72239e47a88e70e0d210e48288428fd323f43f447df91fe1f7a949c14506bd4a460b7928f81de01f2946c7df11fe200a945c045100604ca518c3f90a5128be5188a2f00f94a2602f8227250f20743e947d78fae048c46a87faa50b1f544768890a5070a0416e481f91da207a940ca4b149e01f293fc77924fb1df41ea527b81d201f293cc1c10591455e8ab83e0a4ef05c403e527585160e5a8cdd1590e66466a939d24f0b0e1a1428f851d052e0a4c016527181e2080c03c8508a4df0c141819208a4db217c43588aca4d71de43a986c50f5949a63ba83c5116d46368c688a2a4cf0a2c1468224a4cb03bc101526381e601f2930c86b10bd497e22b85529197237c46551e18eea0f148f0479d8ee21e743808392a4bb22cc2df525ba322240292cc775077e478292bc0f30a16495603d82e49107220c929c9051165222e4808911111549463a686b90f35493e33d871f0b0d4936321924b85020e2a924c4f509ad491e236849ea48b115403e524389be1854375480d91fa20328e6d1cd00bd490622d807ca47f181432347cf8f9e20ca91ec6a10dd5480635a920091a71ad43cd466791a6199a91dc6c10f5548e63518477244d48de3aa87aaa4171df43918303060a482c2c447c98f92240a91ac4e30da548ce17e91e6a3e71dcc230869723e548063b988a52402228c3cd87cf0dee1e22918c911114548063b985770aea196c90047a18ee21e828cec6bd0f41243e481890510c922de3a7879e914b1dbc48789130f9e1f2448088a523391f2e3e588b6a45f1644252522d8efa0f2c3d8522b817e0b72170c28305b90b7e170807305bd48a63be819923f915663ae814506c5154e2ac87170aa5489e3618684a44b11e423a802c8f031dc43c09223a3a2487a910c42f09ba134c07480c2a43f1dc43a686b90f3918062e48600a43b1744363842f0eb2184a90dc73318d948663d987aca42f09e413985eca42b17442ea825491571f2c45552138b3a1dc4908878112021f3c451890f11a148462ce84650d7a1dc437b86f90f36141c2b9520f920a2292906c47d241711ec016520988e611bc01652078f36141e28388a4a40b0b4436852038c2e17fa464c8c91229480637f879aa3ff174c2ea802ca3fb145c2d18588a3f72424443c8df110d47e60c88195005947de481890511b147d635791b8a3e7244c3e488a5121e1f3c48087810df215ca8f8c7710f3947be16886d2a3db1a9c34251eb8b9e1cf435285eca3cf1d748f351e981620b228e8d1d1121d479e0a2835ca3cb1c8c2ad48c991ea23221c2c3850ccd478e33388a911be234a8f0c2f10725477e34591dd8ede1e028edc4530ad9476628b875d0b4605142ad479b8ee21e6a8ebc8a3122222028eac4e50da5474e45191d1922224028e7c1070259094e0278252a39b23543eb51cb87de10c28e4c03d04e6083c11c51c7809e09d412951c586960e22085c10d02161c928e1c2f706b94706299853b0e4946fe01d816900f9181e2e886070d0941361078236a093013c1498254a08b411482684352091411621d844120890e8e1d191bd842a0a728ddc4490896127a8dcc77d052a1a128dbc6c7236b11b43424001801a00042928402a367013c13b807c8a9311c434245438a92150c39251b180a2113c03e51afa0c21b3482951ad8ba21de43a98724a3570c741c051a98dca0e2403c8648a34f11643718648903b23fc40e51a384e6468a8d2c16d0405468e027820f04ad21e647e8878a3431f3c3c4c9010f11467e3b7885510ba1f3c3e58901115646762ba85770df2466e3298788a333116403e51978c9e1e248cac9010f9e215447183930cc21c1a327c64f0caa1c1c1c988e711ea21628c9c193032e00b28c8c91110a9463e8bc85bca31b244445845078f92244a280c50100ea141a8c5c4e108be121a8a8d1510b114626214802ca2d3171c39c869522d1461e1b383e2a30b1dec2c69184a307163c0c28777230546160c291838b46460628b85828bd7173c2f5517f900a23b43f6517d8eba1c928bdc77b08e2161a468c7710d7a11943cd86ff0ae521a63bd88d08f9b1f344345179a2aa22c28bbc7870caa0e4a8bac77b0a2e167c23b8580a2e71dec28b859f08ee16228b8c7350d321e0a8b5c77122e1215e3b8916b0f9e24048b288570f92244c8b8c79f0f421bdc3268782a2cb0e5437d9164a2df244c8b6c90510ad45ae3b88855121e0e54380879ea2d3088c2f0516789c216f28b2c3970caa1e0a8b1c771114622943e787c91202244c3c0864d0f35458630a8766a2bf15843b448d188ee145c2c44385920a23421c1c38500ee0e0a8aec7290d2e1e0a8adc72f06ea1da28acc7730a1e15ca8abc86322ab244448751538d321e1a8a8c51d0a3e00b28a7c7570f61190e038807705c91906320807b0c85) (ReplayFast.packedGroup 6 0x4cde201933590c2017a999c6a50e7a1e52998c4e108024472997c8f309ad224e3b2889311dd4cb622d912888171a9c20585eaa657239448948179156205a981c6a526054ca62009310a64f024406153258f9223c2991c1710ad94c861428644a63f1cac30c8766a63b0a14324525da60e497298dc7290ac24c1c4788768a6331f4c4168240a62f0bac1ca5315a5ba435a989c61922ef1a4c8bb5311a3563d3a987c913241e3d3a986c69923b94c2e13882630bfd4c262c6849ea60f483c3e488eca60b04c440087c6a6071cf42f553018bba4bfe29492fd913e230a97dc69723b94be68e98784a5ef474c8ee40c981d20322978c6c9246d4b062b085bca5471f2c2de52998d5616443ca527588c215ca939c4110945499e13d823ca4430a0c322521988ca15ca8d5c52923532254453519b8e5a465e2b08764a2ef10042ee51658d921eaa8a9c0e70191135633b84d4a14b42942fd9128a2a322ac2b950318c321d927a7c46122b124463639220920b00c47a747838ede1e0a47fc77b24e523f63b7919691eb1dbc8bb48f380964bc2476c76f233519463bd91508c9f194432748eb8ede4592474c281235123462ce88d08bff17242ff48e38ef24b0246fc045253123762e492a291ab1de481848cf806a499a466c77524e9231e3b79152917f1de490c48b78ee222da000c43f000122f613e91aa872f1dd41cb45dd8b8e1772090c033024117f62e485fc844f00d41134229806a08a2112c0350449101601b8404880700dc2014407806e101a051c0310145029601880a4813f00c404f40a180620282053c031014d04ce0228132826b011409a4131808a04c2092c033024902de02180b68173010c05c40bd808602f2121c0470485091602382448483011c1204249808e0922093c033024d091e0238246824700cc091441f8092107a20ec0490839108602484208f3f1dc43cf4835920a20d244cc905113122e648288bc8fb724443ed43ed92220fb23ecc9110fb1224e48888c6909b2444426401191aa004243ac8d510e920ae46a882a9043235441047e391aa1f8a41ec8d510791fbe46a87ee90fb2354449487b91aa21f23e2c8ed0f8921ce4768872905323b4414480591da20123fcc8ed0ff121ae476887a909721ac425483b90d620ea44fc8b9113d222645c88888ccf237c33348af91be2372106c8f50419226e47a88f2908b23d4422489591ea226a43bc8f5117d2186430887690ff2184467487190c22252436c86110fd20fe45788cc906322bc41f482d915e20b2411c8af10451f0e47f87c2904b23fc438480f91fe203a3e0c8fd0f81206647e88248e0f23ac383481791d21c1a3edc8e30e0d0fb643683ec852320c4148420d903208323ecc8170419017e3ed805e8fa71f6402f47d18fa6017a3e3c7d100bd00463e380108f8b1f1400847c38f860042901c6b30b92480a8cec77123390e4e3ba839287371dd41cd43958eea0e521ccc77507311e1e3b78786a2bb1dbc8ae47a38ee21e8a2bbc7730aed15ee3b9857a8ae71dcc2b945758ee615d22bcc7730af1177e2e385de8bc3171c2f043f580a20fd2929c6a324a54a5e0269296a5531de4954503b8ba240ea96ac4f525a94ade35092b6a4771de491d52378ef248da97ac27304a5485e2e79216a39f00ec8e751cb80a2472a8fec77b23f946063bd9180a09b09cc82643a3812e0e8a8d3c285234d0956027825484af013c12b425b809e096a218c05108611ebe3bc87ae8f5b1de43d647ab8ef21eaa3d8c7790f61453e3bc914e84b3013c12c4237807a08da2c2c77b0b09160e3bd8582874b1df41d245898ef616222c0c77b0b01161e3bd85868437175410d43f78ba60fda063c04b018d032e02580ca8c27174430940c980960322061c04b0185031602580c4816700e4059412d807604b20a3c04d028d17b62e785ec8be3173c2f846118ba21842307c5d10c1d18362e8860c8c1717443054235807a08d211ec03d047908e601e8238847700f411d440f807e103a206c03f0819104e01f8412882300fc2084415807e10528b8c76f22e117be2e785ee8be7173c2f947958eee1e52970c76f25c14b4601e92d0a49f1dec9275215809e48523e0c7c100214bce06e80e120654bc6061809325df025434252ed80be04843fb87d2a15742ac36690a29687308c1688b42a5d71c9408c92e4a5d319f414d82990e4a4b9e28c851b00594b9633e867b013647fa2ffc6b90bfd0fd61fa8430a5c71a5411182a68ab30bf41e38558a5c31dcc3b88da4a5bf01442a944bb88be138425d525385b6494a96ed10707be417a823c6b91839407682385db20394b6e2cd85991ac14b6623c80c101354b5e0b88380a5ab1b0c969c46d09b14b46032801d04714b3e026804f06c54ade36184f50de1494e36184fb0de1217e42f886b256d46863b791a09207170c42ad25312051f3e3e788548f131cc4348876f0f114b36398869123b94b2e423883991be20e2964c46522b14b1e36186eca58b20340bd47858ede1e12961c2af0d094b061e492a8911b237c44652bf878225c28d0d1a110a94af648687cd07c14aee175830ea5730c1c39252b79236487a95ac30f1183230446f8846a5670a2c92c52b1917e23d441b52af85d20d9c19f52ad8cf21bc2955c25f1d0d4a6e94d805e9e9f017c94d80a69e1701a403682dc9dfb)) (q (ReplayFast.packedGroup 6 0x326268dcd1b19ae362492c874b0e5a4f72389c89b0ecd0e86028846d27ae4fbc1d083830e261d043d292e8a6cb1b0c27a846d05624d929eed36b0ecd49ce32691f0a38b1f6c47751b9a542177247ec9071202226c8c8876708571c041c943d78d8613d423682b109b2134c1d786a10dca0a04073839d07ae4f948dc43d78d8613d423684d901ce134c350834b24e50e763bb87790f710ac61d786a109ea1b0c1ce86ef056207ac41f42b189ea1b0c23684d709ea1b0c350839d0dde0ebc14087a908da1ee43bb868505624f841eb42b180ea112416e82b109450f5e23687a90f720a0421583d7238a4f7c03891b8885711b424f842908210e7623686a109ea1b0c142839d09ae113c47e84f508da1b0c1ce84d7089e1ea4350842b0c661e2c9ee53fd81fe04c29fdc0d301a2409a9eac169063e0e2a93fc087017149f606f80d51ea10e760f587a9075e1a8423686c307390ebe2e885cf0e3e1c541d782850c8e113c93f43af8d8613d435086ef075e1c5423693d4875f173c2e9846d075e49f49fd53db88863b6a93ec3af24fa11b49eb828100a203ac211807d050211b426c87a90f721c8438680790f224f6a9fdc4a30892104293ec7150e36133c0739272875f0a0423684d709a64f643d483ad07a90d0e27a86a108da1b0c1a184d709a61ea40f5927d0e3e1c5493f86ef05024f641ea83af0f7149fe14293f70aad49f627a846d0d860d0c26b84d303d61ea4350839da4fa07ac3d48685073a0f5241fc0e724fe23ca318c7d3107e18c247ed3e10c8d1e2e2c887b887af1e2c3dc43438bea11b435084f50d860f5c3778615050a113c32385cf27c213641a187790f661e9434293f7012619643a08051082e11b49eb83650aaa4fc428688fd04221d242f983f927f61ca43b388f711e2232c3e485fd0c9a47729fdcbff0e921cb43b388f111324fe62b08528a7ef0d240b1838891fb1de423693d7077a1c3c286872325d22a6c1e68c2717722f345fe82f10e661d4447e465987060e2c1e6807101850d0e1de841709ea1b0c35083d70dde18549f6846d0bea113c142864727c213642e7805127ae0d94389834b06861ee43bb873d0d0a1c94974850d07aa02fc8d8837f27e630a42e487490ece23dc47888cb0bfa19644728bd105d62e9a9fad02b219a16ec86353f3a7e6323c39d8d90a7e71cb43978c70a7e34b9c2aa53ef81261a041a1834b00a24f5c1e380c300e20e2c3a092e8a7db1d3490f88c911b91c4e23693e109b2173c02893d707060e243a0807102c605a421487130e324fae39185548e274fac38987170d0a024c47983d103be0a6408c802ca7d7155438e868525d20f429f0c5cf08da1ea43dc87770e7a1a148e285ad0a860e841e951c58eee47129efc777071247161a1854287af13d4350846d27ae1b0c372828107ae01d403880e701d60e248e284d909460d0c3d483ef0f724f7c3bb93e108210f5e37286a109ea1b0c1eb93e58ef21ea43d29272a7c701e41c452738502014423693d70852108c03e81630aaa1c3c391871f27c24f8c93951bb913624521ebc28108da1a8427a86c3237646e438a83d6a3730f448dc82dca3771ee4140805109ea1a8423693d727ca0dfc03e859123754fa61038224a7cf0aec11b53e586861ee414084f50d4211b4361838b00f210a49ef859127b54f8e2a1868509b20ac49ec53e180a2173c2f685430d0a1c9410884d901264b9a9edc4290eee11b4252849f057a4f6426c93db0a854f7e3c5873d27bb104424f53db8b9e10429ecc0e705b94f5e01f803909450f5e23683d107ae1df49ea839d0d094f5638f85ad09b207942aa53d38f4245e42e053d18d8e094430953cf8fee200a9e6c6c70d094f2e174938aa793243c8c353c784d647329e2c7290f094f0e399930ca7471a4c9d153c18fc61fea9dfc07105c54ef623084888ad747342b548a18e8e1e7a2b5c8a10ad54eee34b8786a7731bfc32d857299d333d42708ce8a76f1d1c9ce53b58d8e1d64217860aa767116c32553b184461ce42ef53af8e661e129d6c36506b94eae3a488e6a7530bfc12a53a781ae029a9d2c223061d15d62878574a74710042f053a186de1da29cfd2250d094e768ee91d10f3d4e6e3ac8724a73311b49cbc6c726c94e563a085eaa727197c2b95391835a0e929c7c7590c254e360af8146846708cc2f6538b8b921d4447353898e6a1e129c3c89b0ed14e163ea87eca70701ec9c0c0770ad94dfe1788394a33f467c1ca537d90961c1a9bdc6150bd94de60b7856d00ea080a9bbc16d07114dd6038850a85870b0c34253738fee1f429b8c2330d5217ca9b7c73325f6474c7a7536d88e24d7a9b5c89b10b1161e238858d0b0d0c2e44a889b11ce14ac1858768a6d311141389285a50a13c29b3c09301954d562879354a6cb10bc2695363a6b216fa9b0c7530d8a1eaa9afc6af016212928b1d1630ae6194c32d935da3ba47443cd535b8e76239a9aac733260e458c2b9891326a94d6645988b10f9245548ee864d0f354d5e8aa857326ab196c3cd5353915615d29a8c615269f15743b2534da3a247729a5c21304694d2697d84e125474a8c4855347a3ba4d1692d8394a68710042948485110e22729a0c6c50ea6113422d860aa67f1b143a986130c1609e4325504fa0a6413c2578f58a67b09e4129533b8a4a3f2a99cc73325f5) (ReplayFast.packedGroup 6 0xa2c1c9544b8e262452a24c627288f177c45c8766a88b189c2ee48b9917223c2a21c16f288303c4101543fa2aa1e6aa1ec5fb229508ce3548232a8771ccc8ee54398a02142c07484dca86f0c341124113822604443925435883a1fce43687f2a867073406144a98cd219dc25144a1895219bc2505241850a4902a18c5fb04850e1e0b18277069a0e1a417c5fb04861084436882ea36b104420686a7236950be4008130a71f15b403b938f0c9150b601880db0f8d50ae06b8031008a03dc3eb54298ce21a0c252400180020282920c01d002e05c492046d988b2142c36f86d90d09509e22d86470be61924a12c69d0c8d202e3a085f289b721b440544d589aa136aa11c6c50f6150663e9883105ad4ffe2dd91428c43011c01a82070c42090c40c881b0f8e18a4113514580f64f8a852d0a522894efe24b850aa6db03b428452d380ee4efa944c131001e090293cc58d26d9497e36492d292fb19a433b84a480ff1b2c97887550f5e25f403f927101e2073c284844b24bd01fe4be807f204147a67e290ab81f24622810c1b9226d01fe4be807f05a248dc33b92f109ca13a459a8bd303724d7a784d1911323218c1f1497d80fe0b4416a82d3059648dc33c866925e24d844c8897d204207ec7848277050a09f485591e922724536366914ca3d3011c2dc913b20fe44dc103862124f22cf2310c0350c42185c944502185a20b2c82991af09ca13a413f8b3523d22f4a4bec99100fe4d84365897d20a6417c8d785b520ae116c324497d932201fc16882d505a648dc33c86690eaa1ebc97881fb1e12408489c84e509d213b44be8905229207047a15021859616e42db9131226e05c481093ff079a0e229ffd27914e9408618e838a9e130f7c87c85b925b9264603f82d105aa1d543d792f10d96140423f8f0913224ffc28480e901da3d6478a80812042028a9ffd05f08b2112c22b90610aa2415c2a9851727ee40f43b18c090b2e2fba784c07b00e614224c8c07f07be07ec97886cb0a020b4416a82d30eaa1ebc4c885090896115c2a993f725ba16dc87f4991a6c21b2c076899127fe02040438f09035a3d024c8c0ed01d201d423f86cb1dfe029c7c187e1092621cc7bb86491f0e110448280071322505e30b8404a7ff03b403a847f008602dc3f687eb0fbe029c7a084931e6a00dc3ea84410c923d1203fc7550f5e4bc4365807f0a02505c23f90d72832433c22b8509019a03a40768f651e3a020405090218fba1fa405b407f8eaa1ebc97893610d9601fca119021019a13bc171905300ee080c0e98f7d019e3cec0db9136a0434bc43aa87af26c201fca1193ff077a48dc358902109d21a3436988e10f9a0f929ffc6cb09ca44e4829859701de0b8c03b8281040643e40e481d3039e40447be8fef010e053c97450218d96508c16f936125e201fc91b867720424d7c9788bd2a04306e436582df053e414c27693ff05c60974140828304f609d481e9061203e40841038047284a05540df8f96a84b00d414f87d1120a207478a82270162185c69353ff81d6039c78a93ff1eb1508e9b092f100fe5086817941d8372435203fc07f2837435c854c5b9219501fe0fe81fb0d960b7c14f941d05c601ec12e828304f609d485485b9227641fc8518035008e0af4a0d8f3b018e009403f8431013e449c3f0941f88761f52854c29f03fa07ec89c90a909d213b40238905057a3d0aa0ec0eb01ce506c89c8f431f0a139427493ff81024ffc05c541b8b7216dc79d8f7d226e44c4040809f0fc21f7440287e90172165c25a91270a7e3fbc46f92e91f8a069c80854198aba16dc817927101e2073c284844b0aa5505e0798509282b01ec17154138d16504639a91dc8933123c24c868486c309a401a8045029e47321acc3610e320d62a07c157281b03dc098434381c60d0a08ac1150e491ff607484c5018d1f96109823880bb016c02c805d044a208c3fe87e528170484004809ea8130d3c1a28724a80f181432454058bce1042a01c4930819500607c8122a7ff4f3c05153ef8126031a9f2c8030fee048a9f0c0f702461fd49efc80111bd4f7640c881aa7af208c3fe5245810249129e7c7df0fd54f3609093cf02654d9621784f50c91491605c92450fd54ba607f817d0266201440852458fbe02828c4c083013e05f440687dc818b022c07180c48f3b45548c8879c9b131c8438a835e9a331dd437e866710b6245c3ce46fd8dfa1c0c64cd1f122de0e4a5c5c4770b4e162256ad2e727e215440a0918891fb09ec11c478ba44a4f3232cc27d046d0f5e1748367061d0ebe0a6927f01fe1fb44028132869700fc9224343811602ca158c39d09ea1b0c35083d70dde0a1423682b109a613641a193d726ca0d2c25280e3236205b460d8bf90ac244f489785b920a90e8628b855486971b0c27a846d0562136435083af0d0a134c1eb86ef050a113c9b28647074219641a587a507a1196636184f50d4211b415884d309b20f5c3778285075e1a1404993f700a24f5c9f8829311fa19643c548fd8d8613d4350846d0562134c26c83d70dde0a1422783af0d0a4d9432383a1051218541a193d711fa0f441ea837f017e46c247ec3bd06ca1ecc5c583cd163a2c7c56a872911fa1e125c5c365193234646da8b8b19aa346e463925b2565326668d87290f0a241c480889b23221d9c380874b0726))) (q (q (ReplayFast.packedGroup 6 0xa143234317825a0c5c1918724a9631b1c306408f82a65002046c08d011e1a12a02c455280909ce13994b0aa6f12bc05c47d780661f5aa9ac1df264d130626084cb0d0954ce22b850aaa631b243d8552f879a094aa96c72923b91e761e0828b0f394bc62d592f089a30fcc20944cd899a1344342552b81f20c3409040a3854a028aa94c07100f214243508502a80f01dc03c9406a7c3081c0239318a52f043c94b422984be081c114481782964f82080c0ff0202205c2bc519981e64662a01c4512805549e04380b6aa4b374c2dd8dd4aa4702448ff552181a20ebaa48ce3d0b7638ea56ec04d009e3622565c50f29212ade55b8add077e2b2a55bc3c107862adaa8fc5bb1d4954763668e56aa3737fc0ab8e58aa33187c6be551780ce018c2b6551582965032a89c7150e42074c0e68362aa231f840fd87d4a9bb115c2b64d4f915e22a263dc5d118f653742008d4f2a03185c6a44c7b8c4e18646a384011b0931de2e785d118ee31ec30f8c78a9fb53f4762843d1db54aaea8092ab1ce9543e37286409c1b056c0a98e0caa1b0d3412b550b81c6542604580c2aa0f035ca82c083013d23f62e785d511f9540e0b5856c991303840698df299073224641550184d6099473254ff806e00d473554fd888a110475e5287840e4a1aa7dd4fb0fa1502e3fb940aa9f71fdc09354f98936104aa7bc033006e381aa7ac0e705c553ce19089b6a9e33b6c2dd8ee6a9df022c06354ed8d9a506273cce791d2a09847434e7984de099473c4e5da9da396472e85b51cad53b6a768ed50b6e3b62a76c5bb0b723b92a75ce0d0b76382aa74c17129cf11342b654e5900e04ca990c6e72641538e03980710715538603c807b0715537e76b86cd1d2553762e785d11b1a36066c086171b0d34c66998d310c3234ba644c6171911536e2e785d1050a191c03c838a936f173c2ea89b6a9b33aa43b18ee2a9af464442054d5898a10c2a69c5db1ca553460a681329c4301240228e20a99f058ca66c7150e3e17442e985570aaa130c2184ee99df23ba43b18eb0a997116c32354c9817e1362a63ce5b298b3b5c2dd8ee2a987173c2ea827f04714c0634984012601530676385251dd152fe72985251cb1031626480c4a97b173c2e98410a9773ba476f85bb1cc152e62498451081d52de73a8e13061a3ab29dfc45101da1254285528f9d5a0f7c74a523f9cd2176c75051cf9cb63aa41ef8e929bfb03b49df4a4581da140a4e0c7150e4217442ea807702e209541af49b784fa08e2491c7390bb60c3a48fce4f1c920c346ff48759cc23ac41ef8e9890d309d412a46098b9e174403c80770c8917963d9923a831b116437380f30a1106260c681890059151e36485b1229d0d5635a874723e108ce3a08232864f113c4914053808a014c7a54111a39252c402ac6a90bd5014e08880491ef214fc7bf8547064e3d240298f7707de153c3a085e506aa3e1a029c3271e92151c0248f790a7e3dfc2a58f850222011c7af8525123e014c4db804d0b6e16d47ac8f7d02c203c403e91b304e63dcc1868f5c80a714947c28007000a014c02a83090e7e04943fd8875080611fc2db85b51f063d647be859301e2140c0d08868864f151c0248f790a7e3dfc08880471ebe057c19383230e823d747b9854f1eee18247c3892384f248fa304c7630bb629122a7c3ef0821151e0248f790a7e3dfc2a58f85089616d47be43558222011c7af83871ee61d8c51189c10a4a0c347bb8f5d0bd21042088c0491ef214fc2a78f5902c23dfc0238f5f00923de40268dfd1bf60d5408886050c123e1c0898147084e073c7ba91cf26ee3dcc1ec87631eca248c947411180923de46fe8dfb296e04442a354b782c2011c7af80491ef237f46fd81470a8e073c10b8f7504ae473e13a82771eca0f647b94355808e3d7c0248f791bfa37ec1aa85468a9f473c7bf45478a8e153c39254b59eca0f7c7b954b384ee095a8e7c0491ef216dc2a58f8482bf057c8e754b1841e08d2a57c613267a182aa56c5f304fe17aaa55c4e909ca2f4aa54c6a7081217caa22c72b28891b8637086dd0d09529e026804b03ed482e9058199294e0e92905c7232415529e3418299053619429c3c3c3116e0dbc9c38914a94b0f248a7545d88025172a51c74f23e1528623684f5272d50fea1f88eea93f11c42c0549d8f665192a4dc7ef102552662b0925ca92f23bc3b446f587b61da2379c6f50cd21bcaa4ad1dd23a64862a49c6c90b6248b2a48c8a32431523e8c692c0a91b4774a45d3250ec918861358620a91316843d8548791b61b3a81fd027207e0f648195485a64a1da2a41c909115e1b3a905c58908fa482aa40c5170aa151fe21787590aa151f691481990d060e9299dc6270ec946de2e891b6a247448c99d9142a8f7245444d8764a8f3498448d91f0a8ef11c48fe54478d2a0dd41119446a8eb16b40a28552a8e703cc16e5471a3e219741c94523908a226c47383110a461da2a37c76711b7226c46d546d85a20a9aa35c375257548163479204872319841c888e4a8d3121426f86eaa8cf18cc35f86eaa8cb1b0491b54638ec614a2a30d1bb23e14df61eb82e926f9517e95288a8a8bb177424288891185516e13f823ca8b30ba43ed545787f21212a2ad2191156242c3c3545386de0efc95992a7a54e0f82a28c7790eae513e17b8724a89b) (ReplayFast.packedGroup 6 0x292a29c2d128a5595605780ab0185594e43283e0aca308fc306448189021b4ab27c80b2c9e17b21f9c3f32c9f1154206564d88da1292b25c62724095926014819a822b04540cd45498d421522b23c7592075591603b807105b9590e34d8666ab03043cac052358d6e48d2646c07300e20e2261ecc3d191a0d9c66f4c3d86de30f2b20c6271b6912761d286790d061ec438b85888923124424e8684ac7f143cb1f54498d125122b1fc4610af158f63348677093d58ee1f88412ac730a041c4563788a61042b1ac22f0059515ea2b85eaac675824b0a840cac630fc4206562f8c2a08742f6562d90862192b0ed61d1689586eb0d8c8f06ce3382b15c16b025958a6028842d0059589e17e91e70ab209dc12a56258cee1622b11c4df09414cbe33c867d0d064cbab10c28305c958761688c24a05358741ec83db20513aae7558ea70fb5587e30f8da89f6343ec7d8852521c9587685883dd2069586e1ba836f187d58662878578a95b554c2f5844f2959180e13986030bd9585e32485eca95b52b432485eaac2b582403d8455046a17b2b09c68f0555584690288db2bad583e3b9850f11c930f61ba8c3cac1b236c3b2560b8306581ab04c5f3295a08d2b03c2fd078e0e92a51c3c32945581635186f0ac070f041df8cbeac0302fc26a55ff8e9e45548c891f10cba4962afed2cd120246448aa87310d224d1c1cb87010cba47c2afdc7470e9e32f2906c6910e62177a17dc72305f648342c455f98e8e1ca4432886324e71f248aa927323b9147e28e81890b06161428f847d0059147628e847b0b01575e3a595d6abef189ca25d44b06a957d6142864aabe7088caed94d728d557c611195ef851651b2af6d1dd120246441e0874f24b219749a655d392021974ae955eb8b2a1eaaa37d46f0da157a634a87390c4e145445c93b0abcf46ec1aa55e5907624329a6d34d23e1576e175944caa33189ca8c451586d61d2c3b341018a2a04029c7c45b271d1e2e2e8878a95ab16b456a55958d16576aaaec1532ab954e621a9538862f05a418b53878e8e4e1aa2ac59728a920be21d882ea88f1ce4a235365889e4d928f0c74f23c155b63459594a85703fcab64663829a50aa1c8c6630721509e14294268dfb195c37e53118a1e4c42994c7372651577e17895deabbb1b14aee54a38d6a528aa95c1552a5554de06a95368147036405155e382a204caaf0c153024549160679244a8630994a18543784d250da98fc749263d0fb62e583ec841b173410647d98b9a1f62ae4c7532b91571607595c4aaaf09fcaab55bb899256ea302c44f0c0956c613f95b0a7d3097c9f454458d1251124e0c1651381519e34e9466a7a31d6c9e853e784f64f9a9fdc0d527f549f6070927ca6171d3498545ff8e9a17fa46fc14b11bd23763a688dc91ab1d5446a48bf8d8222fa471c75711c54fbe07393ee80a7010c029454f8892153aa77c0e329dd151e1e68546a8f3114ca5e54238ea6508a9b8c74126e14bd610792f4a39711248e5504d807a41328f0c3c528f24782aefc28b078a0e4aaeec753295d56a617d95a8abb74d34a5155d990ba22ac2bc55d786de1d9aa35c72f28d5575610081ff00f9574e8c88392aba311c42c68584ab9f554c30545778b3a15daae6d26d0731326632686551931572e3ad8612ab9316bca115277850249daae3c40f004a02caae2c27b05760b92ae1c4590dce0a0c3255577881a55dc20855c1875a0b72aabc4552aad56fe0ec9326ab7b1d6430855bb83ce0322adcc04502a21f529cac235272a08daadbc207044d4bbe07380c727de4bbaadac5ad0aa518163028430ab6719bc26c55b18bce08e2439c15d0fa9100e35186ee800f00dc43987d5000e100aad7c0e7264d56b633c868309b9086610c829ca33303a406340998506466204bc099012e1a12ad5c0f10a1556a617c802cab4f00ac11b540387de500aad2c4c92b4703a428155a18d8611b43508684ab3f1a5c230848483171d5495441878316061c8ff559d8d424b54acdc0e711e5566622f8484ab2f15843b486ff0a515656168930d23ef47dc3695593889610c2aacd27f01fe5562ac8c6c90d8a2faaac7c91b0f41563695285e0ab17145c2d0858086971a8414186e70696127aac4c6bf0c15561e2d487aeab0b05f440687f4a7cb03dc9f255838392075c2c2558182c60d240a3557f881a554c1f884d2aafb1f7caa641178d3a17b208ac117022955ee04080cf014155e603d856caaef1a9c2f65575856a1a12a06c3eb281955ce1038240aae300dc21e91cc875f021c068814d075e165c974556f889a01f2a9bc0872a6d55b601880df029a0114aadd55b0f8d03160f380c4aad71084436805ea7bf4f7c3e3556988fe0282ab3c6cb0a01559604180db2536553aa17c121285e1fd2ab1c6df0c9555860b7856caabf116c2b6555d810201643ef87f701420ff4091555b900204ca26dc4db083d55668bf8130aaaf179c323555588aa104202ac23500aa08e2aa9c3ef08921032aa8c4950a05553e06d84830141553604180a0aa971d542d59530a81b10dc20e53e582964f94a0655498cde1372aa3c1cb0405551604080cf0171550e0b88388aa830fac20e494d8eae1eba4a5c94d129601f2a0fc049283d54fe00a801b00f954f6009801900f9502e3ef940aaa7701c403a856caa7301241f593368647)) (q (ReplayFast.packedGroup 6 0x34f631385610f7e0edc2c88bd906ea0ee469e51e588ba597a69ec627150e2cb42a382d10516588c5cd88a92d8130b661683b1178d34a686696b7216530b62b083b70b22189c6168cc186ea2f62616c5611859311e0b78202985b16441db862707720b7c59682d1219a2f6c8694bd9985a5384b5b95f5227d2dfe3df83b70b220e0c5ec8561188e2dfc6608c350c4e0dd46164b7f8b22514c69483b916fd34a61b786271859311e2b083830e5a143c5998c4706ea30b43138bb2988f1cb41c185610a1e2ccc5ca4c2d988e43ea599c36f1d4e2cca5ecc7bf076e2f641d883b9188a325468295e916c52f663df83b70706164439683b107725aec3aa8bd9185a325ca248b54994b1e343df4bd98a1e1dcc2b0872d06de4e8475390fb11e223bc90785cd2d822f643138c47a2062f6eaaf845b2cc52f666238aad2926316a442c8ef0b9b1d2ca2c43918f7e22141c885cd1a7a15845728bd91a861cf4352839b194a151c69496c1114e2f6c518439b8ac2143c39683bf05e20dbc5998a310cc221642e5839a97b31584572850f0e5a171c5998ca5079a151c69496c1114e226c5ec8bdb86ea0edc6294bd9a63e57246a34b338eea0bc43a591c5274117364428bd70ac21efc5ec873d0d4a2ccc3ab83b70b9a23c45ed91e48b9b143c2b0872d241e2264421852907f217cc10e96c128d617328f2c72d0eda0d941ba91e515492f6e30a861f0bd6554c5ed95dd8d8a182a599c7bf07722cca997c68f2bdd2cce5d5945316652f663df872d076e0ee45ec8b9916664a2e1ba94488b9b31442a38aa487230e442e64eab88a610522e6c885180e15845b285cd11472a642a38bec8f172ac42a38c5e8b9b2edc2b0872d077e0bc43a5836f1d56172e0bb81790a1e1cb41df82f10e964e8447888ef1132583c42696810a56172c2e6833f0682011c3e1814b25150e46b638885072213a43df82df16720b4431a8a930a8e14043c890c68c6b514c5d843918e5a158427488a30b2e1654b2c87bf0ef20e44a29960d2b2218d43ab8621229e173c39e86a5079a58d44968a97151e10bc9e8861306a20d5c39285530a3654eca99932f0f1518d6ac88bb3175a2ed43aa873d0d4a4ed421786352bba184c01592f5081a17ca1c8c56109d2228c2cb850f0f7e29d459a8547165e0dbc1c883b716595836359861f0e925832b65c73d2d871a942f9566b8b5e1ec2b2cc5610e5a59ac31396c3254a1bfc47b8764ac9f226c9d04621952a151c5f443918c420e42755c50f2cb12216b278bbf2c9e22145e54b6589c2165c4514885ac9e2f1427485612c9e228c2cb88851516151c5e04885ad8e593c2b0850f2d862d9444282d10f7e0b7c3c883b707065aec85948a391463d3a442c7bf0d4a1cf4230850f09d21a342b0872d16aa1d2c1b788850f220edc47783831d562d1a5b2c4e90ac21efc5b28c9705a21e441db836f070642cc87d90f30c865372b27c3b10f7d58d601f803d0be5515eb1a964e910b1cb4518876d110a515ab64c3cb2a955b0e39696c2ad8f0ee43df56c5879a479ab61c40125fe59aa8c6d18d1e9d5b062cb92c8ad7f0f34ae456bd8c2a4ed2a2bc61528ad28c6396889511361db43b486150dfe28c42f553a18e964e82994c50f26515aee1ba836f185947961e687572b92479c0a285af295a4792b5cc3cd028a16bc0fa56b7a9c24c8ab5ac18516513aae1748eaaa8c745dc2009462a75717249d5569fad3e14a2949c75d2525065644a87330ede171c8bb840111ce1d7c29441918e2a0bf41e39607032a4b3c0c891fead67058c92556b1aaa617aa17dc2fb0cf61c9217dc2f905f55abe08d81c2ad5b1b1c30556abab521c92381c6610e060e4ab54c4770b095a9e3e087dcad4b0f5c1f0821d05960b22b51d67121655a8622287d4ad3f18541fc85eaad3b0554295569ba4b64c32b4cc2d7107a201a9c5c2f127155a5e1b383108a431d942909444ad2b013c0288612ad275a244c6482b848220ac403569186ea0dbc61d568d8e965a32b47c0dd28315a361748522ace359c485d538ba716306ab45c20f06bd52063aa9480ad131aa42f7448b806e00c4245568787b20f7c82056858d4e17aab41c0f902415a0601980370a5d59fe30a9678acfb187c3a48766acf71a9c2f7567997824ed45e45677877a552ab3ac3bd28454ae6014802b257159ce2719598a5fb4bf42f0567187b640aa9bfc3bf26fd100e35f840282e70dfc095813d02e5582628b8724881300ac204960886030c0401656238d1e4a9441c88af288a0aac36b83f9013a588ab37c28b054e4b2ca35560dac1a4812308c75b0c2159b62bc8665072d4df6396937cacbb1adcb2e566b88025112b34c4110941599e1de83e0accb01e4b31c0770c9559861fc965f89be127aa24c68f0446189ca2485df0e024ad2b2ec4e30d9d5736ae6963ea54f4a9caed565b85124962b2cd6592c7d0e4642c839124b14df62e487492c1d4abe36287530c1918861df92af07c20b54175872d2cb50e461df92af07c20b54b2e874b05d61dd4396866107221c1c9be884f11e2212c310565d85d61cb41df92af26fe0f8442c82d52cb72114428889b28d61886188811f0c4159663ba88a7115a239c930866107354abe3a582eb06ea1dd443388650a4645b433092588a471cb429146218e96575c31092aeacaf114c20640a58106) (q (ReplayFast.packedGroup 6 0xedcb9695df24c2246c9348c592c9e1664633572d876e593c1dc8b4c98b31d2c1e282f10e0e1434b2783b72bbe498448d92690b2a0a7c62c84770b01316662c972d1699459e2cd9166ac9f1cb41e2874b05e21584b2786fcae5f10bc2ad572d85161af48f0572b8b3613942de4ea785e20f1475357298cde19dc37657278d7a2fc2b92c6bf0c1d5c8e5479721a76a2a5ab68d6d118210a5614a82dca8af1a743a094568a43226c39685c70a41239e64c934c8a431484473539b8ba24e6ab8fd1d125995c4e00d9712ae3b1a8c376571ba3420e4ab71c6bf2dc5594636287532ca15c66422830eae2f04ec2b657158cd225f425384510a115c4e031812cae23483c28785790cbe583ab87c42907ed180e3848602ad631a7431996b0ae1b15b42ab539b8a2e4e6ab85c709117d5c2614591e0ad635ac4307570782ca557ab7cc5170b3e5be48b957058eb2168c28b855b0aa2182cb81c13b2abd5b8e34e96e2ae03116428155958d6a5652b7fc1852df152062d094808a431cb43138520adfb0a2c9e1925b07255bee3ba828b2c87117cb2153138e5a4c4ab7cc759085e51fc94b855aadef09e412c520b8332168c90556f58c3e17f2b76c1450eba1c3c38896ecade71d1c46951b78ee61e6c48a91b712255bc62e886411df14ac695892e2ad5b1d6cb5656ef85d60c4aa6bc2eb0516088c1cc94d70625238e3d988e2addb5b6c8f356eb91ce229c2b951a98a5646a42b956e9a32222eab73d4890cee562ab72d59b09ad5b8e31986ecadc345d40d09172a93f1634a4f56df8d3a17aab6ec6a3059151c68aa919128e14d469da935128fd180635c8600adb71554a74855a845f1d041178328ac2f1d5cace5615846a5854b0b56d98eba145c0a285a30aa95b5e069952686030bfc180563b830a5a42268d63b09a2162242bc3c110ad5b56ac5867718215b4e39e85ecada319dcb2c56cf8eaa16842f256cd8eaa1c92b63c79d1065161623b8584ad771a7c3d987948b0b169c2c256918b464602b3ad25b119957be34d95eeaccf00fc01d8fb0a8af58d4a2b566386321c92381d16d0e060e12b2fc7bf0f5516062c081ad0b1156763d7959d0f61596628b85a10b11588e0c79172ac23168c28b877b0aaa076c17d91fcabeb163c8ba55ef8d7a117c68c55ed86ea4a9aaf4c5a52a61573e8c895daa9131d54a44559d8d821efaac3c341025e1552a47c42f0eb21b1ca57530fa61e1e7aa2cc6bf28b1481e9038f4ea8d318cc9da422f846208bc12a54598c66573c2f554498d26100423086c10d3e17942ca8f4f11524a9444391770c2a51a2a17c8ab1e9d50567e491410a4a44829c9d0e10f2243728f7c59d259146de473920f272542ee36184f50ddd1c1e3b887069d4f3264af64d3d8d1e47ba330c75b2075148e1e087470ee20dd417586610a461bf642c86fc8e0f198438388e724c21bf648a94708cc3198437e4d298d324d32688c45529793426387855a9a0f41748828cf387be4352667c1c329de07ba662c27505b9326eace92b6992b105caee4c9188e21634ac54c738b522b12625c075282931263ab83cd2b0d30b62d787ae9823168491b4bd9879a1d5c3d64b818eae0f34954449d8b520f2c0cc849c96c71d542d7922c96bf16a45acc1852ba12d5635084f52c992cce27a846d09452b161e6914e94630f342d7914e910b0dbc1df88852741228e0f687a903dd221647d87cd07c518d607b814b285d18862d8953087374dfc9b593a087231efc1c886ab0b220edc31086350e7a0ee41d8839b110a301c1ba85611462229cb6088a2910b15843968c730a1e2ac43c583cd0b2e5b044539231112a28c44588529258216fc1fc84df07b60f7c2f984a12b8a42ea1cdc72d07065a442b0839b110a34246628b8127424dac95948858ac21cb43b9850f1d4e22145db439b98e630ec1cd8c4a8c6b0edc31a83b907622e846038bcb167e228c60896c10446229c422946a8c6b0edc2c885610c6a0ec45aa83b9158a36546628b81077e57ca562c5612d220e0c396850f16662f645628ccf16b218642d795f32cea334a5aac72d1a22326c68485c70ee6143c44246358ac25a443968c73187631e49d08bd911e2185430c920f19025b049da8c5e8c431efc35583b70b221cb4310873d07720ec431a856116aa2d7c34782d105162d8c1ba82eb2cde08742f686150eda23dc47888fb107245b442187cd2c260e6418883e7013a05d408d81f903852d8e2b08b5f0e5a58345cf8cc116c60f342a395c918b92d8e3bc8933155e2a9c362846d236e16ac2178911012613725afcb3919822cd42a38a7496ab158431a8b5506ea2d7c16882df1a512d7e5b18cc116be151c53d4b55988a3304621854715452d1e07b942e8c6b0e0c5a38b55185a18d459c4c2d86ea15841cd90fb165e1a3c168966f21660874321955f0bd92d561ba85610e5a2d5464a8b6305d24e84168960d11e223ec68388430f9a0c3c1f0821d15a20ef42f694230c2a16c4b0886b719e52d561ba85610e5a1dcc2878cc11d4e28c4433888516aa324416896672a95221644293a0968f2d1c6168c3528a62d3a616c39b17292d1e2b083830e5a2d1cb5d8c4505a258346608c49216643ec621864316ff557c9da462196fe30b46018621198313942cb948f2d8130b63df8b7f185a15841db85910c4e34f466083b7173d) (ReplayFast.packedGroup 6 0x4c1c48987a111660d5c34886d307ba1702bdcc73f184d5ede30a8617276a36d2bdac69124262fbabd9c6b50f415e963df92f0982b305454d54af8a1e52529a8c5a1293d3416b9a9176982b30546144c978c2e5cda60ac3570e7e1c9c38487bf182a341464b8d6d1b1a36ec2cb8ea78a1e1a44a4a4c138a1e304a682c5b122c9325e2d7807e982b1efc6108c090b5201fa609c5972929303e60787b086af0d5c3a08c1297ef1d3c75343578e820d5c5fb4c0f830a58921abcc15275e1c9c1ab8747182a1584483889b0ed224048aa8c0f0e821c3c64b85950b362a542348be8992f1d1c9b183db0f3d2bc6393870f26a12b06309860b295e093c32547ff889e09fc32543578ffe0d5cbd987410b4216bc58348ed8d1650ea3ffc741152a303cbd986c50e822b143ff834117651ffe1ab83a9182a303cbd986c50e82325c6824469a76a593cb8196f886af30549d78c0f2f6611a4a1183a90d8a1d043878709120248c4b6087ff15822bc421796f906ae184a3ffc90711365ecc60784690d8a1d0456297a488d3158460a83090e4e1654a4c87ff120248c423447ffa75e3052234c50f260e23b42ba8f4f0ae622cc48384690b7a2254294852b087a03e40a987ff080959d6b1f91d326714f0eb3a93c2af671d0460b46018092011c30057b18b2a527abd7c033006e14c2bd6c4290ab5339e2d4922c992f2b4c6398b5f192e339cb989325267134163a083a91a095eae0fe81210fea1fec40691cd000605f2962d2c50fe95e8e1b795f907c52b0656983411581303e60a87412f46303c60b87490d725ea41d48bc6af530f048f891d1275d5e9eb9883c324e55e8e3a0873f0e125e8cbd3959d079a2a52bd3c5af15295e8e3a097a3120e226cbd2d73117655e8e393878518295e863a4868b0c3e5232bcfd64524c930563a0873f1829546635e859d0f35361635b8bf29aff35fc6c686191b093606a8c8d80af3b187c30b8dac9a2b34346808d15265233b2bcdcf4f28be4e8a9b1c7330ac21d1c9b157998d92134a08ac6970dfe1bdc97b9274812f025c08a5797895e3fbabcac3750e5e1d9abc9c2d10b950046234846b00215e460c28b8aac2f0f34b0b494d879a2532bc7c7c925995e363a3879aaf17168ca4f55878e960dbc483890110a2226c91893a1243215743829586af1316649aa48e585d21cec47257878b32481abc2c18522e55e0e22b84d4af0311c4b2c577f842a094abbec42f29594a1e12f9286aef720144149288aef3020405b577788a600fc02580e724ed5dd68678fa90a4a4302bb9d04b20ae14947cb562f8e5e211444d83d72c5e1452bb8cc4f18e15dbe1ee90e0824b055c07c8124aedb1a84b46c7b90dd93abe2878528989f313cbb183b117a1313e3dc832b07060dbcbb18c2b0ede3abcbb6968d189d5db61b78eaf0ede5db4b46d68d120e4ebabb6c3ad0e5a2d4c986976b920e226cb98576988da13d424f40118022204c0bd5719a2e2088cb8c8906a47b13d4361923caecf483495092ccaecb4a6ca83576396ee0d0460057618c2a1452b4dd69b25655d7e8f582730c195d7639493a111e25d6e8b687c924b219548ee56f18b9e5bc2204c6a7081115263bd8548a7371dec9cd53a38e6e4e8a300c74d0c0130b63aa8c2c96671a8459941918cfa06428bbc73722ed4ec634a93b0a63b116c98e5759808e4c12185c72f06154f8601a93e0aeaf185430c860b1b715d56039864aa56b1a549d8822325695d4e35086ec91731a5430c93b111724c7aba8c1530fad5d3e3499598ae9b115c28155dd8ea65772ba5c4f509a55d261de88beab17085412d4c798c3e186463c43f5ab1645d41fa569fad3e4b32b1ac6a52c695d1e3139738ab331004acc57459212221cacc57438f9e0e4aba0c619262622e48cd51e18d8e4782b4fc6192d3d56662709598ae7f22bcb9c48db8d12189c99d88db2e714d16359861f26895cf645985bcae77521c45357398d6e139436757378d661b3a921c561120e242c44d87cb2336490c2de5711810e4ba2b4fd3252335521e352873d0ac21cb444a889b24694f361fc861526054d16a43919a8fff21843ff8120a46b5a7c8cd48858296213607b93cc8b971a3491a439ba68a1e121a0c5cb05e21d2c1df836f2e6223bc426834111e245b42b0872d110a0e6c1c9814d051e4ba22e5d73111e215841b7872d0e960bc42e59710ae5f3014b7cc7592e5d47868f096f8ae6b4a848ee573387de103a8afc72d22bd5cc62b0872d27415cb62cd8af8991b32348d257058d86135a8b0d16127695b4e274868d0da54d669ac85bca4e723c493988eea73f1b0c9cf56b18d7a2f9ab27c5ad28fd14563978514a6771cac99d564791361bf2692c4e509d23492aefc59b23394dce35f96b0a3c310bcb824d59888e1f5262cc36f06812dde5bb964f17fe1d2c62c4125a6e6049262cc7291d4d2de62cc927496ef2ddc397964f076e2e725bbc3c505e21d2c37e889b10a2211462c836b0a2a0c441878341067e09941038b771ab2237c404882d1046090c98f822696ef0f14178874b0dfa214462c836b067e08fc44d8515108a0c3c10e86152c9e1a7cb6991e107722ddc98f964716f14786145822323c21ae4b238d7c9ab31d2c1e282f10e0e143437e889b2c9e0a2caef91e124c21ad435c86bd123636146ac9269274216542ae947e98b3))))) (q (q (q (ReplayFast.packedGroup 6 0x11a466148938c32224c46e4883910612f4387859b15225e445f24883897a16645fa452da7da487c20b89150aa2226c9a744bd89a212f4296835719d60ea45e146f5855a0364153457b8c5a09a4906452d89a212f41ab86910e8e1c9c296879f2876241c44d86f48a5b0d5c25e869112261f24a1d44bd89a21c9c9c391670e7e2eec60e84d10e8e36ec98783c11142245444d8913241e225448b888d270e220c1ab85c70e7e0c2439387110e1205142b091bb0eca1da430a862b0c5a0d941bc93b506be5c9c0278251133e26749c58bf10c16105c21687c31816143cb07846505e60bd425c857b097a03540bc852c8f8711c48c991fc8a5b1f0c01980370a591f0e8e687d10ff64e743e14c1da32e1cfc60e539d87f60484296519789a24c3c1e088a1122a226c9c3874706ae1c9c30c9196a6af226c8cb530f8e7e0ea45e74d1599f22ddc6594cd796ee335a680d23126ad141eb6085072a31220e1d4939d09a21d0439f888328c634042b08d149a03518c44184d1273a1d1c1ab873f07821e7c48a889b261e34046a586192335340626894631b761c3c2348d00a61f1d1c9878c0aa8c74e749c3488391064e7439f8bff0e1e36ecbc884d11a03158426887270e8e0f043cf891511361da41bc8357233618b430c862b0c2a46ec48c87cb273a1cfc18485bd0b7e07f45f08915112a245c44392a50d265664a318d68910713449ce8dbb06ae1cfc3878ced1a021a4c2b0979119f2220cacc539d86ae4b349ce960106ae13446758dbb0e8e1c3c48091550f365e44adf560189a236ec3a387112c0224048aa879f077a51f2b00d2cd06ad4e761d4835709a233ac34887470e4e4e749aa8bc499d71d1c675539d8e8e4e741e08bc2a70f1cfc5ff51678ac24e1a441c88322cd57ee21484d2ab7f1af45e04ceba59a24048aa8ceaa3771d1cb7991bb2675518ebd795bf0fa24a143fb840128c614c42888120ab7f4ed450953c38f7248f29c5c6bf1845484e90986bf0d8e35ba909cc190d8635a26ddcd9d06ae5c7c6dd889b09a21d1c393879f15221bd63a385610dea4d8a6ddc357120e4b326cec73f153935b60c4858699d70f043cf48b7878622da268ca9b2f720d5c26892cd120246448aa8ceb1b1a35b2234c5ad08d136361e0842a9adb0ea45e64ceb89a21c3c2cd859918125e445f745a5a3a21e82268c5a509a20ecc5c848c78d2250ea268d7b90b4a36441ab8691287613442d288c71aa636441ab97b90d221cfc386870b1212240441c923119d60fe46b68da32d8235d4ad08b330512027415582cb0f724ada6b6cd6d19d60fe4480923109a216944638d531b1a5ad46d14d8d82ea1a846c896c12c3235d422e84f5166606ac24f4d6d8b4a231c6a98d1f8e1e161a675c5a50e4e3644bdc8909254a0d5c34885dd0c2a24048c89231118e354c268873f0f722ca491e8d752d82368c23891fd0332168c0ba8d2125664f0c67083bd2dd9231ebdc85a51b220d5c34887270e1e231c66f89091b46221cacc8d752f222ca2673c3c3243e2f2266dd6f9085e4e5c9e88143244910ae3d0879f0cba10aa2d2cbfd19b6134436085a519ce31cc54d4ce794622c322d2ccdb181216943878bef2f222a6a2d2c3572f72336c2d28c09259a24048c88909110e134436086910e1a56645ef8bb92cb615222d2ccdb0e1e33ac2d28cf71a165e4456c45a599b61c242d28d5f29262c322d2c18f0e1213443608ce70e1e169423b8af68b4b16242d28af699d7347c66d83572f721a449668909110e56641d48d0b15b22d7c6754d1f99b6134436087091af633fc6738b0299b7336c1ab97b90d221c9c6098bfc99b72fbcbdc84d106ae1d043938cdb1606337c57385ab1829337e9668907112a2424443850f08024dbcacf85b50a51336e5fe97b906ae2fbc96689070a8e16c4393870f0a1e336c234876f27162ee266dc70917de524c5e64c1589ea11b436192d509a659542a78b328a5f143c200852e89a313445fe4b23af1e2362268cd9d19b61654387949f1a3e13446b697851645134666f83570d2250ec48492a5182a1e5c39f87b519b6347c2ca87411b1a34ac2808af7080213a488e818509a136361ab870f08ee16240c28ae71b1a45dc6c3c6171639347e60a859b19b5337e66d83570e7e36ec3448d871b42165460a870f0b362c9c6b98b8b1b1a5edc0cc8db51a3e484c48b921f077a0f14b768cdea4271ad43878709119622bc46e86cf082e137c2ad84d52c0256fa66dc73f184e0d5c66d86892876305466d86b5120245543cd874f0f4236741de8c150e222a6c2d1947d2dda0f0464e4d9d9b0e302266dc3570e7e36ec3488d871b3a3054388870f0e1250ec4809155242635b435e919d0f360ef43a78cdb1646479c0a285a32db5484e60a873f1b760d5c348943b120245549288c191b0e36746c6c6c708ee1d0438787090b3e4784217939728fe4f4422b8ac09b0f30541ab87410e1e1c24bdc86911b0e3634bc492130e9e1d346b68cdb18321b1c9da842f27a22b0422d964f1645361e60a85992f720d5c6c392cd2f6a24226c3cc152f720d5c34887410e1e1c2496692131202356c8aa88d324a257ec6c386c7276a10bc9e88ac108b6593c58157b5982a5ee41ab88af2f765ed426f97b9182a0d5c96689012462456422e93550e9a2a6c60d85ad272d5eee60a97b90d6a) (ReplayFast.packedGroup 6 0xd9421685df0e7e1ee4298874907460c24386857f28aa181c19385a31819181e66c8ccb0d7e15222efc73f0f721a8408287410d06177c24f914b09be570c67985c28bbf1a0c33c873f0f7214c43508155020a070425184df0b7a170c2ca85df27de1b9c0298f451f0e55ec06b929a8bbf1cfc3dc836506ae1a441d183092eda15fca2a83270b1a332a193c7410e221c3c384814506be0c9c2ad457f82aa32d41ef8145168e3f72298c6a109ea11b459981c1093d14463dc86f0896330748bb442d86ae1a4408283a309a21c9c68288831a9a54b43a482a3a6ae241a0cac105074613441ab873f0e4e0a8c21681952bae3372216c2a306ae109c348810507461344393870f0ac250ec48489072f4222bc44d973926761d2c66c846919690a8e1d182a31849065647887c903290a8e0a284d10ac20d5c2138691020a0e8c18487270e1210b4484890712024a94457889b232251142ef876505461db401b83ff0e020d948e183bd04d22f444d283790726197446786d1103a0b543e8442d86ae231c213c73f074630aa151c7270e221c242b08145078e4eb43b64195918e36f2082c4d106ae189c1d18105084e10b46a886191b66363c30a93b5171635c2082c72706120d5c26883a3084e1444216857f11063004348876f0c5a18ac30a85c70a1e100499c96751212241c48092a5110e225491893a3032a567c9de852f0a525a047a7810501b6020c0ab853102421fec9da87e31432027c25882a32c8515fe31686190c560c246a68a5d14b6362c298c4010a1e1a4499c96751212241c9528887112a0654acf93bd0a5e14a408280db02ae4bb2288c42d06ae109c34884d10c320e8c38785111a9a366c6c5943b1212221cacc8d6b08ee167c2c045118a220e8c60045118e821c2435f86150c16153c216888306ae109c34884d106121c9c20085612876241c44a889b2b2e330c39f87b8885b10b41ab842709a2186431386150746144460c8d8f1b3e231c48092312d8232a2288c42d06ae109c34884d10c3218541d1873f0a22366c6c5943b120248c4b6093c31ad5144638486bf2d2a185481d86a1085a109c1d1873f0f725db491e86eb04ea13f427f8c0d15b628a403e83b32c8910b6387949f06ae109c34884d10c320e8c2168d8b2876242c3e58907113622542b086070c4e36cc3508a5b14ba11c4316862b06121c9c2ca85bd09be037c68f857f093e0fe4acb85290a62056428892ec8c0f13441ab83a30c3210b46c584270d221c3c2b0943b12161f2cbd885be885b0e8c26883570c4e1c2430a842d0c161afc612442d89a20d5c31383a30e1e10b43034ca9a76a35c2303c587030a2c92216c7410a9e11c435093090e12185481d84710e161a84303821500a2109c1d1870f09be10b46548a291ad932a61ab869109a21c3c2b0943b12161f2c537d7b10b79109e39f87b9084d1f0e691834119c5109e26883a30e7e364c2b083570c4e36f430c8db90d7e18542138da5276a35dc2cb96c1265248c444188b10d421bac26f92c0884f0e8c39f870f084e35dcbc88b2a884f13441d1873f1b261d0438483571952153c3138dbd0c2a18646dc903b0d7e10b421387c30dd61a849988d548f8712ac26883a30e7e364c2b083570e821c343e18d930dda1a8c3509529172641346aa8a450ada100479990bf054a41da3e1c4ab14de29cc07985030a9208543e18b2a9967039c6624ca98c32189c6de8db90d7e5d5a5c5c3570d224b3448488872b312b6e1ab83a30e4e1a446098bf291272c446098afa91070e8c5f1852d97aa0d5c29684d1118e241c44d973117565afc546452d89a21cfc69a83a919da0d0465486c514622ba225ed76b25990e8e39f83a3110612f41d48ada897b220c1d184bd0e7e5cb41e0889311060e8c39f852d163d224e25e85950e1e32ba441c35709a2220c1d1874711264b34483889b2d3e466c508c6152e45224e2cd84bc874712f42cd8893097a165439f870f1b62459c5c58199074634b46768caf078214b46a543a39b76134444184bd0b2a224c3878561032e064c0cc83570e7e1c443868709142233e45bb83c10a5a32cc88f8d6f242635a4b6c91d9028a5bb42a494e92c520d7c14983a297172e2c2c484711a59459e1d4888306ae231c483889b06ae1344441874722ce466cb4f967ea2cf0d5c44984bd0b2a1c3c1e095fd02ea2e2c2c4847117a536c626888830e8e0d5c3938693080236c499c8909120e2404952889522aa4c4c8bb861522ce47c432e83a92cf25c6c38293f8a2cf220c1ab84d11b624ce448492a522ee185498988930e220ef41e0947d2cf136c6449870f2f221cfc5f84d6f9ade32bc6d8511f8e8e459a66bccd71791237630c88dc9b771c3cbc8889299871004298911f02aa14fc4268fe6995f4ed4a3f97072df1267e48a889b233514b625e859509a20d5c30c852c912712f42cc88928a5b1d1c393870f0e1214b2449ca93097a16546578dbb06ae1a442688cc3133e1c9c38788830ac21c240a2855b082e224c8dd874707825ac49a651bb8e1e0514b97499f998613444cf8dbaa32f0f049a65167abce4cea6ddc4bd0b3236ea449c747112536ee39f8c0a99d71c9c38793b528fe18542ae930095e32bc45e04caf995e330e2cc84bc995f0ea45e24c1da5424ce24cfc883097a1d1c1ab87270e1e166cbd3969f195e)) (q (ReplayFast.packedGroup 6 0x13444638909110e177c348870f0aca2ed48f08bad2b32527c296456586ae0a8c25e84d089df12c419782a309a213bc2b28bb10af70d045e2456586ae0a8c26888c7120248c4483889b0bbe0cbc18487270e1e5b042b285950af62eb45da8469151115ee15184d10e960d045788bc88a432b441a08abe89df1cfc3df83570546134446389071136158408287270d822d8c9d08a8889630e8c19782a3020a134439f8bbb18460d043608bcf16c62a721d1c3a309a20d5c365832f0546041439f87bf00fe15845dd874b0b56236c5f843a38e7e1b2c15187bf074613441ab86270d120cbc0828727118e177c4848907115e226cba395d72b2230445d843a38d961cfc3df835705464b3448488af120e13443138689020a0c2439387090bbe5ce4ac895eb0ac90e5e0239286865f0e5c2778397065e1c2439f81050b425672197c32f15250e5e19781050e7e0ef41e483cd153a0a8c08284d106ae1cfc3868691118e177c4848901110e46441d195990a4212c454b8a930b421b14bc0936102ea1efc1cb82890a9112c61ab84d10546177c34888c71212221cacc8521020a1c3c9a88ad087470d5c26882a30bbe04143a0873f0e120e8c2908a1109610e8e54785ab07450cbe151810509a20d5c39f8709065e16542cb857b284654c42778af90bbe2bca2bdc105065e16542cb82a30a1e13442b083570e821cfc3938709079a15ec57c83a315d24c046758619163d15ee15184d1020a0d5c3a0873f0e4e1c242ef8cdf0a422a3c1d1c3a322c914864418ae2865f0a8c08284d106ae1cfc1848727065e148434892cd295e15944834521879a2a721d1cc150f7d0cbe082873f0e120cbc15183a30e4e0d5c7538d9c8747148415184d106ae0c24393856509de0e8a2b2c5610a1e225429483ff0a56226c9948691259a5264983890102a622cc46c9231258215d42b980df01f2196c09087fb10fa13c431386d107be1db21d1c73f07462be2290c2a3020a0d5c39f88a7120e5b0446384ef2a962be2277c1050b5e5bb21d1d54b02090a8e082873f0e122a4415183cd065f16bcace42a3a70e0d5c26883a3259a241c44d8a9107520414393870f0e120a8c64995d70c3233f423495c90b5e33c41de85972b0d0a8e9c384d105461c9c1978bae87470e8c15181050e7e2a442b284ef0d8214822b2c3a3020a13bc6398bae8a432c043df8c49197513be1d182a3020a35e457e8cb70d8228c21d1c3a907462f0a213d6250f610e8e268938705461c9c197c2f10e9626044c283bf2d365d6c1b7975d109e219419f85670ad20f8c1f082612d1d0a8e39f835709a24e1c19786cb020a1c245f282a30d92597a197c6270d222c8cb9c4327ae7e2422151c5ab17c904161d181051801065607c97aa820b06541d1873f16560d5c4638327032a0e8c59284d105461d2c37f8427065e0d5c34881050e4e242495285dd07fe483401a890711362254193819507461d0439f87090a421ac435b85650f6a15843b686070af6182c590842f276a184c13c864b09e6116c898912909de55aa305c3a31b0914861ab8691020a2424457973909a20a8c3a586ff084e0414483889b112a242445792a5064e0d5c18487270aca14842b086068a43158429045658aca5a743b6460787461d0439f8709009229744ef8a19085e4ed436393d115821ed499645218d221b4436780e1241a099c2ee83ff006a55c43e987fb10464814112852b001e0482151c1050e4e0a8c268442786ae177c268432f86ae1a44082872712124a942ee83ff241a241c44d88af119612c43b78327074613446a888831a9a1d243599203263e1d9429086d10d9e0cbc12f856501c24f82193c10506ae109c2588357084e0c9c1d184d1110635342efc7492d3d15fe8bb92a511ee15848cd86ff26010c9e0ca83a30e7e0c9c595453184220a72193c4d10a6215fc1fc856106ae0c9c34186a10e1e1a44a1d890b0f9610b426f8a6e8aff04141ab8727084e1a448dc943a8a630e8c2988195162114c60ca83a306ae1cfc298850f16561a44a2a8afa8a630c9c3418679032a1cfc3dc84f50d421d04386870b0a621bc42a796e4885b15fc24f442787461cfc21343278e7e0e8c1938427832a2caa193c357020a4b34483889b0e1a06541d184d123361d2419385490d7e2c82193c72706ae1a44386870b2b4206541d18892832b065426885610e4e109c08283570d2250ec483889b0eca1d2c48492a5241a1db444a86ff0a5610b4386890b0f9645dcbd782690bba0fe41ff85df064e181c36d85310a922b6c1d18c0c8c0f06542688561084e0d5c348943b12161f2c0828909254a45dc3938907112a5ebc44d876d241a09a42ee83f907fe1d9437f874b0a5610b42ef86a10e7e1ee4386870b2296181c342848d0dd5181e082873f0f72109c8a58327032a1c9c1ab869128762424952842d0d4217741fc86770dba15fe0e084a2864f065426885610e4e109c08283570d2250ec483889b0eda1cfc3dc890b0f960c9c37990d909be0f7c2e14327832a13442b08727084e04141ab86912876241c44d87650e961db41b2842d0d421cfc3dc874912161f2c1d1857f0b8616fc26f85950de21afc1938cd88aff06542688561084e0d5c348943b12161f2c0828909254a45dc3938907112a5ebc44d876d241a09a42ee83f907fe1d9437f874b0a56) (q (ReplayFast.packedGroup 6 0x25820c8c191075a2a12924d52d264a4c7a8e1c4831a6d38d66e38e4d054a3922719ce331c6a0f7c7174187a542061c3dc88749c6306fc8e74add9c6238cc1528dc4830f061c1d68adc9967116c39f4add8e421c546d9818724920af48dc835b23c205141ea4187a3c2492456e87150e421c340c383bb09de0ca40d2812903764b9465991c306b5061e78591e124922b74525867d0b9e17441d481872c0e4c3c16e93d900ea03ac97281070c8e4bb2987c28302be4bb6a5b8ab4830f2b7438a8721073e061c1ad806919894a862e885d5254221a4976530983620ca2976d2a123c2492452587150e420d6c0e792ed23c2073c07795c107a94bb614183d5075206c4a5b8ba6a57b0e941dd52a18f7236cc38a86730e4219ac37880f1257a4a841af92cf82c241da95ec7150e420d6c950c6730b9e19ac2e886f10dda116413c8646a5373a4c73982a51bad49266d9929b11fa530c924529b9b6619cc2e7866b0baa36941d986892d194a5e73385db1d194a3e07790769ccb39942ed8e7ca50317442ea88689497292c93dc5cf182d292e2e88c1f0c32292c93d91e1028a2ca293dcdb30c2a492633586732d19490e5c886191719292e30a866b1b6619ccb4687b9149636cc30a866b0ce61bac6d28e770bb63b1c919c4512979292e6d986150cd619cc3dc86eb0502173c2e885d51b52292c76985fb04aa3a22525c5cf149e292c079828108964a0493b94cea427362c30c8d90a4074af496651e18ba217544348d88a38707941ea51bba9a639220cec1af033a4b9209fc13f03ca4b928dcc67d0cd60b2416c9214a34339d41528dda815719ec33580aaa2fb09fc9d941898baa174c0c45167861a39c28b2c6b3183d454eb9a85dc9b671ef46d9512d80de019c38a871f0e421c6c38681b303424baa6d9c5cf0ba219043dbc7b71b663be288fc1b7093d42fe73b8e99054a377283bc1cf040540c673b8eb1061a3852799c7150e3e1c8438d870d039e07249754ea78b9e174403a80730c8936ce2e88db2831306249274dbda97a3b126ddd28f1cbd36ce6d986270c2e36da6d9c5cf0ba2587c6d74db18d9a3a626d2c5cf0baa0ae46cfc27b046d3676a6f8eee9ad7397ca8e8e4c9ad3088c5c747b78b9e17443db86411ad11ede6b587b70f760c242e78dab0baa0ee45c7823b044639a41ba8c209b370a2c17583df07b65d0c9714d6b991635ac6b483b70f7535a62e78dab0ba235a46d94d6b8b9e174432047b78f6e35aa6c6c2eb0e720a2c11192e325960c3a6bcce730bb63b026b8c67b0b9e19ac2e984511adf12942094d6d9ca6373c71c80d702a65d92682c69102a6035c3ea91cd120a1f843fd8d05013e0024af047b78b9e36ac2e88db3184218643db83b9076e49326b5c5cf1b5617446d98641184218642e78dab0cfa19ac6b589b7191639d41118b8f059207047774d6b876e1ede3db96f0821f043ca914d699842186477c4d518d8e10bcae54d4baa7634b622b85089a3f116439f4cfd991e31fc30c8c8699f319c433c86ec85fb156417e4cf381de4a0a678c45724f51c4e389890699db1a64a964ceba0ba44dc2dc914899bf41748a085bb226d332e86a911707ba4172661c6692b6515660358559078e48cc13b83a9071532de168899499531154abf43038e8e166439685611a02525a17ec559078e48cc13b875d05fa4b3c0a283a903065384a7183a50606575414d80c703d9312618f8380983b0c048be4c118d2e1ca430f948325f5303e334954897173df425a9126968f44e489684af1f092b6e3aa851715b52cae364846d09b92c8e2cb84e116465cf2592d25117912c8e90787c924ea1be497d4b1faf12279a57cc6c300a2012c236924895e31d248184ae98d7a5e32571c6c50ea65a5256bc6c30cde12fc3754ac1889a115c2694303828a16b41e3960706060a6cb1392e72df129be3a49740893b29bc24e8ac115ad2b6e02680510ab5282e5068a0b00592b5e592859b2c462bd2560c49d184a29bc0cc859b22e62fb2537c49d1a3a166c56b978519e9296e3ae82ff0e4928a63c890f2893b127454c83cb179528460c291fc893b12740c78980893b2b5c2ca85170eaa303a213c199093a1c643918426934b041c9c6498580a255ba4c0d6590cee5222488c1db252d239e28b96fe91b70f04aed48cf8b5e0f2c3d7c7550f5d23261ad81db06bd231e04e96ae8bff487c46485fe8dfb211437e489385d61cd4b8d4883820a1dec33d847d2d550bee082877b0a2e16843aa82fb2cb121f636282512b951ffe287935a8f6b11e406084dc815702ac2534741a3420e6239fc5d10b9e191a393d33925424e8a36dc8ab123222b49308d8c8d1309fc11b430386060a641d2460d8f1e4dec368460b8e9a4d722bbc4650aed181e3bd96088bbf1b2c3de458b8e0a1bfc37c83c10acb326447395d323b914b6238858b2b0513be082803d00760ca2268c4f7299112f623689108963413430987ff0c190e8e3c890cc86af1a6c153432f8b5e1efc9b042a388da5d2a082c32f09620e8c082870924760a8c26883570e7e23546ce84bd0e962a2225ec5610d82304497888d50b2a231c2ef89071216490c44d87cb0d42466c2de85930c2a137c8a086f30a72454caee912b1f0612bc5f543a387460cbc26882a306ae1cfc5db84bd184512c6258832f09de04142d083570546) (ReplayFast.packedGroup 6 0xeb46cfcd9f1856173c60b8731027e06541e88bd11d3e0d9c5d3969b07662d126cfc3b70772364e0ca85cf0baa08ec6c98e69191e305c1118b44991f5dc46474d999d4e58826c9c13f2c35362e2e885d504f2095a368c6b30da11f0e3e18d929497292c7644195832a04fc8a294bc9a9b353422384451da935369ed8ee6997f173c2e994b894973b6c2fd8e808c5f11fc209457f9b323be22b1c07929790656590813f0c5e04fc6a68d9f027e173c0ca8a4d0c3615fc95594ff197e292c3658d831892362c2b18ee31b571e443dc45638a4a15842b18e0f0c6207f40dc8dfe9b1731247038ebf0ac2055c760863103fa06e47294c498882111c75f487f9cd608a473e4195827e06546248d9f1b561ee20caccbf027e186c7328a4b0afe19cc33585d105021bb40ca8dc30bf6336443f87b91b6e0eacbb18bc890ff04fc1c1462f863e0e0a0cac6730cd615fc52582810dde01ec65f813f0c363994a748195063e057ca66461b8ba21754a594195949653a4a7b8cbf0d9617440238265032a362c6de8e071d7e111c2b081571af218bc43f81b900be07f48dd41958e3e04fc52594e9197e36ac30d82650cf63804709856f0b0235e40d681b92376386c03c807b08960e041848e0d29ee52440ca94ea9c3717442e9859f0861384e2c98d789c0319ec33585d10ba610b422584f5086136ae09f83b70705367e6d58d9f1509370e75d85db1cd936ae6d58cbe9b7b176c73885251c0136ce6e78dd50a4a37026d5c5cf0ba2484c6c14d9f82e2292c2bf813f0ce619acb1c86ec9b333a242fd8ed2997f04fc65f8d4d82e255e41c44cbf9a9a15fc13b8e87008e0a0474a827d1cea09747628ee7087e00dc2e78cbf1ad2384c2928d8316fa088c16782a5024a376c0d48e429ad306fc7774cbf8afe3b9c762867d0cd60a0413e82c90afe32fc0dd8e129a9b04fc6a68c4982d231226a6c57f1dce3b147098cbf8a4a30025c4cd03197e5d8c6c84a4b94962c8618e89b694971ef45254b19a97e37fa582cef91d8e176c73b4aeba376397a525c57f0b9e3be47638e770bb6305a515cdab1ad2322a4b0c5cf0ba21164990491f83a646922e2c13f0cfa1c842ea85d313462ef44d383bf17a247e41d2457f8ba204fc14285cf27c6191a288ccab1a6e354c1a08cee830f4ec4b7495da827f061c6d9866b0e1a15fc09f87950372103a09fc57f027e1714288868988b6557c03b873e8a2304fc2bf85c51b661b8c0c38791030e0ee42e785d50d12174caaa94ff0afe04fc33d866b076e127c1d893f329b6473c0cf81b1249e39cc7498ed71d823aa471f8ee31c1e099c070843d0a220c3451581248b8b19cc3358db30dde17147738c290ac230022e2c4570ada05c40b78dba8aff04fc0c383b91b6619ec2e7866b08aa171437286e912c22e445c48b7d0e5615fc2b0891f16dd258673a85cf076e25846d78223191d25862e789611b0631fc2b083751dce5adc756496184461cac33d866b18e215fc2b08c57123f3b9ca3c842c8b8b04fc0c3866b0e1a1e542c885c49193116c0c845c5830e19ac38687950b1e174c2e78413030e0ee42e883b707624fcc76385111b0636446c58b7d0b8a31c2288c5d10a2210046a98b6f1a9a315c2e2c749288d14462e285cf0ba236a46d78d991a2e31fc3a487730a1e0bac8e2919a881f19cc33586ed0de221d41eac2851a3d0646141873e827f061c1dc840f08aa36cc2e785d1027e06d40c886e903820edc0dd8cfd07aa478448f867b0b9e19ac2e894c50a7e51e40a28ecd093e2c145948b1916422bac2fb974087ab492c0b894c6832319ac38681c10f2904fe0c383b9081e064416e8187081e1c54390806500da0a0413a91e106b60ec41ea88c9027d11562e785d51b3d103e33581870ce618546d986ed24f61e442e883b92486173c2ea83b719fa08ec1118e728323061c1dc8db3065619cc2e7866b0ba217542e9807500e6033411b86470322115437780ed09fe03c420794ff0a2229346d48b891b5e38d4311862503f62c648e68807026a05146e18e1d054a386a288c5cf0ba601d420785d5077201cc11b91bb252e0f7c91f83b729c5115603a85d10b9e01cc32385d5030e0ee411b8db30ce619ac07986eb24f652f43c88d78832301d42e885cf00e6191c0c383b91b66258422a8b890a2219cc335819092c301d42e885cf00e6191c0c383b91b6619cc3358b9112c2064637781911d29258603a85d10b9e01cc323851088ab01d42e885cf00e6191c22a851181de03cc72f80750ba2173c03986472a7653c222ac72b00ea17442e780730c8e061c1dc8db30ce619ac3778e9509fe06445b7857f16f906462e785d500e603b411b91a0830f1ee40c38a4b1df1061e0c881871b66173c2e882850c8e347c22d84552a1e06d4a5d4455850a347c339866b0a2103ae07582bd250506460c3819112c20c740c3819112c20df49ea8187149611543dc85d10e1a36f4a138ef89b7b173c2e8845306463be222ac191030e25841be8a4b0b9e17446de87b91df211543234dbd8f7206444b0818706fa292c6de8d1f1df136f633d866b09463b7c6ee8ec723862a16a608e1492c3061c525832b0cfa19ac4db94db29c20eec164828124964f540b881631c263b9c71493e50a4a36f20c8c18706ca173c2e88191182e1a546158c1f249230a20c8c191075a)))) (q (q (ReplayFast.packedGroup 6 0x16671c80f9017608fc0ce87f7036a394c0a98121061226dc7358059018a099c1358e8d12c23b1202cc23f0ba2174c219805907aa3b14429843b104e3aec40384310fde12ac262927f1bdd02ee02380bb0c3639f2062c0c501d63a32062ce5302a638e401980dd0faa1fb46688e53007208fc08d871f0e4217542e9804b011600b408c8163018a3b0c2db94dd1d7d08fe01986d11cfa011c37282bd1d1a098443f8e5302a63af4474823f0faa1fb4a0c829f0cb2373c33d866b085a06a41a18e3919a3549c6f7487f857a3a340ce86e50fbe364c32c95051c72068476046598b9e175414f82a50cb239aa15ec2bd10fe394a15ec2bd1bde03ac6e78081033a1b4473e86e5008e08fc75e87df0066054c6688e6b2af6097c3ea87ed09c202e2624c0f919c50af6624867b0cd60af40e0849f0685312601986d11cfa1b946248e6b04be08fc023887f19a60a7c6b68d69835a3b02669c0e7250531260258281033a1f7c2e785d5007a26dc11b93e706120a7c6e7940b2a0a052c71c810f1c3d21fe0dc8ec08dcb1b9475e46d184ee485211fc4330da10676401823f033a186a11fc23f1c3e200c46f482791be387a368c5cf0ba2209a11fc23f10fe3a321bdc0cf2ef108fe3688eb3047e033406c80dd01a6373c7298def0116073c061423f9cfa09843688eb306f639f402380330b9e174462487d1086608fa624c1531ca6073c1e783a90705209e19194fc8da30ef41bd87150ce619ac43f8e8d104e3af44748c490f621b4409f86ef191b0f0c5db4c4987ba394c0e88c8c91d3173c2e886cb0d9a190476248279d8e39f443f8e8d0ce60ef41bd87150ba2469c76288270f620e0c1db87b8904f209c3f5854b2b763aec6f7943101a6002c05b487f9d8e0a041bd8e7d008e00cc2e888e910fe3b14aa182651d7e055c3e880cd0dca3af437482e28dcb037c06d8d9886f70dec73e46d18e2a1c7c2e785d10646113c22d855086f70cac413837b0482081c5908e6a86f709841328e8d0da23b1211fc85306463b120cec34d0656545470f4161808e09943e840bb808e011473e834d1c3d016e11f805b029205640a78e531c3e01340838e130339016e0b080bb00b6098c02385cf0baa0dec22a93e7053e373c01887d10f8e1f7c40c82410016027a1bdc0471cd653fc10393188177016c11f803b04c6011c33d867d0b9e175419583370662387c759804d020e26948ff8cd303ca076c04d8e531bde38e49f3815906f6549ca7f938480b7098c2e785d108663b1c43f8e1f066e1b9443f8e1f00b601642198ec529fa10ec07986e91d76142425584c51bde02ecbbd87ec86f7034406b8def1b9e079404580cd018508fe1bd8e531b4a08fc19b8e1f1c0e39ac186820702aa53dc131804702c23b1c43f87c7250e206414f82431ad23b142fd8ebb0a7e152c75f85b71d8521fe2e785d10866214c3728ec490a7312421d881b8a7e3aea1bdcda5047e0cc475983371c3e03bc967423f9c0e0554a7b8263047e011c7358207061a09044138819103a214c43f837b02c21b443e3862b1d891b462e785d12a1e3b1a0b0c2631c0239ac1038dc31d1a362440d8e5310321b441208e1f066205849478eb290373624729881b1bde033c6c94cd386560cdc1988e1f1d6605840e7814690373624729881b1c0239ac1038cd3053e50dc70e4cd39b12394c40d8cd310a63804735805704c6386c759833106f60c3470ec1b11c0d386e0e9979e9b13037c06b8ec71d7a373c37482bd05bd334e7008e6b019a08fc1ba836f10fe36249f48e1f059e3a346698e5307b6034406b8eb31bde373c0f2950899a703341b287150e42058470d8def01aa3af4669907706b5386e0b08e13839a4992700cda51d1a370e06e80d91b33394c6c9c1b51b9d36261b2823f025e36241b7837504c639ac43f820727d2090414f82cf105a3a344048d931ca6334c75e80db1b9e366406a8dee9b3319ec335911f0685334e2e785d12b863b1430c86271d8e1ba46694d9381ae54546e781bb1c0d1b9614186e50c89338e0a9812099a3115414f809e8f6f0f7c74646d184c60cdc12045c5830247fa1d5c3c31751067601d819c832b186430b8c20827f04fc1de85c5153d04fe0ca866b0e1a0eac3688875027e06e43ca413f832a04fc6c983ab0da221d42e78cd10e421c3467187b70c2a3ac49668909254a483410e93092c351b461d5813f0b9e364c6688da51d7239dc6e183d0875704fc2e88d9319b2173c66883ab0c2a36646718691259a24244578e0105961b943688cdc9c0738141ef8e029c0319f4335813f0b9e364c6688d9919c60eac30a92cd12124a94906821d1c020b240ca81b50382473a700c13f0b9e364c6688d9919c60eac30a92cd12124a94906821d032a1c843868b5b1ad24ec461f8329036238c26ccc3ab0772364c09f8b5b0c2a174466c85cf19a233843a494471c0135a63728d98875704fc2e88d9319b2173c66883ab0c3233821d5c13f1b26173c6688eb71ad2338c1dc8b5b075639d41118e01876e30fa1d5c3b90b9e175411d83ab07a135a609f8d930b9e33449668909254a483410e8d69027e173c66881950e421c34a5b8783187d370e1d483ad16b6088c61f4dbd8ba2175413a82568f6f19cc33586ed0f6d042601d85d50ba60244084802c9b3f0a2cb8d4d939b3e36f41d48d929b7b) (ReplayFast.packedGroup 6 0x1f7c6448e2f0c5e5532644d2811c96039c02585d50ba60244087802d1c3203d4bac83392a6a39424adce5701c6371c06d8dff1cbe111422a8e4904d600d4025803f0ce619f43358d6b0dde38d4164895b1912043c70c814b0b9e174c31789049913256c6e38dff1c5e54143f087d502ae3222071c04b0ba6175401f808b005a038c38f8721018605042e28118991351e472c4c839c9e397c3b18c8888ab397c6418e4f04e248cc72b84450b9e17542e994791cb205743b18c8927ce11546e3829f0826153c06d847f1caa01244824c898ce619ac6b586ef1841320e72f92331cae173c2ea85d304fa26dca798237061237fca3c8e5902ae320ca7c8033053e11146e380db2816058490a8e4a990719ec9af885297d30a148df4a098baa174c025808b005a1c7c39081cd038e04623f3c04b0e3e1c84101887f039a04623dbc5d1190631da368c7150e3e080c0ea834d839a156a0c8c6730b9e19ac2e8864103221bc2077c05901de1f9c02c94bd08a2174425591cb0da21edc03c807500ce02d402c834d00b200fc38a871f0e421c6c386820310fe07440da92ea91d30ecc11b487f8b8a080a3f3c5d10956472c72a84af19a103be02c85cf01de1f9c2a78e548fcf016491987e68b8b05fc2e247e791d2016230bc5cf0a9e3b22077c0590fce334491980ef069b06bc0d9887e81df34449198edb087619ec20b8673016a135c2e88e0b141232240b6861701de0d345258bea869b00fc8d98dbd08a60cac1a68ed51c46503c40187df19a5185e76d86730b9e19ac2e886ef17d22fac30b8bec99133ad433d84170ce602d426b8ea319120f647474c899d46382c76d87210b9e17443868da51cde0ca41868c5d18b618646304a099c1619ec33980b509ae1c842e885d50e1a32244348a4b14123a8c6d28e6f06520c3462e4a098ba22824077803f036a3ccc8d24c8980663b6c02180b51d1e322413794791daa055c3ea87e119a7173c2e984131dae11fc24d957b1ba51fc641687f092c3173c2e8896090e710e44394cd1a466395a4b0c6e7244121c61a6861a8fcf016421b89611cb6344426f80d50b9e174ca5e841308fe126c6e3808101421f9c43884f10d96312c6b5496180b2137c474c1b5037221fe33d85cf0cd6174c6b748538b9e174c20948279df236c476f48218b9e153a40dc7150e3e17448e5855a8f6f3b642578ece8dcb1cc434891528da312cc25a8ec88cb34f3c04f46458e2a1c7c267c04d00a2155a15ec0ff026508fe03280670e7d01667608059037e381a112c10723fd04260f38556818b1b8c32040bb8096042202ec16b29b9016e3ef950480b3016c02c8ea104da09a47468da51cd5016e02d80591d42055402e8e1f01ee03146e7822502421b9405d422580b23a842e785d506120c3473582c10475031602e8e1f01ee011402d8ebd00b23a840aa80330b9e175406d80bb02420c241868e6b1b4a530c11d8e8d1d8a53f411240bb81ee011402c8ea102aa00cc3fa87fb10024734a7e813106560cdc6c58e7c80bb016475080bb0ff60174735952b099d017602d8ebd047e017402c8ea102aa03146f780bb0ff60af4184812101f2133e6b48e38857b01646d28e8d00863a840aa80330b9e1754a61823b1d8a089614f94ec818b016c75e823f01761fec02e804d00b23a840aa80330b9e175415e8e8d044a39ac01e810f1c7203e409083092392530c11d8e7d1d8a0a7c16081611b9e1f7c062422581761fec15e8e8d00b63af411f805d009a0164750815500660c34a9581211c720014007810f0fa200e440e8dcf054a089215ec0591d423694735952b1c720764ad7423f819a035406d80df1bde373c729808b286502ee02d86e500b63af402e80591d42055401991cd008e39f405d807b242902ee019805b1d7a017402c8ea102aa47340218def00923aec2e885d3086214fc2678ebf0b6a3b0a02ec443086e206c75f405b80b23a840aa811b0e421c3402e8e3901f2016c1848329024236943fa8e8d0fd202ecb6b8dee8177016408d87210e1a016c1948da51d1a3a842e785d501d20f7c1ec8e531d66074c10183b300ee08da02dc0591d42016c72987b700ba38e407c80591d42055405d81210ff620846d28e6b0ba2175476386e910d20b7c73e829f27d1016e02c8ea10ba2175411f805b10d239f211fc23f1cd6017471c80f900b23a840aa80bb02421fec3f18e8d036a373c15280c4847f017471c80f900b23a840aa80bb02421fec3f185cf0baa369411d8e8d053e03141608dce818b020c06c809e8177017471c80591d4208fc0aa811b00661c5438f87210e36173c2e885d50ba61c341868e6b007a369411c94c325a208ec8e482c11d1a01ec762829f1cfa373c06c80472a0a1f843ea941f10a63aeca6a92ea80bb02ec02e80d70189017602c8ea102aa00cc2e885d507be3b1c74686e91b4a06a44348e6b1b9e39f4186820705be0a7c02e8396847f173c2e8825d04e209b47628e8d0dce116432240599ad201620cec081013d03ae16483ba818b06a46e740bb833e394a02cc0c50176394c0ce87df1c7201646e780eb1d1a03e43fb823f024103160ce87df1c7201646e780eb018a3a3211fc0572a0a0a7c67940eb81b21964a8240c58176394c184816d249502ee71c80591b9e08fc0ce87df2a0e0a7c32c8e8d050203cc17286e91d8d)) (q (ReplayFast.packedGroup 6 0xdbc1ba89a8999b407482d4cbf88da142265cc3751f610e863aa83a099471d2430f919a99131a646cf46598102033c32c977899070a2c9714c77a64a1db2590c7372601292e95893b0945f1584bd049d38eba041417b860693a31cf4b1a485f90be576a4e7c04f009a1c8c38b836292c31124b99495ba86e4f5ca95491f83860b1c059487f8b2a01fa429c69328b920ae02c83f915091b46261881a82cf059c36881c103fa396a368c1b502cf1b444158166909b14949f2482b8e2a1c7c429855682cf1b4441580d9019e036c0fe80cd00b21c843868e571c4637cc7478ed525023a0443f8ea323c20cdc42681671c16369419485251cde0c34619484d8e2a1c7c426487f8e2a1c7c0b6884d840607542aa46d19056036406780db03fa033438a87210da2395c6f98e8f02de4a044268281123e0d8c1c4484d9056036c368884d01b23a3c9408e811c463a8c19b80db03fa395c0b780cf1be6015c06687150406074c0e381351d6a188471d8803027e03fc041880f078205ea426c6d11056036c06c8e8f019e37cc94081fd1cae033438a8721109a01ec22d844d149621fc48f83632a8521fe41580db01b23a3c9408e811c4601641fc867b0cd6128c2e785d11d46478419b8ccd1946100465c484da5023a04025816f1c4601642e785d10ba610c4426927700fa3a8c8f0827b05060cdc7378edb1496176c666484d8026031a368c82b01b2033c066895b0da237ac410816f0e2a1c7c10181d50ab51b4641580cf019a256c36888210c2e37e422b80510ba2174c21885391bee378c42691e11bda36f46f4833712c205bc38a871f0e421c6c386887f25d606cc6fa496180b2173c01e8b21139d21360b78057019a016433985cf050249dc8df8203007a3784b708de7109a176c1848a2f07021664518813e8da3274436892810c2e25844e946d193a2185c8f08dbd0da2274e6fc8df10bf637a24e8c61708ae4a0463b89d10da305bc36849d1a3c201642e785d11bc637e46f48ded066e274c66689d10bb64a4413d8de698ef0a0417186e912c237ea590c5db1bcd25860b782030502544c9bb495b88ae20ac06c80cf03fa03346f28e4d12b6132428486e91cc1256e41087150e3e156a429c44b299920ae6eb81fd0372371a26dc4db11bd2086262881b8ba2174cac9461788b225822b1c82b0261104e0de8118821f09bc138826b021e3a2a062c5cf0ba2031211cc5cf0baa097413382391ce509de06b808f2782553205dc4372399026e21d91cc80b30164a3c80591a2217442ea80bb04ba026c773826504aa3a0a11bc5cf0baa39e49f392aa813702ec4ad826500b209dc65f809b046e16ec74042378176097490a410f9642399a05dc0590b9e153c05d836510a6206c0878dd50136016413b8cbf1daa037c6a688710ac611fc11b8e3d2a22553211bc1ad04ed043e04d81fd013602ec02c8277197e3534410887112b6056c2e785d3046e00cc3e887df0826016413b8cbf1042026c2dd815b007e1c5438f847f0936374c30b957b1be6012c0874237813616ec05d805904ee32fc6a6882110e2056c1b285cf0ba653e420982371036374c23f8a09aafa1f4240dc033006a00c440d8dc090e318bc4388e2092b7026c02c8277197e53c2429c05904ee173c2e994f88fcf03e43eb40bb80b209dc05d809b197e173c2e984130936549211bce0b034e38ea05dc09b0176016413b8cbf1a9a173ca7887e729d6214c75282370a9e3b2a11bc2710136035c01880590092507c3f080310fa21fdc2e785d50ba652f4209807b08fe02844828009053e048411b916690a7026c02c8277197e53c406b80310e2a02ec01f871f0b763a8c138861710423b24a0f87e119a652f46f98067021f043c2ab48219042016230bc09b00b209dc65f80d72922185c04180310b9e174ca0f87e112b51f9e04d80d7006202ec02c8277197e173c2e984130a9e11fc0d39491010602843f087e7283e3b2c2dd8ec88fcf1f9c138951e90373724a798dca8fcf09c41358ea329e639ba112c04d044909de02c923304ed1ede0ad814d1c4918be02480471cfd158e429805884ef531404d40bb82b6028e0ac8ea481370164051809b017652f413b81af1ae1115637487be84ef039401f8563297a35c4504820281df1e443df40bb8146016404d81a1036e06cca5e80790175038e2e88c770f6e06543138c8081770394025803f0cfa17542e987e7040600b40e681d525b2206a04dc0a301de016401f867b0cfa37d40d081b7297a026c033807500f244b48ff81410405028e07780590b9e174c6f295552466397c22a8e4904d600d4025803f0ba2175472b844501c651e472c862f1c9a320c07080a3103e56e470c810723fe022c71a80bb04ee543205dce4b27d20c240af40a3817638bc3f08e5b0b9e174ca7c84131b8e11fc04180a28c5f395c2e785d30c5e036c6e394f91cb518be22a8e492502392c07194791cb202ec72f8e57088a09ac01a804b007e17542e9862f1b8e022c01680f5020e38640a8975906560cdc72781692c7118be72580471c5e397c72b84451c9209ac01a85cf0ba6020c31787d10fbe256eab484128c5f51e472c815d02a2393c70c831f02bd038e72f8e57088a37fc0718dc701b6256c317815502ae393cbbb8e588c5f115472492811c96011c72f826b006a00fc2e785d30fa2) (q (ReplayFast.packedGroup 6 0x4a42001c483000e1f840508003001a005205dc0df017525ee241832692ef052c07b80b929c925c63e4916d05d6504432a839292d71d64b4a496780c200641dc80b292b7018c028804d00ce1c24387970c929f19a433784d6928b1c2438785569253056c0ac876890a33d3ca2f91768e7f48f495b828309ea1b0c23684d31936113c39f435386a61c92406c20712b50ca608283289017021c06887f50fd2203493f859702f91a1ea7182028cc7058c2a29409028e1534089462d8b36165c58845dd887600fa20ec031141102e63f7887b0172003420e457987d610d4203455982d6476a28ac0d701be3cea282c07500e61922277c35927520d721fac7290e6635ea1f3c7290e6a486a193c0d72a99061e01980311e01030e44d88510e960dac28a833f0c2a5942037c7390516292c95a83d9030d01b6aed83751e1101ae035904307b240f2035c3df2edd01a60ed9580807f00d49e3403d90ba4984455890d0af200ee3298786805f443c79784832215005e39992f72c31005601b8483087a4cda009c013131a00ec4cc401393322744398801312d601b400b8253005e25c44a2975b11e2575a009c01513a200bc4b88d9300260bdc277899906ca1ca401d898d259a241c480889b23224c7c4c7803d00d236641c987010ece18544d48928807b274400982f709de0d944cc80150076263490183b307e900ee4e88015005e25c4009803d007e202c9b886870d3a0fd46cc803b2a59005601789711b26004c00a803d007e0efc4b5892900d6263440586690d3a1efc5ec406b93a2004c0178971077e25ac4cc82f709de0d946c989290a8e25ec0828691259a241c44d931f131e1b148d68c730a1a51544c440698766004a01dc013120224348c887cd07260f84173836509dd00be1d48013807625dc01786151ada004c4ca898d0c4e2662017c013005e259c00a899d132a25ec3458327282500ee017897b0026265435b8967002a267439a84e3007655b44a7403b8026265427186b7002a267434b845f00d201bc017847f0a0a364c4b38017007a01b4061859500761564484888d115e12e436784170c2a0f9caee8255131e17ec831403b807e259c01e907500763eec186806b21c5030e6c980c32846004c4ca84e30d6e00544ce869712ce005c0368559121222bc3678615255e54bc49445598d2e50421f3c03d007e18542ed96928187004c4ca84e30d6e263c00a899d18222662035c06b00da0e2a017c559005e268a01cc1ad21a900be4cc89670e5e00bc00a801700da0dd44ce9413120e226cb3e898f1252151c129896b2ec24aba017c9950027259c2ac89a300da01ac1c589d113321cd4365806d00de0dd44c185d70d224b344848907121a4a94422889b0f9a18b430a86470ece4ec490685dd0eda1c04110843f0622055c29286630dc600e41f183e7077a508c2d7806b00d200bc00980c304063d4c9798043283100e601789d5007216ec79149d581ae34140018005013e4f04af04663a59a24343e68039005e3cb49b0926b077a0f8c3318d051fc201242a590ee8c5b0dd44c192cd120e226c98f884512124a9439a806b00d200ec01c802f002600f401f89d50186080c80d862d20e63cac8738fb51ee24ec43b68221008610fc682462d86ea00ec01c802f007e18b431589eb22d23eb478f8f6702a6035c0218081253927ae315862d06ea00ec01e85db12463e647ad8efd0e020bbc0a9804322b615843eb49d59352263a4c1c03d007e260c6a6898c93070dd430a87351306158463b93ae93a300544ce49a98ea61b0400b806d207628c412949458ab2268c30a8619255e263a00ac3b700290fd665b894e802b0fd46c989a9002a247e1e68c2c802b00542c883f500de274403689d50c8e364c1dc92f11e1601ac034806d071627440378503128a1bcc50f401587ea27544d483b11b2601ac034803b002a004c51f89eb0f2a19a43558a310406066c48f49eb9b2601b4035838b0e225b144a2896706ea27aa51fd6d51b250fd64ea8d9300d601bc3c8856d147e0fd4a404a3f80d6364c00b806d13aa09544d4838b147e0f340a2835893ab26a44ea878d00de364c03689d10f66192c95786c5146228fc9cd8351291128fe6c987b3128a0e444c14a1f931a259c4ca862706ea44224eacd93135249ac1e6892893530ec46c989d1002e01b4037825313521d4c957864b117e17942d783ce935301b4035838b1b2627543d989a913d701bc4e8806d0c8e26344cc898f0c3244224eac3b100da01ac1c58db113aa26a451f49d593d630844ea8341143d28fe03789d100da191c4cc910914a228fa6d8c06d00d60e2c03787910ada26a4b3389829b3f1ce49d24d998516253a6c9c5591345362e3c890369b135d3c8eb96c094a3189c30c8a509ae31a7c36086ec9adf11948f196c08ab315644ce83b70ab226741d889831ae226626b6c03d007e59ea694c7470ed115664c18d6d12d615644cc92bf0e661d1c6b882f709de35bc1b2894f0d324c346948781120e1af44c7889b22c225ea6b8c9710a46259a6b7c9710a460ecc4b345598ab224a26b6c74f0e665e9c4cc4d6b896a49126b4d1570f41353634e85ee9a2301149824cf384465d9a671c6ff11a5334e274948299a3166c5744a3f8c3e28fa65fccbf094d27662e39294937f1a2c3c349a9935226fc1b389d89353) (ReplayFast.packedGroup 6 0x3447be4d25a7f649f47b046d79a56189c69245dd84f60a041944127824e17743fd46d58dae193436a4f0ba16e40bc1ed90bc9e130b4459c4cbf997e142a781c2d116813c061688a829dfb43e41ef90529dcf034c7aa4ee18c922b8c03e4edb85a22cea76cc3b70f7d3b5689a85bb227d3b3e1688a749d930b444a8409b8092026a763c0ed0a153b1635097689d83011401993de9d7f1ddc3bc8ec10f723afa761c47f0b253b063bc87770f7206e47794d9b9b36303275fcee11cc616e477b4ebd887a559275dc7a90f713ade335867b09451fce25795370fe6326a75ac0db0f8e1f543f487e12a8a13840504eb39d663ad4137826121253ad6759908704ca42d2759c26304e209b48464499a12a098485b40b3893202ca751c2712d410c0e28783029d43143c6ab4d2b984213a42728d2a98ef1ca41ba8c772a590d4e29b83529d3f05543eb4e95a26e3d0424191209d1f3d9425790c49d1b2d1c25984ad1ef1222e7a484af1f7d000e21e80028f9f0a2c95987cf1339195e32b91b68973139435b84650972222c8ef4e8b8d1a22bc4438485279a1b3a741c1052cc533c60258cf09d0309ec15c82e4856b0ad473fc211046939f6138803302aa507a73ac2af057e1332738c0ed08a25542737c0f729a139b6287863b8e5a18ea735ce1f0b7d39a6b95917919a1399e2dd90109ccb40f487f85bb21f1397e23686c709ad0d66026804f06b1395e45885be842b487410a948e9c97013c13c807c8427392cb19840d0425395639b873b18fd33a69ff91389183367c460916899cb33a427484e519c9394e80190110d9a4062728c5b90b6e44c2109c2130be5392e014802b060d2bbe2cd859915dd18c62ed84410c61194e32986f90ae5392639a8bf69c871d1cbca48838d0e229a42ac2eb072511ee23d88828b83170442a87869a33456c9b5931680df0bac0374c99a31a4b021b5c36b0e961da2444c68d09d21b5a3cec50f08c210049d1979b0f3a230c2da888909091e7620092ff2745120635a828b05a20f043ce894d1a32235c240498d87861d3c178898d193224043c34e3b80f24dd271cc27f050a0ca2718c68d09d25cda714c6610229276617589d89c4b1a7c36087b30dd5388e01880d92399388606d954c99b71d1c2cc879a91cf145c8b9859f19b6239a70fc0df0ed21d9449493688caf196c32b96ea9c3b03fc0be4bdd85a22f726abc85d0b324d4a2b1c85d0b3250ba005c59910ba1e7c3d088ab27710026130977b0fda02dc004800b0ac507c61e881f08f471d3c42e88ab0b321dc428785730cb6197c3d188e51225344e22584c52b45217642e8599123222844858d1290bb24642cc88a110ba10ac1d88bcc9aa31c141ca4d138f3e1e8437b864d23ba309a626d6fb11512bce6898c4d27622d9a562c3b10b25253614586b505a25b1cb0946618b2a165c70f86610d8a2b1454786d98b2a024e2e880928cc3165470f85970cc2151c54b46618ade2bcc562894d0d82359c1c88d568c77158491a4479a2fe5512127c08d01650606127863b0cc102a614b80a903024b6213ac28304ea40ea128c4590a15024e3ad86c72d2a354421793b504a209e470e8cdb0e3a374c23c939709ba1164074809311e61b64353956299b74ed46a8827904a210bc3ad86c72d2a336c2a896f9028605946de8cf109b938760a28e1c9c3f16642ca8c1f0eb6366c3639695153e3544217814504a238763da8dd30ab5366e2cb859917e5363639c82231b36363495d83dd2b9e21023f8cbd90fe2090270dc46f07ed384e0188035006e00cc7ce8f0309363e6a6fbc7351bed382e84290790bf64192703c27d070123d61e091f1122645b43e487850df623d26f8c035006637c2700d1fb23b937ee085962a9bf3179c80f4df7806a00ccb774df386264b2c1564df1912a2114b408705062537be07f817a8b8b0cdc31a401380261712112c013044933c60098cf08313004c0c442fb80260bea441c013110537b600995d4930b004c4c24c1d8026307266dc01319b537ae009939e8603004c1804de98026464a6f3c0132415379600996108a3f004c28f4de3802656a26f0c01324ed0266009809895ab004c56a4dd580264fc26e9c01325cd373e00992ea9b97004c9724dc3802649ba47fc01311fd36f600992249b63004c9044d99802647fa328c0130ca1364e00991b29b0b004c8d8402d802600b203ec01300f935ee3bc96cc9ae304ec0fa45a58b4a477a15dc20f05764f9c9ca869d2b8928fe009845724c51ffe39b8a3e8177012405d46878ee61ffa0b6c16d0d0d21ce0248872872f00d41cb4c598e9631626b6c7352e31353639994ae98271ccc6094d058d2a57c22eec0490bb932de39a92ba94b7175452d48e78b3e239a268c46d09a114be39b852e931f1cac4c74c9b886a550263dc25f2ae50e862d083a098231ecc6b84bd981a2549a213c3cb084d2b6e28c970e94a31ad46c24a4b820a51423a1c1050e851c2e2d08ada862f1c2c386870f0e120c5a51fc7b32891287e3a49344941319dcb8a49eb8e5a565a080c77302012756a5e91b48f0704143c149d18e72535a4d4c69d28b1268e397928a933b1a3ca3645cd8e5e17324ccd6872ce126563a3944a931f1d1cafb498d878657fa4c4c0372a71260e63d8058905f099441740158b32458a006c68d2ce5001e009845b0506)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3b02004c4290d962e2c00481f703a215043de87b112fa52ac7c582d1218d07de00486cb012207dc218c5af0f790966b1b854f0a32156a004c42902de1b2c5c581cf0bbe0f342b6807b08a64d0425094ab04b20022078c0f10a1110a604881c2873f07b429e81f2838f1c246844091873e071c04881df19950e7e0d4839e87e316b409d853f2f0615b21cfc19f012241747a08f6d21a90c667a08fc91f060c647f9439d9ffa3d5218cc47911bd0c1e8658e8f1e310acea5a83df0cb23cb210bc1db042701ac785417f81d234b2048c17f0122077c2ef87550c4254ec063417f833e0694365817f03eb1d543de417f8d9607d465282b3073e078c1de81750aba05fc26a844d085210bc0d48fb52cae1efc7d583b9076e0c1a0bfc1f50d961efc3c787bd0f4e5ae4159839d03b60e7c0f1817502fe06a476c83b90632085c22d955f0c1201dc3258649042614746bd85f30a6a09cc9c74217877a0fc422685350ba6085c21843f18aba5774183c3071f110c6636587bf2a7611fc68c84a508a60fc42b6963713aa35aca03800909ca0c6478d4d6b9ad613947a8831986323c4a6b5cf39224a3dec6b5913293ab55dcbaf91a323963e240048f510d9a0d42088c1111e1907d6159929f03ea275465fc5ad09a907d629d854103e9275615986cb03521ef42d787b112fa52ac7ad42b388ae1b2c7b185ad05650c661ef8f6d1e4d0ace2b6953b0f7a1efc03b8e3b0f1a1e3c59584290a6a4d9415981a9197d0ace364877913aa52f4abb8d7b05660c627b1c6cb1a953c6e78d8fdb1ec63e9cabd928d11bd366e6cd859b0b322f9a790c8df0066200c40387df05a60b441ef93a71e413d4678d90d11ec635ac8614e1d810e3872069cff91ea23e4c8119027204a010c0198155095e034a7dad64d12fa19b47da4ffda96a0f7c9228f2c9eaf0b441ef8b3b21ca440c2ed90709eab3d649228f1481a7034c7a89027205a3d5493f4f139eae49147894f6d85a20f7c32c8f6c9fdb44e48a690d69f834ccc22990631d5539461e08bbe96b72da4bb18b5a9a8b43d48508fc120f639447f64d419a8235127fccff91ffe1b347fe507d81e254ca83bc6d30d6a4592746cf1d07be3cb26a2d5011a8936c62538683043636c25c5c0f11a592d1e7468b8b168d08b611685f2a0cb419484e507582a605347c75073888210ec88d506d82a605647db50699cfe1a12833c0d101ae3bfa832c3371fd1418e25086ab266612942378410815b02b47ce90458d5e0adc342503f86ce1fe46244d259a4a436280ec3db216d406e38687210e3e373a773cff71fba1b347f74d25a11e17ec86240d39a4a3b9a004d0c70012034c7bd501986720cdc8704feb8b263f62004c009218d3d1678e8f450d9a3cea7f1cfa91f9a1b347e242c385864d2a7eccfd9226d3f7e1db8dfa9fb34354366914a9fab52ac89b4fd19f2e0f7c7db4f61a78250026d3cda71ec13f0e8d7902e86330c649a54fbb8d961efa7dac4a1285211b422989d507de134a10cc1ef009603047ce872504321a122f6c31b0e49124635385ed2d0a0ad424840099fd643cc84f8f7b029e00222e2cfa70b8a3f6a7d2d479093f19ac33d849e9f4319ac33d84a69f3b1c8438f8fba8ea70a4c32845c5a16617148454009866e002228ed4230d8a1d4caa9840d0c2600aca97851c9b0f0be4194451d8a3a361a7ccd6a313320f7486e4f119e223e2268ccd1909413e5615f92c29e1b3c347ce906704d642d27c5cf390cb23dea788c9991e2243ca7c4cfb520a13dc607a97509c1301647048e0502b22622481c8fd0d16240c3c34e9fa08a393c74f8dfe9a83189c30f8d409e5f3cbc7b842c385660b0a596c33320b51db61b38cb08ed71abc25246f78ed61bdc3b6419baa7e54f40cd46d785a22cb2198c6d706622e52162c2c52ae91b5e36b8f889e233c44b514f5ba07e3e2c7ad4f118d9a3c427c5c3df07ba436a150c2a10cb13e2687b907d061a3f0a36bc6d71b4e3cce76d82d10c4e2d0271acfa11e65369e7d290af061a41a247ed79d2c82369a3f3c1530fcd09ee47e827b05724d2c39247e5a606116c7d5405580aa1f947cc40e19c6a03827b8cf711f12053c7ca4f1187ba0f7c86f4f0d9f3a3e2a71ac0dd1e19038678680e101b23c426c3c0252c912cf6365864106660d466c39134860f2cf47914217a55e46b410b8351060d361e2dc91469a33115c65f4aeb95d638d459d4b3d85a22cb459e8b4116621d2468c43339b0e2c5c30f8b1286630cc486d8fe3066e425a198c3331fbe0cc47ea433386660ce48484d878c4e361a7ddc1191b31174e2e992b89f6b40ac366905a9f5b29f457b8aa705a20dd48594fab8c92190413f96c29f4712d48754d2581ba3492773cee71a493e861ef83dd1f553cbe0a98f2e9dcf03847734f9d84de099c136811120e53e6e16886589f1704447c54f998baa1c92088c25d02223aca7c5c26904e241b2728c30d0b8933a67288ce89efb00cca7d46d78d961b5a695c0df1a553dc60aa815302963f427b0cf611f493d9e79d819d1ef93cae8018f1d12f64302790cf2b01363c827b0d0af1fb217148444f199eca491478e4f0d9e1a035c06f8f189e1b3c3406d902695bf13a42728ade9e673ccc7d04f5ba15e0f6c85c4f559d461fb2799c3db1f453cbe0ac814d1f153c8e86885b9218d3c7e1df8a889a57) (ReplayFast.packedGroup 6 0x3be365806908b6557c0b8851f2a060acc71d80ef09d20952204c409219511f68fe917308fa031a159c0692abe05c422d851f2a060aca28fd70700d10cc61f58435083d0c1e806954d1e6d0ace23f80ef856603bc8178f1501b20cc2077c0ef01160f7c796814720110ace290853901c20954198851f03d60c1c16882b28a3f01ac71a851f1fb914860708255066216e498a451f9e3a102480142559e763fbc82990cb04aa404228ec879083d102e2ad871d11e50cc67cb8f1520020cc47e941f5a09a0ecc8e441878b2e2b2a077cfdd08163c72048cf2f030e414c8178f97207a3c548008fd31c4209b402287e11d7a1fe4825952b1bf101a625e806903ea1b2c6a585ad08ae00246fe95032a76142c249847f0ada05940b88149276a4bc4ab084df0aba06b42c88091098a03bc0e3968511fa240c3458787121222bc0fe90771fa20f7c7908fe083eb01a425e80090d96115ca9d850b092611fc2b6816502e205246a584ab2ac2540c6fe81f5073b0e7478c41f588fe4ed43658097098a03bc19981c72d0903be86c8ff720c23f3406e8f2080d300240dc81c10d9600240778f4503ea06fc7f180330a7a3fb429f8fc301c2054c7e185b9219601a489d41f58012070425e80091e8a06b40dc81f4897b0024258c6cb01dd124602487d100be209443683eb282e107a034c26f0d9a449ca0f87e105a20f7477e9507222201a4729414784aa051a205d003028f1b2c07f94d110061f7c193847f2a66140407484ab028d095607f94d110061f7c168950683eb3f0c72982551dce053407f813310061f7c0fa950684ab3b9c0a680ff04aa04ca204c8df04ab13a412a433191be4a34aa6425981fe53420bfc46d2f31025e264817e801300240b28259012e0cc212cc00901a70594a6e400980124de404b80d32abe05c468340d381a6096215ac29f0775096604b8fd88227145c8bd40d38012510c22b95030d96044c04b80092a76352c255932701a5051ea908f648227025c365845703864db400484ab2a16034a04bc0970d963b64b5b953b0012311c2e886cb0b9e19041998dba812f002436580970ef6145c3de870b2dce16848c0851f194a063c52d83ce812f00249bc86cb0f7a044caa58755028e002412c81a92a761b2c3de87791db232943df96b707621e3c7ad809714122b7a12cc0090d961ef4089814704b2116caaf8bdb00ee018c0b581710c92070c36282b528450d4e180835c856b14cc36587bd2a9654ec3bc8ed9194a1efc8e083b107721e3c9a5824f011a52a460e8f5b09ca2bdc53e8acd28a62aea12cc6cb1db25adc78841138d961ef476c81470f521e9c65287bf0f1e00240898779077254ec3aa8dfb0762025c0e1824f011a5adc365825908b6557c5ed807700c6102432484bd1f5a0ad46e9853510fa0f3a15ac4e50eaa1de46bd855b183a4d2c3028d451b4e165c780852115f909661dc953b1bf600241d880970386093c1a9825882271d543bc81650225096600483b92d6e1b2c12c82b51f1212c47ab8f2286a7102c9c08490856b2cf4596414780121b2c22b8ed90f7a1de43aa856d2a76352c03b816b02de38ec0b885ab0d9211b465287bf07620ee43c7809711e61a140e18b2b056a4efc21793650be20ccc82d8f5721a5044e0898353028d132e3168aef15f5000e06d800289431ad42d242bd82b60af2247c73b1be11206346848088eb097cadb42a38d860a8a17dc70b05f5109e2d48426886311d456d441d8e7a1832092c03302490fc606b841c86a31cb45174219820a3792069c0d3036206d418c40d39f063fcc069905d0352548480a41f585a2432a004c1f5001205c4aaf856d08ae3f620fac0090d961efc1db96b6821b385c4428e2c81a73d0486a8f9b1f05022e1ef8fe0801300240da808b1a0d02462d683f103dd022e7dd800903760434045878d0f1e1ddc00481b50122177c3aa80d3015a53bc7d2846d2f32524c36490450a7e14d410c40d38bbe04340488009036a022c3c686cb114604ec29f955f0ada577422987e503ea0ee47998f2301a507d61a8905a821b1b2c21840ad87720d0a045c009036a115cb8b800903761b2c22b936d0b5a02440f7808b0d96115c9b684c50996012c763848f277e1e343c78777015a3e7426083b1053a08448de85f3271e043476d8f57199904368598fa720d60c342e2400989420244b48810d03ea17ac7f58009085305acaaf41f59f7604362f581f51f824ccc250800902d604343ac955f1d2a35048a5410d801210a41db962b021a00840af816b2a7615b4226855b0b5a031a0fac78d001205acaaf85eb0d9607d46ce87771fbd10a600481b10a3a12842f5809108523f5228ec0090362002404885d3009a14722e9c0910d96228c3de44a18bd600240b591db094114760838dcb0a821b2c0af8105076e14742e945eb80ba00222e9c15f0a6e041418d8ef30e4914763dd877911460134083815f0a6e372c2f644798b5e48da214c5ad09aa14fc0f740e58eaa59aa004c091001203940e1816f0663557c7ec4255a51a0c9a004c6cb00120954aa587bc84ab10a407280090b5a05bc0e994e709a90396214816f29b90026214816f2abe1b2c6528b8b001207540e981cd01ca177c3aa94230f62031c334897d004a008cb2b85eb0f7e557c1db83b90ada08ec03d84ef04aa52ac19841f78296)) (q (ReplayFast.packedGroup 6 0x1afcb02449984da1262089c1130b652ace6848aa106de2aca78cc6c30d0a12fc3784f1389920322788d70b2d7533a667490129e1b008c00c8021052e37aa785d09920323f92522c49714893c0637994250de13b2e21a843f1d953bf63ae835e9dcf39fc8f6823c9db71d1ca3087689b1f33e4b6e4977886e25da66ecc2119ba313c6c74e1d8e96387276cc033006e3ef276acae90b2e1db2769c1e904253b46b0d85990b362ba48b9876c81c75bc481880e29c97155472581c69d83419c6b58f149abf166c2cc8d5e999b333479e44a989523ade33892ac9b47368c2cb8d749d4f51dc8fe91731d3325f4b8097289d2b1bc437986bf2ded12a637986a30952555c1644403a67a100c12d4e6b8e46155a70ec74919b137563ae84ee98eb4e0ca7491d925ad0b1e15b82c70d0931b67818c2098c300b46e997ac986b154c0288dd48aab1c243878554986738746198c6c8aa32e541ba8bb8821304242a8476d98c21e3c3b64743986a31d22f4c5e90e8537c66f88cfa9a331d7468c44cd818e0a742664e6796a616645a74d19828a4fac8f34977895e25da1d5c3c10755206e40d8d189caf0a4c6e944b98b2e12e2729cbff17760d045e74ba197962fec1a08bb68daf1b5c5d04c3386de30ca725d383130931863c78c6081e311440784e3589c23102715d45b04fe1a9c8344e1d86ce0dd465e4a7d9c3a137c3c88a7c9c3b1e448284dfd889656aa6fdc2230d2a0ab2475c8eb23dd31ae1c1910098cf0f4488c49918e8e0dd417583c128e226421acc06500c60e2c1ac4c459a02395a61ccc6b17920d0461c4c3598ce31141a08c349107220c964436b8e5e0daa6f4ce6b258135cea438c7e89bb012c02884dc9aa30b843754cc79672301c5cf8c091346300a574cae9186a0dbc63a4ae986ea31d41b38cc691d722ac48c8ae88bd717242f5444f89aa113c6ce4099a5a60262328c2f7065118e66f48650884b18e4212458b8e521d9201ec58b078200f447591d31aa1345668a8d729bf31af447a4df19aea35741a08cb49bcb47449e240c385d2030a6a8cd512cd936ee96691dd0d322cea212c4252d59369e394948b2789367633786770dd52b5e56b97049af7033caac426d84c609b48474d6ba0ce033c7ac42b5806247343e887fb0fbe5a0ca828309056935167ca82dc9a5b26fc9d78b009a3301641fc8eb69a130dd41b38ac69a0f3c7c545435386b20d741a987231c352b7e03c80710a1111be56f846e9333266454d4ca586420e2a637cca518dd33a67339000999b3c542dd8f3a994b33a46234c6f99d2415a634c63f0c7a01f2625d0010b6e405a623d05f0b6a414a4eac0f92b0a5a0a3a9c0f92b0a3122354ce1d293649fa115c77b08ee1d4c4ea421b8456086a116c6a904592f7686890cd0b6e40aa5edc47108ee14025c5c0752ea92dae082944e967b3b5482d4b2d8e661cc439a8c6895fb1d1c2b0935889231a64248408d8d0a02342984afba226443c2dd904095df1ca49db4ae58e8e50fc3b34adb8e561d9a4ecc77513b12b360c296a894fb2b3453e85b70b7244ba566d05520b216d48284acb89fe13f403e463184d618c255dc293005929f689985bb2279296e82e91410b6e4522517c77b247128262dd90fa93ab1a8c913499995222a241a08a8a92fb19bc33b86f0920701641fc8e771d1240c4582822891fb26647cc9036832319cc33581910dd5236e02c83f901623e8232bc5990cad23463a383c105d6591c8ad487dabb645bc45046578a1e195a413c171249502ce07680b2901b053407f8327251a04ca3f2cfe91fee17ec7eb47418d321d023e1c45b08ae1bba3a0c28b0e81137636184dc8f4f016422084351da11e3e1b7837518611b6e3e18dbe8d9b1cbc3968c6e89531a84254465388ca194a33fd2612b1d19a6025805109a9194e28791a88c5b44141ed91168c431b045b1460da25650f48534609828a0f4216dc2d905b601f2302c18505f517c61e08a8a8bdb1e1c32987848bd71dc43a6932b24a100ee2c583c10b32002c36d89130ae61f2401d45d38d4242ea254c4a90de1171628791ab2d8116969088785120248c48aa88d08a433404458451f8782236c8b7800a897b2f745b544b187861e8a252c913001512463488b3a88df2b942708af4873b0e74252442daaf64f3c1bd440b8c8654ec92a856c8013002436592d3189615b21cec46f2cd10ace8b9859284ab145c2c041479f0644ac89b84af063103be345920081c33e049228f3e80d31a2c8fb89be801300242588068812f01340a081e51b950246216859280d300240348091104e115c3658dfd0372025c0d68e451bba39840a38e2a812f01a40488827001206e4365845700b200dca3c86730cf614f429f81bf287211fc74c8ef91cc2385476980dd021e41cc0a98490812300240d686cb001201a42e8860908b63a9c72585cf22fa4c740df81c11d623a2473b8e451c2a42fc4064069801206e400481ad00d1022e336867f094501a625e8009038201a422d95030d96557c5ed814902e2059404b825509d20244159808b008a038412a84ed05a20b4c1ef89051e59025e365806908b6557c03b86490eb205945ed953b01de352ca9993650d8e1a9c1ce809708150e763658d4b2a7654cc034847f2abe12ac0b8839c81df00240e080ee881316bc9b042b39fba400c78e84091f51) (ReplayFast.packedGroup 6 0xdc7308ef91d12240c0fe8e05088220740b04075814601546d280010382025c38a8721035a3a9494092ab00ea0edc1c196b306c501d638a86730f6201643dc80751cc23be4744861b03fa1104023882b1bb1028e02a8da50382016414f80a30222049414080e32372398477c903103fa38142208396824b0ee433d80010e3e160402c83f90cd60242088c6170dd9028e02a80010e2a1c7c1d996b32db5025e46486171cb9015608885d500aa173c11d8309032207d473c88e9012e070472681ad0cf6000438f8581026e1e443df8593270611fc2e980a310361e9c317825b1c5e37fc72c8b190249096e02c83f910e2096c6d985b707e238f212dcf7d1c11044609b87910f72015404b81c1035a19ec000871f0b0219cc0c887bf00b20fe438a87210b9e2bac19483bb294a48b42e885d504b60a1c33586730dde000438a871f0e421c6c2e7870d0b26305423f8acb0192373c0b28dc910e1015604b81c1035a19ec000871f0b0219ac0c881370f221efc02c83f90e2a19f438d85cf0e1a0a7c1d982c900aa47240888e4d00b20fe42c9938308fe174c051881b0f4e18bc4828db30fcd025e0e081ad0cd6064400081370f221c5433e8add05921ee4ace835b07520f5404b8349079d0f5638a80010e3e19ac3398191026e1e443df86ef035a070438d901b1042156a1adc673077652941c14191826e0314000867b0e3e16047274137826e070474f8874826f000409b867b0e3e1c841ea8d1f1c7209fc2c081c10cfa19ac16486730e2a1eac77a9031217e399a09bcef51dbe16e47304001837200040c88281037e04da140c6e908aa0ee42c89256826f06b40e08001026e103c00082811b4a1c84194835b00b20fe47588a8518650d6e00081910c2e0a0470a85d50ba221a472081ad03821b443d38dd100b20fe48f095bb1b9639846ee8a851ad63dc209bc2810002369407181c10e2a19cc39083ad237204dc3d6835b1cf504de00082811b4a038c16c81ad075a07040c8857f026e0f3c4e08a3e826f07040d6857f075a000475682d9026d15fe38a871f0e421c6c38681eb03d2373a09bc0010322185c1408ee91d5a06b40e083cf23c256ec6e5813715963a42140c191000206fc0e081ad0afe0edc140457fa502186c6d286170da201641fc85cf0ba211545828a850afe35f2140d2810e2a1c8438d83832d660d8c80d84c903d603220c8c1b9000219cc335828107721e440c894bb2abe1bac205428180020a040df8da50dda3b9439083290ce619ac6c046ed8b9e1744464950f29750a060d681c1000206fc38a872105024a043db830907663a9437695430a7a0d8a3f3cdc71b8a37040fe87e68ddb01641fc867b0cd606b40e081bf1c1a02442b78e770dda2754a488e2e8f6f4a0414087150ce61c8438d866b29b60e0cb59901b06c63aec37594f48c3703cc22b8de0881f1c5438d853d27064f6480d412782e233c2075c28527a900060df800101d606840db8e4526f103ae07580010f220edcb5b887481d70004075812701d60004207861b038206b4765461b800219cc33581710f7e1f0c2b6440f8382376c093d38311d103ae3448001881e3c8471b86d10f6e07040dc8e4d1c1a06b43c88059006e19f439085cf1d761efc1d28eb90b2611fc27e84ff01d63b2c0fa8eb30c5e017c3e888610fbe37340938e591b8e00046ff41278f6e016471990291c06149470840eb9c9a383402c83f90cfa173c3358add01d60b245758309024e097473c807d06fe186a765c67d0e4219ac1648eca9c6f1e44339866b0dde1efa6e6cdcd2a9a38da790c40f0f220314772ceb91c9d3b2e194867d0e423aec95e4eb98ce63aeca4487b893ab020c4ea46eda9d637fa207c6730cd6103c3768eac881f06e42e885cf081e1902071c7210652038a756c05907f22a146bf96f09d4b0a0438a871f0e421c6c38693f727b2373a6c0c6eb01c535fe2e785d11b0235fa74fcadd1bb5064603c81910c8501d694182df00ea064273dce7b027d35fe2e785d11afd3a4602c85cf15ce2c0c2008b169d0f0a049ea4e7b87563ae2722c7150e363912728c67d0b9e19ac164929b167539160ea81d120353906720827104ca39ea720cead04c63a1a159c2b32e9923a602c83f90e2a1c7c38d85cf0baa1c3447480549c2301641fc80f90fce3a7a702c15302b238126edc67d0cd60b2402c83f90b9e39426ecce611c2a1f9c7224dd1a50218ba6e4c5b71d4a0f7c74841518f6e05440b38ee31ce63bbc713803f100e578a56ec05907f21c5438f871b0b9e1c3413e831d00a921c602c8e111dca39047658dd8824f016401b88710f6e1f443ef8127014e0fc456e412780b20fe46e48db31b8237440938dda9c9b07f472680d91b8d3b2e29282769c9f01641fc867b0cd6393a73bd5251b8d26de02c83f90cd6175413e939481d719f433589b701d5386618f97128f6f3b2c02c43979cee0e5c74441518f6e0542051ce1901463962706ce0d2a352c6602c83f916313c7e7768ed70b72396a727c791012138660ae815b1c9d054672c81511c310b1603380610a150236162808c9e3715845e14e51960a42fc59d4d879ca22f8a129d2f51b0e094a780c6c11e013a662388e989cbf3b3c54c4d098d861324acd86f0971733841df8d208c9719045c5864b1b0a116472f45318a62361c14e44a98952))) (q (q (ReplayFast.packedGroup 6 0x11fc86790cb2e9a344c255882f21891e7602387d5283e111c862853f219d020606b908f008e436404080b70fda20a41208243067234947ee853f219e056c6ac4443837e3ea20d0d003034243521a7c27101350d160b8955e862f110c21b82c7a19e14e486241079d3a056c0ac814d02a6433c85b8fdd1f522694083834f068a0c5c29b823681db125422896311d3a03b424a8451058e1e723d3c0d124fd1e76127869d2b8d1c963518000889f13e422744b389663dbc87a84af21d912ce2598f69095a3daa259c4b31f451c862dd90fc8e3f16e42db90f08e373d0c78a85b71e791c566478c3e8e271b1c90e8239242e5dfa386c6991a991bbe34b8b2d23b9010e040803100851bb67af83371e951b865e18851177d1b4e494837907c51b4620c862327d90a9e34c930d2bca0a9a33dc04d25bd1206240867a822757442c68112883b1a3c1688839115e1072366d2c91a9a22b432a926124b1045e319903b04e6045a304c1f30c1207ba344c39116d91a1628b847b23f919f62d8807e8cf71ad4347828b129a0b44466899d07c21b4c1f28269088a05641f846738a1e032e2cc8c44812b4d9c04a80ca8cd71d34bd446638d7e18ccbaf44e1a5f215ca25ed4ab097a13845f6464585be4322318c72f06ea3b6a20ec99d043a1072317c2f1172915ee1d5857a8c370a5c55d40b981aa12bc05c46178e525232303c6351f95175622d8d9d1581136636184d88ba30f4410945cf999236841a08d0c8b3b1a7463486ea8aff36f4afd802c8af72ef41df8bd08ad71a5c3488d388a932ec42bd8c088a873c246034095812a08e228ecc2f0682315214ac295050d00060008f0c89d7000477344d780023c62266c0011c55130600084cc858f0004163422b800208aa24fc0011a89120e0008a2e88ab00045b5408d80020232059c001016510fe0008f9485870004161441f80023a0a207c0011ce9093e000824e880f000433144038002274a1eac00118390f3e0008606872f00046f5435b800215221a6c00125dd0b2600095a085770004260428780021b82140c001149509ae000883e84b70004479410b8002042a12bc00123e908fe0008542847700048e0423980021a1211bc0010e4908962ce88ea835f2f045f78bad06822f920a1c143186906568e897b2832323bc70f41898e521ccc6c841678c9a224a0aac0010d8619c4341815482c319c433c86ea82ab342426b4151a78a4ebc9dd8d32827f263467341378e920ddc31287668253335c6dc41258e92044208ac3c115a1044635996f4821f0dbc61040c58e8e1c4a055d1c70805028e56b84d481331b9c04c4097813a35aa03ac7471c39017e39486cc80b347cc08a88d28087010c75a405580663af2009c0350c61000e39b879c8003000403380630ada000a000c05f0362000c000818900aa017c0b780590e2a19cc38f866b2a764e0c2b6898529ba1f0c7668ed724ca004c71f87f3036a37d4722834c80ab00043448eef00be01641fc867b0cd601540d784a71bae41f405184831dad01560008eef00be05bc02c83f90ce619ec2e78e0f2a764e0c2b68d7f130a115c766849f1dae028c4c184e909d613840888d951842358c0aa8303158216ac09f400380be000402c83f9000606d47d0400380be06c400080031dde0164771843f006e383c03a852502ae025c0928dd709063b5c02a86e91d26043c05580d915ba5364511856a8007017c0d8861500023b8c02c85cf0ba2383c2928157024a375c02a80c52a1e3b5c7498483000634bc11c8267076e5d9c69a4125836a017e000805f1cb5038e2ed8a4080bf017c11f80510f4e01340b3804f0082000402c80371c4e3a147668eef029a09941f585fb0a3a1f1a055c00100b20fe46bc8e5080bf000472d81fd00be0164a9d9383196602ac03e898508ae3b3476b8f1f00920fac29e8e27029a038c088c04900b200047778441006e0fe427084831936375c43c87c704de09ac11b8e93057639ca071c0011dde396c0fe88e900b21104000803707f235e4739840504d64cd2055c059000232cc7778441006e17442ea814902d605c40b28e0f1d52389c07b82711a220cac19b82571d09017e02c83f90002017c23f85cf024a531c77881110baa396c77181fd02b616dc77686d11d9a012407185251c1e236c0558d99044a03d4094823b02a1038e00080591afe2624374826f1d25017e0008125298e044402c87150e3e396c77185b71dda1b4409b81610772017c2928e0f01c6155a02fc0590002531c72d8ee30b6e3bb43688ecd07d601240ad81fd1de2110401b83f91afe1ba4749826f00be21842038d79136e473a0b0c0010b9e396c77185b700b205842b084011b5a4dbc0c48d9682c301640008125298e396c77185b71dda1b4476683eb0092056c0fe8ef1088200dc6bf86e91d2609bc02f886d10c2101c2b58619083d04de00085d10b9e531c72d8ee30b6e3bb43688ecd0092056c0fe8059006e1c5438f80971a8214942b085571c1e18c40af83251ce5049608880011ddd04460008111018a3bc2088c001298d038e1db815e814717442e78d411a8606546a340978b9e174469840758ba2173c320800100b23b8c7778e0f0a4a35fa02acef10003000403180670ada1914000c1bf037219ec000871f0b0201546d28075012e17442ea886901460a0472740a380b2) (ReplayFast.packedGroup 6 0xfc1328fa920de034c84740818046433ca0e85bb205d01ee01190cf283a40bc040800f1eca01ec063880710f603b468990c1218a326c25594ee80f7008c867941d205e16ec03d90ca82bf078403940c780ee3f74a0e80c7205d00de03b8fdd283a40bc4018037018f237c12c81a31f5102062dd90ca806f50748178f1d1006008c86780771fba003c7b285b721ae07840f59003217a020402a4023a83a40bc03b8fdd029a003c7b28023219616e486b81e103d6400c85e80ff006e200c098879d1e3a020604183bf1bde057c4084037a1aa00dc0de80370fbe003c7b2941d205e008c86585b921ae07842ac8f2a806f203c3fb87df00ee3f740078f65283a40bc01190cb0b72435c0f0900301fe15747d4808f18921cec3ce8f1d010638844bd931102f9008ea0e800f1eca00dc678816b02e242dc1098fa900ee3f740078f65283a40bc0ef900321aa008c689847f092e3c74193815f0fc1008e0078f6501d201dc7ee941d205e00dc74e88df110a20244018309061a20b43ef906f010209cc11e82351cfe423c1368023040a0cdc1228d250bc60aec0634077a83a40bc0078f6503ce435c03b800f1eca507481781e721ae00dc0b28cf12151003e00780398072400a0a9c1531021068618d823682bf50748178153900a0962007d41d205e2f643f68805001e09647ee40d3864a09cc040c29f0582541c78e400f83b2003a03bc5b7219d003e007941d205e2f643f687f91f52054cb41830900ee0e1c1094077a83a40bc0f490d70b7216dc86580d3219d003ea0e902f010e2f64007908f00ee41bc3f6882904be081c121875103b21fac40787ed0ff250748178e9b1d2e3ea40a980f9011e5a0ca95817b02fa143c47283bf2ca501dea0e902f17b21fac40787ed0ff2021c10e80771f52054c07c808f2d0605ec175873b06ce0efc1f0962d061d01de192832b02be3f7419b90b702d2381a007d08f283a40bc5ec87ed1052201463d906f00aa3f740d08077001e03e41208fa9010212620d0d41d205e2f643f6880500aa3f744148c7b20de054c0ac8fa9216e0206190815e80ef50748178bd90fd6203c04387ed1052423c63d906f02fa05ec40280551fba1f7c3fc8175016a01dc1de81f30b2a084c1ed838f063a057c7d4808f2d06143c39d90d5061e07044208f1d246249d41934077a83a40bc5ec87ed100a01547ee8829211e31ec83790bd00ee12643f88209041650748178bd90fd6203c3ef808702f643541c981c110b63c7441c832706ae541a03bc163069222f202ac14d27f900dea0e87c3006e433c02a90030392078c81780738b6e435a01bc03700aa068201bc0370a72435c03b902f0b72085a02ad38301020d9486780551fba507481785b70f59015602a847f219e507481780730fbe0c9c78e8037058e01ee24b90d480e7507481788030579015601b808104ba01cc03d941d205e05643ce8f1d00aa435c0d5902f01ae00c40298f650b72432c28184ab2a8a1fb43f587d521aa06fca018fa9218203e4aae405583ee015486a41f78f3a3c74a0e902f006e097468981e721963f7418b942a80ab5074817879d1e3a00c40408159006e0d940298f6500aa1edc7698fdc80ab3d9402981bf1f52015425584c3248a139c865405584ba01cc03d85032196015422290c121b2258431b91ca8357344c8544037806e5082021c04904ba01cc03d809b239a436421c8435086e433c86090cb1d5618fc28540378356400c01b90c501020d9412e807700e601ec0fc879d1e3a010c7b281f7219610dca1583391fb907de03d806500e601dc12e8081218a00dc0d590030f3a3c7486a80431eca035c024850b03ee436413f8c6920de110c21c8435219e3aac860444381ae00c40ac91cd0ff654ac22141f7810207e41b2825d0876084c0df81e503ed010e06b803102b2010c25a90ca808710dc02144b58092140c255927f0fda1f5443987e6835706ac86a4217a9ba432a0d5c217218a06ac25a94208fcf10d486791db218112d678e84b521ae078c3f344b59fba1f9c0ef8f65096a55143f688051cde069c7d447e783f21f0e04083650425085e0408365283a085a3d6ced321ad0ce60f28212806f4354a1080371e3a11fc86280490102097403b807b02b2035c19c90cb0926430421a898907e2400c0d3856d2ee90ce68628049086e0fc4a1690030fd21eb4aa285b906723d923d6d0c51d1e12b419c4037a18a020424b849b21964304a0e902f02b2037c3d68049087a00dc12e87c710f25032040c79d01011eb625594ef1d1d1e760e090d4858f432c2dc85bb21ae14e486741a38346400a076ce71277e1b0c0764081a16e5074817827d20de00d4039807b00ee364c8478047050a436478e80810f3a1eb486b81e903c607ac7ee90031eca1edc223843b058d1ede06b825d00e601ec3e3942b07e21fa4865847f2a8a12ac28147ada83a40bc2db9383219d07de7ee81f71f511e763ce902e8673078486b4081a17a50748178f1d01ae09f4837803500e601ec03b8d93211e081c023828521b209740408fdd029a0ce41208819105a1f1c40484470882545486790c10ab23ea2040d41d205e3c74040879d82a63ea40ecc1bf21a9020612e807300f601dc6c9828504fa41bc8478207006a507481790bd01023d940ec900303ce435c06b90d90f3a1f8419385b70b72)) (q (ReplayFast.packedGroup 6 0xf84487915c805300ac01496c9040a01cc5b38b5d22ba241c44d973116c101ce0158205042a2d02015c0292d92081468d8205179a1d2c1b78ced120e226c8af8bc28053081cb6485471ca6309a012c01f004a00a4015829d00e5081e05980e18f664bc2059c15f0166151c1d88ba1184102ce10286c925e25e145b180b3042e3c0a059c6cb02be0b7c97882070b621b243bc80e10686086411587b52b5a02cc65f422b86861b2c2118ec71986093ca9d879117b908661a18201049e330c6fe8c0e81c31b2c0af80e10f224bc2070c6cb02be0b7caa592f10d92081c2d88547043208ac11b81ff0402074c0e78e4b01c254cc6fe95b481c31b2c2558cc309aa52b407090c6846f00245ee422b8a0a1904b7b82510e7a1a94bbe8cbf1e464e3c0e98a7c8433057caa585b10a8e523c90e842f276a11a497a824d07e65b2c99f93b308b22f740e98cbe81c313a46a080e0842f1b2c1c88b3728a62f0a103c755040a081c36485b1245a54c41de821728a60dbc16883e110ce226cb988bc2842f16c4364922d040e0814598821586822cda108c3b71745082e1df92a6840f2d0436485b10d96057c10383b71746151c1c183b1040a0b441b3820b0f4a0b7c5e683bf2159082e10283670b6254c41de92a71799081e3d58709253108162d8854703ee057c1038c21040a4bc41c88cba840f16c40fb815f040a19f42a38baf07222ee2102c58f1599071e36481f702be1aac3bc846d0472151c10a81f70d922d8c2a381c717722ebc2b08baf17421cb40588bb52c1a2cba0e3c1f702be16c42a381c724be137c1dc8bb717722ed45978baf0d1e287a0e3c5470d9207dc0af86ab0ef211b411c958b0b62058c3aa954b0182079410284f3098a156c0e395b50e46374c28d8519271e0844abb85911b6108160fb815f0d5611b491741f78eaa16c40cb85470bca2eea0cbc77f02be5b242a3954b077a2ea45dc8baf275e15844838901112a211444d9191032e2e54aed837528d62cbc4f586f7043a176c35183f90c2a17bc5d941978a8e25b43aa954b0b6204140fb8bb104320f3c8b98193032e244417c8c6083ef04143bf854702be5b245d48baf275e241c44d889517721584394954b077a143c29483f903ee1c043b28615276a5b7c5da8619176507de3948c8907662cba0ecc619263e0d943c1415f8b621b240af41bd85d618ba0aac46d02a9041e2d88106835704146f1823683471abc149823882c7012c028866916560b120afc7bf246d0556357823882671abc11c82971cad04c6351877b000208aa083c7bf00fd03b62d38b5881d31ddc2c88ec5059213d439f854f02a9034e2878461268503262cc88a9122e338c2b940c7921a17b204dc2d1012f0b7c00740818eba133c1ea407b95462b645e48a7b15a60dd445c40778c820ccc59e40738eee1a7c1cb40498d6a0f042409204807f00fc7b980491c323d22024c04d1e9600fc7b9806300ca0124195863506120e2a024c03f1ee6018c032838880872d0c007403f809e01347a586ed007e010c31a8f48808706ec77f803100a23de40318043012e012421d84391f0e557c7bf4049809e01347af8f4b029e00e407f81a51e99010e0d98f82807f00740328309007e3d7411a82c100ca0c2400e803f1eba08d4027804d0dda3d7c1318f4b029e01447bc80531dfe00c40218f492a2a201c15c800f01b2388c04d84351f0e56c47bb404386125c4a01fc30d1e9206fc7c1403984c60cdc68840378dba127a007d42100721e740ec80731e3a05d401b90cf001e041c7d480f900f63f7401f80430866115c8658f2b28561f8440280490261010e01b9323219d00fe03d8fdd1f5203e403990c11e3a020c01890d5008600fc0ba8037219e003c0838e9d216e020403b8f2b2a9a432c23f83fd018e1fb4408817d0ade061c2c9953b24fe1e4ca9985031eca1b0c12d40c7808a03e43fc88050faa31241b4813080ef1f8403b880500a902060218175006e433c22b845b089a432c86c90c51e5639f43f0407b806e433c0b2856d0a7a115ca0d40739e3a00dc86780731fba05948ed4073806e433c22983f9007e003c08395030ada3ea40b8901d00e501de81f87e080e703fc041813325d22214401850f0e761f7c40785292a0e05ecae788968087003c021403f801e00fc021c0d701a23c74a858f64807f076401b90cf001e041c7d4803301f2023c3fd803f21ae202c2dc8f652196012c074845701921314862950b1e3a09dc23f8043102e01f40b28fdc807f00fc7d4404984ba0cac1b69543216d00fe01b90cf0a7a00fa01bc1d90f3a3c7406b80730b2a15740078e971f5200dc2b097750a4e43542dd855f035a432c80184931e261144573840d2aa610547b283e9218a008c25584b70a025b8c58e80490b1e0ec41dc8b0d15b22a0c62696c080932b9c2c98b272da21a5c3058b28806f003c5818037007f205c7ee403780e6159c86a81ad2006023c01b854b0092431201bc79d1e3a035c0188073001e041c74e87fb239a09741bb90b7080e058c082838a804750d493f400fa83a40bc0078f650046433c01b815f200500de0078f650102432c074941d205e01ec78e80d7006200dc40787df0046433c03b8fdd029a011407f8083064e05ec23f8d13218a10e4af188070b6e473486b81eb0992569485e970108a20efc86c90c1109a) (q (ReplayFast.packedGroup 6 0x24743948749020200e498d893c8297012c01f806300a2019c25780f78b76081a071c04b007e018c028806506560e241b7821681ab028c33485ab00c6018403280670479028e03680d5077a2be4025805101461854b82847701c603dc5348a25146a4dbc4fd40f791421d1c0d189151226226c907876501ee15844fb91f3143903de4fe8a3b1e9e289a071c04b00a2028c4a7804f00ca019c0ae921d0c8d03560a783b70082283c50289b50762148c4f2404180da1a7c1db815d25a2019c00f84110036018c096804b007e01440278041009a038c06a84af11163fa484e911b20f2052c07b843d04be1f5c29282078ada44a2071c21901c505761db801d003e4ccc39e83b90b2258ca071c01f00ce1044968911d20fe0144893804b007e013c03280670c8e44ec11580e2829f01b4025803f077a013c026806500ce25fc8ce89171226232c0ae82071336053c524820f095e3fbc851833713ba0384323822914b1083e028804f009a419446e89dd01c229620a7c7c9077a0194033814f041e0864323420f80a2013cb928992829f1ca4465806d009600fc028804f0082013403280670bea1b4498586470fca053c1148921041e08ac89380d51d461f4c3f688231b7601b4025803f00a2013c84e86f3003a0a7c23a8e0b27ce0dec79b422b895e17ec851420f841e4fb2114c61911ba083e257913a840f0ef48ce891511361af4025803f00c601440328217040e29a41078a5701c20e22107ca470e621a44031806500ce17d43a686470de658e48cb89ef078e251a103c3bd0e8e081c3948ae50c2a1bcc1658d68840f01440278a4915b64c7c30a972514b10576036815d14d2083c0d18206841f013c026836506de0dd44ee89c305ee3bf20aec06d28ce0ef48ce89130f92057452b8729040e33b41ba8959076626ea103c6bd009600fc031806100a22b9410b86150de6492c119928282bb266c1de919d12261f2448a889b122e232c0368729040e057435e8ae50c2a083a0aec06d26160ef4368874d28ce175c025803f009a083c30a93ed0b1617fc257841b02ba3fbcbca8337045241fcaab911d045621bc2bc9339080908ae4008819251108a611493dd18f5083e030806505ba1bca103c3bd233a245444d806d009600fc031805100ca081c30a82330716083c10bd0f9095e43ba107c051009e18543b195172149081e03687290e9a012c01f804d0ece4fb42c585ff06ca12bc2ae8fef066e013c02682031dfa25b20efca07040e2852036c06d0efe077c3dc41f790ae494445289e883bf059c03bc5af125901b60b3821700da08ac3dc406d82ce01dc0fb87b300c6019c2b683b10eee16544ad80810af60edc3c883b903be26e403180670ada2bec0ef81f913ce01b44a9420380a2013438c8e6a83ef0ec40fb41df84061d1c3cf89151136077c8af4203989e27820fbc0770f661ddc1db878d00ca018c1c580670ada013c00c801f009a083c1e8407782ce07dc3de82372a2e018c030806500ce3b84571801f081a4c0c121858f0b52080c03b4243872216bc49e4241ade61d1c4cf40818032007c4e7808083ef1ef43558591046e2b8ca8b81f700ca0184033839d01620b9476481b527e908de03180610036007c03280670f7a2b8c7708a530ada288411b85910d560edc0fb838b137a04b42088cb8846f27e400f80671442103453793031485085e10b8236847b16b44a5423782ce1ef42d78946845716bc4a4421794d2085c52b82198d7e25aa10bc7b314da1d3410b8a0f125a289428391831469085e3d98a6d0d721d34028804b15f25c144fd8477146a5e1c512420f9dfa1c8c04041f7876e0074032873d03ed081e9838a0483ef0ee4b0a41df86ea0dbc4d541a38e521cb4513416f80a201342ae855282cf0144026813380c6019c2b68552823348742d940e180a2013c35f95ca81834a8c3c340b38d2e5d14a1d40ad8d6e4752055c4650df61c142cb84e080e7165c90c40718e8e51ec1aa402f805e5be40b28b7e805f4ed4aaf85370a361c74286870f276a116c90e82790eb21b1cb4a809311ce17d4038817102d605bc03984d309aa4e64654866f1b7a083c12d82530be65994055802f0bca07dc2c98215206e44042dc90f2805f13543dc8dab015a0ec40e183d10af605d401793931aae2ba2017c02f0a2102ae74a80ab07723312039c70f276a1d6436388e70bea01cca5094690dc61b7c37384150f5602ac3ca8ac50ba102ae2c98fc9224244ac7f9843507d6136a039c71d0e1e4ed4b328e3b08da1a9c389405f85be5874007400181c200a41d98029016216c496a82a316660fbcaa581df03ca1de401486a300021b2423681a315f218e40aa861b0a8e13d40558257040a153c05992f10f4a04cc0398ad5174630e43a1855d0ab2017c9d0811911e20b9c9be8b9c816718cc9574073840a2ccc2d882a30052153c96a83ef0892552c0ef81e5077a2be43bc86c902aa186c20b828908da095c0d186a300021d54a50813315aa15742ac938302320b0c38895770c2a01cc92c885b10b2232cb178c1b0ea217f40b38c2680e72f243a88bcf1b4e2f32014c5b10ef200a405992d50592030497887b32d92081c03983ba842b0dbc1b38ba2840f00a405985b125aa03043bc86c909a20a8c35092f12d92130494185d32a96490415840738a6206ec0df8b548057) (ReplayFast.packedGroup 6 0x510402687970b66131c25f801b076e04b40e183b10032259a026c0590d721e5c031804f003601342c783b7025a070c1dc89672ba2044c2c3859515f21c8c38b89cf06be0ef41b280771ad1012e01c806100962502030c03f076e0182040d18f0f35018603180650716545c0278203252501462cc93d280970184028804f00ce572c070804a807f00fc4d0404b8d8e142201fc08100b200743cb806300ca1ee41c580a306b20ef4071803f126603544a3403f92d2012c01f805900a201344b888651226022401d91d91469038e04080a306b224b41e3897481ab1cd417580d38e8e1592051c05901460f0c4b640a380ca018c040838b00b21e5c3dc8051009e028c5d189ab0e8e1ca410a959524e642548778767137a18542fd97251375028e02c804b0f2e1ee401f806500c602041c5801d009a1cd43c28901121a45543e6899b01130dd445090091fc20ebc1f140818102016404482f7009e013453484031dfa28ec1b28303144d020602c8089075202043a389ef0076100c51a408187520164040803b163d020604482f701a6545c027804d06be0d9405183a90102016406a89472db228d206ad5f907c61ca447a92730c9a1da42db8aee810301644f7872924e60202069c75d0111028e02c879707520352044c96d00b20ea43cb83d10756018c027804d00ca1ee41c48f0a8103457c4f340779d92265a01ec051009a25141de83c3010224d200ec089030606140b3859502ea016400e803d13d2215c51d403d8b2a00f44f880ef114a07dc4f688b7179203844e5403d8782217445585ad007900760b3808903c601dc01c806329ba028a00cc77700320074355823907720a72051c7770072018c0308051009a019403395b512b614242818081076e4a642c883810dd223f2044c1670b2a05d402c879700c60184027806500ce02240cd893f0232250492888a507622522044c59502ea01640c789370782215c4a4808924c2246c450894681134c5c4668933076a249203bc06300c2551a01ec577007a285202cc9a700b201dc01c80a30112013c02687550cf6080c3d483631331028e03194dc8113018c01c94dd00a201342d7855280ef016403b87b313420eb4028804d011216540994089811207e4496804b009a060c45140898072137c4a886990b8101de030803900ce14242d5816280db1a4c069405980b2018401c806725e2140c284806d0b22163426f806300ce15b4028804d0eaa2354a3285570b2a143449f807703be281450788b3258101de90c9231116201da036d2f100da00e403080670a12022446a8948811300e403080670a121b042818ae300ca0ee4999864705ba5d4a036c03909be018403392f10e161d54284923b11aa165449f806d116601de49e92c1128d01b6983893c80b30164036806300ee557c8a04077945a1584536406d80a2013cade860d14bd01660368a730072137c03b808914be0164533868b145a287c536405980b201b401c8a6d147a137c51685930ac213d40c38a1a8113014402780890c665c92044c03900c2013c033921d0a1101de02c8a3d00da29cc01c84df00c60144027804b00ca293c34892cd1212240445792311d86280c51696c114362be45338c9714be1b1c325860e80db016451e803909be0184028804f003e019c03685910a06280c162840d145a118434f83b702ba293c72a840110a6426c88d85fb243a297a036c01d00ca0ee41db933312ca08d44e48a4f0446420a02cc06d0b3e01b423b803900c60184032806709ba0164285406d8072018c030806500ce140c02cd185129500e603b89a7011201b401c807701c6018403282e31316003c2cc8ec9014625e402c83b91341028e03380b1075a25d401d89a10b22418a044c06d007201dc071806100ca02241718979001e49e47644089811225fc33485a712590226080829f00da00e403b80e30d1a012c01f806300a2013c0328b47014603dc22f84e30b2a3b7489380892cba18542fd89930c2225b419b8389042d022635a877111b2235c1c2915501120824a5197b324a209241e0882905210406036803900ee038c030806505ca0402071c0e3029629843bb8a670036006400e801f14161af42cd8943230628cc4ad929913f228849038b650ac61d3c2ae83bd0102275a0a5ca6700a2006c00c801d003e012c0718a0b168e250c2d285a31465038e33485ad128501de01c806d00ee052c0718a0c829701fc2d585af127501de036804b00a201dc5a341019d92003a071c6690b62250a01cc03900a2012c4bf8cbf125901061ac89da807300e402089a08147012c01f8051009a038a01cc03900da028a071d7971fd103564d383c112e9028e496818b009600fc02880a3168e168c4d3898b00760f0c4ba82fd12d9028e88884af221900e601c859502cd00e6036806500ce028c06a803902022b8c0718a150d3e38940ae864681c7028c06a8039020201b4020894914d22e0407189dc820329cc0208a1a81ef012c01f8051009e427425790a28073028c01c806300c20194033894b00a201b402580a301aa00e450d8b47007e01340eb81e3209e34ac07b84af1fde404412c88070fde549a07bc06300a2019c07b912680731c2c032806d00ce2b8c78080d500c60144027804b009a2354932893b209e34ac49f89410296449c7f790a3083207ec4a385c908ca))))) (q (q (q (ReplayFast.packedGroup 6 0xcec123420d85d6088c2878739106e21144ec830f0ec2354a08ec28b05d6088c34a850f0e721f543e387e11032091408e8249055a20dc4198877108a27648c8830f0732576c0bc8335048e178410683fb0f81091e2fc824684930864050424585160bac11186950e7227446f981790141090e3158d528433020c2358218848330040d582410451016e02d87d0848318541198d8916ea4ed492142338d2608ca11bcbe3180208dc11481ab12be258c11e83b1172508f6200869308c21ce48ee96751212241c9528887112a4e8c244959f04560884041844501b64a7211bc693045208ce111800283572f8c11481ab18021ce423084e910a506ae6008233046e08cc11e89ff1402143c1148739035635543489495259a5d9c372925d260e241c11083ff116622542de852b01be047c94241ab93fe2804287873907722dbc34a8223276206ac45d88c3118a0ffc1fd92310f96227c41d96c10ae614ac332846b023e04742df85bd01be13c49428891111e1f143ef82ed0fb2553c13082a8847b143c1148237047a0ee45b793b111764a9447b8d530e72171c3b985cd15e21984655423d846e35542878739259a5d9c4838895113614ac18686f71aa508de2b08d528467143c114873908c2214459085b510a508ae28784010a5e055c294422998e208a462b8d8918ca143c2eb8b210c2a4ed467e422998e215845d1421b8772017a10cc50f05160bacaec839882c71e4400740c98d6a11840b180c8842f1ef402f420f87722e0a104c7b30721077e2748c98838f0e445fa41978e5252149864071832e2f3c1db8bcd1e36065c5e7807117a20ee459881c717962e5c5e689a3178e0dd439782d10d1e1d54b068bc90d8a5d7c30a86f711ee23ec45787cd2e720f84b3b8bc0838f01c45e88755032e2f3c2f285af151501c65e68f1b179a065c5e78071038e2f04104874703be2f1ca348bc924a2245444d915b076e2e5a0efc1df00e21b2c0e38bc122ea2f141048bcd12e625bc5e1872b0e8e143c33993291a02064400e4209838e2f040ef91750b322f120efc1c7178201c40cb8bcf03be1ae45e4967928d2239c30a8bc7178a16642c886e083bf065c5e78bcd0e8e16442c78bc3177e5e1c5e241c7979a1d1c0e38bc50a0e2f0a0e3cbc3179a334448a889b0e8e457cb9883751752100c5cb407180e22f2c5e68f1b1cd101c65e68bcb038e17d430f8bc30e5a158412080710b2a16641de83ab178a2a2c0ef840318ea5b620e3cbc1179a2f2c5e4967911ce18545e2859904822f0a0cbcbcd032e2f2c3458bc328760d444838901113645540e38bd10e8e3344b3f919a838f2f340cb8bcb17860d445e4877f065e2a2a0cbc1c7032e2f120e3c20917a2083c0e38bc2841f2f348ae8c91177d071e3608bcd120e226cb988ba918e62a2a0cbcbcd041e241c44d81c7177e3c6c1048bd1179a1ca45918bc12742065c54541c784122f4410789012462241c44d8bc3179a5b04b988bc1038e2a2a104cbcd0e8e08245e297891785082610489130f92083e9d78bc28413145c5e68cd117825e4454542078e5a1d3c3b88657065a0c0a101c4e9143d07de125821a83bf051468c93831ba906ae39b92fd0a51068eb608d4f0159066e8a8885c802315d4008857282ff17c454f404f809e40d481985b5207105be3ae84548217042c0964133830a04ca0b3c7b30811056e395874707820bac1ba899111a257cca38814f02b6218c477822107c25e5406e862b2831058e23084e91d15057614582a6829f0bac1e086fd257500be217802e8297227447b863a81371b2c04d4019803206aa098c019026104ce00c8684823300642bf411180321672080c01918c1026600c809881ef006463440ef80320b6a003c019000d038e00c8be881c3006423d40d5803237b2051c01928ad022600c830080fb00646f3407780320d2a033c01915a9019600c8dd280c700646e14061803223fa016c0190059016600c807c809f1c7c39090f4809b3fc47e985bb1fdd012e7e388851fe1010621f83ba807f2b1c55e872d007e2b2436487790d9616ac2b080411586187c3a48ca32c1a23dc53c88cb115e1ab40888e31082e2ae40bf8b2b09ee096a020d2f111ce0e4201fc6cb0efe5e9201ec3bf175900e6a41952c803f1b0411c401d8a4216f200dc73315f9006600c805912da00745bb8a2500b2006401f801b0b22163c4b6801d078a2ddc5ef85631469007601f801d0762279a00ec059003200fc00d85910b1e25b41e1801d13c6158c4f4401d876200fa00dc019007e006c4e6803d076e26ac02c852313b5006e020805900321e5c00d838d07a1006e4c3803f076e25a401f83b106ce010400e803f0032012c0328063076e0e0400d812d00b21e5c01c801f00ce0f4ca8b87a31f6227a420684950a5a070a020c03f0032012c0328063076e0e041d88041009a26b41b390dc809b010401f801d077201645bb895d00b24accb8492610d621ae448d92690b2a529c4b58940808300fc1d883b7003201644d589cd1396148c020404b80b20f0c1e0803d8762272a00cc01d007e018403180392882012c02c804d0e9a1ae426f8019127e16640b780808033007401f806100c600e4a20804b00b201343bb84df0b2a494448c87cb003216442de855d127a24fc49c803d0ac5006602c804b007e018400e80630072) (ReplayFast.packedGroup 6 0xee40ad837506120264079811905be1ecc36096bb1e221c2438883bd198a1eac1d8816d20760f8487f807b10ce14f4af6889b06be0dac53c416d8ac22a4208cc0f301324ccc12791ea81c7282410740258e92046200fc15b06120e0c3ab94e329c20ee4b5b822302da238c3d986c1117e4a0c1a38c11003e038c01285030b224ccc19186130a9e50545484025850a538c941869f070653843bb84d709864adc0128e7f2b961034b65832282db088c18496b702b605b4a7194e107724934163800f0f224fd42d5850884470c24b5b815b07061d5c0b694e30772179472f928302c62f72107cd8b2079045e39e9333022e1ef20adca9f1522148c037406d80da01be1d8807080db30240368c0300de18546c682230d2a0a7cb378991059630346088cc680db0adc10782c907722e1c4ab895502b6189c03642c985920ee466342c987721ecc53f8b8117ea0d045ab42c78772397a162c2df1cbe003a161c2dd04250b0616f8543001d046630f8118857b0f0442f42bb878201c215bc3b91675007e4be8eb70d3e007a158c6cb05bd0aa69788af6854f4bc4658401788c2143c399801723ba05d44848907110e225424388c70a5500b6218802c85430d340f7429d8e521dd432791952a5900e6345803885331adc5cd429791722c520fdc4f503f5068608281a085230914584427f806a36ba13dc60114a909e66af8da284db3a642c441918e8e166428785070ac20c0c3968d010ce600741ed819084cb181c7fa42639dfa097e1be837f00b106462b1819084b70e0c88240158e9a005212bc7470a1e5cec5bc42538d962b7a128cf05061a3c5a127c6e91d0109361ba8c6484974bc462f41438d42128a00fc779003d03be077971c804f15ec63340218042009c3ae814284931ca448a891311361f248ae8e1e80870b7c0214247a0920a5c044835e848b1b64265424389ea4662120c41f04f50836338820c847b1cac578403f840a00fa0fbc29303ed041e3658106846f1dcc32b4129825236d2115c7b90eaa567205cc437017108a61f4965680b70b4c168805a84430f7c007409b853e026a10fc6c90999086e3658e3a843309fc2f395a72809083633c82b7049d07ee9f782868357117c35b868d110e22344578667090e12ec15080ac823f0dcc0fd83e282331acca37406d8e5e0f041ba899480cb0f0414595ee808315842e24035953e000e001803500da175c0328040810b13d436186a11aa24ada032c77d05920a6414d818309ea1b0c35085ad00ca0a8c08c854f060a05049238413166501062eb8003180200d4036808509ea1b0c23686a10f724adc3758283023e01042b08c28823f047ca6540419dd60102042c5911d8a153c2d682a280db300400185d71caa11fc10681ab07622e9c111850f0ee6021403988a9114e086441c848f06ea29ac690806d1905021650c8a171aea021467d42198446171c45488a7254a21148b48315061e4aec2928701061634820d5c3b90a1e175c72a8b7516a62e440398561246206ac1d88b68841b300410692cd1855083648092312d822fca0d5c3751082225c477946b0a52176c37b41258fb623bc8af411f8b5a5282042c2230d2a0214b37411d8b8e1e246798d6d0ec21f6a06dc7731add00d601a80db0f72017c1d6807081b71ef410d4035806a58740018c01006a047406d8b530f7a026a08ec035168a0bac0018c01006a036c1c685d71caa088c682883710ee21148b483130a4a175c1dd859100124334933908081b7175c72a847f19162e3c5158a6514c61a54042966f18410216037828b05d6143c2e38773059a0b3c03688c11b3e0ffc1fd88471082047441c91910fb6047c6fd92b30732091410c81770fc220a411b87c480db0b3c166806f0d2a0f641b995db023a216c1ff958c806b3004001806d153e30942eb8e550d224774042890d0f9a241c42289091196171c5d382eb0d0e1d1405480b10d5e002406d8067177a0a4c01a40db8b5a0024a3a8093082e307c0928c28810b1a446098bf280db0ee46154035877e0d9cb524003806a000c68183ad041900d610683ad006a08a410683b90006348c0d589f3053e27d411e4035800608341d68cee800708340d582290e72000c2ec806d120200d41dc91dd1aa900d60368901112e22040d580030bb608a411085d9006a0bac106829f0e72175c23086ef1802143c9de822b0a52121406d8447043e1f443ef9505013e0214ae6421f877229c2036cc01048608a40d5820d00060904918963f02f205dc17587390b8e1dcc28787db1e9e11842ed821f0bb200d414f85d7048e01b42948445113a22544438907277a1bbc06d950514e21f8443587c507da12b42fb8420848f08a40d582eb000617642ed820d048248c47a787390b8e1dcc28787db048611842eb875f0b6a121444389090dde36fa121c3b9041909061dc87390b8e34dc28785db0bb235548ee8907112a14a417587730a1e1f6c3af8d5280072f8c120865500050906120820d1176090c9d18c0084871e241dc8d54848308a41759191048609041c942438d26000e0018c0084830e346c34237848e1f62106c1ab04521ce42e38773046e30042878241140227fc5b78cef0d2a088c175828b0486083497186f5055a09bc08e82190142047c3f0831313a220a4423884102ee4a948c887db0bc2576c1fd87c50fb2)) (q (ReplayFast.packedGroup 6 0x32c111932f18bd032e1dc877708da087a046c3b70b220ac463293331d8a1ef2020c003076e1644355877722be466c30a80410196037c39e83b1266647ac07d8c650f7a11b45aa86c3011903ee00196bb01f61984651878a81f70ee407d40df80060ee415880df01f72acc014876c81bf165400187570cc2179463c4041a33618548af872d0ac2000c1db85910a1e3304b608041030e229c1fc84df052e58f4712810f187628c455840cba2be1cb41db85910d5611fc065846d01be225c458816d2cc24b0206fd19b22be1cb42b080030a1e48c42b986650cb6037c15889c5138e0a5c39e9333029622d420e8de881bf1cb42b083b90052000c10a8aa10c2a0ee40148003276a4bc455787b32c1a1e2a065c3650e5a000c1db85910a1e1dcc632878f019648c42b9865f0fb60b9cb628aa681971cb444b88b102da4b041fc84df154e58f4518401d8e5a15842878303044a1d1c2cc82370196340400e8159112e23bc26f80df02da5a04295919b07f210f407d812104e2491c3fd89b3239901ee03d8099876e026400f8b9e8133007c0018c0880f70ec40c88099076e01ec1428ba6823316b463740c98e92457a04cc2bb0ac501ee0c8807b02b6026408c869b0406032208cc5610006046204cc4610a1e0264a4e85950ae622b4930816282b701ec0c884610a1e19842b988ad24c2056c04c81638eae0ee43d988bf076e247c1de820b1745056e33080030ac2077c06481198f660edc48f92f116ca2a9a064c561003e08245b2891f25e22bd203dc3b700f5026661084e907720b440b1407b8322143c1dc80990b322de445589190232000c11984b1176649440648c2100f6335208cc09903222e8c2cc85630ac2081c9948257186d026604c8191003e046438a8ba30ac208245b2824b0ac22d943aa92f128ca1ffc618859518b60d0464c815b003e2b149994119832208cc0018119050a1ecc15388d5162d0a9e3d986c10e76000c34d850f0ee60ee400f807b26662b1415b82a7193a335414580da856f0adc23c8b1c856f4f2c42c92b300e10a160018c288233000c610809983220ee436584e901320b44142811902c72a6c014850105be058c863428585a200d41588bb301c60ec468b409983220a1404c8ba3023313a400f8c99041221fa04cc2d109d21b2c1dc801f00060e0c15b8099153600fc2d785011daa191204cc3b90232058c92b8098856f0b4427486cb07720d9c08c82df02c50466879811921650a160c88715000633841d882851a4106461d882b7076e007c5d189af136231042b0851d154a064462b8209123d0646287859907821d1c0c88303003a19cc750894d06ee0de427683f0858f16642f542b780062f7a158c03518fd0a5e01a8d7318e10a1614582d124b21f3c42d821d115e47ac30a888884e7020c3a9426b89da18a4367412381f24b14091424f87ba003a0aac6c902a9088e621800319ed01ee39e86a500f5007e8c1801e841f1b5c0018c6c82cf0b7c25e800e82b738d4621414f8006308200fc01f029e57d403283b907620edc5538931125e29dc55181132d9e2ac2089c28b0eea1adc27282d11a7a1a3c46c88e122da20d438187cd119a0e4cb09845f08c6119c1f282f505e65a9c19340658612059a00fc3b700ca2ca400f8ab480cb57d41db815b07620ee40a7859b233a244c8b6820b14ee2a8c03288cd154a05d4089420b80062a0caed8ad882b72bdc0ad8aa682cf2a6c00f8a86829f0ec40bf83bd0b1e5b9a0a0d115223216dc821403d807a01c2092c383220a3b448a440fd877a30b40a280fd075215ea07ec141027604b2079c3bd20ba332c1ed96392209038e1b3820a81b7172435d80da80f7198c301937280db1d643314025a93a0b7c63690d080070ec4038801f000601b401286c502ce01ec16895ed077a039203dc38d14622e82012c37500da000c00f829f00520bac3ba872f0eaa16bc2f2918300f60b44347802517d62fe46608c0480f730645fd8c070b921d24287812480db000c00f807b0682081403683b923062cd46608b3880db007c00183b900d901ee1dc8b3680db16bca4e8b3e80071cbc001874707720dd403782eb0a46264446883c1029e51c4383821d1082218c477831107c25e5407e80dd04de1854af091eb0ff616dc41e887d05ae263c59d400380060dd41dc830900da30042b0915f0dee1d143a4861523d64c0c10e827307f20ec42b0807b0e5e038c6878bc90b8a52c467d40e380f61cbca358849181a227c0b6406d80da3004478884301e60fe444c872f01c605b62b08eae81e7000c1ba872f2d96087418740e380f63032036c2eb00dd000e03d830900da007c0018c16813328a487c407ba306007a017c5ab0125007e0ad8375003e00bc2c7859102da2a4410490ff26f254ec81e92f103fa5d3487c85b908de441c34f86c103161bc4712853d0a7209ac2148fe121de3dcc4bb8fb6805f007c0178a9100f60dd42b083b905623b3c858407b801200be00f8375220a038c03d801f0772056c1ba87b31602158404c87b315020dd41848777270653746a584571c761b242d5846d005e13ac58d864923d60a5a071c07b003e056c1ba91050f662c042b080e326f243cc10788fd0b721ea488040e38f660ee404cce5f216101ee00f83b902b60dd403d91050f66190c205926501c643ca03dc2cb003e) (q (ReplayFast.packedGroup 6 0xeb403e80df0122090c0ab80e71d6d02460f9854d03d9018e0dc8062810b441c2dc903c80c70ea405b80632a7609f2031c183075a01f406f80b70d420ea41c1877d010a055c9c8872300c6024411c86bf239604241cf8244821304249c182c2816f060c03e80df08fe0ea41c1877d09fe125c27a848d016e07cc0fd8212816f0ea41c181830b2a08b405b822515d216943b640b7a01240f479680d701060c9c3f087dd100a1fa412c80b71fc256ec7b9422d87520e0c116877d181a30a4b0d8213052a09d408b8c0100ea4c6a13ec383048b0094732422d8eaa0f2c954418f8d8613e42ea8c6e827f09f4652400d8d1638040064115840644e2047c2eb06ea4c5c1f1808f062100b6116802c803b00745498115120248c48aa8599058e0b1466d8a9a803b007408a890122aa063c8b98a8f19a22a6a08ad3af278a2c0a00ec01d12261f2416693af159e00ec5fa8403131a2af200ec13f022a09143cb8ab700160072122c797048a0b2209fc5f1243e577c16793af1202464454785170b3e45cc6578175179204fc98b8ac308062aba167caff11ce2bb2166c7c9275e2b3c55483c112e104561668bf5022a2c2491193ae859b16640e2803b12262c92164c79702fe2a4c163c1c509490b1632d8799057b456454840c7915a031a15ac2b514e90ade0ba839a856b2ce43028427003d0ace3948b4085532cbc1e18b44854b2f544768c52832b0654476407b854a01ea081c36f02050a76966932504790a5e66992fa852725c4489842b24b645aa130d1711745088e10e815c82075d743a58729077e0bc4bad969b053a213c4328c59067e0f8c1f081032bc607f41309698838b483c3e485ec83270a5c5fa4161919e0b120abceb705c2058204bc207012d04a63998bd482031d542d4877902be00a4392848322e6552c149819303b60402092d3af17e9048e1749696812f088c04b40fd9fe603ce0a2914101e607440e281cf039a1ebc80a91171f06021c07e8fc902ae048c2b082a902520c2409242a9871a0f045c54123839e07443d781452c06048a079c1450276296c0f480f3222d04a607c92c52d05000e00181288457000c115415f8006057a083c003020d0a9e0018d14852f000c2e7428580060aca13fc0031ca509ee00185e884af000c15a424b80061b6a048c003012108de00196168467000cace4225800630f2111c0031685087e00190468423000c96d420f80064b82105c0031425082600187b8840f000c3df420380061eea0fbc0031471077e0018a36838f000c605419180062e920c3c00318c505b60018da082c7000c686415b80062ffa0acc0031775053e0018c268297000c5f84117800630aa087c003184503ee0018d7681d3000c6b040e38006321206fc0030b25036e0018be08197000c5c2409980062dca046c00318f901ee06c929c80df13e426c406d800616a4b0b406585fe5a2a021c2ff03ed01065d18b9d00e20d045ca403f80062a72017c0031f75009610a8550803f000c1dd401d80062c3c5888ad1131a2afa008c0030f76010a001c01d00220ee41db80030f66235401f8a8280070edc00180110772053c5a8400380220ee4036800316f601b4001802f0b222a6c00883b9003e2e0c00e80290b5e00942cb8b70805f00bc032806c805f01b400183b70d96007400883b9005216bc03f802f00822dc4107868d034501b61dc8011076e2d3400f8b4f003a08446608b4b005200fa020c01d00220ee400f81c7170500be00e80110772007c344401d876e004400e802f07722dea017c3b900062d3200ec099005e01bc1e0885d1156166400883b90a1e158c0058573122619948b68855076e2e8c5a486ab0b22007201fc3b9000629da017c01107722d12008c011076e2e740018bfc8023026403d83b90b220edc0178ba3002200fc037804118422a6c34782d10052038c0d18d672d7e32c2020cf1100820ef4b60926d2bb500fe1db8ba300de0ee401f8a9b00522fba020c7b30d8211e4154403f85d60a2c2e485972d82036c44188ad0d1e1d149308c212e92576a008c3b7005e2e8c04c803f185217d439d850f0b320b1c15e925105de0bb448b89151226232c247920f04f6004201fc09900f60edc0178ba30b2200fc13f806d0a3e0ec413f83b900820aec0054041922e244c952920f2d820102036c3b717460ec428f8bc8808333dcb5e8af2807f2e8c1dc83b126661ef401f806d0e7636dc5e482eb046d00fe1dc8745022e306a017c07b076e164404c86ab0772000c00e80410e8a1d2401782b1022e321a017c07b01321aac2c883b70006007402087490e96158401f873d26665aec04683b7077200bc00482df05a20e8a01fc07b01321aac2c883b70006007402087490e960ee40468029007e1ecc074403f805e00fc33083b90b560b7c36b90d0805f30ec0178c80811b01ec04c86ab0b220edc001801d00821d243a587450e5a158404680cb01be330461896bf18b9037e61d96bf1901032e5588cc1154d02363d985e52282165429e88d51fe622143298aa680831cb400185910a1e1aac02088f711e223e441c88af241e22643e596c102da0fe404680cb01be15cc8f292c081bf000c1db85910d560ee42ca80df248e3b1401484df15622ab416886270da9037e0018c5b293a317c14c964a81970edc2c8873d07624c0cb6596bb043a) (ReplayFast.packedGroup 6 0x1c048ad4039a7924e2200ec00d021e177c006810f003a0212015c3a9001b01c402d802b001a2a4a015c03f007216540158053151e1194543873509c2143c54840538b5600e604d8a75076600e404d8a750242014c543808f151e00bc01f8a870e6a24ac10b914f15360ef403d408f807e026c53a812100a6031c9309389120248c43ab9531077a215433282bc80a700fc3ab876f0cc2165c5479531077a0ecc543873505d64e241cd89070ae24eac54d4039813629d41d9805b25e22a3c09087570ef2003404d8a75007e0f9c01c820d0316085c12d8095077a16540298a93153601ee01f84650156467c0e280c709c205e40bb886510964984287851307260a344938a870f821fd40474039951e00fc27286b7153600e454986150c3e12e464a8a96803b007401f405b824200340158a9f007e0f0401d8aab0e6a0bac14985650e9a0a42015c09b076629d2006c03f018204843ab8123007e00aca0989012322241c4228df7121a1f3448488af110e1a2c175873506121dec04d8a75125600349a3885502ea0a2432e8665023e016c54692790162163405b858704a6096438780618216070a02dc68b09d25b4c14b8485090e0b5402d400d807e504c4838845121222bc34582eb0e6a0ef4af48a8f015a5ce41ec8615196e08746488a8d001a0fe44919689152900ae091809b14ea05fc10b802b077a5222015c061007e25c4432811f271224244838901110e21148c88df710aa0a2432a828f058e2a3c4958a91151a02cc1fe918b15360dd4a35807b0055018610b820d05d600fc39a84710b1a0adc03040d385d61cd41e080d282ff048c175803f0e6a0e340bf897112262a7caef8271151d048e0908403150d011e8c89259051a0a3c32e86552eb62364432884f05e20efc1b39187023e048c1eb8df707c2037407c826702fa204440a8813103e20c411382d704d64ba48e680470679016e220805a84e30adc8b94121871a266204dc09b007e030600e8a9e81372a4401f87332d362a24140803f275e241c44d8895121220e439982e506120a2c34c875715361584294852b0236026c10b80c10e020bd48cd915f04e211041b283790ca2048410e87fb02ba0ab44958e2281834ebc48587cb121220e4399828b0d321d04b7e83bd0f62165406085bf07ba312415587fb0fc625ea04dc02f01350a0601f82e5071a143438282811a0e5bf2172c29f031f0e3400f411d9536063c1ba803f14ea45c4483889b108a225439a876f15fe457c2b089eb0dfe1c0437b83f9023a0c3c30a8b13043a080c2f7418f807e29d48b88375120e226c0648a90821f1b2c08740858d96021203ec6cb00f9004636580108017063c005405d80ba002a152c6cb05490b8e963800a83f707ec00541438286002a136c26d001503be077800a80bf1b2c02f41318262002a037c06f00150446088800a85c312a400542df9d4e002a16ec6cb1bf90b6e6c7800a85b3109400542cfab12002a166cd9d001503de07b800a806f00dc00542c98d962f6a163c48300150b16b8e800a85470a8c00541818302002a161ccf900150b0691e800a8147028c00542b39352002a154d6e300150a6e599800a852b0d6c005418b8316002a03bc07700150a1e143800a84fb519c0054275a4a6002a131d2d50015098695b800a84b748ec00542598d9649c2122c63d0015090e373800a845b1b8c00542258d86002a10bc6c100150836351800a840f1a8400542038d3a002a0f9c4ff0015066627d800a832313e4005418389ea002a0b4c2d90015059e27e800a82c31bac005415f8de6002a01acc17006a30320acc599058d055e676826082a7054c04bc621012d05560fc918682a70ea410482fd012e017409fc02504b5045604b82fd0c4205641d48191070601741b382092209025e1d6809705fa0eb4087800b027e2d141548115165d04fe0058207013504561599594821f081c1d6816082130bdc131406f889e01ba078c169027d02de3bc815481431a0410640018002057a048c3c32f45002e5fd8a990122301c050800b021e00ec61240a1821e4ebc480923102be0284048c10f001602440368bb702063082048c00b184a043c3998785120245541e095df243e30644738bec80172a64048800b084e01c2048c00b0122043c3998785120248c40af80a1980e143c0398bec8123002c0878b0b1a5a2404103850f246201cc9788a8e8017043c39987851202455404880711532080c05b83ad05820bf4646800a812302440ba849d00e22a6410185a3245251dc8b98bdb075a059c08a40918122127454c80a1040601c40cc9017202a15f48fe40b7875a085a050ca990122109c2d4815f093a06148c2850119ca403a048c10f0e66301c2878a990142143c08787330f0a2404918857500e61664048821705fa0e9c66e40a18f0a2404918857500e6166467a815f1a3902460af8bec810b0eb402f407d8d5e1dac07884a680f7099c03d40638eaa0f2c119405d80ba1884104405d83720ea401283a9070640f40c1900900c60e3402e8091220d01761d48383207a060c2ca80850b6e43e487f805d038201f2048c1eb03d23dcc7f0808701fe054c0bd407d87060e34804903d1e5a3edc04180d701f205ec40987e3014211fc06f807d0b46441c2db90ff2a760a1203ed0f90b460212031c18300c61c640dc83a50536)))) (q (q (ReplayFast.packedGroup 6 0x143c5d7402f800a00a410b802f001a28c460484650b2e00d465e87330a1e138201ac005005230243668bfc805f00140148d0b19fe165c96488ab12164eba016c065046900ae00e800c804319b433a816080370a7c00f40118306037a002c0050019002623b859f04a90016002800900c6045a004c01b00560f0401a800500120844bd98913241e004401096c1038d008610883c101d200bc01083b3030d00461e082112f66246c3e6891322da483c48b88af10720044168868f009200b4105401181325b04065400980c60014008803b0372018c2ef803d0b5a0024637403d806a00ac1e0801b000a00f40ba8ea1038d00f6054802b071a018c2ef85ad0c1200243fe9475015900ee01d846d26be00f403185df0b5a002452d403d89be00d401583c10d6a00140fc8051038d00ee01a80630bbe005406f84e9226e086ca6e80b6806b06148b98005029600ac1e0877500c6177c2cd919d122e166c8c284e5002a559c76e81aa805f143c2cc819a805b068c0ef81f70226032a010c65b0cca0bac1e0867f0725006e0ad8005805e0084002801b181a1a2c6098c008043008400d91df1202455400e95de8043006c34586f928aa1ccc0028bf48037001400d83f5004200bc002801b181a1a2c8ef890122aa528c00e84a10f021654602809317610086002801b17cd00760a982ba803700ac00e801b0076008401785df001216b43458787071a24343e68bbd174e15ec0aa80ac804300ec01785df071a007c05480050eba051400485ad0aaa56d403380210846010c01a80d5005a31bca018a5a803b00bc2ef83b30076017a00dc02f00762fca002c56f000a006c087810716be01b400a807107661a2c3c38909115e0ad4bc9801c803758ec2ef8005061206142b781b9038206fc00d80692022414c79d82731f89006e2c684e90029001603e83ad00fa018400a84e9000a177c03e8061053e06142b7803d05aa006c0e081bf00d240448f48f3a80d30b2450840539896404a00dc1850b0a006a01ec00f055e0afc034877b0d6208e423b8a50800b01f403080150d16041c0298787121222bc038800500d202c42e586b118e600f2002c0530d1601f403080150f0e242445789012322221c0839567053e06142b782d505a6260424583bd079a06f41c983950cba199414786cf090a121c04f84410cb246243f080f5000a03e407f87d5029204b47a381e51f1902c6345878700d2240432e829923222154038407d82a6007a030d279016211c42c6877b030a5e2c076870f0e2e01f412983b300c102de00a84e901fa44dc09795672b6a16b416e8a5a808f037c8794015802a036a00dd567226d005600d801517c5006e5ea87330f0a241c44d801b2e622f7a00dc01b17aa1ccc0148785120248c410b800d040a28c464f96c11941006e006810717a6043c03886b7003615bc0298bd50e6623b4ab68907120221148c8806d17564dfc30280471731006e09491df120248c45ea96c117ad0056006815300e20f0400a80db00e203041498ba31142244c3e48747135e26c45ea82a50036030a00ac0c7018202dc3cb840317aa037c10480db0e66100c17b810522923bcc0b7823b0a1a45042b08d3f002a3522063c0db00e203041498bd5032a031c4d889af1746030c3a388a10037006c9b1856109560922063c0db17aa065405b875d020a100c1598bdf0e8e2bbc9aa856a8187036c0388293174631443a38df88183165405b85990b3600345ea80c10186024c5e940c39a4e5e1469d40c181b601c435c866a816f02dc03880db018239245bb8ba2818302dc0388c2f01b6034c65340b780e2036c1d980b7165e04a45fb40b780e22eac1e280db05e25bf45ea4097812e0032040d3c5275e356a001c00304961d3415386bd0b360202056c57b07a2050204ac1b9001a06140298209001a02543bd84df2a76145c50891730cde19dc004826d059a5c0c15040958afa2844006408f84120582029cc910052014ca55802880ff15842df4063801a00be2d7802f00fd00a601485a90019013e13f814e8053003410b9489011e0e8428b81e5016e085c6398063015a0254047856f0b0606fc0e0802905f6033400f8025053e013c06080c30b6e3ca48558fb281873c3c32c8f5281833ebc8558f24809f40147fd85b7200d00a605680b7011e02542c484710052085c639875501c2009402785030896520205bc095042e31cc17d8382805304c401440ad812a02ae0dc9180813700a4006408f801a085c04782950b4252243aa93832a7608dc1e5963b020201cc099954308fa0094ba68237037207bc29f84b3035d02560c2800c811f168428b86830b0102160428209222d0216006822b185901ee0a9800c80e7061406f405b81b2037478a4053820e003201fc20914b500ae0a98070803b26fc4809191166a4acc5d6400d803a0eb4006401d953629d400e805300b6047454f85f5007e00ac0ab890122aa241c44d8e430c2a5c846688a8e80a7016c0428a8f14ea1d5400e8217023a01ec119859529120dd401f802b02ae241c44d88950d320f9c00e8a910ac21c344f5805318ee01cc1fc85db043a185410385ef160d01ce01f802b02ae240491883e7032e4d2437f807315c1021653a801d00b60474aa5807b807e00ac0ab8907001a0ef41e480c31511016e0158a8680a70dd4422889b061e) (ReplayFast.packedGroup 6 0x14108963b2db2017415340338102450448381b9037e06b444d905700a63f1c8ad82728043008401980390002010201cc0010066082401c402980523fca01cc1b51e8100ce01081c10047000410481b91e2900860008003041207e4010802303823d0c783871b0b720594a6e8f3a805b009488340238002003400181f90412296c67584572e2e3fca010c0010412008c0104029910a3f22011c1ad03523d02010c001025e07e4001800d041200140f78021004607047a18f050e36377c2dc88851e760c24a9d974d091a07ecb5b8e8c8047000c667800c804306fc0dd8f40800700a40df8001000600a40118039001a082401085a301be11fc0d681c1005a3c144068f90805b205c46f88030066124c01685252026011c79e4033999a011c674402da016011c79a40218002000c0148023007200341048f970b46205c46f80df2ee6200c23f849309361f7c66690532af638847ac81e12001000e0008029004604bc01c800d0412168c29d80031f2e221446f83091006037c9c196b70fbe11fc81e81c1061a009478a901f035a00b4800829f0149000e000800d0052168c299853b0a72008c0978209000a41d406f803d0066000c0e08515008a0124021827b02be00841204049825e41d400285150086011410c82b905c1011609790751c2601140d680491f7e3f147c88f9f086e09a4a154049910a237c1868371100e41fc05d9078808b3c14128888480870014103847f025e386c251808b08e60064012832b05fa0d4c09a801f03d6078c4018807053e1f7c7b380a7060e02e477f400380020824014800d0b4614ec2999383007a00cc06f847f004614e42ae8039092e123424983f71db2000c0c682208007137c09790750b2a00141678003004a0cac17e8135003e200c40382470fbe0f7c277800f03d6078c1438ec1060e0d3c77d4003800216f445987c9025e0c241d4810d02de000c0e28124807b0d140b8803c80670004014800d0b46037c23f8023025e082483a85391f6e43bc46f88030fbe00cc03c804321f2291479680472af640240f08f728087237c403880301723dcc0f09009008e0704796403391be201c43d8803104a00cc8ed856d2abe53748748433221243e41f583310176187420240298002011429d80430052008c097820927063f2444283092d6e44141868025210600b415c8220808b00040148023007200341048cdf1f92205c44288df282a0c244018e71027e1f7c0e182fd03c2007c7608f83053e06747a04043800200e4020c20920b900a60008039041200a482e403da9ba0014010815f104e1154b1c402983760004104800d007a00a47c181eb0c5900f6002831f01d60e0c74380310586582a018c005063e03ac0788e8705b6007a014c001034a008c0978039001a082405a81ed00520f1c1d4813e805300041048023034a3d040068039025e02d40f6800101a205341048029003e0a7c0ce87e107a220141958134805300c40a68045020a0c9418f831b1de640548419105047608fc07f8269228244ac21c955a804700040068209004600a40ee8f8f034e3fca014c001004608240148f8f037e3fca01dc2cd028500a60008039001a08240f381e9008603cc0008029041200340f481bf1f720f740078145027658e41ed8fb68053000410480391f2e06fc0008209001a00e473181450a9a15140d0813e8047008c01d8001041200340f380391eb207a4014814502760f741ed800f2c723dca01dc00d0b460004104803b0002082400680231e9607ac7f2811b00723f4c0208fcf03863c1c1ee83db001e3f8402487e10ff2312418496b701be3fc401e804c8093000401182091e96039c01c8fd3001a01047e79507053e4a0a023c08301f21f7c3fb880f2a0e31240bd829f0612063a020c1dd03c23d2a011c001001a082401181dd035a3fca011c001016a00e40068209004607b402081c101e6010e29e81ec8083046c01c81c3001a02d40f680010412003400280411e62051402e857a808300342d180df08fe10b2011c001023600e40068209000a07a47e98fcf0076070c78380231fe2013401e85a301bd00f623f849304ee14947f3402381a207a42d185391fd2008c7f784570079008e25784370fe649140118fe708fe08a201ece2d01be4e0c991953b091a00dc1108fe0807707047f940398372000400681d5041206c47c18001041207447f980010412072c80a808701fe06d401c91412bc6200c3ef880f02f60e347e48f41110a033c04f801b8612006a01cc1d103aa07fc29c94dd028d00d6000955f2e9a023a017c1850b4e04c2014c00104123dd2009c6970c2d00060028217006a00040028217001a2d8c0274001801a00ec1d98005005200bc978800102a224343e68907113621144848887002a1a5c06f803d0a8e0814021954b077a01ec1f38041042a0e0c08f803907ae07e42dc85b703fa011cacf8017274208b451180132205010e01785ab00760014014800d040a151c00080df07660854635403d800a00a45fa93af120e226c01782052e62302201dc09b005f025c0178005042e003451881ae806b28c4006402f801a00140148217146200bc2a48bf4805f001410b80e5077a28c42d78755005e1ca42328597006a4f144809231243245642869587192500d6002802f0206001410b8a31005e1ca42cb846509c2)) (q (ReplayFast.packedGroup 6 0xecc00d80030e5209740c085dd1c7208c400782610426124402d8fd1002a0ef4012874903b2008c369803700922cec98a828b119a00ec15680278c46095a012c329043a0c243948039179200d4026944d0f061c9c380862b0da63df2005c005003206e400180750015008e2ca82f70e521d240ec8037167600b403f915f06ca0f7c11183288033005c00c81b11f92008c1848017065618d47f940198006005c1958309076600647a084ab20ba035c0128ff3029a009c80a81c31af601540188325001a3e0c4039105210602fc1108361198a10cc08440279fe6069431a8fc8804b005c011c1450019006625581b5037606a482e8fc9202a31243fa87e9100201547f9801906861e9c7c14019800a0984160818308da02bc03b816519bd005e0068005002e0ea402e813e802f001400184ab0b5a005c0d881b50372013c037831901aa4e0c0794017800600442d693c5120e226c00b8383027e009400f81ad037e070481e8f2d1f6e4024039829f20da3d84a834017800a004400d83b300a21a640428065000600648a4905d19d616e42db8183002a005c0304019800a000c008801b010a4f14483889b044a1ca40d681bf0382014c011855d0a6e14fc0b2854127420a8c3da91db086211a40218015007e006402f8045002624a40fe8ddf1c8e385c311862504ad008e00280268037000c255801b0b32003401181b1036a067c0dc8fc91e82405404180f902fa204440988050fde237caa28ff3039a3e0a011c00500221ca400180230582005497d8909110e1a5c00d85950e8e012c82e8ceb1de616e40cc80291e82121c050845d0cb60a1c127934c8053001400887290006008c160801525f6241c44d801b009641742db8d290b2a296c3a3800b2a06417404e800d0386456c1ed802903b6445a025c0050006008c160800901bd00fe0088729002a4bec48587cb0b86415c04a80de807741842db80128047006c00685990b2a1d1c00180110c2a007400a80130aba16dc2b085690076296c03381ad0382008c7cb90010106500407c958480770014008801b0b2a000c006801d002a1d1c30a80130b6e16d401d8243001e01f42cc84ab03720f6402b403ba042311a00ec00504c2060c13182a305063afc207922a80371d1c008801b0c9a37943cd401b801a004439491dd1202455400e88a08023000c03a800d000a000c008855d010a006c036802781be060c637401b8022020400184ab0aba00ec01f91490b32015a008c00d0022021401d8081000601a400d832b05fa0514049801f004e16640e34027800a09d401d821f044a450c3d089151136009c0718ba304ca08f40b5808d00f603dc0774027807618c40a7401b80d20044042803b0036166408a81928023000c0068087010a16b401380050b5a002c042804b025615b4637801114b5012e00281450eba0cac2d682250612021401d810d04ca05bc2cc851b0a3205b45fa8561009614d499182a30f6a028c0034027875200ec0c98599004d021e0068003010a01b401d84ab010e022c02bd1170392073c0e990151fe63e0cb8880570d51022e01d83c10752058a043c599229207540e581d103ae3e0c80a8ff3222e021c1e08def293602f2042c00900050206015803a80fb1ca4062915c80f700141018225032209140004079800a0604154947304f901d62d6800c80e7457c2b0805f2d7a1bda036c0df000a01b40c1800280db01a40db8005040207fc0238003044a0a8c14d81110a9d01a62d68002809f013c1d48047027d013e0ea81d3009e0212029c00500ba014a033c1bf14b50006000808e807f000401f406580023032031c001056101860008b8880bf000403a4053800207c2028c00116b5013e000857a809b000452e404980022932023c001041101160008cd8808700044ef40418002307a01ec001185100ee0008116807300045c640378002345a01ac0011b5100ce0008c70805b00046c1402180022df2003c2f70ca207d41af4003800208240018007229200040108003001a082400280df0066000c006802100e6037c0008209000a5b6402e80ab0159008600380210006003401a802d0002082404e8005006e00e40ff813b02d6417c7fa8fcb11be200c0d68047202d00e6aaf91db007500de0008209037231ba016c001006a11fc003802100060034104800503e6059c2468493006e00f40d980391fea0734016403d800208242498005007a3fd40a2805d015900f60008209037e00e67e59123102d00de00082091dee00149c19561264600dc98a40358002000c1048007229100b62168f84804f0004013401b870600b2003c001000e003400d820f04f230342cb80fb1aba4f140c485610a1e241c44a889b0a565cc408d8cb50cc217d406493ab053a0d9412682e71aca08bc949401b8002001c0108003001a0824002856f16b20614b1d801500665b6402e824b1be22e2405983f9037206fcbb9805301ae16dc0418fc70ea6006c8554033830a47f433b866f16b21deca9d82df006a07fc01e40078002000c0068209000a00cca9d80390ef62d640c2963b23fa0b7c142866f0cee0b3401a8007007b04ec15040398002366a019c001001a00e42cd85990042000c104803d006616dc2b0809117ea5b64656403d8002003401c859b000a09e4b1d96d900ba32c44c68cf680671d1c01940398b36) (q (ReplayFast.packedGroup 4 0x2402c807b03220b6400094cb1b0a51d2004c0050036001c0088003003e0abc1638065278a24343e68909110e05a415c82cb002e04e40ff80a90012137c0c18243002a567c1fc968900160f843ae85ad08620ef46b8808906ba049c06f8a5a80170dd40314009800a001c001801f055e0b1c1068225000207fc2d68ceb003a037a003c005000600640dc800703320034a9d8118800f002c00c81bf002e097c007805900120ecc3ad8079027a001a004c0050016005c12f800f00b200640df80110372006c0018023040601043a48009002601c2004c005040600449e28907113622541d981050036000c00480651cda0082009c00505ee0ca410e872902ba0b2c13082e3002a1854009855d02e5008e002800b002e097c0078059029200640df82f70652087400893c5121220e40dc83b30612006c00187290922191c1608015004600e45e48035009a0a2c0ae87830e4e1bd41378fd10c563df2011c00500060b0400a801107661244005801704be003c02c8149003206fc17b8329043a4f1448587cb12024644483889b121220e40dc801b0e521d240ec8137004600dc0248b3b0516057437a82ad1fa201ac96e83bd0076009c466400f800a00640df801705ee0ca410e8011278a24343e6890b0f9624048c889071136242441c81c10372) (ReplayFast.packedGroup 2 0x8e000c0069785000a0004008802b02b23022002c03d0003005c00082fd00190006006800500221ca40018225000e007c00082c50c2a098400a92fb120e226c00b801b005e0194004876723360dd401940098e9238a2000c005000e000c00f8275041a005c1128169001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33912 : (runProg 6 (evenMask 217) (s33912,get4 s33912 0) p33912).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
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
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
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
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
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
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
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
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3898 := (m.poolC true [14] [1, 2] 0 1 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4055 := (m.poolC true [14, 22] [2] 0 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4059 := (m.poolC true [14, 25] [2] 0 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4211 := (m.poolC true [22, 38] [2] 0 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4215 := (m.poolC true [22, 41] [2] 0 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4235 := (m.poolC true [22, 50] [2] 0 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 38] [2] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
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
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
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
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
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
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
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
  intro h15 h23 h32 h46 h48 h64 h78 h87 h94 h96 h106 h107 h112 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u30 := (R u94 Z1500 94)
  have u43 := (R u107 Z2189 107)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s33912 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3422,(R Z7306 u64 64),(R u1 Z4 1)⟩,⟨(R u78 Z786 78),Z4511,(R u78 Z786 78),(R u78 Z786 78)⟩,⟨Z1729,(R (R (R Z5276 u23 23) u87 87) u106 106),Z1729,Z1729⟩,⟨Z2639,Z6114,Z2639,Z2639⟩⟩,⟨⟨(R u1 Z176 1),Z3671,(R Z7557 u46 46),(R u1 Z176 1)⟩,⟨(R u68 Z1013 68),(R Z4917 u15 15),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1928,Z5408,Z1928,Z1928⟩,⟨(R u117 Z2750 117),Z6426,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u1 Z401 1),Z3873,(R Z7727 u46 46),(R u1 Z401 1)⟩,⟨(R u121 Z1277 121),(R (R Z5017 u15 15) u106 106),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2077 u112 112),(R Z5549 u106 106),(R Z2077 u112 112),(R Z2077 u112 112)⟩,⟨(R u57 Z2922 57),Z6733,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u78 Z627 78),(R (R (R Z4213 u23 23) u87 87) u106 106),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨(R Z1441 u96 96),Z5168,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2342,(R (R Z5776 u106 106) u124 124),Z2342,Z2342⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7032 u46 46),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3493,(R Z7422 u64 64),(R u65 Z28 65)⟩,⟨Z879,(R Z4576 u106 106),Z879,Z879⟩,⟨(R Z1790 u43 43),(R (R (R Z5307 u23 23) u87 87) u124 124),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2672,Z6206,Z2672,Z2672⟩⟩,⟨⟨(R Z250 u14 14),Z3729,Z7620,(R Z250 u14 14)⟩,⟨Z1079,(R Z4937 u15 15),Z1079,Z1079⟩,⟨Z1972,Z5446,Z1972,Z1972⟩,⟨(R u117 Z2782 117),Z6502,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R Z461 u14 14),Z3950,(R (R Z7814 u46 46) u64 64),(R Z461 u14 14)⟩,⟨Z1328,(R Z5050 u15 15),Z1328,Z1328⟩,⟨Z2138,(R Z5585 u124 124),Z2138,Z2138⟩,⟨(R u121 Z2943 121),Z6832,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u78 Z682 78),(R (R Z4248 u23 23) u87 87),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1484,(R (R Z5204 u23 23) u87 87),Z1484,Z1484⟩,⟨(R u107 Z2439 107),(R Z5835 u124 124),(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨(R Z3235 u64 64),Z7107,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3563,(R Z7457 u46 46),Z88⟩,⟨(R Z938 u23 23),Z4676,(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R u4 Z1834 4),Z5328,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R Z2713 u124 124),Z6282,(R Z2713 u124 124),(R Z2713 u124 124)⟩⟩,⟨⟨Z322,Z3780,(R Z7666 u64 64),Z322⟩,⟨(R u94 Z1119 94),(R Z4960 u15 15),(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨Z2007,Z5482,Z2007,Z2007⟩,⟨(R u117 Z2834 117),(R Z6614 u46 46),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u107 Z532 107),(R Z4104 u15 15),(R (R Z7845 u46 46) u64 64),(R u107 Z532 107)⟩,⟨Z1364,(R (R (R Z5070 u23 23) u87 87) u124 124),Z1364,Z1364⟩,⟨(R u107 Z2225 107),Z5693,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨(R u121 Z2981 121),(R (R Z6880 u46 46) u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u94 (R u78 Z698 78) 94),(R Z4303 u124 124),(R u94 (R u78 Z698 78) 94),(R u94 (R u78 Z698 78) 94)⟩,⟨(R u32 Z1557 32),(R (R Z5224 u23 23) u87 87),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R (R u48 (R Z2478 u46 46) 48) u64 64),Z5958,(R (R u48 (R Z2478 u46 46) 48) u64 64),(R (R u48 (R Z2478 u46 46) 48) u64 64)⟩,⟨Z3317,Z7160,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3613,(R Z7488 u64 64),(R u68 Z160 68)⟩,⟨(R u4 Z976 4),Z4716,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u53 Z1879 53),(R Z5370 u124 124),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2732 53),(R Z6346 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3832,(R Z7704 u64 64),(R u4 Z353 4)⟩,⟨(R (R Z1232 u87 87) u96 96),(R Z4994 u15 15),(R (R Z1232 u87 87) u96 96),(R (R Z1232 u87 87) u96 96)⟩,⟨(R u48 Z2032 48),(R Z5507 u124 124),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2901,(R Z6672 u64 64),Z2901,Z2901⟩⟩,⟨⟨(R u68 Z577 68),Z4186,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1392,(R Z5105 u106 106),Z1392,Z1392⟩,⟨(R u48 Z2254 48),Z5730,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3061,Z6976,Z3061,Z3061⟩⟩,⟨⟨Z746,Z4368,Z746,Z746⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R Z5256 u23 23) u87 87),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨Z2585,Z6030,Z2585,Z2585⟩,⟨Z3375,(R Z7247 u64 64),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3428,(R Z7352 u64 64),(R u1 Z12 1)⟩,⟨(R u1 Z823 1),Z4536,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1744,(R (R (R Z5289 u23 23) u87 87) u124 124),Z1744,Z1744⟩,⟨Z2659,Z6142,Z2659,Z2659⟩⟩,⟨⟨(R u1 Z187 1),Z3677,Z7572,(R u1 Z187 1)⟩,⟨Z1023,(R (R (R Z4922 u15 15) u23 23) u87 87),Z1023,Z1023⟩,⟨(R Z1949 u46 46),(R Z5412 u124 124),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2754 53),(R Z6446 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z418 65),Z3877,(R Z7732 u64 64),(R u65 Z418 65)⟩,⟨Z1288,(R Z5031 u15 15),Z1288,Z1288⟩,⟨(R Z2081 u112 112),Z5562,(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨(R u121 Z2930 121),(R Z6778 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u78 Z632 78),(R (R Z4222 u23 23) u87 87),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R (R Z1445 u96 96) u124 124),Z5182,(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨Z2347,(R Z5781 u106 106),Z2347,Z2347⟩,⟨(R (R Z3183 u30 30) u46 46),Z7038,(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3501,Z7429,(R u65 Z32 65)⟩,⟨Z888,(R Z4586 u106 106),Z888,Z888⟩,⟨(R u107 Z1802 107),(R (R (R Z5311 u23 23) u87 87) u124 124),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2678,Z6226,Z2678,Z2678⟩⟩,⟨⟨(R u78 Z262 78),Z3738,(R Z7631 u64 64),(R u78 Z262 78)⟩,⟨Z1099,(R (R Z4942 u15 15) u106 106),Z1099,Z1099⟩,⟨Z1976,Z5452,Z1976,Z1976⟩,⟨(R u117 Z2786 117),(R Z6518 u46 46),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u78 Z472 78),(R (R (R Z4054 u15 15) u23 23) u87 87),(R Z7826 u64 64),(R u78 Z472 78)⟩,⟨Z1338,(R (R Z5055 u15 15) u124 124),Z1338,Z1338⟩,⟨(R Z2157 u46 46),Z5659,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z2947 57),Z6836,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u94 (R u78 Z686 78) 94),Z4254,(R u94 (R u78 Z686 78) 94),(R u94 (R u78 Z686 78) 94)⟩,⟨(R u94 (R u78 Z1532 78) 94),(R (R Z5208 u23 23) u87 87),(R u94 (R u78 Z1532 78) 94),(R u94 (R u78 Z1532 78) 94)⟩,⟨Z2443,Z5856,Z2443,Z2443⟩,⟨Z3247,(R Z7117 u64 64),Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3569,Z7466,(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z943 u23 23),Z4688,(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R u68 Z1848 68),Z5335,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R Z2717 u124 124),Z6294,(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R Z332 u87 87),Z3787,Z7675,(R Z332 u87 87)⟩,⟨Z1125,(R Z4964 u15 15),Z1125,Z1125⟩,⟨Z2012,Z5486,Z2012,Z2012⟩,⟨(R u117 Z2846 117),Z6630,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z546,(R Z4116 u15 15),(R (R Z7850 u46 46) u64 64),Z546⟩,⟨Z1373,Z5076,Z1373,Z1373⟩,⟨(R u107 Z2232 107),(R Z5699 u124 124),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u57 Z3001 57),(R Z6900 u64 64),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z734,Z4312,Z734,Z734⟩,⟨Z1592,(R (R Z5230 u23 23) u87 87),Z1592,Z1592⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5974,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3331,(R (R Z7169 u46 46) u64 64),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3619,Z7506,(R u68 Z164 68)⟩,⟨(R u4 Z984 4),(R Z4724 u124 124),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u53 Z1888 53),(R Z5376 u106 106),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2737 117),Z6358,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z367 68),Z3840,(R Z7711 u64 64),(R u68 Z367 68)⟩,⟨(R u57 Z1239 57),(R Z5000 u15 15),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u48 Z2044 48),Z5528,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2905,(R Z6686 u64 64),Z2905,Z2905⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4192 u23 23) u87 87),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1396,Z5114,Z1396,Z1396⟩,⟨(R u48 Z2261 48),Z5745,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3075 u64 64),Z6985,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z750,Z4392,Z750,Z750⟩,⟨Z1659,(R (R Z5262 u23 23) u87 87),Z1659,Z1659⟩,⟨Z2606,Z6050,Z2606,Z2606⟩,⟨Z3382,(R Z7277 u64 64),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3445,(R Z7387 u64 64),(R u1 Z18 1)⟩,⟨(R u65 Z843 65),Z4546,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1762 u106 106),(R (R Z5299 u23 23) u87 87),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2663,Z6158,Z2663,Z2663⟩⟩,⟨⟨(R u65 Z212 65),Z3691,Z7582,(R u65 Z212 65)⟩,⟨(R Z1044 u23 23),(R (R (R (R Z4927 u15 15) u23 23) u87 87) u106 106),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z1957,Z5420,Z1957,Z1957⟩,⟨(R u53 Z2758 53),Z6474,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z427 65),Z3881,(R Z7786 u64 64),(R u65 Z427 65)⟩,⟨(R Z1311 u30 30),(R Z5035 u15 15),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R u57 Z2093 57),Z5573,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2934 121),Z6787,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z637,(R (R Z4235 u23 23) u87 87),Z637,Z637⟩,⟨Z1464,(R Z5191 u124 124),Z1464,Z1464⟩,⟨(R u78 Z2394 78),(R (R Z5787 u106 106) u124 124),(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨(R u94 Z3200 94),(R Z7067 u64 64),(R u94 Z3200 94),(R u94 Z3200 94)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3521,Z7436,(R u4 (R u1 Z36 1) 4)⟩,⟨Z905,Z4628,Z905,Z905⟩,⟨Z1814,Z5316,Z1814,Z1814⟩,⟨Z2692,Z6238,Z2692,Z2692⟩⟩,⟨⟨(R u78 Z274 78),Z3758,Z7638,(R u78 Z274 78)⟩,⟨Z1105,(R Z4948 u15 15),Z1105,Z1105⟩,⟨Z1985,(R Z5461 u124 124),Z1985,Z1985⟩,⟨Z2806,(R Z6530 u64 64),Z2806,Z2806⟩⟩,⟨⟨(R Z514 u15 15),(R Z4059 u15 15),(R Z7836 u64 64),(R Z514 u15 15)⟩,⟨Z1346,(R (R Z5059 u23 23) u87 87),Z1346,Z1346⟩,⟨(R Z2162 u46 46),(R Z5667 u106 106),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u57 Z2951 57),(R Z6855 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u94 (R u78 Z690 78) 94),Z4267,(R u94 (R u78 Z690 78) 94),(R u94 (R u78 Z690 78) 94)⟩,⟨(R u94 (R u78 Z1536 78) 94),(R (R Z5214 u23 23) u87 87),(R u94 (R u78 Z1536 78) 94),(R u94 (R u78 Z1536 78) 94)⟩,⟨Z2447,Z5864,Z2447,Z2447⟩,⟨Z3263,(R Z7124 u46 46),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3575,(R Z7475 u46 46),(R u68 (R u65 Z118 65) 68)⟩,⟨Z958,Z4694,Z958,Z958⟩,⟨(R u68 Z1857 68),Z5352,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2723 53),Z6314,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u4 Z339 4),Z3803,(R Z7682 u46 46),(R u4 Z339 4)⟩,⟨(R u32 Z1197 32),(R Z4971 u15 15),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2022,Z5498,Z2022,Z2022⟩,⟨(R Z2881 u64 64),Z6646,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4124 u23 23) u87 87),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1378,Z5084,Z1378,Z1378⟩,⟨(R u107 Z2236 107),Z5704,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u57 Z3014 57),Z6934,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z738,Z4350,Z738,Z738⟩,⟨(R (R Z1601 u87 87) u96 96),(R (R Z5234 u23 23) u87 87),(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6002,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3351,Z7191,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3633,(R Z7518 u46 46),(R u68 Z168 68)⟩,⟨(R u4 Z990 4),Z4731,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 Z1905 117),(R Z5381 u106 106),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2741 117),Z6382,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z378 68),Z3859,Z7718,(R u68 Z378 68)⟩,⟨(R u57 Z1248 57),(R Z5006 u15 15),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2053,(R Z5532 u106 106),Z2053,Z2053⟩,⟨Z2909,(R (R Z6698 u46 46) u64 64),Z2909,Z2909⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4198 u23 23) u87 87),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u32 Z1405 32),(R Z5145 u124 124),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2308,Z5749,Z2308,Z2308⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6990,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z754,Z4416,Z754,Z754⟩,⟨(R u65 Z1692 65),(R (R Z5266 u23 23) u87 87),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2610,Z6074,Z2610,Z2610⟩,⟨Z3388,(R Z7286 u64 64),Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3481,(R Z7397 u64 64),(R u65 Z24 65)⟩,⟨(R u65 Z854 65),Z4551,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1771,(R (R Z5303 u23 23) u87 87),Z1771,Z1771⟩,⟨Z2668,Z6174,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z219 65),Z3708,(R Z7604 u64 64),(R u65 Z219 65)⟩,⟨(R u117 Z1067 117),(R (R (R Z4933 u15 15) u23 23) u87 87),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1966,Z5426,Z1966,Z1966⟩,⟨(R u53 Z2762 53),(R Z6490 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z436,Z3885,(R Z7795 u64 64),Z436⟩,⟨(R u94 Z1319 94),(R Z5046 u15 15),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5578 u124 124),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u121 Z2938 121),Z6823,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z641,(R (R (R Z4242 u23 23) u87 87) u124 124),Z641,Z641⟩,⟨(R Z1472 u30 30),(R (R Z5196 u23 23) u87 87),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u48 Z2404 48),Z5827,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3231,Z7084,Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3531,Z7441,(R u68 (R u65 Z62 65) 68)⟩,⟨Z914,Z4643,Z914,Z914⟩,⟨(R u4 Z1827 4),Z5322,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2698,Z6262,Z2698,Z2698⟩⟩,⟨⟨(R Z303 u15 15),Z3763,Z7654,(R Z303 u15 15)⟩,⟨(R u94 Z1113 94),(R Z4954 u15 15),(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨Z1998,(R Z5468 u106 106),Z1998,Z1998⟩,⟨(R u53 Z2817 53),(R Z6598 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z525,(R Z4076 u15 15),(R Z7841 u64 64),Z525⟩,⟨Z1358,(R (R Z5065 u23 23) u87 87),Z1358,Z1358⟩,⟨(R u107 Z2220 107),Z5681,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R u57 Z2955 57),(R Z6870 u46 46),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u94 (R u78 Z694 78) 94),(R Z4276 u106 106),(R u94 (R u78 Z694 78) 94),(R u94 (R u78 Z694 78) 94)⟩,⟨(R u94 (R u78 Z1546 78) 94),(R (R (R Z5219 u23 23) u87 87) u124 124),(R u94 (R u78 Z1546 78) 94),(R u94 (R u78 Z1546 78) 94)⟩,⟨(R u48 Z2463 48),Z5868,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨(R (R (R Z3313 u96 96) u112 112) u124 124),(R Z7144 u64 64),(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R (R Z3313 u96 96) u112 112) u124 124)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3593,(R Z7483 u46 46),(R u4 Z154 4)⟩,⟨(R Z968 u87 87),Z4704,(R Z968 u87 87),(R Z968 u87 87)⟩,⟨(R u68 Z1863 68),(R Z5363 u106 106),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2727 53),Z6330,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u4 Z346 4),Z3827,(R Z7687 u64 64),(R u4 Z346 4)⟩,⟨Z1221,(R (R Z4976 u15 15) u124 124),Z1221,Z1221⟩,⟨Z2027,Z5502,Z2027,Z2027⟩,⟨Z2891,Z6662,Z2891,Z2891⟩⟩,⟨⟨(R u4 Z563 4),Z4172,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1388,Z5098,Z1388,Z1388⟩,⟨(R u107 Z2240 107),(R Z5713 u106 106),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u121 (R u107 Z3039 107) 121),(R Z6945 u64 64),(R u121 (R u107 Z3039 107) 121),(R u121 (R u107 Z3039 107) 121)⟩⟩,⟨⟨Z742,(R Z4358 u124 124),Z742,Z742⟩,⟨(R u32 Z1611 32),(R (R Z5252 u23 23) u87 87),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2573,Z6018,Z2573,Z2573⟩,⟨Z3357,Z7232,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3642,(R Z7551 u64 64),(R u68 Z172 68)⟩,⟨(R u68 Z1006 68),(R Z4906 u15 15),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 Z1913 117),Z5404,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2745 117),Z6402,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u1 Z392 1),Z3863,(R Z7722 u64 64),(R u1 Z392 1)⟩,⟨(R u121 Z1270 121),(R Z5010 u15 15),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2062,Z5540,Z2062,Z2062⟩,⟨(R u57 Z2917 57),(R Z6710 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z619,(R (R Z4208 u23 23) u87 87),Z619,Z619⟩,⟨(R u32 Z1413 32),(R Z5152 u106 106),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R Z2320 u46 46),(R Z5764 u106 106),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7021 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z758,Z4500,Z758,Z758⟩,⟨Z1712,(R (R (R Z5272 u23 23) u87 87) u106 106),Z1712,Z1712⟩,⟨Z2622,Z6094,Z2622,Z2622⟩,⟨Z3415,Z7295,Z3415,Z3415⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3424,(R Z7342 u64 64),(R u1 Z8 1)⟩,⟨(R (R Z809 u96 96) u112 112),Z4512,(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1734,(R (R Z5286 u23 23) u87 87),Z1734,Z1734⟩,⟨Z2648,Z6122,Z2648,Z2648⟩⟩,⟨⟨(R u1 Z180 1),Z3672,(R (R Z7563 u46 46) u64 64),(R u1 Z180 1)⟩,⟨(R u68 Z1015 68),(R (R Z4918 u15 15) u124 124),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1937,(R Z5409 u124 124),Z1937,Z1937⟩,⟨(R u117 Z2751 117),Z6430,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u1 Z402 1),Z3874,(R Z7728 u46 46),(R u1 Z402 1)⟩,⟨(R u121 Z1279 121),(R (R (R Z5018 u15 15) u106 106) u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2078 u112 112),(R Z5550 u106 106),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u57 Z2927 57),Z6734,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u78 Z628 78),(R (R (R Z4214 u23 23) u87 87) u106 106),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R (R Z1442 u96 96) u124 124),(R Z5169 u124 124),(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨Z2344,(R Z5778 u106 106),Z2344,Z2344⟩,⟨(R (R Z3180 u30 30) u64 64),(R (R Z7033 u46 46) u64 64),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3495,Z7423,(R u65 Z29 65)⟩,⟨Z882,(R (R Z4579 u106 106) u124 124),Z882,Z882⟩,⟨(R u107 Z1796 107),(R (R Z5308 u23 23) u87 87),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2674,Z6210,Z2674,Z2674⟩⟩,⟨⟨Z251,Z3733,(R Z7622 u64 64),Z251⟩,⟨Z1082,(R Z4938 u15 15),Z1082,Z1082⟩,⟨Z1973,Z5449,Z1973,Z1973⟩,⟨(R u117 Z2783 117),Z6510,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R Z462 u14 14),(R Z3963 u124 124),(R Z7816 u64 64),(R Z462 u14 14)⟩,⟨Z1330,(R (R Z5051 u15 15) u124 124),Z1330,Z1330⟩,⟨Z2140,Z5586,Z2140,Z2140⟩,⟨(R u121 Z2944 121),Z6833,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u78 Z683 78),(R (R Z4250 u23 23) u87 87),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1487,(R (R (R Z5205 u23 23) u87 87) u124 124),Z1487,Z1487⟩,⟨(R u107 Z2440 107),(R Z5836 u124 124),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3237,Z7109,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3564,(R Z7460 u64 64),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z940 u23 23),Z4680,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u4 Z1836 4),Z5329,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R Z2714 u124 124),Z6286,(R Z2714 u124 124),(R Z2714 u124 124)⟩⟩,⟨⟨(R Z328 u87 87),Z3782,(R Z7669 u46 46),(R Z328 u87 87)⟩,⟨(R u94 Z1120 94),(R Z4961 u15 15),(R u94 Z1120 94),(R u94 Z1120 94)⟩,⟨Z2008,Z5483,Z2008,Z2008⟩,⟨(R u117 Z2835 117),Z6618,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u107 Z535 107),(R Z4108 u15 15),(R Z7847 u64 64),(R u107 Z535 107)⟩,⟨Z1368,(R (R Z5071 u23 23) u87 87),Z1368,Z1368⟩,⟨(R u107 Z2226 107),Z5694,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R (R Z2998 u106 106) u124 124),(R Z6882 u64 64),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R u78 Z700 78),Z4308,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u32 Z1560 32),(R (R (R Z5225 u23 23) u87 87) u106 106),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R (R u48 (R Z2480 u46 46) 48) u64 64),Z5962,(R (R u48 (R Z2480 u46 46) 48) u64 64),(R (R u48 (R Z2480 u46 46) 48) u64 64)⟩,⟨Z3319,Z7161,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3614,Z7495,(R u68 Z161 68)⟩,⟨(R u4 Z978 4),Z4717,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u53 Z1883 53),Z5371,(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u53 Z2734 53),(R Z6348 u64 64),(R u53 Z2734 53),(R u53 Z2734 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3833,Z7706,(R u68 Z361 68)⟩,⟨(R (R Z1233 u87 87) u96 96),(R Z4997 u15 15),(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨Z2033,Z5508,Z2033,Z2033⟩,⟨Z2902,(R Z6674 u46 46),Z2902,Z2902⟩⟩,⟨⟨(R u68 Z580 68),Z4187,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1393,Z5107,Z1393,Z1393⟩,⟨(R u48 Z2255 48),Z5739,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3072,(R Z6978 u46 46),Z3072,Z3072⟩⟩,⟨⟨Z747,Z4376,Z747,Z747⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R Z5257 u23 23) u87 87),(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨Z2599,Z6034,Z2599,Z2599⟩,⟨Z3376,Z7259,Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3430,(R Z7376 u64 64),(R u1 Z13 1)⟩,⟨(R u1 Z825 1),Z4538,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1750,(R (R Z5290 u23 23) u87 87),Z1750,Z1750⟩,⟨Z2660,Z6146,Z2660,Z2660⟩⟩,⟨⟨(R u65 Z202 65),Z3680,(R Z7574 u46 46),(R u65 Z202 65)⟩,⟨(R u53 Z1032 53),(R (R (R Z4923 u15 15) u23 23) u87 87),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z1950 u46 46),Z5414,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u53 Z2755 53),Z6450,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z421 65),Z3878,(R Z7772 u46 46),(R u65 Z421 65)⟩,⟨Z1291,(R Z5032 u15 15),Z1291,Z1291⟩,⟨(R Z2082 u112 112),(R Z5563 u124 124),(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R u121 Z2931 121),Z6779,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u78 Z633 78),(R (R Z4224 u23 23) u87 87),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z5184 u124 124),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2382,(R Z5782 u106 106),Z2382,Z2382⟩,⟨Z3196,Z7042,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3503,(R Z7430 u46 46),(R u65 Z33 65)⟩,⟨Z891,(R Z4587 u106 106),Z891,Z891⟩,⟨Z1803,(R (R Z5312 u23 23) u87 87),Z1803,Z1803⟩,⟨Z2680,(R Z6230 u64 64),Z2680,Z2680⟩⟩,⟨⟨(R u78 Z263 78),Z3739,(R Z7632 u64 64),(R u78 Z263 78)⟩,⟨(R Z1100 u30 30),(R Z4944 u15 15),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1977,Z5453,Z1977,Z1977⟩,⟨(R u117 Z2787 117),(R Z6519 u46 46),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u78 Z478 78),(R (R (R Z4055 u15 15) u23 23) u87 87),(R (R Z7829 u46 46) u64 64),(R u78 Z478 78)⟩,⟨Z1341,(R Z5056 u15 15),Z1341,Z1341⟩,⟨(R Z2159 u46 46),(R Z5660 u124 124),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z2948 57),Z6837,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u78 Z687 78),Z4256,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u94 Z1533 94),(R (R Z5210 u23 23) u87 87),(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R u107 Z2444 107),Z5859,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3258,Z7119,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3570,(R Z7467 u64 64),(R u68 (R u65 Z115 65) 68)⟩,⟨Z945,Z4690,Z945,Z945⟩,⟨(R u68 Z1851 68),Z5336,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R Z2718 u124 124),Z6298,(R Z2718 u124 124),(R Z2718 u124 124)⟩⟩,⟨⟨(R Z333 u87 87),Z3789,(R Z7677 u64 64),(R Z333 u87 87)⟩,⟨Z1182,(R Z4965 u15 15),Z1182,Z1182⟩,⟨Z2013,Z5487,Z2013,Z2013⟩,⟨Z2859,Z6634,Z2859,Z2859⟩⟩,⟨⟨(R u4 Z548 4),(R Z4118 u15 15),(R (R Z7851 u46 46) u64 64),(R u4 Z548 4)⟩,⟨Z1374,Z5077,Z1374,Z1374⟩,⟨(R u107 Z2233 107),Z5700,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u57 Z3003 57),(R Z6916 u64 64),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z735,Z4316,Z735,Z735⟩,⟨Z1595,(R (R Z5231 u23 23) u87 87),Z1595,Z1595⟩,⟨(R u57 (R u53 Z2524 53) 57),Z5986,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3337,(R Z7171 u64 64),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3620,(R Z7508 u46 46),(R u68 Z165 68)⟩,⟨(R u4 Z986 4),(R Z4727 u124 124),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u53 Z1891 53),(R Z5377 u106 106),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2738 117),Z6370,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z372 68),Z3841,Z7712,(R u68 Z372 68)⟩,⟨(R u57 Z1242 57),(R Z5001 u15 15),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u48 Z2045 48),(R Z5529 u124 124),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2906,(R Z6688 u64 64),Z2906,Z2906⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4194 u23 23) u87 87),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1398,Z5134,Z1398,Z1398⟩,⟨(R Z2266 u43 43),Z5746,(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨(R Z3077 u64 64),Z6986,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z751,Z4406,Z751,Z751⟩,⟨(R u1 Z1663 1),(R (R Z5263 u23 23) u87 87),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2607,Z6054,Z2607,Z2607⟩,⟨Z3384,(R Z7279 u46 46),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3446,(R Z7391 u64 64),(R u65 Z20 65)⟩,⟨(R u65 Z845 65),Z4547,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1763 u106 106),(R (R (R Z5300 u23 23) u87 87) u124 124),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2665,Z6162,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z213 65),Z3692,Z7586,(R u65 Z213 65)⟩,⟨(R u117 Z1056 117),(R (R (R Z4929 u15 15) u23 23) u87 87),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1961,(R Z5421 u106 106),Z1961,Z1961⟩,⟨(R u53 Z2759 53),(R Z6478 u46 46),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z428 65),Z3882,(R Z7787 u46 46),(R u65 Z428 65)⟩,⟨(R Z1313 u30 30),(R Z5042 u15 15),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R u57 Z2100 57),(R Z5574 u124 124),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2935 121),(R Z6789 u46 46),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z638,(R (R Z4236 u23 23) u87 87),Z638,Z638⟩,⟨(R Z1469 u30 30),Z5192,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R Z2395 u106 106) u112 112),(R Z5788 u106 106),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨(R u94 Z3204 94),Z7070,(R u94 Z3204 94),(R u94 Z3204 94)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3527,Z7438,(R u4 (R u1 Z37 1) 4)⟩,⟨Z908,Z4636,Z908,Z908⟩,⟨Z1818,(R Z5317 u106 106),Z1818,Z1818⟩,⟨Z2693,Z6246,Z2693,Z2693⟩⟩,⟨⟨Z277,Z3759,(R Z7639 u46 46),Z277⟩,⟨(R u94 Z1107 94),(R (R Z4949 u15 15) u124 124),(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨Z1986,Z5462,Z1986,Z1986⟩,⟨(R u53 Z2807 53),Z6570,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R (R Z515 u15 15) u43 43),(R Z4060 u15 15),(R Z7837 u46 46),(R (R Z515 u15 15) u43 43)⟩,⟨Z1347,(R (R Z5061 u23 23) u87 87),Z1347,Z1347⟩,⟨(R u107 Z2216 107),(R (R Z5669 u106 106) u124 124),(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨(R u57 Z2952 57),Z6858,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u78 Z691 78),Z4271,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u94 (R u78 Z1543 78) 94),(R (R Z5216 u23 23) u87 87),(R u94 (R u78 Z1543 78) 94),(R u94 (R u78 Z1543 78) 94)⟩,⟨(R Z2451 u112 112),Z5865,(R Z2451 u112 112),(R Z2451 u112 112)⟩,⟨Z3292,Z7125,Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3581,(R Z7478 u64 64),(R u4 Z145 4)⟩,⟨(R Z964 u87 87),Z4696,(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R u68 Z1859 68),Z5359,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2724 53),Z6318,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z340 4),Z3806,(R Z7683 u46 46),(R u4 Z340 4)⟩,⟨(R u32 Z1200 32),(R Z4973 u15 15),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2024,Z5499,Z2024,Z2024⟩,⟨(R Z2883 u64 64),(R Z6650 u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4152 u106 106),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1379,Z5087,Z1379,Z1379⟩,⟨(R u107 Z2237 107),(R Z5706 u124 124),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u121 Z3036 121),Z6935,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z739,Z4352,Z739,Z739⟩,⟨(R Z1602 u96 96),(R (R Z5247 u23 23) u87 87),(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6006,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3352,(R Z7201 u64 64),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3635,Z7520,(R u68 Z169 68)⟩,⟨(R u68 Z999 68),Z4732,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1907 117),Z5393,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2742 117),(R Z6386 u46 46),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z379 68),Z3860,(R Z7719 u46 46),(R u68 Z379 68)⟩,⟨(R u57 Z1253 57),(R Z5007 u15 15),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2057,Z5534,Z2057,Z2057⟩,⟨Z2910,(R (R Z6700 u46 46) u64 64),Z2910,Z2910⟩⟩,⟨⟨Z595,(R (R Z4199 u23 23) u87 87),Z595,Z595⟩,⟨(R u32 Z1406 32),Z5146,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R Z2316 u46 46),(R Z5750 u124 124),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z6991 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z755,Z4417,Z755,Z755⟩,⟨(R u65 Z1694 65),(R (R Z5267 u23 23) u87 87),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2611,Z6078,Z2611,Z2611⟩,⟨Z3390,(R (R Z7289 u46 46) u64 64),Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3488,Z7400,(R u65 Z25 65)⟩,⟨Z859,Z4552,Z859,Z859⟩,⟨Z1777,(R (R (R Z5304 u23 23) u87 87) u124 124),Z1777,Z1777⟩,⟨Z2669,Z6178,Z2669,Z2669⟩⟩,⟨⟨Z225,Z3710,(R Z7611 u64 64),Z225⟩,⟨(R u117 Z1069 117),(R (R (R (R Z4934 u15 15) u23 23) u87 87) u124 124),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1968,Z5427,Z1968,Z1968⟩,⟨(R u53 Z2763 53),(R Z6491 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z440,Z3886,(R Z7802 u64 64),Z440⟩,⟨(R u94 Z1320 94),(R Z5047 u15 15),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5579,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u121 Z2939 121),(R Z6825 u46 46),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z651,(R (R (R Z4244 u23 23) u87 87) u124 124),Z651,Z651⟩,⟨Z1473,(R (R Z5197 u23 23) u87 87),Z1473,Z1473⟩,⟨(R u48 Z2409 48),Z5831,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨(R Z3232 u64 64),Z7087,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3534,Z7442,(R u68 (R u65 Z63 65) 68)⟩,⟨Z915,Z4644,Z915,Z915⟩,⟨(R u4 Z1828 4),Z5323,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2699,Z6270,Z2699,Z2699⟩⟩,⟨⟨(R (R Z306 u15 15) u23 23),Z3775,(R Z7656 u46 46),(R (R Z306 u15 15) u23 23)⟩,⟨Z1114,(R Z4955 u15 15),Z1114,Z1114⟩,⟨Z2001,(R Z5469 u106 106),Z2001,Z2001⟩,⟨(R u53 Z2818 53),Z6602,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u107 Z526 107),(R Z4080 u15 15),(R Z7842 u64 64),(R u107 Z526 107)⟩,⟨Z1359,(R (R Z5067 u23 23) u87 87),Z1359,Z1359⟩,⟨(R u107 Z2221 107),Z5682,(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R u57 Z2956 57),(R Z6873 u64 64),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u94 (R u78 Z695 78) 94),Z4296,(R u94 (R u78 Z695 78) 94),(R u94 (R u78 Z695 78) 94)⟩,⟨(R (R u94 Z1548 94) u96 96),(R (R Z5220 u23 23) u87 87),(R (R u94 Z1548 94) u96 96),(R (R u94 Z1548 94) u96 96)⟩,⟨(R u48 Z2472 48),(R Z5869 u124 124),(R u48 Z2472 48),(R u48 Z2472 48)⟩,⟨(R (R Z3314 u96 96) u112 112),Z7146,(R (R Z3314 u96 96) u112 112),(R (R Z3314 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3594,(R Z7484 u46 46),(R u4 Z156 4)⟩,⟨(R Z969 u87 87),Z4705,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u68 Z1864 68),Z5367,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2728 53),(R Z6334 u46 46),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u4 Z347 4),Z3828,Z7699,(R u4 Z347 4)⟩,⟨Z1224,(R Z4977 u15 15),Z1224,Z1224⟩,⟨Z2028,(R Z5503 u124 124),Z2028,Z2028⟩,⟨Z2892,Z6666,Z2892,Z2892⟩⟩,⟨⟨(R u4 Z564 4),Z4175,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1389,Z5101,Z1389,Z1389⟩,⟨(R u107 Z2241 107),(R (R Z5714 u106 106) u124 124),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u121 Z3040 121),Z6948,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨Z743,(R Z4360 u124 124),Z743,Z743⟩,⟨(R u32 Z1612 32),(R (R Z5253 u23 23) u87 87),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2576,Z6022,Z2576,Z2576⟩,⟨Z3359,(R Z7234 u46 46),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3645,Z7554,(R u68 Z173 68)⟩,⟨(R u68 Z1008 68),(R Z4907 u15 15),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 Z1914 117),(R Z5405 u124 124),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2747 117),Z6406,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u1 Z395 1),Z3864,(R Z7723 u46 46),(R u1 Z395 1)⟩,⟨(R u121 Z1271 121),(R Z5011 u15 15),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2066,Z5541,Z2066,Z2066⟩,⟨(R u57 Z2918 57),(R Z6712 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R (R Z4210 u23 23) u87 87),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1418,(R (R Z5154 u106 106) u124 124),Z1418,Z1418⟩,⟨Z2321,(R (R Z5765 u106 106) u124 124),Z2321,Z2321⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7023 u46 46),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u48 (R u32 Z777 32) 48),(R Z4504 u124 124),(R u48 (R u32 Z777 32) 48),(R u48 (R u32 Z777 32) 48)⟩,⟨Z1720,(R (R (R Z5273 u23 23) u87 87) u106 106),Z1720,Z1720⟩,⟨Z2623,(R Z6098 u64 64),Z2623,Z2623⟩,⟨Z3417,Z7296,Z3417,Z3417⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3425,Z7348,(R u1 Z9 1)⟩,⟨Z811,(R Z4516 u106 106),Z811,Z811⟩,⟨Z1735,(R (R Z5287 u23 23) u87 87),Z1735,Z1735⟩,⟨Z2649,Z6126,Z2649,Z2649⟩⟩,⟨⟨(R u1 Z181 1),Z3674,(R Z7566 u64 64),(R u1 Z181 1)⟩,⟨(R u68 Z1016 68),(R Z4920 u15 15),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z1945 u46 46),Z5410,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2752 117),(R Z6434 u46 46),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u1 Z404 1),Z3875,(R (R Z7729 u46 46) u64 64),(R u1 Z404 1)⟩,⟨(R u121 Z1280 121),(R (R Z5020 u15 15) u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2079,Z5560,Z2079,Z2079⟩,⟨(R u57 Z2928 57),(R Z6747 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u78 Z629 78),(R (R (R Z4215 u23 23) u87 87) u106 106),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R (R Z1443 u96 96) u124 124),Z5170,(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨Z2345,(R Z5779 u106 106),Z2345,Z2345⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),(R Z7035 u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3498,Z7427,(R u65 Z30 65)⟩,⟨Z885,(R (R Z4580 u106 106) u124 124),Z885,Z885⟩,⟨Z1797,(R (R Z5309 u23 23) u87 87),Z1797,Z1797⟩,⟨Z2675,Z6214,Z2675,Z2675⟩⟩,⟨⟨(R Z253 u14 14),Z3735,(R Z7626 u64 64),(R Z253 u14 14)⟩,⟨Z1088,(R Z4940 u15 15),Z1088,Z1088⟩,⟨Z1974,Z5450,Z1974,Z1974⟩,⟨(R u117 Z2784 117),Z6514,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z464,(R Z4052 u15 15),(R Z7819 u46 46),Z464⟩,⟨(R u94 Z1331 94),(R Z5053 u15 15),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨Z2151,Z5657,Z2151,Z2151⟩,⟨(R u121 Z2945 121),Z6834,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u94 (R u78 Z684 78) 94),(R (R Z4251 u23 23) u87 87),(R u94 (R u78 Z684 78) 94),(R u94 (R u78 Z684 78) 94)⟩,⟨Z1499,(R (R Z5206 u23 23) u87 87),Z1499,Z1499⟩,⟨Z2441,Z5837,Z2441,Z2441⟩,⟨Z3244,Z7112,Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3566,Z7461,(R u4 (R u1 Z90 1) 4)⟩,⟨Z941,(R Z4683 u124 124),Z941,Z941⟩,⟨(R u4 Z1837 4),Z5332,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2715,(R Z6290 u64 64),Z2715,Z2715⟩⟩,⟨⟨Z329,Z3783,(R Z7672 u64 64),Z329⟩,⟨Z1121,(R Z4962 u15 15),Z1121,Z1121⟩,⟨Z2010,Z5484,Z2010,Z2010⟩,⟨(R u117 Z2843 117),Z6622,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u107 Z538 107),(R (R Z4110 u15 15) u124 124),(R Z7848 u64 64),(R u107 Z538 107)⟩,⟨Z1370,(R (R Z5072 u23 23) u87 87),Z1370,Z1370⟩,⟨(R u107 Z2228 107),(R Z5695 u124 124),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2999,(R Z6883 u64 64),Z2999,Z2999⟩⟩,⟨⟨Z732,Z4309,Z732,Z732⟩,⟨Z1566,(R (R Z5227 u23 23) u87 87),Z1566,Z1566⟩,⟨Z2507,Z5966,Z2507,Z2507⟩,⟨Z3321,(R Z7162 u64 64),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3615,(R Z7500 u64 64),(R u68 Z162 68)⟩,⟨(R u4 Z980 4),Z4719,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u53 Z1885 53),Z5372,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2735 53),Z6350,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z365 68),Z3835,(R Z7708 u46 46),(R u68 Z365 68)⟩,⟨(R Z1234 u96 96),(R Z4998 u15 15),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u48 Z2038 48),Z5521,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2903,Z6678,Z2903,Z2903⟩⟩,⟨⟨(R u68 Z581 68),Z4188,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1394,Z5109,Z1394,Z1394⟩,⟨Z2258,Z5742,Z2258,Z2258⟩,⟨(R Z3073 u64 64),(R Z6981 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z748,Z4380,Z748,Z748⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R (R Z5258 u23 23) u87 87) u106 106),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨Z2600,Z6042,Z2600,Z2600⟩,⟨Z3378,(R Z7264 u64 64),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3441,(R Z7382 u64 64),(R u1 Z14 1)⟩,⟨Z833,Z4540,Z833,Z833⟩,⟨(R Z1760 u106 106),(R (R Z5291 u23 23) u87 87),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2661,Z6150,Z2661,Z2661⟩⟩,⟨⟨(R u65 Z207 65),Z3684,Z7576,(R u65 Z207 65)⟩,⟨(R u53 Z1041 53),(R (R (R Z4925 u15 15) u23 23) u87 87),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1952,(R Z5415 u124 124),Z1952,Z1952⟩,⟨(R u53 Z2756 53),Z6462,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z422 65),Z3879,(R Z7781 u64 64),(R u65 Z422 65)⟩,⟨Z1302,(R (R Z5033 u15 15) u124 124),Z1302,Z1302⟩,⟨Z2083,Z5564,Z2083,Z2083⟩,⟨(R u121 Z2932 121),Z6781,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u78 Z634 78),(R (R Z4230 u23 23) u87 87),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1447,Z5186,Z1447,Z1447⟩,⟨(R u78 Z2383 78),(R (R Z5783 u106 106) u124 124),(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨(R u94 Z3197 94),Z7047,(R u94 Z3197 94),(R u94 Z3197 94)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3505,Z7432,(R u65 Z34 65)⟩,⟨Z897,(R Z4588 u106 106),Z897,Z897⟩,⟨(R u107 Z1805 107),Z5313,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2681,(R Z6232 u64 64),Z2681,Z2681⟩⟩,⟨⟨Z264,Z3741,Z7634,Z264⟩,⟨(R Z1101 u30 30),(R Z4946 u15 15),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1982,(R Z5454 u106 106),Z1982,Z1982⟩,⟨(R u117 Z2788 117),Z6526,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R Z490 u106 106),(R (R (R Z4056 u15 15) u23 23) u87 87),(R Z7831 u64 64),(R Z490 u106 106)⟩,⟨Z1342,(R (R Z5057 u23 23) u87 87),Z1342,Z1342⟩,⟨Z2160,Z5661,Z2160,Z2160⟩,⟨(R u57 Z2949 57),(R Z6838 u64 64),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u94 (R u78 Z688 78) 94),Z4260,(R u94 (R u78 Z688 78) 94),(R u94 (R u78 Z688 78) 94)⟩,⟨(R u94 (R u78 Z1534 78) 94),(R (R Z5211 u23 23) u87 87),(R u94 (R u78 Z1534 78) 94),(R u94 (R u78 Z1534 78) 94)⟩,⟨(R u107 Z2445 107),(R Z5860 u124 124),(R u107 Z2445 107),(R u107 Z2445 107)⟩,⟨Z3259,Z7120,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3572,Z7472,(R u68 (R u65 Z116 65) 68)⟩,⟨Z947,Z4691,Z947,Z947⟩,⟨(R u68 Z1853 68),(R Z5337 u124 124),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2721 53),Z6302,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z334,Z3799,(R Z7678 u46 46),Z334⟩,⟨(R u32 Z1193 32),(R Z4968 u15 15),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2016,Z5494,Z2016,Z2016⟩,⟨Z2878,(R Z6638 u46 46),Z2878,Z2878⟩⟩,⟨⟨(R u4 Z551 4),(R Z4120 u15 15),(R Z7852 u64 64),(R u4 Z551 4)⟩,⟨Z1375,(R Z5078 u106 106),Z1375,Z1375⟩,⟨(R u107 Z2234 107),Z5701,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u57 Z3010 57),(R Z6931 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z736,(R Z4332 u106 106),Z736,Z736⟩,⟨Z1598,(R (R (R Z5232 u23 23) u87 87) u124 124),Z1598,Z1598⟩,⟨(R u57 (R u53 Z2525 53) 57),Z5994,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3339,(R Z7172 u64 64),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3621,Z7510,(R u68 Z166 68)⟩,⟨(R u4 Z987 4),(R Z4728 u124 124),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1900 117),(R (R Z5379 u106 106) u124 124),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2739 117),Z6374,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z373 68),Z3854,Z7715,(R u68 Z373 68)⟩,⟨(R u57 Z1244 57),(R (R Z5002 u15 15) u106 106),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u48 Z2047 48),Z5530,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2907,(R Z6690 u46 46),Z2907,Z2907⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4196 u23 23) u87 87),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u32 Z1399 32),(R Z5135 u124 124),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R (R (R Z2294 u106 106) u112 112) u124 124),(R Z5747 u124 124),(R (R (R Z2294 u106 106) u112 112) u124 124),(R (R (R Z2294 u106 106) u112 112) u124 124)⟩,⟨(R Z3078 u64 64),(R Z6988 u46 46),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z752,Z4408,Z752,Z752⟩,⟨Z1680,(R (R Z5264 u23 23) u87 87),Z1680,Z1680⟩,⟨Z2608,Z6058,Z2608,Z2608⟩,⟨Z3385,Z7280,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3447,(R (R Z7394 u46 46) u64 64),(R u65 Z21 65)⟩,⟨(R u65 Z849 65),Z4548,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1764 u106 106),(R (R Z5301 u23 23) u87 87),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2666,(R Z6166 u64 64),Z2666,Z2666⟩⟩,⟨⟨(R u65 Z214 65),Z3696,(R Z7587 u64 64),(R u65 Z214 65)⟩,⟨(R u117 Z1058 117),(R (R (R Z4931 u15 15) u23 23) u87 87),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1963,Z5423,Z1963,Z1963⟩,⟨(R u53 Z2760 53),Z6486,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z430 65),Z3883,(R Z7790 u64 64),(R u65 Z430 65)⟩,⟨(R Z1314 u30 30),(R Z5043 u15 15),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨(R u57 Z2102 57),Z5575,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2936 121),(R Z6792 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z639,(R (R Z4238 u23 23) u87 87),Z639,Z639⟩,⟨(R Z1470 u30 30),(R (R Z5193 u23 23) u87 87),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2401,Z5824,Z2401,Z2401⟩,⟨Z3205,Z7071,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3528,Z7439,(R u4 (R u1 Z38 1) 4)⟩,⟨Z911,(R Z4640 u124 124),Z911,Z911⟩,⟨(R u4 Z1822 4),Z5319,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2695,Z6250,Z2695,Z2695⟩⟩,⟨⟨Z281,Z3760,Z7641,Z281⟩,⟨Z1108,(R Z4951 u15 15),Z1108,Z1108⟩,⟨Z1995,Z5463,Z1995,Z1995⟩,⟨(R u53 Z2808 53),Z6578,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R (R Z518 u15 15) u43 43),(R Z4064 u15 15),(R Z7838 u46 46),(R (R Z518 u15 15) u43 43)⟩,⟨Z1348,(R (R Z5062 u23 23) u87 87),Z1348,Z1348⟩,⟨(R u107 Z2217 107),(R Z5670 u106 106),(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R u57 Z2953 57),(R Z6862 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u94 (R u78 Z692 78) 94),Z4272,(R u94 (R u78 Z692 78) 94),(R u94 (R u78 Z692 78) 94)⟩,⟨(R u94 Z1544 94),(R (R Z5217 u23 23) u87 87),(R u94 Z1544 94),(R u94 Z1544 94)⟩,⟨(R u48 Z2459 48),(R Z5866 u124 124),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨(R (R Z3311 u112 112) u124 124),Z7126,(R (R Z3311 u112 112) u124 124),(R (R Z3311 u112 112) u124 124)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3589,(R Z7479 u46 46),(R u4 Z147 4)⟩,⟨(R Z966 u87 87),(R Z4699 u124 124),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u68 Z1860 68),(R Z5360 u124 124),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2725 53),Z6322,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z341 4),Z3823,(R (R Z7684 u46 46) u64 64),(R u4 Z341 4)⟩,⟨(R u32 Z1202 32),(R Z4974 u15 15),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2025,(R Z5500 u124 124),Z2025,Z2025⟩,⟨(R Z2884 u64 64),Z6654,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u4 Z560 4),Z4157,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1381,Z5088,Z1381,Z1381⟩,⟨(R u107 Z2238 107),Z5707,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u121 (R u107 Z3037 107) 121),Z6940,(R u121 (R u107 Z3037 107) 121),(R u121 (R u107 Z3037 107) 121)⟩⟩,⟨⟨Z740,Z4354,Z740,Z740⟩,⟨(R (R Z1603 u87 87) u96 96),(R (R (R Z5248 u23 23) u87 87) u106 106),(R (R Z1603 u87 87) u96 96),(R (R Z1603 u87 87) u96 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6010,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3353,Z7221,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3637,Z7540,(R u68 Z170 68)⟩,⟨(R u68 Z1002 68),(R (R (R Z4904 u15 15) u23 23) u87 87),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1909 117),(R Z5394 u124 124),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2743 117),Z6394,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z387,Z3861,Z7720,Z387⟩,⟨(R u57 Z1254 57),(R Z5008 u15 15),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2059,Z5538,Z2059,Z2059⟩,⟨Z2911,(R Z6706 u64 64),Z2911,Z2911⟩⟩,⟨⟨Z599,(R (R Z4200 u23 23) u87 87),Z599,Z599⟩,⟨(R u32 Z1407 32),Z5147,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R Z2318 u46 46),(R Z5751 u124 124),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7008 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z756,Z4419,Z756,Z756⟩,⟨(R u65 Z1698 65),(R (R (R Z5269 u23 23) u87 87) u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2613,(R Z6086 u46 46),Z2613,Z2613⟩,⟨Z3412,(R Z7291 u64 64),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3489,(R Z7407 u46 46),(R u65 Z26 65)⟩,⟨Z864,(R Z4560 u106 106),Z864,Z864⟩,⟨(R Z1787 u43 43),(R (R Z5305 u23 23) u87 87),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2670,Z6186,Z2670,Z2670⟩⟩,⟨⟨Z228,Z3712,(R Z7617 u64 64),Z228⟩,⟨(R Z1070 u87 87),(R (R (R Z4935 u15 15) u23 23) u87 87),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z1969,(R Z5428 u124 124),Z1969,Z1969⟩,⟨(R u117 Z2780 117),(R Z6492 u64 64),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z450,(R Z3898 u15 15),(R Z7807 u64 64),Z450⟩,⟨(R u94 Z1325 94),(R (R Z5048 u15 15) u124 124),(R u94 Z1325 94),(R u94 Z1325 94)⟩,⟨(R u121 Z2126 121),Z5583,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2940 121),(R Z6828 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u78 Z679 78),(R (R Z4246 u23 23) u87 87),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u94 Z1475 94),(R (R (R Z5198 u23 23) u87 87) u106 106),(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨Z2415,(R Z5832 u124 124),Z2415,Z2415⟩,⟨(R Z3233 u64 64),(R Z7091 u46 46),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3548,(R Z7443 u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨Z916,Z4648,Z916,Z916⟩,⟨(R u4 Z1831 4),Z5325,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2704,Z6274,Z2704,Z2704⟩⟩,⟨⟨(R (R Z307 u15 15) u23 23),Z3776,(R Z7659 u64 64),(R (R Z307 u15 15) u23 23)⟩,⟨(R u94 Z1116 94),(R (R Z4956 u15 15) u106 106),(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨Z2003,(R (R Z5470 u106 106) u124 124),Z2003,Z2003⟩,⟨(R u53 Z2820 53),Z6606,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u107 Z529 107),(R (R Z4084 u15 15) u106 106),(R Z7843 u46 46),(R u107 Z529 107)⟩,⟨Z1362,(R (R Z5068 u23 23) u87 87),Z1362,Z1362⟩,⟨(R u107 Z2222 107),Z5683,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R u121 Z2977 121),(R Z6877 u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u78 Z696 78),Z4300,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1553,(R (R Z5221 u23 23) u87 87),Z1553,Z1553⟩,⟨(R (R u48 (R Z2475 u46 46) 48) u64 64),Z5871,(R (R u48 (R Z2475 u46 46) 48) u64 64),(R (R u48 (R Z2475 u46 46) 48) u64 64)⟩,⟨(R (R (R Z3315 u96 96) u112 112) u124 124),(R Z7151 u64 64),(R (R (R Z3315 u96 96) u112 112) u124 124),(R (R (R Z3315 u96 96) u112 112) u124 124)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3595,(R (R Z7485 u46 46) u64 64),(R u4 Z157 4)⟩,⟨Z970,Z4707,Z970,Z970⟩,⟨Z1871,Z5368,Z1871,Z1871⟩,⟨(R u53 Z2729 53),Z6338,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z351 4),Z3829,(R Z7701 u46 46),(R u4 Z351 4)⟩,⟨(R (R Z1229 u87 87) u96 96),(R Z4978 u15 15),(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,⟨Z2029,Z5505,Z2029,Z2029⟩,⟨Z2895,(R Z6669 u64 64),Z2895,Z2895⟩⟩,⟨⟨(R u4 Z566 4),(R Z4180 u124 124),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1390,Z5103,Z1390,Z1390⟩,⟨Z2242,(R Z5716 u106 106),Z2242,Z2242⟩,⟨(R u121 (R u107 Z3041 107) 121),(R Z6958 u64 64),(R u121 (R u107 Z3041 107) 121),(R u121 (R u107 Z3041 107) 121)⟩⟩,⟨⟨Z744,Z4364,Z744,Z744⟩,⟨(R u32 Z1614 32),(R (R Z5254 u23 23) u87 87),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2581,(R Z6026 u64 64),Z2581,Z2581⟩,⟨Z3372,(R Z7237 u64 64),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3647,Z7555,(R u68 Z174 68)⟩,⟨(R u68 Z1010 68),(R Z4910 u15 15),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1917 117),Z5406,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2748 117),Z6418,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u1 Z396 1),Z3866,Z7724,(R u1 Z396 1)⟩,⟨(R u121 Z1274 121),(R (R Z5013 u15 15) u106 106),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2068,(R Z5546 u106 106),Z2068,Z2068⟩,⟨(R u57 Z2920 57),Z6717,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R (R Z4211 u23 23) u87 87),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1422,(R Z5156 u106 106),Z1422,Z1422⟩,⟨Z2323,(R Z5774 u106 106),Z2323,Z2323⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7026 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u48 (R u32 Z778 32) 48),Z4508,(R u48 (R u32 Z778 32) 48),(R u48 (R u32 Z778 32) 48)⟩,⟨Z1723,(R (R (R (R Z5274 u23 23) u87 87) u106 106) u124 124),Z1723,Z1723⟩,⟨Z2634,(R Z6100 u64 64),Z2634,Z2634⟩,⟨Z3418,Z7301,Z3418,Z3418⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3427,Z7350,(R u1 Z11 1)⟩,⟨(R u1 Z814 1),Z4524,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1736,(R (R Z5288 u23 23) u87 87),Z1736,Z1736⟩,⟨Z2658,Z6138,Z2658,Z2658⟩⟩,⟨⟨(R u1 Z186 1),Z3675,Z7567,(R u1 Z186 1)⟩,⟨Z1018,(R (R (R Z4921 u15 15) u23 23) u87 87),Z1018,Z1018⟩,⟨(R Z1948 u46 46),Z5411,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2753,Z6442,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z415 65),Z3876,(R Z7731 u64 64),(R u65 Z415 65)⟩,⟨Z1282,(R Z5030 u15 15),Z1282,Z1282⟩,⟨(R Z2080 u112 112),Z5561,(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨(R u57 Z2929 57),(R Z6763 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u78 Z631 78),(R (R (R Z4216 u23 23) u87 87) u106 106),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R Z1444 u124 124),Z5171,(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨Z2346,(R (R Z5780 u106 106) u124 124),Z2346,Z2346⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),(R Z7036 u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3500,Z7428,(R u65 Z31 65)⟩,⟨Z887,(R Z4584 u106 106),Z887,Z887⟩,⟨(R u107 Z1799 107),(R (R (R Z5310 u23 23) u87 87) u124 124),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2677,(R Z6218 u46 46),Z2677,Z2677⟩⟩,⟨⟨(R Z254 u14 14),Z3737,(R (R Z7629 u46 46) u64 64),(R Z254 u14 14)⟩,⟨(R Z1098 u30 30),(R Z4941 u15 15),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1975,(R Z5451 u124 124),Z1975,Z1975⟩,⟨(R u117 Z2785 117),(R Z6517 u46 46),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R Z466 u14 14),(R (R (R Z4053 u15 15) u23 23) u87 87),(R Z7822 u64 64),(R Z466 u14 14)⟩,⟨Z1334,(R (R Z5054 u15 15) u124 124),Z1334,Z1334⟩,⟨Z2152,Z5658,Z2152,Z2152⟩,⟨Z2946,(R Z6835 u46 46),Z2946,Z2946⟩⟩,⟨⟨(R u78 Z685 78),(R (R Z4252 u23 23) u87 87),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u94 Z1531 94),(R (R Z5207 u23 23) u87 87),(R u94 Z1531 94),(R u94 Z1531 94)⟩,⟨Z2442,Z5855,Z2442,Z2442⟩,⟨Z3246,(R Z7114 u46 46),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3568,(R Z7464 u46 46),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z942 u23 23),(R Z4684 u124 124),(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R u4 Z1838 4),Z5334,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R Z2716 u124 124),(R Z6292 u64 64),(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R Z330 u87 87),Z3784,(R Z7674 u46 46),(R Z330 u87 87)⟩,⟨(R u94 Z1122 94),(R (R Z4963 u15 15) u124 124),(R u94 Z1122 94),(R u94 Z1122 94)⟩,⟨Z2011,(R Z5485 u124 124),Z2011,Z2011⟩,⟨(R u117 Z2844 117),(R Z6626 u64 64),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z540,(R (R Z4112 u15 15) u124 124),(R Z7849 u46 46),Z540⟩,⟨Z1372,Z5074,Z1372,Z1372⟩,⟨(R u107 Z2230 107),Z5698,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u57 Z3000 57),Z6895,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z733,Z4311,Z733,Z733⟩,⟨Z1591,(R (R Z5229 u23 23) u87 87),Z1591,Z1591⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5970,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3323,(R Z7166 u64 64),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3616,Z7501,(R u68 Z163 68)⟩,⟨(R u4 Z982 4),Z4720,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u53 Z1887 53),(R Z5374 u106 106),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u53 Z2736 53),Z6354,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3837,Z7710,(R u68 Z366 68)⟩,⟨Z1235,(R (R Z4999 u15 15) u124 124),Z1235,Z1235⟩,⟨(R u48 Z2041 48),Z5526,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2904,Z6682,Z2904,Z2904⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4190 u23 23) u87 87),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u32 Z1395 32),(R Z5112 u124 124),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u48 Z2259 48),(R Z5744 u124 124),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3074 u64 64),Z6984,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z749,(R Z4384 u106 106),Z749,Z749⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R Z5260 u23 23) u87 87),(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨Z2602,Z6046,Z2602,Z2602⟩,⟨Z3380,(R Z7271 u64 64),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3443,Z7385,(R u1 Z15 1)⟩,⟨(R u65 Z840 65),(R Z4544 u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1761,(R (R Z5298 u23 23) u87 87),Z1761,Z1761⟩,⟨Z2662,(R Z6154 u46 46),Z2662,Z2662⟩⟩,⟨⟨(R u65 Z208 65),Z3690,(R Z7577 u64 64),(R u65 Z208 65)⟩,⟨(R u53 Z1043 53),(R (R (R Z4926 u15 15) u23 23) u87 87),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1954,(R Z5416 u124 124),Z1954,Z1954⟩,⟨(R u53 Z2757 53),Z6470,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u65 Z424 65),Z3880,(R Z7783 u46 46),(R u65 Z424 65)⟩,⟨(R Z1310 u30 30),(R Z5034 u15 15),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R u57 Z2089 57),Z5565,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2933 121),Z6782,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u78 Z635 78),(R (R Z4234 u23 23) u87 87),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1459,Z5189,Z1459,Z1459⟩,⟨(R u78 Z2384 78),(R Z5785 u106 106),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R u94 Z3199 94),(R Z7052 u64 64),(R u94 Z3199 94),(R u94 Z3199 94)⟩⟩⟩,⟨⟨⟨Z35,Z3506,(R Z7433 u64 64),Z35⟩,⟨Z899,Z4626,Z899,Z899⟩,⟨(R u107 Z1808 107),Z5315,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2691,Z6234,Z2691,Z2691⟩⟩,⟨⟨(R u78 Z269 78),Z3756,Z7637,(R u78 Z269 78)⟩,⟨(R u94 Z1104 94),(R Z4947 u15 15),(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨Z1984,Z5456,Z1984,Z1984⟩,⟨(R u117 Z2789 117),(R Z6529 u64 64),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z493,(R Z4057 u15 15),(R Z7833 u46 46),Z493⟩,⟨Z1343,(R (R Z5058 u23 23) u87 87),Z1343,Z1343⟩,⟨(R Z2161 u46 46),(R Z5666 u106 106),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z2950 57),(R Z6852 u46 46),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u78 Z689 78),Z4265,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u94 Z1535 94),(R (R (R Z5212 u23 23) u87 87) u106 106),(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨(R u107 Z2446 107),(R Z5861 u124 124),(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3260,Z7123,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3574,(R Z7473 u64 64),(R u68 (R u65 Z117 65) 68)⟩,⟨Z952,Z4692,Z952,Z952⟩,⟨(R u68 Z1854 68),Z5339,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2722 53),Z6306,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3800,(R Z7681 u64 64),(R u4 Z335 4)⟩,⟨(R u32 Z1196 32),(R (R Z4969 u15 15) u106 106),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2021,Z5495,Z2021,Z2021⟩,⟨(R Z2880 u64 64),Z6642,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4122 u23 23) u87 87),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1377,Z5080,Z1377,Z1377⟩,⟨(R u107 Z2235 107),(R Z5702 u124 124),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u57 Z3012 57),Z6932,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z737,Z4346,Z737,Z737⟩,⟨(R (R Z1600 u87 87) u96 96),(R (R Z5233 u23 23) u87 87),(R (R Z1600 u87 87) u96 96),(R (R Z1600 u87 87) u96 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5998,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3341,(R Z7187 u64 64),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3632,(R Z7511 u64 64),(R u68 Z167 68)⟩,⟨(R u4 Z989 4),Z4730,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1903 117),(R Z5380 u106 106),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2740 117),Z6378,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z377 68),Z3858,(R Z7717 u64 64),(R u68 Z377 68)⟩,⟨(R u57 Z1245 57),(R Z5004 u15 15),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u48 Z2050 48),Z5531,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2908,(R Z6694 u46 46),Z2908,Z2908⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4197 u23 23) u87 87),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u32 Z1401 32),Z5137,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2295,Z5748,Z2295,Z2295⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6989,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z753,(R Z4412 u124 124),Z753,Z753⟩,⟨(R u65 Z1689 65),(R (R (R Z5265 u23 23) u87 87) u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2609,Z6070,Z2609,Z2609⟩,⟨Z3386,(R Z7282 u64 64),Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3477,(R Z7396 u64 64),(R u65 Z22 65)⟩,⟨(R u65 Z851 65),Z4549,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1765,(R (R Z5302 u23 23) u87 87),Z1765,Z1765⟩,⟨Z2667,(R Z6168 u64 64),Z2667,Z2667⟩⟩,⟨⟨(R u65 Z218 65),Z3707,Z7599,(R u65 Z218 65)⟩,⟨(R u117 Z1059 117),(R (R (R Z4932 u15 15) u23 23) u87 87),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1965,Z5425,Z1965,Z1965⟩,⟨(R u53 Z2761 53),(R Z6489 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z431 65),Z3884,(R (R Z7793 u46 46) u64 64),(R u65 Z431 65)⟩,⟨Z1317,(R (R Z5044 u15 15) u124 124),Z1317,Z1317⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5576,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u121 Z2937 121),(R Z6805 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z640,(R (R Z4240 u23 23) u87 87),Z640,Z640⟩,⟨(R Z1471 u30 30),(R (R Z5194 u23 23) u87 87),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u48 Z2403 48),(R Z5825 u124 124),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3211,(R Z7081 u64 64),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3530,(R Z7440 u46 46),(R u4 (R u1 Z39 1) 4)⟩,⟨Z913,Z4641,Z913,Z913⟩,⟨(R u4 Z1825 4),Z5321,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2696,Z6258,Z2696,Z2696⟩⟩,⟨⟨(R (R Z302 u15 15) u23 23),Z3762,(R Z7642 u64 64),(R (R Z302 u15 15) u23 23)⟩,⟨(R u94 Z1110 94),(R Z4952 u15 15),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z1996,(R Z5465 u106 106),Z1996,Z1996⟩,⟨(R u53 Z2809 53),Z6594,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z522,(R Z4068 u15 15),(R (R Z7839 u46 46) u64 64),Z522⟩,⟨Z1349,(R (R (R Z5063 u23 23) u87 87) u106 106),Z1349,Z1349⟩,⟨(R u107 Z2219 107),(R Z5671 u106 106),(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R u57 Z2954 57),(R Z6868 u64 64),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u78 Z693 78),(R Z4275 u106 106),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u94 (R u78 Z1545 78) 94),(R (R Z5218 u23 23) u87 87),(R u94 (R u78 Z1545 78) 94),(R u94 (R u78 Z1545 78) 94)⟩,⟨(R u48 Z2461 48),(R Z5867 u124 124),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨(R (R Z3312 u96 96) u124 124),(R Z7127 u64 64),(R (R Z3312 u96 96) u124 124),(R (R Z3312 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3591,(R Z7482 u64 64),(R u4 Z152 4)⟩,⟨Z967,(R Z4700 u124 124),Z967,Z967⟩,⟨(R u68 Z1862 68),Z5362,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2726 53),Z6326,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u4 Z345 4),Z3826,(R Z7686 u64 64),(R u4 Z345 4)⟩,⟨(R Z1205 u23 23),(R Z4975 u15 15),(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨Z2026,Z5501,Z2026,Z2026⟩,⟨(R Z2885 u64 64),(R Z6658 u46 46),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u4 Z561 4),Z4159,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1384,Z5094,Z1384,Z1384⟩,⟨(R u107 Z2239 107),(R Z5712 u106 106),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u121 Z3038 121),(R Z6942 u46 46),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨Z741,Z4356,Z741,Z741⟩,⟨(R (R Z1604 u87 87) u96 96),(R (R Z5250 u23 23) u87 87),(R (R Z1604 u87 87) u96 96),(R (R Z1604 u87 87) u96 96)⟩,⟨Z2560,(R Z6014 u46 46),Z2560,Z2560⟩,⟨Z3355,(R Z7226 u64 64),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3641,Z7541,(R u68 Z171 68)⟩,⟨(R u68 Z1004 68),(R Z4905 u15 15),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1911 117),Z5403,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2744 117),(R Z6398 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u1 Z389 1),Z3862,Z7721,(R u1 Z389 1)⟩,⟨(R u121 Z1265 121),(R (R Z5009 u15 15) u124 124),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2060,(R Z5539 u124 124),Z2060,Z2060⟩,⟨(R u57 Z2914 57),(R Z6708 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z618,(R (R Z4206 u23 23) u87 87),Z618,Z618⟩,⟨(R u32 Z1412 32),(R Z5151 u106 106),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R Z2319 u46 46),Z5752,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7015 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z757,(R Z4476 u106 106),Z757,Z757⟩,⟨Z1706,(R (R (R Z5271 u23 23) u87 87) u106 106),Z1706,Z1706⟩,⟨Z2621,Z6090,Z2621,Z2621⟩,⟨Z3413,(R Z7292 u64 64),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3491,(R Z7410 u64 64),(R u65 Z27 65)⟩,⟨Z873,(R Z4574 u106 106),Z873,Z873⟩,⟨(R Z1789 u43 43),(R (R Z5306 u23 23) u87 87),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2671,Z6202,Z2671,Z2671⟩⟩,⟨⟨(R Z249 u14 14),Z3713,(R Z7619 u46 46),(R Z249 u14 14)⟩,⟨Z1076,(R (R (R Z4936 u15 15) u23 23) u87 87),Z1076,Z1076⟩,⟨Z1971,Z5443,Z1971,Z1971⟩,⟨(R u117 Z2781 117),Z6498,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z456,(R Z3935 u106 106),(R Z7811 u64 64),Z456⟩,⟨(R u94 Z1326 94),(R Z5049 u15 15),(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨(R u121 Z2128 121),(R Z5584 u124 124),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2942 121),Z6831,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u94 (R u78 Z681 78) 94),(R (R Z4247 u23 23) u87 87),(R u94 (R u78 Z681 78) 94),(R u94 (R u78 Z681 78) 94)⟩,⟨(R u94 Z1476 94),(R (R Z5200 u23 23) u87 87),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R u107 Z2438 107),Z5834,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨(R Z3234 u64 64),(R Z7094 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3550,Z7455,(R u68 (R u65 Z65 65) 68)⟩,⟨Z917,Z4674,Z917,Z917⟩,⟨(R u4 Z1833 4),Z5326,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2705,(R Z6278 u46 46),Z2705,Z2705⟩⟩,⟨⟨Z316,Z3778,Z7662,Z316⟩,⟨(R u94 Z1117 94),(R Z4958 u15 15),(R u94 Z1117 94),(R u94 Z1117 94)⟩,⟨Z2005,(R Z5472 u106 106),Z2005,Z2005⟩,⟨(R u117 Z2833 117),Z6610,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z531,(R Z4092 u15 15),(R Z7844 u46 46),Z531⟩,⟨Z1363,(R (R Z5069 u23 23) u87 87),Z1363,Z1363⟩,⟨(R u107 Z2224 107),(R Z5684 u124 124),(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨(R u121 Z2979 121),(R Z6879 u46 46),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u94 (R u78 Z697 78) 94),(R Z4302 u124 124),(R u94 (R u78 Z697 78) 94),(R u94 (R u78 Z697 78) 94)⟩,⟨(R u32 Z1554 32),(R (R Z5223 u23 23) u87 87),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R (R u48 (R Z2477 u46 46) 48) u64 64),(R Z5872 u124 124),(R (R u48 (R Z2477 u46 46) 48) u64 64),(R (R u48 (R Z2477 u46 46) 48) u64 64)⟩,⟨(R (R (R Z3316 u96 96) u112 112) u124 124),(R Z7157 u64 64),(R (R (R Z3316 u96 96) u112 112) u124 124),(R (R (R Z3316 u96 96) u112 112) u124 124)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3596,(R Z7487 u64 64),(R u4 Z158 4)⟩,⟨(R u4 Z973 4),Z4708,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u53 Z1874 53),Z5369,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2731 53),Z6342,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u4 Z352 4),Z3830,Z7703,(R u4 Z352 4)⟩,⟨(R (R Z1230 u87 87) u96 96),(R Z4991 u15 15),(R (R Z1230 u87 87) u96 96),(R (R Z1230 u87 87) u96 96)⟩,⟨Z2030,(R Z5506 u124 124),Z2030,Z2030⟩,⟨Z2897,(R Z6670 u64 64),Z2897,Z2897⟩⟩,⟨⟨(R u68 Z574 68),Z4185,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1391,Z5104,Z1391,Z1391⟩,⟨(R u48 Z2253 48),(R Z5729 u124 124),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3060,(R Z6970 u64 64),Z3060,Z3060⟩⟩,⟨⟨Z745,Z4367,Z745,Z745⟩,⟨(R u32 Z1623 32),(R (R (R Z5255 u23 23) u87 87) u124 124),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2582,(R Z6028 u64 64),Z2582,Z2582⟩,⟨Z3373,Z7242,Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z175,Z3651,(R Z7556 u64 64),Z175⟩,⟨(R u68 Z1012 68),(R Z4913 u15 15),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1924,Z5407,Z1924,Z1924⟩,⟨(R u117 Z2749 117),Z6422,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u1 Z398 1),Z3868,(R Z7726 u64 64),(R u1 Z398 1)⟩,⟨(R u121 Z1276 121),(R (R Z5016 u15 15) u106 106),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2072,(R (R Z5548 u106 106) u124 124),Z2072,Z2072⟩,⟨(R u57 Z2921 57),(R Z6730 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u78 Z626 78),(R (R Z4212 u23 23) u87 87),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1423,Z5166,Z1423,Z1423⟩,⟨Z2325,(R Z5775 u106 106),Z2325,Z2325⟩,⟨Z3158,(R Z7030 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u78 Z785 78),Z4509,(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1726,(R (R (R Z5275 u23 23) u87 87) u106 106),Z1726,Z1726⟩,⟨Z2635,Z6110,Z2635,Z2635⟩,⟨Z3420,Z7305,Z3420,Z3420⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33912 ok33912)
