import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s22254 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 688172) (lf 286731) (lf 286731)) (node (lf 15637815465) (lf 15234924564) (lf 15637815465) (lf 15637815465)) (node (lf 14430134419) (lf 990879885260718112) (lf 14430134419) (lf 14430134419)) (lf 16980549813)) (node (node (lf 11476885643) (lf 1135024765519495254) (lf 11476885643) (lf 11476885643)) (node (lf 1405189058262794264) (lf 124807858077766) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 8389402717) (lf 15570108510) (lf 8389402717) (lf 8389402717)) (lf 3473693)) (node (node (lf 118207768879251) (lf 138553498501216) (lf 118207768879251) (lf 118207768879251)) (node (lf 113812943986883) (lf 9396011020) (lf 113812943986883) (lf 113812943986883)) (lf 108203214782563847118798918) (lf 3342697)) (node (node (lf 1812127759) (lf 9150621001731984375886) (lf 1812127759) (lf 1812127759)) (node (lf 8707854109071898132676) (lf 8117459186528457113620) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 8389500973) (lf 1089620))) (node (node (node (lf 1597603) (lf 138550948364332) (lf 1597603) (lf 1597603)) (node (lf 90673421238057828838834188) (lf 1022431474957811738) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 52232641372183) (lf 11140841510) (lf 52232641372183) (lf 52232641372183)) (lf 13872496543863466164312)) (node (node (lf 783705509597364358) (lf 1135009372759359540) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 846779546229620890) (lf 5903597691702104670220) (lf 846779546229620890) (lf 846779546229620890)) (lf 6376054863) (lf 3309881)) (node (node (lf 10805780631) (lf 1080976073238118476) (lf 10805780631) (lf 10805780631)) (node (lf 5436416069) (lf 6936696425724523053070) (lf 5436416069) (lf 5436416069)) (lf 66527500738633) (lf 3187075)) (node (node (lf 123156108083344) (lf 9150611998930776129622) (lf 123156108083344) (lf 123156108083344)) (node (lf 131405666967695) (lf 720658410059857942) (lf 131405666967695) (lf 131405666967695)) (lf 16175194287) (lf 113262180999246))) (node (node (node (lf 1237127) (lf 1026919682764734516) (lf 1237127) (lf 1237127)) (node (lf 16174686383) (lf 124805307940896) (lf 16174686383) (lf 16174686383)) (node (lf 66526426882133) (lf 118759872987196) (lf 66526426882133) (lf 66526426882133)) (lf 1711436585663037532)) (node (node (lf 10805715087) (lf 1523796) (lf 10805715087) (lf 10805715087)) (node (lf 103366442483872) (lf 82472767504396) (lf 103366442483872) (lf 103366442483872)) (lf 12986944727638820388896) (lf 3211601)) (node (node (lf 4093911067) (lf 1026938375267713110) (lf 4093911067) (lf 4093911067)) (node (lf 1663051) (lf 9530228750) (lf 1663051) (lf 1663051)) (lf 136904835899561) (lf 1089580)) (node (node (lf 8412526037914533249156) (lf 1022408384273760268) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 62128917192777) (lf 720660609083113498) (lf 62128917192777) (lf 62128917192777)) (lf 1085498367919587504) (lf 1008919575289135182))) (node (node (node (lf 1384593) (lf 123157785985120) (lf 1384593) (lf 1384593)) (node (lf 31339638464533) (lf 1022425978875985968) (lf 31339638464533) (lf 31339638464533)) (node (lf 1117012018962432152) (lf 972886377472131142) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 3178761)) (node (node (lf 12013723795) (lf 125358150811726) (lf 12013723795) (lf 12013723795)) (node (lf 97926090784102505085681668) (lf 96766418878476) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 1859747) (lf 3408225)) (node (node (lf 6241624085) (lf 1135019264605585484) (lf 6241624085) (lf 6241624085)) (node (lf 51132458639373) (lf 720657310548230164) (lf 51132458639373) (lf 51132458639373)) (lf 1941675) (lf 11678031956)) (node (node (lf 3825541159) (lf 1022435872199081998) (lf 3825541159) (lf 3825541159)) (node (lf 123709085556881) (lf 846764697184600096) (lf 123709085556881) (lf 123709085556881)) (lf 1728691) (lf 98967723868204)))) (node (node (node (node (lf 1138821) (lf 15435874348) (lf 1138821) (lf 1138821)) (node (lf 1342096881098178570) (lf 1022431474689376278) (lf 1342096881098178570) (lf 1342096881098178570)) (node (lf 51133264076869) (lf 6789194542823244169252) (lf 51133264076869) (lf 51133264076869)) (lf 991351)) (node (node (lf 5167489035) (lf 12080283700) (lf 5167489035) (lf 5167489035)) (node (lf 16711622837) (lf 124808529166416) (lf 16711622837) (lf 16711622837)) (lf 8389369933) (lf 3260711)) (node (node (lf 117657878806662) (lf 138553766936676) (lf 117657878806662) (lf 117657878806662)) (node (lf 118211393151171) (lf 8117234003248553295886) (lf 118211393151171) (lf 118211393151171)) (lf 135805324288199) (lf 3375473)) (node (node (lf 6375563279) (lf 1117010363385823316) (lf 6375563279) (lf 6375563279)) (node (lf 8707854107422429315212) (lf 972858889681436692) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16175177933) (lf 15033491552))) (node (node (node (lf 172037) (lf 963883575726948396) (lf 172037) (lf 172037)) (node (lf 792729753094504590) (lf 1044959918455324698) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 119311441748119) (lf 118759067680816) (lf 119311441748119) (lf 119311441748119)) (lf 136905775325369)) (node (node (lf 1187857) (lf 1008905279020630068) (lf 1187857) (lf 1187857)) (node (lf 68723570810925) (lf 5682263784414951669772) (lf 68723570810925) (lf 68723570810925)) (lf 53332690051161) (lf 3293509)) (node (node (lf 12416393365) (lf 1008919578711687246) (lf 12416393365) (lf 12416393365)) (node (lf 7047094345) (lf 90169483231246) (lf 7047094345) (lf 7047094345)) (lf 132506789404901) (lf 3416479)) (node (node (lf 11476967587) (lf 8855464099248444571744) (lf 11476967587) (lf 11476967587)) (node (lf 936862535504150670) (lf 846759199626461206) (lf 936862535504150670) (lf 936862535504150670)) (lf 1974385) (lf 131953878671472))) (node (node (node (lf 335889) (lf 13825851470) (lf 335889) (lf 335889)) (node (lf 1080961229026295952) (lf 1022418281489170468) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 103971162662587912732344344) (lf 127555966140476) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 14020088509751603462204)) (node (node (lf 11879456909) (lf 15436562534) (lf 11879456909) (lf 11879456909)) (node (lf 12349472928) (lf 8559982881516640485388) (lf 12349472928) (lf 12349472928)) (lf 123709622460577) (lf 3391829)) (node (node (lf 6241345557) (lf 1026943872825852000) (lf 6241345557) (lf 6241345557)) (node (lf 1679563) (lf 8117243013746342936596) (lf 1679563) (lf 1679563)) (lf 9150666052579048063144) (lf 117656670355500)) (node (node (lf 1324080283297005574) (lf 1022431474018287628) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 101553901350691461298454544) (lf 103364428267546) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 1085497268139327664) (lf 138547525812308))) (node (node (node (lf 1646761) (lf 138550948774012) (lf 1646761) (lf 1646761)) (node (lf 101716973740197) (lf 15235153968) (lf 101716973740197) (lf 101716973740197)) (node (lf 14832722075) (lf 972891875030270032) (lf 14832722075) (lf 14832722075)) (lf 3293449)) (node (node (lf 7748434236364146507923) (lf 15301640276) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 125907840344261) (lf 8560136003903971360780) (lf 125907840344261) (lf 125907840344261)) (lf 107598678076773038304280612) (lf 3514795)) (node (node (lf 10478164998019837231116) (lf 9298167931624653324364) (lf 10478164998019837231116) (lf 10478164998019837231116)) (node (lf 100344827939107644646129676) (lf 738671709057744916) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 1859787) (lf 126455514972167)) (node (node (lf 7046766629) (lf 1022405086275698708) (lf 7046766629) (lf 7046766629)) (node (lf 8855446076609906966728) (lf 107762877497376) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 8121131109) (lf 11677630508)))) (node (node (node (node (lf 1204359) (lf 112162668904492) (lf 1204359) (lf 1204359)) (node (lf 12550758563) (lf 124804636852246) (lf 12550758563) (lf 12550758563)) (node (lf 102762974726248130400632900) (lf 103365099356196) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 974935)) (node (node (lf 79174300680324) (lf 136351522422836) (lf 79174300680324) (lf 79174300680324)) (node (lf 16711622809) (lf 124809066037336) (lf 16711622809) (lf 16711622809)) (lf 139103322218701) (lf 3457325)) (node (node (lf 3825410071) (lf 136355548954736) (lf 3825410071) (lf 3825410071)) (node (lf 8486430125394151096454) (lf 5903633721598635327502) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 9076843046387410583718) (lf 3482023)) (node (node (lf 778263) (lf 1080989262411497556) (lf 778263) (lf 778263)) (node (lf 44535523106831) (lf 9932881940) (lf 44535523106831) (lf 44535523106831)) (lf 1135039063399366860) (lf 16107217008))) (node (node (node (lf 1220741) (lf 1117010363385823276) (lf 1220741) (lf 1220741)) (node (lf 1071953480082833550) (lf 1022418281220735008) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1108004270019068102) (lf 118759604551736) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 136904835801273)) (node (node (lf 5435957263) (lf 8486529193584326639668) (lf 5435957263) (lf 5435957263)) (node (lf 16980091067) (lf 7305577262904345001996) (lf 16980091067) (lf 16980091067)) (lf 53332689952801) (lf 3293511)) (node (node (lf 14564139161) (lf 1135020368278290510) (lf 14564139161) (lf 14564139161)) (node (lf 14564270279) (lf 846754801579950094) (lf 14564270279) (lf 14564270279)) (lf 132506789404873) (lf 3359103)) (node (node (lf 55528894275619) (lf 9298276031209849946212) (lf 55528894275619) (lf 55528894275619)) (node (lf 1071970524325265550) (lf 936831192174034966) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 13577312605488510795824) (lf 112159246417996))) (node (node (node (lf 1253511) (lf 15302246500) (lf 1253511) (lf 1253511)) (node (lf 12148170899) (lf 15235055652) (lf 12148170899) (lf 12148170899)) (node (lf 123709622509721) (lf 114362363281476) (lf 123709622509721) (lf 123709622509721)) (lf 139104597278908)) (node (node (lf 14027202705) (lf 113263388508236) (lf 14027202705) (lf 14027202705)) (node (lf 13356277955) (lf 7305631306099873546252) (lf 13356277955) (lf 13356277955)) (lf 123709823778976) (lf 3359063)) (node (node (lf 2214764557) (lf 1117018064396681316) (lf 2214764557) (lf 2214764557)) (node (lf 13893197963) (lf 693635712783958036) (lf 13893197963) (lf 13893197963)) (lf 9150666052578913616040) (lf 126452763508780)) (node (node (lf 127005338443943) (lf 1044959917515800588) (lf 127005338443943) (lf 127005338443943)) (node (lf 123709085573321) (lf 990876586725834778) (lf 123709085573321) (lf 123709085573321)) (lf 2007267) (lf 1080981567373705302))) (node (node (node (lf 5033271307) (lf 1135019267961356364) (lf 5033271307) (lf 5033271307)) (node (lf 6936804533563976614036) (lf 1022424880169648188) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 120960373571738) (lf 13959413840) (lf 120960373571738) (lf 120960373571738)) (lf 3293455)) (node (node (lf 83418980840614172431630340) (lf 125358687682646) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1026932878448541828) (lf 8117459182130410602508) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 128108474179749) (lf 3457381)) (node (node (lf 270363) (lf 963883575726997582) (lf 270363) (lf 270363)) (node (lf 114912724082829) (lf 101165002326036) (lf 114912724082829) (lf 114912724082829)) (lf 1941613) (lf 918833288956182580)) (node (node (lf 11342766245) (lf 1022420479438716948) (lf 11342766245) (lf 11342766245)) (node (lf 8855446076609906933904) (lf 8560181050895361425440) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 8389566517) (lf 12080021548)))) (node (node (node (node (lf 1335435) (lf 123157785346092) (lf 1335435) (lf 1335435)) (node (lf 33538393350181) (lf 1022413882771505178) (lf 33538393350181) (lf 33538393350181)) (node (lf 1761367) (lf 6789194543922755797030) (lf 1761367) (lf 1761367)) (lf 16577781975)) (node (node (lf 1171471) (lf 963872586918969396) (lf 1171471) (lf 1171471)) (node (lf 102816351084699) (lf 127558583386206) (lf 102816351084699) (lf 102816351084699)) (lf 6510338127) (lf 3309873)) (node (node (lf 3825475609) (lf 112162668970060) (lf 3825475609) (lf 3825475609)) (node (lf 4899528773) (lf 82472901722126) (lf 4899528773) (lf 4899528773)) (lf 66527500755045) (lf 3375481)) (node (node (lf 6509830169) (lf 1117024657037197396) (lf 6509830169) (lf 6509830169)) (node (lf 100949364644900102929465358) (lf 8117261029244364079126) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 909415) (lf 16912523388))) (node (node (node (lf 188423) (lf 12081020980) (lf 188423) (lf 188423)) (node (lf 11216124826914660876304) (lf 1022431475360464928) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1108004270018969750) (lf 8560172059089269456956) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 9187586568371679461560)) (node (node (lf 3288604689) (lf 9150620987438333214772) (lf 3288604689) (lf 3288604689)) (node (lf 12685090993) (lf 8559955859918876213260) (lf 12685090993) (lf 12685090993)) (lf 53332287299617) (lf 3457357)) (node (node (lf 12550627467) (lf 131953878499412) (lf 12550627467) (lf 12550627467)) (node (lf 15638012101) (lf 936826794127523854) (lf 15638012101) (lf 15638012101)) (lf 136905372803301) (lf 3473791)) (node (node (lf 125905424130211) (lf 1022399588180606988) (lf 125905424130211) (lf 125905424130211)) (node (lf 44535523155985) (lf 10067099670) (lf 44535523155985) (lf 44535523155985)) (lf 132507057856689) (lf 1117004866700378188))) (node (node (node (lf 1253509) (lf 16912859260) (lf 1253509) (lf 1253509)) (node (lf 1482805) (lf 1022435873809694758) (lf 1482805) (lf 1482805)) (node (lf 136904298930329) (lf 120959433146436) (lf 136904298930329) (lf 136904298930329)) (lf 3416479)) (node (node (lf 10403094675) (lf 125358016593996) (lf 10403094675) (lf 10403094675)) (node (lf 14161600707) (lf 720652912501719052) (lf 14161600707) (lf 14161600707)) (lf 843875) (lf 3227993)) (node (node (lf 6241394701) (lf 9298086866831360507980) (lf 6241394701) (lf 6241394701)) (node (lf 42336231399437) (lf 6936696429023057936404) (lf 42336231399437) (lf 42336231399437)) (lf 13355938164704931299370) (lf 1425543)) (node (node (lf 1035923583082487942) (lf 1022405085873045518) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 132505178595473) (lf 90170691190816) (lf 132505178595473) (lf 132505178595473)) (lf 2023635) (lf 1035953267547095140))) (node (node (node (lf 13624254603) (lf 1135020367472984142) (lf 13624254603) (lf 13624254603)) (node (lf 9002857884217955877012) (lf 1022425980218163268) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 68725987057749) (lf 14496284760) (lf 68725987057749) (lf 68725987057749)) (lf 3293463)) (node (node (lf 98966046916740) (lf 125359358771296) (lf 98966046916740) (lf 98966046916740)) (node (lf 47834057990211) (lf 8117540246923703418892) (lf 47834057990211) (lf 47834057990211)) (lf 9003056068993060733092) (lf 3457383)) (node (node (lf 6375612439) (lf 8486466157483194499150) (lf 6375612439) (lf 6375612439)) (node (lf 130306960662733) (lf 7674728321559367811092) (lf 130306960662733) (lf 130306960662733)) (lf 8389501029) (lf 1116991672560844852)) (node (node (lf 11879653541) (lf 1022438071625023508) (lf 11879653541) (lf 11879653541)) (node (lf 5704933443) (lf 114359947362336) (lf 5704933443) (lf 5704933443)) (lf 16980582645) (lf 1008905279020367916))))) (node (node (node (node (node (lf 286739) (lf 14362001452) (lf 286739) (lf 286739)) (node (lf 15637881001) (lf 1022405086409916438) (lf 15637881001) (lf 15637881001)) (node (lf 1728707) (lf 120957017227296) (lf 1728707) (lf 1728707)) (lf 16443547829)) (node (node (lf 13624369291) (lf 1135030263077634144) (lf 13624369291) (lf 13624369291)) (node (lf 11511308765289616048152) (lf 1044959921408114758) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 68725718556749) (lf 3490077)) (node (node (lf 83573018345606) (lf 126459138850916) (lf 83573018345606) (lf 83573018345606)) (node (lf 118210990497987) (lf 127552744914956) (lf 118210990497987) (lf 118210990497987)) (lf 108203214782563847118798886) (lf 3359083)) (node (node (lf 221207) (lf 1008923970718318676) (lf 221207) (lf 221207)) (node (lf 8117504253868195217548) (lf 891794096388620308) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 7315497005) (lf 1106004))) (node (node (node (lf 7158066364012550996100) (lf 1117004865827602476) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 97318524510351) (lf 1022435873004388378) (lf 97318524510351) (lf 97318524510351)) (node (lf 103367511432038939215151174) (lf 8560118009296671146032) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 13872496543863466164280)) (node (node (lf 927820697673220230) (lf 8486421107193269551156) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 102816283967642) (lf 6493893502061884063756) (lf 102816283967642) (lf 102816283967642)) (lf 778327) (lf 3350935)) (node (node (lf 12416393367) (lf 1117004870257147980) (lf 12416393367) (lf 12416393367)) (node (lf 5973286981) (lf 8117288046444081840142) (lf 5973286981) (lf 5973286981)) (lf 66527500738601) (lf 3219847)) (node (node (lf 2617548835) (lf 9150621006130030886998) (lf 2617548835) (lf 2617548835)) (node (lf 113813078204559) (lf 87970996813846) (lf 113813078204559) (lf 113813078204559)) (lf 16040911055) (lf 12483338324))) (node (node (node (lf 1368199) (lf 1135006073821823028) (lf 1368199) (lf 1368199)) (node (lf 132503030849681) (lf 1044959918857977888) (lf 132503030849681) (lf 132503030849681)) (node (lf 66526963769431) (lf 990895278423507004) (lf 66526963769431) (lf 66526963769431)) (lf 1711436585663037500)) (node (node (lf 11879456911) (lf 14362820694) (lf 11879456911) (lf 11879456911)) (node (lf 12617973936) (lf 7969687071156861091852) (lf 12617973936) (lf 12617973936)) (lf 123709890961617) (lf 3244369)) (node (node (lf 6241394715) (lf 1080981570796257366) (lf 6241394715) (lf 6241394715)) (node (lf 5302231115) (lf 127552879132686) (lf 5302231115) (lf 5302231115)) (lf 136905372803273) (lf 12483338284)) (node (node (lf 1026919682161262724) (lf 1022418279878557708) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 62128917192721) (lf 87971265249306) (lf 62128917192721) (lf 62128917192721)) (lf 8892402629997261095088) (lf 117656804573268))) (node (node (node (lf 1646737) (lf 125356809240676) (lf 1646737) (lf 1646737)) (node (lf 33538661720085) (lf 1022431476434206768) (lf 33538661720085) (lf 33538661720085)) (node (lf 9150593986187843141784) (lf 118760544075846) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 3211529)) (node (node (lf 14161207443) (lf 131955220676686) (lf 14161207443) (lf 14161207443)) (node (lf 97926681079912863791333380) (lf 101164465455116) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1876069) (lf 3440993)) (node (node (lf 6241624077) (lf 8265105227498765598796) (lf 6241624077) (lf 6241624077)) (node (lf 100344827939109294114947140) (lf 87970862596116) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 1958115) (lf 11678048340)) (node (node (lf 7046766631) (lf 124804099981326) (lf 7046766631) (lf 7046766631)) (node (lf 132505178579089) (lf 103364830920736) (lf 132505178579089) (lf 132505178579089)) (lf 1108019663920054450) (lf 1425452)))) (node (node (node (node (lf 1204357) (lf 16107044908) (lf 1204357) (lf 1204357)) (node (lf 11745452195) (lf 1022435872735952918) (lf 11745452195) (lf 11745452195)) (node (lf 51133264076821) (lf 8560081973902582349860) (lf 51133264076821) (lf 51133264076821)) (lf 8121147495)) (node (node (lf 5167521805) (lf 123157382692916) (lf 5167521805) (lf 5167521805)) (node (lf 136901614280873) (lf 1044959922079203408) (lf 136901614280873) (lf 136901614280873)) (lf 15101305037) (lf 3309863)) (node (node (lf 1253401) (lf 131956831289446) (lf 1253401) (lf 1253401)) (node (lf 127008023044291) (lf 666610816484802574) (lf 127008023044291) (lf 127008023044291)) (lf 128108608413863) (lf 3408241)) (node (node (lf 778267) (lf 1135024762163740756) (lf 778267) (lf 778267)) (node (lf 8707854109071898083468) (lf 118757188632596) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16980484325) (lf 15301910628))) (node (node (node (lf 303109) (lf 1135020364117164076) (lf 303109) (lf 303109)) (node (lf 1071953480082866342) (lf 15234973722) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 135804250415303) (lf 120958090969136) (lf 135804250415303) (lf 135804250415303)) (lf 136905641238745)) (node (node (lf 1140973581) (lf 1026919677798547508) (lf 1140973581) (lf 1140973581)) (node (lf 8389107765) (lf 5903624713299868942348) (lf 8389107765) (lf 8389107765)) (lf 53332690051105) (lf 3162439)) (node (node (lf 14563877013) (lf 1026933977221201998) (lf 14563877013) (lf 14563877013)) (node (lf 7047159881) (lf 91268994875406) (lf 7047159881) (lf 7047159881)) (lf 136904835916005) (lf 3441021)) (node (node (lf 12013838499) (lf 8855473106447699329120) (lf 12013838499) (lf 12013838499)) (node (lf 8781587041621250719886) (lf 103364159832086) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 62129454063665) (lf 136351925182584))) (node (node (node (lf 598033) (lf 1425492) (lf 598033) (lf 598033)) (node (lf 1466419) (lf 1022420480512458788) (lf 1466419) (lf 1466419)) (node (lf 103972048137830297584074776) (lf 108864805060676) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 139104127525053)) (node (node (lf 14026940557) (lf 16107651184) (lf 14026940557) (lf 14026940557)) (node (lf 103366442483872) (lf 84671790792716) (lf 103366442483872) (lf 103366442483872)) (lf 123709823844560) (lf 3424597)) (node (node (lf 4093861901) (lf 1080987068354396256) (lf 4093861901) (lf 4093861901)) (node (lf 13758980235) (lf 675621314274443284) (lf 13758980235) (lf 13758980235)) (lf 8855486620552901755048) (lf 117653515894791)) (node (node (lf 10847144904496058220550) (lf 1022435872064864268) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 101553901350691461164236816) (lf 114359544709146) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 679987) (lf 1008923973335646294))) (node (node (node (lf 7379454317793767374980) (lf 927853685101936716) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 103915996995749) (lf 1022420481854636088) (lf 103915996995749) (lf 103915996995749)) (node (lf 14765670602) (lf 8560262142076933308496) (lf 14765670602) (lf 14765670602)) (lf 3326217)) (node (node (lf 1220629) (lf 16107044948) (lf 1220629) (lf 1220629)) (node (lf 918844288368394372) (lf 103363488743436) (lf 918844288368394372) (lf 918844288368394372)) (lf 107598678076771388835266596) (lf 3375461)) (node (node (lf 10478164998020239884300) (lf 8486529206778466173004) (lf 10478164998020239884300) (lf 10478164998020239884300)) (node (lf 100344827939109294114897932) (lf 90169885884436) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 1859755) (lf 138550143148156)) (node (node (lf 3825606697) (lf 1022407285298987028) (lf 3825606697) (lf 3825606697)) (node (lf 8265082710607389065360) (lf 7674737335355692335136) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 8121131093) (lf 117659421818924)))) (node (node (node (node (lf 1335431) (lf 113262180548652) (lf 1335431) (lf 1335431)) (node (lf 12550758539) (lf 1044959918186889238) (lf 12550758539) (lf 12550758539)) (node (lf 102762974726248130400632852) (lf 114360215797796) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 7986798679)) (node (node (lf 918813498284261508) (lf 138550545711156) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1116994424494424216) (lf 1044959922616074328) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 138553499295948) (lf 3178801)) (node (node (lf 5972893719) (lf 138554572243056) (lf 5972893719) (lf 5972893719)) (node (lf 8486466154191170060422) (lf 6124994650483552600078) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 9076870067985174806694) (lf 3391859)) (node (node (lf 778255) (lf 1117018059967332436) (lf 778255) (lf 778255)) (node (lf 52232238784527) (lf 127553281785876) (lf 52232238784527) (lf 52232238784527)) (lf 1957999) (lf 16107044871))) (node (node (node (lf 1351813) (lf 1135024762163740716) (lf 1351813) (lf 1351813)) (node (lf 1071952929991475342) (lf 1022420480244023328) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 972895731106496662) (lf 120958627840056) (lf 972895731106496662) (lf 972895731106496662)) (lf 1121531563521933528)) (node (node (lf 2214731789) (lf 8855464075059188760628) (lf 2214731789) (lf 2214731789)) (node (lf 139100906021045) (lf 7674512144379207122956) (lf 139100906021045) (lf 139100906021045)) (lf 53332555800657) (lf 3342663)) (node (node (lf 7969822190145161576596) (lf 117660227125332) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 15638012103) (lf 103363622961166) (lf 15638012103) (lf 15638012103)) (lf 132506789404841) (lf 3383707)) (node (node (lf 55528894308389) (lf 9298276032309361573990) (lf 55528894308389) (lf 55528894308389)) (node (lf 1712209) (lf 114359276273686) (lf 1712209) (lf 1712209)) (lf 132507192074417) (lf 963882479503720524))) (node (node (node (lf 1384583) (lf 15436464230) (lf 1384583) (lf 1384583)) (node (lf 12550824099) (lf 1022413883576811558) (lf 12550824099) (lf 12550824099)) (node (lf 136903762043081) (lf 8560262135479863541828) (lf 136903762043081) (lf 136903762043081)) (lf 139104060407996)) (node (node (lf 7674638256168252850316) (lf 13690896460) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 13624713411) (lf 7674566187574735667212) (lf 13624713411) (lf 13624713411)) (lf 123709555343520) (lf 3408215)) (node (node (lf 4093911061) (lf 1135032462906196068) (lf 4093911061) (lf 4093911061)) (node (lf 1663171) (lf 8559982885914686996500) (lf 1663171) (lf 1663171)) (lf 909421) (lf 131950321729580)) (node (node (lf 783718705347707014) (lf 15234859020) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 132505178595529) (lf 120956614574106) (lf 132505178595529) (lf 132505178595529)) (lf 2007251) (lf 1117010364392734806))) (node (node (node (lf 9597722763) (lf 113261375291470) (lf 9597722763) (lf 9597722763)) (node (lf 9002857885867424759972) (lf 1022431477239513148) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14094516378) (lf 127557308317776) (lf 14094516378) (lf 14094516378)) (lf 3227925)) (node (node (lf 810731505810817156) (lf 131955757547606) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1026932878649892996) (lf 108861046964236) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 9003074085041039229124) (lf 3506533)) (node (node (lf 6375612443) (lf 1135020364117213262) (lf 6375612443) (lf 6375612443)) (node (lf 121510062301381) (lf 8117414150532183326740) (lf 121510062301381) (lf 121510062301381)) (lf 7584194661) (lf 1026919680013271092)) (node (node (lf 11879653543) (lf 1022425976996937748) (lf 11879653543) (lf 11879653543)) (node (lf 8855446076609772716176) (lf 108862389141536) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 7852564565) (lf 102266661404716)))) (node (node (node (node (lf 1597579) (lf 126456320278572) (lf 1597579) (lf 1597579)) (node (lf 26941055082509) (lf 1022418280818081818) (lf 26941055082509) (lf 26941055082509)) (node (lf 52232775721031) (lf 8560081975002093977638) (lf 52232775721031) (lf 52232775721031)) (lf 136356019618006)) (node (node (lf 5301739535) (lf 1008908583192756276) (lf 5301739535) (lf 5301739535)) (node (lf 103366643826858) (lf 1859678) (lf 103366643826858) (lf 103366643826858)) (lf 6510338127) (lf 3424565)) (node (node (lf 5972959257) (lf 963882482926272588) (lf 5972959257) (lf 5972959257)) (node (lf 5436416071) (lf 5903651735997144842254) (lf 5436416071) (lf 5436416071)) (lf 57731273498665) (lf 3408249)) (node (node (lf 6509830161) (lf 1135043453861691476) (lf 6509830161) (lf 6509830161)) (node (lf 114912858300615) (lf 84672461881366) (lf 114912858300615) (lf 114912858300615)) (lf 909391) (lf 16912449543))) (node (node (node (lf 319495) (lf 102266662404148) (lf 319495) (lf 319495)) (node (lf 11879702697) (lf 1022435873407041568) (lf 11879702697) (lf 11879702697)) (node (lf 1108003719927611542) (lf 107764756545596) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 1121531562716496056)) (node (node (lf 5436088337) (lf 9150666023434607001652) (lf 5436088337) (lf 5436088337)) (node (lf 12685090977) (lf 81373255860236) (lf 12685090977) (lf 12685090977)) (lf 12986944728738600517712) (lf 3490125)) (node (node (lf 102264984453258) (lf 136351925076052) (lf 102264984453258) (lf 102264984453258)) (node (lf 14564335817) (lf 114358739402766) (lf 14564335817) (lf 14564335817)) (lf 132506789388489) (lf 3506559)) (node (node (lf 125906229436579) (lf 1022401787203895308) (lf 125906229436579) (lf 125906229436579)) (node (lf 53331750412361) (lf 127553416003606) (lf 53331750412361) (lf 53331750412361)) (lf 132507057660081) (lf 1135019265209892940))) (node (node (node (lf 1384581) (lf 113262181335118) (lf 1384581) (lf 1384581)) (node (lf 33538661834773) (lf 1044959919260631078) (lf 33538661834773) (lf 33538661834773)) (node (lf 1117015867454570696) (lf 13154107460) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 3449251)) (node (node (lf 12013707411) (lf 131955086458956) (lf 12013707411) (lf 12013707411)) (node (lf 8338874188302428700867) (lf 87970325725196) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1876195) (lf 3277145)) (node (node (lf 6241624097) (lf 963882476215369804) (lf 6241624097) (lf 6241624097)) (node (lf 51132727140421) (lf 7305631310497920057364) (lf 51132727140421) (lf 51132727140421)) (lf 1958125) (lf 12483674247)) (node (node (lf 1384489) (lf 1022413881966198798) (lf 1384489) (lf 1384489)) (node (lf 123709085556937) (lf 96767761055776) (lf 123709085556937) (lf 123709085556937)) (lf 2023603) (lf 1080989263820882020))) (node (node (node (lf 10403045515) (lf 125356003328084) (lf 10403045515) (lf 10403045515)) (node (lf 9002857885867424645268) (lf 15235317828) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6510321749) (lf 127557845188696) (lf 6510321749) (lf 6510321749)) (lf 3326231)) (node (node (lf 98966248267908) (lf 126458870415456) (lf 98966248267908) (lf 98966248267908)) (node (lf 56630687948871) (lf 118756651761676) (lf 56630687948871) (lf 56630687948871)) (lf 9003074083391570215076) (lf 3211625)) (node (node (lf 270351) (lf 8855401038958056620110) (lf 270351) (lf 270351)) (node (lf 121510062301325) (lf 8117450179329202356244) (lf 121510062301325) (lf 121510062301325)) (lf 7315693645) (lf 1135006071070359604)) (node (node (lf 12416524453) (lf 124804502634516) (lf 12416524453) (lf 12416524453)) (node (lf 5704933395) (lf 8117540257918819696672) (lf 5704933395) (lf 5704933395)) (lf 16712114405) (lf 1523756))))) (node (node (node (node (node (lf 548899) (lf 15033172012) (lf 548899) (lf 548899)) (node (lf 8560118009301034123428) (lf 1022413882503069718) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1728659) (lf 10738188320) (lf 1728659) (lf 1728659)) (lf 1135043461982748852)) (node (node (lf 7453250302387237781643) (lf 1135039059170656368) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12416622761) (lf 15235334214) (lf 12416622761) (lf 12416622761)) (lf 6241820749) (lf 3227941)) (node (node (lf 963853893275631750) (lf 131956697071716) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 118211393167559) (lf 5534689832924518449166) (lf 118211393167559) (lf 118211393167559)) (lf 108203214782563297027211302) (lf 3457387)) (node (node (lf 6375563287) (lf 1026938369496236116) (lf 6375563287) (lf 6375563287)) (node (lf 8707800064226900869260) (lf 8117504222524730900500) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 16175177957) (lf 14362386518))) (node (node (node (lf 1089541) (lf 1135019264605519916) (lf 1089541) (lf 1089541)) (node (lf 97318524477583) (lf 1022438072027676698) (lf 97318524477583) (lf 97318524477583)) (node (lf 103367511432038939215151126) (lf 107763951239216) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 13872496543863466033208)) (node (node (lf 927837190414786694) (lf 8486430114392524308532) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 1548349) (lf 8117206980551277395980) (lf 1548349) (lf 1548349)) (lf 778319) (lf 3195205)) (node (node (lf 14563877015) (lf 1135019268766662732) (lf 14563877015) (lf 14563877015)) (node (lf 7047028805) (lf 720654012013346830) (lf 7047028805) (lf 7047028805)) (lf 108807456308923179341512744) (lf 3375485)) (node (node (lf 2885984291) (lf 9298276023513268551766) (lf 2885984291) (lf 2885984291)) (node (lf 131405532684431) (lf 91269531746326) (lf 131405532684431) (lf 131405532684431)) (lf 16040911023) (lf 117660227510358))) (node (node (node (lf 1630343) (lf 1523886) (lf 1630343) (lf 1630343)) (node (lf 16174686377) (lf 15235022880) (lf 16174686377) (lf 16174686377)) (node (lf 66526963769429) (lf 120958896275516) (lf 66526963769429) (lf 66526963769429)) (lf 1711436585662906428)) (node (node (lf 14026940559) (lf 15033909344) (lf 14026940559) (lf 14026940559)) (node (lf 12617973920) (lf 8117261023746805940236) (lf 12617973920) (lf 12617973920)) (lf 123709890961569) (lf 3342673)) (node (node (lf 1812111373) (lf 1117010367815286870) (lf 1812111373) (lf 1812111373)) (node (lf 13893214411) (lf 5903633724897170210836) (lf 13893214411) (lf 13893214411)) (lf 136905372803241) (lf 112159112134700)) (node (node (lf 1026919682362613892) (lf 1022420478901846028) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 101553310987325458780586000) (lf 96767358402586) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 1085498367919390896) (lf 136348368306260))) (node (node (node (lf 1384601) (lf 126456320868454) (lf 1384601) (lf 1384601)) (node (lf 93091568025196665124454420) (lf 1022435874480783408) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1117015867454455960) (lf 120959567364166) (lf 1117015867454455960) (lf 1117015867454455960)) (lf 3227913)) (node (node (lf 12013756563) (lf 138552290541646) (lf 12013756563) (lf 12013756563)) (node (lf 97926681115943860034904068) (lf 8117414146134136815628) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 57731139018789) (lf 3473761)) (node (node (lf 10478164998020239933460) (lf 8486466156383682871372) (lf 10478164998020239933460) (lf 10478164998020239933460)) (node (lf 100344237589254090412032012) (lf 6936714443421567451156) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 1958091) (lf 117659421818887)) (node (node (lf 3288670245) (lf 15234875406) (lf 3288670245) (lf 3288670245)) (node (lf 132506252353737) (lf 7305793446681575456800) (lf 132506252353737) (lf 132506252353737)) (lf 2007157) (lf 12483674156)))) (node (node (node (node (lf 1335429) (lf 16643981356) (lf 1335429) (lf 1335429)) (node (lf 12550791339) (lf 1022438071759241238) (lf 12550791339) (lf 12550791339)) (node (lf 48933972254741) (lf 96768029491236) (lf 48933972254741) (lf 48933972254741)) (lf 8121147479)) (node (node (lf 5167751181) (lf 125356405981236) (lf 5167751181) (lf 5167751181)) (node (lf 136901614280857) (lf 15235416144) (lf 136901614280857) (lf 136901614280857)) (lf 16980386013) (lf 3162411)) (node (node (lf 1677910037) (lf 136354877866086) (lf 1677910037) (lf 1677910037)) (node (lf 127008023109831) (lf 81373390077966) (lf 127008023109831) (lf 127008023109831)) (lf 9076870068535266394310) (lf 3441009)) (node (node (lf 188431) (lf 1135030259721961556) (lf 188431) (lf 188431)) (node (lf 1695823) (lf 990873288190951444) (lf 1695823) (lf 1695823)) (lf 15906676941) (lf 15436128358))) (node (node (node (lf 565253) (lf 136347495596076) (lf 565253) (lf 565253)) (node (lf 8781442908838841073806) (lf 1022408385615937568) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 119311441649815) (lf 11811930160) (lf 119311441649815) (lf 119311441649815)) (lf 136905641238713)) (node (node (lf 2214731791) (lf 9298122882434240004148) (lf 2214731791) (lf 2214731791)) (node (lf 8389107757) (lf 6936642381429482881036) (lf 8389107757) (lf 8389107757)) (lf 53332690018385) (lf 3211591)) (node (node (lf 12416458905) (lf 1080977172749746254) (lf 12416458905) (lf 12416458905)) (node (lf 13490512069) (lf 96766553096206) (lf 13490512069) (lf 13490512069)) (lf 128108608659625) (lf 3473789)) (node (node (lf 8338730055520019054755) (lf 9298276029010826690656) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1071971074416656526) (lf 107762206408726) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 13577312605488510992464) (lf 138550948438140))) (node (node (node (lf 79791760605869320014184452) (lf 14362722390) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 12550840499) (lf 1022425978070679588) (lf 12550840499) (lf 12550840499)) (node (lf 123709622509769) (lf 7969930296323065118788) (lf 123709622509769) (lf 123709622509769)) (lf 139104597410012)) (node (node (lf 11879587985) (lf 16644522104) (lf 11879587985) (lf 11879587985)) (node (lf 4765294659) (lf 6493974566855176880140) (lf 4765294659) (lf 4765294659)) (lf 1013430876934635680) (lf 3473749)) (node (node (lf 6241345549) (lf 1135030263882940512) (lf 6241345549) (lf 6241345549)) (node (lf 13893198019) (lf 82473304375316) (lf 13893198019) (lf 13893198019)) (lf 9150634525732254580904) (lf 123154228576300)) (node (node (lf 96218610196643) (lf 1022438071088152588) (lf 96218610196643) (lf 96218610196643)) (node (lf 123709085573325) (lf 8117540254620284813338) (lf 123709085573325) (lf 123709085573325)) (lf 13651122103079349665842) (lf 1026938371845161046))) (node (node (node (lf 1006739467) (lf 112161863663692) (lf 1006739467) (lf 1006739467)) (node (lf 103916265447573) (lf 1022435875017654328) (lf 103916265447573) (lf 103916265447573)) (node (lf 14765670554) (lf 118761215164496) (lf 14765670554) (lf 14765670554)) (lf 3195149)) (node (node (lf 5704458261) (lf 16912449620) (lf 5704458261) (lf 5704458261)) (node (lf 8412634141899923931268) (lf 8560172032700990390284) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 134706081112293) (lf 3391845)) (node (node (lf 2214813719) (lf 9150611993433217990732) (lf 2214813719) (lf 2214813719)) (node (lf 114912724082885) (lf 792714904586289172) (lf 114912724082885) (lf 114912724082885)) (lf 1663147) (lf 12080685108)) (node (node (lf 7046832169) (lf 1022413882368851988) (lf 7046832169) (lf 7046832169)) (node (lf 8855378520966094717072) (lf 8117459193125526880288) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 8389566565) (lf 126455514972204)))) (node (node (node (node (lf 1597575) (lf 12482936876) (lf 1597575) (lf 1597575)) (node (lf 837765199679471754) (lf 15234940950) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 102762974726246480931749908) (lf 120957285662756) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 16712130791)) (node (node (lf 112159649513604) (lf 918836590645182516) (lf 112159649513604) (lf 112159649513604)) (node (lf 103916399648923) (lf 15235481688) (lf 103916399648923) (lf 103916399648923)) (lf 6510338135) (lf 3211569)) (node (node (lf 2214797333) (lf 138555109113976) (lf 2214797333) (lf 2214797333)) (node (lf 8486466157489772093574) (lf 6936651389728249266190) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 1908841) (lf 3424627)) (node (node (lf 1318945) (lf 1080990361923141716) (lf 1318945) (lf 1318945)) (node (lf 52232104501263) (lf 5903651740395191353366) (lf 52232104501263) (lf 52232104501263)) (lf 7584211047) (lf 16107233392))) (node (node (node (lf 1613957) (lf 1135030259721961516) (lf 1613957) (lf 1613957)) (node (lf 1450033) (lf 1022424878290599968) (lf 1450033) (lf 1450033)) (node (lf 1108004270019068054) (lf 12348801080) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 1121531563521933496)) (node (node (lf 3288473613) (lf 9150611980239078457396) (lf 3288473613) (lf 3288473613)) (node (lf 16980091061) (lf 8117234002149041668108) (lf 16980091061) (lf 16980091061)) (lf 53332555800609) (lf 3375437)) (node (node (lf 1269787) (lf 123157785346132) (lf 1269787) (lf 1269787)) (node (lf 14027399365) (lf 891790797853736974) (lf 14027399365) (lf 14027399365)) (lf 136904835915977) (lf 3408255)) (node (node (lf 55528894341157) (lf 1022395190134030348) (lf 55528894341157) (lf 55528894341157)) (node (lf 53331750412365) (lf 990874387702579222) (lf 53331750412365) (lf 53331750412365)) (lf 132507191877809) (lf 1026932874152804428))) (node (node (node (lf 1646727) (lf 16107552880) (lf 1646727) (lf 1646727)) (node (lf 12550824083) (lf 1022424878693253158) (lf 12550824083) (lf 12550824083)) (node (lf 136903762043033) (lf 118760409858116) (lf 136903762043033) (lf 136903762043033)) (lf 210014640652382)) (node (node (lf 1543675923) (lf 117661435084876) (lf 1543675923) (lf 1543675923)) (node (lf 14161584323) (lf 7969714092754625363980) (lf 14161584323) (lf 14161584323)) (lf 1013430876934635680) (lf 3424599)) (node (node (lf 6241394709) (lf 1135039059975962736) (lf 6241394709) (lf 6241394709)) (node (lf 1663115) (lf 84672327663636) (lf 1663115) (lf 1663115)) (lf 893003) (lf 138547391594540)) (node (node (lf 8486285992611741450374) (lf 1022398488803180558) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 132506252353743) (lf 10335535130) (lf 132506252353743) (lf 132506252353743)) (lf 2007219) (lf 1135024762902249558))) (node (node (node (lf 10403029131) (lf 1008919577906380878) (lf 10403029131) (lf 10403029131)) (node (lf 9002857885867424759956) (lf 1022438074309378108) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1810525) (lf 990910671586295896) (lf 1810525) (lf 1810525)) (lf 3227927)) (node (node (lf 83572884127876) (lf 136353804124246) (lf 83572884127876) (lf 83572884127876)) (node (lf 1630279) (lf 8117504218126684389388) (lf 1630279) (lf 1630279)) (lf 9003074085041039229092) (lf 3359079)) (node (node (lf 2214780943) (lf 8265105228598277226574) (lf 2214780943) (lf 2214780943)) (node (lf 130306155323589) (lf 846758100114833428) (lf 130306155323589) (lf 130306155323589)) (lf 8389533805) (lf 1035926879268028468)) (node (node (lf 12416524455) (lf 1022431474555158548) (lf 12416524455) (lf 12416524455)) (node (lf 1728595) (lf 8117504229121800667168) (lf 1728595) (lf 1728595)) (lf 7852564533) (lf 927840484519739436)))) (node (node (node (node (lf 1335443) (lf 131953878499372) (lf 1335443) (lf 1335443)) (node (lf 33538393350157) (lf 1022420479841370138) (lf 33538393350157) (lf 33538393350157)) (node (lf 52232775720983) (lf 8560118003799113007142) (lf 52232775720983) (lf 52232775720983)) (lf 2039929)) (node (node (lf 9961593089371192508422) (lf 1026922981702271028) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 103366643826842) (lf 15571116136) (lf 103366643826842) (lf 103366643826842)) (lf 794719) (lf 3178809)) (node (node (lf 5973155865) (lf 1008918479200059468) (lf 5973155865) (lf 5973155865)) (node (lf 5973286983) (lf 84671925010446) (lf 5973286983) (lf 5973286983)) (lf 66528037642343) (lf 3424633)) (node (node (lf 15100813465) (lf 9298167937122211463254) (lf 15100813465) (lf 15100813465)) (node (lf 114912858300559) (lf 6789122477532624715798) (lf 114912858300559) (lf 114912858300559)) (lf 16175194343) (lf 16912539772))) (node (node (node (lf 581639) (lf 98967724130356) (lf 581639) (lf 581639)) (node (lf 132503030849705) (lf 1022438072430329888) (lf 132503030849705) (lf 132503030849705)) (node (lf 1777753) (lf 114361826410556) (lf 1777753) (lf 1777753)) (lf 1121530463204868280)) (node (node (lf 5436219409) (lf 13691732044) (lf 5436219409) (lf 5436219409)) (node (lf 12685025441) (lf 5903633720499123699724) (lf 12685025441) (lf 12685025441)) (lf 12986944728738600517664) (lf 3359055)) (node (node (lf 2214813717) (lf 138550948364372) (lf 2214813717) (lf 2214813717)) (node (lf 15638077641) (lf 972855591146553358) (lf 15638077641) (lf 15638077641)) (lf 132506789388457) (lf 8925839367)) (node (node (lf 810740302977712260) (lf 1022405085738827788) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 62128917192783) (lf 7969714100451206758426) (lf 62128917192783) (lf 62128917192783)) (lf 132506789224625) (lf 113258758045774))) (node (node (node (lf 1646725) (lf 12483674196) (lf 1646725) (lf 1646725)) (node (lf 33538930286629) (lf 15235072038) (lf 33538930286629) (lf 33538930286629)) (node (lf 1008925627905540248) (lf 127556503011396) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3514795)) (node (node (lf 14161191059) (lf 138552156323916) (lf 14161191059) (lf 14161191059)) (node (lf 1613893) (lf 6936714439023520940044) (lf 1613893) (lf 1613893)) (lf 1892579) (lf 3318163)) (node (node (lf 4093812749) (lf 1008918473160163404) (lf 4093812749) (lf 4093812749)) (node (lf 44535388872717) (lf 7674566191972782178324) (lf 44535388872717) (lf 44535388872717)) (lf 1941731) (lf 113261375242247)) (node (node (lf 2751782949) (lf 1022425976594284558) (lf 2751782949) (lf 2751782949)) (node (lf 132505178579145) (lf 101165807632416) (lf 132505178579145) (lf 132505178579145)) (lf 1859795) (lf 1135032459349426276))) (node (node (node (lf 11476787339) (lf 131953073193044) (lf 11476787339) (lf 11476787339)) (node (lf 1515577) (lf 1022431477910601798) (lf 1515577) (lf 1515577)) (node (lf 68725987057741) (lf 14764720220) (lf 68725987057741) (lf 68725987057741)) (lf 3391773)) (node (node (lf 1237015) (lf 131956428636256) (lf 1237015) (lf 1237015)) (node (lf 98530627489893313900199942) (lf 990868890144440332) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1892455) (lf 3228009)) (node (node (lf 6375612431) (lf 9298122896727891165262) (lf 6375612431) (lf 6375612431)) (node (lf 130306155323533) (lf 882786897133862932) (lf 130306155323533) (lf 130306155323533)) (lf 7315693613) (lf 1523845)) (node (node (lf 15637749925) (lf 1044959918052671508) (lf 15637749925) (lf 15637749925)) (node (lf 1761491) (lf 972865486751203360) (lf 1761491) (lf 1761491)) (lf 16712114357) (lf 13690830892))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 15301640236) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1400875) (lf 1022425977131155478) (lf 1400875) (lf 1400875)) (node (lf 48933972369477) (lf 127554087092256) (lf 48933972369477) (lf 48933972369477)) (lf 2023543)) (node (node (lf 1155085) (lf 12483723316) (lf 1155085) (lf 1155085)) (node (lf 12416622745) (lf 1022435876628267088) (lf 12416622745) (lf 12416622745)) (lf 8389369941) (lf 3326245)) (node (node (lf 117657945956486) (lf 136354743648356) (lf 117657945956486) (lf 117657945956486)) (node (lf 127007486189767) (lf 5903624714399380570126) (lf 127007486189767) (lf 127007486189767)) (lf 131407277777095) (lf 3285391)) (node (node (lf 221199) (lf 1035945568885194836) (lf 221199) (lf 221199)) (node (lf 8707854109071898132620) (lf 114359142055956) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16980517101) (lf 15033475168))) (node (node (node (lf 106501) (lf 113255335444524) (lf 106501) (lf 106501)) (node (lf 131403519221903) (lf 124804905287706) (lf 131403519221903) (lf 131403519221903)) (node (lf 119311441748167) (lf 114361021104176) (lf 119311441748167) (lf 119311441748167)) (lf 136905775456473)) (node (node (lf 927837190347636870) (lf 9298086853637220974644) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 4094074925) (lf 78074720927756) (lf 4094074925) (lf 4094074925)) (lf 1843297) (lf 3227973)) (node (node (lf 10805780629) (lf 113262180597838) (lf 10805780629) (lf 10805780629)) (node (lf 5973352521) (lf 87970459942926) (lf 5973352521) (lf 5973352521)) (lf 108807751456828358694338600) (lf 3391869)) (node (node (lf 11208532131) (lf 8486529217773582450784) (lf 11208532131) (lf 11208532131)) (node (lf 1071971074416656582) (lf 96767089967126) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 16040714415) (lf 125356808904804))) (node (node (node (lf 204817) (lf 13691633740) (lf 204817) (lf 204817)) (node (lf 16174686353) (lf 1022408385884373028) (lf 16174686353) (lf 16174686353)) (node (lf 66526426865689) (lf 12617236540) (lf 66526426865689) (lf 66526426865689)) (lf 1711436585126035516)) (node (node (lf 10805715085) (lf 15302344804) (lf 10805715085) (lf 10805715085)) (node (lf 12617908384) (lf 693631314737446924) (lf 12617908384) (lf 12617908384)) (lf 123709890896033) (lf 3375445)) (node (node (lf 4093861909) (lf 1135024766324801622) (lf 4093861909) (lf 4093861909)) (node (lf 13758980291) (lf 6789077440436839301140) (lf 13758980291) (lf 13758980291)) (lf 9150666052579048063176) (lf 113258623778860)) (node (node (lf 1368103) (lf 1022425976460066828) (lf 1368103) (lf 1368103)) (node (lf 101553901283135817486237712) (lf 846761398649716762) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 1085498367650955440) (lf 138547391594580))) (node (node (node (lf 1646745) (lf 131953879007344) (lf 1646745) (lf 1646745)) (node (lf 103916265447603) (lf 1044959919931719728) (lf 103916265447603) (lf 103916265447603)) (node (lf 14832787611) (lf 13288325190) (lf 14832787611) (lf 14832787611)) (lf 3260681)) (node (node (lf 14161240211) (lf 15033172052) (lf 14161240211) (lf 14161240211)) (node (lf 125907840311491) (lf 846753702068322316) (lf 125907840311491) (lf 125907840311491)) (lf 107598678076773038304280644) (lf 3490145)) (node (node (lf 10478164998020239933452) (lf 9150548943038434689100) (lf 10478164998020239933452) (lf 10478164998020239933452)) (node (lf 100344827939109294114947084) (lf 8117306064141126238228) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1958059) (lf 117659422220374)) (node (node (lf 3825541157) (lf 1022401787740766228) (lf 3825541157) (lf 3825541157)) (node (lf 132506252353681) (lf 8560172043696106668064) (lf 132506252353681) (lf 132506252353681)) (lf 8389599349) (lf 113261375242284)))) (node (node (node (node (lf 1138823) (lf 16912449580) (lf 1138823) (lf 1138823)) (node (lf 11745452171) (lf 82470016630806) (lf 11745452171) (lf 11745452171)) (node (lf 51132995510293) (lf 8560118002699601379364) (lf 51132995510293) (lf 51132995510293)) (lf 974951)) (node (node (lf 81000834017446539126980612) (lf 131953475846196) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16711622825) (lf 1022438076188426328) (lf 16711622825) (lf 16711622825)) (lf 16980353229) (lf 3440941)) (node (node (lf 2214797335) (lf 138553901154406) (lf 2214797335) (lf 2214797335)) (node (lf 7896134315035445444742) (lf 5682272792713718054926) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 9076870068535266394278) (lf 3457393)) (node (node (lf 6375530511) (lf 1035953265466703956) (lf 6375530511) (lf 6375530511)) (node (lf 52232238784583) (lf 120956211920916) (lf 52232238784583) (lf 52232238784583)) (lf 16980484301) (lf 16107044869))) (node (node (node (lf 1155205) (lf 138546787287084) (lf 1155205) (lf 1155205)) (node (lf 1071953480082866318) (lf 1022413883174158368) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 135804250415255) (lf 114361557975096) (lf 135804250415255) (lf 135804250415255)) (lf 136905641107641)) (node (node (lf 3288473615) (lf 9298167918430513791028) (lf 3288473615) (lf 3288473615)) (node (lf 12685107381) (lf 7231790286609372577804) (lf 12685107381) (lf 12685107381)) (lf 53332690018337) (lf 3227975)) (node (node (lf 14563942553) (lf 1117005969768775758) (lf 14563942553) (lf 14563942553)) (node (lf 14027399367) (lf 101164599672846) (lf 14027399367) (lf 14027399367)) (lf 136905372803303) (lf 3506557)) (node (node (lf 1351717) (lf 9298194966416557129828) (lf 1351717) (lf 1351717)) (node (lf 1071971074416623758) (lf 891795195900248086) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 13577312605488510992432) (lf 927853682484691020))) (node (node (node (lf 1187975) (lf 15033811040) (lf 1187975) (lf 1187975)) (node (lf 12148170915) (lf 1044959919126413348) (lf 12148170915) (lf 12148170915)) (node (lf 136904298930391) (lf 8560226106682844512324) (lf 136904298930391) (lf 136904298930391)) (lf 139104597409980)) (node (node (lf 14027071633) (lf 16912957564) (lf 14027071633) (lf 14027071633)) (node (lf 5033730115) (lf 6936696424625011425292) (lf 5033730115) (lf 5033730115)) (lf 123709823844512) (lf 3490133)) (node (node (lf 6241624091) (lf 1080989267377651812) (lf 6241624091) (lf 6241624091)) (node (lf 1695947) (lf 8117261028144852451348) (lf 1695947) (lf 1695947)) (lf 9150666052579047833768) (lf 125353251864620)) (node (node (lf 127004935774371) (lf 124803965763596) (lf 127004935774371) (lf 127004935774371)) (node (lf 132505178595533) (lf 118757591285786) (lf 132505178595533) (lf 132505178595533)) (lf 2023669) (lf 1035945571099918422))) (node (node (node (lf 2885787659) (lf 1026932876904267852) (lf 2885787659) (lf 2885787659)) (node (lf 101716973625493) (lf 15235219512) (lf 101716973625493) (lf 101716973625493)) (node (lf 14765605018) (lf 120960238452816) (lf 14765605018) (lf 14765605018)) (lf 3244301)) (node (node (lf 5704687637) (lf 123159664394326) (lf 5704687637) (lf 5704687637)) (node (lf 1026930679425286276) (lf 107761535320076) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 130307766132933) (lf 3424613)) (node (node (lf 2214813711) (lf 9150621000632472748108) (lf 2214813711) (lf 2214813711)) (node (lf 121510062301387) (lf 96766955749396) (lf 121510062301387) (lf 121510062301387)) (lf 1071986468854513834) (lf 102266662068276)) (node (node (lf 7046897705) (lf 1022418280415428628) (lf 7046897705) (lf 7046897705)) (node (lf 8855446076609906966672) (lf 891800693458386976) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 8389566549) (lf 138550143057964)))) (node (node (node (node (lf 1204363) (lf 117660227125292) (lf 1204363) (lf 1204363)) (node (lf 24741897609229) (lf 1022405086678351898) (lf 24741897609229) (lf 24741897609229)) (node (lf 102762974726248130400518164) (lf 11006623780) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 16712130775)) (node (node (lf 112159850864772) (lf 102266661666868) (lf 112159850864772) (lf 112159850864772)) (node (lf 103916399583387) (lf 15235514460) (lf 103916399583387) (lf 103916399583387)) (lf 6510338135) (lf 3244337)) (node (node (lf 3825410069) (lf 927853685907243084) (lf 3825410069) (lf 3825410069)) (node (lf 8486466157489704943750) (lf 675618015739559950) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 62129454243941) (lf 3252619)) (node (node (lf 794657) (lf 1117019159478976596) (lf 794657) (lf 794657)) (node (lf 100949364644900102929465414) (lf 6936669408524805292054) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 925807) (lf 16644087928))) (node (node (node (lf 122887) (lf 1117019159478976556) (lf 122887) (lf 122887)) (node (lf 1369121227708629008) (lf 1022425977802244128) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 9076770979996205891734) (lf 882808887366418492) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 1121531563521802424)) (node (node (lf 5435957261) (lf 8855473082258443518004) (lf 5435957261) (lf 5435957261)) (node (lf 138551150198964) (lf 666609716973174796) (lf 138551150198964) (lf 138551150198964)) (lf 53332555735073) (lf 3440973)) (node (node (lf 12550627475) (lf 125356808634452) (lf 12550627475) (lf 12550627475)) (node (lf 14564270277) (lf 108861181181966) (lf 14564270277) (lf 14564270277)) (lf 136904835915945) (lf 3441023)) (node (node (lf 88255274378863047984037892) (lf 1022398488668962828) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 62127843434573) (lf 120956346138646) (lf 62127843434573) (lf 62127843434573)) (lf 132507057856721) (lf 1080976069681348684))) (node (node (node (lf 1187973) (lf 16644423800) (lf 1187973) (lf 1187973)) (node (lf 837768498751226002) (lf 1022425978204897318) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 136904298930377) (lf 990899676470018116) (lf 136904298930377) (lf 136904298930377)) (lf 3162371)) (node (node (lf 10134659219) (lf 123158993305676) (lf 10134659219) (lf 10134659219)) (node (lf 13624729795) (lf 8117288045344570212364) (lf 13624729795) (lf 13624729795)) (lf 827491) (lf 3178841)) (node (node (lf 4093911053) (lf 1135043458022473848) (lf 4093911053) (lf 4093911053)) (node (lf 1679437) (lf 6789122476433113088020) (lf 1679437) (lf 1679437)) (lf 614443) (lf 1425541)) (node (node (lf 1035920284480454790) (lf 1022399588314824718) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 123709085573265) (lf 127553684439066) (lf 123709085573265) (lf 123709085573265)) (lf 2023651) (lf 1135030260460388448))) (node (node (node (lf 11476770955) (lf 1080977171944439886) (lf 11476770955) (lf 11476770955)) (node (lf 9002839869819446395028) (lf 15235252284) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53332555767885) (lf 120960775323736) (lf 53332555767885) (lf 53332555767885)) (lf 3277079)) (node (node (lf 810731505810817156) (lf 138552827412566) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 56630687899719) (lf 114358605185036) (lf 56630687899719) (lf 56630687899719)) (lf 8707908163813707907236) (lf 3408231)) (node (node (lf 270359) (lf 8412679181188222074958) (lf 270359) (lf 270359)) (node (lf 114912724033677) (lf 103364025614356) (lf 114912724033677) (lf 114912724033677)) (lf 7584194605) (lf 1080962875541815348)) (node (node (lf 15637749927) (lf 1022435872601735188) (lf 15637749927) (lf 15637749927)) (node (lf 5839167571) (lf 936836689732173856) (lf 5839167571) (lf 5839167571)) (lf 7852433461) (lf 963869282075574316)))) (node (node (node (node (lf 1597587) (lf 136351925076012) (lf 1597587) (lf 1597587)) (node (lf 33538124849165) (lf 1022425977399590938) (lf 33538124849165) (lf 33538124849165)) (node (lf 48934106488855) (lf 120957419880486) (lf 48934106488855) (lf 48934106488855)) (lf 66527500640313)) (node (node (lf 113811198697611) (lf 1080966177230815284) (lf 113811198697611) (lf 113811198697611)) (node (lf 103366643761306) (lf 5460875833932270125068) (lf 103366643761306) (lf 103366643761306)) (lf 6376054863) (lf 3277113)) (node (node (lf 10268893333) (lf 1026932877709574220) (lf 10268893333) (lf 10268893333)) (node (lf 7047028807) (lf 6493974567954688507918) (lf 7047028807) (lf 7047028807)) (lf 66528037642341) (lf 3449251)) (node (node (lf 15100813457) (lf 8486529212276024311894) (lf 15100813457) (lf 15100813457)) (node (lf 114912858267791) (lf 8117288050842128351254) (lf 114912858267791) (lf 114912858267791)) (lf 16175194319) (lf 112162669371468))) (node (node (node (lf 1171591) (lf 1008905284255219764) (lf 1171591) (lf 1171591)) (node (lf 11879702673) (lf 87967574769696) (lf 11879702673) (lf 11879702673)) (node (lf 53332287348821) (lf 972880879913992252) (lf 53332287348821) (lf 53332287348821)) (lf 2072701)) (node (node (lf 9731956877) (lf 13825949774) (lf 9731956877) (lf 9731956877)) (node (lf 12416589985) (lf 8117243009348296425484) (lf 12416589985) (lf 12416589985)) (lf 12986944728738600452128) (lf 3457359)) (node (node (lf 2214813709) (lf 1008923976758198358) (lf 2214813709) (lf 2214813709)) (node (lf 15638143177) (lf 120955809267726) (lf 15638143177) (lf 15638143177)) (lf 136904835899593) (lf 98964972404780)) (node (node (lf 1026913085091496068) (lf 1022407284762116108) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 62128917192781) (lf 8117288053041151606810) (lf 62128917192781) (lf 62128917192781)) (lf 1085498367919587536) (lf 963883579015348302))) (node (node (node (lf 1253521) (lf 117660227846230) (lf 1253521) (lf 1253521)) (node (lf 33538930286613) (lf 1022424879364341808) (lf 33538930286613) (lf 33538930286613)) (node (lf 1117015867454570648) (lf 114362497499206) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 3383707)) (node (node (lf 10403111059) (lf 123159127523406) (lf 10403111059) (lf 10403111059)) (node (lf 55531042086981) (lf 90169349013516) (lf 55531042086981) (lf 55531042086981)) (lf 1859779) (lf 3375457)) (node (node (lf 6241296397) (lf 1117004865827668044) (lf 6241296397) (lf 6241296397)) (node (lf 51132727140365) (lf 8117288049742616723476) (lf 51132727140365) (lf 51132727140365)) (lf 1941707) (lf 113261375709262)) (node (node (lf 3288670247) (lf 1022431474152505358) (lf 3288670247) (lf 3288670247)) (node (lf 132506252353741) (lf 8117414157129253093408) (lf 132506252353741) (lf 132506252353741)) (lf 1859763) (lf 1135033558861054054))) (node (node (node (lf 13624270987) (lf 138550143058004) (lf 13624270987) (lf 13624270987)) (node (lf 1405154423310975000) (lf 1022435875957178438) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 6510321741) (lf 127558113624156) (lf 6510321741) (lf 6510321741)) (lf 3440925)) (node (node (lf 10256777027746147745798) (lf 136354475212896) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 98531217821732469624815622) (lf 120955675049996) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 57731273252903) (lf 3309929)) (node (node (lf 778273) (lf 9150611994532729618510) (lf 778273) (lf 778273)) (node (lf 121509793800333) (lf 107762072190996) (lf 121509793800333) (lf 121509793800333)) (lf 8389501005) (lf 13691297868)) (node (node (lf 12416589993) (lf 9932922900) (lf 12416589993) (lf 12416589993)) (node (lf 14430134467) (lf 118757993938976) (lf 14430134467) (lf 14430134467)) (lf 16980549861) (lf 13825065004))))))
set_option maxRecDepth 524288 in
private def p22254 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe6e022839a9aef00fc6bb4d6b89be35aa670c04119c1351e2fe8d469a3700fc68d4d67879e359a6b2c5891ac934a60228d2899b7010c66d4d8781920242678c4db19e1335e0228cd688bf010422f449f8b36127a665c03119952fc60fb8bf081e700c40794d8580ea02420e9c04303a5075602181d483af010c0eb4313808a0c4a18bc045062d0c460228310861f01141874315808a0c520ecc04303b106fe01981be812b00bc04a41ad89c206b216dc4df05b503e601880f881eb00c407a40a7807e029a289c4dd0a25196e018865a820b0104082410980820422083c041020d029601f80a4814300fc05040a3807e028a049c02f0125025e017809681ef00c407b41038082040a07dc03101f513d626d84f489f3136c27c451189ba1442287c4dd0a1d143626e850c837b00cc0de41c5806607120e0c0330381070e01981c285db00d417642eb806a0baa178c03505e10bbe01a82ee85e700d417944f789b613da27dc4db09f5326601f8c989a9316146a4470380861c0a6c1c44318f13606245846a9aff202c647888e9af715fc46d4657869e15ba003c657000d0c6e05e831b079101fe050807d00fe15ba16cc31309be0b642f140e98bc603a46bd4d7d87fe10040114c4197c630f425c8c409af715ac2b4808519c9140e2cc8502993303141ce8d7687370e6c64c4d798ba2175c3194d7780fe028a6bac4a5094625f26b9c5fb0a7218ca31ec63d1ae301142194d6f86860ed41cc44f38bf6326c2794d6d8c2e10d42e986368c7b185c219843505b20c4231dc63b0b9e18f26b5c331066e0b6a69bc4571a6d2b1609e8151158935a609281230c6d359e2cf834507592bf657e815502b22ada57ecb8d02a22bf26b2c59f079e1712690c28904e133063ab805700b601646a5852f00ba1df412085a1041a330411544c189821c9e69087269ac717b42bc86428d231c443484d61828a285a6afc59f07aa0eba6aecb631ab72b6c0a28bc29ab3167c1ea85c49aaf16742e046bf8e221afa213c4270bc5351e01880331a8d355626481a09aa7159c2e241dd83ba296a6a8c59f07aa16fa6a7c4931929353630b844f0c65352e2d082410b81352626d85fb0a7213ca6a3c28904ed1bc638886f09a8b166428043c987921996332804c9a871bbc38f872a9a83048c03547139a721c4c31b4d3788b201aa389c12d1a6d173639487130b9934fe20f87be9a7b116469dc3e700d51c5638f87150b9919b6391866c9a7304bc69bc0cd00d534d619d86329a67033c0354667809a199c36d46659a66199236cc6d91a671c5c36146858e2e1a12698c0c500d534be098806a9a5b091c122806a9a5716841174425822204742124d2987fa0b641874d278902347a36ac71f0da93496068806a8df31c4437c4d23887e31e2690c7290dc1347e0cb84be8d7b1ccc35e4d1d8c1e166432a4d1b8186028a68cc5690bba11c268bc5870c9d33be23f8583011a32c2642c3450701320e64182a1190a094c6774cab8ca2194c2ea8caa9a2b199c0264c838ada08441098c828d431b743504d138a161532688c5890b7d343e2cb86548e0b16842e245598e0a1562684c48d1a12157c3294d0d8b4208aa685c08d1601342624686511a0f174c2354d0585f6319a674c5e104a6095467484729a07100c0114d0188da178415146598cb21c9a67fc20d053d33f6106856e99f704e4657c355195e33e6109813905411b9e03180670341197632e86e699eb17bc320445f81be042222dc58119ea195221cc45b00ce117a219c4390bb210ca67bc351069a008a282c4d90a0933d6398864699e709541514cf183ee07c427a470389ba13840ea465f8cbe1c0c2ac4cef84aa33b61aa8ce899d7020c09b8ce986a6008a673c34b068e008a672c4df09c2008a24fc611093e195235cc7110d7115de248858f0ca50d9e2bb83b7068602341b34ce38b5e337639387290e151cc666e873099c304940814cdf87fa11aa66ec7330e49336e0e985a503ad3366140804d0d3e199e383866699af0b44188427b806607c40d381c084e309c42ea827a99ab0ff42364cd381ba036c2f14cd1849a0a6a667c0310bfa03ea666c5db0bc210c25f5c31d064e2faa663c031025201aa5f8c50b0666331a16bc04505ae0d141874be78b1a16242a54be597ca2fc418c8be697cb0c7c1928be4998f010c66340f381b203ca665c0d9025203ca664c3490add331e0eb802106253316022833300d5330e60385ab17f1024601780909983010c0eb800d00d51aae39086aa997f0f6c0354557836a0a9c2ab4cbd8b1617fc3274cbb851e0a44035468f867a01aa32dc0d701f1155e24282df0be6023426b84eb0dde196c1b4c68f0d6e08842ab83689973017c22e4cb78b4e0ec265ac61708a610c2659c3fd191211cc64cc35306210fbe64c84ba87d30fa403183ee99630ed41a18366995f17842394cad8ada084410985498a9211ca110c583044132ae2b0829a9953093413c4ca789b613ca652c34908e1328e2e9847099430a9c0da8c9f81de2d9264ec28904e9326e19b86329933321c36f4c9785ce008a64ac3fd19270d3c2354c91869e11ca647c5f10b020aa43214221811a0882646c477076a12ea645c197097932261a783fd08e5321e3998730990b11c42f082a082cf02340b34c8388e2152620184050045151e2a380690a91) (ReplayFast.packedGroup 6 0xaac0778b74986f173c20044f39bda059c22683fd0c2e371465a88eb0abe0d241978333065a236c26984cb0c7618cc279848d0bfa2414489888f05be0aec1558c369beb0aac3244df3890231f26f6c8fd093a059c0338063034233626e2c0670c2e114c1fe84351b3211ca6d9c58b0bfe19326d4c331066618ca38cc6210dea1c626d2c2890c75364629f84f29aff162c6d242f780f602820b3cd7f1b22244417b84a50946238c47983fd192a32246d88475091604d4475891311b617ac6bd872f02fe1a0c40582ad02cd341632c871a85ef242c6c889110c1635fc17b827d0e42341468e87370e6a1b7432c8dd31226179c312843d1bda0ff46bd846b099e132c1a48dc49a0b23cc6828db3025a048c0988c05177231e42698175083e2d041cf8c669b2335fc6c88df3122617e46e989051b6a23ac1798da911b537ce4858d1d0e6a19644758df18bde35ec6f7c48718f937b639a8659192a35ec2f788ea9b2332cc6bf82f70c2e113c6c883fd191210d46f5c0df1bd3048c0814de79976378c1eb84d29b23185c31e81230206100400f83109aff0bdc47e849d1b2223f424e82f71216379c4798d1d0e6a1cec32c865d1afe244c2fc871111d636d463e847711b5379e47e849d15360bdc48586171a3a1cd439d86590cba0ff46bf89130bf236d42f18de5192a322423a80e5032e301425e812d087a040c21a4de591b623f447183e9076a31c26f1c19f197536ee101854a9b23242c68e87370dba183c13e89111bc624146dd85e71b2218926f1c5e90a32188a6f0c2030a9d35fe1448d7e9bbf08bc118820b03ad377609480f6991b083414d461384ae006409d40a780f6029a17bcc8d05ee184c65980651b161144488854f02fe06745eecc0717fe187c5ee4613991a019430989110a9e320438f812f024a376e6028dd582ee2ee2309c90b191a0bdc6ea88f30c26116431d8c790a2a166468e87390df2140420f8bb90242047c22f8dd9980a2e4409e8bd49bab01946ea4dd78a3235162bd8d449bab362c22889110a9e365e38f8c809a47160432442f7991a23f424e8d9711e60bdc488844318f204bc66cc19718090bde24e890b0f1e1e4c4758613186a347439c86f91baa1874085843f07ee31e4691812f05ee30140cd8cd89bab07bc0f085029b870b7c62c4d97921632346c5891111fa23ac24e8d1d0e76197439b86dd0c1611142f586210a3224146cb8dbb9226162c2ff8dba9b4b17fc6534d8b8c2e019422a863b1b1618da646c90b0f2a1e4442a8c8d1b8623cc2518d051b6634742d3834f11d60fdc69182f51b4a0e9a6e1c855191a1e543c88dc31baa12944718c8911d6064446581371b1e040c07a82c3169a0abc077888e9bab24444858d1d0e6a19643908dd31226179c1fe8d7b18fa11ac1a4848911b535ee23a848b1af619026e1cdc31919374e2ff858b1ba312343264dcf8b1e19326e6c07b1a35372e03d80a29b93157c3264dc781be04ea6e2c0cf07d9370e30b844f1ada100408180df0e0136561e68345074d348e30987391a461cda6c7c23f047601aa691c6f90daa1bf42118515087a18ea646c8fd093a365447e849d121632346c788f311fa23ac22e8d229b1f127468e87350cb21ce437c860f1536185c4758d8f069e244c2fc8d9f0c6e366c28a82f50df9323624e890b11c634146468d1c9a0b238c48588f3062a3412646c7350e76196432e8c8c9b83065c0b34dbf890219026dec43f1b2d36ee387864e9b7311f46dbc57f0c81323624e861711d6363c48985f90c6e36d421e8c8d11b5363e2f784791b1e19026dac58f091e1932390c9110e42242a6d9c8f3122223ac230844118f136c61a7848d08d536be06280a49b5b163c3274d9591fa36544884dab819e06826d2c3d700d60f3446d834f1b4a23ac17989051b530b7c62d4da78cba12ea6d2c5fb0a8218d431d85d9098611aa6d1cb271b4305dc58c4d9f8bf218d26cec2010a95366e1fe84730bc610ec0728ce09b33037c0814d9788f2322a6cac8eb08ca111463c4d938bd611143104d91888a23aa200c433086210040814d8f8b02202a6c6c47519bd362e2fd854a9b1317cc6a2c2df09cd34f62bc86489967128c4794ac583f206f2399c2010a9d1ca636a84228e47030c05243a98aca0ea2390c547120a1464640471f986a187c63c471d85a20c4a003c0070cc11c5e22086208e2311d4475843f19151c3e15888ca863700f418d407f807e01fa383c3e51a7913ce26d84f28e030114659450389b2140a37fc15515891bf626c8d4489cf135c273450189b214020dbc02b036d0b8e01682e285c300b4170408f804e023a07fc03901fd03c601480f0813b00dc04e41cb8076072a0e4c03b03910b9601682e485ff00f417f42fd807a0bf233ec7290cf91b2639486c88ddb1ca437646f58e661bd2368c7330da11a2638386888dd31c5c37e46a78e2e1a9a33ac7170ce919ce38b86728d5f1c5c35746cf8dd21b3a35dc6e90d751a0e37486828ab31c442ac46ef8e221c3a36ec71f0e391a6e38f869a8d971c7c36546c58e3e1bba351c6a30e011ace35186c48d4b1a8c35946998dba1bfa346c6dd0d311a2e36e868a8cd71c8c35242098e420822003c721000d08263468208809b19ac02646698cd20132331c66300991986330804c89d3135c27444eb89ae13aa2abc5830aad)) (q (ReplayFast.packedGroup 6 0x37b609580fa9bcf04bc22e8063034105ae046816a9bcb10fc0778de387ee104a6eac0c7012d373e09081069b8b168c2b74dbf817e025a6dec601056609343278db98ac20a826d3c2ad1a4717bc6914d9b887e12f247ec57b11f9362606f81049b0324b41da89209af706bc16e84fa9adf0234678c0ef02d132ce02f80f4993b168c30c830d0a1917d60da85f509d128fe300864e941f03340d049138c020ad432748fd85be13aa479c2950bc5238e67b856e8d931b2439a48db8c32178a1ddc5a30775223e3018ca690ab01cc01147958c2a1cc23c9c6170e611e3e2f88df48e6317f414486368e53093414e4711841a1bea369c2ab0be21912363c06900ca119235ec5fd1939199609281068a6f031c1c2452592aa0aac44f451180c201940d044fd80be0fca279c24d04e9127e090810285f712742cd83b505f635ba1e3c58d05dd0e5e2d3856e85f705ec25f42f9849a178a125c665078d06662bc85ed0c81059e03b80908137059c0cc809b0b9e174c12584a50946238c47985a3069e3254186843109860e9a125c09b0332174c1cc88db0baa232c42a820d054604e440580951a15026e0b383970332026c4898c21091a236c326855f0b1611ac48288eb08060b7c075c2f118b5026e47580eb1222179c0b386090332026c47185a30d7a23cc22083f718f237bc1a78d7b09861cac36383a68137179c304859b0caa1ce439b87350d7e1b2c36a86dd0cb235ec63e848311b60e641fe88f301360be2075c2fb0496244c0b38615033213cc3ca879101d50bee475816709ba066430a82fb11e6238c24f87350cb2092c6f88912877304b40354399869236021cbc4a50946238c35e88f28497066461088db02ce1854279848d0c9a162c48282f311d60b7c2428c5681d7092c0b385a30f221e540cc861511d6137417d88f3087a116408383990772236c241857f07ee184430a8511120a0e5c17a80eb141e05dc51f43b9879a122c26843998c2a13cc0cf8de31a6e14dc31a43978c2a0e6217dc3fd089e178c21a82fb0c6d092e6f3863681d717bc21186d30d921964075419982ce23f424e824b0b9e174c0cc89130bf217fc48888eb120a0e5c22288e318f2168c1a7843908d60c34247850d07620e9c19f80c507e506660b388fd049617942e9849d09fa0664471834f08d611d41dc89110c12173448885a311fa23ac2228c79097610e41d983bb861a0e9a1dcc24b0ba6059c47e84fd093a0664471834f08d611d423988eb077223cc22f8dd50e1d0ee62d185d30b9e0c34286862b0861092e47e849d02ce092c2d186bd11e60eec30889131b6a236c475847707ee10fc63e8c790e2210e437286e30c2a1bc436a85250772108a1ddc16711fa127412586bd11e637cc23a83bb12221824368c5e70b9a110c64546bd8c321b421ddc8fd093a092c0b386150da21af2125c8fd093a059c4718de51b6a244c6f9847511d6065c38788f304960eec488470f8bde184421f82698b9a12f2125c1670c2a23f424e8de5069236d44898197180a13743ca879107fa092c2f184730a56163465384f501ca18d4173826903560aec12b8cfb00451bee1578cd08a4b14ac292857b12091b461a784dd07fa0c346cd84308d9b178c16a82ea8d8f0bd439446bd91e6184447588fd0bde11e42e688fd11d636f447946af8d5e1b0a2e6c6e10dbe196464386410aa61952292c5150a563624482451185be15ec2f983f708221b3436386f10da2139c21184258a2a0ee617a850c873314ac28840eb81d617321cbc59b072e236c2c7848f0e1e194a0ccc8eb0bca166c3c7879308f20e6448886090caa1cdc39a873b0dba196432e86410af206621ccc4790bca17542fe85fb111e24142bc86410e5e1a0c4658855041a0a6c15182a5026a065c077816485f319642f389050af2121c320409b89c6179c27e878f0f2611041fb86210c4a108c18f842503de0be429286fb0d3219ac334809b0d7a236c1a183b907311af6271835705c6121c20845118a1a14442ad85a519e232cc0e943bb8b36182432a873b0cba1cd432c87370dba13f42f383bb120a15e46df43bb8f1e1e4c271819911d5066e28a843d0c4106662f3844508f2188425e84bb0c4a06640cd83bb03de19a434c85248497059c30a84dd07fa178c12588ea8d6b1cc4321424b920a17b42bc824b08f21904395869b11960934447880b055206d40778264872f15ec1da834308ee17cc16f83630d6e1ad436286bd09ce0e5c28a82f510aa16942864cb5835606f2367c0ef0556105432486cf0e5d096e2c8856e81d7092c2f784130c9203ac152825b193a223a659c1a709e930de23e8db9076a369c3974c218922373a485c1f70aa113ce22b85350c650c5e081843685f703846f4416782ce37b417d831719660c160338c89060a11346cc8432862f37b417d88eb069e059c1e88069121613cc47983171222110463c8331067e319c1d38c810b4e13fc0ec8c20862f37b417d88eb02ce0f44033845709a6132c2468913062e0ccc65a863a862f37b40b382fb07a20d3c1d385a710a90bee47184a511c6059c033890b09e623cc17d8c6706620c5c1968c79003e316c07a88eb0e4310345c844f39bda059c033890b07fa113427989110e42347439a86591ba6244c2f38d7b08d6132c2af8335065e0cf461b8ca6996b0a2415d888f01f6) (q (ReplayFast.packedGroup 6 0xaec31b871c92bb1224243895c967b2cf4634839118c1266e048838a8e3b360c4cd46db8bb2174c319444b9a2a1b6c22542d787521c7416882d70b460eb276ec2eb05a20b4c1d34e0d81ce383276dc005036d0dc61b880929db300b41908d149daf0044005812b067601aa76ac33100d53a9e0658ea69da71314768c12f08c90ebe07f83af05fd3b3e00b80909c0f04c47034ecd8a16075a765c33905dd3b2619983129d8f0dfc0494ec5826218c419f84609d87031c0494ec1818e0242168c2d1065a0baa75fc33708b91a86101806a8cf31a8433c4ebd86620c3a75dc1fd19893ae619d84c908c53a9606c8ea480130024007806a999f333c07a4eb799a603d275ac05f00c61192759c33b019e0faa667cccf19a53ac630b861506253abe1eb8d369d5b168c2874e0f80ee01e42b741f18672383a0d3c1f1034d3aae0928d889aa300bc063806a8d5b0e741d0856e85c30c6416682fd05c219ac35643a585aa0bc21d1c5851aa1089e1d183a50add088e11182270add3aa603c80928d170194033850b0a9d19a633486a104fd072e34581ca9d4b04ac07a4cb980c632e254cc20303f613d2347c0d10d1d27c64f88157028226ea509c41f14251bb637686f694d72a4c2578a98949f01ec6724a49944612e4510425d84ba2924535826313dd263e05689de92df14744c748b58a2e25ba459c4db09ba22c645888b50a3a22ca0eecea503ba293a525c0bf00e602824f8ca1d027e27124f5c12b08c922ee05e80af13bd22e608f80d701e9097e45d88b884bb097c4f8825d13d5097e12f826114953a9e1bd80929d4b07a40f18a469d3f3a7c0a9814113cd3a7e4f8813d1439299e05980bb1391296e1bf82f0946b28d44e2815113e128d60a98a5a84df175c2ee84310ac615a41d389e9147228dc51d8a351d3e29020e0c26f0381296e0ab89b694a7294c53381df14b5294e0f681e314a53a8e4fb84b913e93a86098833108c93a7e1c7841b12e1265e09380fa9327264c28b89968d5f106c35749ab81b203e245dc5171175070626d84e1038126a64d489a70a3e26aa4d4c5190a3a26a24c3c0170125261626d84dd130e14644c24e9d8bae177421a4e9b953a2a5430f8a6e9d3329ec2068a94946b28d42068a3a9d2f136c26f82ee9d2b2a5454684b914893a4e1b98e91866a0bb2747c12901f53a3626d84dd00aa014c2a549cd9d1a27340a889f89d1b05540ac89b69c3f032c70f4d358bae174419e8d349b53175c2e88da8952312944ba41c183f60702508ca811522107c5084e8b89b6137403380650a953a2619e85bd1d0f03441f84d138666344a333c66708911abe19384ad071e0bf435783c49d0b156c2b0822e9d07098407b8b0c9d0304942168e7f86621182689c1f71a2539f616882ee9cf70d3c1d64e799c62042273bc1f503ad39d606b811f0209069e0d381bc9ce7094c108829a9ce313ec0fe8ca69c7f17a471f4e6f819e03441634537819e14da736c58907c6031c1c34e6b81820bda43ac4a5093a21d2681c56d0422340c2354e698692122c2374ce98bc233a2733c5c7057e18ea732ccbb00d6151431d4e63820610ca730c4a50ca9397e2c38a3f856628fa35ac6b50ca9172669685c78b92156c2e34e5d8b120f7c2df4e5b8bf2345a72cc121020934163208d050c41395e2fc8db48247048c0834e5580be040a674c47306aa33a2729c3fd086139463928c8709461952727c30d0c3210c2726c51f0c41392e03a829e8e43316c3908c789c930b742734e47869e0e9a38dc71b09d11c3631186dd0e19390e294859d0b7d1bce30f84108d771aec3794c9b85e60ce464d4e3d83fa071264bc33905e5321615a865090f7163c489485d8a2a08d42d747e9879a32123b1c35305d906ee2ba81bb1ac617b41568641090e1fa20ddc57503761d8c243885c8ec719042f7885c8ec3176c13941bb8aea06ec15286470c86121c2f882af107906ee2ba8e4308ea121c2448e3d0c8617942f8883d049a21ec3b1876110da320c09b8cf90b1a39140dd8c971c8d39161268e449c8f0d2467c83890702032c0484e3d890e38f2722cca904e604a407a4e438aea191c32082ad0bde1fa2385c6ed0e1537ee6fd87369c83147c274871b0c4538fe28f84e68e371bb438d4e3d855a1fa271dc3fd0bc533d623c8cf49c730fa41f980c5076135560678d549beb18ac31385e28203007400b81011be938de6698e289c6b0c4c18782d71b8938ce0828e3181c603842f14e2f80e602fc0484e2d82761c4405040f181aa03c21c5c38b0abe0e0a715c25304220a82714c12701e9138e33582e509c6071270ac6311c2a389e2c2854c9c4b130c2e2467b8c0613ea1d7c6a50cf50ea61d483ae847319a434682389c4712e463c4e2181a20fca70fc37b07e5387606583f09c37156c2b283869c3316ac6404e178a2e0b8a70ac6310a9d384e06f8ce09c2337b407a84650bfa334a671c57519c50b0614282c086e30dc41be856e9c1f13c41774e0d81ca178a705c41908b9382606c80f49c0f18c41494e0580ea024a04ec2d10e3a14ac177406d80da0272701c073017e028a671cce30c8138060fd81be9bff17bc23c86449bfb0ff421a4dfb8dba188a6fccd4309cd37de1938a8a94b329fc52c84ff152537d66be84348d9f17c43674df38bb6178421a471d865a1c726f8c6dd0e6d) (ReplayFast.packedGroup 6 0x222c07c80ef11ae201472582a70f0f023455646d5918a191448082b11ce61e1c3c48cfb1f32100c01146458c1223142f58f9f1116121c15580ef0c8a1cac392872f0d96321c3418f3911de398446f8f8b191223ec09a86d49e7317ac79c4f9f8e22213a320c5750c81331e0ff8cc69f3b017c1244f9b86120b6a7ccc255026e0a727cbc12d0341236e1fe88da9f2b0d242478d071b593e4e1a4848f1a0e36d27c8c01d02753e3e0928f0a9f170ff47c58c889a230f3c6884f8d87fa11cc66a834909253de66a5822903ee377a51fc5851ef10ace1598cd10ac228fa6ebc5eb1bad3e2e30c830d1c9e384c21d41d983ee07627c4c51d0a013e1e3048d0e9f0b09046b24f8389ba151c54e441187ee10427c0c0751d853dfe19783f29efb20642ab891c96cb06d41538b648e2b090438244d79dda04ea203c51f09ae18242f587390e6e1bc436e84070e293dee2c386529ef314a42e04f77848208a2653c585194d32fe2018cbf08d539862cd8e609eeb1464281419b993a066c72749a78a3217d2282c5990a091b560b2817f1a39183628f89a6884b0d2466f44238c1a11041fb86d50dba108c21287169ee7120c6db4f719e0e3ca42e24f6f8b0e19327b6c441094631e27b5c26b0bc53da62e584149ecf04d46444f65971e31dc2068c589523128c5484e3f8a3e38fc20486209ec703bc5c74cfd8b4233f23ebc7d71ac9339609c813719c93d0e7768f429ec3300c5c7815115fd3d7e202813a9ebb0a5c2b74f5b8a52170a7acc3cf068a0e127abc33505e53d5619b82f29ea700d401984fa9e730fdc79c4f5187be16242458349070d3d1e310840909cd1bce6a282df0de5104622087171e8e10427a7ce0f01293d362b485e299db093c6764dfd889e185c6fe4f4b8b1a0e12171c4e505c53d262d383ac9e8f145416e8ca688970c8c225450d8c2a1432432c5d50bb618e2203c621080e38fa40dc81710363274409485b90b6217c64e88648e131c242d7498780be261a669ccd301f13d161a7846e9e87383409d4f418afa139a38bc5eb0e2d195e2d386569e7f0b7c71f4f3d802e03d279dc5a7074d1c5e30687169e7311042094f2f866e0baa664c3451e5d2f7e00d801f02751c2e16f870a96e716246644ae596e62b940a88bde9e6f2c1c0c78b449e6b05740af8bde86370e3c18d4b3196462e7c0c78c00962b2cc45d4817d16292cc60bc817516613cce5a28b61031e2c1a55ecad91542063c55e4f3182523822797c3cd075932b66568ce9054126ce28f89b29e5b185c21a4e418ae63902795ce0f01251c2e2b9851f1c7e1c2c2d74f298192025a793c55b0aca0e0278bc33705dd13d678b84f505d50b4e16982ea9e4b013435983c48d471a8c2934f23808a0c2c01141d583ea0752790c0cb1b091c2637a87089e3f08ac11485a71b95041609281049e3b0b4465383331ce13406680856d08dd3c6e6668ce1087539c6738854f194d13d678b8069067206f427a4f19995a33a41514f1789f639c40de4e4580ea0252700c24d1c8a03646548e0104e939161268e45037e01940fd80f504e91d862e7876090bb1694115885d0a1d3c561068cd09e27048c083811f04e913a62bc85ed09d133b62f0825119da11ca65fc3550045100e201835308d50f861f08cbe9e23167c1d64f0f87fa0e62386c70d0b5d2b7604682a715b9392e04a80771c9534ee1f28d3a92df147c4b74f0584023c12681c2131a05370623f8dc085b3011416c410180b204026c5c0671b152586020896086fb0dec1be47c986a61f226aac1271aa9385619f8e149d7304bc75c4e078406381a766c1f71d993ace2648eb29c7f15cc71f4e438b0a390a036c0ab00d9369e2438da69e0707e40df45038c1e140a37ec60f0df902fe05f8f029cfb049c704432d865a39f2786c3371d2d0e6e197839a99af0cb466b4d8d84a23632785c33f08c934be0ff8d2e9e1308042a84f078196025a782cd2d0a9d3c0e0398e031e03169c0504eff8b4e0bda447c1bd111e06fa77ec5fb09e93bee2af83ac9df303246c24ef781860bda77ac5670ada0ec2779c0cb06f63812778c01505dd3b5e0958ed701e93bbe30b843a8d1f08043474eed810602042b74ee581a208042de82489dc7033c1f94d8d849e008a699c021037d33762cf8345171316242b74b838a9226b609b802292c3048469947d78b120d146b3871d8446030c03f434386860d8a36dccdd0b61197e2e985d90c6d136626f84dd0bba175c2188231865e0c42114c2310ace08a21c1c4d90b2a197a04ec71d11ce1c7423a8ee3090e11ac1fe899d09461c747718d8d090e11d44b0846b0ba617843eb848512d2100c1c1812d1dda0ff4772899d0dce2e245a584090882107c5be89ad1706027436d4eed890e03bc4578275055e2532775c01b1d813ba612682af0d790df61be80751a32383a773c52f0c750e0e37385110342354406783829dcb0484082840508d50e0e1c183c7878e0e1a771c487090a0d244b44d8d9b1a379a38ec47b0e393b860908d989dbf137c26d806705dd31a60608dca8e3b120438e4c61848234aa4c5c5cf0bb609d24b0c12701ea382406e84708f93006c00f8403027611c238ec47f12c20d2423a871d08d51f1e0638d848e3b0ff46f383fd1316125c20184050bb2174c23f896106921f243e38475127a11bc09c80231ce6)))) (q (q (ReplayFast.packedGroup 6 0x3f842e9819b132a1274159839903320c1438888bc860b174c7f08995033626641828f730e5a1bc46eb8199094a128c2fe87110de623220cccfe1060a26642bc8995033612940cc855f068215941a783c905be120c7b985930e5a1bc435c8d4506c614541d985bf10ed0f260cc834f1fc2066c2e98995093a0acc1cc84a510d506667f0819b0ba6265424e82b30732211c7f08609060a26640cd85d308d611d40cc872b0dba1b2c39686b90de2265424e82b308e615e41cc84a5094617f412c85e505be164c6a288fd1bae145429085230056111c25e83c906d602340458d150d3e09fc42d8625087a1fb43f58e4f0fcd0f261e480a9011602c470282f7154d12f63b2875d0b861da2223c44701da105a182c19b094a18043cd8931069e21a430083050336174c7f08995093a0acc1cc86030b2217f42e987190b86169c7f0879b08e626642f285d10b9e3bb409d80df086a10ec21e82f5097a2322182c7190f361c5c7f089950336127415984a5133217f430085d3060a16843c489310b860f541d382f507aa09042e385151a8a1bac46486f50b951e261a78930860b1e6c0cd84a50c0224c438c8fe1132a066c24e82b30c0617f42e9834f1922170c18283d51f3e3c4238cc79b0336128c30089468e2f066c2e98fe1132a127415983990c022372379c8c30b8622fa2e5c5190df9170e64e8e4f1f4a3e3c7ad44bd8c1212f22c9cf3f1a863dca25ec5190e321bf2211c59f074d101e22282b28337108c0cd8fe1097a265415989990c0217942c984070b961c442e145cb8bca18044cc8fe1132a12f4159819b0846164c2038f870e222212203c9551f0e147c35d840713261ce439b84410b961bc436589470de63c3c492459383363f8c0cd86010e2e164c4074717855e1c440cd86010baa21c43f78faf1a15164e7f084bd132a0acc24585928b87066c7f084bd132a0acc4cc86010e6e1b7439c86f1110a147c79f871710e23c3c4404423932a12144cc8fe1132a170c0cd86010136108c46745c38f123e1a211c19b0c02108c46e84750b273f8425e899505660f7c2c489990afa066c30486010bca174c2e88c930692329467e838110f20b7432a87390de2170c7a0859d0a32243a211c601101e066e7f08995133217940cd85790c12146468e87390e6e1cd437886dd0cb23d1c0cc419b9fc218244cc85d303361cac39b81990caa11d42cd8c931f71066e4ca899911be1b744ca8fe10c12173c32a85930b36214c2118fb90336230c388884c9f7322fc388884890a7232438888528fdb1c443f64e6186120e9a67ac34f1e21265667a88c0897b12f44ca8cf58e22212a4cacfe1132a12f43cdc6010e22216235dc6091f0e37c472644bd933233d439a8659097a12040cc44bd897a180447644bd99ea1cec32e87350cb21cdc4cc86bb1fc2266436e86091b26148c29085e5088a1894365860104b211ec7e7879b097933d67f086091a3a195473085530b263f842e78fe311823ee43958cf49fc718044674fb991921b742118d930a2a3ee27f0c5fd119a17f438888568d7715e467a43438d760d0a6f1c43f1bc53f7e24583809f3f3e7c17b80610a9a171a7eec08d15dd366e3938d9a9fb7120c6a28d430c913f662d08b72833717942e9819a9faf15d467a4fd5869211ca7e9c5b90add3f4601e803b0a093f3e014802d082d12f625e84bb023202ec3344dfb855e0a72652c48b194926664cc87110c06231a4ccc60310a126560cb82688f131ce439b86f10dba1e224c9c6091bf63e1a4c8c991133214644ca496f92de264a4d8c51d0a2e26c27e6c06700ca152c31d4dd18bf237423c4c6090f113f2e7c383bf07dd3f2623d8c7684d311e42f784450c1209a27e3c07b1b8d3f162cb84a30c2219527e1c3a71f830cc41894d9b892e366a7dfc07b02751a8619e86a09f7b12543088d0e9f77182432a4fb9917e32744614fb7820e040c30b8e309f6b17e43264fb398522dbc2068c249f63049c0794369811a160c1b44faf812a391410982a0872f08341cb44e989d2350c0cc45c3870e3be42e149a78afa269a7c1c4db1f050b8e19282e29e6b054479a4f1187aa3c42080c051020139262c28e4891fb17cc47e45058c1e14127b9c5ef1ee53d662c48f589a8b17cc6a245f58afa17d2489c58712252bf657e8c0116c2057c56c4fad87be0e1c1c58e1b068e3b2c72e4fab9842174c1cc4fa380ce3e8a7d4c1f9059532163008c8488231b2c36e84109ea7162c7a9434385be0d0a7d3c40916fd3e961fe834f192a393c26183ba86870ed41a14fa380be0fb27adc6191f4520be2cb85ac904b209423b882e9c9316747ad45c38b860e0428a8e4891c7167c4714d7b826a3242110cd7b044139362f48e4c87eb0fd42394e158406385271fc3df1c7d3e8e186843a9a23167c6884fa18b0e352a6e4c46d08de174c6e44f9f869e0f546448ef71e213e665bb8b630282055c5aa8e05157528fe2458a3e9efb337c79cc55f0aca1702725c06100be0a4a71fc5890e2921e62cd88789a0f0f7c2e34a3f87be1342173c58d19ce0b9c01149018c3210d2173c2e7070110462f5841091b7137446d48fb9efa2522477cd070c99237e39a8659090e066246bcf5f08d5222e2cf87d68f1317ac71f40e181c2042236ac59d147d19162af84708567231432289010daa123c1588f990566) (q (ReplayFast.packedGroup 6 0x3e9450d4a25944a02642eb85d10c7229ec4fc8a27149227dc74b80671c1204fc5114a4994f6187c47f84db09be122c1784a4393ea38245104a25813229ec4fc8e93144a3a8c513c1510131289604c8a7b13f23a4c74b80671c1204fc52449f994f63f6c4fc4a1d87c63452509c9bf0382270a4fcca7b09b6137c2ae89f90ad2317a05dc0bb017222cc7ad8a6293f329ec5098e9700c602646c28a1d144a04f44fc4a1d828605544f349858bae17444c286331311284e5098e091a31050650e8143028229d250eca2502b62872509cedf14f51b6619383c50db211224c7c03d0076295a45bc11914d922ce05d898e91530acc45444479526284c541425f89ba22cc12f8f470a3e22da176c35705e1026604c8a7b144e0bb478685d70ac615a42ee84db065a10c41d38a85151a2a5454d838f088d0bb64f28e2f05d928e66578a9c85db15742b482ec84bf137412f88b28d3f1a7c47f4a279fb629ea508ca5d0f9d25de26d84dd0b7a3672176c38712ed03a61fb8414813329ec2b485dd05da03a450880988497136c26f8a5a8133285c01b80990bae158c2b484db09be17444de80271ac20534055814b1e1a28f45198a3b1d262a046fd8beb14720eac51b82f11d9628c431c839106ae290c08e861f049503a61768a7b09b6137c53e8d191e1a3a4c5408a2701d23b2c53f8fbb14ee052c4e94fbb8bae17446fd82bd0c6e3ee674d89111e232a746578a8c81d329ec04c80350bae17742ef85d11e2203a402a8e969e23373c5408f0d0bae17742184a8189b60cb2513ca7b1a323a4c5108099143e0e445138e96888f106c2568446944f287c2b48a7b1d26158c1d58f0d1446175c2ee806300ce2a042188a270836111a540c4a7034129fe2b1855d0b7d29f653d82ed0ad21774508c97706fe11c2503c5d70bba177c2e8836a92fb18dc2b184db0aba13742a38a730b8925de26d84df05e10bb617685690bba11ac04c8a7b0ac615a426e8e93075a335c4bb897994fa2a241c88a8092ef29ec78684dd19ae17742eb843109ce20a47498447151a2a6c2568a94888f29ec7498f0d08ea25d47888446905325dc508444792fa111c156882892ef25dc20d841d140d25de53f84211415139e0908d88888f158c26d855d09ba25dc4bc897d0af217b4324872d0de2139c28a85170a3216fc6bc891085db3ee404c8a7b0bae158c2b485dd09ba29044f482ed075a28e466b8393146e3c3451d8e950862106c269897486ef010406f844685db136c26f83351d260bb451e83771f753f6e19a8e969f9f27a451e8fbb82be26f24c0c0cf12ff04bc0d0451b818e0682125c4db09ba26044bf85170a36092a7dcca7b1f4b036474b806701e929f61c9839514f929561988a549f3f175c2ee8f9d8082011421b4855807e215279ec33b13d526a66fd864e8d3f136c26e89a88d1315747ce42819e7a02420e4c11103920a04344869e86f70dec7834f9d8ba2193278dc03f1e35155626e84df0aa91c0e06081a0888f138426f802f088d08960f982250e053e3e26d84e10a453d6e0398d86839307840e44f4d84663cfc1174f478a32145c4884f41807e010c1194c138bae136c26e85d1182618d279fc4dd09c207cc0eb4f1b8062138426f807b01b2008a788c4db09be174461082f09df73bec51b4df79bee0cac1948a869bef37dc5494e9389b6137c7494efb945a13fc5214a5d94ba2a7253cc4dd09c239da526ca7909ca293252eca5d09fe2a126fdc26d1d1d29c654e8a7b09ca29422f9c5f31bf5297e52f8a648e27080c2eb84db09ba17446dd871314e1002600480909dab0cfc5394d619ac23aee0a8813f13cd3a66101897a94e708042e54a718ac615742e249c5938a29c41ae8a729bf715e47ed4dd79d3228026b0cd6113d136de2eb85d10c6d295626e84df085a0c4a523ca4709ca295252fc9ed081a297a698ca5114d2086c4e94a6f94a229bc1308a009a2b136c26e806300c2152a657c5ab14d1329626d84e11e05317e1c382f0982718dc19f8d9c949f037c5274999867e152a4caceb513270cec1f8497b867a172a47ec5610ace170246fc8df1786053456d48df82860564565487790ee2d8c0ac8aba90ef055443b4885867634ec2324881867634c243cc2b311fd21de0af8ada90e303bc421485b980631dc25c8c6e90a703bc0da8b6a9027309c609821b15ed1fb62ad8efa8fd7274c5008151148912de25b84b518d91f9e3f384a510251f9e64a84a3102d1e6e2a1854500d51e261e683a88ed32cec1ca8c5e8ecb31c4633839116811d7630b84648e332bdc5e58145170d1c5e2cd8fba8deb0cc419d83a68de70aac2c946cf80663aea25ec2b11a110fee020804508750fe625184a512f506c60328f9c8113176c78d400781de12f4397868302d2022404581650e561b2c39686f10bde15fc16f8fdb11fa1b3c20b81e9065606c41fc83fb0236001a375c2df16f5189620d841f1771180e0228ed48c0309346fd45fd81de2e422f2c0a105ee32ba2aac32f06250dae7a6847286cb0dac2aa83648b97137426d854c8b873dcc6a188fc8b2715d4321457b84060a4a291c1fd037d1486341872e897b12242bf878e888f01d401143c9833200cc018827686c70f542654343891236da03bc3490b1217141c280771b0d0d062bd8d4508ee0d0a182c1a90429066e1a48fde8333) (ReplayFast.packedGroup 6 0x1a0c3a0821905521df43bf82a3090604d46b7400b8c721cac36e82190f2e179c30485150c42002c2208780801718e439586dd04321e5c2f386090a2a188421e872d0dde002c3a0858100b200343be878d0f0a083429486190f22165c42e8ecd0801016e31c872b0dba1cb437782190e8216043cb85e70c1200cc01a805b00ba0664388878b0cf613e42c2858d0a2a153c311862104fa10f41e485db0bc21e8c3d4879f0882165c2d687a5076e0c343d0400b84321d042c087970bce1824018803300161cdc39a86dd0cb2323c32182a50afa106c311827d04e21db2005c00b0c7308643cb85e70e82160415686428afb1dcc38887a680171e5c005878b083700cc01a85150a3a13dc2c2879080171cac36e872d0df208643cb8d1d00b2179c304800b0c421bf421e82f50836398c3c242198f32086431c86b30e8908663cc824b0c7200bc01a82190f6a163c1a4848f0711086635886d70e1608647ca8770843317a4304857d049600c4017803300b6017448982710eea154413e85970a3e3904386821904362ba23bac9130e221ea2385c6d7006200cc5b280ef0f011b5e15882b50ede0ac4018803310a61e8a359c58f091e00bc01a834907111ac63dc887b0ef206d435882b10f551ac643d8779054e1f140188033193d18e63cc86390f2e1d043c086b10aae1db2358c2df049600bc01a805b00ba244c15a85510f22165c28f870b15da087461c46398f32092c3c54521881a315a27fc22f19b608a2274cb0318ba0d7463943178fbe1d443ba81b509d10c3602c800b061a0c5a224c58509f5111e15a8d20875f06d456e437d8aea191a0c0c18903022e8217ecb25030a2c42176c7a704961eb216cc311087505960bf852102c9092e2ff8f528467128c25287be83970b3402686a51c160bf2054c4e51db60b8a039c1f70666142c2a5404b9bda066475b40479faa124a001c003008e3c1c05480910ac60df2023c449000602a4023804b01320b742ae8dbf03363e5a023c4490006375404c82dd0aba066c023404981320b746eb4047889202a40d080471e7e000c22480a90ac615ac2ae806700ca04bc7ad824b046616fc12440478892000c05485d70ac615a42ef84dd0ba201240238e0300e60684373812f02020b641d3407381320b742ae819a80970afc024c8bb13b602c45314047805e138426f88548007274c05a82ed0dae13fc74e85550006298450280b514ca107c0398a2f015202ec05a80ab13b602a404c82dd13da297c0a2808b14320b841c68dca8007111c4e980ab00e6000c11282bf13b1000e22384ff07961b5c74e855500e6011c0258049013218e415f8a3b145a3bec51b82cd083e0bfc1d786b10006072a31cc44700e60afc501444789fe1b5c79f85d70796174431c8e9d0aaa329474d84db09ba241c48688f50d66111a27fc4ff13a51b5e17680a912fe11260398a4485db274c05a80ab016e01cc04c82dd0ad2157426e82ed089213fc26485550986280c4ec8a2f146e28f452083cb044a10841b08efb0712259227fc0b71519112654685d70bba13244ec8409916610ea176c5d70bba10d44e980b5015601cc04c82ed09fe1b5c3ec84491406131c414840914191f6604c84dd1476278453284c7079608944148a8f14b20d844b246d781320b742b4855d0712131c5224449894e02d40558073008e012c04c84db09ba1f644ec8a2f146e0f2c11282cd083e3bec17f8965133e1aac16f86d708911f6604c84c71052102454b44ff85da274c05580b70ac615a450489df15120e9c27f440986c210244ad44ff815206146e58a2085db274c05580b70132137426f85551d9228244ef8a8715162a2420e818514423c6c4fa840d130902ee09381a080e702cc03980bb137205e44e740bb816601cc1768a670796274405689b5044a270445989c709fe1f6401f8a4f01751f6604c84db09ba00cc3ec84e5137d02ee0598073137605cc4e74073817602b403989e491670e7c25c407380e63bcc2ee856908d51ace04c82dd149a13fc523407380e615a42ee8ea708e112e626e84df04610f2e19e897686ff0b3417e42ed817229a204cca7b1e1a29ec26d84df1d960262125c5d70ba225f204cc0991386092c26d84e11e0629e4529424b94f2077204cc9c30132092c17681291c12288c0b688b914150bb61258a7b13f2136c26f89f705e20dfc51389ca8497092c53d84db09be0bb41788a7b13f23a4c04c84b906fe289c4e442ed8132092c25c89c314f627e474984db09be3a8c52d8129148604fc4e4424b94f6136c26f82ed14f627e47498099116627e453d8e931bee270c4f789fd144a286c04c811b04fa28a41258a1313a60134359813f079627cc7988a1e87973a4c1e581291c1228aa1e5c38d13ea279c1e583910b5627546e689ec8497092c53d4a2993f229ec26d84df144e296c4e94a259436026408d827d14f63a4c26d84df1d2e0bc4033837f14ce284c02686b3078a272409f81511485284e014802b004e284c4db4a1b94f2263a459c0a91166299c0398ec693fb2a0453d49ef93de27f44e849ef94f6092c4fc49c394f627e426d84df13de270c52d89d0938729ec4fc89ef0bae174431c80991d26136c26f82f106fe272c4e489c30c3e12e424588fe93df27bc4fec09914f6054409f89fd1f4a28a24f7c09914f628940a8813f13de))) (q (ReplayFast.packedGroup 6 0x17b42754001800222023a3c001149d1c4e00087128e8b0004442474380021e6a301c0010c051d060008f188b9300042e4473f8002238a173c00105cd1cf60008cac8e1f000465f470d80023c8a1f0c00107c11c2e0008cec8e0f000469d46f380022582374c0011b191b5e0008b828d67000469746b180023c12357c0011d5d1aa60008d028d1f000434746a380023992350c00119d11a660008d7c8d2f00046c74695800234da349c0011a711a3600087068d0f000469646858002320a33dc00119ed19c60008cea8cdf0004673454980021522336c0011989008e000802280d7000403541cb8632072a31cc5ed1a79188e22784ca8c4317742ec85d31cf1187e000833b1a4918166d1818d02f62e8a03bc56700ed03ce06c80f2849704bc12541c983c20722044c5e10111170e1598934882b11ec20a43b981020ee227cc12103410dfe24a84f88433031410c435186320dfa042c351010916be1ff8f9a89e7066427942f983320be2139c19904e509e60cc827884eb066413a45ad833218122c9c039177115f6094812b0c7515660cc8e008a4f16247d6450583323c4a27cc4790e1d120e000833f040234e2079c12701e61c4409d444783f20b0a20dc2a71139105e20b8c0503262c9a20bc17f02f62d0220ac5f71bc910065db8b3f02ea300a1fac5cf0ba610da1f5c04500820ff430b84368793011402083fd1ddd0e465d7839117610eee022803f17ee2c941c88bee817f0f346ca83a9017e386a1dcc001042226b21d5cd11079e0d142cf84df09ba026476482dd075638bc7ac4383800234446b28201079e167c1a28d67074e1f5c0618333198a17442ee85d70b9611546b4843486b304ac4f583590c2e11721acc12b1c210c5e06f8e5505ed09de0cc827685db14cc6ab42e3800232ea167cc99014a028c1f883eb00fa16845c4427d80021a82125c6e708c508de5718b030c3e2bea10cc39f0145085e3258c40841f018c030854e841300042ec86330cbe080c1dc41b78052009c555404b8256012a0d2c00119ca38ea0b4cb7702a22baa042c20f013e0212074c3bf076e24a2054cc2b1e522bfa047c20d045501c6000806b1a5e080431a406f8b0a14e477e406d800201046a0405d83ca086c05b839300da19c4346823680b714c42df40599baa3ca416340578ada0e1201ac5f10de500ce2f886408063161c6e8402f8b3e0f547234025828a2f12005c1991951001630884950d6900063ab80050f020004077876c800b1c443be40018f0208642f7800b004a0164243873d0e861c4439f82ab0002016c3a9857919821e3c2af85890e561d1436582df000e105409a83f4800301640198743041a1e0410c84870bde015c017803500ba16a42cb857502d2190400087450e5a0d24377800507120e1424583b307e216b432b84e50131001610c87810bde016424386410e561b2c01981690e8a00040188035000a1454272851716f603a43a8848b06f21d2464e874d16f20ef43a340058ab608643c085ef00b2121c320872b0d961cb437786f9006605a43a28349000215d42cb85a90e861c44106863f0802338c417848b06f208d43a6822b1bc60ef40e387490e8e140c1dd83168003086402d857500661e042f7800b0c3a00c401786410e5a1cac39286f90dde1b2c55d8c870b2e06942d785b1065207a405b8001011e19bc34286a70dd206dc0548527000a068c20b8d1d0d5e1412000c1e9000201bc03881b707061a8c34341a583ca02d411b86970d2a1a1433681b70002023a0b4c2190b2e1e042f78031005e00d4241857f0c821cb43778abb16fe27fc1ac835d0ab216c403781a50412079405a8693046d016601982190f02085c02c81b504960ab42418d230e5e1a0c13e8169032a05aa13ec031005e1e1a125c00b04961f6c3db85fb0835092e00580351a9233042c487b482d3086415287810906348c3978683006200bc0468aab02e205a202cc24b0f02002c018802f006a1ddc02c8cc10b121dc416f808d155d092e10c8781001609640cc8d470e220a2402c85db0f52369c660872d0c6a162437885151a8a1e7a10bc0330432165c2c087810bde002c30e8031005e009401a8abb16fe27fc10f821b042e2ddc2c98b6f0e5a0ae415e86f90dde15645b88b6307920b3c1ac81e7023202cc272832505c61aa433586990cc63f442934033806200cc5b542198432092c3aa87110ef609f43ee8781006200cc429427d8496002c2fd841b0f7608643aa87110ef609f43c0424b84321e04005824b0bf20ac4327858f05da15f4223827d0f690bb610c800b0bf20ac4327858f1956345c388878105da0b7c2e184f90ea5170e3c087110562002c2fc864f0b1e0bb416f802f006a3f72176c03100661dc4650874484331e0400582ed0f5a08643a1876f0aae1acc3cf44f9891a1d142d48057006a01743a683f309ef0efc62844478eaa092c3a7441b806600d42c684fa880300bc01a87450ea60e2c1d9882e8793165c2d7430d8b0e3ed213ec031005e03bc0468aba843300c4019844680b7002c01a874f1a921d4a02cc00b006a15f46a487a90e221dda006c13f027a2aea005c7810efa002c3a082190f2e0834388876d191e06d439685c30de21dfc4d385f50f1a147c26e85a516e61e42005c78b00b600cc01a800b09f213dc2ea85610b1a1e043b686390e5e) (q (ReplayFast.packedGroup 6 0x139407784bb035e246c2ab808d1282136c2c58db30442081c42f891b091a195c1f480e9170e1d4c57b4221803e016415881c5102e1394280891b0aae250429588c90c1e36cc2c5808d090a03bc25d82b5054a06bc2fc848d127e0efc11046078bf2308424687c90c9a36cc178855d100e106c375458388f63ef43648de28443088434986810e7203ec6f6816b1a1e13f41d5450180b20ad41588886883737b420d44e580b20ac446044478bea1e1428a8447119112ee02c82b1035e232a1d2c48d1b91071602c82b1118201640e28475003e0ad415881af0ec2139444c889f074a1b7c246889b077e10fc24a84ba89cb016415881af119603bc3b08357038a01646fd82b10ff6023424686f511890e966438fbd091a226a0e2c0590bf2193414782b51b6607142c78dfb0562160c1d284e5112a247c40880ef036a2d9a1d2c5831b6617e4326858f0a020e9402c82b51bf60ae415888c11b86201c431889d0efa36fc742458380b217e4326858f1b660ac42c18607090a247a303c059056224da2c1c0590562160c24288c08b0701646fd8db30bf219342c7828f056a071415884e5112a214c40845018bf219342af846a89ef030c03544bf96c62d540b68b4c803f13dc00f8059056220540468583035e24e41528607126a11fc0cb83bf093a12fc37286e10d7219f46588dc11ece249a27bce57003e139602c82b11231099606080c30591007e02c82b51cae140400f82b11129007e280801f1cae139430b8059035e17e41328c9b0e120b7c27b808d1912391457744f785be129c1f484f70ead1c262808059056a0ac444e45018c2e016415a85f90a02007c1328e5709ca016415881af0ec2023438447619cae016415888bc8e1303bc2ab894f0deb0efc349cabb1e0e2e1a00fce570c2e016415a82b10bf2181c44d801f11f5181e30b80590bf2113c31b82bb091a133a00fc4db0b16364400f41f7808607dc03545019bda37ec31b44e58a0203bc13286170bf236d44038059056a17e464d87fd05be026427242658c2e016415a82b10bf2136c2c58d911b6a007e71d801f09ea0bac132450180b20ad415887f289cb334c5bf44478c2a367a20dccd31d1e03ec30a8fcc875f071471e828f0c750da60ae815716c10d961eb83d100d50ce62af855b007e01141d841ab9c4631c202cc5f90c9e15740d5805905121d84138804b0c6d087e5738b7502a22f8202cc5f90ca2123402c4217843e13944034059888e17e432785610abe1e341b480591ce60a6c2ed85e104aa1dc41b2833306720b6c10b43659ce618cc6b5821799f6008a02cc4470f1a08fc11d85f90c9e0da40d58dad00b206bc3498291057e0b8c10b83b306ca187c19a83af18222b7c0ab8bd8875f32f41d78aeb15de2c0c272841b100d0ebe2fc86330c2a232430b8cbd1b5a140440c8817075e12543cb4501843e30ec62484e5011a247a1d7c807103a145c0ab8c48842f111c34982bf0bf236b402c87a3088e1e3411f85f90c9e0da434982e31b5a156c2af81af09f61bd40d785f90c9e111c11a86930f1a08fc1b482e30eda0afc0d58dad00b215c465e86510c66181c30a88c90b32085c3cd82f5075e145c3848500875f207444f83af12411e6e2fc864f0ab6157c1d34217900e252420d82168edb17e4327855f0ab60ccc1d34693888e1e3411d85f90c9e0da465e81af058a1db430a86930c761b9c6ce46938dce1a4a3c6c5f90356193c2b08cbd0f420a6c2ed879b00a60a3c3c6479b835e17e46d68cbd00b2111c12480cd0f361e7c4378841011a0a9c575479b835e17e46d68059088e1e6c3fe880510160efc3d1caf7187a055c5fc479f83561e7c41c47a190761f94431879f836a0a9c608479980c61e623cdce6f1c421e6603482488f2f17e43288475097e1b7c6438d1c888f17e4328848d0bf2193c0d78dad0ab60b1c16182910aba3edc2af81a101823a1422388750d372d040c68bb889f713ec6c0894a89f703a448e83bd122d123e5e28bcb0b562f5a223c3ad076239bc7bf41ab997a06ac0e2828f088d06ae65e828905860b140fc81bf003a06ac7148274875712c42578c6c86d315842ad8f40861b069c0e2823b045509960d584fa84af1274548401f803e008412b41af861a11d472d82b1054a244c2fc87fb110e23042fb80ef075636d445e8557118e01bc6bf81af05ba0da4365869b04c90eae72d82b11182244c44387fb061a14e44638557091e22f21c1c3830756222a3c8c59f1cf51e36158876c8f17093c0df46a3833e0674351874308ae13242e446a3833e0674351874307ca399a3c3c3e707ca0b8c31d85bd05911c9e25f87270c8d1e1628b85f48f03054c56d476d8eda0b0a329c6510ca617546dc42f38dce0bca3bfc4771f951df604680ef090a2ad227ec06709f91dee0fe820304ed140e28a81c70a050b5619c82d505dd0dc670783708ef311ec43c477782563afa3bac1f904e51dce106822e8a57185429585fb0c691dc611f82e30ed91dbe153889e8edb17e46cf863709060b123abc2b1056a227a3aac32d017d1a4615885768cd304743344365867a0fca110c08d0d721a4411083648ea7025404b801719651d4606583ec8e9f2b0457d841f15e51d3603a813a8c733e8c266402b8af200ac31c42659ed209923a4c539074513ae22786171ca500ae6a1802b005a) (ReplayFast.packedGroup 6 0x184c31882c9003e115404e81a1018221da309c3e90f56007c30b809d05921e7c1fe862f0512178c3d682950c2525863d6879e8c27383430946e18bce338a303c1950dc115e62bc86068fbb048438140f1821a03c23c2c0e50fb91d1e2b187848bef04342fb41e783d6079a2d7c5d900950d3601f874680570d342d740078056001a4a0c12b199d0fa622985a912c232541f48e1d1281258664a896092d72da410d8ab692cb2c0410d8c1692c3114c2d48e1d1256185c0258816929f18bc4a5c4551f6d08ae5f982e117d107360e6822a92833c341c4493f8bf6150431a43ff83fa06b2196cf17065a0ffc21d492b8676033c1f848fb972223ec61a49298b8623fa490c0c51325246e2b485630759245e550815f160d1f5e62e87d71849243619f862708c123ee1308c1691c72edc0c18bd291bf31c470c8c2c868f36cc19b83471ea922ee5c8815f160122165f08c0102c22d823a9cb7502b62e32384c7090ea51a4e3498884916b137c26e85690ac63f0a459c55b0ac208aa452c74d0dd51d4e558815917011c6e38d875316b91c6e38d815102aa2bd2451c0190121059e0b3829e878f228c1e3817302f22e62451cbbf173e0614600489f818a0bda44ec8df1133300c57f813f17a5222e56d836117d1221645a896c91030cfc43cce710a8d1da614482ca8ecb033c26489928b0738bc2c145018a021da43b24877967e21be5db818f18f902c605880bd1659218e00d82ee90bf13140d0485d8f721ed40af87aa90ab2cb40c98c2c8a2f145c40347c5816a02dc613416982d22f8a35bc6b70f3d00366ae800d0f8a2d52429cac102a22d32057c01f056d02ae05780aa82af055c0a98aba90830adc165475795fa210459881790ead2106420817d02f205545824841957a057c799410f822a043c5a6431f864a0c7c6254119822a04645b8483797a62e3c0a28afe905f07fc32346c9962a2f8a103c2070add1ade3dc81510f69160e3cf85830d9216ac35b481790ee3d823efc25300451f7603a829502751ade35b8bf88faf16ac62844478fae111c5c7814316a90d1e1c5858f1b660e1c1a382ee8dff16ac5a146e18dfe1b840a18159155102be05c80ae8faf111c09e815517a5111e2238bc2897f12fc3eb8d5a8fb705140a38aea8fb32d4c0ae8ac88faf12fc09e87c582a22b2a3ddcbbb174e16ac5d945f9851209ca1d5cc4517a6052c57f4071819201c20b6c79f091e05b42fc83ab0b562eea3dbc7b71786060c5d147b995c22c0c2d58af68f6f05c40bb8b9a88c7015402884628f6b2dbc5c985ab170d1eb60b8848e84db066413686348f5731bc61585ab18fd1ea66158b6f081e30923d3c5a909ba136c4cc8f108f4b007c24947a390ee1b821d5c3ab17891b863708c028f4317b461b479f99862f6a1e3cbd102da2ed2135c26b19690d2e1c583370695015e2b0805686970e2c00d834b078d1e6e1268fae8f2f35dc23945e98bd22c223c6c55d0ad20e021c4c55d0ad20e223c5c2750f1609c23c2c56b1e991df6374827485a70cdc1694771849e09da3b6c06300be1182370c6ff169e04fc55a464782620a4a260c6e10c1a15d426086468ec735844de8ebb136e04f44dd4761840213da3abcabf02a22d223a9cad302be2fd239cca3d1466053c50b471b956605645c2470982a2055457846f580c2372a375c7090dd61bd4555816316bd1c26384815702a6056c55a470995ca05540ac8aac8deb058479a8ad68dd72b3c79a8b588d27147c28e896a85fb1a4c17e45e982a2055455241a98352070a2b9c5730bd21c6c72646e591460edc45246e1936226cc4d746c5805200b40138aae85fb1b145a2811116ad096e16e80990ec6096a02cc2fd00b11b7e01c86de8d27045434941e783ce07bc60546df807600dc58941f3808607cc03546c997b62cb40ba8ba687572f6c0b68ba683570eac0d5460d8c1a23fa362c117022a04345ce44f7807e13da17ec2fd02f605dc58740ad83f207fc13840ab815a2c7c0558acc8d6f2cec0ba8bb28d2704640878b468c1b1474306468d82f605dc58240ad816602b4551467d830a30b233cc24f04a21ba438682da8c0f358c2f68df88bf32f2c5fc816d1765145e28f8517106d02be05780b5154117de06a80fe8b072eec0ba8b428a5705f40ba8b4a83c715742b4838483bf14ac0f181ed03be30720f1c52b1832078c611452b83c207bc0f58c1a86bf07cc0e9427f8cf209fa17ec18702e20bf202cc35f00b20bf21afcb1b172a063c5e0435b8a560d7c57f835b15dd0d7e1ae835f18b114ae6288af706c231ba280c76507260e3c59b4025804a2b82272c5470666335c73844bb85120b12223cc0302922d8a20dc78707ca0f9c34682e3048a0b2213ec12d019e09f2110c1991ed5000601f8000840f06a40de41c580f6020411741af81a216f419e83ec83033a24228868e82df38c472c40e9825e117202cc16f0301007e72b84e500b20ac400f84851179007e0d7805905620ad40e284bb09ca140400f83f71cae03a410386b7117a03bc2468db30f920bc42fc864d0aba106c5bd860706ce0b7c3be892b1c8a3d12103c5f9091a19342ae8db3083603bc2fb86c50d96081c242860708261df421e8dd51e0e1352103c811088e247a074c059056212ec27285010bee03bc00f85831189007e2fc8db500b20ac400f88170a02))))) (q (q (q (ReplayFast.packedGroup 6 0xdf442d435186a20e22037c28d00dd0e863a18632872b0f8c1ee806a8713300c63b84af18f90df625b8bff09662fe21a8c351180a12d463c404d8a8601321a8c4a909562ffa13dc19907fa09ea1a6c55f0aca17121a0c69f1f050cb671780951e0e01e41d642ff97222c040a88c04828b2f54580814517210b862f48b22859f0b3c5b08ad9028a2f02167c2cf16a204fc55b42cf82a204f4563428b818a0b3a141c5a11ef105de0bb8b4a84db0cfc19d85c6834b31641708c648003007c00085df0ba209b430b83c9034a3e32136c2b7051200042ef85d10c2e3e34752826b84ee3e3c31a4243807e01141d440018002115422982bd04d6090c6448ef7082d090e3918416847b08f4121806a84d708ec34b84f704cb0104302422389021b4a08ac57f08fa0ed4393406f851601aa000c01f000204542498f7d00de18ac31884550c2e0ff44798fb7059225fc06082cc822b1154000806f1aca162408a8d4b0b8e185c1fe8dab1b5e088c31782c8844723cc7db8058822b01bc315861707fa0d24479847280df185c000801f08a6088c249806f04ca09ac49a843d192a0452135c01f1279099611184530c2e0004057806f1eaa066414486350a5e145400f8493054a0994135861703320a2431a851504b2012c30e84191bfe11ec3d48c59171e30cc396872503d6045c14186f9190e1a7435588c91a3a1bf424c835084cb007c4a6861703320a2431a8515003e124c132426b923a17cc4a44265924a254c64a83411261088e0008617003e0adc0cc82890c6a088c2c483e30b8a159430b86350a7211547db82c9065a14da111c45507921d0a037c5fb0b0a01bc54c893e83d300647c841cb9baa2bfa000c001013504564938919126e12643d0406f80de17ec6a4826b0d99013629c8ef10e850006000804d0b520ae415e8c13022a136c26e85a9148a3e0c546860d09622a6a08ac5a918260cec2eb85dd08ca04940e584090e8d02ae4298ba2809b0454055804d000216a400f81cb192a192c2d3834f044639ea08ac0ab00020af415a8ded022a02ac00f8eb50b5200040e5864b03d207be6bb8222822b045440b41b78a1e0b6208acef9088d02ae0db8d4f000206dc0268115057209941a28c891dee01ec11d85a704460e9c2c6842b0c0602ac22a85ac83d3000415e841683971e640d88464836f04540008dcd1f19045600082bd0c0a04946cc8f8c817315d436d837c809b013400085a906763a1c15e8c950b523884743834506f218141d0871c809b384c2d48001067632247434001800202e42d4804d1e220cec1c48e1f09b61374270801f056a070c54e8d310a2d02e61c480010bae0134788833b039628e426d84dd0ba211d4152843d1f1a02e454e8115098206dc5224115942a05e454d40b98b523c4419d8e1f1e1a158c2b4841914aa0d3471c83b106ae24ac5348a9d148a280454281150171072e13689ea809b16a40008f0d0ba2157426e88811d160cfc68a8e8d00d6175c2ef801f009a3a943bd81a5056d01362d480011e1a17442ae84dd03962202000c1ef000204bc78582ff0c2e18ac02683fd1c76383447985110a3602ac00c81e91f6e0224766822910aa1f944b283738322064c58c42ff800207bc09781cb1e1500960128b6e859b0b340c1818716310b3658e818d173509ee33c88da83df00040f78f0b02620b22051c0a300b1088633d8f3a83df0004315894b0002185c31581ef044208ae7178058844301d405541ef8c0a185c000862b128212fc03d80aa83d338ec1108cb48397007c7c640ab9c1a04ec14a8e3a80030e24055833b000211940988ed3059102ae05587ad00023ad46c28960815702ac00088b91d6a25fc35b40ed828a123a055c00111be1eec75a897f02f21e7a000c455000236ac0768001009a237c22a8855015606246cc848e836f0aec31a40ed8f76000402688df01da04660c78b2c81db063c055c6ff1675013622a87028003115430b8453071210641f4842d02321e9413685a90f3e387c1ab8373000202ac5f281b716c6301c5ed8c0517e62fa459381ed072a0134076822a80031e7c00081db0b5224841c681b715b62d8c5ed8bf317d208ac05a80ed0395013601e8663009a19ac35282cc83bf07a40f781df04f630220e5c03d039504661c483e90c2e04644a78d9f092504662d48453071210a470f83e9085a185c136841906ae0dcc309811905fe02e418fc17f18590bfe0bf8c8081730c7c05c4119929e046205cc1ed017200f436286610cc61aac33582cd05fd184e0bf8c6685ff2bbc0a88b7e859b0b3470b82fe88530fa422a8d9912c10fa61c486170b521edc21483e90f3d10a63db8617071216a44bb83e98f4a18141bc8921074201ec3568219052e10ec2e98f4284db09b46f643898b5210a41c48f111a2a026416e878d0d122a5c68c8e051d4a027440b43898852026416e85a906760fa430987ad07123b8a309c5a9152e29147c1869f09562a6a214c613085225b419f8ed092db25b430989851d6a36124c2c4290c263c2c095844692fb372c302496d8852184c785812b102d1eb6063897e8b0722e440b4261982e09845c844298c263ad44b6897f0b0610a42128e0508d9160e3d6858312d925de46f81790f7525b63d686131d6a25fc3dc87ab02b21e7a3d6c6130b5232544ca46138f5a184c315894a8f5b) (q (ReplayFast.packedGroup 6 0x4a46dd88730e0d04761fc85d70ba2134c31b84b9023a15742e889a8897317442eb86370c6617747cf88a50861047626983f90ba2175c31b863309ba137c7648e7510521cc415d86cd14ed046e08e811b14610fe62b485dd08d6007c44d84b9098a0da42b1844f098622d42ae87630da608cc26c88a90b7e0fe409e8f109153115c22c863111521a1c60948a98ac6177c26d855d09ba38942a5877b056d13662b484e109be04e436b44b98972007c2b484c70ba2175c31b86330bba11cc26c8f9f09d622966d4871289b3158c04c82dd113615a42ae83850ba2175c31b86330ad6137426f84e71d920e9c4148c69057e29e439882bb045a1b344e288468973134c2eb84db0aba13742e886330c6e34d41e582031b7635641f3806d89b212e403688290ba2175c31b82e300921f0a450cea506d5226e2ee83991c8a281a3d0c48b1f0102462b1855d0b8a345404846298c523a7c50b814713d1052e4f887a1137a052c50b48858bae17447528f310c6d21ce008887291032c1c0ae8aa090fb29c469888068f1b158c2ae878d0b81054602a80530b9504f65228a01027a05445158ef913a521ce02880f490db158c2ae85c105921e3674c85c485073a1414147718a12151a260cdcf059911be2d98fd2860b091c2b385610d0e13042df8335194d08561828771042905ee04c82dd1c8a3c843c6417188de05ec0b88b1c8fe71fcc22347f5819a0922369ca35137a28cc0ae89e887d327347e7416382c60fa21b7c6d305560ab43fa42e186f20dbc7ae415585c2055448b485b80ce01a4149485599461932322c5cf0bb2191432641438aea1c9a09fc143179a04fc5fd48538b8e389c2e2483b9356205a384ceb512fd15362ce854c8cc319843848b5b02be2b4241ac4dd069e37120acc0cd0175050e0a18ac302b22ef20a1c143029a2b52419c0c71f2d180e3018434905720cc636432986520c8462e44ad895a30ba354c029005a2dfa32dc65b135637b407d80670fc9058e7d881618d5220ec0b181611575053e41a882b029e05845aa483b95d6057c5bb483597922ddc0a48c4484bf3e0c537825e82d305a40abc15715b605745b148338b5631ea415cb8f17a6051c6224819889e35b23fcc0011ad91fde2b08d528647167c3f685c4827f04fc57c431d863a0c8c62547d98fb2051c0a58ab88fe703ec07c805f1d9d05560ac8155153d0dc606583708fcb0ff421984350c321c023c0c433086a186418845378ad214da3a9c38b1e4e38bc66447478b9e174c21a4521971a148463a44278856109a195c0c50f010c963a3832b18d60c94626452b8a56142c1074747864e1f921dac7530e8e0ed23c0c39f0f011f96190832918a50cae191832b189d1ee622a845300d51eb615387fa8f4327c4519479f915223fa080c0fb01f237b40804781865e0fc23b7c86d10fa0edc43942079c7a07f42c682068dfb21a4155883a8d9b1bf4366475391421d1e15382ab10411c164cb88368e073814216876d09a51bfe2cf8e2f1ace0cb237ec2ab055a1fda375c3df0b120e1a36dcee50c75192e049864a8da7229c153882a8d9b22b415388328d93169411740b7816e3c922b9c9ab1c0a192a28fc51f0ae51ab64d58e45102d02a624280a88c973e6432581688d5722e400646a995fe31140ae8b8e8a1b3b241d443078b460c1c29a850c8d4b1a54319469d8bde179c49d468b80d61a1c17646898bb618da33cc1b1059119ae6b186430b02201a331c079070119863848bec8c9705743c046299d3e28ca309c62905910da652089fb02a2273a10fc21f06d22b640a98ab68c1b032400445f38422094c0d645e98abe15942df457f808e11b20f3c5d30bb218d20f2ce850e0903a619d80e883bf079c0ef8c0f03ca308a076c7b501da1ee229ec2a3056d14de2af856506923caa295c3330d1607da0efc1ed03bd078e04c82dd03c5145e2ef8ca504f110fe21f85168a37019c02f83f08a2f256c2228966888733fc2f241ab8a2e06ac221451783562ffa260c53d0a7601aa25bc171180912d61d38eff0751110e60284ad17f110fe221843f12bd11be5e18187164d0f1e2958b0a82470d44091801f056723fc0adc2b311cd048e1a88123078e1a140ad8139026e100c12b8023069e094c22f846b191a145c2ec846f0e6226aa237c6eb149610020adc15b01b20f1c1a88257069e11ac25b851682b7048c1e38139026e100c011825308be32343758a4b0d9205840ad8f36878f048c3428c7d02460f1c12681370d520a6a1e3c9ab0a3622140b08752824712d409182a99e8a095a091c4b506a2048c2378c4282470d4425a82a908de0f1c73a81230e1609d2237c46f069212aa25ac3510a6e24a425a8257069e11ac2f084050d7a39d4260813b00f61b2225ac53706a2130425a8c4317c2056457345378a6e095c1a7846b080a26ac452453786a20aa44d58935188630fc2058b748a37310c5f089ab02aa2dd228bc8ff0566128c4c144b389660aac15687f8898325341568818897f18ec31b85fb192d12de2ec865f0e620a4407b44b58e9a039406c86bd125112ce41a82a7115d12ae4ae8969090a2632154c89b129a0aa440c44a9881e2e2a24cc76f103910b60658e04885317bc2f685f1115510261068c6085b70cd419782da87d326ac37543dd8b7a0b2a1dac2ad0fe50e262b0822c86fb) (ReplayFast.packedGroup 6 0x3a2104c2af097507be11a82c883c71bb44d341dd88be18120e0c60b038104f673a813c83ab0f1c79940f98e46000c06181ee814722e407d80f91356017c00b84051922028a0e0c5951f1106a603d8e2c82f71a74320414b8296087a0bcc561111d05de1a78f4882b303a4167414b82fe064c0a5415182e238bc16784a511c9052e4408b20828305dc5b0413d81d2003208ec7ed023904a6001846711e5047e2ea868881d336fc074411d906a1432074c059020e261c08440e1879a1d4a04cc8190ff1024624a8d8280e311143bf406f84860882036c6a3083501260708504800f1224003403d83520c3201bc5d30411000e2b485dd08d6000c0288037009e217c01e4037800600dc024403d80063e7c0368151008a010c02084dd007901260368151008a010c02085d70bba136c26e83fb08c620a43e987cb0f9a1f3c28c8a6b1df500de036800302a2011402180410bae177426e83fb006e130c01ec829142100de00185dd0bae0fec028805500da11842694003807a00dc0018159013201240388037000601b4037837b02820242037c5630aba01ba04cc03d057a00f415c804900e2000c03680919d36026447f404980e200f4001806d0ac615a41e58a7306660e9c2eb85dd086205ea01ec037007a049c0244071806e000c03685d70bba10e44f58331117210ea024c14b006d00f60248037000601b42b1855d0b8200f45228f3d15362a7454a84af0d3d012603684dd09b621b42a34037806e15742e8864f01d20af4024403780e200dc02480e9194a0af40484071806e03a40018070806f012407484db09c23c0c1bd82bd023a158c2ae85bf006d047602480e9000601b43738a7281d3000c074806d0ac615742e08a9b153a127434f40e98092000c036811d0a2225ea024c13d0091026654d8a45095e2a52038c3cb01d101be2df803c8093000c024837b0fd501262b1855d0b8a00f6036834115362a342588a44806f2a74036809905ba177c26d84dd14e209e403888b08007129c02484c7098604a41e580d100de00dc1f28cc70d0e329401e8e9b023e000a0a0c1c1012100de024814100dd000e1e5806d013200b426e80031d3a155479f8037105207744d1844b14b101be0948049079601bc2b18e5d098e3ca43f5412980da012409481410aba158c2e083e50b9601940a5c5690bba382423941418916130c2b185690bba22e474e84730aaa3c6c70483b11f4504a602484c700da158c2ef855d00de0f942e0878d0b961dec165848d0ad2177415b84d908e501be261806e809301240a08129009213143f54129809204a40a0cea5140d04a6024855d0252158c03685df09b613840a08f031daa09e42df825f009204a40a084db09c23c0c2ef827900da20ba0a0c049025213142b1855d1c4a0b2c03684dd09b6151c2708e770c52122c1bb806d0bae158c2ee84df1b7e3814381891b00c606da094c04900da175c2ee84dd09be04a409588b91c5e0a0448d806305b21db2094c56b0bbe04a46528f291df20ae413b84910a7904a602484c50592012408e8f110ac6157471285d700da17742b584dd09c2137c717891b045e075409483771b0a018c0db876c825315ac2ef82a310cd01be036809905ba375c0378f82823b01b42b184db0aba13742e2854680df01b426d84dd12de04a2024c4d3009239f450340498296134c0a0806f0a2e329415f804904ba2222037c56300da136c2ae84dd0b8a04742a3806e8297134c3d08a0682830aec15e811c825301b426d84dd13210476036856309b6157426e85c50a8e3ee208dc4c9130103a60f184928123026426d8a77153a274c10b8a5080e329dc500826314a101be03780708003113c000407181320b7426d887c806f00dc112898e80df026416e855d09c207ec447403d823622dc51d4037807a00dc4ee406d823a01b4037812f1b5601b4037812f023a283c03885630aba1714037806d023a15ac2ef84dd0a2225fc3d380c11bbe0a6c433407180da01bc08e800101d2158c037855d057a1714037806d023a175c26d84dd0ba2144415d89990c6901be036806f012201c4752814a80e301c4048837b028204a477c80910ed105060a08738825301b46f6806e812301b4037812b00e20cec08e800108b901be03786d300e23c84314406f8252007c04883690ec601c42b184dd09be01b408e80011f820cec2eb85690bbe174412b83b1007e031426c82b700de09aa048c37b00e302442eb85d100e218d41448178812301b408e85d70bba137426f80910002114c369862906ee10ec1888e2f12350246036811d04dd01c603885d70bba177c2e8888506d501c6036811d00e21b4c1b48001116a095a038c06d067e04742eb85dd0ba209bc00083fb08aa18a40388075012109be45a817b84ae2a6a0bccded00db36dc03682891d1d01b62eb85d10c6e01b40bc8063009e033c3898d7882f304742eb85d11f2e18da036c5690bba11ac00f84db0bae174431984dd0c6e05e469a8dbb04060f2c08e84931aca2874036417982f2047404c82dd0ad215741c287a482f3281c08e85d70bba137426f837b06ee10d40bc8ec91af105e62ee85d706ee10d474a809905ba158c2b4826f074e20a4701897512f2278c0bc89d682530fa40bd8d18823b175c2ee85df0ba20fe4450811d07f2175c26d84dd0ba218cc31b8d350406))) (q (ReplayFast.packedGroup 6 0xb47d984c50f5100b673e8b6f021a027c61380f3094e0e440168e2f15c21f140af8c2b098a30b41b18c28805b027c6138e7d16de04341c880f3064200b401c84a701620f1479286c30d82076c33986a701e20b9412c81b309c630321c8c38d18d22cb41c98c2c831f30ac0af87c715c103ce1ab835d01e5027e2638c2d18560e4404f8b6e81e73e04570409f831e06145968bc51cd631a404f80f28723063c0af839116590fae18f8bda87bf22e45d343919c5e2b821b8c8b916dd0d8e20e86d885ab0e4458b419b833e067403540c98b7a1352026c44f0c2e03246a685d31f3a18ec02685c707ca0f9c171404d809a113c064863b03fe185c6a685d31f3a0a44080870707ed0136227804c8193113c2978543019213ac6fe870105aa037c0cd43418852192216ac44f06c6150c2a2852f0c46133c379863c8337127c0804157894a209a064c44f07d501361b886a28037122c2c483df0192066c20984d5018e006c0ce804c8193104c00d853907be162422784590692066c24582d5009a39b4238834101921e140ab4413803614e424585268037006c3518d0707be17a424586eb00a2014c02a860c8037341c1ef85e909161bac26a845908ae006c029860c8037341c1ef848b09aa115c2f486eb0b120e04064869503f23bf4177801b1b0d0fde31d82bf09a90e8e694846c86d70dac670439b809218121bac101099d0dc60208d7086db0ac47bd433b88121c5464c83f8861b040426642ff8cba126c69342f7803e258c24e8197180a092c21f8c7885c337c46c942d98e0e1a1c2e2425784ae255a0dac1b50a3d0b2e0cc861705121cc431a84550e8509be1ba836d0675098e22684510d0d08262f38d04824b0494740846108460cfc2f441ef896e2f520d7ce7b0752168c7e041a98f123c046ca417b8bd211ca0acc1f51e3d02ae0808129091619943db8ea50e0602aa0abc5c71d8a0b2a0a8c2f70f6d05061a086b6825304040a8845908ae04a4425810102a2115c22c8129028217bc227843d08ea190439586cb109a0fdc209820901de20e20a0c141013504a634b8741058e184c164862f02510546080863f108a116422b8697058e0b2414482b68283040422c845709861a1c2e48631059104f633d8e61004504ce2c283a30a52356429d86b08203123405140b9997a15646de40a38916134c05c8133027a05041f38101094a25cc498839b0146229c0778151014613641318deb0d1a3cda080c4d301720404099813d122a05041f383fd02ae028c0ac84730a6e0b3a0accef309b2087c15b840910b1055e1358d97035e0b220a0cfa307fa145c0bd87b6827b134c09980b90202245409e8f8b19120f541e881ef1bd60b240bf873317b904f6269813319123bcc09e80a305fd04f61eb82ff117218143db80d9035104ce24584d3017204cc26b8d75027a028c0ac845f028104f61cd88ce826702e409984a311ed04ce269813301460c32099c4d3027a3bcc26e410189a604cc30b87930202122c275832f0f0e37f40ab850c8267134c03684d30172122c13781331f46041c07d81419aea050447680ef112504ce269848b04de0f441eb82e30c76197c648845f13560b84099868f108109be39882890bb6176431d833d04de0894758837105b20fb21b8c34f1922117c25d42f785ee1812112cbdf044902e61b884d301720f7c1f283fd09be134c05c83d509b2105a26fc17b0fc90e6e135839a84c70b241cd85b50b76098a1cdc2af05890dc626980b907be0f5409e845f09b21812131c469097215ca0bdc8b90a3102e624580b882af37f41fe8e4f0aaa324205cc4df09a60ff405c81570cb605ec28c415782ae05ee7d1851682af06641fe870b08e6236c2af856d0aca0e6c1b886ab086502e627084df07fa134c23a8c911de605ec32d815701360ff464883b30b2e02e411a82c91bd607be219839f0c0905ee1fe8c9107661414131809b0aea165c0bd872d0dde07bc2d8455581be36646f48d8a8a7b185c0cc863704ce106a28cc00d08e6032c754451789b2366430244e189be134c2758dfd065e22e4270850d9f461d446cc800c89c3134c27084de8a0b098c10b8711059206c470444e189d60cbc6fe83fd07ae393c64882e31b16366226fc48b09a6135c269813d1de6117c26e80a3015513761eb845f0c0a06a406c80aa89b7227c30244d9818a372a09ec13d0f6d135e16c83ed00ce041c4be87b681570bfc0c880aa89770f5c25d81330ef60d9225dce0901b206a465b867885c318ec13789ab02661a3c164400380060b82237c00308dd0dc60018370840f000c10344b980063d72213c003084d12c60018fd8895f000c26b4491800623ca231c0031e9d114e0018e3282df000c0b7439780060e5a145c0030515112e00185ae86b3000c1ac404b8006012a222c0030e39106e0018e3a87f7000c39f43f9800633f21f4c0031dd90f2e0018656878f000c5b943b18006337217cc00305f10dee0018e0e86ef000c70642278006089a1b5c0031c610da60018e3686a7000c71a4341800637d203fc00300fd0cee001856e8663000c2f1430d82b23bcc17f42d980be0314083860484df18ec15787111dca0b2a135c285050e1c1a131c285050e0d9212fc5610ace16fa12ec20f0d6d095e156881e844b006c01083530a9108861a78f3a842f0abc27940e99c8a) (q (ReplayFast.packedGroup 6 0xce4246819d057a0ce407d85771baa058219cc33904e50e4e1c98ba903062f1a1c9c18b03222e5a19cc0cd047606741c9866d06720af41da8c8d19fe3b842ed85e1086e11c636682e189460b821c9c23b057a033415f8273076a39cc6468cff158a3b842ea85db0bc209547d8839308e210d436684a304c330d46cb8261112111c6066841f04c909ce15e802c803b1e2c07a801d1e0609ca22ec81d055a255222ac617000218da222c33f03ed06260f481c31b660ada059cc0501662c02016c02d175606446234173898e36aa016c02d17c6311c0b98bc91bd60b12016c02d188e11545998189088911565bb8e2f0fb611167708bc88047008c7a5427384a209ca21fc2851f5209ca21cc1fd09e234cc0f844298c2a186423044218eba117220fc4c512fd026604c8bf0883b04e400444138272004a1fdc58d02b905d65608aa702ea2b6a1fbc40500250d16263810082bb0d141cb4153988e2e440a3815302ba2f5460287c716010fc662383ef97220574580439188fe347a048c61d012101b6026836300da0e421f5cfd708f2366a17fc2ff0e5d0f8609c81a887bf127466c43918156135202dc05b0b3a0e4403082d880b716741f2805a812310e404843c9848201b42e343c58fee09f447e43bb869a11aa1dcc3fd19aa11cc261834c874308cc4294105820a3aac2028c90831f090438a85c70a0622ca070c75501c10026004818e8233002408c437580120dd20cdc009033503ce00480f2861b002418642cb80120b2a09ec009027904ce004813284d7002413542638012098a112c0090449028e00480a285b3002416c40ab801202aa080c009020104a60048128860b0024182427d801209f21cac0090f710e4e00486a487230024345427b801209ea1bdc0090741048e004812286e300241ca423d801208f21b5c0090ef90606004818086cb00241b2406d801201b21b1c0090d4500de004803686bb00241dc433d8012187a19cc00909050c9e0048744863f00243a142e780121d02172c0090b910b8e00482e685ab002439e426580121c3a121c00907c108ce00487068367002437441a980121b5a0c6c0090d6501ae0048d5080ab0024357405380121a82028c0090d31013e0048696808b002434a404380121a1a020c0090d0900fe004867080470024337401580121522009c00900450046004806a801f0b8c004c04f008a003c00480110486004c0d981a9007e09942638045008210cc3d9801500aa21cc17587c3090a148201fc053002701140088339007e3bd402080090866128c1e587668023011402080090866004c028804f00aa00440d083f1008606340d587ca831b128424b87c08087013c02a801300220fc402881a1008a01040048433063e065c3e580430f810046119801080870024022803f00822cf416a841f031a2cd2008c04300aa004c027801107da01140208009086600fc3d987bf0fa20b541db818d167100460228041001210cc008800f1cd2122c09d8043097a1e0c1198def0fa908ce021805380120b92021c04500820024219823280130024028805508ca0f2422e40098086122c02a8051001e0d24027801500a60c9c4cd82ef0b1a00241c34327807e0104264860480870994028804f034213242628043001e024c00a805505d60d6a0f0c8bb18f9010e020803f0c0a01440278045007e068426483a90a021eba009c0130366078400d8043090e12243d84013836600fc009826500820c9c263886e864f06cc0f0804d04ca011401f8327098a357c2808c7d09461efa193c045036600fc6af8045008210cc01f85010f7e08cc17241e1864e09940f081b3008a00fc6af82330ebe1d9c1728eb90a010c9e0d982650086011401f804100aa10cc6af8ed3099214043de848710ed0c860258274863f01140208bef17422ff41dd8d3e84cb00fc132404380860c7c1b689130562007c028804f00a60a4c24681a105890c7e01f804308121daa021c75b00a2013c02181a1007e0044007813b00820162021c03f0482010c2d0822d0ada1584008800f02761e74246885485cb011402082e198f21894633427f87de19520f0c043007e3dda0decf870c120b820d9c051009e00fc02081a10c09063e07287df027504660cc86e9066104461a78cf50b3e11146ac40b786ba02da042c37b0109043606080ba81ff000429e40f38b0e0fea078c36b085e199206bc20d09610356157824d0bf1004e06a8b3300262c9c0a988731619004e0098b2f00860afc114875881ab004c59782bb164e01046d04013802621cc58680411632035c02185f702222cac0f0827e8027004c029825901e2096406a40f1837a2ca206bc0411632011459b84211681035602880111d05009618f8bdb004a2e9c0c88c2c804b048401281a11dc22f140608187165900b606b8e28804b00b45d3802506e102c619e81f6804b00946158149178a0fac0168ee1174d00960128c29098a0faa012c02d174e010421e8101185a00947178b2d016206245e240b19f023c3c2734025805a2e9c020843d020202c4770802481630f7c016c02d07d5027e5ef81af1d7900b6016867d178900b60168e7d16dd00b60c7802d184a027c25384c5185a30a408c8c2d1cfa2dbc6138e2f1cd631a4570838d0f8a02c41ab82d1044102c6193841d01aa04341e286c30cea03fa016c2dd1cfa) (ReplayFast.packedGroup 6 0x132a05ec489090e234a056c01f098a04a4261845708b2013407480bd1aea08f43c8834f0ec2030c77b818d015903a602684c50986171c76282c8817b1164261801b017a13140948457009a03a410f82cf08ce0b943158627063e12441bb81e910d20894009823f0b42071205ec04b1c12112c313817a816b02f405a8af6839702ac268417582ea087401241b582aa3e4c469417d89aa058e1a882b282ab0d5c6428041032a05540208195102e01040ca889d190a26aa0aace450fe5025e1588041032e0654642801f0566133c0ca83571bda021c3038155012e3aac2688757193201ec46b4097832a337c64a8d77012e2bf20aac19509a22bf4062809782fa0552043ce45012e33543b6404186ae321404382b1008239140b14087810e007c64281cb090a36cc0ec843d127620543048937112e06d449c41d986ae36cc64280870f920bc40ec899703ba0d840af8b7e83bb021c242847f11ce07640ce819f003a0d5c6ea81cb1b92132c0ee834f192623bc202855b04a907761f6832f1b3210cc3a7893283b3021c2428db30f9211fc473835703b213520e5c01f010e0d5c6d9858706da07743e482f11116021c1b685871ede174c242847f11ce044400e81cb1b9211ac26c856d1a5621120e5c587010e121423f8f6f11ce36cc00f836d06ae07742e981110f920bc426583571116007475983ba810f072c6018215010e32143824215980632147d881cb010e08541588160842b300c00e81cb010e0854117864d0ab6157c235840504ab04ec0e28844845f00742e98db118d211ac2b68565045e211210acdb306ae2f7c17881e90dce08542e9846b04ca0d3c06f823598d221da10ac3571ede3b8c1ad41cb86ae072c60141dd9e0e3ca404b8f710b8e018c030854c83b33c1c748888a81ab325c7ab85c681930c7462a831918c5029615b823480ff02942cf807e815b079c2394089876614bc2e3406d8c6201b203bc00f055e1da2007c01f001e01dc04482b702450226123801d015a02241c18241014a0774173407780ee0226064801d048e091400780890f4901de00780ad003a091c1c1824101aa003c03b821703b10356052863b0cca181203bc00f015a007412382450112032412080d500ee3b5c36d40d5803e1ddc31d865f0a72150c21c804705de03545ef40778b12091c1a48077070a11bc2be828083b30d2412085bd0a72150c237807710c6085201fc03f07c102161f4808483873d141d141338e9204ca0a9c4c30689048e161801d0589001e155800681930074056824701921994120815081cb11ec23e88d281930074007863b0b7a0df41238245011209044274089808a0404064863a801f091c00785430246097c2f4829105720224739829b053e17542ed85e101ca0dec6b5841281130a2415c808882470a4415c80ad048a007c00e8233067a0dc4057c493024502b61228247003e0b2c30b8395015a0ae4007829106f61754057832f07ea00b41da8deb053902be30b8247048a0e54056829106f61754120800f0a860ae4165804d003e007412f829b10c20ed462040ad848a091c1ca86171ae60b2c120801d0c763b9c2d985b9015a0b1431d81d9023e0ebc0578297097206b401f40af815e0b12056c01f003a0b1412382cb05ce0ada044c01f0469007615e802d0112095415f80cd003a02ec15e84f3011200b42598257093a0fba054c859055620e2044c0cd003a02ec4bf8089057a00b415f801f015a0acc05482411a2e054c41c8747092a0a9c40140a984e6007c00e82bf057a033405d80ad056632f473981c312fe1b9c054849d04c109ce15f82bd019a007405d80ad005a09263d68886815b02b4124425589361fea124ccbd0f1508ee770823a81530af465e801f1e11022600e80cd09f1007600e808906c61fd4044801f033a02a407d82bd019a0afc100863b083e092411a408981520af412a82bd0112067405480fb019a092612b81608113092404442559a1208d2124c4bd06de0af413984c5098e092414c831504aa127c21a801d01520afc19c802c862b007415e8e7306be03342f28331053a0a6c77085670ada097c3a3850f075a1e6418a436f857a033400e85e51ce6092426284c7033a02a407d82bf0b9e176c14d8ac50ac2159c2b6864f075a00b41b784a504c10a6626282bd0702176c14e82991dc210ca1c0c2bd04e61314218829886731b342518d9710ad0a666e782bd098a02a425e8471005909ce2f0827284930af412485e1011209ce233829c849308040cd80cd003a09cc298824884e70334100819d0cda131400e82bd04e6373c7708ccd053a2112139c2bd005a13140668201033a19b4219861b003a092405482bd04e634241da42738402066c29d82bd1ce612f42d6833105aa00fc14c846e84af1f1c0b3423b853a095424f4235876a00b2054c01d033a0af415f80a91c1213cc42240a98c02022600e884480f317842ed86030111007615e802d033a013c19c823b057e0af400e8257086e08d478a807904e60ab449e8925011a02a203cc3db0b1a0ba41c0838b00f23b02139c8210fce37bc40a4257867208ec15f82bd033a007421b8f150482013c11a84c504e611742418257092e145428e871f093620547b684a51035126e15688ce892f165c23a86e1119d120e29f863a886f0ce411d819d057a0afc65e801c8673)))) (q (q (ReplayFast.packedGroup 6 0x741ef403d803e208c416881f056232f440382df11fe127401e80b9004203aa01ec89101de33ec16a80951356087c1798b7c806b24ec23b892280630744114401b8b4e0212002c005120a006c47c8031121200f4478849d1226223432d85fd11d100c64638077006a23e4002890511d211e46ff872d0e4a1cbc35f8c870cba00c442880d711b100c601e88f1093a347417d8030807b0134484803d09021254308806d0da2241a036c8c7009a24240368077855a201a036c005120a00f40268909001e120424a8611005a0abc403888d08b617c42cc85cd12060224693404d803e241c01e84a70832024201ec8f9006b001400d8904800b00d400288c6806b00f44634005806a23e4446849d000a242400f82b1120e3e5446c807111d1001624e81970b2e15d42f882ab09021ad400287270c1e23c41de8030806b223402687350cb201b401a890880db1a4446c8065891a0552026c04d097a2422026c88d006a3f14396872f11e21ae434183fd1e1e23a446c80bd100e02341b380651af6238201ec71110a100c64818f8b11c1006e00d890700622424428836303b201b41e4401b803624242468f7b012e236434888c68037179c026801b11b20d0c3928c87118e214400787170b421c4401288e1100e1bfc01e8964809b006c46c863f094a128c47088f119ea00bc1ea8f8b1912013447485ad00f60c2448185ef00120d0c213872d061a1be40c78e6a8037006c2518f0f11e1006e00d89070bce3d447178cf511c21c5c39a8659100e0ab43354065854e33c200ac00f04da01dc12680150fee0a842e3834d03323a9413a81311d8a3c2c21384230ef6004438880a701a628fc722405183fa0042024cc99018a0fe403f40158e220144126804919f2019413a80af09b60a84715856d002902be00e83c519a1019605780651c120b52057c0af024e08cc6d540af8e2202bc6d78051073502be0cc8d1700a203ec1ec83d507a6032c0088127015d032e12680ca81a30a1c14280108197144421f4051824a04b402880f7019e0f9c06580c501a20f8c72f824d054236641598493005a10040ba80e5104903de1268051054203dc142843f1cfa13ca07bc12d049a01441508d9901f60044197843280a304b412681990ada084c1088051028e034407b8305002206fc16d82790026036439441498202337a0a3c12d028e08cc6d582c6828f04b403082c1034209ac091412d850e048a095c07b043210ca057c3cf07aa02ba092c125051a13cc0938076824b0a2409280fb063e18ea092c0cf00ed03ee12680fb0d7a093407d8275026209e40fd832681f704ac07d8327049a355421f40fb9aaa01da07bc1ff0ee903b6201830e808304b402040db85f2089408c40bf9e1e0d3c245858d1cd20e643f480bf079a0e1c201807501ce0ba41a982e305ae082c52540a98b52146a049c01d004901ae0a681491575015e2ad8388808301043e382bb01ee007c02b80db015200b2020c0411c5e007403582290082031c07682bb02ce1bf4092406b8082031c049805700d6228c14985351ced03de02b8292812703b402080fb00ae0aec419801d01260aec0638167005a3a3c29287b5028e123a049c0c702e6090c049801701ee053a07dc0411066007407d8d071ba903ee020883306c615ea076c04102b220ca020c0ed01820aec020802d076a08ec16640ed824a010415d80ec80af015c28880fb02b30aec02085771ba9015e15d802d1f62144415d87c700ae077425e80a881f70a3c72582bb005a03b61da823b08860b32020c2bb003a007c42d82931c9614440fa82030aee03ec0168159008203b416a8498808332f40b983ed0ca6194402085cf1d5905667bd817305c901061da801d032a12642a380ed0fb205cc0208692824b0aec01640db824a015e00e8057041a056414981d301b608a20acc06102b1015e5ef81e9003a08547cb86e70a2236ac0608e4b02c608a40f2801f03ae336c30a86c9095e0ddc2fd862d05de027402b84930f56026a10acfb1005a07761da848d02c10756634807b1ebe324a0e9c01d0526007c06081d3024a3c7c10680a483a70a4c00f80db0149058e00e829311663a1406d80c1002204940f48c69060e075a092c293003e33fc05240f383a6336c3b940db803a39cc0e981d7041a33fc3648c6901820c1c00840ab9b2e237c488407d986212b461a40439cfa3ba200ccccb1bba036c14e400f801e0064122807d0256112c021833d067e17a4235407d80fa006400e881680fb3be400c82411a022112007c019001e00742678162803300641208ef7003a105a00cc01d02e202ac120824701421c8c00c801700fa167c07983c7092502ae00e810104c602ac261800f0482049477c8eab1dee3a940a58cf5091a21a41578d7503aa21c443f412582e21edc092872283b3003c16441b5818607ca0c4c011050a085a0bdc1dd02aa06d40128c85132e234c0b0817b05623d8c0b0815511a632140ec840f157605345aa818916d6086c40841d996fe057c57741b59e520074642883b113905ee0bd899702aa12f40da84c903b207741c5889483bb3754760858f0cc507666d983471dd63c5a0dac1b5099607140ec812982523d920eccdb31f263d5a0e2cc771716057c0a48afb0f8e2f3a0bdc1b5003e22443cf8709080e3f22094c40b1f4d03a679782eb066a) (q (ReplayFast.packedGroup 6 0x67c0ce81530136171c19981f70f021fdc78f8e6b0f21013e00683fd19aa11cc0a985650abe0054080801d0b8a026a003c2e7002a0dd40038137002a127c0384007826e12f400a80a31c5201340cf819d0866001c0c482af06060d746684007809a005425e80a3033a10cc0068153003a015c199819f03ee01643fb804f007e0c2463484091e1e1d1c16886cf089204d436f88471072216442580070009015e2e3809a809f37cc219819d033e026c17281f70d9e06b200ac00d07fa113c2268057097a005430c82f905ce013409b813908761c34129841b0b5a017402781531c86026a02ec01d0336010429681cf0372081200ac05705ce01942178057001a0ff409b801519be099402784c9003a016e1a6809a809f1344027809a802b015c0068153098a0054157805c802b131402b8153001a026c00a805a80cb015c226844f07fa0be4173813900ca124420d80090806048c2628e4b031a0b1a032c44f00ae12f42d68451001a0194099809a80cb0ff4026843b00ae0be4226800d0622100c0a984c500bb026c02dc451089a098c1728e070591015e1128451089a113c1fe805700b2098c1dc804d0876016c1888db1026633d42d6807b00b9016e02c82630772013402b8451089a113c787805b0daa157c2c385ad19be39141bb841b02a6131409d82e500f614cc069807880b3003404d4057801a015c04d8451089a098c02c8cdf098a0b1a02cc55f0aca0d3479c82d90236080c1ee405780ae003404d826305921324262834d19bd015e215861908a21134227800d0572026c422802f0772168414186f50741013e1f283e719be15942b6855f080632541fe807108a208cc02b804f0bb60bb4118843a80af15942b6804f1e7202c41ff404f830207cc0fc81b70bb606b201dc0c118d21e5a01ccddb032205fc5d1402b809e3bda006c057089a16a402c855f19be054c00680651bfa3c3c01c802b00da00ea015c55f0ab63e2c3f68edd074e151c03d802b085613b402ec009083500ee2d480590abe337c02b84c51e1e01946fe800d007239147528451089a156c24681690076017427684ef00ee3854164407787fa10a413d8491056d01762d685471216236c21485130616002201dc07b0c0900e60068f0f1c8a003402c855f00ae3a9466f84c508a211340a9855b00ca3c3c253841900ba01b41c687ed1dba00e427b81b50d8a2ecc5608bad174a2e8c0ed83290076043c05b406d801a01642af805719be13140328dcd0c0900e62ad87ed1dba030c27b818d03b60bf401c85f703222e4201cc0390cee064463880b31db2316a02ec00d00b2157c02b8ea519be13140a986b680af01642af8cdf02a6123400680651bfa3c3c1fe84a7083224042198df302020b447c08e7d00ae00743dd8039064a1b1401287d70f6a1eec05a882b02261034469866703da13a202bce7d1f020b4417a855b0ac216a4199854f1bc214ac399877b03fa00940d680a5026e04e409e8c6900ae017441e88fb02ae1dbc409405d8e42020c02e80ef11221b942f581c10dee1964036884280bb2aec5b5805d1619016600680651bfa16a478783fd00b23e0403b89010e8e10d4219807102a639f41688f1d0ee201fc73e84e912de020c2d5809281072e1c628840d18d901fe469869318f62e4c2068c5c80ef01dc006805900ca131464a823480ef3c3c0328475192a01c402c85a90eca1144226800d1cfa31a466f80830aca15b42018f81003a00240cf819b10ba11140fe822d035a00fc4224071880632541fe8901086608c4265406d817a190202cc00d1e1e0dd4752805902a610b440b405980ca3c3c02c8dbf0c09016602c800d09a211a424683751d4a01946fe860500f60ff47c5816900da089c184842b052e0464052406d8b52088425a8ef704b9016600684d108d212341ba8451089a01946fe8ea50b520ff40b4860501f201ec6e580a70d6e083c2d284290972036c052400d80ca37f478783fd1922335423981530abe01b4080844d05a600340b680f900b100362d4807104560032038cded0096066430c887880db0ff4239855f0b52335464880651bfa13144808747086613940a9801d11be1eec0c2848e80cb3c3c1fe804d08e615942af806508c61aaa032c06d1e1e16a403283fd009a3244239835502a622e47618719076e0b9c45f406d9e1e0ff40268c9108e60d5445c88d1094a3764761814480cb3c3c64a8cd51dc2384c31c8d98809b3b847098374804f009c0468238807b036413b4035806a00f47c988bc806b00f44608035005a00f42e1840708ee1274645802d0c121b8c36e8d930a2a026c7d08844807b0ac401e801f05aa26ac7ca8cfb0246392c020864a807b244c04d803d03320ad46d68711108e00d600f82b3005a127401a403d805a007c15989130332182443d803d0ef2101c026806d00ee01c40de8f870d76147439b891f1192162c2088f8b00c901de48988ca80db13ec13f85970b3624b2032c02d05ee01c44a1404d803e1274159403d91d6234c159849d056600d61df8f870e7619741c8402d9f2600b425e802d003e0194491402d807a007c0268891054e23fc016893b124600d411280ef0aae065c0b589510d0219fc2c585ff09ea1ae436581e919de10544978c89128900b6158802c809b007c47f82b5119a1e6c016804d093a2c02026c21d004a) (ReplayFast.packedGroup 6 0x542036c09505560a9c03640958fc20ab404a40838f76064404140cd822e39ec2d180e08143061c5a0406f800e02dc24384a312e100b601680328027004c18083a900de0282024c04901f101ce2d480728137033404d40498092026a056c0ad0135035606a809a8223044404d41218676026a08fcd0d0135003e007809a8237108c04d411990a6026a08bc323013504562d4832a822716a4295410f8812026a083c4b10135040e2d48ee2814f16a405341019f0a026a07dc363013500be017809a81f3392404d40f58e2a026a079c6d5013503b61c1809a81d716a478e40e799ea026a072c5a91c7103862d4854e81bf14e404d40dd8b6e026a069c5890135033e2c2809a818716a41f940bf8b52154205ec5a90a8d02ee1ea809a80d716a40354085817602f424e8007010902f605e8007093a056a05ec0bd093a001c47340bd817a0d5c00380eb10e902f605e8875094a3c3c43540bd800e127447f861707fa325464482f908ea04d441f81bb0556039205dc4a3109902e626480b88167122c05f80e08157113c0a44059824600041644047808e02ac01a812310660eaa023c0350576018402381a10242028c02c82a918f9011e051805f020e017c01a80b301ea037402388e28167031c03082bb006a20dc02cc0470cbe016415940af81c602ca055c0a3008e174c2ec836901a60b9c2ec85d302de17840608f9704ea09241c9409f9316036a041c5c70c7602aa03bc45f0c423242033c5d50592047c22a80448003000400e805d08be00e2000c001003a00e2000c3fd003a00042398c8906aa346c0b8400180020acc033801d001e01ce6cc8e1309fa06aa033c01d00ce090418b841680cf109400082b3003a019c7e3841680cf037c00e82970206384c03381b103563a1c1bc83ca80030ff415c801d03b203fc30b800108aa10c431d85fb066608042a580731f16141c1858e87015e0d240518207010617cc1f04061808a0044000870880b31274029cbd503062ee2026c5610ab60732022c0111bcd009620e80528023067c026804503b6187403084c50022001c264801d001604bc0128c3300ee1eac02c890d0c5607f460f816f182a068c0e48bb680ef002c2628c3301762e3c08b8029099231bc63e8457094e0c6c63280ed0f92070c0ea81ae809b001c05d8061098a1324253801d001604bc2308e7f067e0cdc3d5802518fa31bc6198b8f18ca1aa40f5804c80c300440cf84c50992001c05d87c900c207540d7809f0186381407480bd06b6140403b40c38732039c09d874d0695018673480c28023001c008404d822e0c6a008c4c5003a132405d8011009a100c0678061007d033e2e3885d013501860cf812f067e07dc0cd81fd0be500460cf8d851c5e034a005c061098a067c15d8041050a0344008844d066e02ec06786fb1ce605e400540cf829e05843a68f8101ce0e62030c98100c203dc12540698322237a030c04100c20aec0cc88450e52334412684271cd63bd4280884880c3033c15d812f141e01a403080c10452003473980f280d3033c09780f900d20a3c23240f9872a191a067c12f03420a2475a40cd819e033207bc2890081033606680c1064503c60918041058d03ae03c8c9480a318ec1d7848300a102be79480eb00f206642e7801d057206ac25f88e7015e22644d5801481d700741ba4091833203c2027c091128a083402783cb05ce15c409a89890e22121c44882ab0f1e03960778164809f25140488831055a1604072820d01220ec40ae89110b1a013c2f689a081cb169c41888d5065a342a06bcdeb19e637a2069c4c102e102ee05d819f197102ee05d844b098a049c704846c81970a2409140c5973606445ea40c3809a3754223404d809a20da008c33f0262004205cc63704fa18ca052c3f70231003600680a4816f00346ba40b5801a251a059c00d0afd02c6006880e815f003425540a7801a096a023c00d008d028e0068f8c813b00344874097801a233a04ac00d1085024600689a48113003442c4087801a2452042c00d1105020e00682b680ff00344494079801a124a03bc00d12b101c600688dc80db00343f7406b801a1642032c00d11d901760f7817f03162f0a02cc12f0889013e3218725190e3f1447a404d80d62d540af8aca806700344078033090e2002019c04d009e00cc4058fc51005013e006880f0066202c39a865900b21902019c00d00662014027859b0ffe0f542cc88090aa61f8c40782410b8e145429785310a6620340cd8609061a10f4104404f8fc600cc402804f1c7e1ff2027c04d009e200a02cc5ef1001013e006880f0c2220047288f72809b00cc003880480671fec24e800d009a200c1fe880f00661cd432c819704461fc417c8617100209a44064033801a013440183fd101e34743f18809041a18647c582f90ffe1fc4019880b032e0aac25881150ff90136400800d101e065c1bf4033801a203c3f187fb0e221fc4240800d101e0ef417f80328097003424e84a3133900d604e800d801a00d2016c5f50009007e133811e802b04a47b284a918a900366e98fab091a32140168155001a0e944d588d3002a3d54264817a802b0714220800711a900362468155005a007c64288d30d5a335432288d5088200343d1804b027d00360438f0702f9001e00a83fd009e001c0268433044a00341ba8071003a))) (q (ReplayFast.packedGroup 6 0x1600180530072000400582b3032e00140088d9900e6371c0548379003500160028bf88023227c20b400b8016160c01c400b9c5e105a000c003001a0a24005800101fe0b240ca88c50146025a005c12305120042002c079000a0d241d9804700160acc0d586c71d6a004c04880151d42016200ac4b512f9004e32380588017002c008c0030019002e002828900b10016009800500060acc24e8dcf001a096402283b3008e164c73e80110576211400583c10786024c03e8c79172207ac01486688023011c73e800317be0acc24e800d003a00441b5883307e1004602381e9010200444224013800a373c001800d0dce14440228349076603dc0238bdf08ce39f40f48013013e1af4138801700ea21940f880230f15004e73e801d0f8e007c3ca803104ee2f9c21c8384800b0ecc002400b81a603d2002c3fd000600343738511003a0014005804717be39f477087811be63cb413a80d101da0304009400b87fa000415d85110dce000c0068793008e2f7c7708781120200c407080ec800b0184005812f083e144437387090006031c1ac8421001a0664190827104a2093c31a878b0872008a001c02d0006014c73580251dc2014a001c003000a0074010400580060074388800100b233fc77c801902d1000e388820d000e00ec07c80031f6204341664003841a00dc01d87110082001c07c8061002a009c03382a3005600dc152803b00c21c440208007041a03e400a80270c76145416e80030af2001410684ef0795009e38880410dce1444106802500a603046348f1f0b4e009c01983fb020600ba019c0bf014e09bc01840278242040406780d4802b00dc01d80610e22010400386e70a22083407c8033004a014c0608c691c5e068478f85a70216069c00a812100b6033c01a812b00ba03740ef810100c2024c17080c9009e235411b808b011a1d2c01340358232015c285811a802b31a42d3820d01823c7c0178c69071a1b9c1ce805d020603941708357002a00d40d24033841a00dc01d87110082019c15180f9004a00cc634403b800e083402c80d70071004603a807b0022144427f40378e2203c2001c02d0e2201040018087041a03e409180610cbe00cc01d802480671c44020812300c2197c31d820d01f2001c3738053003a169c1a7808f08d6026408280e5044100c604180568023181445c814a800702241068003082e03e401240038022187400380530e220834717802d008200743738c69021a1f74060897f0246169c78f802f018604ac001804b03c100be1108113010500b6003805300b237ac01c40118112003c1068711021e041c038807f0066004401680050aae0192016c0cf00910046019871100fe0834007811f038e02740088005019e0482008c1e31ee9001e00380210022014c6e7802b98d200961b9869a8043001c01080250022014c6e584d9061a1344056876c80430094029801109b20c340108e031d4a072c05b821e80430044012805309b20c346e5805f00f63734701802103d22f7c7df800d014a036448686b68043014c14a8011004a13641868dcb1b9a380c01084671d4a05043b6402180a6004401284d9061a372c0318e030042100c187802b0cc22bf438d838f032205fc0378b9e80573a9402940258c0a008622f80528027033401040118056004c0038025002202540cf805309ce39f400e8e6b01660d3c73d87ed096a168c168802d01d602f4010402d808a0664006884b010a1c82015c007004a004404a804500a639f40598153080603a400a884a804b001c1a78077004a05dc65b860502a60f442018313003a00c40cd40258022004c00380770072014c03d85a7008a00740ce802502a6119c110802b0142186c2848020805700740228711011e01045f88082804b014c03d834f080607542658397035201341b2402180d21eea009c0e7005e02ec0298011022215840678013061a39ac04d801d00ae344c78f40138022001c01780bb002639fc09784d08027004401784c51d0200e2008c0530042004c752845708b20d3c00880ab01663624012802d015a1814722802b0d6d00b600884d1004b0084009815300aa324c14781e680430d3c00880ab002618ac313845908a600e2009c3750023010c008815307a20f5c01b8c9280230044006800700a6010c5ef81e9069e004c060807b096a029430a8ec91b49004e008800d000e014c0218bdf1cf6159c065811d057618ea008c007004a008402984e700da054c01680b3027204dc73e834f01f6067c00e8ee9002600440cd87bb0a8201ac1cb8088804b014c273806d02a6010c0168e7d069e0d7401f802501f6067c00e819d1dd212d4008804100a21eec5f881ac80db010c64985d30bb202e4265402d805a010e2278044805b03ec2ba804300a602cc1a7819f033a010431d865f0a2a324c23a8153096a19b42a0806b072e01b41a0872d0de200b441c40438086014a008c0af00220192057c0fd007100460598053015e26ac0c880531f020104008819f003a06745b680b100a225aa057c0ef00fd028e46183eb1181028606d800c80bb0e7c197828a80a701740c580531172028471781448143028402ec05d008e001c5ea80c50326396458e80e3192200ea023c0470f6e02bc051810880b7326402d40e580060392082c0ed00f103e67708cf3093d02561ba81050eda) (q (ReplayFast.packedGroup 3 0x1400080070011000603082bb0002014c0f4800d003e18ec06f85231cfa09da004c00900a63b8415d800b001a014c0f48bdf0a2204ec0d981bf00790026000800f019e002403080f300a63b840058001001a07a45ef8025014a39ac30d812b01e9002e03d80248013014c002cbdf000e014c77080088003001c00080050dce144400e8003001a002c15d806100a63b845ef81e9004a01ec0ea80c118d202942348011006212d428480e0802300040058053000a000c770802503aa11d403082a5056606541d9812b022a0b8424e81430169002e002800300a63b845ef8009804a000c006807b018204340048f9704e9) (ReplayFast.packedGroup 0 0x1802d00a6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22254 : (runProg 6 (evenMask 217) (s22254,get4 s22254 0) p22254).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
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
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3903 := (m.poolC true [21] [1, 2] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4155 := (m.poolC true [21, 42] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4211 := (m.poolC true [22, 38] [2] 0 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4235 := (m.poolC true [22, 50] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6165 := (m.poolC false [9, 63] [48] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6221 := (m.poolC false [10, 46] [48] 0 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [48] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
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
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h15 h31 h63 h64 h78 h86 h91 h96 h106 h109 h111 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u79 := (R u15 Z705 15)
  have u95 := (R u31 Z1553 31)
  have u32 := (R u63 (R u31 (R u15 Z1563 15) 31) 63)
  have u29 := (R u63 (R u31 (R u15 Z1569 15) 31) 63)
  have u27 := (R u63 (R u31 (R u15 Z1572 15) 31) 63)
  have u23 := (R u63 (R u31 (R u15 Z1573 15) 31) 63)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u63 (R u57 (R u53 Z3116 53) 57) 63)
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u127 := (R u63 Z3211 63)
  have good : Claims4 f s22254 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R (R (R Z5092 u27 27) u86 86) u91 91) u106 106),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u68 Z1015 68),(R (R Z6166 u64 64) u128 128),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u121 Z2125 121),(R Z7483 u111 111),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u65 Z218 65),(R Z5283 u23 23),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R (R Z1419 u27 27) u32 32),(R Z6642 u111 111),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R u14 Z2364 14),(R (R (R Z7852 u64 64) u111 111) u128 128),(R u14 Z2364 14),(R u14 Z2364 14)⟩,Z3455⟩,⟨⟨Z523,(R (R Z5492 u27 27) u91 91),Z523,Z523⟩,⟨Z1792,(R (R (R Z6882 u64 64) u111 111) u128 128),Z1792,Z1792⟩,Z2634,Z3800⟩,⟨⟨(R u15 Z716 15),Z5744,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1971,Z7154,Z1971,Z1971⟩,(R u53 Z2762 53),(R (R (R Z4330 u27 27) u91 91) u106 106)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5113 u29 29) u86 86),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1101,Z6270,Z1101,Z1101⟩,⟨Z2207,(R (R (R Z7631 u64 64) u111 111) u128 128),Z2207,Z2207⟩,(R Z3073 u64 64)⟩,⟨⟨(R Z328 u79 79),(R Z5338 u29 29),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R Z1498 u125 125),Z6716,(R Z1498 u125 125),(R Z1498 u125 125)⟩,(R u15 Z2419 15),Z3586⟩,⟨⟨(R u68 Z577 68),(R Z5528 u29 29),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u4 Z1831 4),Z6936,(R u4 Z1831 4),(R u4 Z1831 4)⟩,Z2680,Z3866⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z5804,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z2013,(R Z7199 u111 111),Z2013,Z2013⟩,(R u117 Z2836 117),(R Z4378 u29 29)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z5202 u23 23),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u96 Z1217 96),(R Z6338 u111 111),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2245,(R (R Z7762 u64 64) u128 128),Z2245,Z2245⟩,(R (R Z3179 u61 61) u64 64)⟩,⟨⟨(R u68 Z365 68),(R (R (R (R Z5421 u27 27) u29 29) u91 91) u106 106),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u96 (R Z1653 u95 95) 96),(R (R Z6763 u64 64) u128 128),(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,(R Z2480 u64 64),Z3690⟩,⟨⟨(R u14 Z655 14),(R Z5553 u29 29),(R u14 Z655 14),(R u14 Z655 14)⟩,⟨Z1871,(R (R (R Z7035 u64 64) u111 111) u128 128),Z1871,Z1871⟩,Z2707,(R (R (R Z4130 u27 27) u86 86) u91 91)⟩,⟨⟨Z914,Z5978,Z914,Z914⟩,⟨Z2047,(R Z7304 u111 111),Z2047,Z2047⟩,(R Z2907 u128 128),Z4528⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z5228 u23 23) u29 29),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1302,Z6466,Z1302,Z1302⟩,⟨(R Z2292 u106 106),(R Z7824 u111 111),(R Z2292 u106 106),(R Z2292 u106 106)⟩,Z3351⟩,⟨⟨(R u65 Z427 65),(R (R Z5458 u27 27) u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1734,(R (R Z6828 u64 64) u128 128),Z1734,Z1734⟩,(R u121 (R u117 Z2551 117) 121),Z3759⟩,⟨⟨(R u14 Z671 14),(R Z5670 u106 106),(R u14 Z671 14),(R u14 Z671 14)⟩,⟨Z1942,(R Z7079 u111 111),Z1942,Z1942⟩,(R u117 Z2741 117),(R (R Z4214 u23 23) u106 106)⟩,⟨⟨(R u4 Z978 4),Z6082,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2071,(R Z7450 u111 111),Z2071,Z2071⟩,(R u121 Z2944 121),(R (R Z5057 u23 23) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z5097 u27 27) u86 86) u91 91),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1044 u23 23) u29 29),Z6210,(R (R Z1044 u23 23) u29 29),(R (R Z1044 u23 23) u29 29)⟩,⟨Z2147,Z7501,Z2147,Z2147⟩,(R u63 (R u57 Z3000 57) 63)⟩,⟨⟨(R u14 Z237 14),(R (R (R Z5317 u27 27) u91 91) u106 106),(R u14 Z237 14),(R u14 Z237 14)⟩,⟨(R u96 Z1433 96),(R Z6662 u111 111),(R u96 Z1433 96),(R u96 Z1433 96)⟩,(R u14 Z2368 14),Z3503⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R (R Z5497 u27 27) u91 91),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1802,Z6897,Z1802,Z1802⟩,Z2647,Z3826⟩,⟨⟨(R u15 Z720 15),(R Z5758 u106 106),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨Z1975,(R Z7164 u111 111),Z1975,Z1975⟩,(R u117 Z2782 117),(R (R Z4344 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z5139 u86 86),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z1176 u95 95),Z6286,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z2219,(R (R Z7681 u64 64) u128 128),Z2219,Z2219⟩,Z3088⟩,⟨⟨Z334,(R Z5375 u106 106),Z334,Z334⟩,⟨Z1518,Z6732,Z1518,Z1518⟩,Z2455,Z3639⟩,⟨⟨(R u68 Z586 68),(R Z5535 u29 29),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u4 Z1837 4),(R (R Z6958 u64 64) u128 128),(R u4 Z1837 4),(R u4 Z1837 4)⟩,Z2693,Z3875⟩,⟨⟨(R u65 Z843 65),Z5839,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z2025 u111 111),(R Z7254 u111 111),(R Z2025 u111 111),(R Z2025 u111 111)⟩,Z2859,(R Z4406 u29 29)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R (R Z5211 u23 23) u27 27) u91 91),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R Z1231 u86 86),Z6358,(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2264,(R (R Z7768 u64 64) u128 128),Z2264,Z2264⟩,(R Z3183 u61 61)⟩,⟨⟨(R u68 Z372 68),(R (R (R Z5426 u27 27) u29 29) u91 91),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R (R u96 (R Z1657 u95 95) 96) u128 128),Z6777,(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R u96 (R Z1657 u95 95) 96) u128 128)⟩,Z2498,Z3708⟩,⟨⟨(R u14 Z659 14),(R Z5566 u29 29),(R u14 Z659 14),(R u14 Z659 14)⟩,⟨(R u117 (R u109 Z1905 109) 117),Z7049,(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,Z2714,(R Z4154 u86 86)⟩,⟨⟨(R (R Z938 u23 23) u27 27),Z6006,(R (R Z938 u23 23) u27 27),(R (R Z938 u23 23) u27 27)⟩,⟨Z2055,(R (R Z7361 u64 64) u128 128),Z2055,Z2055⟩,(R Z2911 u128 128),(R Z4584 u106 106)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z5233 u23 23) u29 29),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1316,(R (R Z6490 u64 64) u128 128),Z1316,Z1316⟩,⟨(R u109 Z2330 109),(R Z7834 u111 111),(R u109 Z2330 109),(R u109 Z2330 109)⟩,Z3357⟩,⟨⟨Z436,(R (R (R Z5467 u27 27) u91 91) u106 106),Z436,Z436⟩,⟨Z1750,Z6846,Z1750,Z1750⟩,Z2582,Z3763⟩,⟨⟨(R u14 Z677 14),Z5691,(R u14 Z677 14),(R u14 Z677 14)⟩,⟨Z1949,(R Z7092 u111 111),Z1949,Z1949⟩,(R u117 Z2747 117),(R Z4235 u23 23)⟩,⟨⟨(R u4 Z986 4),Z6110,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2077,(R (R Z7467 u64 64) u128 128),Z2077,Z2077⟩,(R u57 Z2948 57),(R (R (R Z5063 u23 23) u86 86) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5103 u29 29) u86 86),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 Z1067 117),(R Z6222 u111 111),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2157,(R (R Z7530 u64 64) u128 128),Z2157,Z2157⟩,(R u63 (R u57 Z3011 57) 63)⟩,⟨⟨(R (R Z275 u78 78) u86 86),(R (R Z5324 u27 27) u91 91),(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,⟨(R u96 Z1439 96),(R Z6678 u111 111),(R u96 Z1439 96),(R u96 Z1439 96)⟩,Z2388,Z3531⟩,⟨⟨(R u4 Z554 4),(R (R Z5503 u27 27) u91 91),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1814,Z6902,Z1814,Z1814⟩,Z2663,Z3830⟩,⟨⟨(R u31 (R u15 Z724 15) 31),(R Z5775 u106 106),(R u31 (R u15 Z724 15) 31),(R u31 (R u15 Z724 15) 31)⟩,⟨Z1984,(R (R (R Z7171 u64 64) u111 111) u128 128),Z1984,Z1984⟩,(R Z2805 u86 86),(R (R Z4354 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z5162 u86 86),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z1180 u95 95),Z6306,(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨(R Z2236 u111 111),(R (R Z7726 u64 64) u128 128),(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3098⟩,⟨⟨(R u4 Z341 4),Z5403,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u96 Z1530 96),Z6741,(R u96 Z1530 96),(R u96 Z1530 96)⟩,Z2463,Z3649⟩,⟨⟨(R u68 Z592 68),(R Z5540 u29 29),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u68 Z1853 68),(R Z6998 u111 111),(R u68 Z1853 68),(R u68 Z1853 68)⟩,Z2698,Z3880⟩,⟨⟨Z873,Z5860,Z873,Z873⟩,⟨(R Z2029 u111 111),(R Z7280 u111 111),(R Z2029 u111 111),(R Z2029 u111 111)⟩,(R Z2883 u64 64),(R Z4476 u106 106)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R (R Z5216 u23 23) u27 27) u91 91),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u121 Z1271 121),(R (R Z6398 u64 64) u128 128),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2275,(R (R Z7807 u64 64) u128 128),Z2275,Z2275⟩,(R (R Z3207 u125 125) u128 128)⟩,⟨⟨(R u68 Z379 68),(R (R Z5443 u27 27) u91 91),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u65 Z1689 65),Z6786,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R Z2504 u111 111) u128 128),Z3716⟩,⟨⟨(R u14 Z663 14),(R Z5574 u29 29),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R u117 Z1913 117),(R Z7065 u111 111),(R u117 Z1913 117),(R u117 Z1913 117)⟩,Z2718,(R Z4170 u86 86)⟩,⟨⟨Z950,Z6022,Z950,Z950⟩,⟨Z2061,(R Z7392 u111 111),Z2061,Z2061⟩,(R u121 Z2932 121),Z4608⟩⟩,⟨⟨⟨(R u1 Z182 1),(R Z5256 u23 23),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1335,Z6538,Z1335,Z1335⟩,⟨(R (R u109 Z2346 109) u125 125),(R (R (R Z7841 u64 64) u111 111) u128 128),(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,Z3388⟩,⟨⟨Z464,(R (R Z5475 u27 27) u91 91),Z464,Z464⟩,⟨(R Z1763 u106 106),Z6865,(R Z1763 u106 106),(R Z1763 u106 106)⟩,Z2602,Z3780⟩,⟨⟨(R u31 (R u15 Z708 15) 31),(R Z5708 u106 106),(R u31 (R u15 Z708 15) 31),(R u31 (R u15 Z708 15) 31)⟩,⟨Z1954,(R (R Z7127 u64 64) u128 128),Z1954,Z1954⟩,Z2753,Z4266⟩,⟨⟨(R u68 Z999 68),Z6130,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2081,Z7472,Z2081,Z2081⟩,(R u57 Z2953 57),(R (R (R Z5073 u27 27) u86 86) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5108 u29 29) u86 86),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1087,Z6246,Z1087,Z1087⟩,⟨Z2189,Z7567,Z2189,Z2189⟩,(R u121 Z3039 121)⟩,⟨⟨Z281,(R Z5331 u29 29),Z281,Z281⟩,⟨Z1490,(R Z6702 u111 111),Z1490,Z1490⟩,(R u63 Z2409 63),Z3550⟩,⟨⟨(R u4 Z563 4),(R (R Z5522 u29 29) u106 106),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u4 Z1822 4),(R (R Z6916 u64 64) u128 128),(R u4 Z1822 4),(R u4 Z1822 4)⟩,Z2668,Z3858⟩,⟨⟨(R u15 Z765 15),(R Z5783 u106 106),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2001,Z7184,Z2001,Z2001⟩,(R u63 (R u53 Z2817 53) 63),(R (R Z4362 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R (R Z5193 u23 23) u27 27) u91 91),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z1205 u23 23),Z6326,(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨(R Z2240 u111 111),Z7746,(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3102⟩,⟨⟨(R u4 Z351 4),Z5409,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u96 Z1643 96),Z6746,(R u96 Z1643 96),(R u96 Z1643 96)⟩,Z2472,Z3675⟩,⟨⟨(R u109 Z645 109),(R (R Z5547 u29 29) u106 106),(R u109 Z645 109),(R u109 Z645 109)⟩,⟨(R u68 Z1860 68),(R Z7024 u111 111),(R u68 Z1860 68),(R u68 Z1860 68)⟩,Z2703,Z3884⟩,⟨⟨Z894,Z5962,Z894,Z894⟩,⟨Z2034,(R (R (R Z7291 u64 64) u111 111) u128 128),Z2034,Z2034⟩,Z2898,Z4502⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R (R Z5220 u23 23) u27 27) u91 91),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1288,Z6430,Z1288,Z1288⟩,⟨Z2287,(R (R Z7814 u64 64) u128 128),Z2287,Z2287⟩,Z3331⟩,⟨⟨(R u65 Z418 65),(R (R Z5448 u27 27) u91 91),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u65 Z1700 65),(R Z6790 u111 111),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u57 (R u53 Z2518 53) 57),Z3727⟩,⟨⟨(R u14 Z667 14),Z5661,(R u14 Z667 14),(R u14 Z667 14)⟩,⟨Z1931,Z7072,Z1931,Z1931⟩,(R (R u53 Z2736 53) u61 61),(R (R (R Z4196 u23 23) u27 27) u91 91)⟩,⟨⟨(R Z968 u91 91),Z6042,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z2066,(R (R Z7410 u64 64) u128 128),Z2066,Z2066⟩,(R u121 Z2937 121),Z4674⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z5266 u23 23),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1339,Z6602,Z1339,Z1339⟩,⟨Z2360,(R (R (R Z7847 u64 64) u111 111) u128 128),Z2360,Z2360⟩,Z3428⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R Z5488 u27 27) u91 91),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1776,Z6874,Z1776,Z1776⟩,Z2610,Z3789⟩,⟨⟨(R u15 Z712 15),Z5720,(R u15 Z712 15),(R u15 Z712 15)⟩,⟨Z1964,Z7146,Z1964,Z1964⟩,(R u53 Z2758 53),Z4302⟩,⟨⟨(R u68 Z1008 68),Z6154,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u57 Z2091 57),(R (R Z7478 u64 64) u128 128),(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R u121 Z2973 121),(R Z5081 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z5093 u27 27) u86 86) u91 91),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z1016 68),Z6174,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u121 (R u109 Z2126 109) 121),(R (R Z7485 u64 64) u128 128),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u65 Z219 65),(R Z5296 u23 23),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R Z1420 u32 32),Z6646,(R Z1420 u32 32),(R Z1420 u32 32)⟩,Z2365,Z3456⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R (R Z5494 u27 27) u91 91),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1793,(R (R Z6883 u64 64) u128 128),Z1793,Z1793⟩,Z2635,Z3801⟩,⟨⟨(R u31 (R u15 Z717 15) 31),(R Z5754 u106 106),(R u31 (R u15 Z717 15) 31),(R u31 (R u15 Z717 15) 31)⟩,⟨Z1972,(R Z7155 u111 111),Z1972,Z1972⟩,(R u53 Z2763 53),(R (R (R Z4332 u27 27) u91 91) u106 106)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5135 u86 86),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1158,Z6274,Z1158,Z1158⟩,⟨Z2210,Z7641,Z2210,Z2210⟩,(R Z3074 u64 64)⟩,⟨⟨(R Z329 u79 79),Z5358,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R (R Z1499 u95 95) u125 125),Z6719,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,(R u63 (R u15 Z2420 15) 63),Z3613⟩,⟨⟨(R u68 Z580 68),(R Z5529 u29 29),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u4 Z1833 4),Z6942,(R u4 Z1833 4),(R u4 Z1833 4)⟩,Z2681,Z3868⟩,⟨⟨(R u1 Z814 1),Z5808,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2016,(R (R Z7201 u64 64) u128 128),Z2016,Z2016⟩,(R u117 Z2844 117),(R (R Z4382 u29 29) u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z5206 u23 23),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1218,Z6342,Z1218,Z1218⟩,⟨Z2248,(R Z7763 u111 111),Z2248,Z2248⟩,(R (R Z3180 u61 61) u64 64)⟩,⟨⟨(R u68 Z366 68),(R (R (R Z5422 u27 27) u29 29) u91 91),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),Z6774,(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩,Z2491,Z3691⟩,⟨⟨(R u14 Z656 14),(R Z5555 u29 29),(R u14 Z656 14),(R u14 Z656 14)⟩,⟨(R u53 Z1874 53),(R (R Z7036 u64 64) u128 128),(R u53 Z1874 53),(R u53 Z1874 53)⟩,Z2709,(R (R Z4134 u29 29) u86 86)⟩,⟨⟨(R Z915 u86 86),Z5986,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z2050,(R (R Z7306 u64 64) u128 128),Z2050,Z2050⟩,Z2908,(R Z4556 u106 106)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z5229 u23 23) u29 29),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1305,Z6470,Z1305,Z1305⟩,⟨Z2293,(R (R Z7826 u64 64) u128 128),Z2293,Z2293⟩,Z3352⟩,⟨⟨(R u65 Z428 65),(R (R Z5460 u27 27) u91 91),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1735,(R (R Z6838 u64 64) u128 128),Z1735,Z1735⟩,Z2560,Z3760⟩,⟨⟨(R u14 Z672 14),Z5673,(R u14 Z672 14),(R u14 Z672 14)⟩,⟨Z1945,(R (R Z7081 u64 64) u128 128),Z1945,Z1945⟩,(R u117 Z2742 117),(R (R Z4216 u23 23) u106 106)⟩,⟨⟨(R u4 Z980 4),(R Z6090 u111 111),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2072,(R (R Z7452 u64 64) u128 128),Z2072,Z2072⟩,(R (R u121 Z2945 121) u125 125),(R (R (R (R Z5058 u23 23) u27 27) u86 86) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5098 u27 27) u86 86) u91 91),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u117 Z1062 117),Z6214,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2149,Z7510,Z2149,Z2149⟩,(R u57 Z3001 57)⟩,⟨⟨(R u14 Z243 14),(R (R Z5320 u27 27) u91 91),(R u14 Z243 14),(R u14 Z243 14)⟩,⟨Z1435,Z6666,Z1435,Z1435⟩,(R u109 Z2376 109),Z3505⟩,⟨⟨Z546,(R (R Z5499 u27 27) u91 91),Z546,Z546⟩,⟨Z1805,(R Z6898 u111 111),Z1805,Z1805⟩,Z2649,Z3827⟩,⟨⟨(R u31 (R u15 Z721 15) 31),(R Z5759 u106 106),(R u31 (R u15 Z721 15) 31),(R u31 (R u15 Z721 15) 31)⟩,⟨Z1976,(R (R Z7166 u64 64) u128 128),Z1976,Z1976⟩,(R u117 Z2784 117),(R (R Z4346 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z5146 u86 86),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z1177 u95 95),(R (R Z6290 u64 64) u128 128),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2223,(R (R Z7684 u64 64) u128 128),Z2223,Z2223⟩,Z3092⟩,⟨⟨(R u4 Z335 4),(R Z5376 u106 106),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u14 Z1519 14),Z6733,(R u14 Z1519 14),(R u14 Z1519 14)⟩,Z2458,Z3642⟩,⟨⟨(R u68 Z587 68),(R Z5536 u29 29),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u4 Z1838 4),(R (R Z6970 u64 64) u128 128),(R u4 Z1838 4),(R u4 Z1838 4)⟩,Z2694,Z3876⟩,⟨⟨(R u65 Z845 65),Z5843,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2026,(R (R Z7256 u64 64) u128 128),Z2026,Z2026⟩,Z2878,(R Z4410 u29 29)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R (R (R Z5212 u23 23) u27 27) u91 91) u106 106),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1235,Z6362,Z1235,Z1235⟩,⟨Z2267,(R (R Z7802 u64 64) u128 128),Z2267,Z2267⟩,Z3204⟩,⟨⟨(R u68 Z373 68),(R (R (R Z5427 u27 27) u29 29) u91 91),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R (R u96 Z1658 96) u128 128),(R (R Z6778 u64 64) u128 128),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,(R (R Z2501 u111 111) u128 128),Z3710⟩,⟨⟨(R u14 Z660 14),(R Z5568 u29 29),(R u14 Z660 14),(R u14 Z660 14)⟩,⟨(R u117 Z1907 117),(R Z7050 u111 111),(R u117 Z1907 117),(R u117 Z1907 117)⟩,Z2715,(R Z4155 u86 86)⟩,⟨⟨(R Z941 u27 27),Z6010,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z2056,(R (R Z7387 u64 64) u128 128),Z2056,Z2056⟩,(R u57 Z2928 57),Z4596⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z5247 u23 23),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1319,Z6494,Z1319,Z1319⟩,⟨(R (R (R u109 Z2342 109) u111 111) u125 125),Z7835,(R (R (R u109 Z2342 109) u111 111) u125 125),(R (R (R u109 Z2342 109) u111 111) u125 125)⟩,Z3359⟩,⟨⟨Z440,(R (R (R Z5469 u27 27) u91 91) u106 106),Z440,Z440⟩,⟨(R Z1760 u106 106),(R (R Z6847 u64 64) u128 128),(R Z1760 u106 106),(R Z1760 u106 106)⟩,Z2585,Z3775⟩,⟨⟨(R u14 Z678 14),Z5693,(R u14 Z678 14),(R u14 Z678 14)⟩,⟨Z1950,(R (R Z7094 u64 64) u128 128),Z1950,Z1950⟩,(R u117 Z2748 117),(R Z4248 u23 23)⟩,⟨⟨(R u4 Z987 4),Z6114,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2078,Z7468,Z2078,Z2078⟩,(R u57 Z2949 57),(R (R Z5064 u23 23) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5104 u29 29) u86 86),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u117 Z1069 117),Z6226,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2159,(R (R Z7556 u64 64) u128 128),Z2159,Z2159⟩,(R u57 Z3013 57)⟩,⟨⟨(R Z277 u86 86),(R (R Z5325 u27 27) u91 91),(R Z277 u86 86),(R Z277 u86 86)⟩,⟨(R Z1444 u91 91),Z6682,(R Z1444 u91 91),(R Z1444 u91 91)⟩,(R (R Z2400 u78 78) u106 106),Z3545⟩,⟨⟨(R u4 Z555 4),(R (R Z5504 u27 27) u91 91),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1815,Z6904,Z1815,Z1815⟩,Z2665,Z3835⟩,⟨⟨(R u31 (R u15 Z725 15) 31),(R Z5776 u106 106),(R u31 (R u15 Z725 15) 31),(R u31 (R u15 Z725 15) 31)⟩,⟨Z1986,(R (R Z7172 u64 64) u128 128),Z1986,Z1986⟩,Z2806,(R (R Z4355 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z5163 u86 86),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z1181 u95 95),Z6310,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R Z2237 u111 111),(R (R Z7729 u64 64) u128 128),(R Z2237 u111 111),(R Z2237 u111 111)⟩,(R Z3099 u128 128)⟩,⟨⟨(R u4 Z345 4),Z5404,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1533,Z6742,Z1533,Z1533⟩,Z2465,Z3651⟩,⟨⟨Z595,(R (R Z5542 u29 29) u106 106),Z595,Z595⟩,⟨(R u68 Z1854 68),(R (R Z7000 u64 64) u128 128),(R u68 Z1854 68),(R u68 Z1854 68)⟩,Z2699,Z3881⟩,⟨⟨Z879,Z5866,Z879,Z879⟩,⟨Z2030,(R (R Z7282 u64 64) u128 128),Z2030,Z2030⟩,Z2892,Z4480⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R (R Z5217 u23 23) u27 27) u91 91),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u121 Z1279 121),Z6402,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2276,Z7810,Z2276,Z2276⟩,(R (R Z3208 u125 125) u128 128)⟩,⟨⟨Z384,(R (R (R Z5444 u27 27) u91 91) u106 106),Z384,Z384⟩,⟨(R u65 Z1692 65),Z6787,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R Z2505 u111 111) u128 128),Z3718⟩,⟨⟨(R u14 Z664 14),(R Z5575 u29 29),(R u14 Z664 14),(R u14 Z664 14)⟩,⟨(R u117 (R u109 Z1914 109) 117),Z7066,(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,(R u53 Z2721 53),(R Z4174 u86 86)⟩,⟨⟨(R Z964 u91 91),(R (R Z6026 u64 64) u128 128),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z2062,(R (R Z7394 u64 64) u128 128),Z2062,Z2062⟩,(R u121 Z2933 121),Z4612⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z5258 u23 23) u106 106),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1336,Z6546,Z1336,Z1336⟩,⟨(R (R (R u109 Z2347 109) u111 111) u125 125),(R (R Z7842 u64 64) u128 128),(R (R (R u109 Z2347 109) u111 111) u125 125),(R (R (R u109 Z2347 109) u111 111) u125 125)⟩,Z3415⟩,⟨⟨(R Z487 u78 78),(R (R Z5477 u27 27) u91 91),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R Z1764 u106 106),(R (R Z6868 u64 64) u128 128),(R Z1764 u106 106),(R Z1764 u106 106)⟩,Z2607,Z3782⟩,⟨⟨(R u15 Z709 15),(R Z5715 u106 106),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨Z1961,Z7133,Z1961,Z1961⟩,(R u53 Z2754 53),Z4290⟩,⟨⟨(R u68 Z1002 68),Z6142,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2082,(R (R Z7473 u64 64) u128 128),Z2082,Z2082⟩,(R u57 Z2954 57),(R (R Z5074 u29 29) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5110 u29 29) u86 86),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1088,Z6250,Z1088,Z1088⟩,⟨Z2194,Z7576,Z2194,Z2194⟩,(R (R Z3050 u91 91) u127 127)⟩,⟨⟨(R u15 Z290 15),(R Z5333 u29 29),(R u15 Z290 15),(R u15 Z290 15)⟩,⟨(R (R Z1495 u95 95) u125 125),(R (R (R Z6706 u64 64) u111 111) u128 128),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,(R u15 Z2410 15),Z3566⟩,⟨⟨(R u4 Z564 4),(R Z5523 u29 29),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u4 Z1825 4),Z6917,(R u4 Z1825 4),(R u4 Z1825 4)⟩,Z2670,Z3859⟩,⟨⟨(R u15 Z767 15),(R Z5786 u106 106),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2004,(R (R Z7187 u64 64) u128 128),Z2004,Z2004⟩,(R u63 (R u53 Z2820 53) 63),(R (R Z4363 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z5194 u23 23) u29 29),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u96 Z1213 96),Z6330,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R Z2241 u111 111),(R (R Z7747 u64 64) u128 128),(R Z2241 u111 111),(R Z2241 u111 111)⟩,(R Z3103 u128 128)⟩,⟨⟨(R u4 Z352 4),Z5412,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u96 Z1644 96),(R (R Z6747 u64 64) u128 128),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R Z2475 u64 64),Z3677⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R Z5548 u29 29) u106 106),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u68 Z1862 68),(R (R Z7026 u64 64) u128 128),(R u68 Z1862 68),(R u68 Z1862 68)⟩,Z2704,Z3885⟩,⟨⟨Z899,Z5966,Z899,Z899⟩,⟨Z2035,(R (R Z7292 u64 64) u128 128),Z2035,Z2035⟩,Z2901,Z4506⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z5224 u23 23) u29 29),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1294,Z6442,Z1294,Z1294⟩,⟨(R Z2289 u106 106),(R (R (R Z7816 u64 64) u111 111) u128 128),(R Z2289 u106 106),(R Z2289 u106 106)⟩,Z3333⟩,⟨⟨(R u65 Z421 65),(R (R Z5450 u27 27) u91 91),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1706,(R (R Z6792 u64 64) u128 128),Z1706,Z1706⟩,(R u121 (R u117 Z2538 117) 121),Z3729⟩,⟨⟨(R u14 Z668 14),(R Z5663 u106 106),(R u14 Z668 14),(R u14 Z668 14)⟩,⟨Z1935,Z7075,Z1935,Z1935⟩,(R u117 Z2737 117),(R (R Z4200 u23 23) u29 29)⟩,⟨⟨Z970,Z6054,Z970,Z970⟩,⟨Z2067,(R (R Z7433 u64 64) u128 128),Z2067,Z2067⟩,(R u121 Z2938 121),Z4678⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R Z5271 u23 23) u106 106),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1340,(R (R Z6626 u64 64) u128 128),Z1340,Z1340⟩,⟨(R u14 Z2361 14),(R (R Z7848 u64 64) u128 128),(R u14 Z2361 14),(R u14 Z2361 14)⟩,Z3430⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R Z5489 u27 27) u91 91),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1782,(R (R Z6877 u64 64) u128 128),Z1782,Z1782⟩,Z2611,Z3794⟩,⟨⟨(R u31 (R u15 Z713 15) 31),Z5721,(R u31 (R u15 Z713 15) 31),(R u31 (R u15 Z713 15) 31)⟩,⟨Z1965,Z7148,Z1965,Z1965⟩,(R u53 Z2759 53),Z4306⟩,⟨⟨(R u68 Z1010 68),(R Z6158 u111 111),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u57 Z2093 57),Z7479,(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u121 Z2974 121),(R (R (R (R Z5088 u27 27) u29 29) u86 86) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z5095 u27 27) u86 86) u91 91),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1018,Z6186,Z1018,Z1018⟩,⟨(R u121 (R u109 Z2128 109) 121),(R (R (R Z7487 u64 64) u111 111) u128 128),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,(R Z2998 u106 106)⟩,⟨⟨Z225,(R Z5308 u23 23),Z225,Z225⟩,⟨(R u96 Z1431 96),(R (R Z6650 u64 64) u128 128),(R u96 Z1431 96),(R u96 Z1431 96)⟩,(R u14 Z2366 14),Z3491⟩,⟨⟨(R Z543 u91 91),(R (R Z5495 u27 27) u91 91),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1796,Z6884,Z1796,Z1796⟩,Z2639,Z3806⟩,⟨⟨(R u15 Z718 15),(R Z5755 u106 106),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨Z1973,Z7159,Z1973,Z1973⟩,(R u117 Z2780 117),(R (R Z4334 u27 27) u91 91)⟩⟩,⟨⟨⟨Z35,(R Z5136 u86 86),Z35,Z35⟩,⟨Z1161,Z6278,Z1161,Z1161⟩,⟨Z2212,(R (R Z7666 u64 64) u128 128),Z2212,Z2212⟩,(R Z3075 u64 64)⟩,⟨⟨(R Z332 u79 79),Z5368,(R Z332 u79 79),(R Z332 u79 79)⟩,⟨Z1500,Z6727,Z1500,Z1500⟩,(R u63 (R u15 Z2421 15) 63),Z3633⟩,⟨⟨(R u68 Z581 68),(R Z5530 u29 29),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u4 Z1834 4),(R Z6943 u111 111),(R u4 Z1834 4),(R u4 Z1834 4)⟩,Z2689,Z3873⟩,⟨⟨(R u1 Z817 1),Z5814,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z2022,(R (R Z7226 u64 64) u128 128),Z2022,Z2022⟩,(R u117 Z2845 117),(R Z4386 u29 29)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R (R (R Z5208 u23 23) u27 27) u29 29) u91 91),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u96 Z1226 96),(R (R Z6346 u64 64) u128 128),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2254,(R (R Z7765 u64 64) u128 128),Z2254,Z2254⟩,(R (R Z3181 u61 61) u64 64)⟩,⟨⟨(R u68 Z367 68),(R (R (R Z5424 u27 27) u29 29) u91 91),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),Z6775,(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,Z2493,Z3696⟩,⟨⟨(R u14 Z657 14),(R Z5556 u29 29),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R u117 Z1900 117),Z7038,(R u117 Z1900 117),(R u117 Z1900 117)⟩,Z2710,(R Z4142 u86 86)⟩,⟨⟨(R Z916 u86 86),Z5990,(R Z916 u86 86),(R Z916 u86 86)⟩,⟨Z2052,(R (R Z7342 u64 64) u128 128),Z2052,Z2052⟩,(R Z2909 u128 128),(R Z4578 u106 106)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z5230 u23 23) u29 29),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1313,Z6474,Z1313,Z1313⟩,⟨(R Z2294 u106 106),(R (R Z7829 u64 64) u128 128),(R Z2294 u106 106),(R Z2294 u106 106)⟩,Z3353⟩,⟨⟨(R u65 Z430 65),(R (R Z5462 u27 27) u91 91),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1738,Z6844,Z1738,Z1738⟩,Z2576,Z3761⟩,⟨⟨(R u14 Z675 14),Z5675,(R u14 Z675 14),(R u14 Z675 14)⟩,⟨Z1946,Z7085,Z1946,Z1946⟩,(R u117 Z2744 117),(R Z4219 u23 23)⟩,⟨⟨(R u4 Z982 4),(R (R Z6098 u64 64) u128 128),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2073,Z7461,Z2073,Z2073⟩,Z2946,(R (R (R Z5059 u23 23) u29 29) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5099 u27 27) u86 86) u91 91),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u117 Z1064 117),Z6218,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2151,(R (R Z7511 u64 64) u128 128),Z2151,Z2151⟩,(R u57 Z3002 57)⟩,⟨⟨(R u14 Z248 14),(R (R Z5321 u27 27) u91 91),(R u14 Z248 14),(R u14 Z248 14)⟩,⟨Z1436,(R (R Z6670 u64 64) u128 128),Z1436,Z1436⟩,(R u109 Z2377 109),Z3517⟩,⟨⟨(R u4 Z548 4),(R (R Z5500 u27 27) u91 91),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1808,(R (R Z6900 u64 64) u128 128),Z1808,Z1808⟩,Z2660,Z3828⟩,⟨⟨(R u31 (R u15 Z722 15) 31),(R Z5772 u106 106),(R u31 (R u15 Z722 15) 31),(R u31 (R u15 Z722 15) 31)⟩,⟨Z1977,(R Z7167 u111 111),Z1977,Z1977⟩,(R u117 Z2785 117),(R (R Z4350 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z5154 u86 86) u106 106),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1178,Z6298,Z1178,Z1178⟩,⟨Z2224,(R (R (R Z7686 u64 64) u111 111) u128 128),Z2224,Z2224⟩,Z3093⟩,⟨⟨(R u4 Z339 4),Z5388,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u14 Z1520 14),Z6738,(R u14 Z1520 14),(R u14 Z1520 14)⟩,Z2459,Z3644⟩,⟨⟨(R u68 Z589 68),(R Z5538 u29 29),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u68 Z1848 68),(R (R Z6981 u64 64) u128 128),(R u68 Z1848 68),(R u68 Z1848 68)⟩,Z2696,Z3877⟩,⟨⟨Z859,Z5850,Z859,Z859⟩,⟨(R Z2027 u111 111),(R (R Z7271 u64 64) u128 128),(R Z2027 u111 111),(R Z2027 u111 111)⟩,(R Z2880 u64 64),(R Z4414 u29 29)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R (R Z5213 u23 23) u27 27) u91 91),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u121 Z1268 121),Z6374,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2273,Z7803,Z2273,Z2273⟩,(R (R Z3205 u125 125) u128 128)⟩,⟨⟨(R u68 Z377 68),(R (R (R Z5428 u27 27) u29 29) u91 91),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u1 Z1663 1),Z6781,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R Z2502 u111 111),Z3712⟩,⟨⟨(R u14 Z661 14),(R Z5570 u29 29),(R u14 Z661 14),(R u14 Z661 14)⟩,⟨(R u117 Z1909 117),(R (R Z7052 u64 64) u128 128),(R u117 Z1909 117),(R u117 Z1909 117)⟩,Z2716,(R Z4162 u86 86)⟩,⟨⟨Z944,Z6014,Z944,Z944⟩,⟨Z2058,Z7388,Z2058,Z2058⟩,(R (R u57 Z2929 57) u61 61),Z4600⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z5248 u23 23) u106 106),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1326,Z6514,Z1326,Z1326⟩,⟨(R (R (R u109 Z2344 109) u111 111) u125 125),(R (R Z7836 u64 64) u128 128),(R (R (R u109 Z2344 109) u111 111) u125 125),(R (R (R u109 Z2344 109) u111 111) u125 125)⟩,Z3373⟩,⟨⟨(R u14 Z453 14),(R (R (R Z5471 u27 27) u91 91) u106 106),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨Z1761,Z6861,Z1761,Z1761⟩,Z2597,Z3776⟩,⟨⟨(R u15 Z706 15),Z5695,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1951,(R Z7115 u111 111),Z1951,Z1951⟩,(R u117 Z2751 117),(R (R Z4254 u27 27) u91 91)⟩,⟨⟨(R u4 Z989 4),Z6122,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2079,Z7470,Z2079,Z2079⟩,(R u57 Z2951 57),(R (R Z5068 u23 23) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z5105 u29 29) u86 86) u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1070 u86 86),(R (R Z6230 u64 64) u128 128),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2161,(R (R Z7563 u64 64) u128 128),Z2161,Z2161⟩,(R u121 Z3027 121)⟩,⟨⟨(R (R Z279 u78 78) u86 86),(R Z5328 u29 29),(R (R Z279 u78 78) u86 86),(R (R Z279 u78 78) u86 86)⟩,⟨Z1479,(R (R Z6686 u64 64) u128 128),Z1479,Z1479⟩,(R u63 Z2407 63),Z3546⟩,⟨⟨(R u4 Z557 4),(R (R Z5506 u27 27) u91 91),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1816,Z6907,Z1816,Z1816⟩,Z2666,Z3837⟩,⟨⟨Z758,(R Z5779 u106 106),Z758,Z758⟩,⟨Z1995,Z7173,Z1995,Z1995⟩,(R u53 Z2807 53),(R (R Z4356 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z5176 u86 86),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1182,Z6318,Z1182,Z1182⟩,⟨(R Z2238 u111 111),(R (R (R Z7731 u64 64) u111 111) u128 128),(R Z2238 u111 111),(R Z2238 u111 111)⟩,(R Z3100 u128 128)⟩,⟨⟨(R u4 Z346 4),Z5405,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u96 Z1539 96),Z6744,(R u96 Z1539 96),(R u96 Z1539 96)⟩,Z2467,Z3671⟩,⟨⟨Z599,(R (R Z5544 u29 29) u106 106),Z599,Z599⟩,⟨(R u68 Z1857 68),(R Z7019 u111 111),(R u68 Z1857 68),(R u68 Z1857 68)⟩,Z2700,Z3882⟩,⟨⟨Z882,Z5954,Z882,Z882⟩,⟨Z2032,(R Z7287 u111 111),Z2032,Z2032⟩,Z2895,Z4490⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R (R Z5218 u23 23) u27 27) u91 91),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u121 Z1280 121),Z6418,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2278,(R (R Z7811 u64 64) u128 128),Z2278,Z2278⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R u1 Z389 1),(R (R Z5445 u27 27) u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u65 Z1694 65),Z6788,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R Z2506 u128 128),Z3719⟩,⟨⟨(R u14 Z665 14),(R Z5582 u29 29),(R u14 Z665 14),(R u14 Z665 14)⟩,⟨(R u117 (R u109 Z1917 109) 117),(R (R Z7067 u64 64) u128 128),(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,(R u53 Z2724 53),(R Z4182 u86 86)⟩,⟨⟨Z966,Z6030,Z966,Z966⟩,⟨Z2064,(R (R (R Z7396 u64 64) u111 111) u128 128),Z2064,Z2064⟩,(R u121 Z2934 121),Z4616⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z5261 u23 23),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1337,Z6554,Z1337,Z1337⟩,⟨Z2348,(R Z7843 u111 111),Z2348,Z2348⟩,Z3425⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R Z5478 u27 27) u91 91),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1765,Z6870,Z1765,Z1765⟩,Z2608,Z3784⟩,⟨⟨(R u15 Z710 15),Z5718,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1962,(R Z7134 u111 111),Z1962,Z1962⟩,(R u53 Z2755 53),Z4294⟩,⟨⟨(R u68 Z1004 68),Z6146,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2083,Z7475,Z2083,Z2083⟩,(R u57 Z2955 57),(R Z5077 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5111 u29 29) u86 86),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1090,Z6254,Z1090,Z1090⟩,⟨Z2196,Z7586,Z2196,Z2196⟩,Z3052⟩,⟨⟨(R Z304 u23 23),(R Z5334 u29 29),(R Z304 u23 23),(R Z304 u23 23)⟩,⟨(R (R Z1496 u95 95) u125 125),(R (R Z6710 u64 64) u128 128),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,(R u63 (R u15 Z2411 15) 63),Z3581⟩,⟨⟨(R u4 Z566 4),(R Z5525 u29 29),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u4 Z1827 4),(R (R Z6931 u64 64) u128 128),(R u4 Z1827 4),(R u4 Z1827 4)⟩,Z2671,Z3860⟩,⟨⟨(R u96 Z803 96),Z5800,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z2007,Z7191,Z2007,Z2007⟩,(R u117 Z2833 117),(R (R Z4364 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z5198 u23 23) u106 106),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1215,Z6334,Z1215,Z1215⟩,⟨Z2242,(R (R Z7758 u64 64) u128 128),Z2242,Z2242⟩,(R Z3104 u128 128)⟩,⟨⟨(R u4 Z353 4),(R (R (R Z5419 u27 27) u29 29) u91 91),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u96 Z1646 96),Z6749,(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R Z2477 u64 64),Z3680⟩,⟨⟨(R u14 Z653 14),(R (R Z5549 u29 29) u106 106),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R u68 Z1863 68),(R Z7028 u111 111),(R u68 Z1863 68),(R u68 Z1863 68)⟩,Z2705,(R Z3903 u86 86)⟩,⟨⟨(R Z911 u86 86),Z5970,(R Z911 u86 86),(R Z911 u86 86)⟩,⟨Z2038,Z7302,Z2038,Z2038⟩,Z2904,(R Z4516 u106 106)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R (R Z5225 u23 23) u29 29) u106 106),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1299,(R (R Z6446 u64 64) u128 128),Z1299,Z1299⟩,⟨(R Z2290 u106 106),(R (R Z7817 u64 64) u128 128),(R Z2290 u106 106),(R Z2290 u106 106)⟩,Z3337⟩,⟨⟨(R u65 Z422 65),(R (R Z5452 u27 27) u91 91),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1712,Z6796,Z1712,Z1712⟩,(R u121 (R u117 Z2544 117) 121),Z3756⟩,⟨⟨(R u14 Z669 14),(R Z5665 u106 106),(R u14 Z669 14),(R u14 Z669 14)⟩,⟨Z1937,Z7076,Z1937,Z1937⟩,(R u117 Z2738 117),(R Z4211 u23 23)⟩,⟨⟨(R u4 Z973 4),Z6074,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2068,(R (R Z7443 u64 64) u128 128),Z2068,Z2068⟩,(R u121 Z2942 121),Z4686⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R Z5273 u23 23) u106 106),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1394,Z6630,Z1394,Z1394⟩,⟨Z2362,(R (R (R Z7850 u64 64) u111 111) u128 128),Z2362,Z2362⟩,Z3452⟩,⟨⟨Z493,(R (R Z5490 u27 27) u91 91),Z493,Z493⟩,⟨Z1787,(R Z6878 u111 111),Z1787,Z1787⟩,Z2613,Z3795⟩,⟨⟨(R u15 Z714 15),Z5723,(R u15 Z714 15),(R u15 Z714 15)⟩,⟨Z1966,(R Z7149 u111 111),Z1966,Z1966⟩,(R u53 Z2760 53),(R (R (R Z4314 u27 27) u29 29) u91 91)⟩,⟨⟨(R u68 Z1012 68),Z6162,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u121 (R u109 Z2121 109) 121),(R Z7480 u111 111),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,(R u121 Z2976 121),(R (R (R Z5090 u27 27) u86 86) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z5096 u27 27) u86 86) u91 91),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1023,Z6206,Z1023,Z1023⟩,⟨Z2138,(R (R Z7488 u64 64) u128 128),Z2138,Z2138⟩,Z2999⟩,⟨⟨Z228,(R (R (R Z5313 u27 27) u29 29) u91 91),Z228,Z228⟩,⟨(R u96 Z1432 96),Z6654,(R u96 Z1432 96),(R u96 Z1432 96)⟩,(R u14 Z2367 14),Z3496⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R (R Z5496 u27 27) u91 91),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1797,Z6886,Z1797,Z1797⟩,Z2645,Z3823⟩,⟨⟨(R u31 (R u15 Z719 15) 31),(R Z5756 u106 106),(R u31 (R u15 Z719 15) 31),(R u31 (R u15 Z719 15) 31)⟩,⟨Z1974,(R (R Z7162 u64 64) u128 128),Z1974,Z1974⟩,(R u117 Z2781 117),(R (R Z4342 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z5138 u86 86) u106 106),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1165,(R Z6282 u111 111),Z1165,Z1165⟩,⟨Z2217,(R (R Z7677 u64 64) u128 128),Z2217,Z2217⟩,Z3086⟩,⟨⟨(R Z333 u79 79),Z5371,(R Z333 u79 79),(R Z333 u79 79)⟩,⟨(R u14 Z1517 14),(R (R Z6730 u64 64) u128 128),(R u14 Z1517 14),(R u14 Z1517 14)⟩,Z2454,Z3635⟩,⟨⟨(R u68 Z583 68),(R (R Z5532 u29 29) u106 106),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u4 Z1836 4),(R (R Z6945 u64 64) u128 128),(R u4 Z1836 4),(R u4 Z1836 4)⟩,Z2690,Z3874⟩,⟨⟨(R u65 Z840 65),Z5838,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z2024 u111 111),(R (R Z7237 u64 64) u128 128),(R Z2024 u111 111),(R Z2024 u111 111)⟩,(R u117 Z2848 117),(R Z4398 u29 29)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R (R Z5210 u23 23) u27 27) u91 91),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u96 Z1228 96),Z6350,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2258,(R (R (R Z7767 u64 64) u111 111) u128 128),Z2258,Z2258⟩,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R u68 Z371 68),(R (R (R Z5425 u27 27) u29 29) u91 91),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R (R u96 (R Z1656 u95 95) 96) u128 128),(R Z6776 u111 111),(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R u96 (R Z1656 u95 95) 96) u128 128)⟩,Z2495,Z3707⟩,⟨⟨(R u14 Z658 14),(R Z5557 u29 29),(R u14 Z658 14),(R u14 Z658 14)⟩,⟨(R u117 Z1903 117),Z7042,(R u117 Z1903 117),(R u117 Z1903 117)⟩,Z2713,(R Z4146 u86 86)⟩,⟨⟨Z917,Z6002,Z917,Z917⟩,⟨Z2053,(R Z7359 u111 111),Z2053,Z2053⟩,(R Z2910 u128 128),(R Z4582 u106 106)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z5231 u23 23) u29 29),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1315,Z6486,Z1315,Z1315⟩,⟨(R u109 Z2328 109),(R (R (R Z7831 u64 64) u111 111) u128 128),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3355⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5466 u27 27) u91 91) u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1744,(R Z6845 u111 111),Z1744,Z1744⟩,Z2581,Z3762⟩,⟨⟨(R u14 Z676 14),Z5677,(R u14 Z676 14),(R u14 Z676 14)⟩,⟨Z1948,Z7091,Z1948,Z1948⟩,(R u117 Z2745 117),(R Z4220 u23 23)⟩,⟨⟨(R u4 Z984 4),Z6106,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2076,Z7466,Z2076,Z2076⟩,(R u57 Z2947 57),(R (R Z5062 u23 23) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z5100 u27 27) u86 86) u91 91),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u117 Z1065 117),(R Z6221 u111 111),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2154,Z7520,Z2154,Z2154⟩,(R u63 (R u57 Z3010 57) 63)⟩,⟨⟨Z251,(R (R Z5323 u27 27) u91 91),Z251,Z251⟩,⟨(R u96 Z1438 96),Z6674,(R u96 Z1438 96),(R u96 Z1438 96)⟩,(R u109 Z2382 109),Z3530⟩,⟨⟨(R u4 Z551 4),(R (R Z5501 u27 27) u91 91),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1813,Z6901,Z1813,Z1813⟩,Z2661,Z3829⟩,⟨⟨(R u15 Z723 15),(R Z5774 u106 106),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨Z1982,(R (R Z7169 u64 64) u128 128),Z1982,Z1982⟩,(R u117 Z2787 117),(R (R Z4353 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z5155 u86 86) u106 106),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1179 u95 95),Z6302,(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z2225,(R (R Z7722 u64 64) u128 128),Z2225,Z2225⟩,Z3094⟩,⟨⟨(R u4 Z340 4),Z5401,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u96 Z1527 96),Z6740,(R u96 Z1527 96),(R u96 Z1527 96)⟩,Z2461,Z3645⟩,⟨⟨(R u68 Z590 68),(R Z5539 u29 29),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u68 Z1851 68),(R (R Z6991 u64 64) u128 128),(R u68 Z1851 68),(R u68 Z1851 68)⟩,Z2697,Z3878⟩,⟨⟨Z864,Z5855,Z864,Z864⟩,⟨(R Z2028 u111 111),(R Z7275 u111 111),(R Z2028 u111 111),(R Z2028 u111 111)⟩,(R Z2881 u64 64),Z4472⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R (R Z5215 u23 23) u27 27) u91 91),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u121 Z1270 121),Z6394,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2274,Z7806,Z2274,Z2274⟩,(R (R Z3206 u125 125) u128 128)⟩,⟨⟨(R u68 Z378 68),(R (R (R Z5429 u27 27) u29 29) u91 91),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u1 Z1666 1),Z6783,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R Z2503 u111 111) u128 128),Z3713⟩,⟨⟨(R u14 Z662 14),(R Z5573 u29 29),(R u14 Z662 14),(R u14 Z662 14)⟩,⟨(R u117 (R u109 Z1911 109) 117),Z7064,(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,Z2717,(R Z4166 u86 86)⟩,⟨⟨Z947,(R Z6018 u111 111),Z947,Z947⟩,⟨Z2059,(R (R Z7391 u64 64) u128 128),Z2059,Z2059⟩,(R u121 Z2930 121),Z4604⟩⟩,⟨⟨⟨(R u1 Z181 1),(R Z5252 u23 23),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1328,(R (R Z6530 u64 64) u128 128),Z1328,Z1328⟩,⟨(R (R (R u109 Z2345 109) u111 111) u125 125),(R (R Z7839 u64 64) u128 128),(R (R (R u109 Z2345 109) u111 111) u125 125),(R (R (R u109 Z2345 109) u111 111) u125 125)⟩,Z3375⟩,⟨⟨(R u14 Z459 14),(R (R Z5474 u27 27) u91 91),(R u14 Z459 14),(R u14 Z459 14)⟩,⟨(R Z1762 u106 106),(R (R Z6862 u64 64) u128 128),(R Z1762 u106 106),(R Z1762 u106 106)⟩,Z2598,Z3778⟩,⟨⟨(R u15 Z707 15),Z5699,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1952,(R (R Z7117 u64 64) u128 128),Z1952,Z1952⟩,(R (R u117 Z2752 117) u125 125),(R Z4258 u29 29)⟩,⟨⟨(R u4 Z990 4),Z6126,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2080,(R Z7471 u111 111),Z2080,Z2080⟩,(R u57 Z2952 57),(R (R Z5071 u23 23) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5106 u29 29) u86 86),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1082,Z6234,Z1082,Z1082⟩,⟨Z2162,(R (R (R Z7565 u64 64) u111 111) u128 128),Z2162,Z2162⟩,(R u121 Z3028 121)⟩,⟨⟨(R (R Z280 u78 78) u86 86),(R (R Z5330 u29 29) u106 106),(R (R Z280 u78 78) u86 86),(R (R Z280 u78 78) u86 86)⟩,⟨Z1481,(R (R Z6698 u64 64) u128 128),Z1481,Z1481⟩,(R u15 Z2408 15),Z3547⟩,⟨⟨(R u4 Z560 4),(R Z5521 u29 29),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1817,(R Z6914 u111 111),Z1817,Z1817⟩,Z2667,Z3854⟩,⟨⟨(R u15 (R u14 Z762 14) 15),(R Z5780 u106 106),(R u15 (R u14 Z762 14) 15),(R u15 (R u14 Z762 14) 15)⟩,⟨Z1998,Z7178,Z1998,Z1998⟩,(R u63 (R u53 Z2808 53) 63),(R (R Z4358 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z5184 u86 86),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R (R Z1203 u23 23) u32 32),Z6322,(R (R Z1203 u23 23) u32 32),(R (R Z1203 u23 23) u32 32)⟩,⟨Z2239,(R Z7745 u111 111),Z2239,Z2239⟩,(R Z3101 u128 128)⟩,⟨⟨(R u4 Z347 4),Z5408,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R (R Z1551 u78 78) u86 86),(R Z6745 u111 111),(R (R Z1551 u78 78) u86 86),(R (R Z1551 u78 78) u86 86)⟩,Z2469,Z3674⟩,⟨⟨(R u109 Z644 109),(R (R Z5545 u29 29) u106 106),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u68 Z1859 68),(R (R Z7021 u64 64) u128 128),(R u68 Z1859 68),(R u68 Z1859 68)⟩,Z2701,Z3883⟩,⟨⟨Z887,Z5958,Z887,Z887⟩,⟨Z2033,(R (R Z7289 u64 64) u128 128),Z2033,Z2033⟩,Z2897,Z4498⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R (R Z5219 u23 23) u27 27) u91 91),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R Z1282 u91 91),Z6422,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2285,(R Z7812 u111 111),Z2285,Z2285⟩,Z3317⟩,⟨⟨(R u65 Z415 65),(R (R Z5447 u27 27) u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u65 Z1698 65),Z6789,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u57 (R u53 Z2512 53) 57),Z3725⟩,⟨⟨(R u14 Z666 14),(R Z5584 u29 29),(R u14 Z666 14),(R u14 Z666 14)⟩,⟨Z1924,Z7071,Z1924,Z1924⟩,(R u53 Z2735 53),(R (R (R Z4194 u23 23) u27 27) u91 91)⟩,⟨⟨(R Z967 u91 91),Z6034,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z2065,(R (R Z7397 u64 64) u128 128),Z2065,Z2065⟩,(R u121 Z2936 121),Z4668⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z5264 u23 23),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1338,(R (R Z6566 u64 64) u128 128),Z1338,Z1338⟩,⟨Z2359,(R (R Z7845 u64 64) u128 128),Z2359,Z2359⟩,Z3427⟩,⟨⟨(R Z490 u106 106),(R (R Z5479 u27 27) u91 91),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1773,(R (R Z6873 u64 64) u128 128),Z1773,Z1773⟩,Z2609,Z3786⟩,⟨⟨(R u31 (R u15 Z711 15) 31),Z5719,(R u31 (R u15 Z711 15) 31),(R u31 (R u15 Z711 15) 31)⟩,⟨Z1963,(R (R Z7136 u64 64) u128 128),Z1963,Z1963⟩,(R u53 Z2757 53),Z4298⟩,⟨⟨(R u68 Z1006 68),Z6150,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u57 Z2086 57),(R Z7476 u111 111),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z2956 57),(R Z5079 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5112 u29 29) u86 86),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1093,Z6266,Z1093,Z1093⟩,⟨Z2198,(R (R Z7629 u64 64) u128 128),Z2198,Z2198⟩,Z3072⟩,⟨⟨Z323,(R Z5336 u29 29),Z323,Z323⟩,⟨(R (R Z1497 u95 95) u125 125),Z6713,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,(R u63 Z2418 63),Z3585⟩,⟨⟨(R u68 Z574 68),(R Z5526 u29 29),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u4 Z1828 4),Z6934,(R u4 Z1828 4),(R u4 Z1828 4)⟩,Z2677,Z3861⟩,⟨⟨(R u96 Z804 96),Z5802,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z2010,Z7198,Z2010,Z2010⟩,(R u117 Z2835 117),(R Z4374 u29 29)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z5201 u23 23),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u96 Z1216 96),(R Z6337 u111 111),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2243,(R Z7760 u111 111),Z2243,Z2243⟩,Z3158⟩,⟨⟨(R u68 Z361 68),(R (R (R Z5420 u27 27) u29 29) u91 91),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u96 Z1649 96),Z6760,(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R Z2478 u64 64),Z3684⟩,⟨⟨(R u14 Z654 14),(R Z5552 u29 29),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R u68 Z1864 68),(R (R Z7033 u64 64) u128 128),(R u68 Z1864 68),(R u68 Z1864 68)⟩,Z2706,(R Z4126 u86 86)⟩,⟨⟨(R Z913 u86 86),Z5974,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z2044,Z7303,Z2044,Z2044⟩,(R Z2906 u128 128),Z4520⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z5226 u23 23) u29 29),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1300,Z6462,Z1300,Z1300⟩,⟨(R Z2291 u106 106),(R (R Z7822 u64 64) u128 128),(R Z2291 u106 106),(R Z2291 u106 106)⟩,Z3341⟩,⟨⟨(R u65 Z424 65),(R (R Z5457 u27 27) u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1729,(R (R Z6805 u64 64) u128 128),Z1729,Z1729⟩,(R u121 (R u117 Z2550 117) 121),Z3758⟩,⟨⟨(R u14 Z670 14),(R Z5669 u106 106),(R u14 Z670 14),(R u14 Z670 14)⟩,⟨Z1939,Z7078,Z1939,Z1939⟩,(R u117 Z2740 117),(R Z4212 u23 23)⟩,⟨⟨(R u4 Z976 4),Z6078,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2070,Z7449,Z2070,Z2070⟩,(R u121 Z2943 121),Z4702⟩⟩,⟨⟨⟨(R u65 Z214 65),(R (R Z5275 u23 23) u106 106),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R (R Z1415 u27 27) u32 32),Z6634,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨(R u14 Z2363 14),(R (R Z7851 u64 64) u128 128),(R u14 Z2363 14),(R u14 Z2363 14)⟩,Z3454⟩,⟨⟨(R Z517 u27 27),(R (R Z5491 u27 27) u91 91),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1789,(R (R Z6880 u64 64) u128 128),Z1789,Z1789⟩,Z2623,Z3799⟩,⟨⟨(R u31 (R u15 Z715 15) 31),Z5740,(R u31 (R u15 Z715 15) 31),(R u31 (R u15 Z715 15) 31)⟩,⟨Z1968,(R (R Z7151 u64 64) u128 128),Z1968,Z1968⟩,(R u53 Z2761 53),(R (R Z4322 u27 27) u91 91)⟩,⟨⟨(R u68 Z1013 68),(R (R Z6165 u64 64) u128 128),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u121 Z2123 121),(R (R Z7482 u64 64) u128 128),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z2977 121),(R (R (R Z5091 u27 27) u86 86) u91 91)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22254 ok22254)
