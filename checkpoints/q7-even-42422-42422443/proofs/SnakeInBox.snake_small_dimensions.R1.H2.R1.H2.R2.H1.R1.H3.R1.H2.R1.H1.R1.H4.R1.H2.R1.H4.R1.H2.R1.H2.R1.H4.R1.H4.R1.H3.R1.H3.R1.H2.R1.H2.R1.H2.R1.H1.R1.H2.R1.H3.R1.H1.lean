import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s30717 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3490139) (lf 7674593222366639472676) (lf 90117)) (node (lf 88255274414891845003001860) (lf 12214829110) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1613893) (lf 1035945568885194830) (lf 1613893) (lf 1613893)) (node (lf 811051) (lf 5903651734897633214476) (lf 811051) (lf 811051))) (node (node (lf 1646737) (lf 1144008871808172039) (lf 1153040264211398712) (lf 1646737)) (node (lf 103915728511141) (lf 1015928) (lf 103915728511141) (lf 103915728511141)) (node (lf 44535523139655) (lf 1144046255204073562) (lf 44535523139655) (lf 44535523139655)) (node (lf 9445818464106941382832) (lf 1153011674090078222) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 3422773267) (lf 131950455947342) (lf 3422773267) (lf 3422773267)) (node (lf 9002839869819446395028) (lf 100061195894838) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1777753) (lf 1022435872601735188) (lf 1777753) (lf 1777753)) (node (lf 14093884496544902398014) (lf 1153043560330412052) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10805797013) (lf 11543740460) (lf 10805797013) (lf 10805797013)) (node (lf 9224227824150620029098) (lf 8486466146488078221370) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 13134568226422340206628) (lf 1130525564072607792) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3424565) (lf 8191147086930162090010) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1597573) (lf 3506535) (lf 8191147093527231856678) (lf 1597573)) (node (lf 10847144912192706764806) (lf 737356) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 56630151028807) (lf 131949717749838) (lf 56630151028807) (lf 56630151028807)) (node (lf 7584194661) (lf 1153024868095590412) (lf 7584194661) (lf 7584194661))) (node (node (lf 13624270987) (lf 737285) (lf 1153040264614051902) (lf 13624270987)) (node (lf 7583703081) (lf 8412553066105004310580) (lf 7583703081) (lf 7583703081)) (node (lf 16174948553) (lf 1144040757646032998) (lf 16174948553) (lf 16174948553)) (node (lf 2023603) (lf 7969840194643703595022) (lf 2023603) (lf 2023603))) (node (node (lf 10182981059645284720644) (lf 139646433132551) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 101717107859607) (lf 1080963973643927606) (lf 101717107859607) (lf 101717107859607)) (node (lf 1826911) (lf 1022413882771505178) (lf 1826911) (lf 1826911)) (node (lf 3162371) (lf 8191075027137100775446) (lf 3162371) (lf 3162371))) (node (node (lf 12684796045) (lf 837764097012875308) (lf 12684796045) (lf 12684796045)) (node (lf 11658900734477227950124) (lf 117653516173388) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 65427989127239) (lf 1022421581634715708) (lf 65427989127239) (lf 65427989127239)) (node (lf 3408193) (lf 1153049058291286042) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1155205) (lf 3252619) (lf 7674692308155511570480) (lf 1155205)) (node (lf 7046897705) (lf 14362001492) (lf 7046897705) (lf 7046897705)) (node (lf 4899528773) (lf 8322236500) (lf 4899528773) (lf 4899528773)) (node (lf 7584211023) (lf 6936651389728249266190) (lf 7584211023) (lf 7584211023))) (node (node (lf 79174434898054) (lf 1015815) (lf 1153043564893814872) (lf 79174434898054)) (node (lf 3959840803) (lf 963869282075836468) (lf 3959840803) (lf 3959840803)) (node (lf 1531272257522515988) (lf 1022424876948422668) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 7986798679) (lf 8560289127390813863950) (lf 7986798679) (lf 7986798679))) (node (node (lf 963870385950048390) (lf 1080989262411497479) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1515577) (lf 9371981917422762115126) (lf 1515577) (lf 1515577)) (node (lf 2105567) (lf 1022420480244023328) (lf 2105567) (lf 2105567)) (node (lf 3244301) (lf 8191183113528157863958) (lf 3244301) (lf 3244301))) (node (node (lf 4228079639) (lf 963864884297777196) (lf 4228079639) (lf 4228079639)) (node (lf 8523341879) (lf 1035945568885194828) (lf 8523341879) (lf 8523341879)) (node (lf 1908841) (lf 1022431477776384068) (lf 1908841) (lf 1908841)) (node (lf 3342663) (lf 8191147090228696973344) (lf 3342663) (lf 3342663)))) (node (node (node (lf 335889) (lf 3359103) (lf 7010609525898806263864) (lf 335889)) (node (lf 11611234467) (lf 16107044954) (lf 11611234467) (lf 11611234467)) (node (lf 15638012101) (lf 139646433460308) (lf 15638012101) (lf 15638012101)) (node (lf 141303419363505) (lf 8191048001141289992206) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10805715087) (lf 1144014369970962486) (lf 10805715087) (lf 10805715087)) (node (lf 33538661720085) (lf 8855473082258443518004) (lf 33538661720085) (lf 33538661720085)) (node (lf 122610110881991) (lf 1022424877082640398) (lf 122610110881991) (lf 122610110881991)) (node (lf 1693419987324829752) (lf 1153009475469443092) (lf 1693419987324829752) (lf 1693419987324829752))) (node (node (lf 10805780629) (lf 139646433427463) (lf 10805780629) (lf 10805780629)) (node (lf 101717040857240) (lf 102260219166778) (lf 101717040857240) (lf 101717040857240)) (node (lf 17248755873) (lf 1044959919126413348) (lf 17248755873) (lf 17248755873)) (node (lf 3457315) (lf 8560289131788860375062) (lf 3457315) (lf 3457315))) (node (node (lf 2617548835) (lf 12080332852) (lf 2617548835) (lf 2617548835)) (node (lf 3825606689) (lf 126451891093580) (lf 3825606689) (lf 3825606689)) (node (lf 132506789404841) (lf 140751984681048) (lf 132506789404841) (lf 132506789404841)) (node (lf 3490133) (lf 8560145022098342395936) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 155655) (lf 3318163) (lf 8560081973902582349860) (lf 155655)) (node (lf 99517413531813) (lf 12482936890) (lf 99517413531813) (lf 99517413531813)) (node (lf 55531042054213) (lf 126450683035726) (lf 55531042054213) (lf 55531042054213)) (node (lf 1941731) (lf 6789122472035066576908) (lf 1941731) (lf 1941731))) (node (node (lf 7379454317793767374980) (lf 12214902838) (lf 1153025970828460092) (lf 7379454317793767374980)) (node (lf 103915460010125) (lf 819754093328646196) (lf 103915460010125) (lf 103915460010125)) (node (lf 52232238784527) (lf 1035953266674679908) (lf 52232238784527) (lf 52232238784527)) (node (lf 974899) (lf 8191102044336818536462) (lf 974899) (lf 974899))) (node (node (lf 14161191059) (lf 139647037456462) (lf 14161191059) (lf 14161191059)) (node (lf 31339772796967) (lf 1080963973643862070) (lf 31339772796967) (lf 31339772796967)) (node (lf 12691760790363645214744) (lf 1022405086409916438) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 141304358887615) (lf 6789095455934860443670) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 10403094669) (lf 810742496966901804) (lf 10403094669) (lf 10403094669)) (node (lf 9224227823600260169882) (lf 1035930175722438714) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 134705812644037) (lf 846777891659677752) (lf 134705812644037) (lf 134705812644037)) (node (lf 3522871) (lf 1153022670011826202) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1597575) (lf 3457387) (lf 1153024869840420902) (lf 1597575)) (node (lf 1035927981128999046) (lf 983116) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 98530627489893313900199942) (lf 139646433460302) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8389501029) (lf 5534689832924518449166) (lf 8389501029) (lf 8389501029))) (node (node (lf 1155085) (lf 15301910628) (lf 1153043563551637572) (lf 1155085)) (node (lf 132503030833297) (lf 98961684267060) (lf 132503030833297) (lf 132503030833297)) (node (lf 5839167571) (lf 139646433460344) (lf 5839167571) (lf 5839167571)) (node (lf 1728691) (lf 8191210130727875624974) (lf 1728691) (lf 1728691))) (node (node (lf 1237015) (lf 1026938371845161046) (lf 1237015) (lf 1237015)) (node (lf 105015642841239) (lf 963870381855916086) (lf 105015642841239) (lf 105015642841239)) (node (lf 69825364451407) (lf 1130507970409906202) (lf 69825364451407) (lf 69825364451407)) (node (lf 3416479) (lf 8191093041535610290198) (lf 3416479) (lf 3416479))) (node (node (lf 846764701211852940) (lf 94564040409132) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 12685058221) (lf 131948912164940) (lf 12685058221) (lf 12685058221)) (node (lf 108203214782563297027211302) (lf 1022435875286089788) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3359043) (lf 7674584212968361459744) (lf 3359043) (lf 3359043)))) (node (node (node (lf 1105927) (lf 3424633) (lf 1153024870511509552) (lf 1105927)) (node (lf 15637749927) (lf 16107044948) (lf 15637749927) (lf 15637749927)) (node (lf 5436416069) (lf 125352379449428) (lf 5436416069) (lf 5436416069)) (node (lf 16175194343) (lf 7969669057857863204878) (lf 16175194343) (lf 16175194343))) (node (node (lf 1187857) (lf 98961684070407) (lf 1187857) (lf 1187857)) (node (lf 12148170899) (lf 1144013269855010868) (lf 12148170899) (lf 12148170899)) (node (lf 48934106587207) (lf 1044959917515800588) (lf 48934106587207) (lf 48934106587207)) (node (lf 17114783975) (lf 7969669061156398088212) (lf 17114783975) (lf 17114783975))) (node (node (lf 3825410071) (lf 125353386279012) (lf 3825410071) (lf 3825410071)) (node (lf 8120639543) (lf 1144014369366933558) (lf 8120639543) (lf 8120639543)) (node (lf 14967054497) (lf 1022424878290599968) (lf 14967054497) (lf 14967054497)) (node (lf 3244303) (lf 8560136009401529499670) (lf 3244303) (lf 3244303))) (node (node (lf 6375858203) (lf 1080958476085837868) (lf 6375858203) (lf 6375858203)) (node (lf 139650796044470) (lf 125351037190220) (lf 139650796044470) (lf 139650796044470)) (node (lf 66527500755017) (lf 140752723673156) (lf 66527500755017) (lf 66527500755017)) (node (lf 3490125) (lf 7231952427191074488352) (lf 3490125) (lf 3490125)))) (node (node (node (lf 598057) (lf 3473791) (lf 1153024871048380472) (lf 598057)) (node (lf 12550758539) (lf 126459138850916) (lf 12550758539) (lf 12550758539)) (node (lf 8560262142083443769540) (lf 1144031961552732246) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 132507057856689) (lf 6789122473134578204686) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 11879456909) (lf 1144016568389681159) (lf 11879456909) (lf 11879456909)) (node (lf 11363464594523139899412) (lf 1080962874937835572) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 135804250415255) (lf 1022439170734014478) (lf 135804250415255) (lf 135804250415255)) (node (lf 1007675) (lf 6936804515414115024916) (lf 1007675) (lf 1007675))) (node (node (lf 14563942553) (lf 98967589650476) (lf 14563942553) (lf 14563942553)) (node (lf 1531963) (lf 1080966172667134010) (lf 1531963) (lf 1531963)) (node (lf 843875) (lf 1022424878693253158) (lf 843875) (lf 843875)) (node (lf 3260709) (lf 6789122479731647971354) (lf 3260709) (lf 3260709))) (node (node (lf 11476967587) (lf 12080611380) (lf 11476967587) (lf 11476967587)) (node (lf 1441185969377509408) (lf 131949717749836) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 1049465172316979368) (lf 140753059471464) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3473751) (lf 8191246169420499304480) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 548875) (lf 3424613) (lf 8191201135623248773156) (lf 548875)) (node (lf 8412526037914533249156) (lf 126456320278586) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 97926681115941660810297348) (lf 139646433181774) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1958091) (lf 7010501415318493364236) (lf 1958091) (lf 1958091))) (node (node (lf 2885787659) (lf 1105996) (lf 1153035866433257532) (lf 2885787659)) (node (lf 8707709976289488486540) (lf 819754094268170292) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1712209) (lf 9372026978707803340900) (lf 1712209) (lf 1712209)) (node (lf 2023669) (lf 7010555459613533536270) (lf 2023669) (lf 2023669))) (node (node (lf 12013756563) (lf 9060434004) (lf 12013756563) (lf 12013756563)) (node (lf 34638307581975) (lf 963870381587415094) (lf 34638307581975) (lf 34638307581975)) (node (lf 14564384969) (lf 1022425977131155478) (lf 14564384969) (lf 14564384969)) (node (lf 140203773386943) (lf 8191048005539336503318) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1269901) (lf 819749695282135084) (lf 1269901) (lf 1269901)) (node (lf 8389107771) (lf 1026922977944174650) (lf 8389107771) (lf 8389107771)) (node (lf 9003074085041039229124) (lf 1022424879901212728) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3440955) (lf 7969849208440028119066) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1335443) (lf 3457393) (lf 1153035864956862502) (lf 1335443)) (node (lf 3288670247) (lf 14362001486) (lf 3288670247) (lf 3288670247)) (node (lf 127008023060679) (lf 1080981565829988436) (lf 127008023060679) (lf 127008023060679)) (node (lf 8389500973) (lf 6936642382528994508814) (lf 8389500973) (lf 8389500973))) (node (node (lf 9887797121270329483268) (lf 16107044869) (lf 1153040265150922822) (lf 9887797121270329483268)) (node (lf 131953274978448) (lf 98964368621620) (lf 131953274978448) (lf 131953274978448)) (node (lf 6107586627) (lf 1022401787203895308) (lf 6107586627) (lf 6107586627)) (node (lf 2023543) (lf 8191246159524894654478) (lf 2023543) (lf 2023543))) (node (node (lf 100615582834835) (lf 117656804884566) (lf 100615582834835) (lf 100615582834835)) (node (lf 135802505322647) (lf 1080963973643976758) (lf 135802505322647) (lf 135802505322647)) (node (lf 6376054863) (lf 1022439171539320858) (lf 6376054863) (lf 6376054863)) (node (lf 3178761) (lf 6936768487716607623190) (lf 3178761) (lf 3178761))) (node (node (lf 6375612443) (lf 963864884029276204) (lf 6375612443) (lf 6375612443)) (node (lf 516155) (lf 117653516222540) (lf 516155) (lf 516155)) (node (lf 128108608413863) (lf 140752723607612) (lf 128108608413863) (lf 128108608413863)) (node (lf 3227973) (lf 8560036935707285307424) (lf 3227973) (lf 3227973)))) (node (node (node (lf 581639) (lf 3219847) (lf 1153030368069730352) (lf 581639)) (node (lf 12416589993) (lf 14362034262) (lf 12416589993) (lf 12416589993)) (node (lf 7047094345) (lf 126451891093588) (lf 7047094345) (lf 7047094345)) (node (lf 62129856913489) (lf 5903651735997144842254) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 5435957263) (lf 1144013269854748677) (lf 5435957263) (lf 5435957263)) (node (lf 12550824083) (lf 1080962874132348980) (lf 12550824083) (lf 12550824083)) (node (lf 52232775720983) (lf 1022405085873045518) (lf 52232775720983) (lf 52232775720983)) (node (lf 16577781943) (lf 6051252713483388846100) (lf 16577781943) (lf 16577781943))) (node (node (lf 5972893717) (lf 126452897874022) (lf 5972893717) (lf 5972893717)) (node (lf 66524279119913) (lf 963872580610654266) (lf 66524279119913) (lf 66524279119913)) (node (lf 1777873) (lf 1130525562998865952) (lf 1777873) (lf 1777873)) (node (lf 3277077) (lf 1153025968278323222) (lf 3277077) (lf 3277077))) (node (node (lf 6375858191) (lf 94566322470956) (lf 6375858191) (lf 6375858191)) (node (lf 4228358193) (lf 8322236492) (lf 4228358193) (lf 4228358193)) (node (lf 66527500738601) (lf 1044959921408114758) (lf 66527500738601) (lf 66527500738601)) (node (lf 3490127) (lf 8560118000500578123808) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1384583) (lf 11543814188) (lf 7674728341350577111096) (lf 1384583)) (node (lf 24741897609229) (lf 139653278580836) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107553867) (lf 1144031961552978006) (lf 6107553867) (lf 6107553867)) (node (lf 141303419314385) (lf 7674566188674247294990) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 14027202705) (lf 9060433996) (lf 14027202705) (lf 14027202705)) (node (lf 103916265447573) (lf 837769591349788726) (lf 103916265447573) (lf 103916265447573)) (node (lf 135804653068439) (lf 1022401787740766228) (lf 135804653068439) (lf 135804653068439)) (node (lf 1711436586065690684) (lf 8191201126827155750932) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 3959644179) (lf 11543363628) (lf 3959644179) (lf 3959644179)) (node (lf 94905178124558541550665754) (lf 963872580610719802) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1892579) (lf 140752723427366) (lf 1892579) (lf 1892579)) (node (lf 3227943) (lf 8191075029336124031002) (lf 3227943) (lf 3227943))) (node (node (lf 8338730055520019054755) (lf 12214452278) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 97322144410151951708749891) (lf 139646433460300) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 893027) (lf 7674485122781442850828) (lf 893027) (lf 893027)) (node (lf 3211609) (lf 8560226086891635212320) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359079) (lf 1153035864822644772) (lf 77978150488493595035746308)) (node (lf 56628540153895) (lf 139650460008506) (lf 56628540153895) (lf 56628540153895)) (node (lf 1026930679425286276) (lf 126451891093582) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 2056363) (lf 8191147079233580695564) (lf 2056363) (lf 2056363))) (node (node (lf 11476770955) (lf 1105998) (lf 1153049060572987452) (lf 11476770955)) (node (lf 3288703017) (lf 837768491972378676) (lf 3288703017) (lf 3288703017)) (node (lf 12396576851988690042896) (lf 1080990362728530022) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2007219) (lf 7010591488410552565774) (lf 2007219) (lf 2007219))) (node (node (lf 46732801122323) (lf 8322187269) (lf 46732801122323) (lf 46732801122323)) (node (lf 101717107957911) (lf 100063880265782) (lf 101717107957911) (lf 101717107957911)) (node (lf 12765696389844703002650) (lf 1130525562327777302) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 9445881521099197104318) (lf 6789122477532624715798) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1319061) (lf 837764094328520748) (lf 1319061) (lf 1319061)) (node (lf 4094074925) (lf 102262903865402) (lf 4094074925) (lf 4094074925)) (node (lf 9003074083391570215076) (lf 1044959920468590648) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3277117) (lf 1153035864151556122) (lf 3277117) (lf 3277117)))) (node (node (node (lf 106501) (lf 3424627) (lf 1153022671488221232) (lf 106501)) (node (lf 3825541157) (lf 16107044942) (lf 3825541157) (lf 3825541157)) (node (lf 8486466154191170060422) (lf 125351037190228) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906676909) (lf 5682272792713718054926) (lf 15906676909) (lf 15906676909))) (node (node (lf 774698310208405636) (lf 1089656) (lf 1153040265822011472) (lf 774698310208405636)) (node (lf 3959857203) (lf 1035926877187457076) (lf 3959857203) (lf 3959857203)) (node (lf 117661905731730) (lf 1022413881831981068) (lf 117661905731730) (lf 117661905731730)) (node (lf 8121147447) (lf 8560226076996030562318) (lf 8121147447) (lf 8121147447))) (node (node (lf 819738705199775878) (lf 9060712538) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 9076653869361651925142) (lf 8486529194683838267446) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 17114587351) (lf 1022408385615937568) (lf 17114587351) (lf 17114587351)) (node (lf 3293449) (lf 6936804516513626652694) (lf 3293449) (lf 3293449))) (node (node (lf 4228128783) (lf 963864884029325356) (lf 4228128783) (lf 4228128783)) (node (lf 1040447) (lf 8053751884) (lf 1040447) (lf 1040447)) (node (lf 9076870068535266394278) (lf 1022439173955239998) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3211591) (lf 7231916398394055458848) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1630343) (lf 3441021) (lf 8191327243009885143088) (lf 1630343)) (node (lf 3959791659) (lf 14362280022) (lf 3959791659) (lf 3959791659)) (node (lf 14564270279) (lf 131949717749844) (lf 14564270279) (lf 14564270279)) (node (lf 13577312605488510992432) (lf 6789095451536813932558) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 3288604689) (lf 963870384875814966) (lf 3288604689) (lf 3288604689)) (node (lf 29140480991253) (lf 8486529193584326639668) (lf 29140480991253) (lf 29140480991253)) (node (lf 103367511432038939215151174) (lf 828740403405979662) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 66527500640313) (lf 7010483405318030360596) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10268893333) (lf 1144040758250029158) (lf 10268893333) (lf 10268893333)) (node (lf 101717107974313) (lf 1080966172667117626) (lf 101717107974313) (lf 101717107974313)) (node (lf 1712289) (lf 1022413883442593828) (lf 1712289) (lf 1712289)) (node (lf 3211543) (lf 1153030366324899862) (lf 3211543) (lf 3211543))) (node (node (lf 270361) (lf 102266661453876) (lf 270361) (lf 270361)) (node (lf 4228259873) (lf 125352379449420) (lf 4228259873) (lf 4228259873)) (node (lf 108807751456828358694338600) (lf 140751447810128) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3342673) (lf 1153024869437767712) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1384581) (lf 1035922481355735084) (lf 1153030368606601272) (lf 1384581)) (node (lf 33538124849165) (lf 139653412798566) (lf 33538124849165) (lf 33538124849165)) (node (lf 12249124497688531386436) (lf 126451891093594) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 9445818464107210014928) (lf 1153009475066789902) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1812111379) (lf 117656804573262) (lf 1812111379) (lf 1812111379)) (node (lf 134702322458773) (lf 837769594302578742) (lf 134702322458773) (lf 134702322458773)) (node (lf 9076798002144061571222) (lf 1022418280415428628) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 208915598770236) (lf 7674728321559367811092) (lf 208915598770236) (lf 208915598770236))) (node (node (lf 50031738707979) (lf 125355869110316) (lf 50031738707979) (lf 50031738707979)) (node (lf 105016045559979) (lf 102262635135034) (lf 105016045559979) (lf 105016045559979)) (node (lf 59930430971973) (lf 1130506872374657072) (lf 59930430971973) (lf 59930430971973)) (node (lf 3457325) (lf 8191093043734633545754) (lf 3457325) (lf 3457325))) (node (node (lf 55528894308389) (lf 125356540198966) (lf 55528894308389) (lf 55528894308389)) (node (lf 13624729795) (lf 8053751886) (lf 13624729795) (lf 13624729795)) (node (lf 1007727) (lf 7231790286609372577804) (lf 1007727) (lf 1007727)) (node (lf 3359067) (lf 1153040262600785952) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 155653) (lf 3539291) (lf 6936768495413189017636) (lf 155653)) (node (lf 99517145063587) (lf 139650191573046) (lf 99517145063587) (lf 99517145063587)) (node (lf 55530505150531) (lf 117655797940302) (lf 55530505150531) (lf 55530505150531)) (node (lf 614443) (lf 8191048000041778364428) (lf 614443) (lf 614443))) (node (node (lf 1384601) (lf 1144008872412823596) (lf 1153043562746331192) (lf 1384601)) (node (lf 97318390243469) (lf 17046683768) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232238784583) (lf 8322482266) (lf 52232238784583) (lf 52232238784583)) (node (lf 9445818463007429755056) (lf 6936723447322287325198) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 10134659219) (lf 9060679758) (lf 10134659219) (lf 10134659219)) (node (lf 9002857884217955877012) (lf 963870381587398710) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 66526426882133) (lf 1022439171136667668) (lf 66526426882133) (lf 66526426882133)) (node (lf 14093884496544365527102) (lf 1153049057888632852) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10805797005) (lf 139649520484396) (lf 10805797005) (lf 10805797005)) (node (lf 9224227824150620029082) (lf 8855401027962940342330) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 13134568224772871192612) (lf 1044959919931719728) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3473717) (lf 1153018271965249562) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1138823) (lf 3260777) (lf 1153018272770555942) (lf 1138823)) (node (lf 819747502366670982) (lf 15301640268) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 56630687899719) (lf 1144046255204073550) (lf 56630687899719) (lf 56630687899719)) (node (lf 8389533805) (lf 1153035863212032012) (lf 8389533805) (lf 8389533805))) (node (node (lf 11476885643) (lf 1089626) (lf 1153043563148984382) (lf 11476885643)) (node (lf 7583703057) (lf 837768495059386420) (lf 7583703057) (lf 7583703057)) (node (lf 16174948497) (lf 131949717815408) (lf 16174948497) (lf 16174948497)) (node (lf 2056419) (lf 8191201123528620867598) (lf 2056419) (lf 2056419))) (node (node (lf 12147925139) (lf 139647037456468) (lf 12147925139) (lf 12147925139)) (node (lf 135802102669479) (lf 100063611879478) (lf 135802102669479) (lf 135802102669479)) (node (lf 52232909938767) (lf 1022418280818081818) (lf 52232909938767) (lf 52232909938767)) (node (lf 3195139) (lf 8560009908611962896406) (lf 3195139) (lf 3195139))) (node (node (lf 1220749) (lf 9371783753541599313964) (lf 1220749) (lf 1220749)) (node (lf 103916399665325) (lf 6040436812) (lf 103916399665325) (lf 103916399665325)) (node (lf 57731273252903) (lf 1022424880169648188) (lf 57731273252903) (lf 57731273252903)) (node (lf 3440961) (lf 6789140497428692369440) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1220741) (lf 3309943) (lf 7969840213335401267248) (lf 1220741)) (node (lf 11342766245) (lf 737364) (lf 11342766245) (lf 11342766245)) (node (lf 5436416071) (lf 139646433181780) (lf 5436416071) (lf 5436416071)) (node (lf 8523735143) (lf 7010438366023221690382) (lf 8523735143) (lf 8523735143))) (node (node (lf 79174434898054) (lf 1106044) (lf 1153049062854688862) (lf 79174434898054)) (node (lf 12282405043) (lf 98962086985780) (lf 12282405043) (lf 12282405043)) (node (lf 1531270608053633044) (lf 1022431474018287628) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 7986798647) (lf 1153043559927758862) (lf 7986798647) (lf 7986798647))) (node (node (lf 1253401) (lf 1080989263955099748) (lf 1253401) (lf 1253401)) (node (lf 3825655861) (lf 1080963974449463350) (lf 3825655861) (lf 3825655861)) (node (lf 1826977) (lf 1130506871300915232) (lf 1826977) (lf 1826977)) (node (lf 3260685) (lf 1153022669743390742) (lf 3260685) (lf 3260685))) (node (node (lf 6375563287) (lf 963864886579478572) (lf 6375563287) (lf 6375563287)) (node (lf 140200551866551) (lf 1080981565829988428) (lf 140200551866551) (lf 140200551866551)) (node (lf 62129454243941) (lf 1022435875822960708) (lf 62129454243941) (lf 62129454243941)) (node (lf 3375437) (lf 1153018272367902752) (lf 3375437) (lf 3375437)))) (node (node (node (lf 598033) (lf 3383707) (lf 7231970454783723536440) (lf 598033)) (node (lf 12550774955) (lf 983130) (lf 12550774955) (lf 12550774955)) (node (lf 14564335817) (lf 1080981565830021206) (lf 14564335817) (lf 14564335817)) (node (lf 132507191877809) (lf 8559982882616152113166) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 11879456911) (lf 102263641718842) (lf 11879456911) (lf 11879456911)) (node (lf 11363464596172608782372) (lf 1035926878395613236) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 122610110881943) (lf 1022425976594284558) (lf 122610110881943) (lf 122610110881943)) (node (lf 1024123) (lf 6936768486617095995412) (lf 1024123) (lf 1024123))) (node (node (lf 12416393365) (lf 139646903238780) (lf 12416393365) (lf 12416393365)) (node (lf 833265998702641304) (lf 963872580610670650) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 17248690337) (lf 140752723410980) (lf 17248690337) (lf 17248690337)) (node (lf 3178789) (lf 1153043560464629782) (lf 3178789) (lf 3178789))) (node (node (lf 2885984291) (lf 126455917625396) (lf 2885984291) (lf 2885984291)) (node (lf 1441185969646010416) (lf 126452159529036) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 1080992019110461640) (lf 140752723837016) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3359063) (lf 1153025968949411872) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 286727) (lf 3514795) (lf 1153018272636338212) (lf 286727)) (node (lf 125906229502117) (lf 117660227125306) (lf 125906229502117) (lf 125906229502117)) (node (lf 55531042086981) (lf 131948912263246) (lf 55531042086981) (lf 55531042086981)) (node (lf 1941707) (lf 7674566187574735667212) (lf 1941707) (lf 1941707))) (node (node (lf 1138699) (lf 12214919222) (lf 1153029269363392572) (lf 1138699)) (node (lf 6936768500368374268044) (lf 819754093462863924) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 52232104501263) (lf 1035953266943115364) (lf 52232104501263) (lf 52232104501263)) (node (lf 811059) (lf 1153012773601722382) (lf 811059) (lf 811059))) (node (node (lf 10403111059) (lf 117653516222469) (lf 10403111059) (lf 10403111059)) (node (lf 34638441930791) (lf 100063611813942) (lf 34638441930791) (lf 34638441930791)) (node (lf 103972048106303450790821912) (lf 1022408384944848918) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 141304358756543) (lf 6936669408524805292054) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 12684845205) (lf 8855247897879028072492) (lf 12684845205) (lf 12684845205)) (node (lf 1548349) (lf 102262635184186) (lf 1548349) (lf 1548349)) (node (lf 134705812644005) (lf 1022420481854636088) (lf 134705812644005) (lf 134705812644005)) (node (lf 3277113) (lf 7010609509406131847194) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1204363) (lf 3285391) (lf 8191210143922015158310) (lf 1204363)) (node (lf 1035927981061849222) (lf 1015884) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 98531217785703672605851654) (lf 117653784674388) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315693645) (lf 5682263785514463297550) (lf 7315693645) (lf 7315693645))) (node (node (lf 9887652990688889487364) (lf 15301927012) (lf 8560226107782356140102) (lf 9887652990688889487364)) (node (lf 97318323159184) (lf 98962086920244) (lf 97318323159184) (lf 97318323159184)) (node (lf 6107603027) (lf 1022395190134030348) (lf 6107603027) (lf 6107603027)) (node (lf 9224480056518695862450) (lf 1153025967741452302) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 3691175955) (lf 1035945571099918422) (lf 3691175955) (lf 3691175955)) (node (lf 100617327796375) (lf 963870383869182006) (lf 100617327796375) (lf 100617327796375)) (node (lf 6376087631) (lf 1022424877887946778) (lf 6376087631) (lf 6376087631)) (node (lf 3514795) (lf 8191102048734865047574) (lf 3514795) (lf 3514795))) (node (node (lf 2214813719) (lf 1080958476085723180) (lf 2214813719) (lf 2214813719)) (node (lf 103916332548268) (lf 8053702732) (lf 103916332548268) (lf 103916332548268)) (node (lf 131407277777063) (lf 1022439173821022268) (lf 131407277777063) (lf 131407277777063)) (node (lf 3490115) (lf 8191093047033168429088) (lf 3490115) (lf 3490115)))) (node (node (node (lf 122887) (lf 3449251) (lf 8191210149419573297200) (lf 122887)) (node (lf 11879653541) (lf 983124) (lf 11879653541) (lf 11879653541)) (node (lf 5973286981) (lf 125352647884884) (lf 5973286981) (lf 5973286981)) (node (lf 17114734831) (lf 8191029986742780477454) (lf 17114734831) (lf 17114734831))) (node (node (lf 1140973581) (lf 1035926879402246196) (lf 1140973581) (lf 1140973581)) (node (lf 12550856883) (lf 963869282344288308) (lf 12550856883) (lf 12550856883)) (node (lf 48934106587159) (lf 140752723214348) (lf 48934106587159) (lf 48934106587159)) (node (lf 17114783959) (lf 8191029990041315360788) (lf 17114783959) (lf 17114783959))) (node (node (lf 5972893719) (lf 1144039658604183652) (lf 5972893719) (lf 5972893719)) (node (lf 66524279136281) (lf 1144014369366966326) (lf 66524279136281) (lf 66524279136281)) (node (lf 17248805073) (lf 1022431475360464928) (lf 17248805073) (lf 17248805073)) (node (lf 3178773) (lf 1153024868766679062) (lf 3178773) (lf 3178773))) (node (node (lf 4228046863) (lf 94566053789740) (lf 4228046863) (lf 4228046863)) (node (lf 17047216314) (lf 126450683035724) (lf 17047216314) (lf 17047216314)) (node (lf 66527500754985) (lf 1022431477910601798) (lf 66527500754985) (lf 66527500754985)) (node (lf 3359055) (lf 7674674284960909033504) (lf 3359055) (lf 3359055)))) (node (node (node (lf 79791760605869320014184452) (lf 3506559) (lf 7969849224932702535736) (lf 79791760605869320014184452)) (node (lf 837764100167843978) (lf 131956697071716) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1663051) (lf 1026938371106963542) (lf 1663051) (lf 1663051)) (node (lf 141303419347153) (lf 6936696425724523053070) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 14026940557) (lf 1144016568994218042) (lf 14026940557) (lf 14026940557)) (node (lf 101716973740197) (lf 98964368982068) (lf 101716973740197) (lf 101716973740197)) (node (lf 122609976631447) (lf 1044959917650018318) (lf 122609976631447) (lf 122609976631447)) (node (lf 2089211) (lf 7010591491709087449108) (lf 2089211) (lf 2089211))) (node (node (lf 14564139161) (lf 100067101294636) (lf 14564139161) (lf 14564139161)) (node (lf 34638710399003) (lf 102262635085882) (lf 34638710399003) (lf 34638710399003)) (node (lf 811075) (lf 1022431475763118118) (lf 811075) (lf 811075)) (node (lf 3309861) (lf 6936696432321592819738) (lf 3309861) (lf 3309861))) (node (node (lf 12013838499) (lf 139650057355316) (lf 12013838499) (lf 12013838499)) (node (lf 1441184869865881632) (lf 1144046255204073548) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 1080992019110232232) (lf 5682236762817187397644) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3490135) (lf 1153030366995988512) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 286739) (lf 3457381) (lf 1153024869706203172) (lf 286739)) (node (lf 8412526040113556504708) (lf 131953878499386) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681115943860034904068) (lf 1035953265466703950) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1958059) (lf 1153011673955860492) (lf 1958059) (lf 1958059))) (node (node (lf 1812062219) (lf 638981) (lf 1153040264479834172) (lf 1812062219)) (node (lf 8707709974640019669132) (lf 819754096549871668) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 62127843434573) (lf 125352648048740) (lf 62127843434573) (lf 62127843434573)) (node (lf 2056437) (lf 8191147080333092323342) (lf 2056437) (lf 2056437))) (node (node (lf 14161240211) (lf 125351037140999) (lf 14161240211) (lf 14161240211)) (node (lf 93696104730989123407855654) (lf 100061598564406) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119311374549144) (lf 1022431474689376278) (lf 119311374549144) (lf 119311374549144)) (node (lf 9445881521099734106334) (lf 8559982887014198624278) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1548443) (lf 819749698503360556) (lf 1548443) (lf 1548443)) (node (lf 33539064504365) (lf 9371972912422530613306) (lf 33539064504365) (lf 33539064504365)) (node (lf 9003074085041039229092) (lf 1022431476971077688) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3506491) (lf 8191210137324945391642) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1597587) (lf 3482023) (lf 6936804530807277813808) (lf 1597587)) (node (lf 3825541159) (lf 737358) (lf 3825541159) (lf 3825541159)) (node (lf 127008023044291) (lf 117655797940308) (lf 127008023044291) (lf 127008023044291)) (node (lf 7315497005) (lf 7010429358823966933006) (lf 7315497005) (lf 7315497005))) (node (node (lf 9731940491) (lf 16107217008) (lf 8560289158177139441734) (lf 9731940491)) (node (lf 1080961228892078224) (lf 1144013269854945332) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 6107586579) (lf 1022405085738827788) (lf 6107586579) (lf 6107586579)) (node (lf 8523817079) (lf 8560181040999756775438) (lf 8523817079) (lf 8523817079))) (node (node (lf 118207768879251) (lf 1144031962157006934) (lf 118207768879251) (lf 118207768879251)) (node (lf 135801968320663) (lf 100063611928630) (lf 135801968320663) (lf 135801968320663)) (node (lf 8523604055) (lf 1130525562596212762) (lf 8523604055) (lf 8523604055)) (node (lf 3211529) (lf 7010555464011580047382) (lf 3211529) (lf 3211529))) (node (node (lf 2214780943) (lf 94564040425516) (lf 2214780943) (lf 2214780943)) (node (lf 8523341883) (lf 6040485964) (lf 8523341883) (lf 8523341883)) (node (lf 131407143297191) (lf 140754334220348) (lf 131407143297191) (lf 131407143297191)) (node (lf 3260741) (lf 6789194540624220913696) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1171591) (lf 3375485) (lf 7969930285327948841008) (lf 1171591)) (node (lf 15637815465) (lf 125358687682646) (lf 15637815465) (lf 15637815465)) (node (lf 7047159881) (lf 126452159529044) (lf 7047159881) (lf 7047159881)) (node (lf 62129856716849) (lf 6051225688587089690638) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 2214731789) (lf 1144013270325116980) (lf 2214731789) (lf 2214731789)) (node (lf 1482805) (lf 98964100300852) (lf 1482805) (lf 1482805)) (node (lf 48934106488855) (lf 1022407284896333838) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577650871) (lf 6493974571253223391252) (lf 16577650871) (lf 16577650871))) (node (node (lf 3825475609) (lf 126452897906790) (lf 3825475609) (lf 3825475609)) (node (lf 8120639529) (lf 102260621803578) (lf 8120639529) (lf 8120639529)) (node (lf 2105561) (lf 1044959918857977888) (lf 2105561) (lf 2105561)) (node (lf 3293461) (lf 8191237156723686408214) (lf 3293461) (lf 3293461))) (node (node (lf 10551960982613844508686) (lf 1144008871808794668) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 4228358177) (lf 139646433181772) (lf 4228358177) (lf 4228358177)) (node (lf 66528037642313) (lf 1022435876628267088) (lf 66528037642313) (lf 66528037642313)) (node (lf 3211601) (lf 1153022670414479392) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1646727) (lf 11543830572) (lf 1153029269094957112) (lf 1646727)) (node (lf 33538393350181) (lf 131956831289446) (lf 33538393350181) (lf 33538393350181)) (node (lf 13624688778) (lf 1144031961553010774) (lf 13624688778) (lf 13624688778)) (node (lf 141303419314353) (lf 7969714093854136991758) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 7674638256168252850316) (lf 125351037075463) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 101716973625493) (lf 837769591484006454) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804116066455) (lf 1022405086275698708) (lf 135804116066455) (lf 135804116066455)) (node (lf 208915598884924) (lf 1153024868632461332) (lf 208915598884924) (lf 208915598884924))) (node (node (lf 3959644171) (lf 11543412780) (lf 3959644171) (lf 3959644171)) (node (lf 94905178124558541550600218) (lf 102260621869114) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1859779) (lf 828759095103651888) (lf 1859779) (lf 1859779)) (node (lf 3260711) (lf 8560009910810986151962) (lf 3260711) (lf 3260711))) (node (node (lf 1351717) (lf 12214501430) (lf 1351717) (lf 1351717)) (node (lf 13356277955) (lf 117653516222542) (lf 13356277955) (lf 13356277955)) (node (lf 893003) (lf 8190993956846249820172) (lf 893003) (lf 893003)) (node (lf 3277145) (lf 1153035864554209312) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1138821) (lf 3408231) (lf 8191327236412815376420) (lf 1138821)) (node (lf 10846928731713944436742) (lf 639052) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 125357547602052) (lf 126452159529038) (lf 125357547602052) (lf 125357547602052)) (node (lf 1663147) (lf 1153018271025725452) (lf 1663147) (lf 1663147))) (node (node (lf 13624254603) (lf 1089620) (lf 1153030369009254462) (lf 13624254603)) (node (lf 62125695672361) (lf 837768492375031860) (lf 62125695672361) (lf 62125695672361)) (node (lf 101553901283135817486237712) (lf 9372026979807314968678) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2056439) (lf 8191183109130111352846) (lf 2056439) (lf 2056439))) (node (node (lf 10182836929063844724740) (lf 9060712532) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 105015777091751) (lf 1144014369366589494) (lf 105015777091751) (lf 105015777091751)) (node (lf 12765696389844702937114) (lf 1044959918186889238) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 9408965512754617893054) (lf 6936696430122569564182) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 12684894349) (lf 7896044227642150830124) (lf 12684894349) (lf 12684894349)) (node (lf 8389107765) (lf 1144016568390189114) (lf 8389107765) (lf 8389107765)) (node (lf 1892455) (lf 140749837197368) (lf 1892455) (lf 1892455)) (node (lf 3309885) (lf 1153040262198132762) (lf 3309885) (lf 3309885)))) (node (node (node (lf 172037) (lf 3473779) (lf 7010609521500759752752) (lf 172037)) (node (lf 7046766629) (lf 983118) (lf 7046766629) (lf 7046766629)) (node (lf 1035945575462789254) (lf 126450683035732) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1957999) (lf 5903633721598635327502) (lf 1957999) (lf 1957999))) (node (node (lf 1171471) (lf 1106040) (lf 8560289163674697580624) (lf 1171471)) (node (lf 3557187619) (lf 98964100202548) (lf 3557187619) (lf 3557187619)) (node (lf 48933972369429) (lf 828739303894351884) (lf 48933972369429) (lf 48933972369429)) (node (lf 8523800679) (lf 1153035863346249742) (lf 8523800679) (lf 8523800679))) (node (node (lf 963853893275631750) (lf 139646433181703) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 9076626847213796245654) (lf 1026920778920919094) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 17047478486) (lf 1022413883174158368) (lf 17047478486) (lf 17047478486)) (node (lf 3326217) (lf 7010591492808599076886) (lf 3326217) (lf 3326217))) (node (node (lf 6375612431) (lf 94566053740588) (lf 6375612431) (lf 6375612431)) (node (lf 4228341815) (lf 8322187340) (lf 4228341815) (lf 4228341815)) (node (lf 8781695141208057757862) (lf 1130525565012131902) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3227975) (lf 7305703374689027883040) (lf 3227975) (lf 3227975)))) (node (node (node (lf 204807) (lf 3473789) (lf 1153040263674527792) (lf 204807)) (node (lf 3959775267) (lf 14362312790) (lf 3959775267) (lf 3959775267)) (node (lf 15638012103) (lf 1144046255204073556) (lf 15638012103) (lf 15638012103)) (node (lf 13577312605488510795824) (lf 6936669404126758780942) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 5436088337) (lf 1035927978913873974) (lf 5436088337) (lf 5436088337)) (node (lf 33538930286629) (lf 8855464075059188760628) (lf 33538930286629) (lf 33538930286629)) (node (lf 103367511432038939215151126) (lf 1022418280012775438) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1693419988264484952) (lf 7674566191972782178324) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 10805780631) (lf 131949449314309) (lf 10805780631) (lf 10805780631)) (node (lf 101717107974297) (lf 102262635069498) (lf 101717107974297) (lf 101717107974297)) (node (lf 2105505) (lf 1022418281489170468) (lf 2105505) (lf 2105505)) (node (lf 3277079) (lf 8191291199919214952470) (lf 3277079) (lf 3277079))) (node (node (lf 270353) (lf 12080218164) (lf 270353) (lf 270353)) (node (lf 4094107697) (lf 125352647884876) (lf 4094107697) (lf 4094107697)) (node (lf 108807751488355205353373736) (lf 140752723771472) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3375445) (lf 7231979448788838760480) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1646725) (lf 1080958476085460999) (lf 8191291218610912624696) (lf 1646725)) (node (lf 90673421238059478307651620) (lf 16107110512) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12249124497688531386380) (lf 126452159529050) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 9445818464107210014896) (lf 6789140487533087719438) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 3422724115) (lf 6040436741) (lf 3422724115) (lf 3422724115)) (node (lf 6936804533563976614036) (lf 837769594571014198) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9076770979996205891734) (lf 1022420479438716948) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2089087) (lf 8191291198819703324692) (lf 2089087) (lf 2089087))) (node (node (lf 12550627475) (lf 126455380754476) (lf 12550627475) (lf 12550627475)) (node (lf 105016045559963) (lf 102262903570490) (lf 105016045559963) (lf 105016045559963)) (node (lf 59930430971941) (lf 1022424879364341808) (lf 59930430971941) (lf 59930430971941)) (node (lf 3211569) (lf 6789194537325686030362) (lf 3211569) (lf 3211569))) (node (node (lf 55528894341157) (lf 126456051843126) (lf 55528894341157) (lf 55528894341157)) (node (lf 14161600707) (lf 8322187342) (lf 14161600707) (lf 14161600707)) (node (lf 909387) (lf 5682272791614206427148) (lf 909387) (lf 909387)) (node (lf 3391835) (lf 8560289137286418513952) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 548869) (lf 3244383) (lf 7010555471708161441828) (lf 548869)) (node (lf 99517413499043) (lf 12482871354) (lf 99517413499043) (lf 99517413499043)) (node (lf 55531042021443) (lf 117656066375758) (lf 55531042021443) (lf 55531042021443)) (node (lf 109412288176133264657432618) (lf 6051252709085342334988) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1646745) (lf 12080685108) (lf 1153049060304551992) (lf 1646745)) (node (lf 130304007577765) (lf 17046683772) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535523106831) (lf 139646433427546) (lf 44535523106831) (lf 44535523106831)) (node (lf 974947) (lf 7305658328797149446158) (lf 974947) (lf 974947))) (node (node (lf 10403094675) (lf 9060712526) (lf 10403094675) (lf 10403094675)) (node (lf 9002857885867424645268) (lf 1026920777310109750) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 66526426865737) (lf 1044959918052671508) (lf 66526426865737) (lf 66526426865737)) (node (lf 115457101795695841518534718) (lf 5903651740395191353366) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 12684894363) (lf 6862999537914772619308) (lf 12684894363) (lf 12684894363)) (node (lf 9224227824150619963546) (lf 963872582892437562) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 130307766132933) (lf 140752723509296) (lf 130307766132933) (lf 130307766132933)) (node (lf 3408183) (lf 6936804518712649908250) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1204359) (lf 3309929) (lf 8191183122324250886182) (lf 1204359)) (node (lf 1035920284480454790) (lf 15435874380) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 56630151012419) (lf 8322482254) (lf 56630151012419) (lf 56630151012419)) (node (lf 7584194637) (lf 1153040261258608652) (lf 7584194637) (lf 7584194637))) (node (node (lf 13624369291) (lf 737287) (lf 1153035866970128452) (lf 13624369291)) (node (lf 11216124826914660876304) (lf 9371783757939645825076) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 131955422724240) (lf 1144046255204139120) (lf 131955422724240) (lf 131955422724240)) (node (lf 1859795) (lf 8560136005003482988558) (lf 1859795) (lf 1859795))) (node (node (lf 12147957909) (lf 117656804606038) (lf 12147957909) (lf 12147957909)) (node (lf 135802102669463) (lf 100063880314934) (lf 135802102669463) (lf 135802102669463)) (node (lf 69825364451415) (lf 1022420479841370138) (lf 69825364451415) (lf 69825364451415)) (node (lf 3227907) (lf 1153009475603660822) (lf 3227907) (lf 3227907))) (node (node (lf 1548437) (lf 94563235102764) (lf 1548437) (lf 1548437)) (node (lf 12685107381) (lf 125351037091916) (lf 12685107381) (lf 12685107381)) (node (lf 108203214782563847118798918) (lf 1022425979681292348) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3522881) (lf 6936714450018637217824) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1351813) (lf 3375481) (lf 8191201142220318539824) (lf 1351813)) (node (lf 11879653543) (lf 15301640276) (lf 11879653543) (lf 11879653543)) (node (lf 5973286983) (lf 1035953265466703956) (lf 5973286983) (lf 5973286983)) (node (lf 7449927759) (lf 7305586271203111387150) (lf 7449927759) (lf 7449927759))) (node (node (lf 9664848006) (lf 17046741118) (lf 9664848006) (lf 9664848006)) (node (lf 12550840499) (lf 98964100251700) (lf 12550840499) (lf 12550840499)) (node (lf 1531272257522401300) (lf 1022435872064864268) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 7986667575) (lf 1153049057485979662) (lf 7986667575) (lf 7986667575))) (node (node (lf 1677910037) (lf 125352379449351) (lf 1677910037) (lf 1677910037)) (node (lf 31339772813353) (lf 9372026953419035902006) (lf 31339772813353) (lf 31339772813353)) (node (lf 14967054545) (lf 1022421579755667488) (lf 14967054545) (lf 14967054545)) (node (lf 3293453) (lf 7010609507207108591638) (lf 3293453) (lf 3293453))) (node (node (lf 4228079631) (lf 9371909854331165917228) (lf 4228079631) (lf 4228079631)) (node (lf 12819316918) (lf 117655797940300) (lf 12819316918) (lf 12819316918)) (node (lf 66527500755045) (lf 1022439174357893188) (lf 66527500755045) (lf 66527500755045)) (node (lf 3440973) (lf 6936804522011184791584) (lf 3440973) (lf 3440973)))) (node (node (node (lf 335897) (lf 3408255) (lf 7969840217733447778360) (lf 335897)) (node (lf 11611234443) (lf 1015898) (lf 11611234443) (lf 11611234443)) (node (lf 15638077641) (lf 117655797973078) (lf 15638077641) (lf 15638077641)) (node (lf 141303419347177) (lf 1153006176531857422) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 14026940559) (lf 102260219002885) (lf 14026940559) (lf 14026940559)) (node (lf 11363464596172608782356) (lf 1035926878664048692) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 135804250415303) (lf 1022431474152505358) (lf 135804250415303) (lf 135804250415303)) (node (lf 1040507) (lf 8191147083631627206676) (lf 1040507) (lf 1040507))) (node (node (lf 14563877013) (lf 139646433460231) (lf 14563877013) (lf 14563877013)) (node (lf 101717040758936) (lf 102260621819962) (lf 101717040758936) (lf 101717040758936)) (node (lf 1153043564894748832) (lf 1022418281623388198) (lf 1153043564894748832) (lf 1153043564894748832)) (node (lf 3195173) (lf 1153049058022850582) (lf 3195173) (lf 3195173))) (node (node (lf 87650737709102135901454371) (lf 131953475846196) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 1441185969646010400) (lf 1144040757645852748) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 1080992019110461608) (lf 1044959923018727518) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3408215) (lf 1153029267484344352) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 548871) (lf 3375461) (lf 1153022670682914852) (lf 548871)) (node (lf 6641602578041397330052) (lf 12482986042) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 97926090784102505085681668) (lf 8053801038) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1941675) (lf 8191075021639542636556) (lf 1941675) (lf 1941675))) (node (node (lf 1006739467) (lf 12483338298) (lf 1153030368875036732) (lf 1006739467)) (node (lf 8707709976289488486564) (lf 819754093865517108) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100949364644900102929465414) (lf 9371981942711529554020) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 679987) (lf 6789194530728616263694) (lf 679987) (lf 679987))) (node (node (lf 12013723795) (lf 117656670355540) (lf 12013723795) (lf 12013723795)) (node (lf 31339772698647) (lf 100063880249398) (lf 31339772698647) (lf 31339772698647)) (node (lf 12691900403601495359512) (lf 1022420479572934678) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 140204310388927) (lf 7010456384819777716246) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1269909) (lf 810742499248603180) (lf 1269909) (lf 1269909)) (node (lf 4094124085) (lf 102262903619642) (lf 4094124085) (lf 4094124085)) (node (lf 128108474179749) (lf 855785090914435128) (lf 128108474179749) (lf 128108474179749)) (node (lf 3359035) (lf 8191201130125690634266) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1335435) (lf 3408241) (lf 1153030367398641702) (lf 1335435)) (node (lf 1384489) (lf 17046683724) (lf 1384489) (lf 1384489)) (node (lf 98531217821732469624815622) (lf 1026938369496236116) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315693613) (lf 5903624714399380570126) (lf 7315693613) (lf 7315693613))) (node (node (lf 9887797105876965343236) (lf 15436128358) (lf 1153035867104346182) (lf 9887797105876965343236)) (node (lf 131953275011240) (lf 1080962874132234292) (lf 131953275011240) (lf 131953275011240)) (node (lf 5704933395) (lf 1022398488668962828) (lf 5704933395) (lf 5704933395)) (node (lf 16443547829) (lf 1153029266276384782) (lf 16443547829) (lf 16443547829))) (node (node (lf 5838921751) (lf 1080981567373705302) (lf 5838921751) (lf 5838921751)) (node (lf 105015642742935) (lf 963870384137617462) (lf 105015642742935) (lf 105015642742935)) (node (lf 8523604059) (lf 1022431474957811738) (lf 8523604059) (lf 8523604059)) (node (lf 3547567) (lf 1153012774138593302) (lf 3547567) (lf 3547567))) (node (node (lf 2214813711) (lf 1144008871808434220) (lf 2214813711) (lf 2214813711)) (node (lf 1564735) (lf 8322138188) (lf 1564735) (lf 1564735)) (node (lf 135805324288199) (lf 1130525564877914172) (lf 135805324288199) (lf 135805324288199)) (node (lf 3178821) (lf 6789149504627947126816) (lf 3178821) (lf 3178821)))) (node (node (node (lf 188423) (lf 3506553) (lf 1153025970023153712) (lf 188423)) (node (lf 12416524453) (lf 1015892) (lf 12416524453) (lf 12416524453)) (node (lf 7047028805) (lf 1144039658134208596) (lf 7047028805) (lf 7047028805)) (node (lf 17114718439) (lf 8559964868217642598414) (lf 17114718439) (lf 17114718439))) (node (node (lf 2214731791) (lf 98964099989511) (lf 2214731791) (lf 2214731791)) (node (lf 12282388627) (lf 963869284357554228) (lf 12282388627) (lf 12282388627)) (node (lf 52232775721031) (lf 1022398488803180558) (lf 52232775721031) (lf 52232775721031)) (node (lf 17114783927) (lf 6789095454835348815892) (lf 17114783927) (lf 17114783927))) (node (node (lf 2214797333) (lf 1144039658738401380) (lf 2214797333) (lf 2214797333)) (node (lf 3825639465) (lf 102259816497210) (lf 3825639465) (lf 3825639465)) (node (lf 14966988961) (lf 1022435873407041568) (lf 14966988961) (lf 14966988961)) (node (lf 3195157) (lf 7969849206241004863510) (lf 3195157) (lf 3195157))) (node (node (lf 6375530511) (lf 94566322225196) (lf 6375530511) (lf 6375530511)) (node (lf 17047216310) (lf 131948912263244) (lf 17047216310) (lf 17047216310)) (node (lf 66528037642341) (lf 1022435875957178438) (lf 66528037642341) (lf 66528037642341)) (node (lf 3440975) (lf 7969822190140798730272) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1187975) (lf 3539327) (lf 8191210153817619808312) (lf 1187975)) (node (lf 1417261) (lf 15301804132) (lf 1417261) (lf 1417261)) (node (lf 5302231115) (lf 1035945570361720918) (lf 5302231115) (lf 5302231115)) (node (lf 141303419347121) (lf 7010483402019495477262) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 11879587985) (lf 9060335692) (lf 11879587985) (lf 11879587985)) (node (lf 101716973740181) (lf 1144013269855305780) (lf 101716973740181) (lf 101716973740181)) (node (lf 118211661586583) (lf 140752723230734) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056379) (lf 7969822183543728963604) (lf 2056379) (lf 2056379))) (node (node (lf 7969822190145161576596) (lf 102266124582956) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 33539064422427) (lf 102262903521338) (lf 33539064422427) (lf 33539064422427)) (node (lf 811043) (lf 1022435873809694758) (lf 811043) (lf 811043)) (node (lf 3162407) (lf 7010483408616565243930) (lf 3162407) (lf 3162407))) (node (node (lf 11476983971) (lf 102266795671606) (lf 11476983971) (lf 11476983971)) (node (lf 1597507) (lf 8322482252) (lf 1597507) (lf 1597507)) (node (lf 1080992018976014504) (lf 5903597691702104670220) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3539287) (lf 7969930276531855818784) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 548883) (lf 3506533) (lf 7674728330355460833316) (lf 548883)) (node (lf 8412526040113757855876) (lf 12483231802) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 125907571876035) (lf 125352379449422) (lf 125907571876035) (lf 125907571876035)) (node (lf 1859787) (lf 6936768482219049484300) (lf 1859787) (lf 1859787))) (node (node (lf 9597722763) (lf 1089614) (lf 8560289152679581302844) (lf 9597722763)) (node (lf 8707709976289488437388) (lf 9371765743541136310324) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 62127843434513) (lf 1144039658134372452) (lf 62127843434513) (lf 62127843434513)) (node (lf 2007267) (lf 1153018271159943182) (lf 2007267) (lf 2007267))) (node (node (lf 7748434236364146507923) (lf 126452897726548) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104730989123407855638) (lf 1080963973643878454) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 52232909905947) (lf 1022435872735952918) (lf 52232909905947) (lf 52232909905947)) (node (lf 9445881521099734106302) (lf 1153006177068728342) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 10805747853) (lf 9371765739143089799212) (lf 10805747853) (lf 10805747853)) (node (lf 68723570860085) (lf 1035930177198932026) (lf 68723570860085) (lf 68723570860085)) (node (lf 8707908163813707907236) (lf 1022435875017654328) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3522875) (lf 1153025968546758682) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1597603) (lf 3359091) (lf 7010591507102250238000) (lf 1597603)) (node (lf 7046766631) (lf 15301640270) (lf 7046766631) (lf 7046766631)) (node (lf 963880284776317062) (lf 117656066375764) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16175177957) (lf 8191020979543525720078) (lf 16175177957) (lf 16175177957))) (node (node (lf 11610988683) (lf 16107044871) (lf 1153043563685855302) (lf 11610988683)) (node (lf 1466419) (lf 963869282075787316) (lf 1466419) (lf 1466419)) (node (lf 14430134467) (lf 1022407284762116108) (lf 14430134467) (lf 14430134467)) (node (lf 8121147495) (lf 1153030365788028942) (lf 8121147495) (lf 8121147495))) (node (node (lf 118209782161559) (lf 9060679770) (lf 118209782161559) (lf 118209782161559)) (node (lf 7010591510958326464662) (lf 100063880364086) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8523604047) (lf 1044959918455324698) (lf 8523604047) (lf 8523604047)) (node (lf 3227913) (lf 8191147084731138834454) (lf 3227913) (lf 3227913))) (node (node (lf 4228128791) (lf 1080958476085739564) (lf 4228128791) (lf 4228128791)) (node (lf 516151) (lf 126450682986572) (lf 516151) (lf 516151)) (node (lf 135805189808295) (lf 1022424880303865918) (lf 135805189808295) (lf 135805189808295)) (node (lf 3342661) (lf 6936768493214165762080) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1237127) (lf 3391869) (lf 8191291214212866113584) (lf 1237127)) (node (lf 15637881001) (lf 126458199326806) (lf 15637881001) (lf 15637881001)) (node (lf 13490512069) (lf 1144040757645852756) (lf 13490512069) (lf 13490512069)) (node (lf 62129454063665) (lf 6125012664882062114830) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3288473613) (lf 1144013269854748679) (lf 3288473613) (lf 3288473613)) (node (lf 31339638579221) (lf 98964368736308) (lf 31339638579221) (lf 31339638579221)) (node (lf 65427317907527) (lf 1022408384407977998) (lf 65427317907527) (lf 65427317907527)) (node (lf 66528440295513) (lf 6789122476433113088020) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 5972959257) (lf 1144040757645852677) (lf 5972959257) (lf 5972959257)) (node (lf 8120639513) (lf 1026922976333365306) (lf 8120639513) (lf 8120639513)) (node (lf 1777825) (lf 140752723378208) (lf 1777825) (lf 1777825)) (node (lf 3326229) (lf 7674737329858134196246) (lf 3326229) (lf 3326229))) (node (node (lf 10551960982613844475918) (lf 1144008871808827436) (lf 10551960982613844475918) (lf 10551960982613844475918)) (node (lf 4228325425) (lf 1035953265466703948) (lf 4228325425) (lf 4228325425)) (node (lf 66528037642281) (lf 1022439175163199568) (lf 66528037642281) (lf 66528037642281)) (node (lf 3244369) (lf 7010609512704666730528) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1187973) (lf 94563100622855) (lf 7969885253729721565240) (lf 1187973)) (node (lf 26941055082509) (lf 15436021862) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388872717) (lf 125352647884890) (lf 44535388872717) (lf 44535388872717)) (node (lf 132506789224625) (lf 8191075022739054264334) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1204243) (lf 131948912148487) (lf 1204243) (lf 1204243)) (node (lf 134702591025317) (lf 7896044233139708969014) (lf 134702591025317) (lf 134702591025317)) (node (lf 9076798002144061571270) (lf 1022407285298987028) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1711436586065690684) (lf 8191210134026410508308) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 6107389979) (lf 117659287601196) (lf 6107389979) (lf 6107389979)) (node (lf 94905178115550791936065562) (lf 1035930175722389562) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1859747) (lf 1022418282294476848) (lf 1859747) (lf 1859747)) (node (lf 3309863) (lf 1153009475872096282) (lf 3309863) (lf 3309863))) (node (node (lf 55528894275619) (lf 117659958689846) (lf 55528894275619) (lf 55528894275619)) (node (lf 13624713411) (lf 6040485966) (lf 13624713411) (lf 13624713411)) (node (lf 892971) (lf 1152999579327774732) (lf 892971) (lf 892971)) (node (lf 3293529) (lf 8191327234213792120864) (lf 3293529) (lf 3293529))))) (node (node (node (node (lf 1204357) (lf 3424615) (lf 1153043561404153892) (lf 1204357)) (node (lf 10847144904496058220550) (lf 688204) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 125357748953220) (lf 1144040757645852750) (lf 125357748953220) (lf 125357748953220)) (node (lf 9224444023323630321834) (lf 1153022669072302092) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 10403045515) (lf 14362386518) (lf 7969930293024530235454) (lf 10403045515)) (node (lf 3288702993) (lf 7896044232040197341236) (lf 3288702993) (lf 3288702993)) (node (lf 12396716465226540187664) (lf 126452159676518) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 2023651) (lf 1153022669206519822) (lf 2023651) (lf 2023651))) (node (node (lf 10182981044251920580612) (lf 139646433132549) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 105015777091735) (lf 963870381587464246) (lf 105015777091735) (lf 105015777091735)) (node (lf 12765696388194831515674) (lf 1022405086678351898) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 17249067249) (lf 7010483406417541988374) (lf 17249067249) (lf 17249067249))) (node (node (lf 1319053) (lf 837764094731173932) (lf 1319053) (lf 1319053)) (node (lf 8389107757) (lf 1144016568390221882) (lf 8389107757) (lf 8389107757)) (node (lf 65428391796839) (lf 140752723574840) (lf 65428391796839) (lf 65428391796839)) (node (lf 3350935) (lf 8560289133987883630618) (lf 3350935) (lf 3350935)))) (node (node (node (lf 303109) (lf 3506547) (lf 7231970450385677025328) (lf 303109)) (node (lf 3825606697) (lf 1015886) (lf 3825606697) (lf 3825606697)) (node (lf 1035945575395639430) (lf 131948912263252) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7584211047) (lf 6493929531958414721038) (lf 7584211047) (lf 7584211047))) (node (node (lf 5301739535) (lf 1015813) (lf 1153043564356943952) (lf 5301739535)) (node (lf 3959873587) (lf 98964368638004) (lf 3959873587) (lf 3959873587)) (node (lf 48933972254741) (lf 1022418279878557708) (lf 48933972254741) (lf 48933972254741)) (node (lf 8523800663) (lf 8191327224318187470862) (lf 8523800663) (lf 8523800663))) (node (node (lf 7896026202252887867526) (lf 139647037456474) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9076653869361651826838) (lf 9371972910223507357750) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827033) (lf 828750299010629664) (lf 1827033) (lf 1827033)) (node (lf 3178765) (lf 7305739397988488773654) (lf 3178765) (lf 3178765))) (node (node (lf 6375858209) (lf 94566322176044) (lf 6375858209) (lf 6375858209)) (node (lf 69823216705591) (lf 139646433132620) (lf 69823216705591) (lf 69823216705591)) (node (lf 9076843046387410583718) (lf 140752723623998) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3260743) (lf 7674638256163890004000) (lf 3260743) (lf 3260743)))) (node (node (node (lf 335879) (lf 3506557) (lf 1153043562209460272) (lf 335879)) (node (lf 3959775243) (lf 15301640282) (lf 3959775243) (lf 3959775243)) (node (lf 14027399365) (lf 8322482260) (lf 14027399365) (lf 14027399365)) (node (lf 132507192074417) (lf 7010456380421731205134) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 5436219409) (lf 100064618840118) (lf 5436219409) (lf 5436219409)) (node (lf 33538930286613) (lf 1026919679140855860) (lf 33538930286613) (lf 33538930286613)) (node (lf 103367511432038389123694614) (lf 1022420479036063758) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1693419988264484920) (lf 7969714097152671875092) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 12416393367) (lf 131949449314311) (lf 12416393367) (lf 12416393367)) (node (lf 833265998702641304) (lf 102262903504954) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 17248755921) (lf 1022420480512458788) (lf 17248755921) (lf 17248755921)) (node (lf 3359007) (lf 1153035863883120662) (lf 3359007) (lf 3359007))) (node (node (lf 1319065) (lf 12080283700) (lf 1319065) (lf 1319065)) (node (lf 4094107681) (lf 1144039658134208588) (lf 4094107681) (lf 4094107681)) (node (lf 132506789404901) (lf 1022439175700070488) (lf 132506789404901) (lf 132506789404901)) (node (lf 3424597) (lf 7969849211738563002400) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1253521) (lf 1144008871808172037) (lf 1153035866164822072) (lf 1253521)) (node (lf 90673421238059478307651596) (lf 16107143280) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12249124496039062568972) (lf 131949449314394) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 8892402629997261095088) (lf 7674584203072756809742) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 5570207763) (lf 9060433998) (lf 5570207763) (lf 5570207763)) (node (lf 9002857885867424759972) (lf 9371783759039157452854) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9076798002144061472918) (lf 1022421578950361108) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 14093884496544902529118) (lf 1153035863748902932) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 12550627467) (lf 131952938975276) (lf 12550627467) (lf 12550627467)) (node (lf 105015911276699) (lf 1144016568389894202) (lf 105015911276699) (lf 105015911276699)) (node (lf 57731139018789) (lf 1022431476434206768) (lf 57731139018789) (lf 57731139018789)) (node (lf 3309873) (lf 6936768489915630878746) (lf 3309873) (lf 3309873))) (node (node (lf 88253503491431971867082756) (lf 131953610063926) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14161633475) (lf 139646433132622) (lf 14161633475) (lf 14161633475)) (node (lf 909355) (lf 5903633720499123699724) (lf 909355) (lf 909355)) (node (lf 3440987) (lf 1153043561135718432) (lf 3440987) (lf 3440987)))))) (node (node (node (node (node (lf 90119) (lf 3277151) (lf 7231916400593078714404) (lf 90119)) (node (lf 125905692565667) (lf 12482887738) (lf 125905692565667) (lf 125905692565667)) (node (lf 55530505183301) (lf 1144031961552699470) (lf 55530505183301) (lf 55530505183301)) (node (lf 1958125) (lf 6493974566855176880140) (lf 1958125) (lf 1958125))) (node (node (lf 1646761) (lf 12080701492) (lf 8191210156016643063868) (lf 1646761)) (node (lf 130304007577741) (lf 6863008549512073887796) (lf 130304007577741) (lf 130304007577741)) (node (lf 61029271347279) (lf 139646433460314) (lf 61029271347279) (lf 61029271347279)) (node (lf 974931) (lf 7674593210272011567118) (lf 974931) (lf 974931))) (node (node (lf 12013707411) (lf 139646433083399) (lf 12013707411) (lf 12013707411)) (node (lf 1499191) (lf 1035927976699068470) (lf 1499191) (lf 1499191)) (node (lf 66526426865689) (lf 140752723279892) (lf 66526426865689) (lf 66526426865689)) (node (lf 141304358953151) (lf 6493947550754970746902) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 1319067) (lf 810742496027377708) (lf 1319067) (lf 1319067)) (node (lf 9224218816401005428890) (lf 963872583160873018) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 130307766132901) (lf 140754334122032) (lf 130307766132901) (lf 130307766132901)) (node (lf 3424567) (lf 8191183115727181119514) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1335431) (lf 3359083) (lf 1153022670817132582) (lf 1335431)) (node (lf 8486322021408760414342) (lf 16107044940) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 56630687948871) (lf 139646433427534) (lf 56630687948871) (lf 56630687948871)) (node (lf 7584194605) (lf 1153043559793541132) (lf 7584194605) (lf 7584194605))) (node (node (lf 7453250302387237781643) (lf 1106010) (lf 1153040265016705092) (lf 7453250302387237781643)) (node (lf 132503030833321) (lf 98961281613876) (lf 132503030833321) (lf 132503030833321)) (node (lf 1728595) (lf 1144046255204171888) (lf 1728595) (lf 1728595)) (node (lf 1859763) (lf 1153024868229808142) (lf 1859763) (lf 1859763))) (node (node (lf 810731505810817156) (lf 1026938369496236039) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 105015642841255) (lf 1144014369366638646) (lf 105015642841255) (lf 105015642841255)) (node (lf 6376087639) (lf 1022421579353014298) (lf 6376087639) (lf 6376087639)) (node (lf 3260675) (lf 7674584207470803320854) (lf 3260675) (lf 3260675))) (node (node (lf 1548429) (lf 94563637755948) (lf 1548429) (lf 1548429)) (node (lf 12685107373) (lf 126450682937420) (lf 12685107373) (lf 12685107373)) (node (lf 108203214782563847118798886) (lf 1022431477239513148) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3547567) (lf 7010501426313609642016) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1613957) (lf 3408249) (lf 8560136023695180660784) (lf 1613957)) (node (lf 12416524455) (lf 15435874388) (lf 12416524455) (lf 12416524455)) (node (lf 7047028807) (lf 1080989262411497556) (lf 7047028807) (lf 7047028807)) (node (lf 8523735119) (lf 7674521152677973508110) (lf 8523735119) (lf 8523735119))) (node (node (lf 9597698182) (lf 17046757502) (lf 9597698182) (lf 9597698182)) (node (lf 12148170915) (lf 98964368687156) (lf 12148170915) (lf 12148170915)) (node (lf 1761367) (lf 1022439170599796748) (lf 1761367) (lf 1761367)) (node (lf 113039213253971785714155574) (lf 5903633724897170210836) (lf 113039213253971785714155574) (lf 113039213253971785714155574))) (node (node (lf 2214797335) (lf 125353386246244) (lf 2214797335) (lf 2214797335)) (node (lf 66524279136309) (lf 100063880609846) (lf 66524279136309) (lf 66524279136309)) (node (lf 17248805081) (lf 1130507970812559392) (lf 17248805081) (lf 17248805081)) (node (lf 3326221) (lf 8191201127926667378710) (lf 3326221) (lf 3326221))) (node (node (lf 6375563279) (lf 1035922479141044268) (lf 6375563279) (lf 6375563279)) (node (lf 139650796044470) (lf 117656066375756) (lf 139650796044470) (lf 139650796044470)) (node (lf 66528037642343) (lf 1044959921273897028) (lf 66528037642343) (lf 66528037642343)) (node (lf 3457357) (lf 7010591498306157215776) (lf 3457357) (lf 3457357)))) (node (node (node (lf 598041) (lf 3441023) (lf 8191201146618365050936) (lf 598041)) (node (lf 12550758563) (lf 17046683738) (lf 12550758563) (lf 12550758563)) (node (lf 15638143177) (lf 117656066408534) (lf 15638143177) (lf 15638143177)) (node (lf 132507057856721) (lf 6493974567954688507918) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10805715085) (lf 1144016568389681157) (lf 10805715085) (lf 10805715085)) (node (lf 11363446580124630417428) (lf 1080962874669400116) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 119311441649815) (lf 1022435872199081998) (lf 119311441649815) (lf 119311441649815)) (node (lf 1007707) (lf 1153018271562596372) (lf 1007707) (lf 1007707))) (node (node (lf 12416458905) (lf 139647037456508) (lf 12416458905) (lf 12416458905)) (node (lf 101716906541208) (lf 1035930175722340410) (lf 101716906541208) (lf 101716906541208)) (node (lf 827491) (lf 1022420480646676518) (lf 827491) (lf 827491)) (node (lf 3227941) (lf 6493974574551758274586) (lf 3227941) (lf 3227941))) (node (node (lf 11208532131) (lf 12080578612) (lf 11208532131) (lf 11208532131)) (node (lf 1441185969645944864) (lf 131949449314380) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 8855486620552901755048) (lf 140752723886174) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3424599) (lf 7674737335355692335136) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 155659) (lf 3391845) (lf 7010609514903689986084) (lf 155659)) (node (lf 8412490009117514285188) (lf 125356808634426) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 97926681079912863791333380) (lf 8322236494) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1958115) (lf 1153009474932572172) (lf 1958115) (lf 1958115))) (node (node (lf 1812045835) (lf 1089612) (lf 8191291220809935880252) (lf 1812045835)) (node (lf 8707655931444491223180) (lf 7896026217641687826484) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100949364644899552838074382) (lf 1080989263216902244) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 13651140118577370775602) (lf 6936768483318561112078) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 14161207443) (lf 117656804573268) (lf 14161207443) (lf 14161207443)) (node (lf 30239992635415) (lf 1144014369366573110) (lf 30239992635415) (lf 30239992635415)) (node (lf 12691900403601361141784) (lf 1022424877619511318) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 140204310257855) (lf 7969687076654419230742) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 12684845197) (lf 9371756731943835041836) (lf 12684845197) (lf 12684845197)) (node (lf 4094124077) (lf 1144016568389943354) (lf 4094124077) (lf 4094124077)) (node (lf 134705543946405) (lf 1022421581366280248) (lf 134705543946405) (lf 134705543946405)) (node (lf 3391803) (lf 1153024869035114522) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1597579) (lf 3441009) (lf 8191291208715307974694) (lf 1597579)) (node (lf 2751782949) (lf 688206) (lf 2751782949) (lf 2751782949)) (node (lf 98531217821735768226848774) (lf 1035945568885194836) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 8389501005) (lf 6789068429939049660430) (lf 8389501005) (lf 8389501005))) (node (node (lf 81000834017446539126980612) (lf 15436144742) (lf 8191327255104513048646) (lf 81000834017446539126980612)) (node (lf 131953275011216) (lf 98964100186164) (lf 131953275011216) (lf 131953275011216)) (node (lf 6107619411) (lf 1022399588180606988) (lf 6107619411) (lf 6107619411)) (node (lf 16443539636) (lf 7674737325460087685134) (lf 16443539636) (lf 16443539636))) (node (node (lf 84023517546404981246148614) (lf 117656804851798) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 135802505322663) (lf 1035927976699183158) (lf 135802505322663) (lf 135802505322663)) (node (lf 69825364418639) (lf 1022435873004388378) (lf 69825364418639) (lf 69825364418639)) (node (lf 3383707) (lf 6789194535126662774806) (lf 3383707) (lf 3383707))) (node (node (lf 4228128795) (lf 94563637772332) (lf 4228128795) (lf 4228128795)) (node (lf 4228341815) (lf 139646433083468) (lf 4228341815) (lf 4228341815)) (node (lf 135805324288167) (lf 1044959920737026108) (lf 135805324288167) (lf 135805324288167)) (node (lf 3195205) (lf 8191102054232423186464) (lf 3195205) (lf 3195205)))) (node (node (node (lf 319495) (lf 3187075) (lf 1153029268558086192) (lf 319495)) (node (lf 15637749925) (lf 17046683732) (lf 15637749925) (lf 15637749925)) (node (lf 5973352521) (lf 1080990361923141716) (lf 5973352521) (lf 5973352521)) (node (lf 1974385) (lf 1153003977508569102) (lf 1974385) (lf 1974385))) (node (node (lf 3288473615) (lf 98965107212340) (lf 3288473615) (lf 3288473615)) (node (lf 12550824099) (lf 963869284625989684) (lf 12550824099) (lf 12550824099)) (node (lf 65427317923927) (lf 1022399588314824718) (lf 65427317923927) (lf 65427317923927)) (node (lf 16577781975) (lf 8191048004439824875540) (lf 16577781975) (lf 16577781975))) (node (node (lf 3825410069) (lf 1080990363466727526) (lf 3825410069) (lf 3825410069)) (node (lf 8120639541) (lf 102260219150394) (lf 8120639541) (lf 8120639541)) (node (lf 17248805025) (lf 1022439171941974048) (lf 17248805025) (lf 17248805025)) (node (lf 3227925) (lf 8191210135125922136086) (lf 3227925) (lf 3227925))) (node (node (lf 6375858199) (lf 1144008871808548908) (lf 6375858199) (lf 6375858199)) (node (lf 4228358201) (lf 8053801036) (lf 4228358201) (lf 4228358201)) (node (lf 66527500738633) (lf 1022439174492110918) (lf 66527500738633) (lf 66527500738633)) (node (lf 3457359) (lf 8191183119025716002848) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1253511) (lf 100064618266629) (lf 1153025970560024632) (lf 1253511)) (node (lf 26941055131661) (lf 15301836900) (lf 26941055131661) (lf 26941055131661)) (node (lf 6107537483) (lf 117656066654294) (lf 6107537483) (lf 6107537483)) (node (lf 132507057660081) (lf 7305631307199385174030) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14027071633) (lf 117656804573260) (lf 14027071633) (lf 14027071633)) (node (lf 103916265447589) (lf 1144013269855338548) (lf 103916265447589) (lf 103916265447589)) (node (lf 122609976533143) (lf 140754333843470) (lf 122609976533143) (lf 122609976533143)) (node (lf 208915598884972) (lf 1153022669609173012) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 1269787) (lf 11543347244) (lf 1269787) (lf 1269787)) (node (lf 94905178124558541550665770) (lf 1144016568389845050) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1876195) (lf 1044959919260631078) (lf 1876195) (lf 1876195)) (node (lf 3211559) (lf 7969714100451206758426) (lf 3211559) (lf 3211559))) (node (node (lf 12013854883) (lf 12214435894) (lf 12013854883) (lf 12013854883)) (node (lf 4765294659) (lf 139646433427532) (lf 4765294659) (lf 4765294659)) (node (lf 909421) (lf 6936615359831718608908) (lf 909421) (lf 909421)) (node (lf 3178841) (lf 8191291205416773091360) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 548899) (lf 3539301) (lf 8191291207615796346916) (lf 548899)) (node (lf 1368103) (lf 12483264570) (lf 1368103) (lf 1368103)) (node (lf 109964384813188) (lf 1144039658134208590) (lf 109964384813188) (lf 109964384813188)) (node (lf 1859755) (lf 7010555458514021908492) (lf 1859755) (lf 1859755))) (node (node (lf 10403029131) (lf 638983) (lf 1153043563014766652) (lf 10403029131)) (node (lf 1450033) (lf 837768491838160948) (lf 1450033) (lf 1450033)) (node (lf 62127843418129) (lf 1144039658134405220) (lf 62127843418129) (lf 62127843418129)) (node (lf 2007251) (lf 6936804512115580141582) (lf 2007251) (lf 2007251))) (node (node (lf 1220629) (lf 8053751815) (lf 1220629) (lf 1220629)) (node (lf 93696104730989123407757334) (lf 100063611830326) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12765696389844703002698) (lf 1022439171270885398) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 9445881521099733975230) (lf 6493974572352735019030) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 12684894357) (lf 837764093791649836) (lf 12684894357) (lf 12684894357)) (node (lf 68723570860077) (lf 1080966173472718906) (lf 68723570860077) (lf 68723570860077)) (node (lf 9003056068993060733092) (lf 999900278990553144) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3244349) (lf 1153030366593335322) (lf 3244349) (lf 3244349)))) (node (node (node (lf 7158066364012550996100) (lf 3391859) (lf 8191183127821809025072) (lf 7158066364012550996100)) (node (lf 3288670245) (lf 15435874382) (lf 3288670245) (lf 3288670245)) (node (lf 1035937878814244998) (lf 1144031961552699476) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16175177901) (lf 1153002877996924942) (lf 16175177901) (lf 16175177901))) (node (node (lf 11611021453) (lf 16107233392) (lf 8191327260602071187536) (lf 11611021453)) (node (lf 3691421747) (lf 98962086936628) (lf 3691421747) (lf 3691421747)) (node (lf 14430134419) (lf 1022408384273760268) (lf 14430134419) (lf 14430134419)) (node (lf 8121147479) (lf 8191291195521168441358) (lf 8121147479) (lf 8121147479))) (node (node (lf 118209782145171) (lf 8322236423) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076653869361651925158) (lf 1144014369366687798) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12913288357382577635406) (lf 1022407286104293408) (lf 12913288357382577635406) (lf 12913288357382577635406)) (node (lf 3260681) (lf 1153018271696814102) (lf 3260681) (lf 3260681))) (node (node (lf 6375612439) (lf 1144008871808450604) (lf 6375612439) (lf 6375612439)) (node (lf 8523341879) (lf 131948912214092) (lf 8523341879) (lf 8523341879)) (node (lf 9076870068535266394310) (lf 1022435875420307518) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3162439) (lf 7010555469509138186272) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1368199) (lf 3416479) (lf 1153035865627951152) (lf 1368199)) (node (lf 1400875) (lf 131955757547606) (lf 1400875) (lf 1400875)) (node (lf 14027399367) (lf 131949449314388) (lf 14027399367) (lf 14027399367)) (node (lf 13577312605488510992464) (lf 6493947546356924235790) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5435957261) (lf 1144013270459334708) (lf 5435957261) (lf 5435957261)) (node (lf 33538661834773) (lf 1144013269855060020) (lf 33538661834773) (lf 33538661834773)) (node (lf 52232641372183) (lf 1022413881966198798) (lf 52232641372183) (lf 52232641372183)) (node (lf 66528440164409) (lf 6936696429023057936404) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 5973155865) (lf 1144040757645852679) (lf 5973155865) (lf 5973155865)) (node (lf 94300641405253634983526424) (lf 1035930175722324026) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 2105553) (lf 1022408385884373028) (lf 2105553) (lf 2105553)) (node (lf 3162391) (lf 8191246163922941165590) (lf 3162391) (lf 3162391))) (node (node (lf 1318945) (lf 100067638165556) (lf 1318945) (lf 1318945)) (node (lf 4228325409) (lf 1080989262411497548) (lf 4228325409) (lf 4228325409)) (node (lf 108807456308923179341512744) (lf 1044959922079203408) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3260753) (lf 8191201133424225517600) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1253509) (lf 1026915279751708679) (lf 8191246182614638837816) (lf 1253509)) (node (lf 33538393350157) (lf 15436054630) (lf 33538393350157) (lf 33538393350157)) (node (lf 59928820162573) (lf 1144039658134208602) (lf 59928820162573) (lf 59928820162573)) (node (lf 141303419117745) (lf 8560009904213916385294) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1543675923) (lf 9060384846) (lf 1543675923) (lf 1543675923)) (node (lf 134702591025301) (lf 837769592289312822) (lf 134702591025301) (lf 134702591025301)) (node (lf 8191327264458147414166) (lf 1022413882368851988) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1711436586065690684) (lf 1153025968144105492) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 50031738707987) (lf 11543461932) (lf 50031738707987) (lf 50031738707987)) (node (lf 94905178124557991190806554) (lf 1080966172667183162) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1876069) (lf 1022420481317765168) (lf 1876069) (lf 1876069)) (node (lf 3162411) (lf 6789140494130157486106) (lf 3162411) (lf 3162411))) (node (node (lf 55528357437477) (lf 12214550582) (lf 55528357437477) (lf 55528357437477)) (node (lf 14161584323) (lf 131948912214094) (lf 14161584323) (lf 14161584323)) (node (lf 909411) (lf 5903624713299868942348) (lf 909411) (lf 909411)) (node (lf 3342681) (lf 8560262115688654241824) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 1335429) (lf 3457383) (lf 6936768496512700645414) (lf 1335429)) (node (lf 88859811120682653817520134) (lf 14362001484) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1630279) (lf 131949449314382) (lf 1630279) (lf 1630279)) (node (lf 1941613) (lf 7010609501709550452748) (lf 1941613) (lf 1941613))) (node (node (lf 11476787339) (lf 14362402902) (lf 1153035866567475262) (lf 11476787339)) (node (lf 7583703085) (lf 837768492777685044) (lf 7583703085) (lf 7583703085)) (node (lf 12396716465226405969936) (lf 1144040757646000230) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 2023635) (lf 7010609502809062080526) (lf 2023635) (lf 2023635))) (node (node (lf 83418980840614172431630340) (lf 139646903238740) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 135802505339063) (lf 100061598613558) (lf 135802505339063) (lf 135802505339063)) (node (lf 104576584825607806998102042) (lf 1130491477735243802) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 17249059056) (lf 7969714098252183502870) (lf 17249059056) (lf 17249059056))) (node (node (lf 1548449) (lf 837764096744439852) (lf 1548449) (lf 1548449)) (node (lf 68723570810925) (lf 5637783628) (lf 68723570810925) (lf 68723570810925)) (node (lf 61029942616103) (lf 140749837393976) (lf 61029942616103) (lf 61029942616103)) (node (lf 3375425) (lf 1153043560733065242) (lf 3375425) (lf 3375425)))) (node (node (node (lf 565253) (lf 3539315) (lf 7305757426680649449520) (lf 565253)) (node (lf 7046832169) (lf 17046683726) (lf 7046832169) (lf 7046832169)) (node (lf 1646665) (lf 8053801044) (lf 1646665) (lf 1646665)) (node (lf 8523751535) (lf 6789077437138304417806) (lf 8523751535) (lf 8523751535))) (node (node (lf 9961593089371192508422) (lf 1089660) (lf 1153049061915164752) (lf 9961593089371192508422)) (node (lf 3691405347) (lf 1144013269854961716) (lf 3691405347) (lf 3691405347)) (node (lf 1531272257522516036) (lf 1022420478901846028) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 8523800631) (lf 1153040261392826382) (lf 8523800631) (lf 8523800631))) (node (node (lf 963870386017198214) (lf 1035953267681312868) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 9076653868811560468630) (lf 1035927978175676470) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827025) (lf 1022418281220735008) (lf 1827025) (lf 1827025)) (node (lf 3195149) (lf 7969822184643240591382) (lf 3195149) (lf 3195149))) (node (node (lf 1812127759) (lf 1144008871808499756) (lf 1812127759) (lf 1812127759)) (node (lf 8523341883) (lf 117653784674380) (lf 8523341883) (lf 8523341883)) (node (lf 9076870067985174806694) (lf 1022425980218163268) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3293511) (lf 7969786161343779700768) (lf 3293511) (lf 3293511)))) (node (node (node (lf 598023) (lf 3539325) (lf 1153049059767681072) (lf 598023)) (node (lf 10994520700901422022666) (lf 15435874394) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 14564270277) (lf 139646433427540) (lf 14564270277) (lf 14564270277)) (node (lf 141303419363537) (lf 7969687072256372719630) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 9731956877) (lf 1144014369836744758) (lf 9731956877) (lf 9731956877)) (node (lf 31339638464533) (lf 1026919679409291316) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311441748119) (lf 1022421578547707918) (lf 119311441748119) (lf 119311441748119)) (node (lf 1693419988264353848) (lf 8191075026037589147668) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 14563877015) (lf 9060712568) (lf 14563877015) (lf 14563877015)) (node (lf 101717040857256) (lf 1144016568389828666) (lf 101717040857256) (lf 101717040857256)) (node (lf 14564335777) (lf 1022424878559035428) (lf 14564335777) (lf 14564335777)) (node (lf 3359011) (lf 8191327228716233981974) (lf 3359011) (lf 3359011))) (node (node (lf 1319057) (lf 117659824472116) (lf 1319057) (lf 1319057)) (node (lf 4094042145) (lf 1080990361923141708) (lf 4094042145) (lf 4094042145)) (node (lf 132506789404873) (lf 1044959922616074328) (lf 132506789404873) (lf 132506789404873)) (node (lf 3473749) (lf 8191210140623480274976) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1384593) (lf 1144008872278605868) (lf 8191327247407931654200) (lf 1384593)) (node (lf 97318390292645) (lf 139654083887216) (lf 97318390292645) (lf 97318390292645)) (node (lf 12249124497688531337228) (lf 131949717749850) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 9445818464107209818288) (lf 8191093037137563779086) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1812127763) (lf 131950321729614) (lf 1812127763) (lf 1812127763)) (node (lf 9002857885867424759956) (lf 100060793241654) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9076798001593970114710) (lf 1022424877485293588) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 14093884496544902529086) (lf 8191327227616722354196) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 102264984453258) (lf 11543707692) (lf 102264984453258) (lf 102264984453258)) (node (lf 105015911211163) (lf 963872580879171642) (lf 105015911211163) (lf 105015911211163)) (node (lf 13134568226422340206660) (lf 1022435874480783408) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3375413) (lf 7010555466210603302938) (lf 3375413) (lf 3375413))) (node (node (lf 88255274378863047984037892) (lf 12214796342) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8338874188302428700867) (lf 117653784674382) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 811083) (lf 8191029985643268849676) (lf 811083) (lf 811083)) (node (lf 3473755) (lf 1153049058693939232) (lf 3473755) (lf 3473755)))))))
set_option maxRecDepth 524288 in
private def p30717 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18540539156a40f407c819830d1e6148167ec906907c24122901c033005611ca1fec3fd08e600ac25c46438c86169a900c6e70dd22e328ffc6e70dca321a8fec05909ed47ee84183e11ff947e613183a703060a428fbd1f30062042c112833e9f573eac76f82df1f9d47d60388027042147ce02a8057067d1e36371878c8dff1b8c37f46f78c521b8c37b51f18c521bc637186f08ef320cc3bc51efa0263bcc16f9068a3db1e1c42c51eb88e2434a89dc043008a33ec6ae82df1b15433686683e48de71b8c37946ff8de244ec37f47cf90661f3a87fc5250df91e3687f878ca3d3217c39683e2a38b12f48e2481383f6204a8f3c2b905c5204e316856707320adc1a185810f070b8c40988330f05479612c838f2289478e15b834306254786309867ea1e743cc34751df83f635728eec22f1add47068e0806aa3b701ac8e080b0a3b301d403c82aaa3af192c38a51d58c9216e2806d085201a15f483951d3874e0a4a8e8c8331025473e37586ed0795473632185a48e6b210439a806aa35b12748d6806aa36301ac8d881fca39718a42b3830105fe07cc1c585810de24726408884b10b1471e0ae80888eaf213c3ab483790ae20dc34747378e6e01aa8e2d1c5023a1fc43a6c8510e994716225850ea38701ac05591c18e7e1cca8dfc4a301111e1e42587869073212c41c868ea34746fc8d18c66a37f14942978c0ea37b0ecc1db8afa8fd31b0426c87e90b4946ee3e9873f90a21cfa8dcc3cb066d46de0778088a36b02dc1484aa187360e4455051b380d607fc8d8c7650e651cde39b811d10561d428d7c50f226b01ac89a87f2a35b1cd442087d4a3570aa4044476790821d9a8d4c1a7051d469e86683e2a34b05ac04451a38a5230128a3d14721a546861b987950a3d467e19f83370216057409d50d7874e435a8cec6e7057a05d487285190f2b1e543d38802a3371bac364864d0e29460e8c18714a3331ff426e87e790961f9a3e8c80b0fa1465e078808890c31e9c3ca481f9066207a37fc8610f1a1b9437f868906dd46568788852a327214c3fcc8630f1a1fe41c890faa28b1ba41d79144a1f71ba41d8817523220dc430190faa3230ec486747cb90c61f2a8acc4270b491cbe3979158a31f038c06145e58bca46361288366a31744d4035518986be420a8c3c4af09b546162d885e8a3071a841c048298c7e1bf2302c8290c0946063258712a2ff1b2c389517d884e42d242ac6e30d7a1c0227ec4fd15a51ca63948854a2f7124c32d514f8dce18bc8a7514d88de434a868c6e70e5e45348ac44fd8dce13f45758ac5155e18bc23790d1229b45343fc517990c61fe28acc6e70a3614642fd91588e071b9438151778c8e1c0a8bac64b0e3145ce42a88570f4145c635f87008e5f1b8c43088650e5e1ca442987fb0a36451e2f986ee8d3f042c0a042af84a60aaa156c2af00fe0ab227ed14715a513de27e869f09ed45be37286ef229245b637286bb0c861bfa2d4c5690b511be631786f8a2d709241218592a19315c42ba8224904f1cbc41386049003200486490f68e571cac40051698c5e459e29486e50dde214c39787f910c21e928b2c8570ff5458e37e90efa1de1fea8b0c6ab22bf02941fe8113006d457614f8658a2b7207443351598d0e1bf28abc5730aea00da8aac6bd0a5e1bf23e3c8330f8d454e32c915190aa215c416514f90c2453639788530ddd452e37286fea29344ec430481d909620723f4c81f10661fa28a3c52b1575451615e836ea287057c09c51418952136237ec6e50df944fe0b58366a27b1fe489dc86310a544e606380c5005601f409d51378206049a111c057044544d6415873686730b34355810f067144ce1f98436a263015c2d58224a25f011412181e704210c1618e835c85f70bec34c8304a25b015c1228222a2570c7c1b241078212041c3555129858a0e02893c1390da604ea7fbc45709493fc60a981571ce53fb67f88ff708a23fb27f8c453089e3fc2892c04302c60222891c5b108b64442890c5710b66187288fc1e7041e083488ec6ad05fd446e0f3820ea2330bfc17d86ad049e17a288bc05704c2089288ac6ed04c61872888c0572221444e02b82470111444611380350871443e02c845b011144367ff86551fe5442e7e0870b1f8544262b886eb0d921aaa883c181030a0c0a882c4650ce217aa3b2c8510ec9440e121805703ce089a000c011000e000403584290e621ede42787b6a2031b8c28d87f921ff1cbc37bc8530ded43f6371878d0f261cbc39588531002146c2f986f6a1f71a3428e50f984c60a4c0c88386a1ef1b9435f83c10e0943d687a86f710a61cbc3c6883506de180434750f58be217d4347836f21e720e44258790a1e3218c3c650ef8e52219286ec5670c5a4372876c34307c943ae1628302a1d31fe4255840b0e5e1f6c25f45918ade1642873c6d30d551e96372864708e21bf434385168e5b1cb43d250e582ea0dda871c631073e1bc2870c6e50e0617bc37850df90ca1e3e42b878ea1bb07ec2c150db88c217aa86cc6e50ff21fec397872910a6219437785ef0df9435e131838486c30b2c1e6435f86c2020c1af50d5869e1b7a869c6e721a312ac28b50cf8dce05d41b950cd8f3e432e43188608deb18c41ce86f4a1931cac43550c787f210f2862c6cd0e35179603e80830565178e2f180870bc9) (ReplayFast.packedGroup 6 0x31a948c26322514a26944914ca51f12ac941528d87ee105a945c6c90c9a1c4a86cd0d90a2e17cc2fd86ef22921bf2944c72b10d64a1a941c83521b2145c4329282a50f0ee438052858f4e1f52941c5fb0df94a06205862b095212fc3ef87db23a21f8c2bf84d924ff170420f85b6a4ef41e42698f42a2d716dc2de860722d649dc111527da2921bc293dc1eb041949e63f0885ca4ef079c2c95275842e107c2df527385720e54937527187e610d2937c6f124db46541b8526b8f8e1f7a8cec4af0a064672934c64d0d9216fc2db82490bd903ce0c880f2a4cf09241115265a2ca145a931c40d0f3a01aa930c50309b1497e41886db24bb202c422525b86820bf292cc72b0eed4676205919ca4af1ca4423525582ba04e2929c2550bcd49462e286dca49f098c1c348218dbe206e3fb87fc8fa30e941c3448f88e212bc40d882122ca1f443f5851f091e06fc26e524d895e140c869924b89b249263f387fca48f02740635245a3f641728a3c62b228d46768ce914ca487082c17e524190ca45948a6523fa27a1bc291ec6310de148ee12082330c8520d68b28729106948e609787570e4d48de04e918ea46b027406152338afe12fc918c7e1102948be31786eea45b44f4379522b8a064302914c62f23ee489e89e86eea43b039406251f7895e476e2378516a39b39e40da8e4ea397092c10a51a184a6179a8cfc4710a2d467625f87dd0ff9460e0198138a2e311bc28d515989ee13d425b8138a28f102c2bf513984a617aa3e6c7cd0fce136288fc0e3018943e61f98438a1cb01fc06048638a061b6a42bc0512439214601c91da909f1b8c8e5484b8dd24682424c24d06c5210e37690f890831b8c87a40c180a6030241fc2cd23ed1fa62b487e8907b0eec8ce483ba3e6467a41ac6e3228d20ce022911e90631b048ac482b8dd6460a3d2c5290f49209637490e48c8715a432148238ad2473237ac6e30de90c160ae83049033015489c48118dca45c21b9c6e906e515fe2b3857e823700ec08d45a58ad216920ffc03d03fd080601e820083fb00f40fe440f807e103a206c03f0819104601f8410815f00e405740ab807202aa056c039015902c601c80b0825f0134097411f8076047a05fc04b017d0876027821c843f013c10f421b809e086a090c03b0241104e01f84128443013c110411d80760472215c051085510b6028842c88530144214442f80a210ba380c6e50e01169e2b485a6901f215c407475f90c61d7a39dc8630e751ce643187389017218c40c47e390c61f8a3aec8630eb9006641580188f6720ac3d9477390561dca3b4c82b0ed11d0e41587428faf20ac41147bd90561f5a3ddc82b0f791c9642087248f6321043d8477190821dc23a7c8410e9d1e9e42087ba8f131e9c3c443f190160fc23f5c80b0fd51f8640587e08f93202c3e44605906618120f2c83303c9202641988308fef212c424478190961e023eec84b0fb91ed642588108f3b1e743da47d98f3a1fda3e0c79d0fb11ebe3ce87c08d8f202436347ab901220923cdc8090f351df6404877c8eeb20243ba476b90121daa391c8510e451ea642887ae84bf213c12f4721909e1c823b6c84f0ed91b1e42186c68d1f20fc3474777907a1a3a3b0c83b0d1d1d7e41a868e87e31eac1f8473b8f520fc212fc77704bd07963b081e48e731d7c0f2406b8e7601aa399c73900d51cc6399806a8e4f1cc403540198e4e0062392c72500311c8e3918018a44b102c315847d01520a4c0f98582a44714b41df817506e21a3437283730c061a242fe87050ff7219442b87fb0a3d45de372917686df1ba41b743778dd20dda1b8c6e906e10dd637483748ddf1b8c37747058dca1c1228dc6e70a35147e373851e8a2f1b9c28b45198dce146228ec6e70a3916062b385808b07159c2c1514380aa450a8ebc6eb23ad463e029918ea3ab15c48ea50d78dda435a8bac6eb22e946063759180a2ff1bac8bf512780aa449a898c245226148861218222a2d715bc8b55137808644da899c05922651a7e02a869ea2ab191c8aa51298dda44a288dc2432235448e1249122a20b0954882422580ae0892113c057044d08ae02b822a8873016421c443d80b210f221bc059086d10d602c84348877016421d50c780b2431a38bc6eb0e2d1c5637587148e331bac38c47138dd61c4a38dc6eb0e35431637590c48453015c114420f808a083a1c4c6ed071107c62ba81f087ff15cc1ff40c780a6031a2dfc5710b7d04ee02a813a827b015409e414180aa050209fc055027d031602980c48187014c06140b9808202e2093c043024d04e602a81388b2715bc2c945978ade165a2dec5710b7916ee2b885ba8b7315c42dc45b78ae216da106c045041908560228214842301141084213808a084a20bc047082d106e023841a8833011c20c441d808e10721c0c6ed07010e0e3768382870b1bb41c243878dda0e1a871c6e321c516562b785948b3315bc2cc52018dc648028ffc6e323fd47d602291f4a193015c8644e1384ee09cc70947218e42006290fc0d901ba3f2a90ec4432359486e0d68e948183030404f80a10c394866035811b0e9a1cca90bc5c70692421290ad05f20b61b6481c521394fa0a7c4c05211887215cc1fd86aaa41f1aac08a9208a41b185c13482670d56482e25a84b7006d482630b9208a38b054401f91c4a413)) (q (ReplayFast.packedGroup 6 0x1b743fb882ea3cf0d3c8f353ff85960e028aec62722b94ff62ee86490cf14fee325917ea7f318143b0528da51a105c1f984f4a7ef47443ff53f58afe11e49f9c7c910294fc6230841ca7df0adc3af53ed8dd61b349f5c2c30d554fa614f83e2a7cf09641b7525b90d2219c8e887f70b021b740f9925a905b082c31c828c901f203c416484d909a219a9f2c5cd0b024f8436e53e38b9a15fa9f0c80f108d4f7e865914aa7bb0b2409182fea7b70a54148820504ca00da9ecd0cb0df94f5e1ca86f0a58f18e496353d585be07f29e9c10f021a1aaa9e8c0d1015a1d043d3848508514f3e25e80f7023d0b3e1678267070d4f3631c8592a7970574123832106c54f2601c80d70e4d13962d684e508714f1e0698039009a03dc39b53c388ce17a49e18598a78b07e420853c38bd64f0631a85e8a77f154c2a8867ea77b1ab42cc53bb897a0fbc20653b980a201347ab53b78c9a1c6a3bec7330efa0a929dac40d0f3b1e743a353b3810e4cfa98ec08326394ec6009821aa75f1e743aa53ad8f3e0f928a9c62322a54eae2238734a753021c15850eda1da45cc9d3c623067b0e6c3784335867a1a8419a53a582a203dc269812ea747207c3b0534581be4d129d0c1110d554e7e07280c2a73b03dc08e539b83d608429ccc24f0062041c17c87538b1608423a2c06700c601a40fe876b0ea61d149cbc11b001e02aa9cad38303f94e4e19283190d554e4619586aaa71f1d9c3a080aaa71b163420c538b81f204729c4c4ef08694e1e3a6811ca70b10dc2ee84a48ec71db43b153838ed61d4a9c0c3f3082d4dfe2c48418a6fb025406f80c2a6f71a9c34e833a8d0b1a143459379a296437c1b75377849608428a9d1530ddd4dd6126820ea6e70adc1a182e2a6e30784100821f0aee166c2f4536fa31601ac3ad87af025e0054214536d889e036c8d6536b8b1a10729b4c6ed130a1bb49b4898d95460e3c4c653698dda4d9e1cc838d13414d1604a80b897032e041c88c6c909b1fdc36e47eb8fd6213286cc52521b1267e9a2899ea6cb12bc2548c4093370e744cd53638bde452a9b0c6b90d6e2cb29afc75f10894d7615e8840a6b747242bf53598d120dba9abc16305e20d9a9aac23104414d4e0b18302a6a337346b685a31bbd4d3e18e813ea69b1ccc3d585daa69701fc03e8366a6930c749a3c15d06c9267e1c8899ea68b0e741c78b98a6871aec8b6915b10454d0604a80c2a67f02141b250f988aa43e299ec7f710cd4cee0f081fca6730a0c10753379a0a0b846b0533581c60aaa4c2c39d07220e6c4c250e78dda0b2c873533182b604fa966c0e101891cbe3978c7f0e5e4b3464083b9179a18bc377885321964cc2999c11b0e9a1d62998d17718154cbe0df8e6ca65b1e0417252cd8e5e14e4631854125aa2c543628bcd18fe18bc61e84a90dde21643f392cd18f9459e1da9166a6570adc9604e0985be3822994c4a925994c9e16583c326161c52992c2cb07860e0a991c62b25d94c863a18750a63f0ae41c68370a63b01f4158531b88de11f298cc29707d14bce3598700a5cf05bc1c35167825a1b1498a472f8e5e29f287ec17521f92fde1dc930e8e5f1cbc973872b10ba48bc5134ba981ae127c4d5d1bb015d1cbe98c89ab05964bcc1dc930f0e561cbc0b7924f258a459c5d4914d17ed26ae58a89ab076a1afc9478701229e2eda98cc5410df64b544d55317821604ea98ac34326270adc18a52dd876a05d496e531184c60e9c1c0530f90d6217438185ef0ddd4c360968314a1fb0e441d890fc8e2b1b341e18714a617184c1c452dd87224b72984c2cb0d554c1e35992dea5ff200c395886110d64bfa982c1fb0b014c0e1e08810a6030adc41c52ff877e1c0c38085fd0d120dda97ec6b510714bee2fa86f0a5f31ab435552f782ea0dd2973d2e702ea2ddc8f58b68a5ab0f0c16586cd25aa1c52962c62f25894bd62558518935726ac979cc5b254a2faa976c40b0b054af61058302a5730f3497749ab962a14e495c92bd0a2e1cac42e92ed13561bba976c85d0dc60adc1cd86f10be218bc9768776935718bc55683a5058a187c31786290c6226ac5eb820b10854bc61d29128a5df0e9495f52ed8d8a2f0a876c39b21d94bae12582b0a5d30d2436f52e78a32146c255847117ed4b967f1837b1ee94b8e3c4868ea5c318bc96f52438d5a490a96fc6ef22921c0296ec2bd21f94b6e9068386a5671c5c38c86a125654b663568590a5af17fc28b52d58c264b4e1c4819307014b4604a8036994b1afc35c8ca4a59f191c87b52cd825a136e28184daa59718bc91f52c9825a109c26e483d82b204e2400c175107a14642fe8800a58f082c2c952c58c6226aa961c6cf0b714b062b486c310714afe1628382a57b11c42378ba89e9b06ac0d78f4ca5771d7c4295187825a461a95cc4af095630c295bc2bd06e143f687e8370a56b057c09f52b38c260e028b0c7090e0e458488a52b18c06147a957d13d0a354ab60b38364a5570b1417f52a98a6a0ee48bb524f874e493a7afcf5f03663af2953c15b02714986254926096631d343984b21841618e42cc4b1596422d0c59892a70a562c52953cb09254b18bc913914c86e70e3c12c8372a54712a425f52a184c60e0294fc2c50d554a76054847ca5371cac4358700a1b31acc86c529990ca4a5e39486eea52b18a43775293813e) (ReplayFast.packedGroup 6 0x9541b354a7802202b2a52c233045e40cc1799002a75701449d554a3803a009404454a18036008c04442f585ea0bac355549f8886120c24c53978e7e4e5aa4ec3f50831526e231949989c210d2a4bc2eb04214e2e12a85e885db049c17682f70d55215e11c803d02a6036c42b409b829a4e2a04cc09901361872a4ac4e313554e36230938ca853090ca145493865a44b239bc03b0e6d524601d8151089e1cda057c08d08ea02baa16c637285926ae0af931681cf01040738088893711240688475011a26ac24d548f87ee106aa46c4bd0e960472a45c0f905be046aa44c58b225d521e0af84e30275521601a8210a907444408e548189d6043c09d547f8216450aa3ec22f03c20802a3dc255049a164a002c7bb23160014214527188aa49c2a3cc465094951de01f844b231551d62698d1aa8e751cc6bb83e11b1551ce1ee83df1ae951c604e9156a8d7185ca35546f80aa015c9bd4cf599ea356c6c582e119f151b60668ce4a8d70a4c5738290a8d333cc0a88d4c988b171c622546788ea035c0585465849a4d22628c2dd029e046a5efc57117be31442058be717c3170c5f04bdf8b9a17145ef840b189d2b762b7857115b22b742e38adaa8af04548ab5455a8aa371c2248dd6a3bb515c8ee8d60a8c70b8499d54618ce6178a680c155029a3402a2fc321044d51763a8811ca8b701140208292a8b3034c9bbc08f01552b9e2b7857526ed2b8e5738ae299eb516467d82db19e9516616e82df1ab94d4e1af935306c9515e11d82351aad5156228844d1b8146c60f091b0a8a7513c3984cc381a6036c66154518e6a1cc43a093978e9a4e5aa27c74d0241513607182b0a8970bcc89a5449809e012c66a54478caa1df2a22c0f92389510e042808706cd33f667e84bd1b6931462b7857118ae312662485c318a12b9e2e18ae6a8832b6c2e28ae0a87f15bc2b882550bd202141b351358ade15d489a543d9b26364423a8cbca87715f46a454398f661d6aa1bcde91bc61b646ce54358c061472a19c56f0aea093c10852338c56102c91954319b9212f46f1542f9a9212f46a6542d855219faa15c56f0ae61062466c04311994f2e6b08d0505be36629c8c56f0ae2313462d85c318a94b1e6cc83e11b0546163b68726a26b093410851238afa0b8a6e7cd3f1a6e0b7c6794cef9aaa36741f08d84928b373c6ee84d31a2d245e1228224919b041404b9156886318fc359914a86731ab496342f988b6251202dc04d00b6393a0f7d1350a1104f622283ef097a10b428587bb0fe5017e31c859080b7013c74580511d6a07bc02d83211d3a017c35684f31d7e0be422d84551d8a04f475642f98d5a013c74580511d6a244c75689451d8a04f636c8927122e3a0425e82f91c6d017e0288eb500be13cc75f405fa26e38dc0278e8b00b60c8474e81ef00a23ad409e84bd1d5a115402f413d809e3a2c46482df1d0244bc2c58ec50db2245a02fd1371c6e07bc0288eb507e6017c489405b83de014475a813d09ce3afc2188cef1c6e016c75683f312261ab402fc589119a3b1202dccef1c6e014475a813d09ce3afc263804f1d1612f402d88c9067215dc8978e8105be4f2c74e405b897a131c004805b00be0b4c08f91118eaa1f642844cef8862014475a813d09ce3afc0f7804f1d1644dc17c82f70d5a3a0474e89131d5a249c762894584924612493c6d90afa2512489c3f3083110c60288eb5027a139c75f84ef098e013c745843108b6115c22a91031d8a3ab4740857d067212f471b81990ac90ce6006805b00be142420887b30fe504f60278e8b00a23ad48918ec506723afc4898085010e115409e8ead020638dc25e89170db20d9474e491386723afc0288eb5009e3a2c8918ec5028207bc01981031c6e233435684191d5a12f448b89130db215f474e82f51d0123360f7804f1d164f2c74e86d9122e233425e82df1d5a3a042c784188673014475a815f067107be0288eb503de13ce0af84e706731164289432b8b6a089a0f7c1ef1cf2056c0278e8b00a23ad46778ced06560ce42da93d302710ce60278e8b00a23ad46778ced254e00cc018810d044e13cc0438438865707bc73c815b009e3a2c0288eb519de33b4196833306560c8419c84f3027507be0278e8b00a23ad46778ced03de13cc4939111065a0c8475583d71d3944460288eb519da07bc677804f1d1616d49e9814109e713b427986aa83df013c7459111065607bc9c893471d394e461f0912d1d29444612282471d2a0f8474e50f98e9a046a493cebf009e3a2c0288eb519de33b487c8ead2222440c8918e810b2e3b142be8913124e140c4a25111a2220cb41998321067204ea888c085010610e488883fb06664e4289bc159226d50a60f3820ca84f16fc93385b6a84b038491a54238cde198c30e542187864312a0fc40b27e9507612a816706cd4a0e255852925054f6635f914aa5974f64422525b8c52171492d4683a59647da340c6830c0e1a02418c5691061506e89e851ca8331bbc89e919ea82f1bd48a8915ca82b1bbc92b86da9f0b3e140d89066a4bf19042b485c724bd504e0ae813e9017202c429541190b6202432b50ff8d7a43faa07c639052150362e686daa6131bb4984540b876e452aa04c24b0555497636d925d0b49501e1648107060550168a585fd06dd500e3c087f710720b9425d86dea803))) (q (q (ReplayFast.packedGroup 6 0x19608390330482411c11c90030466407c24d8f31045a00c46bb8d7900ca04149cc8f7d0b5e089c19781c12075019608390330466407c116803100ca0892088c4bd07de4e94a1c841080cb00cc08390330472400c1209047271a40f47718233203e126c79880650b3616c481f81112086444426983510279044608390330472400c12090470466407c018822d064616bc3a9849b1e6235dc6bc82cd0a2605a47da94d709363cc408894ce859b041c8198241208e08e48018031045a08442c38753041a08cc80f849b1e6200ac012801d1aee35e490582cd0d560a440888f7d03563ed43ddc16901cd0c8e0198107206608e48018241208e4e3481e8ee30466407c24d8f31045a0b4c16482ff223220cc35685b10b5617b481f863722224efc82142cd8062445c2d78223059a1aaa17bc50b270e1fc2084c58d0bd1041e191849b1e6208b40198107207e501c16982c90f76042477194a506064e3417b54a582123b8c3dd940705a6041c81f832309363cc411680330d5a537c17bd03d2222162482141098f76501c1648323045a00c46bb8d7902120bdca5286ab203e16bc113511189a601a403293cf097a44423ddc03106461eeaa03c32306bd1eee1169047046a088c80f45b5837e3a3a17cc5b1044d041e191849b1e6208b40188d771af21eec82182f9020e3b8c956835f06ca3ed416982c906060214a039047046a407c11385b529af1aac08994cf83563df2a03c49b1e6201a40328033271a40f425e93cf0eaa1f6428480330657131c21a4107864608b40188d771af2058c0838363294a0cac80f53c5a0824d1e22b843485f30c8c1af86970d2235dc6bc82f50d5a400c117823b203e0be482347bb864608b42c4c16b06c90c8e0158025003a00c40198d771af24d1c801822f0476407c82383230f7616c4a6d920b05f24be42c4816b295116266bc8d77268e400c117901f06460b340158031003a0094019823b208e1eec2d894db24161aac17c8589207a4be407a849b1e620c1c03284c729ae04ba3ddd03f268e400c117901f064608ec82382cd060e126c798806900ca08b407a802b004a007401880331aee35e49e2816b08ce5354263920b025e1aac3ad937f0f7640f41f7842d0b3617a497c94a8a78b40fc82180f509363cc4183806509a604bc3ac87a90e9a4d1c801822f203e0c6c81d83230476411c1669407299e40f41f794dd00d201949e784bd2789533e24d8f31006635dc6bc846108321624a6786aaa80f4d1c801822f203e0c8c11d904709363cc403280331aee35e416994070d5a0bdc77193cf207a537e2308418a68f0c1c24d8f3100ca03d401993470da20c8c369901f046a411ca6a904329b640fc269812f0eb21d343d494df05a60bcc77193cf29c34e3481e54df80d208b401882110aee163481e83ef082212f4a6ecee302c652a2a6dc45b0871535ea6b9042a68f4d1c8238235203e0c6c81d849b1e6200ac0da81cb1f6a3a3ca6cc0e10185535e3ac874d00ca03d4a6b8ee3097a0472a6bc22d02c60d9aa67c11303823df202fc20d00be08429a3d4cf268d53560b594d4a99f35dc6bc93991dc60c1c01982d305ea0d6c25b938d207a533c82194d588ce144aa67c49b1e62019401993cf0e961d5c9d2903f295f116c21a53479aee35e4166849b1e6208b401882110b161aac0898f7d268e059ca2fc1ab1f694d1e1168366893708b46bb8d79268e126c8198321064a407c11a822f208e043c801449ba68e126c6bb8d79046608e4120901f2006411c19994cea68f08b49a3903302ba517aa44c025003a11748db534782063b8c9a3808502be056c82194af1f694d1e1209047045a00c4119901f044e16c481f80330472400c6bb8d790b5e4f4ca44938d207a0fbc169859b02063b8c034806501ea4d1c82184bd023e1d2c3db842d098e04fa9a3c0330472400c1209047271a40f423393470a25533ea4493d2a68f08b426393472066517ea2f8362a68f040c771806900ca08b407a80311aee35e411982390482407c8019047044e16c42d7859b207e4f4c1f79489085a0b4c87cd0f90f71126e116810328be0bec018810d05fe1ab4107826d00664d1c823938d207a40cc119901f1dc604c4196903b09360f5c7da449b8466407c17c903f045a03d424d846720860d4c8e2449b804a007404485ed01ce0384077864f1c2a3a3c82084850935517e9a3904728be08b46bb8d79299e0c84368901f021e08bc80154cf82ba08b41b25347845a08d4120901f20660c849a3545f845a00c4a679047046a090480f945f2065533e16981031dc601a4032822d01ea00ac6bb8d79299e4f4c35685e90102116c232846708c240fc8209043207a12f408f87510f664eec23a8e15033a3ed4a69d4c929a3030c74754cf82060434116869105fe05741928364821f043c01893d305ea1d4aa66c227203d52be0a88033298e03d408e87550fb201a4284850f098e0d4c8198435207e134c798810b02ba52bc7be54cb9d1e53260d981ad1e62042c7be54c7897a531620b903ca5f30b0c97c54c380660fb409d84c7085153061f98455082d52fe0c18f7ca97b035c23a80aca977153c82454b9811e02b2a53c7d50fa61e9c39f94a7296f110c21454b584aa0222a59c1cd1d1d52c69e9813aa95f06ac0d78f31269e40eaa56c103027552ae3668716a953) (ReplayFast.packedGroup 6 0x40f41f784290f6e4f2470a81c3297d0a2e012801d01120384a59416d821e3cc40b48025003a116404480e11d1e15240e69044821f05a4012801d021e40fc22c81df0111043e0339047015e41040738ee30066043c81e845f082d043e028810b1efa114401d8065033a3854083c08f01ae4704a5e40e79dc605340a8810f1f6902be23180e680cf3b8c0128067015e05340a88fb50516410a057c067015e400c7718025003a041c821846705163ed40b6808901be532a0b6c02505163ed4233806501ea00c40af816b1e6240cc16f811b0e961d443b6876902da40fc191832f060e088a197c0f502361d2c3ab812f09ae48142a390448647407c903937085f3056c0b39206820f3b8c19180670066446407a8065020e4104a4880db033a3ed2083c0671dc60c8c0199119020e03d408e875100ca119417c903d28ee06747da80cd26823a3a17cc033082d041e03280f5019203aca48904080cf3b8c1918e150f760cbc033904302a20d4407a80650066041c17c93850e6e111421a903e86a3019407a843f08ca0d4439b42f9898e38543dd80f51dc60cbc033904302a204743a587570d321a5c3488107294604cc7988115025e13ec1838031246a0be474792072992059c7da410781ea054408e87510646019401980c928ee4dfc81e40678646019407a8025003a00cc233937f207a019c79881450936022428980c90e6e1104224903f20821384083449b828a01940b4849b1f6a40fc22093c680cf119c191806501ea009400e815f011203240338737088213cc81f406782163df4047801d08ce00940af808900ce05340a78fb52066039c2d680e129aa410474784c709ce40fc1f793d0865f3b8c6bb8d7909ca05140a8814f1e62410c819832f27a5139670a84e501924e160658e8f223b00ac06144e58f7603d4771832300ca00cc39b843f09ca112ca6244e59dc61eec19180f500ca1cdc21f80332086531421f80331aee35e42208449207e410427280e727a63ed40b68f30880f10fc2bb8407083240f23ddcee300661eec8219119897a40f488bc461082d0c8e02683231e6144469e984e90a251eee23387bb1e62042c0af8f7d0a2615542718fb5036241123ddc5551f6a14f414ac1b720890a2e23387ba827b0a2c306829482631214a6840af9dc604c47da80af00664e3481e84bd021f155482140af9dc602bc798810f064604c47da815b027a019407a8025003a1cdc064808908ca410406b8753833a3852087cd771af205440a790432066043c197c4e929a90c8e018803300a2013c3a9903f203e04dc22d85b108710b360288736826300cca708ee3015e3cc40a6813d00ca03d40158025003a00c4166832320821194044815f0262410c25e8753065e1cda3a9c051009e40fc17c901e86470b3409e80af1e623b8c06d85af2086057c23383228b5f036c0a6806501ea00ac1b1c4bd0e6e012ca6842cd9dc602bc798810b1efa053409e806501ea00cc040807d01920b348208323208612f439b8051036240fc9c4904486473b8c0a680af1e6235dc6bc813d021a3b8c01d8065006213cc289903f098e13a4271805127a6043c82287270ea6446424187b70b3610ba166c0c9029a019407a80e51d1e012c39b84bd0aa2410a09ec0af1e6200cc21f8323207e04f481e844b017b410c2738434815f00cc05e903f08b604f481e80af0896112482190412936041e82280e7036e3ed2073c16901de528a057c0bd207e04f481e845b1dc60514026803b00ca00940188033020e13942d7807d01921cd43a082cd02da3ed407380ef01c238548208e8f015e09b4106820f05924472166c02b004a00740188d771af20b34a6a830724160bd41b145af803a443c24dc1691f6a05b622d8033036e52648224107817a40fc09e903d1dc60514026812900ca03d4015801d208612f4083849b0b5e443c0b68737033a3854419c0cb29a116be25e8145009a019407a80c90e6d126e0a2804d00ca03d424d87368b5b01f407380ef1c2a11d4820449b88b6007401980c9221e059c7da80db270a4102083c0bd207e04f481e845b1dc6051409480650062084416982c9279e1d2c3b681072232166c2d8901f240e0882083c0310422116c0198d771af217a42d682f5096e10d205ecee300660c8c0839043017a53821a8c0d7208102f62698145009a00ec032802b00620fbc25e8351279e0b4c108857708221eb43d487b7017a1cc21a8c4d3009a0194015874b0ea21edc8c580bd8852032405e94d0820f0c8c0838ee308ce04f481e849b060e04a4012801d006203241a8808889370fbc1838145009a04a401d806500621c9c3db849b0b5e089c1b292068b5f119c2cd842d098e144a24dc30702520d460b58223240d0c8e220813d2079041e77181450076041c821832309ae0d1629e9044865f0334a68432388ce013403280f5004a0074097875b2316032404481691f6a036c82094790ce24122166c467009a019407a816b2946535406484c7247104f6019938c820f00c401994e1274a1d643a6814502224f3c2bb82d304210196018822d00d2126c7988107206608e41209003208e019422d846708c240fc821903d027a3b8c88882d3068a08442bb8110827b126c7988107206609048238065010208e48018233203e08b401580311aee35e49cc85af044e0cbc81d81cb29a1)) (q (ReplayFast.packedGroup 6 0x21c0418017098e0a2c0738f3102063b8c03380870066024ca63806481271114049903e80cb039c7988017026240fc2669045052a01440818ee301ea019439b816929763ed2098c03300ce021c19580178262412400b903f01ce3cc4277904502163df40d881338ab63ed2098c017207e019c04380bd806610d2049c0e71e62019c04380330126411c22980bc812700cc0738f3100c60a540818ee302163df4033807f00ca03d40158249049e095480f900320660b7c04990430266047c3a887430ed24ceca3e826d080e52e405c8e148127039c2798f30802f039c79880670106021c0198d771af2005c2228441088e410c81e904726fe444200bc0e71e62040c77180670126407c12390330486400c16f829502163df404380650066522c3a587510f6e1da40989045059a10a400b83ef05f20802166c06700fe00ac24594d08263039c79881031dc600ec0328051052a019c049901f0486400c123903302163df4a458751231601fc01581691f6a0b34098854d20810b360738f3102063b8c01d806500a20a543a8918b0e961edc0338093203e091c819824320060b7c03f802b0852005c16694d08127019c03f802b0126534217cd03d0aee106217bc1b11ef9024e033807f0056024c098848b208241142a694c91f69024e0738f3100a20a540818ee30076019407a8093002e10a43dc87b70e9a1c9c06680d11f6a410408e81330abe410a049c051052a039c79881031dc600ec0858f7d00ce0194049842f0b46411c1278255200640cc16f82cd23161d44a4542cd852a039c79881031dc6019c03f806501ea00ac0658e150172046c13693948127039c798810b1efa024c02881031dc600ec033808701ea00cc3dc872307de531214ac0e71e62040c771810b1efa019c041807f010e00ac0a890430a26138c82280c3038e3a3a145c513208505b608993a0820b0234082413380ce021c1974105819602b2073c0e71f6a019c03f802b01863a3c0df81871ef9039e033807f0056534a057c1e10435019e033810502063df4798945f00ce058405794a3020a3df40818f3101c216d2057c06702063cc404081051efa00ac0df94d080cf019407a8025003a3b8c033904701ce02bc821845302da04cc145815b052a41040779489011240f422b84bd059a40fa14ac16d0516056c05790431dc60a5425e903d05ee0144025903f1d1e115407094a285ef3b8c0579043052a00cc17b8081298d0bde77180f5005605b40858f7d051602bc82180e700ce411c2298065026600ec8c5875102360b4c398873f0062067470a808f015609b4106900305be40cc17b81c529a10bde182903a852b05b4145815b0266019c82380af2086114c0738ee300ca03d4012801d0e6e0474028804b000e1d4481f8e8f0e8603840448455207a52f43a9428b826605b40339047015e410c22980e71dc6019407a8fb50516410414a903d097a16bc8e2873700fa1b640279033203e0c841b2429582163df4229806501ea0a5439b8051036240fc82284ef24e10a56015832f0102534a145c16d021606a4771813300ce411c057904308a6039c03280f5005603ac1918363207904ce064816d004a0074099808902b63ed40b4c0cd01a60bda099c2f9026640fc0b68067208e02bc821845301ce3b8c07a803108ba40f41f7948d0f6e05a421685a3052a407c19090330db247120b4c02b015e410c099903f02d23854266904526fa3a3c066854d1f6905a60648832826703240b680af20863b8c0158351051604cca5184572082030c0b44351897a530481e428b81ce3b8c07a811d019205b40339047015e410c22980e7004a00743aa87d9051640f422a808902ba40cc1a2c6d90a1d0a2e0648067208e02bc82184531dc600cc1458fb50b5e4f12145c16d0192056c1a294a282db019c82380af2086114c0738ee300ca03d40198f31009a05b481e84bd0e6e0a2c26384d3207e10d41a2c45705f3410406b80d105ef38549be8e8e851704743aa87d908a614220b6cf31009a019c82380af2086114c0738ee30076019417c82f71f6a0d14145816c868b114c19782f9009a00ec03280f508ba410406d872723161d5c3a8812f02360d0c169944320650cbe01994c685f300cc26384d3207e115421a42f785f240fc22a8f31009a019c82380af2086114c0738ee300ca03d401982f72066059ca5180c9298e1cda17bd03f08aa114c07a80330db2531c17b42f99e6201340339047015e410c22980e71dc6019407a803305f24e943ac87570e9a04740ce8e152792410422e94c685f33b8c033904701ce02bc8218f31009a114c01d806500620c1c14a82f91c2a4df4747832320821214068842f0f5e01aa191c03308ba105a17cc031060e088c1838f31009a019c82380af2086114c0738ee30076019407a920705f252241ae904105a6035c90c42958b36168ca66428b81b607ba0b4c0d11d1d02be0578fb502d240fc22c8033086a139c27082951e6105a60578fb502d205b6820802b29924e7c747416981ce019c8238ee3007601940578fb501b6111c02880f523161d4408d82d302d23cc40d581b7036a3df4822903b02f60f2c385913f240905a60578fb502163df40d88344815f02bc2a49044821f0c1c1e240af82da40fc0878f31009a019c82380af208211440b480e700ca135c241828b08be) (q (ReplayFast.packedGroup 6 0x4e481b807d037648d47464f2f9e5e3ccca7492349e63320c1a48b349d1f0f7482281b703763cc474794eb8272539603e9234a9c312aca63c52b08e2147a8bdc64122f54396295914c9eff442c78b81cd1ccd3ccea7281b71c7b06ec71e4e91855a395c0be94c70a8253848254e579d221c2c1e18f7f0e120ab4376855b1cae3ccc4e894e7058a3d9c69d910b070e071c0e1860d1cce3c5c060934500fa06a409181389caf0f0c376835f058a0e1c30686171cae3d9c88581c70386399c8728f169caf395c0d681ab03623cd48728e929caf3e040db81bb1e0e395c872d0e5269153a603f807d06c9539e1ee82f6a92f077c0604fb78b8e19627bfc3a513a20ab41af855b1e673dec7d949d193a22bac1a18b4693a30d24a4b499393a20d244c94e91855a3dfc748904b0362531a748c54f0a723edc0d681ab1d22206479954e5a06e3a4c03381b31e693cbe81b81b71e5d0bde17b90449ef73dec0d890369933328c64785c51931538e2e68c9ca9c3031c0dd8e90a9a3102ca6890638956418aa6fc7ff27cb47443e39224a0cb18849f2506388de1472774cee920ca12f483154dda0c240d41ef8fc6a9b71ae49af945ea9af203c32c54d38ebe2032a68d3f70b05533e1fa861ca99b09441b254cb8c421734255840b08de15fc9fb851ca9930f341c154c78ab63edaa62c06b0f8212622cbd4c10b2d52fe35b85030dbd29fe53f8982a95b52b45768343169110ce02c8433006d05a61cc8168a977170c65054b382be04ea83ac253056529fe14f8a7e9e7f41fc79f84d720e932362e38c8ca91f523c35554ad869e0d2454a54a789561472638cc85184e148c63854a58a26057c0b58334a087140c82c482f905e0eb482193e320a5410e1d6871f2086414ca4fd3ff0c264312821c71f0a9e151c29c9213055a2a0452d850320860f4c7df482f874e20ba829c3b5140120be38f83ad24260ab45408a7d294e527c829936f294a18f42e3915d105e1fdc9038a00a0a72a042a3854b0a72414aa53c541294d09f6313827ca0a728f452d8a2b0a06124c82954a78e3e1b3416583ad0e36184c0c98388a94b0ed459f549f876a264a2d4c645084e123c2d4549b805e12e2a4cc6e7095620daa4bc34f1525524607182b290ab0ee42998854a91b0ee42968700a4cb0ee42968702a1ff43fc257852524ca2192a45c6370cfd522692380c7013e0e1aa41c1ad1d4d51e69a7813f02b20bfaa3bc12d0a4e3d8aa35c6b30d7e2c8aa31c6290b01517e2e692078d72481aa1cc04500f2010c03b836505f54abe23792af25294d4e9a982fca80f08140f85401858a493a426c84d08614ff638a8613253d4f9e1c886f110a643c41d986bf228a17f493e511990a617f488c53e384c64ffa9ecc52d02ea1c0c38085fd0bf61a1c42553d585960e1a9e8c46f22014f3ea008658a4fb49f48a551bf894246fa9e3c2b907264f9a622c5cd18894f161a386b90db9104e1658412a5b71bb496d47238c461c8a001c4450005024e06b809285db058c176400580a200129b6c15526d9123e295848ea49b1adc926520d8dda4832908c059242102c622480b08fe711143f944298c4610a2088c44502214f0e0a393c6a77709549e146858bee1a12994c6c5265120062968800a6d719349b5434588a60d123f4c14f0fd11ebe22e87ae8b5b01542d653b7829e522a97cc56f25f14e961179462a74311149dd539d82964f3a928c23927a91cbe290872e8e771ad4928456b8ad61cea0f2c56d03c91ce62b68738a733117c28943f18ad60fc2820c0e9208104261278108980f093c603472788ca1c9a9cac24d292d4e260ac94aca67708bc99d53878c424f8a9c2c60928d520c63228830a6ff18d49fe537988ae4e2299cc24b26714d3e0ae934ea4771aec91d52c58c464b12967c535259d190e35d864290471aec411405b8096016a9b8c45512254dbe36493b696431ab4590522183ce4882899c4552265446e022911aa6d71b24a1352d9836606dc74d529f87864ffa391d29927b10b261648722a4bf1e4c395851ca40f0d2436e51b782de493a8d2c15129054466878836ea22353042db50b78f2a0dd22f7c5ef0bea4de2857c6d10b7d411e12891a4a083092c14182b2a07f092c106503d88ca19d412985eca06720dc3c283128f3b118c2894413a49e0aaa084c461021102c606b847508261e74058400380a2134c9b7800500061d6c097501f809a052c39a5003841a4b641074f7d83c207fa034c06900c202c43ce840e9dc7039491a4e1588c24daa6bcc251263a0d92603c58d042120ce31b867c8fe71334286434582ae0d123d8c03f0f621cd4006840c8fd30b7c09047bb8052105a3dcc6070c260a323d7c04701d6022401484188ea703ac05c40a3814a028c30e47278cea44e2391c2c7006d16d601a820e8b5f18bc23784788b5b056c8db450f8dda4a7a279d24f222a13960be817b22ad138607180c0893711b423c4429853e1bd48a8865a880f15cc2b886a50d3a13d41b1c457086d0d461a88c070a5631a21a8c5310a4e3042197c64d146d0cae2b4863d104d0c8e75e84d31d610c167568e37097a3afa17cc20703e10b36360850324bd0a5675e90b7090a42ba145c6070e3505a60fd90028263109c2e287e881cf05149ce4093a93e120ca53406782ba0c7409c4065a3161fcc286401780ce) (ReplayFast.packedGroup 6 0x45e442c84ab20c614742ff8471169a1b8c13183a7253e2bfc3cc8aa694470ea431186ef10b21fdc42d91d10dd6288c0b79401140a3f2450786ad067218e42e08fbd240e27b2511c6230dde214c8bc9063140a21643fb86eb04c6264c94f8709191e27bca2f8a22a5b305d4a7052bd82ea0ec498f519184b246427c2c5691f094ade87892f68f2b0ec40ba90630f2a4c7a94ec493093548c69188582a5231894a6b9146a4bf130c98d8117015206a2328c40b0ace11bc31291d10f8e18148a3865108f149661d792b6a43f06ac18a51398c9220ca049c0931509445e9f9931a9e730ec479c510b83e6479a87dc5690c8a181286dcca11efe211a85bd17921e243ea822c3a90d5a2c8419c820b1c0e490ca3d8461027a02dc89250418da216f281ac6411f7d3fc625e849a9f93102c9c348638802045c26147838d6e218a313c62703f6173483285810d121e0a7dfc4930cad203e32085cd0c42102c2499387101e195a7dec2c316420ce4797924328f61b4486d4fbba16e418a7dccf311f6b1e4428e85ff10713ece79890629f0b1b0441c4f7f8ad21ad4a4c4f7b8b820ce279dc2c71e753dde32687938d9216e23bbc5030981024e04987770f253cc637487fd100620e4430860106ed1e4e50b879302ea29923c9c9e907624c7c3c9872b14ca2606a708a3c8eef1c744c082ad1302024c3bb448f884e123c418477795021c7453e86eb0eee1b347978a1714ca05d47984f679ff639dc0e68f229e770984a034f319456532c5374777942e1c741d4931d299a1ba43bb8b210672490c77494c1082a44e4163936a991f15bc31c8b21299e3ba25a1cb431e6a06ac8854b43838606c478b4777991e2d0c59a81750eed323e15e86b91e6231fc5f48c8f095605d4831856724b13cc63bb817517a23cc463a4bdba93605fa3bbc77717a231d47988b348eef0ec437484ab17b6532c8318b3b10061cac15e86b910c21ddc30088249e63102ca2f93e1270d2f6e5ed8b0d0ace1ba415e94da9303024c4c04e8f8a5628f24c0ca171e623a3c4c08a2b071e09645328f39895605d4237925f219d3cce10b85b88b274ef488b85929e632a0450b83a90e3a29f4532817514561894a65846f14de418c590820b0ffe100409e87c725393cbe590833925f20fde1fb911689b71adc26d4ee99642445c19c4ed3806605fa766c18d05fd3a460d983e89d1f0ec450b4e078d5a4af2417c55b1f891e6e8728c288f331ae498047978d9e47521b0d0d706c2493a319c08300fa0aaa049c0930e3a2a12235c0e901710e860c4829285173f047b381c31e2d0a1e319860482670944155409386d220bc38f809302660a5c143870b0e0e0f0c500846b07465004540834902f60a2ca748067246a1e6c74882971d1e0b4c1368ae907421e5c3cc874f0e86381c72b4e8f83120bcc09e4e0785a60a5c1368191027a381c10480d501560d940078143023535e678f81cd1ce52ba67358f1b039a3f5a3cdc3df1d190a2ea00817b07460a2c2ad83a328020b4c13683691f8a0e843cd8ae9031a3b52574c03b022e0bec91085530aae3eb47e6921f009e08c40a885050e6511de085806688d70a5c1af89d1074e05840bd837d051611ac0c09137024e5394416446b874e098c376855b06be3b5469f855303223f3414884bd0c723f24357948e85170f7c83381b703763ce4a758e9682c30e9c92782d1051611ac89b812702c20b32235c3a70ab611aa1fac3f508e511ae0d48f691f9e02dc05a81c7018639a2145c3df1f090a1e04982870126264c099829706be27441d3931121ae1504a6e86a1051647e2143c2cb262104ce04984770e161c1c38483c3074e0a1c0b7817b06fa04cc6bc931d246e04e45748e8f105a3cc4255818d074e20b476682d304da0da417d82ff0412410414286950562381c88a80c90aa611ac28e88030e5a0f9c1d087970f321d3c3a180ab001e02347f8811b1c593b361ee8e8d9d1a3d1c0dd8e409d1b06dc0d98ea2905b20b47464e8f83be0604158820905f52ba623b83c301261c2c3838709050e05ec099931d027248dc6bc89d115d2156c746cfcf1e3207347344ae98e1620b696c8f41037638fa099c37d02f60e9c1e187070e16098c136836915d20b4c4168e8d02660e843cb874f1d1e3cbc2ad8ecd031a3b4a766c2d3022e053c17f811b0d2e03dc78b869f228613d47df9371097a3ee2747ce8f1d23060c956820902792ba6385835f13a23a347974287874e493ca0082cf05a20d7c4e88e91263a44b409c82870ab60b367b48fcf03863c62143d24f05a2500498e81270d521a9c1d382cf03ae06a402080b7016a0a1c82085530562030c88a84f900e2094c01b85b907ea3ba479982cd05c23b340d68e2e859b2ba45758acf157a0b345724f339eee06b473d4e9193a20d7c7488f2f8ab63eca748c9d106be3dea72bcec71dbe07347164e079c1a37b40e68dfc802f0f7400b8e8c88ef024c1318993074e4c4486b929f05a211dc1af89d1263a48dc74c81390a823cec0e6906c93270e8c9484093a426024a23bc35f13a240d2049ce5702f605bc1568e9106f60df438587070786154c2ad8557031a06447468fb522163efc7de8ed31c0e12f47dc94c11f76133404984771d1e3ecc4c989d11e6209e417f94d10d2e1ab427a8c6a9d1f019ca7492351efd3a367478f2f00ce))))) (q (q (q (ReplayFast.packedGroup 6 0x5bc58a835f20c60d2435c8ad1076a0e6c6c69402865f03643be4161802e0f0c58a83490e120eb4375809314c20584513862f0dde214c42f91790e5a25ec1f4416194c222d445886b9069209b40b0885b10b21f1c3fb92070dbe08fc28285070efa037406a8a270c5e11bc23d42f7856e500a0b0c2630dde4a54379862f07362ab46478bd6802f024c0b08a150baa188c19780170dde214c8bc82f714c612ac4e389fa85ef0d0c17b83b512fe0e7415689e7074a40ea17bc29f12fd005e38583c3055a27fc1a183ad12fe279c1ce829f0dea0e9442f872d07ce005c17b432f8baa0cbc4f7847f10a645e45084499a3761262508c3a721ae4f8c0b78a11166527be4c9862306862b4c377885322f2264c86b816f13dd0cbe2ea83c3065e27fa508d06316150cbe311834314c6279ca0086ef02de214c8bc832e93df418c55745d594c6188c25586ef10a645e42ea89ef138e45e44fdc9ff197605bca638a3a93df188c377885322f2216425586e313de271c9b789fb056e4b0453a49fb93de188c37788530dc6279c9b782c522f228a453a846f20c60cac0b78257071127be1d6854712fd17562ea86230dde214c8bc89ef138e12ac4fd8cbb02de418c28e8471175527ee585906302de435a4f7c3c313fd175631186ef10a645e42ea89c78a42265e8a691eb1755175631186ef0baa214c8bc885909561b8c4f382b72582265c9b78a74932f0eb48768a2912f7418c0d8914c8bab214c8bc940102de0cbe8318a2882c3024c0b085d5065d20be0f382248b4f18f42e386b50b4d175650686230baa1bbc42d88090c4625dc5108a33053e45ea2eac349069e27844fb83c31325151e37a91731f7911fe31186ee865f0584049847f141a150431185470dde216442f87f70e5a1d9c41785d5075a4dbc4fd942112f618ec1978493085120be7de896b07864dbc4e345478c461bbc42c87f70ece151c2eac9ef07864dbc51245478c461bbc42d91d11f9221643fb87670f021f7440487c7105e1a242a386e10baa508431d8fbf065d175613186230dd627ec4fc864d191e275c4f8839b05ca124c7f845478d621a1c2e086d5097e10042a3864d0b72508491085d4905f1d9c36e85c10a8e193436485b90b6e508491094c10bab27e42b6c6390b29151e4fd82cb07864c4223fc16108fe15b438585470a9614e45b28b7f16a6124c28183b5213915b604986230ada1bbc42c885f0fee1cb43b392f68adb024c2ea80930c461bbc42c87870d72481c2e0945f0ece52fc2b64805878a4dba2eac623252e211a23fc54102c2024c23f86230dde217c39683b51f7a25da15fc315062e0afc0279185043911fe0b086b90126188c37788590fee52fc3b3945f240e1b7c2e985d50a0e288404985c1100a188c377885f0e5a11fc511480587361e4e4f0833914b911fe2e080930c460a8c32a830708fe0eb41e883d913260d7c1d3882e88ff024c377885b0f8e11fc14b88590f0e0c1c40289970a6e11b423d80a9074e098c09e82912442181c31c879314d1265e4cb83df074e278e2ab908e932f156c2ab8fee88ff00fc01c847e900b201c402918b203e013c18b499181f2046a4b4c52b140d21ce01d803f09851d9e2e386b50db915b65058a11141e1b2c32685b926de0ce410b83ad23c627620b0c0930c461bbc42f872d02c221cc5d3856d12d226143b38a97132e0d3c14f8fbd035e0faa4b4c16f0126188c377885322f2278c4b482cb07860e2430994210a4247ac50d49698c461bbc42f872d10a645e442d880909562bfc4c88641233e25a48ae852126de171c58349e382de024c31186ef10a645e48a6852113c632ee16583c3261650824f1c96b13c60d3c4eb49e38126188c377885322f2453442f872d03923ef24b4c29f073a4c922b6c16110e62e9c31186ef10b21fdc90385d506920c1c1af945f10be1cb42558969197615b44c349698c461bbc42c87f7240e171c183835f0692217c396885322f212ac371914d0a420ab44b4829f1f7a35cc1d6879926de278a4b4c6230dde21643fb92070baa517c255856d12d12e9e31186ef10a645e442d88090956418c28e85190bf611c42908d3d15fe2d341e1936f134a4dcc5d3487382c2365c43992f926d54dce2e3915ca6d727b450286230dde214c8bc885b10124534290896d26d643149b7863b0852457424985c716cd4dae14f839d10be1cb4992c3ad260306c41f352f982de0e949779325075a1c2c156816f0c461bbc42f872d12d60e7414f82f707cd21ce31186ef10b21fdc183834928be481ca5f85c710e6281431186ef10be1cb44299179229a148497bc96d1f7a0eb49b78a1090e705bc31186ef10be1cb41d292ef28720eb438388731f7b0e749f44873858a21cc4bc89750d5a4b6a6cbc6230dde214c8bc84ab20c6147428c84710a4234f45a683a513de36261e1949e9a7b217c3968349134a32ee1ce829f14470ed41f1416194463ef40b08a050ecf188c377885f0e5a214c8bc914d13b20e6c1a781b103920f922b6c3490f021b8c1cd87991b124dcc2b681a703fe156c65d87671a7a1d04a2c416182de188c377885f0e5a214c8bc88590956098c1d3929f21ae493c1af83ad0e160ad46cb816125ee2a220b0d0d7075a0e6c1a7816107c54bde8728a8a9b2f1e1c37183490d721d7c18a81c31b2d3ef631186ef10a6) (ReplayFast.packedGroup 6 0x1ca497d836ea5cf148497350f38c6a4c92391c63f0e450ddea1a8376850f11b414348258a5a17fe1dd82bd0dd212ac0ba8f310a3e180c2ff90f310494dae37188371072219442c92fc9e630eec15e81751e614d8e3598828a6bf15c42f18de886e712a41b946d18c921b44962535d90721ff428b4e9f83763a7a992c5dd0cf54c7e3098290a61b18d42c852fda6c61bba850c50321414be686590f128094bde32385350df94bb631b8290a5d34b143fe52e790b24b1635b850309521f9c3fb84d924fe1e0a926c42724994b0615c92bb27ad4a5e433881085f718ac17d525f8d961aaa92cc5031ff1490e0d88fd2a45b1e243f6521f87622102906c04500860c0a17dc34108161ed43ee92ed228e07cc36c82fb022e13128f3c315025213e28f1d2410e0145768ae948ca3ab537c83151bb8d421c6a8d9c85d245d442e324910aa32718aca68481b8a4e52fc40d914ca2e712ac373885910a620e48bc82b525ce418a8b1d1632299457643291650a5a4532431c63910c54446292919ca21717748888590a1eb12ac876c1750a5a4bfc28c509d8a5247aa847d16525ad18063728600a0c317bc9f3468b8dd21e3c34550458da24752430c63f0c4649f23d1d3df10a51e46877919e8d0b0ecc35986e50d091a3e3c887a28c031804347883910c21e8e43394048d0b0d3c15c838d0f46500c300c6010d091e8e1c6834f07661e443d18867263e0f940d892f2a03f4bfc96c4ff19d4e06ec7ec4fc9a126422c25e8ef29f7b18c41ce927c9f731acc7dbc52d251d3ece27c84f7096a10da7c2c24505553ce60e38ea69b6f02049d44d97874a4ff2345c68b106d35ce2ee867c9a7b12ac0b04cfda9d204ca647d17914352e9e37486b9075e0af47dc925895a32b445084627869e189a5a1c263253d2b464228aaf8d724fba556c6e9057a1ae49af8a1094eb0b0c092835b05fd29a632685b6944b09641c78f38944712ac7d94a1b82ea418a313c3990c4d284635c92e890431ae41a4882093f70294901817e93df01b401b400380061bca3bbc4a90eed136e25484da93c70b0c3a449c98ad24bf21b9c5030f060dcc25f486384164ef44318e0691271f743718567228e102c41c86d5097d05861c883af02c1201e369920c8fa30f34988409382ba4632000c0010e3a28b4000871d14ce024c000871d0c5e1bbc429917921ca28fa3c9c3390ce641123bccbd30ee717545d74771a27a4a523aec3910dc60ebc15e86c521e9001615e80048e930ea4921470b8dc612a47c2468b8c021a2c1b7400589520012384c52323d515b61da8b368a6f0b143e845058816126a1f3c6c526190dce2e084010b210d5667e8db68583053c260427d879a264a00bc40b24bd000638f8093002e000413e42a3a32a1bd213eca6104f70e440e9d1930de500060498017000202fa0b9c4830b4902fe4da8a62800b1b14420400387222722000c0170762005c00180930a820e4431186f110a61fe4878885f0e5a21643c389c726de0002001c9e3002e024c3858005055a0e4431186f110b21e1c42990f110be1cb44e387f90006166c05f89770722188c378885f0e5a214c878885b0ef2096414f83730a8e09f41b783e702e60d4c06980ad0582075c0d8874116861dc4196821f204102fe1c886230de2214c3fc885b23a23f241c886230de2216c42990f110be1cb43bc8a5d12ee096414f83730a8e4f1c13d836f07ce05bc1a089e103e60ad4a7386ad034a0c02002c093002e278c4da87090722188c378885f0e5a214c87888590fee1e0442d91d1000a288436686eb1f9202fc2e081d283ab015c02c85be83a709b445088a514ba3cbc4f0834f0572479c17283e507c61b841b7814d03b60a84282825b236502fe36685b7298202fa0b8c56d115102fe52e87930c72442c2ca4005802e024c001c3910c461bc442990f110be1cb44da88590f0e271c000ca5f0722188c378885b10a61d7442c87f71012207c371863d0b8e1ad43b385a70b4a454c32b87830db60d4c1aa804f05460f8400084810906121419581d303aa096c0b8812f04361dcc3ad4001888a000c0028001100e14dc0ea80bf0e92224c39a49e78c7a3eda4e3c3490d720af41d789c693c7005c1d88093002e278c1c886230de227244fb49e3812626d400b49c990be1cb442990f110b21e1c1a486b9057a271e92c921f07c926d61c8862312ff1bc485b885282c31ae49ae40178126005c0b08c7d12fe214c8bc898b8baa307a4bfc6ef0c5e2f9a0b0c01702c2284a458c08704490bde17b88590de511ee91685d482c3005c049816108f5127e1a494be88f711ec24f88b0916b05bc28c48b18de6214c53091791472175629591ea893f0e7445889c925de05bc96286ef10a645e42ea447b87862c5435c8349075a1b8c23d849f10b2214c42f878722f21cb445883e514c212ac4f282b70f320c542ff81ab0a3922c61cd839d1315127e37a898b07361bca23dc3c3162a1ae41a4870b075a0e9423d885910a6217c3fb91790e5a481c36f85050a0e25f41ce83e307ca08fc14e8a61116222d439a897b0faa127c4f1852b14711756a7089b488f74b143774161802e024c0b0847b074e4f8c58a447b88f6264c183834906be175217bc6b905ed17564c983a7155a0ed41cd906088f718bc377885910a645e44c986e3074e4c4486b93e3056a)) (q (ReplayFast.packedGroup 6 0x51423b8c1d30ee2265c0e9929510b647442ea852100024a2c5d58c190b86451a536c175189105ce0b98656802f12ac00b4a458d7e3eda0e9c6ad14da1ab40e98a448bdb116c12785eca72b0e443794c49a1be418a535c6690c3928d692b922e83a71ab49ca8a7100021ab451a89f91892365c507839103a6297251ac6ad146a312452e84ab0baa14ac3fe94190fce188c9948a6b06ee294a9e3c3a921314e563568c49272a14d451a53958d664a3c52e536ba2921bca627c6b50c46171ca0a480b8c46169c40586ee98931ab45374c47988e315c2e28c4e988b31146244c93895e05d428f4b958b8e170c6494b8984e211f25bad14d0e5621ac9324b5796ae2e525b3d14d27ee4c8a5abcb5716ea48bc4299179171217545b3535f88b210e28dac637236943361dc90cd25e54c9607682b2a60b042c04e817ea5fb14d48bb52fb890a3d7296bc465296949b676181b31ec549ae1a786dc8f430a7c3d051e78e524a5237ec6b30df94706381883510c946ce1dc8430a3631afca05519fa1de20428b9c1ed0445367e11791b095af0bdc5644ad187b241ba08fc15101f2047a4bdd1470816445a17bc00115a20e2c183835f069237646cf86e31b3625ec17b8aa492f70d246cd86e307160bdc1d38349131e1bd4429917915ae067c7e9897b1565367e0008ad1060e0d7c6cf8aee86db140425e836c9b3f0adc1c583490d72367c6cd94030ffa067c7e98bf112f6321a568c001060e0d7c1a48dd90d72367c8348d9b22e60adc1cd8399173a275464384ab29321e6456887850ffa14042818c7317e2418c8a6816f0a42493c86b86a10d520eb48f3517395de3764552830706be0d2435c800120d2366c56b839d131e098c5599173245d45ee871839f03f64f7c42c516182de14da8a2c5272451437e39591b2a1b712bc291919ea067518c8e492949eff112c22785ae9dd34704a2c4dd981ce000c5274d3d872234f2151c2a323c9363623786049ae728444238d3d8f1e1ca497d914498d70efc86f4c218ade4d7a5d3c6351ae52b6e316930483d707ac9ca4aad8dda45822c0c5c50b021cea534d3e10e75288e0a68736938f14e48bf45f189564b5c37885f10be620e43fe90d2821f12ac08749c38d9229a23cbc3c50e2d0ef604283bc8b2f48842cb468b8b8e171456d45ffa4d611f21b9c7dd0fee0dca2cac5dd0b290ef603e84a486ef1c741de436d88f20da62488564821f0eec1bb40038d16043c1c78391071a0db400180e700020ef41a48ad5139a319c9b28503155a159c6cd8de118ea535419c410f8d7217fc1b6800301ce00048ba8369021d0ef629c93fa80071e5c1de83af01ce000c643479781ce0e341c8838f15de2754643836d075e0d2407386b9057a1ba425589c3192e159ca4c9033155a211c10b8503240e1cec63985c10f2e32824e1c3390b82177486d920686db0db4345c3bd075e000c532436d87221a2c532839106921ae415e8f7f06da17fe29085fe86db12ac073800106da1ae4945936b18351a2e1c886b918fe1a2c61047a18c4a45ea1b6c3af01ce0af41b68c87082b0e44379932510a61e143d090f1138d0db638f83af0692039c35c82bd0dd20c1c69e84ab077a329c614838d071e19042388aef13aa2fc4511880f0c4a124c1b68c9727f23ba45908d9b1bb21054a7484a48d1712ac9b543bd89560ebc1a486b9057a1a2c3c287a1062a0f940d58ba683ff0e4493686f281cf07fc07383bd0d7250148a548258c8e2fea2c0d3e10b0108761c682e281cf039c0ffc3910439039e432878f10ce1fdc3c383bd0d720af497e81ff01ce0d248f28315104a52fc9ec482590ce1fdc43286b9138630d4a4c92070ace170463540e790ce1fdc3c383bd0d720af41a4831501ce52fca078ac681cf07fc567868501cd07fe97e82bd0d720ef4433878710ca1e3c3fb834923ca0c4c10b81ff104a26f41a492070b820ce4625945f0e7631643cb8c5283ff0ef415e86b906924bf443286fb06d20c1c1af81ff29320f1c6c641ff898e039e56388650f1e219c3fb87870f020ef435c82bd068e4f1c9e2831506261b7c2298235029614243fa87f10e9a039c0ff82e6a5fb219c3fb92fd18ce0d24a5f8c40a81f0ef435c82bd071a28442658600a7b304b461a52fd90ca1e3c43387f70f0e0ef435c82bd0692479418989cd042e3104342920715aa170419c8c7528be1cec63f879718f535ce3248d72a483211c422872921964bf2911c7f70d1d1c1692087048f23503c29487908b0318ac2c041ff83c207fa86fd22321be4f62a1ac3490629087635c9060823f2cc408f41ff8eea1dac10e873b03fd503e32385290e09501e06e8730a0c30af41de906098d70ce4635428584fe0a1430e54058c8e28f22ddc6490b754a5e1e09296a7e7107c24653ef84c6503a9f4c6ad06e54c4e1a39312a7cf098c15553a98bde49f27dac6b90a06149c8c34f31804a4ea21bbc2bd0dce05d47988fb506ed4dce31b867a8f1b1e341b750f38c9243ca9b5cf3125b11e8e9b585f10bee1e8c3775297a6e614cc3f392969e6719343648f32a7bf1e0417153a980de049a9c3c25122494aee2b392bb25294cb607280c0a5034cb442c516b8a064a027bfcf7f108e1d9a2c8c591298245aa9b9c533265149fe236865724fe1232926c47124994b5e42c8853107245e496b53258f1e) (ReplayFast.packedGroup 6 0x173c1608001112e193c2e68641282e203c5288a0d12ee14e41c8928b0bc64f1a44bc5cf0582040444b8a6106ee294244bc95503a6203e29582868ef3013c6cf42c18b9e28c4080837714721a448ea810112aa4f8431d849b03a628cc2e684ab252a216c42c91d110121f743fb889705821de22e7c5cf020225548ea800114b614e49458a768b9f040424d895523aa074c35685c50002173c51e8a5b0a720ddc29589968b9f303c6338bd102020ddc4aa849b03a6203c63f457f92aa4754000869102021c5c29c8a5103a615fc08089550d221c5c29c8521050e28c22bfc1010d221c5c29c8a5a881310242e7857e96c32d8486d8b7092af0e446b94955948628bc24d8a4d03a6255c080869112aa2822649d229169d2556238862907221bc4429917912aa29241bb871d230229042908c9292ab18a41c886f110b620244aa8a1c932f4a2c4cb4be58d6e109c322925c92af040424d81d3149a2f946cb83c312ad365e0808d970d224bc430985410e352f965f28a489b2f04046cb8be5149a126c0e9895714912f9652681010d22192c1bb871d0e2614845218a41245228724abd29510b21fdca2f89f28f730a5c3dc4101a3aa040452749558c823efa449c729245d1de631486590cae0374a3182370afe102401e827129890b0628382c10dc10406449810123aa074c94a885b10a647448bc91470ef1224e8ea8c8723aa074c0808bf1228e20343cdd1790f3512b60f4826a860b18a49ad9294850f18a44ad4271a4ea451a080d1d505a6074c24d84ad060a25545df8a4f0c521b8c2e885cf0ace12ac205922f1892216c42c885323a21f1c3ee91792646224c2d7931b18fa12fc439914d0202035c04781512432046c3a88743120e02ac2438271050d25562e885c50b9e0b4c5f2895712aa315490cc40b095618a49178c4910b621648e887c70fba224c2d7931b18fa12fc08080d702a24862182c1d3093617148ea9261183a12b40e9849b0b8a47549308be5060a3152930d261095a2efc8ea8305182149868ea8c42a3cf0e445be4c2390a645e42ea8c22a03f1adc9304c69973a000c5a5493b8a56321a262c0e31f0912b68ea8a84860b126c0e98629252a216c3e3850508da102c23e80d723a24c8c01e91470ba2173c42c87f70fba475416983050a0212fc2628687095612b49ac893b24310c160e98629252a216c3e38505092247540008c69060a1592634c1d323aa18a4290895b14cd0c160e9849b25464754000840b0c521ab434b86910a86077c0cc8c6909ea4dc48548489018a0c12634c35112b631a25dfd1d5145a2c260e992e90c521a4458491d50936407c8f3864d16a64f840008391177e4a2c97386f0a3cf407c9748b0903a64a543fcc85322f217543fc8b4ca03f2ecc5848b4f02ea407c429917927be479a80fcb09169e074c80f92e99612475424d869117762d7432693e100022f1c9458bd10a422eb497492d89613475424d869116122fc45dd864d17a24f840008bc70e2a2c345d68fb524921752584d1d5145a074c50e8a2116124dbc290929510a645e49ec92f49613287432691d50d222c249f0c53900021c4a584c3c3143a287c24d86b70a0619348ea81d30d224a5442c87f7258a2844a068521161200048c053df8a562e7a9ecc16f25dd479e8f3851aa6b3141c36f814f0989208e2e28822a3ab475429691d5266714d4519530f8a5a28ca951c50324f3102c9179279254549762e2925ca4eb47249174fbf8b9a3efa8ebc52d0a6630aa8ead30f24ea4754432916523d6475c51e530fa3ae2992943c16f257149d68eb8a4ca3ef18fc52451e788e22e7a8ebc49b0d66074c31483b925bd46168c28220a3ab126c88bc6b3250d1c0e8a48702971314ac88049bb8c062e2224dc1d3150226ec51d849aa187434c395930e94774aa451d449ba186321488b90c31736317c0e98a810c52126c8eb86f107160e744e9863704c650040b78bef08de47528ebd0c318be214c8bc85d5184d445e86181d3150218a41c8911712fe32122fec7030e0217f49ac51179502074c1c891f110a643c4865862907660e4488b85fd0e0614b48b0d2a91819445e37f836f0c8e1a348768c0ca187074c24d8a810d221c748c0852114c60ddc8618c0324522eaa861c3770c52430a880d23f23d5430e4ad8c3324522ee280fc62907221bc2651c71d23ad31f6255840b0985315e07b81452665307e294917697cf102c88b93229377479c43249978bc6430a24dc49b14c5262e31f883510ca4992372d27509b9126e24d81d30dca265c4c5852d02ea407c6124997876631745fc83910a5245dc8a491f08dcb126c0e986e516f2262c5cc46e58dca31745fc916917711b9637285671316328c61286210c824aa4238886910ca18148b2825722c253824c5c3b90a5a18a44ad8835183e21944aec63f0e05256e25594188f8b05d41c89100891f1b04247449b9502126c5dc87c5187d1f2e6db80f109491f1662b81d317f214ac320849308524abc4dd816f02ea50045bc47718a4e47da24dc0011506256c3b881d30c5230345e78641092611b4205849b0f8a1f0c3da87cb228e17042e18c792516270c29093f292b731f43b8c1d30c522a0c16984ab0ee2256c4ae8be70816262c3ff87fd0e5647443e387dd10ba4c8c8a385af2636130c25f86f108a608ec06b815104f2))) (q (q (ReplayFast.packedGroup 6 0x1bc488cd2570e7534de23a8bbc9a4332cc69d82751a6d220e441826d06f6185c35391b9070e05ec0be89ef1a4204cc6598d4104ee34ea690c17b02fa27bc136837b24c21a9c34a911925465054690910693df15d42b9807513dd46e6441826d06f6498430b86a7074a46e40c28389063a4a8c03a806d25cd4a8e13692a2a3730dec1d291df26b1220e1bd91df24c2185c35391b9074e0e94441887f1a460e2418e92e726b350fc6a952e78d3a1a9435386a30d2a065c90780e1254704cca0e9414a37346e43538617272146e63538617070e0dec8ef86091aa634846cec2931a47220c43f84e49a4315bc2b8804509ca01cc9c544c59a42348c1f08d1c86f74d641bd929b034e4a8c353869526b20dec26c830119de185c304828f1b3a4b9c2628d5919ee0b7c4f54d9d800226fa26cc1a5253513161f084d91a6d0dee9ac91df24c20dec2628d530ce63552262d47107ba36643398d9c86f70dec1d3926123720dee951946f0d3a1a9c34a837b07560b04180818b024606842629208a8770914864437ba6b2477c2b7857106f651cc15580810bd250eaa39c253287734d46a981b11bd215046f2437ba8de1a74353837b09ca0cdc03a8f84a6b315c42ba9359122e50eaa38cdaf0ce636c21c9c56f13aa0e4c577543ba6b203b4951946f23be1a7430786150c2e1a9c3048337287651c41e582ab28b613caa38c0ed030a104c1e5543b8c2e1a9c03c8253079613941c38537032e4f2c4f553598ab6498430786090ab219fa973cd751ab609d465e52c7847208f46ac4393973a4d641c952a3a3be49849518ae728664b1a951c04528de1a7430786150d4e15bc30485752546092c10790c925ce0cda951c6a70d2a50ec17f91df0c2e15bc304857528e24a8c40754719b32360c1ed8daea877477c930856f0aea4a041d4880f258f4b1ca0bcd53282b183c304867b0ac619f2a08c0450c2e1824148820901d602228d5c56f0aea011412591ab041d503e2b8857309ce10e28efd1df0ade29c28efc57114f2171454151b98d3a1a9c15390c923710e7e1cf91dea81b15bca0680011899252e2b7894d1296183c30a86a70c120e442798b92a81b15c4000940b98aa171462f51e9a3d247c2a02c4e5070d4dee2b88575122e4dea262c4c52371500ea1d8d36a7f7185c304828f054e43229fcd4bb192d0e4e1c98d5ca6b3325c0fd89d4a4c3498438f9358a7e7000462f53e185720e5417153df99ee12f46bd53dd9ac6361413a8ccaa7b3358c6ce82df1a0d4f1e2b78571010201fc2f353a9800231829accc210ae24d629c8c187070d4d6e9638d52a6b332342e685c3193d32362b78571191a3252996c6551b094ba661b8bfd0a46310a973c4f307954a8e1488195253751cc6a08d3f07b634ea940c56f0aea0a0493cc24b041d49d66ce83dd1aa9498693c92750ade32442b89261193549e62b785710bc549d60008c5a9dd335246608d2b01a605347745269821651c2930ca7b0b8a37a292ec0012721486636983c322d947562328980a30f1834309867aa2db14e438b511981da04ca87cc29f1165436694086f085e30bc41ae4fbf895e43626cbc62f0b8e50449174d739d76122c8564c7f8b824c325f2d0bd216a12147614bbf884e14c485a46fd8c8e1bf25d3c64d0d920752480c06f00e6144a27fc05500b213fa47fc90111fe00da5b4c4cd09a63d8a41ec10310792c260ae931695f706b47544643a2da456c321468f8f021a3a4f8c2b90f19265e2e08830907312ac41c49818ae215bc2f446ffa45e4724991439784b20e5c1d986fe92ab188c37848978c561bc22dfc5bf0b720fe4a57480f849e083a2f7c6490ae218d49968ba68bdb03ec18182ff049a4ab22cbcf4b03663a9a26cc2751965130604b803689374a6c28d4409876610162f793a922321bc2160c0fb008a010c180427181f64f74091937521d5074e2df85ed0b7104c6364864d1386165c2dc410180062d5a07dc2d303a6126c13889550d6e12a428182c10dce040431492952576216c42c885323a21f743f387f722f2102425f84c10dbe1b6c20280fb029e1714098442b8e3a4602098c7090952149c26c90f90855040624d81d3101e04042e68a7c8203203c8ea89550002126c13886b70a061b6c42287e3108e459416084a90202149c8c384d9083e26040b78175112e47544aa8001093609c428184a90202074c35686910262265c59f8afb0c9a49a42df83a5059e021c1114997a64e285a44bcb19264e2db2407c1010e3a0404160849b12aa09c428184a903a61a448c08521233a2eb4098880e85830b04607849b04e2255428181d3058249e45d142c189362554138850303a629945f292790581203e5df8be28263191409847b982ea2da2160c10116122f2a138c9550202074c34887b904e24604290880f14b60b04518480f86ee0402160c28714a109c63dc82c114ae04044aa849b03a614e453e928b14e617141388a268f7325548ea80008aff15fc59642c18582126c0e985cd0c9e255408091d50d5a000452d8539132e173e7478a648aff000c5c342c18936074c2e6810112aa15fc8ea8a330c82505c31082c10d2229449f089f712ee1ae40018349141a41949e783a303e61ee22bfc1d3252a214c8bc88590fee126c2e69207058225542ea89f08583255408091d50936074c356857f0786) (ReplayFast.packedGroup 6 0x8642b78b3d12b20e2c8f8885b23a2518c0f981a506f615bc59e80b30d4e1a549e5884f1529247e1d283a7123d25661bd821911be23846d7894d872246e457e439f86f615bc59e80b30c2e1a9c3048695051a0bf44ca839f1529247e4ca81fb1529235e2b88575048a089a469c001149d220e56b8aec89cb01442238b30854734240df8cd0843308641518883074a260c2b78a71016615d410984e513d5220e15183a704310a8e542837b043202cc1e38a191b1e0d0c4f582a30752260a279d3c720e911362b885750492089a10cc2191b4202cc6c5844d110613cc89d91b889e70dec05984f31b16113446991b889e71a9c6c585710d2a13ca441c37b0791113602a805708990866059856f11060864012806f23ea235c0938cf48433220c10c896315de0e348dc8b9c84330e6c10c48eb8c7a1962441c6a70c2e220c1c38a8507222862441c69501661a9c76644f385fa0bfc881883d089913961a181fb1ab51136686830d1acd0d766348c60865f0cbc6e540b381660dec9d9942a865f375c2d18d6a862311342298dc285e315c42b984368433234c1ce839109e5050e6608cc5097a32b2059c0b3281a050c05988eb22320dec30786090cf653340b1862d0ade15c4a058c4c828723ac88c837b0c1e18240b5821902d6183c30481428433533433d40b391d644641bd860f0c1237a4059816b028753342ae867c81670dec0a1933f0165050e475911904a2360c0a18daf07be505a0a1d119048e35bc02782511b0609346b0822d1b8e377c225803f0ade050c0d28d05097a31344df81fb053a09d408f8cc9031e34d20a1d1191bbe37a46e386170c120944126828f071644640a181a11a09050e1a084bd09ca3182059d1191b8e377c225803f11d6193c1bd85710aea089c6b7804f016609b446388830716050c1ae82f105a60bbc6828d6102a212f46cf891f019202220a1c04f089600fc88c834106f615bc2b8814302ce058c0ae8d531a0a346c25e8c4d18aa2c9c630821906220cbc8f4488386f6446446386170c1236bca2d888302c6341425e8c612372479a441c35d1067182430b945b0c1e0224154883328220a32059d11906f625640b182f106ba36bc02185750ade083c05980891106259a059c04300da46e409189ef016625324acd1190aea15bc1078ddf1bd2371c1a08d05097a477c630838b09c9252e5be8b271bb2317a475d11911d61c7c6f448eb8aea15bc475824d041e44d417780450ae2326c92e92611b620e444a585c312b246e45ab52618ade15c49fc4c9b8ade15c464d8c910b8a29ea475c71f11d5477e6d786a70d2a0c0c99b8d05097a2b226ced42f19e534de6f48dc90afa358a646d4031aa523ae88c856f1bd237246b1857d191a3242441c38b0c2e18241ce83911b3a23ac69b88830525367630b86a70c120e1c0c48d9c9aff4f7c6bf51b98c2e1a9ca0251198ae20dec12a856f267e17a26f2cb0f177a2fbc0018b5e9a47119c43f4a798c1e182433d867f19de29a612a91d490ff094c4c0445f8ade15d493c439387be368a1bdc45f27520dec8ef8de886f7117c1c9837b24c215bc2b882550bd221fc2338a6928c2068c3168c6094d309548ea860f0c124ea433f48cd871a2e7222fc39306f6477c93088cd08bd263e1cd8391154923361a0856f0ae2233412a943f0bd247549ab807311064464307860909ca19fa466c69d0c1e1a9430485710ae6233404382510cfa19ec000855d0a9610dc27a92e91bc923360b186170d4e4d5c1b38daf0722220c4758189070d220e02086170d4e23341c38d37016a048c8ab487f8ade15c412a8d2288bf117c43f838b23be0dec1a084e51bd121fe1c9804123be498430786a70ade18242ba86951b5e0e6c1c8839d09e60c0c99c867b0cfa360c2b183df1aa513ce30786150d4e182455288d709e6263a22fc393034e117a272c56f0ae2000453c445f86f60e4c8ef926104aa0d0430786a70ade18242b885750d2a50fc8ea830303e64ce433f8001189a31545348c5e87270dec30b856f0c1215c42ba84e507260d6422f82f3041e0bbc1488883021221fa441ca850aea15bc1bd84e507260d6422f820f05de07cc1a091df0ae236bc1c8894b16ae29a45cd487f8ade15c42f491d528c2119c441445f86f613941c9835923be15bc2b8887f08be4d5c4a685e923aa11848dc89d5173a2fc41c792a3997e368c23a8da6a37315bc2b88d371aba32fc6d18da708ea26b413a8d77223351846d84d3787220e744d1494d999235846d7827913aa0e444d1445f86f613941c991df0d4e1a54181894d0aa615c434a845f277637a222fc56f0ae2117c9c58de8929b341c4a64d2388c217a2683c56f0ae6106a4a6c38b06f60d042b78571129a00049d48a79989a315462f911923e12536272839306f60d648ef888323aa37a2441cddb199637243168d3690ff13941c986170c120ea4149462da862341a1c9c37b23be498434e86170d4e182489a943f07260a3c9fd918d02ba0cfe1e5833e87270eac1c989851b5d13961bd83410ade15c42728a710c5a2a1453c8a83073a46e2272c6170c12139402291d310fd1396441837b23be185c35384e51a460e2429b831d287e4a8a272d1df0c2e15bc30492e70746500414981f3129a1392534ca6928c525364a6903312cd4b9e1d39384a547346c0d58d34a373)) (q (ReplayFast.packedGroup 6 0xc4604680aa854b0a3c1d54183812e35ec0cd8311054a1cfc0c281831b46330413b80d50edd0dae2b18dc8812f066c152874d0ade15d41b58cc10082025c99c818f1abe368c17081831a92053408d80f501ee455c02a8d0e86d70c44152873f0ef616b4670808d06d602aa2d6c77b0b5a066c152874d00a623ac04e877d1a9205349cb811b04da03d48ec91568efb1a9c34a8167220e46323bdc31101e2066c065923519c116b60cd82d3226a357c1708da30b5a034c0c28d488b5b0c440cd82a50e7e16b43b7c0ab011a19667718ce08b5b0c441b5c26d06d5066e2d6819b1a920a9469580f906221d3408d81510abe370a2d6c19b1a920b4c89a8d5f05c2067c6d1419b9a56066c6608311054a1cfca2c826d0ef635ec1b5c25101e20acc33b8dc8833734ac1b586591af6066c46f80f9054a1d3408d82d305c244d46af419b82ce0c440758041054a1d940a881451b86343c23191130b5a35a41268d5f0336368c13993a48cb30c4402080f9054a1d341288659023605440a28dc31a1e118c2d646598aea15bc99c8d5f05c2237a1b5cd491a564df4427431180760c446b4804f0eb219646bd8231106635240a68dc10ede0dac3be83df04da1dec6d18cc1031e4d14695884f835a3382419c6591af60a943ac873f109e1dec9bb81871a551dee2b7857504da09d49ba8d5e8cb30a943b283111ad21d6439f877b19c21964660808d11c23524055826d08be20cc6af48e18ef633840dc8db512c606b468784771a5519663bd8ce10cb2063c695819b035a352232cc5750ade4ce46af82a50e9a368c1708191033a34ac6a480f90cb11dee15287590e9a014c4758d5f11c235240a6877b008202548ab80f5034e368c170811a8ef700ec1888d69054a1d943ac88eb1abe08bc1b5804f11c233043bd8da3130609b40c98ee89307038c09948eb80a60944152873f0ade15d40229135041e4ce4169826d19824e5c9bb81451a5649a468748e1854a1d941888d691abe06746608833833e368c3bdc27927491d666e0854f81ae036c660819d1a910dae21f836a854b0a94188c24721910a961528cc1008235a41888d0f028a23ac01d804f0a9e1cc408b86a50d4e258c6bd80d9019e35246708053012a060ca2b454f8ae215cc21f836b14d2371c2238423886e36fa152cd690622343c0a288eb009e00ec152808101921cc41b580e501de29c21b5c56f0ae2153a152cd690622343c0a288eb009e00ec1b58d7b01aa1cc421f877b0ade15c44c18dc5038606dc6958d49030a368c13b82a50c9e3724929856328a90dae18889631a1d0c4618884231af50c4618880c901aa033c47043119ad208c41888db506d635a4027803b0ade15c44198731087e1d62419c61702a2370ca3f83c50a6e0d7a2a7d38b28a90c461d6836b0d3a183c30484231af60c446e08dc90ede153c38d89ef016619f41db89fc8a9f0f642a78d488edf15bc2b8864f0caa178c6e343119b9235a42118d7b0462013c01d8571220a371c18888330e6203643b74833829a1dbe2b18d4888470574a66836b9ad2013c3b7803b0d3a183c2b786090aea0c1c2118055063a05741b5871b1b9227bc6e38311046a08842d18dbf043607846af8045226a093410782ef0e3e20cc8df84591b8219f46e1933902a2330406b873093df371434e8dc90d4a15bc2b891052716370422d84671b7e13d46e184cd090628c21b5c36b029a05446a485491b850dae18e8db5060e1dbc01d856f0aea23ac4f78dc70622256410d81e11abe011489a824d041e0bbc4c98da306d6338406780cb14050dae02a85710ae649a4695836b16ae168c6df84ef087927be4f7815d00aa0c1c027876f15ae02bc6af4ad784aa15bc2ba80450112475421f8dc10e62035c06e8a0399824ce46bd48eb846208d46bd88eb1b8d27be0ae80550ade15c404089ef045e08c411a8d5f1af6371c8d5925293df0324040804f0ade15c4398875986224e2c6e34423860e35a4027876f0eb200ec34e86a70d4615c434a8d0f028a03dc09784c712c635ec11889ef1b8a260c04080c924221cc46df842326a9260e501898314e333840d98d489407260c6a481ab246a34aa4f7c4c70ae215cc26884d71b864d7c6df49838a9215346e18dc1089e501a4b1c963223e33824b1c1b3039a35246e2854f1b91256602782350e610c4621f8311088e2536a078dbe923f1a9c34a928105fe2b9a475c56f0ae251846e448e199c24d0466048df8336368a427c19d198119660a6811a89b30f846bd43c784f24cea1cfc0cd01b2335a1bdc5c50b8629ea151c2a3035606b466742198cb245444aa40b381660ed41bd8a02816702cc1cf8219078e33bc0cf8db084330dec10c88df11c20e2c4a68b4a878f0e7c6d8839f06f615bc10c8b3d250236f46b1891f078d0e7e1bd857104322d042b78b3d109e17041cf838b169618a48f8885b1012136414b867311d62d12279ccf907c233da26cc6170c120dec2b78219167a2d2c42785c1073e0e2c8f8885b23a2518c0f991a906f615bc10c8b3d1696213c2e0839f071647c442d91d128c607cc05986a70d2a26542798adb152a0c040cb84d889e719cc279439f909e0dec10c8b4b0b820dec2b88b410ade2cf481981f3073e0a5c3398b450c7a454a427c37b0ae208645a0856f167a213c2e28b48909f0dec10c8b4b06f6) (q (ReplayFast.packedGroup 6 0x3c72151c1531dd909262139140848b0b0c1604229a4ae1b820f6ca350f05041607d82c324190396296853511f9038608284850931037e06f93b901ca18d407081ed1eb6013c795839f01be039431a911b1e5208a46ff847510ea23cc13a857d1e6a19a47b041ed809e3cac1cf80df01ca18d488d8f29045237fc9dc84570cde199c4898f351ec23d4c13a857d10ed03960258e4b277207b47ad80e51fed07b61148dff277209247b0824511ea07b421b424985460e7c1148dff01be012c725804f1e5609242c285871ea63ca423a887504ea524479a4437845237fc9dc88f508ea4e047a942a3873e08a46ff804f1e564ee488d82a31e523d84122894111ea15f40f689131ea50e7e1148dff01be013c79593b90c6e18e41518f61073e115c0f68f5b048a23d21cfc0df0c7218dc0258e4b2772244c7a9839f1eb60394252439fa772013c79580df0c6e18e41518f61045237fc122847511e90a8e124845b0b62179a114c04b26fa392a0f6c45708aa3d6c23a8f5281c34dc47a940df8096392c15180e51eb6037c6ff80e31e6a01fc0278f2b277203841118229244207b42d985b11e520a3c7b0867d04ea091443d40e18096392c15180e11e42038c79a804f1e560e7c18d83e11e810e7e0258e4b0546038479080e31e6a0f647a742a38096392c0278f2b277234641514245848a195479a42a3818600bc016809f014244844588436848b193c0278f2b0096392c122944c843f49449c193b684230ee41d88a18819318aca0f406381ce2a6a020c0630346018c0c8806300c21a943538115008203241518d1c819306740314041808215d42b9821080c7018403185590aae3552031c0630196035c0308d4b1a2633942a18dd50192070c91a8d2c80c732bc0308cb300c6061c6584063819206fc0628caa80c3018406980cd19564874661406180c2153c064934080c315d41cf8571122e03343be80610cb2338c004839f087e33ac2ba856f2672334c2be80c919aa168c031825119da19dc158406399ce33ac2b7857119b61b646444061819a1df432c8ce300120e7c21f8ceb0aea15bc99c8cd30afa0104064857108c60184667883319aa168c49f904726f6336c1868b3880c3118c00480cd0efa196467183ef073e10fc67585750ade4ce4669857d0082018c064869d0ae201540af90470112336c1228cd50b46304c03084a50a8a10ac3df8ce9016614bc216406183c2018c03087750ed61eac10f947d068e1762419c05711ae411c9bd477d812a463c1cf46598ae215cc1b1443f88ca10fa1cfc39f26fa19623bdc0d301364c84a5c476f8886462a3acc44723151d1607c87368ceb15bc2b885cd0b8e24fa0c7c055031d196606c80d3197116b626981ee8ac7054c6ca454f81b651b226ccddf28ea3742260c57115ba13041bd85cd15c1135e12a9124898315c45718adc889b183c2b786090ae2178c43f867e887f15bc2b88675234100266838008884737a49968dda87270c3446c436b928a0dac26684d11a210dae6e684d71a29025e0ad93168013002467f81991a92063469581b1012e3712178c69d0d4a015402c84fa8423014c968418f8206455a009c73f26ed00260098008812f15046e44013812e364408b823d047235ec48f8d5e8013063c04b8d91029e002468780f704223304178811b0eb2004a178c0971b2215bc2ba82d305be0b746af8da30512084a108c0091a1e03dc026818f1b82025c6c8814f022e00ec2b7857501ae004c08d82d305be357c48f9433042635ec6e3945506d5004e07b804d1b82025c6c8814f007615c42b9874b0ea21d5c8c5843f28aa110c6df8439098e04bc183830d089a35a2004c18f1b82025c6c8814f0076015410882f10ea2153c0048ce100961cc43b283931abe0b7c9db811b1a5603d400981fd0846330413c8562884715d42b9804109810e4e0c78dc10a9e084404b8d91029e002467082f10ea2045c353869507260b4c17f811b01f2064c6954393812e045c48f8d7b009636440a7803b0ade15d4a1982131b8e0dae13694468013063c6e0854f05e21d441088055012e36440a7803b0ade15d41b58d7b0012357c02292691a5603e408d82d305ba44bca1982131b4635a46e3826d05122564660873f07250026178875106d635ec0c78dc10a9e084402a80971b22053c01d82df276e046c6958009002649a439880410eca330413a81fc86d7025c6c88117123e357c9db92371a550bc60c78759031e370410880971b22053c01d918b009e35a4178808721910bc601d818f1b82084404b8d91029e462c02882f11b7d084621f844f088625346e1418f812e045c3538695031e0c0448f8d7b1b220f841b58d48831f025c6c8836b1a9213640c78d2b01f2025c6c8814f0422046c3a88769022e247c6af85710aea372433b8917055a35a4136933a8727023c06a80aa8423063c69580971b220e4c0a78117007615bc2b885750ae60b7c16e8d5f1b46247c108943304260a246bd80871b8e09b466080d526ee1d049d58422831f063c0c38d48831f063c0668658831f025c6c8814f007615c42ba83dd07c237246d18d7b0cee4a040c789171abe33046b482df03c20ab413687450ef10e4e2b78571045a090411e8dc71af619d423285e68337211c36d41838c564fd204bc097030635240cd8d7b03260e4a2b1c1931b45) (ReplayFast.packedGroup 6 0x3b52590c45302aa07ba573c03b28a116d62c685b5271911860f3913108c2163488d949d05092b8e37192c08a9f06b42a7426b806200ac1354ae189521b149644add8a4a453256bcf871d9e0b7c7bc4ad1a1d2418a556c4af095626e254bc2790afa25e253acf831f3219547d043138d7e0c4a538cfe10afa3f6a534cf110366398251bcaf1056e2a5a501ca9f056e2bda4fec6b324d527c67ae93311fe5088e06380c5005a01fc11149ef878652aa4e1cf63269e420a40ec23f03dd132635b881d0fee27242d284c90db526ee77882df2021260e7078fe508ea3fca4bdc24f04aa0b024b1c5dd26192566177820c85f3098417c494d84a2093409e4945807203548c5436f872a0dba2fbc5fb0bee4d724a0d4bd08ea4ed2489c29f144d2436296851891eb0b0c17e48f384960bf21b8c68d06e10b5e2b382e105ae534c2c143a18a560e8451b482f88de506c91743a18a424a2c29586fb000228ba08bc11706820bfa121c243105d026604c80b884170e8ca008263058a381c31c820b074123ae3738d8c894b03ac25248e187220ecc9b5914a8bff00e401f846f0c4a17fc43948df9062456c8aa48d98d86043a187c7e709521c2c18784dc90e712ac43947cd8c5247c48e4803d007e160a322c39b07222a5a246d3a505c21da43a88010831f1b0421386450a4611c425787cd0919006e00d818e91af006c8dc48078036201a219c01b0865231600d91be8593006c16448bf80364b6a45cc01b241522ce00d8aac9163006c90748ad80364822454c01b22bd228e00d9156913b006c8874037803600da044c01b011116b60a585ac9137006c31b93da912b388413a9012814b0294239488f8dd6497a446c567056e20da381c70312a9222600d8463232d22168e681cb03723c922f8c6e30be11656028859490731b9c41c487b872a27c23bcc03d0ef11416315850490ef17d44dd4271806209c243ac6b9286916fe30885be891f191424748718c5625ea427c62b17cd213607d910680230514008483381f23142057c22f015d1f3e365916c8f6303ec53a479381f64aaa287c0fb0a1d1abe07d93ec85fb03ec17e430381f60c0a17fc0fb05fd1a4e07d86ae81bf013406f42ed8d261a5434b869105d91df607d925a8edf1b8c95d47238c6a1e4a356c0fb28f1087615c821c8ccf18d488546518dce19422c9c6ad0b25177e359884c815b2f7c004401f8c4a4a72008c0f70235001e23a87b10e8202b40038011003d165606d876e80f311d403c445588162a6a21cc4391fc63ff40e88e78887310e485181b91d8510e60de81bb1d5510a67ec83d720d10dbe394878f05724f5c2fa836e83ab1b3c0ea441f9eae12147ad4411837206d4725434780b2014c7f78e75090a3fa2180d14d27ee451a10fc1e1043d0b0607d830084b30574a409393027204fc27893d2848b006c96b417187de11042084105869e048203dc6b30d7631e203cc0d3297101de32088090f9e124c93f40758fee1e1c35c8347278a0c4c2e08f32808f011c7f183d51fa5011e1f08ad0808b006c02a91c6808748fca5340218bbe19e200fc03f08ea1124931401d8c0e184c149401b8036010c454401b917222fc00d888900f2007c111801d111a20cc69e8847240d006e03b88bf003a22341c8802100360b0c16088b90682010c45491f110b2214c3fb90f10e7622b4022807504b20dbc34486dd0b821c741224045917e0074446839100360b0c160834100ee010c45491e9020a0ea43be4043917e01dc00e888d0722006c0228047277a2c8430f86350efa09640214077803a0ec444640758e46006a021c6f10036214c42f90f10e5a0dbc1f182b506820b0200ec4550037223c44a801d1166190445f8493003610a4438401b803a22cc2498641117e18bc236807500f612940108885003e011403c801b0a42010c427885b0f9e20242468657083e17040b889c3044a22b42d190008087011c4428045202a010c77c82df087241c200dc01d1166124c03a807b094a221403b8043008a011c03c801b202a3be416f836720e1006e33380210b2a4dbc00e88b30926190445f862f00ea01ec252801b0186221400f804500f2213c42d88090cae17040b88f771cfa088c19681cd1e4d213e317833c82e3011402385c10afa05c2333c01d1166124c442807500f6129403b8043008a01e477d901705be0d9c83d4595803a22cc2498641115a22fc6cb88b8887301dc03c83668043199c462401d910a199c462807900ee0d9c45f88b907360d3c00e91f110b21fdc01085c10dba1adc1bb889c804300741a78045008e1c74806401d869e1c741bb88a900863bbc023907300ee0074010807b0b2a144c21c9081097a04ec93b890c9067199c46285c10b8a3ddc45647bfa092386c13c900a8efb43e44384245803e01e48cd8f7704460c6c122425984b221c2334c0fb21d5199e45f86671135165631a85948ccf199c33488888e470ea408246698e4604141c586688e4722141cd8669912a4dac9544595808a011c2ca4667948a228a2f3c62f247e45322d9c40b0b65176635f839120c116ce87191c921b916c61db872288ab0e9422a4599809a48e20fdc1fb2065161e31a85988b0b18bc9e8454f838e06fc79045459cea070c71d44998a7a154c3894455820a50e220ac2bd076a105221bcfa305c23f121cfcf6d265e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29a60e38e6c9283250453481c1038a393a534ce6503963c524a0ceab1ea206fc7ca45458a9e151453481b7128131c66388d511a3e07246a34c8d991a35cc936400781ae001a381c63f0e05038622180e095d33a3457442a3829a0a8a2a7c16f0a9d34ce07694088b531b042d44271874a09c266dc14519b51d660a687588b6b093c2da4959845e3df2459c24d12b1005e315801686fb0df4459411f8076047a3bec6b50ef9038606b80e09a5318f46cb4cf7a09a3e0c0e4905c98e331c40d881bd1a5131c66dd81af1a65300e1e5843893473c044d19082808f011c67b4b179eae3d842d18f2a93470b7c80e479d934637644ca43d587aa40dc83683d91f9d14be58b879c8a4b31c429785290a4a300a297cc0d0a5e31926dad42924f60cda6c7cd8f01b6036482a4d8f9f8203747f74d6ba7aa0f32673c29f12e9304e06d80cd1d6d2f8606680d31bdd2f667008dfd038638325eacbd51eea3c940e18ffc97ab2f540d581b11ec51e765f08bd8820f37b429e8553020e05942aa928b0c9e36d43ce818d2712339a083c64f1b1e193c2a9853d2516041c6098d6b1b6a26ac9be85511b8229d46e48dc50caa3822690ce051f31304e0838c13032235ac2a9853d223e34826b9c1bb036e393a609cd6b020e15442a9853d2516193c0c88db519cd2f966098d7317c936861ed90849ad706740834cd199a23d9a646cf251ffa073473c41079bda041a56ccc8d1b85041e2a8810710322b6266ac19319c92b662a9853d2516193c6da85530aaa041c6df923519cd041e2aa85530a7a4a2c3278ad919aa057c4d592b5273252ac18e8d6b065a36846da8dc11ba205340838dc899ab154c29e928b0c9e36d42a9855519a9384e06a80d720ad371e38b87190d424c2a688cdc72059341e6888d069c1711bc0214d119a2238f479a4e09836206b47604e059d76071c85e4d218a8a153c5eacf15036e3e7a145cbd50515165e2cb8fd89a1f1c3c6904cd59b8233546af86551a1d37e606680d31be9371e1868f589a1f343c7f941079b8e0a841f08e1d20e6041c7c44dc79b8e408a6f8c6950d4e1a944584ded8c9e363a6efc7110c39346675d8f99037e3d72672cce51a31339e6e08a750356339c6a486551ec937467738f030caa3bf26e6c1ad1d55372e5d98b9f1762123c5da4dc5a43629d2689cd131b8a39940d98f149b93370453a81ad1d75371e0278d6b1c36413c81c8f830466041a6e2c1ad0356393a6a4cd491f0537068868fc299a333446e08e4c822b1a9c352811485930b2417f4dc39e463fec0e18f729b8306dc7604da3810e368a6dfc08100fa144a6dac4670bd6368e04185129b1f36dc98e851297ab363c0db81ab1f012e4630486170525089e1968226906f181c98f419b906e066a58bc5cd0b8e2f5256cc45908750f5e1a18b168143028406343d587ae0f541f08fde87af412c1eb8fc09343528ca50817e82d326141c68b9102d22682345c64f0d16173456c4437886e3b4476a82db1dad2db65b68eda99173fbc738848b1fcd2e565ca94e319152db67e582df1f51063e5ab8b8716da063c5c64da180a2013c0258e849b3f00b46cf4d6b807600fc01c8df880bf017c9cd8d6a9ab300bc7694d2186fa1aaa646cc8d035606c47b04c8d9e2606dc7ce4c69991a34844bc4a97801204f465c8d771b062a5c6ac439f98d20e7a6cfc03102fd045608a88a29b2307047b54941837638e21cfc39f128239440e58f049b1f3c1c0d88f349b1b06ac0da81b71f2535ee7a081b11e1135ae2ba86aa9ad3013c4284a7194e23e9a6b0ce091c0910de21b82dd05be3e926afcfc31d2a06cc79b4d499f8606ac79b4885910a3aac7f181b31ea134b606b80cb1d7534ae01d945285472cc41514cab9e1e06d47c84c9b9956326a188ce2306223aea68dd4670156023475640b9a94202e2634c94118d206e40da8e389a333f0c82483dd2071345668a8d1901ae03446f64d199c16032c7384d1581a6036c0668df09a273dd473c81bf1e4934460d981b71d25343e75d81b31eb9333e72b8ccf1c5206dc71a475388ba1d4a683ce671e2e07347e04cff83ba077c04442198c46086267bd0391f860f5c8264cf183864172676c29f12ed1d4e075875299d70a7c4b84ce5852e3392674cf431f1206fc74e4ce79f323fcc0d58f5c99cb48141ef83db1fa5330e0a68cc299c717ac5d3808899c300ac05c4cdb81ee04ba2d6c04d0b59335e13b8ae699ab3d940d98ec499a709dc1884cd1837606cc7b04ccf837606cc7654cc382a2051478f4759828e05547644753a9421d4a3a2cfff07be4262206c0510eb1026e68181b119e100360a6809b0e8a1d4400687b30819041e22481068b1f163c20e4cc1850611aa657d027046240e2655c23504823eb264dcfb104663f42403d3af02e10d2e1658806862b0d2c18a814b0dbd08a61cd834f04521bc2644ce6b1ed606fc78d4c699e1a3db40d98e5c928325040e281af038238ea4a0c39f035a06ac721454f8a8a153c0d581b11c9515164a0854f0a8925067288f05039a3dc200ad1c5097a003c00a894098a3389423a90a698272f9424484831d69225611c823d2015001e22480068f7f1efc709889497cf12bc92590da97bf05d48bc90f12562433a4b9c29f12e509160b380ef04892d0622982410db2019259cc1e904192cc60a8815502ae) (ReplayFast.packedGroup 6 0x34de307856f0c1215c433f8d770bc634da6d3c009080218b45f94d999a8233740dd8daa9b170024200856f0ae24a8c6ca8daf0a5f14bc5eb4d759aea356a6a2c2111a89356e6a080611ab5360e6c1862d188f15bc2b88c469b0715c42b7860f0c1219fc2f187451b05358e0048dd3000e331230ac0091bb6332c6b180068037185430b801b223e029a6bbc60f0ade18242b8867f0bc6108ca1b8a7a9abb0dac4774adf801215bc5638ab108162b7a65fc6a705fe4e1400484011aee33ec6ae8cbf254637bc6c54d95801235742be8dae9b0b361412082351ac936166cc82331add35166a28cdf035a349a69dc98d1b61340e6818d549a6f243c464c6170c120a3c00484010ade34da08fcd4d19e634746ce88c9023d34c66a58cf99b3a001a177c0dd0892002420084c507c233e46ca943d097a003202fc00908021a7435286a30ade1a5412682ef00bd340e6c283df1b6124a66818d30921f002420086090aea093480140dd80c2352c06e8d3a86ab0ee41aa42a58c2e182489a82a491df00242b788ef121e102c4944d0380123774a228d0281c3002420092a31b4e32fc66e80e11b493b4e30b86a7070e44dc4c68d719a8234940d58d0c931b26149b3898c9ac7358c1178d709aeb35040aa8da89acf358c3bc8d709ab735743bc8d6686ab00242008db906aa475a090c74d001210049cb8143024105a635383030c2e15bc304828d130a2634700816907be367269fcd75258e08dc6ad45639a7e158c6a64ed18ade15d4a1983a9101d112600484490896374a680cd0128d1367600484011b393b266208bfb18a6123c61a4ec7849e0bf269fc15702aa34fa68bcd171a9d35d69638d749a17013c0268d0a9ce30a0ca044d379a6e4f744bc498180e601c44c0479d8f3a274a6b9c64b1ae538fe9bf8d7296934e749d793a094d70ee498343af96920ebc5cd433584860cd232ec65d14d532be7388cae9c7338e40dc81af1cc9377e1da89f286ff1bb41bf8dde8143028430e4dc59b8a38fc73481bf1e3138fe0d681ab1c7d39f615b917a9b834a1424e4d919b8239f46c88f1a9d573c2c0d98e5a9cfb06d40d78f0a9b833f547a281ab1f1535ce34093c10cfd2e3e369833a92af255c5c74cc3846a1032260cc2127b213023acc60d23c108ae933913904551a5e27c86970d5222fa27dc6a909f5052e3ac814a958b12248d646978d221a5c27c4abb9d563b2456249ff93ae0d3c4ff43d7957637041eb4a9f953e2b4a645c03b007a3b42598cd731915052e6618e7d02963b1a151c2a316623b4a1fcc3f916dd3b4e7e6814f02a63b72741c001159137de027804b1d0535866b08df69d9f113c0f74ecd889e1432764c34915192b36547834915993adea208a7a9577370455d4eab86860d3c5914b2b86860d3c595475d8eba4272754c6b3069e0ae41d992f9275909263608248953f2b0c54f80031521324661d8003165d2b4662d8beb15a2324269ec00118851dd63ba8a9106922b4a24ac6bd092932661db89f6972b05bc41741738c82171c0b94775869e1dd224ac6bf09292ca60008bbc963700045fe4aeb965230ac0018c6492af32140018b368eeb2b4c1a18b328ebb1cac43586fc8caf11c42378b4c8c0b0d2457845a7981a000c589457f98de15fc61a45a5972a3262265cbb100062c0a10dc3af043513267bd8b92892b1acc5954481876e2bda073ca9301ce2baa1fccc2717fa000c58d421b857a0fe44ab42198ad21b8c31185c70d6a255410c885b10b2207c40487f70b4e169432b87670db608c421084950902055c399860503de1dd412d80030435066e15c819a87f31d7469e84cb0f0a21d2052c3f9014901d615b807486131d9c18484c89d27171c903462590ce2194847883880ef189403b4e8d89524e8a4ddc9bb20cd184621490888c17182c30886789c533dac0e18f1a9c47388c7148fde9d0b39347b681cf1e09345e68b8d309cfb1d646618edc9ce308cc11e90229ab337e40658e7897b70ec41da89ec8227044c5ed4cab8d4e117c18141c199563dbc7ee81c11e3d0b263c98d59059107a60f492789aa335447fe4e6f8cde198c2704e239c52388a733c2c305fd345e0d58d169cc34e7c01793469caf013c0258e889c5338a46c68f11037a3c32726c1c303923c72720c2d3086e38f66608283005a40fa71ccf751cf207147f14329821a0ca40a04deb81a603346f54e29835e06ac7a74e25835a06ac7204cab9e9a32aa6f9c0d3019a37ca65acea91e9e06cc7ef4a03996a280a20ec41d0836021ca424e239ee207047904e1d81f64faa70cc1b31d7d0ffe22e845707fd32c63188cb09c13091c8b94e058d664b2c36e4e01937a0e3c5bd43978c620e5a04cc0eb013137f673a81cb1e4137be16f8275130d11363078609089a19e26f6c6b307660ae491190d49bab192ca454dd182d646326e4cf591eca168c7964dc59e1239640d98f689b8703640698e1888cf119c2318680998f00246638d4f1a0634c46ea877b88ea1dea6e0c349069e2a2a1aec35d195136ee29683b9196d0a9e15382a90111365e3148b889a3f15dc9a64cb7906a430c43285fb24c91e96379885322f2432c3d24cb5857a0ae45484cb18c5225e210fccbd196232b465a821f196d2bee57d81b91a3d2bee57d8f929ae712242418e6e9aa306bc8514d478c46434268fc1af1cc1)) (q (ReplayFast.packedGroup 6 0x148459840b1871a3aa2056c3290d59026e0d88e4c811b02a46ac408b871a37b203cc27f03d101ae8a7882908de1a1c86f851680c31ae418a405f8d8a0c3a020c5f90bed00fe0a68104803711142d640158a462f9a006c53115c10026004805900aa1a74352800d09fe24046ae400d8012260402c805500e615bc2a0853d0a7e1134178800d11de136433a80ad128d0036178898100b201542b78571125a250c4a7837b09b1002600d8015001a00fc078843f0c1e155c34e853f0e2615442ac800909424e1c203943700810026004856f0ae215d46aa8de31b6237a4030844b02aa49d42d2944b122e0e6c1ce8d668037069400ac00d0aae00542a8853f080e183c34e871311ae006c0594015807e00342ab843f0c1e00542a8853f080e196425080f10d3a1c4c2ac819300be50dc292892880bf183c34e871301660944022836b1b4e14d468b403f801a00fc2ab8559034a340a020c5251bcd00fe00685570ab229e400ac5510aae026a006c0150c1e00342a980090ade18242b8803f1a4619e46f48ddb199602b423a852e807f0054307800d0aa6155430493bf1a0633bc2b8856f00bd00560d1800d0aa6183c30481a7002a15bc2ba93390d4e0c0c69186791ba2130200ac00d0aa6069c2aa8d02801b183c304800d0ab6150c0cf8199033a07740ef88d7002a026c33c82530c1e1a7438980b30d4a227427a801b87960d5200ac6170c120a4469b400d802a00340c681a5016a1124004803f0082158c045826d2876361400d8d4b196634e406b84751ad1006e05a800d034a063400a80410116112403c801b0a8201aa045c6a708be0bf476940798aea15cc13693851722048c1258037115a022c0048401289a0f743278d93287a2ea465e406b9a4a06c46d54041a896058c128918d1722048c99a88ac807f15bc2b89461007e006e00d92751ae100fe43f808128962e440994015801a069405a86170c120a440c68ed3002a00fca25929a807f1824307867d0c2e0a4400484010ade2a5c63483df1b15005630b860905221a7430786a50d4e15bc2b885750bc6203c33f82fd0a824e2c22d84f5271235c414583df1a9e34740e18d08801b02d400688d700f2002420086a7002a0bfc48f9385131a33d46d492a319f612f45544015816a003446b81a900f23404224800900d602dc2a0803f0e3a0234136938500820b4ca1d92371a9635346598cf31b3a354c68a9449002a2b9c2e880b0811b002434e86a50d4e1a8c2b886951956117c049944306be26346ca84f924220c1c6d48cfb1b4a04446864041a46e0f2c1088db90376337a01fcd010892002401f869d0c1e1a942b885750ae61c7c38d8477246e245c02084f91a16366421e836b17020cbc9a880dd011a32ac2f2408d84da4e14169808c81bb1fc43988ecd0b96334205bc60f0c1219e404dc009080218b408a8c2080d70944224856f0ae21704a30887f287e01ac2b293b308b60b4c13692371a2a038404d853901b9023609080b7195a023466640dd801210042b88ddb199618b423a8dca8137340434e85710aea15cc1e5853b107e131c01b808b016e1fc404d8d4d1b3a142205bc73f024202ac656409b87a636f203cc6170c120a44353856f0aea01e417f8213131a32fa03cc6170c120a44307806b0cfa243c0b48d8a80d71a9c2b78575101e0c0ca1f400d801a4a040c98d01016a00242b785710aea02dc2a0946101ba047c38e80b3122e361403c806b054901e6004856f009e35bc6b28d57124e35b2035c0611a021124004803f00d61cc404d87d90e7e050c10f84bd1ba601e4697421f9a0211246638d630a6614220a1c009080233140a18cc9068a32f208fd2810ae215bca3085750e3e1bec48b811f04da0ab208fcd851a02002410f84551a6103762b8856f001a02d40c980b728c215049408d01001250ec8ee80dd0e3a02cc08f828d051e0a966a58cf919650a3e1dc8db90362349a146c2510d3a1a9435386a30d2a4d2499a88b0823f50ec34e86a7249e0ea4049833f06bd0376128869d0c1e1a9435386a30d2a1c7c38d9349289a22c205bd2811a021852006c193016a183c30480b70a820a3c14680dd08923b4469f800d0d4e0b046e7811e801b131406e84490012100427982ef1afe35f465c847500190a3e05b828f00121004307856f0c1215d445982a5074a108c33e8c690e3e1bec22ac001001204546eb8d0519921dec69a41158ade15c408a44238ade15c42f1938b0e3a02049d980c50d3a1a8c6f8831d1a890a963078609075650fc1af867d28421c7a147c60f0c2e1a9c304924f07520a3ca1982a5051b19f438f86fb0ade15c49ad8001022b311462340b78c1e15bc30485710cfe35dc02fc5e300be232205ac449034e068c0c880b70d4e15bc2ba93390606235c05a9345131a337205ac6a70ade15d499c830311ae00242b8826d016a04540498cf515be245c6ba864515420e4422a40b7834e068c0c884230a82235c353856f0aea02dc9a28cdd02d22634407890f05fd02de46b86170c1202d405b828d1146045494d869d0c1e09349a4871b223a351266ecd411a4a06b466e44239a02235c22486a70ade15d42119339060634ec353856f0aea4ce4181857104da02d408a809319ea49d448b8d5a88470024200860f0ade18242b8867f0bc6108c6c14615a8760024200862d0c29) (ReplayFast.packedGroup 6 0xef45dc811f17620ed42578527042611fc5da88590d9219343c387e704550ef61de847f10b2214c3fb91790ee22c7426c83b50692481ca2f80750a8e17046168ac1067226e21ded14518650d8e03585f908ae14e436587cf251615941de921d06c64b5452487cb191a0c745139245189214ac3dc44578bf2115c96a8a49144e312495281750a4e2e0a22bcb1514f6183c22b8bc3093e149c41a884688af115c53d4617946a127a22bc45714ad183e6189145176d17e62fc92d50c1e14e43e785650c2e189462492a502ea25a230bca1d243a12443e58c8d063a49141d0852b1a522fe2307c60f0c2e18963fc847e8c1f183c50e461798924a940ba85270a562d8a2fcc43d0bf1183e1dd85210a4e4a2c26c43bb88de188c3e283ba8bf317e4304847f10b2214c3fb91790baa2eac5d0849f15fd182695285270a5628c22fcc6230b622ec4257852728322e7a2d8d145148113664858c3303d230ba22bc77124923ed221ec5390d964a2c2b283bd06c7456422b836323063eca211c52125490efe293852b08790eee9148b7086f7149c2958bf2862b12ac3738b57062a2bd49958a9c862b123c3858a99056e2bca035c06b14ca1c7c18a806b06f62f3491783b910a6432c97e8c0a86f70c54035837b08fe214c865885b1012188c31f84230b621594248865b077e17dc1d393e3075a4bf41dd43bfa3662cca1bdc47f10a6432c1bd85210a6a0eec1d681c9037a073c21c8f75260a3c921ddc47f10a6432c2188c0c86f74d8c4ae83bf17150c560358a66843f0efc29690ed02ea11bc343849a80d71c7c03541ff874a183a0c1c6b9262501ae10f818300d60c5423781ff09560ee40e290ed172d071629685f9229901ae03581c5095614b41dc90ed0c122d620e2c1c5176d01ae035836d88de0ee429690c2862b2d7487a8bba83ff2dec0ba852d062907165a78175038901ae317852d00d62ddc1df930714f5060e10f81ff06da329c6308bf1173a12ac50d8a250f2a1ff44ea8aef0fba0ea41618a810306218c64b436d86da2fac4da8b5e86db0db4624817514310db65de862f06d90d760ba82b9072a1bc402188530c064ada0ffc21f06ba2fc45878b5f057a0eec0ba81fe86bb087c1ae821f0c5e0f241b692a514da2bf41da8c4903623f8a1b6c35516f9087e1b6821f05960dec51583b9144e14b46a3860902de493c4d383b9073a1c0a1bdc37b0a5a13622fcc72b10d6257226cca7d0c7e2dd4526437b8a5a4a948fb914f24c9087e1b6821f0a5a13645868bbb17d20ed498184ab06f6219495c916502de243226cc5f9251e1afc4c58b14843f0db4296836d043e136458a8ca522b9087e30b846f18ba51ac62c8b2526c60d241dc886710ca126c3c3916502de476c95c868d06be087c0d58fd28c2f01ac8a7930316290db6527861706da0b2c5278625150a31240b7924f055a29fc0d88fc28c4b2a149528a4e86db293c1b6861797e22fac23f885322f21dca1b6c61706da14ac614436d8c2e293c317852108de3124917816f0362216c5ea8ff90f8e20f41b68ee08c2f293c9528b4b0c2e187617b8ca88c2f293c9528ca7229a1ffc40483a52572063433481f316ce325c10589d50f4230a230ac52b17f913668a6806b0e5621ac26c460f81f60b1428788bf094e2e521bdc4ab0c7e1824586837b1561182631f91c08bf32eec5db85b1160117de6768a608bcb12ac02087048ba3244c4b74369969e2ee46ec8b00830711bc20585cd0602060c29083688b970adc3124005872200122dfd23519190dfe17b920701f631fa147c535051d0026004837e8b5b002432e40a1801202822c5c009292d15d60048e6e8133002404c4573801238722b8c00929611186004846084b3002412c428580120a122b7c009111d028e00480a289c30024270450f8012143a0b6c00902d90bd600482f48ac70024a11452f80124f4a292c0092611145e00486ae89ff0024873437d80120df2060c009018113d6004911489e7002430e44dd80121aaa26cc63f26c643dc5a344c58c6218bc4d644c18fd6127a24bc52b12b5117e29491eb21de307a22dc5290eb911565758b7e889b30f461f8e93187511260008b1e887f4ca40068c78887b30045888bf311b22d8a216c12d09ba109c5ab8c9d0006314a211c5210e5e11fc42990cb26c6298a203c3ef08590f4e85b8b7c86f71afc15b836b8c4a43da1aac39112fd0d162139198867f18343098678865f2ccc2ec8b8a862f53a488e9254862b4bfc28d42c1a3460b0205ac0090c6e44542df80b5006a00b4239430f80121bac68743098dba207436f42f18d6a0d4c2e586dc83db17040f642ef8b161a4a160cc730a4e321a152c70125e60452147c53317fd0a3688b8a8084ff1a7c44241e988fe21643fb885b1012188c627880b1a52279c3b3804f0462125c0f4422b8d6e0d2409686e5062d087e1da8874842711fc42c87f70dc618f42e38309101507a60ab8ece838b14b46a341a3834635e40dd81b71c91068e7af8ff482d315a42e3819a828700046ef4123800230da090ce29036206dc785409b9c46026c7428d8d1e19047e0008b00822b1af452c4111837a3a12070c0e1020a07240de81d11ca104160708afb1ee2071473a40e181c204145348f6c820b06c40dd8e5c81c32bec7ef40dd875a38e205bcb2b159902d6896822a8167))) (q (q (ReplayFast.packedGroup 6 0x1b1425782b722ce15a497140758066003650084ab0dce28ac8a687fd0fce01d455e8acf001a2b9203ac7872656459c6364033966a31046338ad5181e31ec8b3922d001900c60358017006600c438e837700ea0dec55d918880eb0ddc290807507362874290827c80eb2b049148aa8806700c438e837700664a2c2b2842b22ea1ac408f80750a4e14ac588411f875a0d7c90e811f02c207a4293852b174107a631786f910b207a45c48527156907a63c382b7068620e498a81cd19b105862f38160823f047c9528160823f0e6c293852b156900ce38e83770a4214fc019811f00eb01d42f38aff16062c2c9268b0680eb4a9403a411fa6fe07a203ac39b151100ce29f85210c961c741bb803300ea1b249bf80b51962047c2f38b89134a2a9c1eb8e7d1749047e952839b073a261a03ac52108460582019c3c50c961c741bb919b19461ac401985f10bce0af451b4033895619144c291db0c6e043c3fe82990cf100c61bb803118562b0c58f9167073647b437940318eea0d7c38e8377053a01d42b2842b09421a44350921d105a1a7c09f8141249e020c0198031082e08342c3811e80eb1c741bb829d0eea0d7c290853f057e27dc03a8a20857f192c3758637285a098c27a83a70cf20304415920307fa05046e28191061e0bbc1494075857e1be442c87f700ea2b4c24f8aca80eb1f9c3c382f723360eb48b3807518c90bde519843f14a10afe1cd839d13110a765018455153e0e6c254829d16662bdc35b921e853b0e6c1da9167000a1e145a987290df10a662e0831484fb1a0c52041e983d22bfc5448b050736365a0f4c5e70736275a0b0c16113b60adc1cd85f082c31b143618bc080ef459c4468784802f005c03b8a848203318430e8b4a80ef005c526801700ee2cd4586852d229a1cac4359117168d01de00b810102c214b41db84ab00ee4ae40b7919f0a3105861db852d09561afc8f188110b962ac2080c01714c901de25586bf00ee46f48f1407790022d7200bc10103d2005c48e894b18be2ef44908b27069218bc377885b10b2214c42f87c70f021e1c3fb91790e5a28449038f7f00ee0ed43b8812302c22b2413e81ff137e1b3c1ce8c5507ca0bc40ed8b2082c30ed41a4839b056e0b940c1812b234901de080801718be2c9c5de862f0dde21643fb885b0f8e07a45088f7f10a645e44a591ff0ee2058413e83a5257226fc0b7818d073a20bc03b8ef282c3317c59387f714221e041a4835f1592366c1cd82b705ca1e6403bc4b32349005e08081e900d600040b0807704fa379400b8afd0c5e0d5203bc0770c5e2fbc17b8b0e82c3131403b8161161e2654237839d144a010c9438afc82c31314377885322f21dcc2628077189205bc95c829880ef0d7ca56807705ee2c3c6249243254901de576839b1712309a00bc3a901f612ac6f2846f0c5e01dc0b086ef1892216c42c816f0f8e1f743fb80170992481a03bcde50c5e18dc1d78b9b057a0e4437c88410f1a216c35886c304ae01dc9f2866719290a662628de507f21e741ce86f92202216c42c88530a421f1c3fb90f10aca47942488b9b0b5e1414200837f172507a60808bd318862cdc64289571a7a0bdc95c83a5031a05ec3c9866924aa53a40f986ff18ee082c4e79235073a165a080c10103d204047dc8a4506da2c2a115c3b713e507a60f48a1c82030ee4080822b0d660a6452183cd0fa2435c4c982b5031a0d7c3ba87a320d612ec77542998d6604c437788532196452c3238b1317ea1acc09886ef10a6432c8a5864710be1cb442c878725be45bc92089b311f6481c1a48a11073a114c28383e307ca0a6414e81b7057d0cbe1cd8aaa84572f3c599922f0d7e0edc42990cb2296191c606410182020cbc1b4822b0c5e14b4535432f9f7212ac8768a4515f108ae59185d916f10406080822b065e1acc1b1864704250e866488b5686c7452c470886511262d4a1a9c62f0c522f22115c3b3090107a68b48a2e826318c431789a8823f288452e89770b662782080cb1f0bb22dca03bc101193d01ae08f8a65023e01ac0988a610df601dc0008a4280ef1b345198a210926298c9178d2910b6297c326928b0a4201da098c11f00d61bec0988c3d00022c5461e8bcd087a318c30b8a7a8263047c03586fb03d21124000847f10b21fdc61f844d076a517c90380751872170456180fb026107a608f806b087a07a423f88590fee2944531849f13ed084e2d38b6483d32ecc61f8b1f1856084c23f8c3b10b61b24326928b0a4201dc5fa411f80d6047c53e8a4d0df6000451581e9149a2a0411585390f9e159490e87cb191a0c7474792448457050c52d914d0ffa1fdc3f387dd0bfe1adc281877709b6407c92c881b0f0643540a6801103b60d4c27241e9949a1bec0f48001087907a652681e9161a2fb45e384c11f6907a65268a01028645343fe87e715023ed452d41438a4e14ac602411f80d61bec1b18541023e0ef40a186fb0002188c1aa8a08823f01ac1b186fb023e050e0008a48823f01ac1b186fb00022874311806b06c6047c263854102860d544728b7903d220145ab414380d60d8c08f86cb0df6050c525847f03fe216455d87f70ece27cc523807513b9047e2a086fb023e0ef411586fb000228741dd83a10a4e166c26c43bd9b12064c65d411f8df6047c115c0010c1d047e37d80010df6) (ReplayFast.packedGroup 6 0x14fc03580150d02064c09a857329523392032c319012a13bc82884f109d6131c1a28d87035e41340339039013a0194773883d0ae644da032c1ad1d2a416c1768065243a415a04ed039045a32bc120889503ce089c196905f0b56509a032c0db00761114028859500ca1d441a78990812b025482b921d068a04ec0ae809c812b0d1409d807d012a41340d781b91f0648d474a40958632416c22780db068a04ec0ae903927123b9c01d807d01060504176832d204632bc027873523161d043a88095013b3a540d68326812b3b9c17680c3005a025404e8e1b1f064ddc9db899104da402c169820c868b042c1a2431986325254a4383459f0600ac0d680c71d290c6618c905d03620c9e7c1832583ae335218cc319209a4d3c23b84e31f0606c482e4319835e06f47c1949520b90bb66c3815502a6051c0a6905b20723cdc773883d02064e24192831905da137c26e43119a5a0c446968d1a820b041479f4315883e392a187c0d3019639d2184c15716810b46168817b249d0bde4418a9485e301cc3dd42ef87a6310a164cc4315920e6c2c242bf9132230c46388a722d22242074c0e91ce10af6745830d1c9d0a762979142853310842e49342851f14cca5f933d222d0a1602a91fc84fb43c40ba83b106e22f7a020c04106d509c66b5838484271acc43041e988a60c22050d2930141076e2b486c11d1a20c20e0c5c7091d05a635a8168834712bc2938bde82871984279410589a6134483b402f8a5614b46134005820a0014035853d020e028c0a14005800a041496a86cd0c9610ac65184990a7e00bc1d685210346298c0ed8b5b24522e120d1c1a30382076e1aa90fd072205d42fa85f30d1a212a0e0c65703821ff439587dd0fee217437992950dde48bc5aa861f0c8a2d3c9f48b508383434c5b0402f8c961b3437580c5223e031c040807f1c7e00bc01584351ae61a4c25c90af064e13720d1ca0d272a21643f38a4314a2140c26d8e191ff1050e6df8142820b0414035853d1b7e005c0a1cffd016a26aca598f9f223a06b476141058a76041208fc62f02620d4c1058aaa820b047c2b2921d002e0014601810502864f8c64681291ffa270c1ee90968287001408f8565243a300c08282cb0286323498b8b090c6633920a1c6ed070e15143068613271202640d441058dda487400b83a7032615140828379063a49143198563240604ea08fc0050a7a154408f8dbf018a050c16581a3135632320d1d24f0345050e6d18dbf074e0aac00b8142823f36fc29e8017018a0f2c08f8211135632d20d1c545271252cc67081a8831f36fc05a41438d025354922411f8796006c070911d296504466a88f9e800b001429e8dbf256a02d2087cc4918bd02d62df8bd4815b119c6b940a394ae149c2988c0a813718bc3148bd68067064c2a2401b9c46044404d401786a20a3c2968350802b01ac00b83770e3a003400d8005001a01ac00b871d06ee00cc248853f094210ac8ba843b0d421ac400a8c41186a2fec629852322f900565328015074a52240568a81034601d62818a5a802b15fc0a180750a0600540c7807780062c6203ac4ab17da2d1c612914d249210b2019c00500d6005c38e83770aca14840198c41164a30d45fd8c53025a1b149b2834521b500ce5328a8126c2296c2908a3d002b140c8f580150ffa109c3f38fb5167d00c659a8c8300062e32002c00d00d6005c38e8377000a006e945853f2336006c16283c4803703ec8cd9109078a1b2407d86670c9602d408f400981f64d4a002c00d00d6005c38e8377001214fc250842b22ea10ec35086b1000a00c41bd80a3006630cc4858bb1185e0d2491790c11ffa42d44e1885903b6006c3fb82f080670dec051803300e900c661d8c2b177e2fd2002c3ad000a00cc1df807700624a942658b5080ef0efc91592a516b6043c5854005800a00ce1d2948903823232018d2a51789001622a8213000a140c858842707410026006806b002e1c741bb85650a4200c45218077074a0b14a44803303821c3c28783fd001218dc31a811e80ef01dc051cb0124522c7203bc075186610545b84075a5ba324a018c01700d61c742b2800d0c960ddc03a83c500d6005c1bb871d001a1594018864b0dd6328c35080770c6e37541d484e103820e7c0c689fb050a0c0a03bc5210d42028c30f863503d20e2c03b8391133507a62f387f90de101de03b81c1907a504c17f407780ee1a040f481c11b22140c4cf41e9831a367c407830280ef447c03b8d9f073d028e33f84e10c66533409f839f0326063405182c88063192c0188075874a0b14a4480330e1e02b428783fd00ea058631b84f480eb00cc387850f00ea047e16283a504e212e401a80770d021d644078537031a19a203bc63324f2533417e40758e1e143c1fe8635001300246894033874a264c97792f1031a1d6467e8792806311540188005078a4282002cb33000a2e2a018c3b1076a2bda006c06b002e1c741bb8031001a4a2c29f937f006631045928c35158e312c37386c526ca01da019d37f23364a2c29086c90c9600cc1d68a8114b601d4586919d167501d60968fb50fca1fb48b28789229a060c5584033966a2f446418c6718ea1b148b5400d8e3a0ddc1af80750a7e00cc0068abb06f6420a006c143001901d638e83770aca148401986e700ea2c9461a8ac718a6)) (q (ReplayFast.packedGroup 6 0x24b42e3892e845f016402b8053045e3a1c2d18eae849f016402b805300aa2c5c127848b0906391a127c05900a601547aa84891c89089e37d800111ed06d60da8281049e089c13e8553050909f64999169143d089e0da824f00b2014c02a8523062a09f41134281849e0164029805512ce14a418a891b09560a0413e89308503014c02c80550a520c5423882850ac2257c1a386fd03561fea13ec52908e20164029805522aa12bc43291650a3e153c0df8561064506d649c8911049e24f4029805900aa03940da856109ee0a544928503126906d6029805900aa039418a8347036a45dc4328729245e23c2127c90511fa242448186b311ee0394947423580ae014c2d18e89090a40ba118c05900a642cc7608485217508be02c80532156122c75c42278002248a100c05900ae078632490ae8343191c1cb40b9863a504c92a80b90791065e2f38c36832b14d449d418b9fc63e540d890a282e30b346bd81b703563e1a0a6c349068613f2006c5530019051e4c788cc828b263c577410b872209f4429895481ff3f4c7c481b1210503de7f18dcd1f29010625586bf056e010206dcf4703563f5a05cc6cb0a5d023614e84e9256901a63178e0a808b042c953400f808a003c75380550326344a022c00f033e3a9a007c00f1cf206740078e79033237d40228e9d00b23ad402b8e8b00aa393c03780271c6e023474080690172301c76285a310924104465839b12a502e60148073083238dc02a8e4f05a600443a887d700ae3a2c0468e81008a3a741758145001e39e41c580591d6a01c402d85771c0e163476282350b46111c4a285d700ca193c992406980aa393c02b8e8b1bea0234740800f1cf2016475a806d004e01c4756844107de01a416980fb002202e43a8826d04ee1ecc10780650aee103c159847512c64c343938eba80d3015472780571d160234740806923e902e602c8eb51d5a110402a8e4f028a37d402280110e961d443aa87b70e861ecc3ec83110abe3afc26984bd1692142c203858102e1023613c848c80d33ab402a8e4f028a03dc0078e7900b23ad42bb8069097a155475f4069900e0472007c0591d6a015c745802700e2075c04680b91d0208348fa826d0aee036c6fa8df91e6238dc1788ead07de03fc11a80691d8a11d475d800f044d03fe02c8eb51d5a110413680551c9e051c02d8851278611d425e82271d75036e04680b91d0201c4013820d05060f7c03240b9811a0154727814700b23ad402b8e8b00de01c401e822f01723ab407f8f311c6e123406d826d0ea21d4c2ca8eba81ff015c745808d00aa393c6fa8279091a053205cc0571d1608bc01e80551c9e051c02c8eb500b6110405c8df51bf209e4398848d0e7e38dca2c818d1cc902e605c8e37011a3cc205cc0571d160154727806f00da01c403980b8811b015c74580551c9e01bc036807100e6023471b80ff1bf20364032818b1d0202e6246826d0171062e0118cc081ff0b4c02a8e4f011a38dc00887510f661d0c3a6803b028e0e2c0228e9d00b23ad402b8e8b00de01b4014807100e6016c6618ec501fe3a04175818b0e624e3475683ef032a15dc7038171081e0bb475d80b908ea37d20cac0571d1608c4032802700e2083c99c826d1bea40f4188418b80b23ad40148441064903fe16980551c9e023471b80110ea21da401d814700b23ad402b8e8b00de01c402d822f03c20f1c1008595231637d42bb8ebb08821ebc756408d85a601547278147008a3a7402c8eb500ae3a2c014807305e63a0407f808d1bea09e40c58778811b01540eb808c81ff075c02a8df9011b0624689404580ae015472782bd049e065c04680451c6d02360ca8df50072016475a802900e6068473c808d01fe062e22084171d5903fe127805700aa3a2c7278149063203fc1ee8e6503163a9a0d0cdf5049e015c02a82bd1d1608cc727814900b6060473281c301fe3b0c09787570a9a152475d8ebf089e4f220cac19503420c9c73c4197804e01c416981971d020834140828905063a9c1ed8064850301c41698027032e3a04106824f00ae015415e8e8b0466393c0a480591d6a016c6fa8039068a38dc66d82dd0eb63a9c140806501aa251420684411d8a301c756434585a63cc2193c3dd1d4d065e02a82df05b638dc75381970316344a192d38d1d59093e02a8e4f00b23ad42698ebf098e24020a6cf311c6d011662b8cda801f11941168445001e08c41178e9d00ca3a0407880451c9e134c0a684bd1c2a3ab20a6c46501e2011472780f72349003e2228e79029a023401c805b04661cc43b2800f097a3ab470a8e8105be51f42bb93f0801f016c0468e79029a00e439887a90e7e462c3a887e90e6e34ac740800f05a6093c055826d0b6a0854756857702e10c66119830d0b310bb625e82278aa23afa06dc2e10021027623b8ce4812b32642b64065813a3cdc0328fc30ab2150c2aa8187033a06640cf905720ba416c7c18e1b1dce4124709808f02a233dc06d87510eaa1d0c3ec9377297a1efc827946529824144a5c8095242a1fca06dc99110660b8481c94652015030e18e8ce4813b02740618f830a8633c2061d4251d2a150c0e6905c813b01947e1409588ea3854827406580ca075c6af92471a910196032905d036206f47c1904d0216019c19240658632025427584f100ca3e0c02a81d71b0e) (q (ReplayFast.packedGroup 6 0x49aa0fec1e317e218a40fe84bd060907f61148bee83ef451c438880d22f2418c255923308de032422780d703ee4ddc3a387c1047507de0f19147101a1ed442c90e30f35078e2bb8ab311aa2344564846f081612ac0f18871228e48cc06480d7101a2054280844f22f21f848318c7d050a023c4c887510f7a1d0c8c580ab045a09b40fb821503fa08ee872849c83fb09b4116864f053601ac992900927e2401a0f1cab3157e2b240f187ff21c9078e564862b081611bc8e887c7264611e498d823b01ae11440fe809110ee4e3c0f141fd9592102c31587c7263611bc23c80d723a24c8c0fe88d111aa159c4758651090e12748d687d315de1cfc14287db0fba45e442c94a70de209e49bb42858956102c63e8151097d07f6564914d0e56217494a8aee83c7078c43b81fc80df13fc36984a7116a01ba141c3cd225101062968040850313e43548b8e84fb150c29e801482e705cc50641eda292445a0b9ca0902e6282c50b81ed12da0a0437a41ed84fa05cc5058a150506283c19c81ed14090a0e0b98a0b252a0a0642991790e12281a13eca09142a27641a78173141652fc423872904fa284c9d38a1684fb28540b98a0b13b228341a794bf108e21148b2827d00022864325828116ae4a2c290914d14090a063f18a1502e6282c281827d0002283425786e7143227642b48aaf13da1b343898a070a42092213ec173141628544ec834f051e28220b9ca17142a05cc3598a0714124a0c50641739412286429c8a07000209f4509928b16ae11fc50a86b504fa284c311885b103e20240b9895b141909f650283771432281c8b48a0c84af193c14f81d4849f48c425f4245863623d211ac68b09f908c697a851b08de2872009c0130fe108be036821c80af0b2c292833b03ce015a113c47309e508261ac820911e9087636985728433193c4b981d480431924250802082ff1d640bf918684030e6c8b391ed0df107fe15c83b3071a1a3c10e41d5855a01920dacdc31f820354706400f8ab6154c035400d801e00320d9c00f03fd01ae007806a802b003c00a4005801e00120bfc00f0489055e00786968293003c153412f801e33fa084c00f11110396007889a815f003c26b4089801e0d2a039c00f0e4501c600788c480df003c45f406d801e22e202cc00f06f9015e00788a8806f003c01b4055801e0222024c6410431009e0db8e6c804b11cc2b1400f804a003c01385590091014e8608b692169012602980550a8900a63598404804b0094013c53f001d00960c3800f00a60154011c5571919003e15f800f036a008c0248056804701c45d380730bd6012403680250046009c01488e311fe23f40bf82b102ea29d2024c8b700b201245d388af00de01c403985eb11760d9490b40599116012636683c3045d003e44c8049036a01640298055001e02bc0e592fb1eb102be84f8485213501260da804900a601642908be5015e0ddc0728908815f01640298be511ee240c037802900e623e428985030aca23b420b90b9033a3142024c0491185015e029800f00de01b402c805500e201cc4d08d19090a3d640df8f96809301244638377036a01c40398ba71ae61bac3718053001e016402b80230052015423980af11f2287c492892b08da18bc917885b10a643ec8bc82570a3616b40df8dc8815f224491488a6809306d41d6823122ee21a443387f7015e042445d86b3036a014c007805900ae01540388073025e05242e085e90db6080432481d502ae1214227902d1a2208cc437804882af016402b8055215a3d7481884d30725052602c80570b7622ba024c053001e016402b804900aa03442428f59205a34440a49184825f207c0da8053001e01c4039859b0bd222ac2e28823090a42fa084c3ad22ee21b439688650e52219c3fb864700a6003c037805900e208d4084812f12a208041b2412f80a6003c1d6805900ae015403880730b3617a43408dc9052e3a42084c053001e0eb402c805700aa1acc0848e050b821a042dd829707d204bc0d98dc8825f4a5449f410980b2015c4a486dd0e7617042dd8952815f0eb48bb8869103e06d4057895f021206d49bf895300ae01541a08349069e237446782c30e922e3c1278997126102be0da937f075a45dc4328729015e2544084834106921bd41a788db10f2278c46541098c8e014c007806f00da016470282350b821a048c68339026502be45d83ad22ee219439488670fee21a440f81b5044e02bc3238e050b82093a057c1b524760eb414c86bb26fe15dc029800f00aa093c2e088df26861b6c3218485084a055c7ae926b061a02bc80c8109214a04bc3d6922f081d04be3ab876d276204ba057d47d0ec602ba127c06d00e20aac3404227875a45dc43387f7036a014c007806f00b201c411385c106720d9c11a834f110d08d683e848520f1089e0da86bb00a6003c02a86dd11be4d0c36d8643068212142808f5d061a015c02a889f044e2e3c4454231875a240c97988650e52241491788ec845f0b2c8f9422780b2015435084fa836b15040da86fb174e089c0008914844f014c02c81b5044e01bc03680710e3a01cc671824f045e08c411a8eb10366156c1a3422f80de01b403881b50e3a01cc6718227049e07340da82270a62014c02c81b5044e01bc03680710e3a01cc671822f09063acc127827d050a15840db80b284fb) (ReplayFast.packedGroup 6 0x3d60d7934f211100fe7799093007e3f2405480f4823309b412b40a9a0d208e405440f5a1263bcc01f8fc920d200ec7ec815523161ccc3c587510f5610a4844832905fe046407a91ef083a38542bb9099011e176a07ac11b06ae03d4183814082330d3c2818005159d00fe7ec803b20d20f8482481550232462c8d78751007d04668348233047240a480981e729261842064cfd901a6131c27184ef212642340aa8051088a0324779803b023241a408e83e1209205140f785090fe20d34a274145a0d23bcc01d805121263f647e4806b0a7e193c0d49091246e3a9c242936d10ae02a60549012823b3f649be8ea7032206b47c741199fb204740a28f8f08ee42240dc8118828b04747ec937d290504767ec80c9035211dc923908903723a9a069c0d3019a388408cd37d1d4d03260ac810309d636cc09c80ab843a44da048c44f01224de484840a9a0d236cc119823d048240a4824846121310246222844b211a0fcc845408f8c9e01aa034c1ed0de9007e31e93ce80330e6c93592570df1004e0a381448017006450e801316fa023c00582cb0c2a31848db82c88017006450e801316fa023c00581e3164e0adc630862b08de24841cd834321b2225c42d885910a6217c3e3878122f21cb41719123023a07cc0fc847d08f2114406b801f18b6195451183ea803f02a4131863723a5006604781e30956006423780ab04c60e9c03485d508161ffc04887c727ca007c31b8ca680d3023c05580190956078c03482cb249e05bc8318091185101a60f180190956102c005808f0156032425f84c3074e098c315846f0dce01a42e686d505ae04648e893e5264618dc16c876f194d01a661481e30032002c04780ab019221cc136896100d104662b3885b0ec21be415b8b4a81930e9c131840b0c5611bc25585c10ace1b9c3ef87db0fba47443e393e522f22164991931b0c0e18dc83181f3015205bc09e924f059e0ad435082cb0ebe44b42dc80c90b861b0c5a240c9a45e3282055c01903c6023c0098b9d0016239c13688e900d1024620587ff0ffa1cac8e887dd10ba4c8c26182e10df1006600580190af22fc401ed2270ee5006600581e300321f7442c803d067a2fc201ec62917e100665f886290032160c3da8859067900665f886290956130c25f856705c20b64378885910721b545f740138016078c009857b0032214c01e93d717e100f600c88530fb61f0c00580130afa078c0fc857b007a0ae4047826d08de07dc63084ab263631f414284bf08f2035c170845312ca1cc439f9377015602447dd40198016004c2be81e303ea15ec01e808f04da45e400c846f0192248408c8c61072a07dc2c291db10b605dc0bc84b103c90466064892103c6002c0478013003243c42be81f50af600f415c826d0ace1b9c0a781190ebe12c4259851518c211bc15c839503ee0dd442d825d03cb1f1c392847908fa1d0406b80aa8233248423791790d0e31840fb851d10b605dc0bc87c708f211f422880d702324dda0a7c0c91242078c005808f0026006423791790afa07d42bd803d057209b42b386e7095e31843af81f709aa147442d856b02ee05e43e3872508f211f43a080d726ed04663a087a70e4a15ac24185a1085d03260f1800b0026323c00ccbbd0af60322009c1e3023217d400980c91779004e0f291790232096c12e86030bea078c15c808f04da002c0098921123a31841ca81f710b621648e887810b060ba41718403029e006408ec0fd01f2147200cc01928b9004e2b386e70956102c8c99323109e2d9c3af824f102a133c36a87c90fc211e414280d700263b3208cc1e3023212ac50e811d10a607ea08ec11909562874315846f123a248425984b103c60ae400585670dce43c44138c61072a21ec378837510b205e43c093e105d209040a7811d0e961db439087390b3e0c2c110411983c60ae42b386e703ca04643af41e583c6203442981e5264607ee63081f7872a1be20f2cbf1072a1bda08cc1e3023245e4358800b0ace1b9c237862b104e16740f28a1b18c1079631586e70ace11bc413863b03c645e415c800b0b820e5437c851d0f9a216c42c817702f247443c093230b060ba4171892118aa100c0a7811d0b721d2c10b81e50e4104665de8bf10c520d72047ca2d149e002c0f1811910fa22044ea8069881618ac237839b0de201a442d885923a21f1c3ee932308fa16bc14281f9011e114406b91c28233078c2d98a848017002c51640c986ba2fc2005c1fb0602149c37381e303ee07ec2558871060248cc23780c901ae451c406917920c620543f08c7d050a023c40b872d0a0217fc327811900d608549bb873d0e7e286c0e4800b0d120b640fe400b83ae113c31085670ebe1b5c1f486530542209c398800b04bd08560fd81e303ee189c08c41fd85aa419208cc6e7095621c4919846f0192035c2279147101a45e483188150fc231f4142840b0232023c24985ff0ace14343f787f10f6e1cfc05582150ebe0aec0fe842f07e2241c39041fda28e203431081fc842b451c28687f5101a188440986c703fb18f4195826f252107ee0fb8c610c4211fc42d8809206a2ff20fbc1e303ee28743158c6103f60e6c378885b23a2518c0f9839b0de2214c62d89bf0c6e0bbc13183a7052606441b041f783ee078c5f8862903fa0e6c5f786f1069e216486c87f70d12))))) (q (q (q (ReplayFast.packedGroup 6 0xf3c7e7408398263fbc0688e7480fb137c10e4079836e37ea02bce9b1c6a0b7c73f404d80ae013423382c500221d641c38681031a0bfc4bd858901ee491c079404d809a0b1409d80fb00ae06341c393e71b7e0ddc04494c880af0044086404d858a0c0c02680e903510136162830305fe04ec00880fb009a264c8948633055601e4040937f06ca090c04494a50219013616282ff08ee48dc07a8c8c80230b140848083002203c403e8387031a0bfc25080ea8023020c2ab805702120b14008918722520e1c0c68ce5269e0b4c0a5800700ca06441ef87451ff23b847928e0f047e114c02680d519ad00462ab808319ca021c02b8465243a02bc179801081d703dc00a401199ca0b14169800700ca0f7c1e88ee11cf23f8c9a78f2500221d443a180ef1c1e03ac0c880f7299103be0678cd2815f155c0418ce508ca0b1418184a3015d020e2ab82c5094204bc09d8083070e461c0bf8ec6810f1c74042808702121b3400a4087810a1b3416285ed030204941c382cf00fa0e0ca00860d02fe461c0438ec7025d021607a842a80af0ddc07782c5010a0e1c02b86ed043a04fc0388203027904fe376821d058a0e1c894824503e204f60be806c81df0a0c042c0fb01120f340424087810e119422e900322560bf2042d2bf04d2099c036861b00ae0b140bd803707fe0214077808300a9021607d808902120052041c181109a093417f407d858a03c409d93e680af03ec02b8089021204fc0b3801480af020c03e8085058a03ec3769129070e050409e83cd01ee1b4c122879300ae090c0c4856325da43cc88d413d858a021403e8141027a0a0a0a0c2c5070e44a423b81590f25020e03e808502120b1432f86710cd604fc0b180f706060a0c0ae808304c6099c7049003258644cc2a584f6827f04943c94109858a042417f816b06060934038410982ca01c41628165021204fc2ae918704aa3b1a09fc16508c604fc1bb8512827f0b141c39129030201fc0b2810908c60f3407b855d19c904f607b8b8e8213042409dc25111e504a6078940881ef0d641ad805481bb037407b40b5830a0e22028c19d00a1025e1eb852b0ee9014605a826325da0144350838702521c7c0c38ce480a304a405a813d04c64bb441b93ef027e025c0a0912f03a6178c38f813b00a10506a00818d027d025e13192ed106e4fbc09e86ed0b8205040e985b7225e079c07d94010a1e05b41fd8096828304fc13192ed27de05140a0818d2801051605a826325da4fbc09c85a4827f098c97693ef027a20dc0948793225e074c2f180b5027e1c7c09d8006827f04f49f7883704c64bb40948793225e074c05a85a5028204e61cd871f000d04a613193ef027a07ac1c3818727de098c97680b5129a04f40f58381070e11dc38f81290dda01ac89f820505ea05f4036818e82530c7c2c492ad002902d613192ed106e4fbc5a1812902721a8436587070d920e1c34f80b5027e2534956413fa84a06043c985e3027e1694003839b028308d475b413f8276425475281cd1e9104ee6d08064816b098c09c883702522d0c35083870d961a7c383813b29d202d209dc139106e04a43838ce4827320dc07c8712825346ec950411d8c6e0a4a08dc14926e5043607a856481f31c7400740f58a42150429e827d0a7e150c03580f901ea0ddc0868a65145629bc52d8a4d233a2a02086c64b0e2a18d49bf86790cfe1704764810d023613f46418bed0f2a2e6208dd2010236319c6078b8d18f62b5415c81da8237046c51e84ab23d61ffc3fe881f139220c456782b9170d046e5f18ae50f2a2d5a086c6350d9a1bac28b8f2f07ee0ff49de85ad095a09aca4d40f581f203d454240f981ea15042a1853d00d6043407c8521149e4a945d7895b050e47ac2628bdd0e562174379939507362d7c1058ab2821b0ddc00240f981ea150c29e806b0a8200141bb8a6681eb148407a80f90216219439486f30dde48bc9ca839b023e2d4a085d11722c103e653280f581ea03e2082ca1d175a116c5f640f981f21acc54040f99456457452640f58a42035e1dc8bf7196e1cac50e91db0c5e1a1c96f40d38756263400340c98da60a0205ec52b021502ae6738a56815304a4082400d8ab6003204dc62301350276374819a812f05f401b409185ba3bda02ec139027e12dc086856e800f01740c3805d000e491c2cb405d800e3d2c7c7805d03563f62028c051030201767c780071e9606fc02e40519fb2001c7a5818d03563e3a003c0511fb2001c84b8ff1037a06c48448f8f223e027202ed2cd1d4d01460cc8ef30aaa424c2ac9091089e001c84b805d098e061c7c780f9234a3f240ce94c11c42423406b848300a21d043ea937702321272028c007212e156484885552126113ca60908d090601440a8803b02b61e9c3a7873529862644054841705a6510a02ec15b0276025c7c78007212e00aca6c8f3880b74e24055883c800f150c003403fa6fa06a2003c0c91fb2046c07a908d01923f64069906902a602f4849809100b649c4730937d2712422c7e490911c4200fc02e800680b703d484680bd212602447ec80c901a6016c9c4803e817b03d48468459019202f4a4340f59fb20474a4a8f8f01ea41a40d694871d4e00ac8c783e100c903d608e94951f1e3f6406480f4823b03249c49093088a3f6402880c901a600fc08dcb091f1e) (ReplayFast.packedGroup 6 0x27c2056c0f90e2202041d38051033a039a054c05d0029014e07c8053138e14e402e8081012f0b441d3914301723232029c10714f9007e36586cd01f2007c00a810700a6001453e4053816a1b3436580f90e1e007c00a92b50d920134002835f13a205c441692371dc648d403f80ac803f02dc05a86cd0d964cc438780f9003e1b2406e84a10abe10ec0298097074a004204bc35f012e02a206ec18703be02dc07c86a1249e03743ac82af067d02de0c380b50d9a1b2c998870f0e1a03e400f86a10dd602dc09689f70a4e3e7c0df8ec30b16183406ec19f070d02de7b18527249e051205ac6cd0d42039407c86cb016a09fc06e40b5816e03e435080e30a9a03b498882ad0556094c19f80b50701038e0718dc6816f1b3436580f901e6011c99886a101ca040c0239331029a02da081c089128103ce35080e50d9a1b2c1af941301e6022497740f381f22212071c185256502de8378e9d03963d0a055c0dd26622502026c3a5009902869888080803f1bac36586c901c603e405b870f12ea1c3400f863702c202848638a5b14622f9405583a7073600444ef401f8d961b2436680e3016e1c3c4ba8a5b13ea295452c8a570692041c311801f0ece01ac14b884700a21ca41c586f0816f038c36686cb01e625d407c86cd0d96264c1af80b720dd03ce1da89f481cb4a4c923838881c71b3436580e3016e0e9407c80e50d96296a071c26d0d96003c52d86cb14b21b3436589f50d621bd442c87f70dba170442f872d073a192c36486cb076a0f8c52a82970e7603e433d863514a502ae35083a701c64a82007c00f0155038e383800681b72d4c5ae80db029e2d7a06dcb5d01c62d643118b4d01b62d4a071c0f916b6038c50f864b010a1a443668af10c0a2f6c09680f30e1e270c2988b4c81e71bac38c906f04b23d42072c39d000d038e071837716b1038e5a98b5d0c462d3406dc4971439020690981d4804f073401340798242036c7c6405b97b2016c0d8807880b737fc0d58e02807f006c0708c7101e604f401f81650352044489b92bf2712016c25a86a9226e003c0ac8103224e084407280810cda199431a80d7083603140b382f302b605ac4bc40818206003c89b938900b612d4072821109da1aa42a98159224e0314040807f01c64a3406b816706420bcc0ad859312f207842f4816b87be29c20b3c0e300fe0cdc47a81e7044a17bc10740e5a23e0392088c18b022206f40e48f7482cb4df4070403f81c200fc00d413d81c2006c09e803f907a00fa09ed4ab218a192c00740f381e604f40de81c91ed504f67ea81b11f1503ce8438f8d035e3f5a05cd37d223e20da02ec0b901f214e44f7805c817303e41e28199259a271c1bb86eb033e001c0ce80e7106e04f40a280f301a6484c2e892a5189203ec73381c7038602e472740e7855a03b400e40639032491c00d400389fa039c0b280031516018c547853109fa039c0b2800300c62a3c54f8a9324522a220b2c063153a05942988a9882cb13f45438063153a04b407384db0fca2a8c0738835153d018e27e806302ce0592073c4fd00c6059407381678d9603e429c879681cf2b1c27e8a8d1536086c560406389fa039c0318a8c81cf13f40738aa30d66059a073c4fd0d66039c0b3cfb7153d05965528a9500062b220b1c0f9000d05360a689fe82bb0ae4204415b82b6057470b82731c21057613c82772009056e807903b04ea387a0abc17d249d02ae15680aa82ab0e3c8c8414382860a4208dc64900aa178408d405981f6264c02c940082a7193c007406f859601ba0a8d01b05be3bfa00fc6b5003d051615685f700c904c600080f916f9007e2e3801e8217469c38040d781ae150403240d7827a042c09880d70aa6019206bc06501ae4ea41609059028a05445f68c6f0d7a45720a8c6b30a064a2450f4145943a30d4237882521fd035e0a28a1d01ae48bc42990cb228a048c8eb911681af4fcc8eb80d6828b05149f9814f8a5a035a0a2c145143e0db409141459f7e45145944131821604f452180650aa634f40988a510a661af482c850302a22f3a098c2c118ce410c641410b898e04f4032855b0aae154c00a86d3029e360482a8d8f20b2113c085813116362ca49d4862f254a506425384b3043a13e48d291371dc904c606b8fc102aa0ee48258a3d028a4aa4196831d10ca408481b9165009e08cc2ea89191d9d042e0a7855b0aa6005469e8d8114ca042c4328729245e1bcc377929517920cbc797813082a30ee4970414f82964ccc69e414b8a5614b458d4147832a303c2968c28824b150c092405d81f245fc30986cb0aaa07740cf8187070e055c34c805c828b0a2c9238d068283000c521413d81f2019209dc20705f21a649e6412f8752001a092c53d00d50076975801c8227156c2a98014808b0114a3f8014815702ac0324109a552302a07bc5c10b9a0ce44fc40f39c020e441ce899880130b1c79d820505fa091c00440ef82ea0e4429381a310a61bc42fa80ee81e3044c28b40ef8be6212a075c34f15a902261d28181011102a60548f3f1e82133479e40cf819e39647c381bb1ed1033e0678e6903623a6a067c1ad038e3f3a057c0011439022616285ec810702240758082811303ac73a80cf1f8202240758e75019e3f040578db7094903ae9be80af9c1a0c3c88f81b4811319dc7fe40879fbe)) (q (ReplayFast.packedGroup 6 0x66c03093ff00d60eb40b7812b086221948b2813b17a214b4118413b801e066c03083a714ca098c296806b02de4ffc1d6812b086221948b291708257320c5f681c518b901860308b4703361afc5f68c830c7e14b48b18c5c80c3066c0a68189029a068c0cd8195025601845868041143904ae2e685c105a22cd463a82b7078218e42188a430316219c94b81570f0e319c18986cf042e16f409d843280c3174c2e686b30c7e09b4296936322c6219c3c087870fee1b7c59282b707820f9c18980610306142409587f5234a1dac4ac82e6831306242ef83c11669068e0cd814d0d660ee42ef85c717c631ec8ae8c528337003c542419583362ac40ca84fc83370e9c0cbc153013506560078aef0d6618fc56a852d22c62b1a0c5c6990d420b2c2c841898c7e14b4702418585964c441d692f3147506062088dfc80fb03ec03e808c82ff05fc29a930e82ff28fc2958a6682f73a6c16e8e348237007c0078164804304f4010811a8233009c0de81d11c7500a615c803d076600a2079c153023101ae0a9806a801f193c007406b8c9e03ca012c02500d50136026806a812f025c03540a1814201aa040c64f0101046e08d806a8287050c03541458c9e0512092c64f02490046008806a823b047403541398c9e04e2042c08500d505e619f806a8043008403541778da201aa0b6d2ed00d505ae305806a82d315d40354149829201aa0b3d04500d501ce039806a80e301c40354165a30201aa0b1c5dd00d50586339806a82b719bc03541598cda01aa0a0c66300d504fe330806a827b18dc035412f8c6a01aa096c67700d5048e340806a824303e4091411f81f23a0a08bc0f911a5009e0e7802681530e8c054411581f24ea2087c6fb002d042607c89c680cf019c72b40ab8dd205a2035ca4900d602ac08a8a7d10aa2194394810e80d702ac035811514fa36ec63140ab81f229f404d80f900d602ac53e406b821201ac08acc8114fa00f461186f2821329f401e8dbb26d60422087c0b914f901ae07c8a7b0a720174035801d0dd6003c1e280f7069e279403e8103991a491c5ea40f781ee491c646831d1fa6420c0dd8e9c81ef2f5418e80fe81e70d8404040e781e6039c75181b9210d03ce7ea8e6b03a23f5a002c005058103be359811481db1a0c0cb40e7837a3a7a072cae9105a0b7466740e3807a04ba06ec03d003a03d40a390a280cf019c06f80dd00ce447c06f8223259a0cb41ea40dd86420c5a033d2cd009e3ebc88f80c7204200ac1ec804f01be40ac03383e1204902e601e86f280bb017400e40b7876205ca05acca9074e274c318803d190a309c5c48c5e815b003400340ab833e0012051c6f500a1026e01e800680db0f0c00e406599123894755405192ee014403289bf007a1bcc42991790baa26da032c52d077232dc01e87a5135d01460328051001e00f44be862300da2e244b8406d933202f44d7405186ee019401e80511362149c34189a480a301941bb8aad003a0eb4028806d133203bc4dc406d80ca00f423d406580ca03e43668085028901964b58065131203e4069809b138208044d4406592d601944ce81411395019601e83a502c500f601e8065073a25da032c03d073a053c0368065136d0286026808925710196036803d00ca0e7400f800f013610ac4d8852124522692036c52b029e00f4032839d00da026c4df92a51359026e1bb800e80db053c036803d073a48a44b7406d807a01941ce8053138900f604d80a3007a0e6c0368a91065e2adc32380a1236101b60328993075a0b140ab838b01460024105839b023e00f4055806d0a1e1b3c05a80ad179d02d6917885322de432c60492cf165d02b65d18bc9179614d43be9176815701944c983ad0736047c051803d0df6125400b92de814700f437d806507360e2c16583b902ae026c08f80a30152005c94c82a48153098c376821d027e081403640a38736026c4f040a19126219204dc14f007b01941c5809b16860d840b780a114ce082c37680a317ba2874314803c8147312441784a7095e087461b40a194ce0e6c5598c491591026e032839b0142299c04d800105ee50041058b29189a05bc0a592ae813701940508a670716028ca00820b02de0224026809b0dde21643fb806b0a022b440558a1101522cf458782fb164d02ae0878bee8153284407b86e081470e6c17b40a180a6019204bc2a9236901961c8817280c71ddc08b94be80bf0dbc43283950bfa46548704053801e014600f8084806300c4521404796f2125c5b5401d81f2007407a9174803b03e43e78125003a15540318438803b03e400e87cf024a01aca55818701550076966806a801f03e4029800f07860b2c9fe9327262203940c282ad110a2c24023400f824a017c0298107003e03e4389806b2662077c00783a700a2067400e400f823225ac00794770289014e029805f0c4603e490c89c70f9e14e402e80a9012e08641568145092e33ac032405f81f2017c90c87cf01522c542808a7b1472298452488210ba9017e00f80f90142017c1e182cb264e20ec10b8a57147229842d48a7280bf29845248b150142014c0518a3914ae29cc2ea85a9084e017c3fe40a181f203d4945405381f2014c1e182cb0141014e00f80f900a609f438b405380a6005453e80f9003e014c05687130a9a02a40eb8a3d14b628040968a2b0926) (q (ReplayFast.packedGroup 6 0x1ce0a8907e80df067c0c9811080d31acc02080270dea214c86583b9291a4bf455b4041804e01a40208ad500a60184359915d158d010603480530082002403789cd00c21acc8ae89bc80df01a41a780610d66014c1cc83b900de131c53288bd118214b4a46915d0216433443380d903b21fdc4fe81e921a901be0348061069e296c1478a4c80d3014c6418061077214b4042886522ca453462e404182e6009c4f4806107660e3415c80410d6602c40458685069e4be430081ff0efe1e7c42282e507c627f407e80d9046e114c5118c6b126d01061c6806118d6320a013c02700822992031c06108be1e443598c5c8083009c030852d0082018c4329165229a014a031c28d00c1010601380610a5a317488b886522ca03ec0898053043e476c5bd8031074a01ba013c117029e298c0898013015a009c161806300e6290c02983530081018e0568051266601a2020c013007a1bcc35988590fba0b0c3fb806310b61f1c8e8813d14a20ee452e804124fa17ec9124027875201f4013838b074a036c91e885301ba04c203ec0db074a0e2c03e80e398d636ec5bc407d8752014406d86b300fa1bd206ed0f102a9036e1d48051074a0e2c91e8853219602b4060c0c125522d92060c1a1146502fe00994b708863702042c06125e645dc612407d90a6432ca46400b810a002c03e4031a6ca12ac61a400f801e00c2013c00f004d0076007801c817b003c1384005801e001205cc00f01d902d600780b4815b003c53340a1801e0282055c00f0295002e007800a8153003c17b402f801e00ba052c00f07a5027e00782c0802f003c00b409d801e307204bc00f16dd025600783cc811f003c1e4408d801e0f2a044c00f150502160078c108103003c55f407d801e305a03bc00f159101d60078a4e80db0b4c0694033833e00ca035c00900a1019637c913d23b5017600889ab01c100c6077805d0dbe2114865803080bb004c0a6834901f62cd4596911115ba27e43fe812f06e5011e1d5898d008e06a2021d0a91c4e11d485e401380ba00f400983b90e0614b401e83b90e0600f41dc821300850176035805d171a004c0328ad514861a14641406b80a6004c31f926510ca1e3c02e8065077207145bd92bd158d0176004805c80cb004c1dc805d0752054c00380090df60f2c06e405d80d60172021c5351819004e00780610026010c1d481968087004c0308051053e014c0368061007a188c533846f06aa1bc45be885f0bce010c396806480db0e940cb4013801e2a14036801316fa2dbc311849714cd004e4f583b1150a188c0368013057249bc0ba8a6680db00240cd806b81e60142032c1c9260101860078a8480a7003c516806100ca014c02880691451019600480db00a600f46358a2080c314b429a8ba280bb054c0404053820a2f42024d24726fa2634024805326d209c40d4860d0c2603d427080c1226e035c9a583db02e1014ea1294d9013e09c2026c01504fa450c0b8404980a62632023d38900c9010630c826504c208ba018c2c1222d009e02889d4803b0f3491b8010801f009c0078173008e0074018804101f2012451e928b0a4219343648a4d25b21ff49628a5a8093007407c80410062011c024804d186a0704629404d803a00c402080f9008e01242958075020e03e409290c0809305d4083800f17f6306c6028049095615a42e386c10a0602747cd80f11579012603b8bfa80832994018c01d008e09ec08380f914a2051452186230d6e140c2548de115c6038c4f0401d808e1bac018817501f20074084805d0a72023c1d6864d0206140402080490c4649cc05e8c4f157101265268a7713d212ac0554031808e003c02480310dd603e400e805d0a72023c08180f7008203aa024ca33008e131c37580f9003a042402e85390c9a023c081804113c2297c45288a1072a0122023c00f1502188c05f80471715009e07c8027023601b413e402781ea03e402683c500390046013801080b3043c293812080ab38d40df8eca809b1b340b2404182be03ec03e808d066215c2013c119004e390c0dd8f1c803f0b748364011830232d2004c01f28020e9c1318011001e4a7c09e8089001201640264011803e098c1d39129079a007ca0081910dda007ca00817d01520e9c3d893170412098c0208061027a025c008816d009a01540b08143014a0fd42a9846880c3054c092818f011d010600f81872801007e0208061003e0212020c06b074e098c04a8041015a4ffc1d6803d029e1bcc42990cb25fa3032056c06b012a01041d380ac808313f46418c5d095602e40208b4681730b2c927816f0a5a24348778184812b0254515809500d602e43e882b520a629943598a4d0a5a179205cc09500d61acc1d3826305964ffc92783ad02de2994237852d0935025603586b3017248bc42990cb012a061497b930e812b18bc04a822b0201025631786b302023edc04a41018d6605fc96f40b9943a01ac3598fb7144102be4328729017101ae0358c8719522bbc1a78bf104c60e9c030813d028e040416593ff249e0eb40b7917110061cb4057811501ea03da057c1d7263247e2035c061074e01ac5418a67245e21643c080ad0596493c0b7882f0d1a02ba056c03d015902be1d3813d059600f40038843023e07cc1a782e280d70e9c01e80af000d01861d3800f032a04e400783a704c6) (ReplayFast.packedGroup 5 0xb4c89b80f5002e005400d8023037606b4012810d003a268a012c0410c5e48bc429917922e202b403d92de8047004c01082a300160b4c64d8023021a3fb40ac813f004a092c81f8b39006a00b411340258026012c7d58c8b158a2db2011c01300420eb4169812d003a3eac21b81c725ca0eaa00ec013049640fc59c8035005a009200dc01301760b4c89b80f5002a003406880cd0196020c0028135003638f412580711a29006e0098b6d1ac2056c0a08098802f004400b801302be14440a482d3001a04dc09384e70016137c27184c7002a15442a98179223e034c16592d309fe0cb400d81930322008c4d1858f0039008e04d85ce803b010c029401b80260034165800b02d605e402980bd034e029c68a801d0b1e010c00d8982803b004c005817903e200dc1f689a31a42006c05980bf1fd5006e0dd81b11cc9005e008815f001a0b4c98b94b3005603d46d18dbf231e0174010841308d6011a00ac2d30125004600b801b002a0b4c8c6934b03ba00440108132802303d40084005800a016408780ac8037006c00b800b003203d4011401b802e002c00d801901ea151200dc013002e002c091801901ea064c020803d15d1005e16980152696031200ac015248e004c0058015223e006406b805305a603d400d8ad902e20eb4010934500b600e406a801d0716069490e8123008248bc42990cb0026002c88f921d024601042a980f505a60314063807f005a083400b84c7005202ac05692fd146500a603980df0611005e0298017054a02e4056401d809201e200ac0150ab2156c00e40218012023200ec01303be0074006800b02f2008407a80330aaa06740c38199023a33a47c280c9002e26ec56b82dd00a9008600981df03ba003469980090042023419a401d8016005400cc0130ab2156c091401581ea00cc2a2818d01c90036009801505a605341af800b001a05e400e819f030e02541c28018803b004c169835f029a03d40058015001a048c00e804d019e00ac8c7401d80260b4c00680150016048c07a8045003900562ac8551002900665ed906e8017002c044800b1502004c00c86bb00161704014800907720144871885b10a647448658adb22c2307c60c8163182900a60058029171630341d9853500bd00a601e800b01c500660058019005201945b58b8b25062de2032c03d02b900a600483b900a2438c7de88530c8e432ca468c0c80332a04005c5c1001601844fe884521960ee403085cf25e5002e2e0800b13fa00a44238729014600240b9400b80260b4c0568065003201f40b1852b001501f635a852b013900662e0801900a5019605685c100a600f400c868700c9)))) (q (q (ReplayFast.packedGroup 4 0x16009819f030e1564005855b02f202f403640018022005400682d3002e44dc00d8001065a00148e78008800b002c01080f505a60074067801f0756001473b8e731cea1b6405a852d14c50016009801d003e069c07a80cf0546002c16980051d823af471a80571be6019c36c8453048200ec68f91ca800b00140d884c71c56398c72f8deb1caa00ec0278308803f03d406781a9004a03a472081b11ca60b6c72d401d81ea064c0c88025000a131c00e801f1cd20b74716401f8322064c00f8022803b38c474b801d1cd500960bd8ea28047064c74b8e2f05c239ec094803d0082043200fc01d07ba38c200ec00b00760b745f08ea11d4a37dc184400185a644dc07a801500020074070819301ce05ec0de8e3305ba3a6200ec0f500121bb49828c708013004c0b4810d02b204fc2704001802600541699137054603d4006800b00121a6c3698333000a019c64d8fdf01063fec7e78ff51dbe39d436c8453007605a48d783b900020432004c2d3226e03d40048193223e0382004c015001a0b4c01f8437049636d40049305016e39b200dc011002a0b4c89b80f50176006c070819301ce007404381d11db20b747e3401d837606e400f8ef4803703d4169802100361bb49b483ab1a8606ec6d6401b8026002c0068011065a059c01083ad00a6) (ReplayFast.packedGroup 3 0x129c5bd84ff0141002e009800b015a290c077810f07721c0443387e7001a319c641850300a6003c0bb8c7b0492303a006c00b015a03bc08783b9015e1c02005c00b00c203bc0298031013e5234432916523b5002e005860900a5002e2d88052800b00042968ab68003004c029800b000200140918041001348bc42990cb22f2002405692a914650026029846f0156053c8698074800b000400585570a7e006406b8011001a487421c831d000a064c067834f23f600bc53140058016003400880010032155c29f921d018610e2000c011002a0004009800b0ab2156c0cf8187033205e405e8005004202dc003809120dd)) (q (ReplayFast.packedGroup 2 0x14c317803d09fa1bcc429917921960014056807721ca0202002c3b9260e4aa4002400380020034007802709fa02a4001806900d5003e009800d007a001c00780a1029a0d7c07a819f032603fa007c08f01ea01ba006c0530b9e2994000801300c20ee4005808510ca4594020914d158e2fec07d8063043e) (q (ReplayFast.packedGroup 1 0x240008003029e001c37883a50752214c02890cb0181000e00180010016003402986d3015a00f437c8853216e18bc0d980a51712025a000c001001a) (ReplayFast.packedGroup 0 0x3401e80530c5e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30717 : (runProg 6 (evenMask 217) (s30717,get4 s30717 0) p30717).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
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
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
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
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4211 := (m.poolC true [22, 38] [2] 0 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4223 := (m.poolC true [22, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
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
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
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
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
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
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6057 := (m.poolC false [6, 27] [48] 0 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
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
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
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
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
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
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h23 h32 h58 h64 h78 h87 h96 h103 h106 h110 h112 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u46 := (R u110 Z2348 110)
  have u109 := (R u112 (R u110 (R u78 Z2378 78) 110) 112)
  have u102 := (R u112 (R u110 (R u78 Z2389 78) 110) 112)
  have u126 := (R u112 (R u110 (R u78 Z2390 78) 110) 112)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s30717 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3739,Z7495,(R u1 Z4 1)⟩,⟨Z888,(R (R (R Z5220 u23 23) u87 87) u126 126),Z888,Z888⟩,⟨Z1712,(R Z5720 u103 103),Z1712,Z1712⟩,⟨(R u53 Z2732 53),Z6764,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z170 68),Z4187,(R Z7726 u64 64),(R u68 Z170 68)⟩,⟨Z1113,(R (R (R (R Z5310 u23 23) u87 87) u124 124) u126 126),Z1113,Z1113⟩,⟨Z1978,(R Z5834 u109 109),Z1978,Z1978⟩,⟨Z2910,(R Z6958 u64 64),Z2910,Z2910⟩⟩,⟨⟨(R u1 Z404 1),(R Z4540 u103 103),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1338,(R (R Z5444 u102 102) u106 106),Z1338,Z1338⟩,⟨Z2242,Z6150,Z2242,Z2242⟩,⟨(R Z3234 u64 64),(R Z7171 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u78 Z679 78),(R (R (R Z5071 u23 23) u87 87) u126 126),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1495,Z5554,Z1495,Z1495⟩,⟨(R Z2582 u58 58),Z6484,(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3566,Z7340,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3791,Z7575,(R u65 Z23 65)⟩,⟨(R Z942 u23 23),(R (R (R (R Z5250 u23 23) u87 87) u102 102) u109 109),(R Z942 u23 23),(R Z942 u23 23)⟩,⟨Z1771,(R (R Z5748 u103 103) u126 126),Z1771,Z1771⟩,⟨(R u53 Z2754 53),(R Z6847 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z214 65),(R (R (R Z4221 u23 23) u87 87) u109 109),(R Z7790 u64 64),(R u65 Z214 65)⟩,⟨(R u32 Z1200 32),Z5334,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u112 Z2073 112),(R Z5868 u126 126),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u121 Z2938 121),Z6996,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z466 u14 14),(R Z4587 u106 106),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1375,(R Z5469 u106 106),Z1375,Z1375⟩,⟨Z2401,Z6246,Z2401,Z2401⟩,⟨Z3317,Z7199,Z3317,Z3317⟩⟩,⟨⟨(R u78 Z695 78),(R Z5113 u126 126),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R Z1525 u14 14),(R (R Z5654 u102 102) u103 103),(R Z1525 u14 14),(R Z1525 u14 14)⟩,⟨Z2621,Z6534,Z2621,Z2621⟩,⟨Z3615,(R Z7397 u64 64),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3854,Z7646,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z990 4),(R (R (R Z5268 u23 23) u87 87) u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1822 4),(R (R (R Z5766 u106 106) u109 109) u126 126),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2809 53),Z6907,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),(R (R (R Z4247 u23 23) u87 87) u126 126),(R Z7847 u64 64),(R (R Z328 u79 79) u87 87)⟩,⟨(R u57 Z1253 57),(R Z5373 u106 106),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5998,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u57 Z3013 57),Z7034,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R Z545 u79 79),Z4679,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1394,Z5502,Z1394,Z1394⟩,⟨(R u112 (R u110 Z2483 110) 112),Z6310,(R u112 (R u110 Z2483 110) 112),(R u112 (R u110 Z2483 110) 112)⟩,⟨Z3375,Z7245,Z3375,Z3375⟩⟩,⟨⟨(R u15 Z717 15),(R Z5157 u109 109),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u15 Z1572 15),(R Z5675 u102 102),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2666,Z6606,Z2666,Z2666⟩,⟨Z3651,Z7431,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3880,Z7688,(R u4 Z153 4)⟩,⟨(R u117 Z1056 117),(R (R (R Z5288 u23 23) u87 87) u109 109),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1860 68),(R (R Z5788 u106 106) u126 126),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2894,Z6929,Z2894,Z2894⟩⟩,⟨⟨(R u68 Z365 68),Z4368,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1305,Z5408,Z1305,Z1305⟩,⟨Z2220,Z6070,Z2220,Z2220⟩,⟨(R (R Z3078 u58 58) u64 64),(R Z7081 u64 64),(R (R Z3078 u58 58) u64 64),(R (R Z3078 u58 58) u64 64)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4727 u124 124),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R (R Z1443 u96 96) u124 124),(R (R Z5532 u103 103) u106 106),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨(R u112 Z2499 112),Z6394,(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨Z3483,Z7290,Z3483,Z3483⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5200 u23 23) u87 87) u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u32 Z1623 32),(R (R Z5699 u102 102) u124 124),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2699,(R Z6685 u64 64),Z2699,Z2699⟩,⟨Z3713,Z7459,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3756,Z7510,(R u1 Z9 1)⟩,⟨Z901,(R (R (R Z5225 u23 23) u87 87) u106 106),Z901,Z901⟩,⟨Z1726,(R (R Z5727 u103 103) u109 109),Z1726,Z1726⟩,⟨(R u117 Z2738 117),Z6782,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z174 68),(R (R Z4194 u23 23) u87 87),(R Z7740 u64 64),(R u68 Z174 68)⟩,⟨Z1119,(R Z5315 u102 102),Z1119,Z1119⟩,⟨Z1986,(R Z5854 u124 124),Z1986,Z1986⟩,⟨(R u57 Z2922 57),Z6968,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4552 u103 103),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1343,(R Z5450 u102 102),Z1343,Z1343⟩,⟨(R Z2264 u48 48),Z6174,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3246,Z7177,Z3246,Z3246⟩⟩,⟨⟨(R u78 Z683 78),(R Z5080 u109 109),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1499,(R Z5561 u109 109),Z1499,Z1499⟩,⟨Z2600,Z6493,Z2600,Z2600⟩,⟨Z3579,(R Z7352 u64 64),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3806,(R Z7596 u64 64),(R u65 Z27 65)⟩,⟨(R Z968 u87 87),(R (R (R (R Z5255 u23 23) u87 87) u102 102) u124 124),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨Z1787,(R (R Z5752 u103 103) u126 126),Z1787,Z1787⟩,⟨(R u53 Z2758 53),Z6884,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z228,(R (R Z4230 u23 23) u87 87),(R Z7816 u64 64),Z228⟩,⟨Z1224,(R (R Z5353 u102 102) u106 106),Z1224,Z1224⟩,⟨(R u57 Z2086 57),(R (R Z5872 u124 124) u126 126),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2944 121),Z7006,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z493,Z4600,Z493,Z493⟩,⟨Z1379,(R Z5473 u109 109),Z1379,Z1379⟩,⟨Z2415,Z6260,Z2415,Z2415⟩,⟨Z3331,Z7212,Z3331,Z3331⟩⟩,⟨⟨(R u78 Z699 78),(R (R Z5130 u102 102) u109 109),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u78 Z1543 78),(R (R Z5659 u102 102) u103 103),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2639,Z6550,Z2639,Z2639⟩,⟨Z3621,Z7405,Z3621,Z3621⟩⟩⟩,⟨⟨⟨Z88,Z3860,(R Z7651 u64 64),Z88⟩,⟨(R u68 Z1006 68),(R (R (R Z5273 u23 23) u87 87) u106 106),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1831 4),(R (R Z5776 u106 106) u124 124),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2833 117),Z6912,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z334,(R Z4275 u106 106),Z334,Z334⟩,⟨(R u121 Z1271 121),(R Z5381 u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2191,Z6022,Z2191,Z2191⟩,⟨(R u121 Z3036 121),Z7048,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4688 u126 126),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u32 Z1401 32),(R Z5507 u124 124),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u112 Z2487 112),Z6318,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3385,Z7255,Z3385,Z3385⟩⟩,⟨⟨(R u15 Z721 15),(R Z5168 u109 109),(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R (R Z1602 u79 79) u96 96),(R (R Z5681 u102 102) u109 109),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2674,(R Z6626 u64 64),Z2674,Z2674⟩,⟨Z3677,Z7436,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3884,(R Z7696 u64 64),(R u4 Z157 4)⟩,⟨(R u117 Z1069 117),(R (R Z5298 u23 23) u87 87),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1865,(R Z5795 u109 109),Z1865,Z1865⟩,⟨Z2898,Z6935,Z2898,Z2898⟩⟩,⟨⟨(R u68 Z372 68),Z4419,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1313 u58 58),(R Z5413 u126 126),(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨Z2225,Z6090,Z2225,Z2225⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7118,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z5057 u23 23) u87 87),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1447,(R Z5538 u103 103),Z1447,Z1447⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6418,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3493,Z7296,Z3493,Z3493⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5206 u23 23) u87 87) u126 126),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R u32 Z1631 32) u64 64),(R (R Z5703 u102 102) u126 126),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨(R Z2716 u124 124),(R Z6710 u64 64),(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3721,Z7471,Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3778,Z7528,(R u1 Z14 1)⟩,⟨Z914,(R (R Z5230 u23 23) u87 87),Z914,Z914⟩,⟨Z1736,(R (R Z5731 u103 103) u109 109),Z1736,Z1736⟩,⟨(R u117 Z2744 117),Z6797,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u1 Z181 1),(R (R (R Z4208 u23 23) u87 87) u102 102),(R Z7758 u64 64),(R u1 Z181 1)⟩,⟨Z1126,(R Z5319 u109 109),Z1126,Z1126⟩,⟨Z2030,Z5859,Z2030,Z2030⟩,⟨(R u121 Z2930 121),Z6973,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4560 u106 106) u109 109),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1358,(R Z5455 u103 103),Z1358,Z1358⟩,⟨(R u112 Z2273 112),Z6206,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3257,Z7185,Z3257,Z3257⟩⟩,⟨⟨(R u110 (R u78 Z687 78) 110),(R Z5090 u102 102),(R u110 (R u78 Z687 78) 110),(R u110 (R u78 Z687 78) 110)⟩,⟨(R u32 Z1504 32),(R Z5575 u126 126),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2607,Z6502,Z2607,Z2607⟩,⟨Z3593,Z7365,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3829,(R Z7622 u64 64),(R u65 Z31 65)⟩,⟨(R u4 Z976 4),(R (R (R Z5259 u23 23) u87 87) u103 103),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1799,(R Z5757 u106 106),Z1799,Z1799⟩,⟨(R u53 Z2762 53),Z6891,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R Z254 u14 14),(R (R Z4237 u23 23) u87 87),(R Z7826 u64 64),(R Z254 u14 14)⟩,⟨(R (R Z1233 u87 87) u96 96),(R (R Z5361 u102 102) u126 126),(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨(R u57 Z2100 57),Z5966,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2999,Z7019,Z2999,Z2999⟩⟩,⟨⟨Z522,(R Z4616 u126 126),Z522,Z522⟩,⟨Z1386,(R Z5484 u109 109),Z1386,Z1386⟩,⟨(R u15 Z2419 15),Z6282,(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨Z3351,Z7228,Z3351,Z3351⟩⟩,⟨⟨(R u15 Z709 15),(R Z5139 u103 103),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R u32 (R u15 Z1556 15) 32),(R (R Z5663 u102 102) u106 106),(R u32 (R u15 Z1556 15) 32),(R u32 (R u15 Z1556 15) 32)⟩,⟨Z2649,(R Z6566 u64 64),Z2649,Z2649⟩,⟨Z3635,Z7421,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3868,(R Z7672 u64 64),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1013 68),(R (R (R Z5277 u23 23) u87 87) u109 109),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1837 4),(R (R Z5780 u106 106) u124 124),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2865,Z6917,Z2865,Z2865⟩⟩,⟨⟨(R u4 Z341 4),Z4309,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u121 Z1280 121),(R Z5393 u109 109),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2196,Z6042,Z2196,Z2196⟩,⟨(R u121 Z3040 121),Z7068,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4700 u124 124),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1409,(R Z5523 u102 102),Z1409,Z1409⟩,⟨(R u112 (R u110 Z2491 110) 112),Z6340,(R u112 (R u110 Z2491 110) 112),(R u112 (R u110 Z2491 110) 112)⟩,⟨Z3417,(R Z7264 u64 64),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z725 15),(R (R Z5190 u124 124) u126 126),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R u32 Z1608 32),(R (R (R Z5685 u102 102) u109 109) u126 126),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2681,Z6646,Z2681,Z2681⟩,⟨Z3686,Z7442,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4122 u23 23) u87 87),Z7706,(R u68 Z162 68)⟩,⟨Z1082,(R (R Z5302 u23 23) u87 87),Z1082,Z1082⟩,⟨(R u53 Z1885 53),(R Z5815 u124 124),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2902,Z6940,Z2902,Z2902⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4484 u102 102) u109 109),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1326,(R Z5419 u102 102),Z1326,Z1326⟩,⟨Z2234,Z6106,Z2234,Z2234⟩,⟨(R (R Z3180 u58 58) u64 64),Z7134,(R (R Z3180 u58 58) u64 64),(R (R Z3180 u58 58) u64 64)⟩⟩,⟨⟨(R u15 Z611 15),(R (R (R Z5062 u23 23) u87 87) u103 103),(R u15 Z611 15),(R u15 Z611 15)⟩,⟨Z1470,(R Z5542 u106 106),Z1470,Z1470⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6446 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3501,Z7304,Z3501,Z3501⟩⟩,⟨⟨Z859,(R (R (R Z5211 u23 23) u87 87) u103 103),Z859,Z859⟩,⟨Z1680,(R (R Z5707 u102 102) u126 126),Z1680,Z1680⟩,⟨(R u53 Z2722 53),Z6725,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3726,Z7477,Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3784,(R Z7556 u64 64),(R u1 Z18 1)⟩,⟨Z926,(R (R Z5234 u23 23) u87 87),Z926,Z926⟩,⟨(R Z1762 u106 106),(R (R Z5744 u103 103) u124 124),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u117 Z2750 117),Z6826,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z207 65),(R (R (R Z4212 u23 23) u87 87) u103 103),(R Z7768 u64 64),(R u65 Z207 65)⟩,⟨(R u32 Z1193 32),(R Z5329 u103 103),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R Z2052 u48 48),(R Z5864 u126 126),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u121 Z2934 121),Z6983,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z450,(R (R Z4581 u106 106) u126 126),Z450,Z450⟩,⟨Z1370,(R (R Z5462 u103 103) u126 126),Z1370,Z1370⟩,⟨(R Z2318 u46 46),Z6224,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3261,Z7191,Z3261,Z3261⟩⟩,⟨⟨(R u110 (R u78 Z691 78) 110),(R Z5105 u106 106),(R u110 (R u78 Z691 78) 110),(R u110 (R u78 Z691 78) 110)⟩,⟨(R u32 Z1511 32),(R (R Z5584 u124 124) u126 126),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2611,Z6526,Z2611,Z2611⟩,⟨Z3602,(R Z7387 u64 64),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3837,(R Z7642 u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z984 4),(R (R (R Z5264 u23 23) u87 87) u103 103),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1815,(R (R Z5762 u106 106) u109 109),Z1815,Z1815⟩,⟨(R u117 Z2786 117),Z6901,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R Z277 u102 102),(R (R (R Z4242 u23 23) u87 87) u124 124),(R Z7836 u64 64),(R Z277 u102 102)⟩,⟨(R u57 Z1242 57),(R Z5368 u103 103),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2131 u106 106) u109 109),Z5982,(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,⟨(R u57 Z3003 57),Z7025,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R Z540 u79 79),(R (R Z4644 u109 109) u126 126),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1390,Z5494,Z1390,Z1390⟩,⟨(R u112 Z2433 112),Z6298,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3357,Z7238,Z3357,Z3357⟩⟩,⟨⟨(R u15 Z713 15),(R Z5148 u106 106),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u32 (R u15 Z1563 15) 32),(R (R (R Z5669 u102 102) u106 106) u124 124),(R u32 (R u15 Z1563 15) 32),(R u32 (R u15 Z1563 15) 32)⟩,⟨Z2661,Z6590,Z2661,Z2661⟩,⟨Z3644,Z7426,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3876,Z7679,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1032 53),(R (R (R Z5282 u23 23) u87 87) u124 124),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1853 68),(R (R Z5784 u106 106) u126 126),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R Z2881 u64 64),Z6921,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z351 4),Z4336,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1296,Z5403,Z1296,Z1296⟩,⟨Z2210,Z6057,Z2210,Z2210⟩,⟨Z3072,Z7073,Z3072,Z3072⟩⟩,⟨⟨(R u68 Z574 68),Z4708,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1422,(R Z5528 u102 102),Z1422,Z1422⟩,⟨(R u112 (R u110 Z2495 110) 112),Z6354,(R u112 (R u110 Z2495 110) 112),(R u112 (R u110 Z2495 110) 112)⟩,⟨Z3424,(R Z7277 u64 64),Z3424,Z3424⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R (R Z5194 u23 23) u87 87),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R u32 Z1614 32),(R (R Z5695 u102 102) u124 124),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2690,(R Z6669 u64 64),Z2690,Z2690⟩,⟨Z3696,(R Z7452 u64 64),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4172,(R Z7717 u64 64),(R u68 Z166 68)⟩,⟨Z1093,(R (R Z5306 u23 23) u87 87),Z1093,Z1093⟩,⟨(R Z1945 u46 46),(R (R Z5829 u109 109) u124 124),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2906,(R Z6945 u64 64),Z2906,Z2906⟩⟩,⟨⟨(R u1 Z392 1),(R Z4520 u103 103),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1334,(R Z5428 u124 124),Z1334,Z1334⟩,⟨Z2238,Z6126,Z2238,Z2238⟩,⟨(R (R (R Z3184 u46 46) u58 58) u64 64),Z7146,(R (R (R Z3184 u46 46) u58 58) u64 64),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩⟩,⟨⟨Z619,(R (R Z5067 u23 23) u87 87),Z619,Z619⟩,⟨Z1475,(R (R Z5548 u106 106) u124 124),Z1475,Z1475⟩,⟨Z2572,Z6456,Z2572,Z2572⟩,⟨Z3531,Z7317,Z3531,Z3531⟩⟩,⟨⟨Z879,(R (R Z5216 u23 23) u87 87),Z879,Z879⟩,⟨(R u65 Z1698 65),(R (R (R Z5714 u103 103) u106 106) u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2727 53),Z6740,(R u53 Z2727 53),(R u53 Z2727 53)⟩,⟨Z3733,(R Z7482 u64 64),Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3741,Z7502,(R u1 Z5 1)⟩,⟨Z892,(R (R Z5221 u23 23) u87 87),Z892,Z892⟩,⟨Z1718,(R (R Z5722 u103 103) u124 124),Z1718,Z1718⟩,⟨(R u53 Z2735 53),Z6776,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z171 68),Z4188,(R Z7731 u64 64),(R u68 Z171 68)⟩,⟨Z1114,(R (R (R Z5311 u23 23) u87 87) u124 124),Z1114,Z1114⟩,⟨Z1982,(R (R (R Z5835 u109 109) u124 124) u126 126),Z1982,Z1982⟩,⟨Z2911,Z6961,Z2911,Z2911⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4544 u103 103) u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1339,(R Z5445 u102 102),Z1339,Z1339⟩,⟨Z2245,Z6158,Z2245,Z2245⟩,⟨(R Z3235 u64 64),(R Z7172 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u78 Z680 78),(R (R Z5072 u23 23) u87 87),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1496,Z5555,Z1496,Z1496⟩,⟨(R Z2585 u58 58),Z6486,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3568,(R Z7342 u64 64),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3797,(R Z7577 u64 64),(R u65 Z24 65)⟩,⟨(R Z964 u87 87),(R (R (R Z5252 u23 23) u87 87) u102 102),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨Z1773,(R Z5749 u103 103),Z1773,Z1773⟩,⟨(R u53 Z2755 53),(R Z6873 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z218 65),(R (R (R Z4222 u23 23) u87 87) u109 109),(R Z7795 u64 64),(R u65 Z218 65)⟩,⟨(R u32 Z1202 32),(R Z5338 u126 126),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u112 Z2076 112),(R (R Z5869 u124 124) u126 126),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u121 Z2939 121),Z6998,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u78 Z472 78),(R Z4588 u106 106),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1376,(R (R Z5470 u106 106) u124 124),Z1376,Z1376⟩,⟨Z2412,Z6250,Z2412,Z2412⟩,⟨Z3319,Z7200,Z3319,Z3319⟩⟩,⟨⟨(R u110 (R u78 Z696 78) 110),Z5114,(R u110 (R u78 Z696 78) 110),(R u110 (R u78 Z696 78) 110)⟩,⟨Z1531,(R (R (R Z5655 u102 102) u103 103) u109 109),Z1531,Z1531⟩,⟨Z2623,Z6538,Z2623,Z2623⟩,⟨Z3616,Z7400,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3856,Z7647,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z999 68),(R (R (R (R Z5269 u23 23) u87 87) u106 106) u109 109),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1825 4),(R (R Z5767 u106 106) u109 109),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2817 53),Z6908,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R (R (R Z4248 u23 23) u87 87) u126 126),(R Z7852 u64 64),(R (R Z329 u79 79) u103 103)⟩,⟨(R u121 Z1265 121),(R (R Z5374 u106 106) u109 109),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6006,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u57 Z3014 57),(R Z7035 u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z546,Z4680,Z546,Z546⟩,⟨(R u32 Z1395 32),(R Z5504 u126 126),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u112 (R u110 Z2484 110) 112),Z6312,(R u112 (R u110 Z2484 110) 112),(R u112 (R u110 Z2484 110) 112)⟩,⟨Z3376,(R Z7247 u64 64),Z3376,Z3376⟩⟩,⟨⟨(R u15 Z718 15),(R Z5163 u126 126),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨Z1592,(R Z5676 u102 102),Z1592,Z1592⟩,⟨Z2667,Z6610,Z2667,Z2667⟩,⟨Z3671,(R Z7433 u64 64),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3881,Z7689,(R u4 Z154 4)⟩,⟨(R u117 Z1058 117),(R (R (R (R Z5289 u23 23) u87 87) u109 109) u124 124),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1862 68),(R Z5792 u109 109),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2895,Z6930,Z2895,Z2895⟩⟩,⟨⟨(R u68 Z366 68),(R Z4380 u103 103),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1310 u58 58),(R Z5409 u124 124),(R Z1310 u58 58),(R Z1310 u58 58)⟩,⟨Z2222,Z6074,Z2222,Z2222⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7108,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4730 u126 126),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1444 u124 124),(R Z5533 u103 103),(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨(R u112 Z2500 112),(R Z6398 u64 64),(R u112 Z2500 112),(R u112 Z2500 112)⟩,⟨Z3488,(R Z7291 u64 64),Z3488,Z3488⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5203 u23 23) u87 87),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R u32 Z1628 32) u64 64),(R (R Z5700 u102 102) u126 126),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R Z2713 u124 124),(R Z6686 u64 64),(R Z2713 u124 124),(R Z2713 u124 124)⟩,⟨Z3716,(R Z7460 u64 64),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3763,(R Z7511 u64 64),(R u1 Z10 1)⟩,⟨Z908,(R (R Z5226 u23 23) u87 87),Z908,Z908⟩,⟨Z1729,(R (R Z5728 u103 103) u109 109),Z1729,Z1729⟩,⟨(R u117 Z2740 117),Z6787,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z175,(R (R Z4196 u23 23) u87 87),(R Z7747 u64 64),Z175⟩,⟨Z1123,(R Z5316 u103 103),Z1123,Z1123⟩,⟨Z1995,(R Z5855 u126 126),Z1995,Z1995⟩,⟨(R u57 Z2927 57),(R Z6970 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4553 u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1346,(R (R Z5451 u102 102) u124 124),Z1346,Z1346⟩,⟨Z2266,Z6182,Z2266,Z2266⟩,⟨Z3247,Z7178,Z3247,Z3247⟩⟩,⟨⟨(R u78 Z684 78),Z5084,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1500,(R (R Z5563 u109 109) u124 124),Z1500,Z1500⟩,⟨Z2601,Z6494,Z2601,Z2601⟩,⟨Z3585,Z7353,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3823,Z7602,(R u65 Z28 65)⟩,⟨(R Z969 u87 87),(R (R (R (R Z5256 u23 23) u87 87) u102 102) u126 126),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1788,(R (R Z5753 u106 106) u109 109),Z1788,Z1788⟩,⟨(R u53 Z2759 53),Z6885,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z249 u14 14),(R (R Z4232 u23 23) u87 87),Z7821,(R Z249 u14 14)⟩,⟨(R (R Z1229 u87 87) u96 96),(R (R Z5355 u102 102) u109 109),(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,⟨(R u57 Z2089 57),Z5954,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2945 121),(R Z7008 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u15 Z505 15),Z4604,(R u15 Z505 15),(R u15 Z505 15)⟩,⟨Z1381,(R Z5478 u124 124),Z1381,Z1381⟩,⟨(R u15 Z2416 15),Z6262,(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨Z3337,Z7224,Z3337,Z3337⟩⟩,⟨⟨(R u15 Z706 15),(R Z5134 u102 102),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R (R Z1548 u96 96) u126 126),(R (R (R Z5660 u102 102) u103 103) u124 124),(R (R Z1548 u96 96) u126 126),(R (R Z1548 u96 96) u126 126)⟩,⟨Z2646,Z6558,Z2646,Z2646⟩,⟨Z3629,Z7408,Z3629,Z3629⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3861,Z7657,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1008 68),(R (R (R (R Z5274 u23 23) u87 87) u106 106) u124 124),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1833 4),(R (R Z5777 u106 106) u126 126),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2834 117),Z6914,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z335 4),Z4296,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 Z1274 121),(R Z5382 u109 109),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2193,(R Z6026 u64 64),Z2193,Z2193⟩,⟨(R u121 Z3037 121),Z7050,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u4 Z555 4),Z4690,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1404,(R Z5508 u126 126),Z1404,Z1404⟩,⟨(R u112 Z2488 112),Z6326,(R u112 Z2488 112),(R u112 Z2488 112)⟩,⟨Z3412,(R Z7256 u64 64),Z3412,Z3412⟩⟩,⟨⟨(R u15 Z722 15),(R (R Z5169 u109 109) u124 124),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R (R (R Z1603 u79 79) u87 87) u96 96),(R (R Z5682 u102 102) u109 109),(R (R (R Z1603 u79 79) u87 87) u96 96),(R (R (R Z1603 u79 79) u87 87) u96 96)⟩,⟨Z2675,Z6630,Z2675,Z2675⟩,⟨Z3680,Z7438,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3885,Z7700,(R u4 Z158 4)⟩,⟨(R Z1070 u87 87),(R (R Z5299 u23 23) u87 87),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z1871,(R Z5805 u126 126),Z1871,Z1871⟩,⟨Z2899,Z6936,Z2899,Z2899⟩⟩,⟨⟨(R u68 Z373 68),Z4420,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1316,(R (R Z5415 u124 124) u126 126),Z1316,Z1316⟩,⟨Z2228,Z6094,Z2228,Z2228⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7119,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z5058 u23 23) u87 87),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1450,(R (R Z5539 u103 103) u124 124),Z1450,Z1450⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6426,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3495,Z7297,Z3495,Z3495⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5207 u23 23) u87 87),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R u32 Z1632 32) u64 64),(R Z5704 u102 102),(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨(R Z2717 u124 124),Z6715,(R Z2717 u124 124),(R Z2717 u124 124)⟩,⟨Z3722,(R Z7473 u64 64),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3780,(R Z7530 u64 64),(R u1 Z15 1)⟩,⟨Z915,(R (R Z5231 u23 23) u87 87),Z915,Z915⟩,⟨Z1738,(R Z5738 u103 103),Z1738,Z1738⟩,⟨(R u117 Z2745 117),(R Z6805 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u1 Z186 1),(R (R (R Z4209 u23 23) u87 87) u103 103),(R Z7762 u64 64),(R u1 Z186 1)⟩,⟨Z1127,(R Z5325 u126 126),Z1127,Z1127⟩,⟨Z2033,(R (R Z5860 u124 124) u126 126),Z2033,Z2033⟩,⟨(R u121 Z2931 121),Z6979,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4567 u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1363,(R (R Z5456 u103 103) u109 109),Z1363,Z1363⟩,⟨(R (R Z2292 u106 106) u124 124),Z6210,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3258,Z7186,Z3258,Z3258⟩⟩,⟨⟨(R u110 (R u78 Z688 78) 110),(R Z5100 u126 126),(R u110 (R u78 Z688 78) 110),(R u110 (R u78 Z688 78) 110)⟩,⟨Z1505,Z5576,Z1505,Z1505⟩,⟨Z2608,Z6510,Z2608,Z2608⟩,⟨Z3595,Z7367,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3830,Z7633,(R u65 Z32 65)⟩,⟨(R u4 Z978 4),(R (R (R (R Z5260 u23 23) u87 87) u103 103) u109 109),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1805,(R (R Z5758 u106 106) u124 124),Z1805,Z1805⟩,⟨(R u53 Z2763 53),Z6892,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u78 Z256 78),(R (R Z4238 u23 23) u87 87),Z7830,(R u78 Z256 78)⟩,⟨(R Z1234 u96 96),(R Z5362 u102 102),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u57 Z2102 57),Z5970,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z3000 57),Z7020,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z523,Z4620,Z523,Z523⟩,⟨Z1387,(R (R Z5485 u109 109) u124 124),Z1387,Z1387⟩,⟨(R u15 Z2420 15),Z6284,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3352,Z7229,Z3352,Z3352⟩⟩,⟨⟨(R u15 Z710 15),(R (R Z5140 u103 103) u109 109),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u32 Z1557 32),(R (R (R Z5664 u102 102) u106 106) u109 109),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2658,(R Z6568 u64 64),Z2658,Z2658⟩,⟨Z3637,Z7423,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3873,Z7673,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1015 68),(R (R Z5279 u23 23) u87 87),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1838 4),(R (R Z5781 u106 106) u126 126),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2869,Z6918,Z2869,Z2869⟩⟩,⟨⟨(R u4 Z345 4),Z4310,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1288,(R (R Z5394 u109 109) u124 124),Z1288,Z1288⟩,⟨Z2198,Z6046,Z2198,Z2198⟩,⟨(R u121 Z3041 121),Z7070,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4704 u126 126),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u32 Z1412 32),(R (R Z5524 u102 102) u109 109),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u112 (R u110 Z2492 110) 112),Z6342,(R u112 (R u110 Z2492 110) 112),(R u112 (R u110 Z2492 110) 112)⟩,⟨Z3418,Z7269,Z3418,Z3418⟩⟩,⟨⟨(R u15 Z729 15),(R Z5191 u124 124),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u32 Z1609 32),(R (R Z5686 u102 102) u109 109),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2683,Z6654,Z2683,Z2683⟩,⟨Z3690,(R Z7443 u64 64),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4124 u23 23) u87 87),(R Z7711 u64 64),(R u68 Z163 68)⟩,⟨Z1087,(R (R Z5303 u23 23) u87 87),Z1087,Z1087⟩,⟨(R (R (R Z1919 u102 102) u103 103) u109 109),(R Z5816 u126 126),(R (R (R Z1919 u102 102) u103 103) u109 109),(R (R (R Z1919 u102 102) u103 103) u109 109)⟩,⟨Z2903,Z6941,Z2903,Z2903⟩⟩,⟨⟨Z384,(R Z4491 u102 102),Z384,Z384⟩,⟨Z1328,(R Z5420 u103 103),Z1328,Z1328⟩,⟨Z2235,Z6110,Z2235,Z2235⟩,⟨(R (R (R Z3181 u46 46) u58 58) u64 64),(R Z7136 u64 64),(R (R (R Z3181 u46 46) u58 58) u64 64),(R (R (R Z3181 u46 46) u58 58) u64 64)⟩⟩,⟨⟨(R u15 Z613 15),(R (R (R Z5063 u23 23) u87 87) u106 106),(R u15 Z613 15),(R u15 Z613 15)⟩,⟨Z1471,(R (R Z5543 u106 106) u109 109),Z1471,Z1471⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6449,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3503,Z7305,Z3503,Z3503⟩⟩,⟨⟨Z864,(R (R (R Z5212 u23 23) u87 87) u106 106),Z864,Z864⟩,⟨(R u65 Z1689 65),(R (R Z5708 u103 103) u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2724 53),Z6728,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3729,(R Z7478 u64 64),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3786,Z7558,(R u65 Z20 65)⟩,⟨(R Z938 u23 23),(R (R (R (R Z5247 u23 23) u87 87) u102 102) u103 103),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R Z5745 u103 103) u126 126),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u117 Z2751 117),(R Z6828 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z208 65),(R (R (R Z4214 u23 23) u87 87) u106 106),(R Z7781 u64 64),(R u65 Z208 65)⟩,⟨Z1195,(R Z5330 u106 106),Z1195,Z1195⟩,⟨Z2053,Z5865,Z2053,Z2053⟩,⟨(R u121 Z2935 121),Z6989,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z461 u14 14),(R (R Z4584 u106 106) u126 126),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1372,(R Z5463 u103 103),Z1372,Z1372⟩,⟨(R Z2319 u46 46),Z6226,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3263,Z7192,Z3263,Z3263⟩⟩,⟨⟨(R u78 Z692 78),Z5106,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u32 Z1513 32),(R Z5585 u124 124),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2613,(R Z6529 u64 64),Z2613,Z2613⟩,⟨Z3603,(R Z7391 u64 64),Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3839,Z7643,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z986 4),(R (R (R (R Z5265 u23 23) u87 87) u103 103) u124 124),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1816 u103 103),(R (R Z5763 u106 106) u109 109),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2806,Z6902,Z2806,Z2806⟩⟩,⟨⟨Z281,(R (R (R Z4244 u23 23) u87 87) u124 124),Z7840,Z281⟩,⟨(R u57 Z1244 57),(R (R Z5370 u103 103) u124 124),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2140,Z5985,Z2140,Z2140⟩,⟨(R u57 Z3010 57),(R Z7026 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4647 u109 109),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1391,(R Z5497 u126 126),Z1391,Z1391⟩,⟨(R (R (R Z2453 u79 79) u103 103) u109 109),Z6302,(R (R (R Z2453 u79 79) u103 103) u109 109),(R (R (R Z2453 u79 79) u103 103) u109 109)⟩,⟨Z3359,Z7239,Z3359,Z3359⟩⟩,⟨⟨(R u15 Z714 15),(R (R Z5154 u106 106) u124 124),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u15 Z1565 15),(R (R (R Z5670 u102 102) u106 106) u126 126),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2662,Z6592,Z2662,Z2662⟩,⟨Z3645,Z7427,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3877,(R Z7681 u64 64),(R u4 Z145 4)⟩,⟨(R u53 Z1041 53),(R (R (R Z5283 u23 23) u87 87) u126 126),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u68 Z1854 68),(R Z5785 u106 106),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R Z2883 u64 64),Z6922,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z352 4),Z4352,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1299,Z5404,Z1299,Z1299⟩,⟨Z2212,Z6058,Z2212,Z2212⟩,⟨(R (R Z3073 u58 58) u64 64),Z7076,(R (R Z3073 u58 58) u64 64),(R (R Z3073 u58 58) u64 64)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4709 u124 124),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1423,(R (R Z5529 u102 102) u124 124),Z1423,Z1423⟩,⟨(R u112 (R u110 Z2496 110) 112),Z6358,(R u112 (R u110 Z2496 110) 112),(R u112 (R u110 Z2496 110) 112)⟩,⟨Z3427,Z7280,Z3427,Z3427⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R (R (R Z5196 u23 23) u87 87) u102 102),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R u32 Z1617 32),(R (R Z5696 u102 102) u126 126),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2692,(R Z6670 u64 64),Z2692,Z2692⟩,⟨Z3707,Z7453,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4175,Z7720,(R u68 Z167 68)⟩,⟨Z1098,(R (R (R Z5307 u23 23) u87 87) u124 124),Z1098,Z1098⟩,⟨(R Z1948 u46 46),(R (R Z5830 u109 109) u126 126),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2907,Z6948,Z2907,Z2907⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4521 u103 103) u109 109),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1335,(R Z5429 u126 126),Z1335,Z1335⟩,⟨Z2239,Z6130,Z2239,Z2239⟩,⟨Z3211,Z7160,Z3211,Z3211⟩⟩,⟨⟨(R u78 Z631 78),(R (R Z5068 u23 23) u87 87),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1476,(R (R Z5549 u106 106) u126 126),Z1476,Z1476⟩,⟨Z2573,Z6462,Z2573,Z2573⟩,⟨Z3546,Z7332,Z3546,Z3546⟩⟩,⟨⟨Z882,(R (R Z5217 u23 23) u87 87),Z882,Z882⟩,⟨(R u65 Z1700 65),(R (R (R Z5715 u103 103) u106 106) u126 126),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2728 53),Z6748,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3735,Z7486,Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3753,Z7503,(R u1 Z7 1)⟩,⟨Z895,(R (R (R Z5223 u23 23) u87 87) u102 102),Z895,Z895⟩,⟨Z1720,(R (R Z5723 u103 103) u126 126),Z1720,Z1720⟩,⟨(R u53 Z2736 53),Z6779,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z172 68),(R (R Z4190 u23 23) u87 87),(R Z7732 u64 64),(R u68 Z172 68)⟩,⟨Z1115,(R (R (R Z5312 u23 23) u87 87) u126 126),Z1115,Z1115⟩,⟨Z1984,(R (R Z5836 u109 109) u124 124),Z1984,Z1984⟩,⟨(R u57 Z2920 57),Z6964,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4548 u103 103) u126 126),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1340,(R Z5448 u102 102),Z1340,Z1340⟩,⟨Z2256,Z6162,Z2256,Z2256⟩,⟨Z3237,Z7173,Z3237,Z3237⟩⟩,⟨⟨(R u78 Z681 78),Z5074,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1497,(R Z5556 u124 124),Z1497,Z1497⟩,⟨Z2598,(R Z6490 u64 64),Z2598,Z2598⟩,⟨Z3574,Z7343,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3799,Z7585,(R u65 Z25 65)⟩,⟨(R Z966 u87 87),(R (R (R Z5253 u23 23) u87 87) u102 102),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1777,(R (R (R Z5750 u103 103) u124 124) u126 126),Z1777,Z1777⟩,⟨(R u53 Z2756 53),(R Z6877 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z219 65),(R (R (R Z4223 u23 23) u87 87) u109 109),(R Z7807 u64 64),(R u65 Z219 65)⟩,⟨(R Z1205 u23 23),Z5339,(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨(R (R Z2079 u102 102) u103 103),(R Z5870 u124 124),(R (R Z2079 u102 102) u103 103),(R (R Z2079 u102 102) u103 103)⟩,⟨(R u121 Z2942 121),Z6999,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u78 Z478 78),(R Z4592 u109 109),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1377,(R (R Z5471 u106 106) u126 126),Z1377,Z1377⟩,⟨Z2413,Z6254,Z2413,Z2413⟩,⟨Z3321,(R Z7201 u64 64),Z3321,Z3321⟩⟩,⟨⟨(R u110 (R u78 Z697 78) 110),(R (R Z5127 u102 102) u103 103),(R u110 (R u78 Z697 78) 110),(R u110 (R u78 Z697 78) 110)⟩,⟨(R u78 Z1532 78),(R (R Z5657 u102 102) u103 103),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2634,Z6542,Z2634,Z2634⟩,⟨Z3619,Z7401,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3858,Z7649,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1002 68),(R (R (R Z5271 u23 23) u87 87) u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1827 4),(R Z5774 u106 106),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2818 53),Z6910,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R (R (R Z332 u79 79) u87 87) u103 103),(R (R Z4250 u23 23) u87 87),(R (R (R Z332 u79 79) u87 87) u103 103),(R (R (R Z332 u79 79) u87 87) u103 103)⟩,⟨(R u121 Z1268 121),(R (R Z5379 u106 106) u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6010,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u57 Z3015 57),(R Z7036 u64 64),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4683 u124 124),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1396,Z5505,Z1396,Z1396⟩,⟨(R u112 Z2485 112),Z6314,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3378,Z7248,Z3378,Z3378⟩⟩,⟨⟨(R u15 Z719 15),Z5164,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R (R (R Z1600 u79 79) u87 87) u96 96),(R (R Z5677 u102 102) u124 124),(R (R (R Z1600 u79 79) u87 87) u96 96),(R (R (R Z1600 u79 79) u87 87) u96 96)⟩,⟨Z2668,Z6618,Z2668,Z2668⟩,⟨Z3674,Z7434,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3882,Z7692,(R u4 Z155 4)⟩,⟨(R u117 Z1059 117),(R (R (R (R Z5290 u23 23) u87 87) u109 109) u126 126),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1863 68),(R (R Z5793 u109 109) u124 124),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2896,(R Z6931 u64 64),Z2896,Z2896⟩⟩,⟨⟨(R u68 Z367 68),(R Z4381 u106 106),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1311 u58 58),(R Z5410 u126 126),(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨Z2223,Z6078,Z2223,Z2223⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7115,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4731 u126 126),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R Z1445 u96 96) u124 124),(R (R Z5534 u103 103) u109 109),(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨(R u112 Z2505 112),Z6406,(R u112 Z2505 112),(R u112 Z2505 112)⟩,⟨Z3489,(R Z7292 u64 64),Z3489,Z3489⟩⟩,⟨⟨Z833,(R (R Z5204 u23 23) u87 87),Z833,Z833⟩,⟨(R (R u32 Z1629 32) u64 64),(R Z5701 u102 102),(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨(R Z2714 u124 124),Z6702,(R Z2714 u124 124),(R Z2714 u124 124)⟩,⟨Z3718,(R Z7467 u64 64),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3775,(R Z7521 u64 64),(R u1 Z11 1)⟩,⟨Z911,(R (R (R Z5227 u23 23) u87 87) u109 109),Z911,Z911⟩,⟨Z1734,(R (R (R Z5729 u103 103) u109 109) u124 124),Z1734,Z1734⟩,⟨(R u117 Z2741 117),Z6790,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u1 Z176 1),(R (R Z4198 u23 23) u87 87),(R Z7753 u64 64),(R u1 Z176 1)⟩,⟨Z1124,(R Z5317 u106 106),Z1124,Z1124⟩,⟨Z1998,Z5856,Z1998,Z1998⟩,⟨(R u57 Z2928 57),Z6971,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4554 u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1349,(R (R Z5452 u102 102) u126 126),Z1349,Z1349⟩,⟨(R Z2267 u48 48),Z6194,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨Z3255,Z7179,Z3255,Z3255⟩⟩,⟨⟨(R u110 (R u78 Z685 78) 110),(R Z5086 u126 126),(R u110 (R u78 Z685 78) 110),(R u110 (R u78 Z685 78) 110)⟩,⟨(R u32 Z1501 32),(R (R Z5564 u109 109) u126 126),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2602,Z6497,Z2602,Z2602⟩,⟨Z3589,Z7359,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3827,(R Z7617 u64 64),(R u65 Z29 65)⟩,⟨Z970,(R (R (R Z5257 u23 23) u87 87) u102 102),Z970,Z970⟩,⟨Z1789,(R Z5755 u106 106),Z1789,Z1789⟩,⟨(R u53 Z2760 53),Z6886,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R Z250 u14 14),(R (R Z4234 u23 23) u87 87),(R Z7822 u64 64),(R Z250 u14 14)⟩,⟨(R (R Z1230 u87 87) u96 96),(R Z5359 u102 102),(R (R Z1230 u87 87) u96 96),(R (R Z1230 u87 87) u96 96)⟩,⟨(R u57 Z2093 57),Z5958,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2981 121),(R Z7015 u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u15 Z512 15),Z4608,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1384,(R Z5479 u126 126),Z1384,Z1384⟩,⟨(R u15 Z2417 15),Z6270,(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3339,(R Z7226 u64 64),Z3339,Z3339⟩⟩,⟨⟨(R u15 Z707 15),(R Z5137 u102 102),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1553,(R (R (R Z5661 u102 102) u103 103) u126 126),Z1553,Z1553⟩,⟨Z2647,Z6560,Z2647,Z2647⟩,⟨Z3632,Z7412,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3863,(R Z7659 u64 64),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1010 68),(R (R (R (R Z5275 u23 23) u87 87) u106 106) u126 126),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1834 4),(R Z5778 u106 106),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2843 117),Z6915,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4303 u124 124),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u121 Z1277 121),(R Z5387 u124 124),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2194,Z6030,Z2194,Z2194⟩,⟨(R u121 Z3038 121),Z7057,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u4 Z557 4),Z4692,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u32 Z1405 32),(R (R Z5521 u102 102) u103 103),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R u112 Z2489 112),Z6330,(R u112 Z2489 112),(R u112 Z2489 112)⟩,⟨Z3413,Z7260,Z3413,Z3413⟩⟩,⟨⟨(R u15 Z723 15),(R (R Z5170 u109 109) u126 126),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R (R (R Z1604 u79 79) u87 87) u96 96),(R (R Z5683 u102 102) u109 109),(R (R (R Z1604 u79 79) u87 87) u96 96),(R (R (R Z1604 u79 79) u87 87) u96 96)⟩,⟨Z2677,Z6634,Z2677,Z2677⟩,⟨Z3683,Z7439,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3886,Z7702,(R u68 Z160 68)⟩,⟨Z1076,(R (R (R Z5300 u23 23) u87 87) u124 124),Z1076,Z1076⟩,⟨(R u53 Z1874 53),(R Z5809 u126 126),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2900,Z6937,Z2900,Z2900⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4472 u102 102) u103 103),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1317,(R Z5416 u124 124),Z1317,Z1317⟩,⟨Z2230,(R Z6098 u64 64),Z2230,Z2230⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7123,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z595,(R (R Z5059 u23 23) u87 87),Z595,Z595⟩,⟨Z1455,(R (R Z5540 u103 103) u126 126),Z1455,Z1455⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6430,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3498,Z7298,Z3498,Z3498⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5208 u23 23) u87 87),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1659,(R (R (R Z5705 u102 102) u124 124) u126 126),Z1659,Z1659⟩,⟨(R Z2718 u124 124),Z6716,(R Z2718 u124 124),(R Z2718 u124 124)⟩,⟨Z3724,Z7474,Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3782,Z7540,(R u1 Z16 1)⟩,⟨Z916,(R (R (R Z5232 u23 23) u87 87) u124 124),Z916,Z916⟩,⟨Z1741,(R (R Z5740 u103 103) u124 124),Z1741,Z1741⟩,⟨(R u117 Z2747 117),Z6819,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z202 65),(R (R (R Z4210 u23 23) u87 87) u103 103),Z7766,(R u65 Z202 65)⟩,⟨Z1128,Z5326,Z1128,Z1128⟩,⟨Z2040,(R Z5861 u124 124),Z2040,Z2040⟩,⟨(R u121 Z2932 121),(R Z6981 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z436,(R Z4572 u106 106),Z436,Z436⟩,⟨Z1364,(R Z5460 u103 103),Z1364,Z1364⟩,⟨Z2308,Z6214,Z2308,Z2308⟩,⟨Z3259,(R Z7187 u64 64),Z3259,Z3259⟩⟩,⟨⟨(R u78 Z689 78),Z5101,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1507,(R Z5579 u126 126),Z1507,Z1507⟩,⟨Z2609,Z6514,Z2609,Z2609⟩,⟨Z3596,(R Z7369 u64 64),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3833,Z7634,(R u65 Z33 65)⟩,⟨(R u4 Z980 4),(R (R (R Z5262 u23 23) u87 87) u103 103),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1813 u103 103),(R (R Z5759 u106 106) u126 126),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u117 Z2780 117),Z6898,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u78 Z262 78),(R (R Z4239 u23 23) u87 87),(R Z7831 u64 64),(R u78 Z262 78)⟩,⟨Z1235,(R Z5364 u103 103),Z1235,Z1235⟩,⟨(R u121 Z2123 121),Z5974,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3001 57),(R Z7021 u64 64),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z529,(R (R Z4640 u109 109) u124 124),Z529,Z529⟩,⟨Z1388,(R (R Z5486 u109 109) u126 126),Z1388,Z1388⟩,⟨(R u15 Z2421 15),Z6286,(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨Z3353,Z7235,Z3353,Z3353⟩⟩,⟨⟨(R u15 Z711 15),(R Z5144 u103 103),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u32 (R u15 Z1559 15) 32),(R (R Z5667 u102 102) u106 106),(R u32 (R u15 Z1559 15) 32),(R u32 (R u15 Z1559 15) 32)⟩,⟨Z2659,Z6570,Z2659,Z2659⟩,⟨Z3641,Z7424,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3874,Z7675,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1016 68),(R (R Z5280 u23 23) u87 87),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1848 68),(R Z5782 u106 106),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2878,Z6919,Z2878,Z2878⟩⟩,⟨⟨(R u4 Z346 4),Z4311,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1291,(R (R Z5395 u109 109) u126 126),Z1291,Z1291⟩,⟨Z2206,Z6050,Z2206,Z2206⟩,⟨Z3060,Z7071,Z3060,Z3060⟩⟩,⟨⟨(R u4 Z564 4),Z4705,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u32 Z1413 32),(R Z5526 u102 102),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u112 (R u110 Z2493 110) 112),(R Z6346 u64 64),(R u112 (R u110 Z2493 110) 112),(R u112 (R u110 Z2493 110) 112)⟩,⟨Z3420,Z7272,Z3420,Z3420⟩⟩,⟨⟨(R u15 Z730 15),(R Z5192 u126 126),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u32 Z1611 32),(R Z5693 u102 102),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2684,Z6662,Z2684,Z2684⟩,⟨Z3691,Z7444,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4143 u102 102),Z7713,(R u68 Z164 68)⟩,⟨Z1088,(R (R (R Z5304 u23 23) u87 87) u124 124),Z1088,Z1088⟩,⟨Z1937,(R (R Z5826 u109 109) u126 126),Z1937,Z1937⟩,⟨Z2904,Z6943,Z2904,Z2904⟩⟩,⟨⟨Z387,(R Z4499 u102 102),Z387,Z387⟩,⟨Z1329,Z5422,Z1329,Z1329⟩,⟨Z2236,Z6114,Z2236,Z2236⟩,⟨(R (R Z3182 u46 46) u64 64),Z7142,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u15 Z615 15),(R (R Z5064 u23 23) u87 87),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1472,(R Z5546 u106 106),Z1472,Z1472⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6450,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3505,(R Z7306 u64 64),Z3505,Z3505⟩⟩,⟨⟨Z873,(R (R Z5213 u23 23) u87 87),Z873,Z873⟩,⟨(R u65 Z1692 65),(R (R (R Z5709 u103 103) u106 106) u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u53 Z2725 53),(R Z6730 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3730,Z7480,Z3730,Z3730⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3787,(R Z7565 u64 64),(R u65 Z21 65)⟩,⟨(R Z940 u23 23),(R (R (R (R Z5248 u23 23) u87 87) u102 102) u106 106),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R (R Z1764 u102 102) u106 106),(R Z5746 u103 103),(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨(R u117 Z2752 117),(R Z6838 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4218 u23 23) u87 87),Z7782,(R u65 Z212 65)⟩,⟨(R u32 Z1196 32),Z5331,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R Z2055 u48 48),(R (R Z5866 u124 124) u126 126),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u121 Z2936 121),(R Z6991 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4585 u106 106),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1373,(R Z5464 u106 106),Z1373,Z1373⟩,⟨(R Z2320 u46 46),Z6234,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u112 Z3298 112),Z7193,(R u112 Z3298 112),(R u112 Z3298 112)⟩⟩,⟨⟨(R u110 (R u78 Z693 78) 110),(R Z5107 u109 109),(R u110 (R u78 Z693 78) 110),(R u110 (R u78 Z693 78) 110)⟩,⟨(R u32 Z1515 32),(R Z5586 u126 126),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2618,(R Z6530 u64 64),Z2618,Z2618⟩,⟨Z3613,Z7395,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3840,Z7644,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z987 4),(R (R (R (R Z5266 u23 23) u87 87) u103 103) u126 126),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z1817 u103 103),(R (R Z5764 u106 106) u109 109),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u53 Z2807 53),Z6905,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u15 Z290 15),(R (R (R Z4245 u23 23) u87 87) u126 126),(R Z7841 u64 64),(R u15 Z290 15)⟩,⟨(R u57 Z1248 57),(R (R Z5371 u103 103) u126 126),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2151,Z5986,Z2151,Z2151⟩,⟨(R u57 Z3011 57),Z7028,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z543,(R Z4648 u109 109),Z543,Z543⟩,⟨Z1392,Z5498,Z1392,Z1392⟩,⟨(R u112 (R u110 Z2481 110) 112),Z6305,(R u112 (R u110 Z2481 110) 112),(R u112 (R u110 Z2481 110) 112)⟩,⟨Z3372,Z7241,Z3372,Z3372⟩⟩,⟨⟨(R u15 Z715 15),(R (R Z5155 u106 106) u126 126),(R u15 Z715 15),(R u15 Z715 15)⟩,⟨Z1566,(R (R Z5671 u102 102) u106 106),Z1566,Z1566⟩,⟨Z2663,(R Z6598 u64 64),Z2663,Z2663⟩,⟨Z3647,Z7428,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3878,(R Z7686 u64 64),(R u4 Z146 4)⟩,⟨(R u53 Z1043 53),(R (R (R Z5286 u23 23) u87 87) u109 109),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u68 Z1857 68),(R (R (R Z5786 u106 106) u124 124) u126 126),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2892,Z6923,Z2892,Z2892⟩⟩,⟨⟨(R u4 Z353 4),(R Z4364 u126 126),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1300,(R Z5405 u124 124),Z1300,Z1300⟩,⟨Z2215,Z6062,Z2215,Z2215⟩,⟨(R (R Z3074 u58 58) u64 64),Z7077,(R (R Z3074 u58 58) u64 64),(R (R Z3074 u58 58) u64 64)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4711 u124 124),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1441 u96 96),(R (R Z5530 u102 102) u126 126),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R u112 Z2497 112),Z6362,(R u112 Z2497 112),(R u112 Z2497 112)⟩,⟨Z3460,(R Z7282 u64 64),Z3460,Z3460⟩⟩,⟨⟨(R u112 (R u78 Z797 78) 112),(R (R (R Z5198 u23 23) u87 87) u106 106),(R u112 (R u78 Z797 78) 112),(R u112 (R u78 Z797 78) 112)⟩,⟨(R u32 Z1618 32),(R Z5697 u102 102),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2693,Z6678,Z2693,Z2693⟩,⟨Z3710,Z7456,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4185,(R Z7722 u64 64),(R u68 Z168 68)⟩,⟨Z1100,(R (R (R Z5308 u23 23) u87 87) u126 126),Z1100,Z1100⟩,⟨(R Z1949 u46 46),(R (R Z5832 u109 109) u124 124),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2908,Z6953,Z2908,Z2908⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4524 u103 103) u109 109),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1336,Z5430,Z1336,Z1336⟩,⟨Z2240,Z6134,Z2240,Z2240⟩,⟨(R Z3232 u64 64),(R Z7162 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u78 Z633 78),(R (R Z5069 u23 23) u87 87),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1485,(R Z5550 u106 106),Z1485,Z1485⟩,⟨Z2576,Z6470,Z2576,Z2576⟩,⟨Z3550,Z7333,Z3550,Z3550⟩⟩,⟨⟨Z885,(R (R Z5218 u23 23) u87 87),Z885,Z885⟩,⟨(R u65 Z1703 65),(R (R Z5716 u103 103) u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u53 Z2729 53),Z6749,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3737,(R Z7487 u64 64),Z3737,Z3737⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3754,Z7504,(R u1 Z8 1)⟩,⟨Z897,(R (R (R Z5224 u23 23) u87 87) u103 103),Z897,Z897⟩,⟨Z1724,(R Z5724 u103 103),Z1724,Z1724⟩,⟨(R u117 Z2737 117),Z6781,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z173 68),(R (R Z4192 u23 23) u87 87),Z7738,(R u68 Z173 68)⟩,⟨Z1118,Z5313,Z1118,Z1118⟩,⟨Z1985,(R (R Z5837 u109 109) u126 126),Z1985,Z1985⟩,⟨(R u57 Z2921 57),Z6965,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4551 u103 103),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1341,(R Z5449 u102 102),Z1341,Z1341⟩,⟨Z2258,(R Z6166 u64 64),Z2258,Z2258⟩,⟨Z3244,Z7176,Z3244,Z3244⟩⟩,⟨⟨(R u110 (R u78 Z682 78) 110),(R Z5076 u102 102),(R u110 (R u78 Z682 78) 110),(R u110 (R u78 Z682 78) 110)⟩,⟨Z1498,(R Z5557 u126 126),Z1498,Z1498⟩,⟨Z2599,(R Z6492 u64 64),Z2599,Z2599⟩,⟨Z3575,Z7350,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3801,(R Z7587 u64 64),(R u65 Z26 65)⟩,⟨Z967,(R (R (R Z5254 u23 23) u87 87) u102 102),Z967,Z967⟩,⟨Z1782,(R (R Z5751 u103 103) u124 124),Z1782,Z1782⟩,⟨(R u53 Z2757 53),(R Z6882 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z225,(R (R (R Z4224 u23 23) u87 87) u109 109),(R Z7811 u64 64),Z225⟩,⟨Z1221,(R (R Z5352 u102 102) u103 103),Z1221,Z1221⟩,⟨Z2083,(R Z5871 u126 126),Z2083,Z2083⟩,⟨(R u121 Z2943 121),(R Z7000 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z490 u106 106),Z4599,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1378,(R Z5472 u106 106),Z1378,Z1378⟩,⟨(R u15 Z2414 15),Z6258,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3323,Z7209,Z3323,Z3323⟩⟩,⟨⟨(R u110 (R u78 Z698 78) 110),(R (R Z5128 u102 102) u106 106),(R u110 (R u78 Z698 78) 110),(R u110 (R u78 Z698 78) 110)⟩,⟨(R u78 Z1534 78),(R (R Z5658 u102 102) u103 103),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2635,Z6546,Z2635,Z2635⟩,⟨Z3620,Z7402,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3859,Z7650,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1004 68),(R (R (R Z5272 u23 23) u87 87) u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1828 4),(R Z5775 u106 106),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2820 53),Z6911,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R (R (R Z333 u79 79) u87 87) u103 103),(R (R Z4252 u23 23) u87 87),(R (R (R Z333 u79 79) u87 87) u103 103),(R (R (R Z333 u79 79) u87 87) u103 103)⟩,⟨(R u121 Z1270 121),(R (R Z5380 u106 106) u126 126),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2189,Z6018,Z2189,Z2189⟩,⟨Z3024,Z7038,Z3024,Z3024⟩⟩,⟨⟨(R u4 Z551 4),(R Z4684 u124 124),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1398,(R (R Z5506 u124 124) u126 126),Z1398,Z1398⟩,⟨(R u112 Z2486 112),Z6316,(R u112 Z2486 112),(R u112 Z2486 112)⟩,⟨Z3380,Z7254,Z3380,Z3380⟩⟩,⟨⟨(R u15 Z720 15),(R Z5167 u109 109),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R (R Z1601 u87 87) u96 96),(R (R Z5678 u102 102) u126 126),(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨Z2671,Z6622,Z2671,Z2671⟩,⟨Z3675,Z7435,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3883,Z7694,(R u4 Z156 4)⟩,⟨(R u117 Z1067 117),(R (R (R Z5291 u23 23) u87 87) u109 109),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1864 68),(R (R Z5794 u109 109) u126 126),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2897,Z6934,Z2897,Z2897⟩⟩,⟨⟨(R u68 Z371 68),Z4417,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1312 u58 58),(R Z5412 u124 124),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2224,Z6082,Z2224,Z2224⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7117 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4732 u126 126),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z5537 u103 103),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6410,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3491,Z7295,Z3491,Z3491⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5205 u23 23) u87 87) u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R u32 Z1630 32) u64 64),(R (R Z5702 u102 102) u124 124),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2715,(R Z6706 u64 64),Z2715,Z2715⟩,⟨Z3719,Z7468,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3776,Z7522,(R u1 Z12 1)⟩,⟨Z913,(R (R Z5229 u23 23) u87 87),Z913,Z913⟩,⟨Z1735,(R (R (R Z5730 u103 103) u109 109) u126 126),Z1735,Z1735⟩,⟨(R u117 Z2742 117),(R Z6792 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u1 Z180 1),(R (R (R Z4206 u23 23) u87 87) u102 102),Z7756,(R u1 Z180 1)⟩,⟨Z1125,Z5318,Z1125,Z1125⟩,⟨Z2003,(R Z5858 u126 126),Z2003,Z2003⟩,⟨(R (R u57 Z2929 57) u58 58),Z6972,(R (R u57 Z2929 57) u58 58),(R (R u57 Z2929 57) u58 58)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4556 u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1355,(R Z5453 u102 102),Z1355,Z1355⟩,⟨(R Z2268 u48 48),Z6202,(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨Z3256,Z7183,Z3256,Z3256⟩⟩,⟨⟨(R u78 Z686 78),Z5087,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u32 Z1502 32),(R Z5565 u109 109),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2606,Z6498,Z2606,Z2606⟩,⟨Z3591,(R Z7361 u64 64),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3828,Z7620,(R u65 Z30 65)⟩,⟨(R u4 Z973 4),(R (R (R (R Z5258 u23 23) u87 87) u103 103) u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1790,(R Z5756 u106 106),Z1790,Z1790⟩,⟨(R u53 Z2761 53),Z6890,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z251,(R (R Z4236 u23 23) u87 87),Z7824,Z251⟩,⟨(R (R Z1232 u87 87) u96 96),(R (R Z5360 u102 102) u124 124),(R (R Z1232 u87 87) u96 96),(R (R Z1232 u87 87) u96 96)⟩,⟨(R u57 Z2095 57),Z5962,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),Z7016,(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z517,(R Z4612 u124 124),Z517,Z517⟩,⟨Z1385,(R Z5483 u109 109),Z1385,Z1385⟩,⟨Z2418,Z6274,Z2418,Z2418⟩,⟨Z3341,Z7227,Z3341,Z3341⟩⟩,⟨⟨(R u15 Z708 15),(R (R Z5138 u103 103) u106 106),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u32 Z1554 32),(R (R Z5662 u102 102) u103 103),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2648,Z6562,Z2648,Z2648⟩,⟨Z3633,Z7420,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3866,(R Z7666 u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1012 68),(R (R (R Z5276 u23 23) u87 87) u106 106),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1836 4),(R Z5779 u106 106),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2859,(R Z6916 u64 64),Z2859,Z2859⟩⟩,⟨⟨(R u4 Z340 4),(R Z4308 u126 126),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u121 Z1279 121),(R Z5388 u126 126),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2195,Z6034,Z2195,Z2195⟩,⟨(R u121 Z3039 121),Z7065,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u4 Z560 4),Z4696,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u32 Z1407 32),(R (R Z5522 u102 102) u106 106),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u112 Z2490 112),Z6338,(R u112 Z2490 112),(R u112 Z2490 112)⟩,⟨Z3415,Z7262,Z3415,Z3415⟩⟩,⟨⟨(R u15 Z724 15),(R Z5171 u109 109),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R u32 Z1607 32),(R (R (R Z5684 u102 102) u109 109) u124 124),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2680,Z6642,Z2680,Z2680⟩,⟨Z3684,Z7441,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3914,(R Z7704 u64 64),(R u68 Z161 68)⟩,⟨Z1079,(R (R (R Z5301 u23 23) u87 87) u126 126),Z1079,Z1079⟩,⟨(R u53 Z1879 53),(R (R Z5814 u124 124) u126 126),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2901,Z6939,Z2901,Z2901⟩⟩,⟨⟨(R u68 Z378 68),(R Z4480 u102 102),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1325,(R Z5417 u126 126),Z1325,Z1325⟩,⟨Z2233,(R Z6100 u64 64),Z2233,Z2233⟩,⟨(R (R (R Z3179 u46 46) u58 58) u64 64),(R Z7127 u64 64),(R (R (R Z3179 u46 46) u58 58) u64 64),(R (R (R Z3179 u46 46) u58 58) u64 64)⟩⟩,⟨⟨Z599,(R (R (R Z5061 u23 23) u87 87) u102 102),Z599,Z599⟩,⟨Z1469,(R Z5541 u103 103),Z1469,Z1469⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6442,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3500,Z7302,Z3500,Z3500⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5210 u23 23) u87 87) u102 102),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u1 Z1663 1),(R (R Z5706 u102 102) u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2721 53),Z6721,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3725,Z7476,Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3783,Z7554,(R u1 Z17 1)⟩,⟨Z917,(R (R (R Z5233 u23 23) u87 87) u126 126),Z917,Z917⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5742 u103 103),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u117 Z2748 117),Z6820,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z206 65),(R (R (R Z4211 u23 23) u87 87) u103 103),(R Z7767 u64 64),(R u65 Z206 65)⟩,⟨Z1182,(R Z5328 u102 102),Z1182,Z1182⟩,⟨Z2046,(R Z5862 u126 126),Z2046,Z2046⟩,⟨(R u121 Z2933 121),Z6982,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z440,(R (R Z4579 u106 106) u124 124),Z440,Z440⟩,⟨Z1366,(R (R Z5461 u103 103) u124 124),Z1366,Z1366⟩,⟨(R Z2316 u46 46),Z6222,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3260,Z7190,Z3260,Z3260⟩⟩,⟨⟨(R u78 Z690 78),(R Z5103 u102 102),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1509,(R Z5582 u126 126),Z1509,Z1509⟩,⟨Z2610,Z6521,Z2610,Z2610⟩,⟨Z3601,(R Z7382 u64 64),Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3835,Z7640,(R u65 Z34 65)⟩,⟨(R u4 Z982 4),(R (R (R Z5263 u23 23) u87 87) u103 103),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1814 u103 103),(R Z5760 u106 106),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u117 Z2783 117),(R Z6900 u64 64),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u78 Z268 78),(R (R Z4240 u23 23) u87 87),Z7834,(R u78 Z268 78)⟩,⟨(R u57 Z1239 57),(R (R Z5365 u103 103) u109 109),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2125 121),Z5978,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3002 57),Z7024,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z535,(R (R Z4643 u109 109) u126 126),Z535,Z535⟩,⟨Z1389,(R Z5487 u109 109),Z1389,Z1389⟩,⟨(R Z2422 u48 48),Z6294,(R Z2422 u48 48),(R Z2422 u48 48)⟩,⟨Z3355,(R Z7237 u64 64),Z3355,Z3355⟩⟩,⟨⟨(R u15 Z712 15),(R Z5147 u103 103),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R u32 Z1560 32),(R (R Z5668 u102 102) u106 106),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2660,Z6582,Z2660,Z2660⟩,⟨Z3642,Z7425,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3875,(R Z7677 u64 64),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1023,(R (R Z5281 u23 23) u87 87),Z1023,Z1023⟩,⟨(R u68 Z1851 68),(R (R Z5783 u106 106) u124 124),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R Z2880 u64 64),Z6920,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z347 4),Z4312,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1294,(R Z5396 u109 109),Z1294,Z1294⟩,⟨Z2207,Z6054,Z2207,Z2207⟩,⟨Z3062,Z7072,Z3062,Z3062⟩⟩,⟨⟨(R u4 Z566 4),Z4707,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1418,(R Z5527 u102 102),Z1418,Z1418⟩,⟨(R u112 (R u110 Z2494 110) 112),Z6350,(R u112 (R u110 Z2494 110) 112),(R u112 (R u110 Z2494 110) 112)⟩,⟨Z3422,Z7275,Z3422,Z3422⟩⟩,⟨⟨Z758,(R (R Z5193 u23 23) u87 87),Z758,Z758⟩,⟨(R u32 Z1612 32),(R Z5694 u102 102),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2689,Z6666,Z2689,Z2689⟩,⟨Z3692,Z7450,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4167,Z7715,(R u68 Z165 68)⟩,⟨Z1090,(R (R (R Z5305 u23 23) u87 87) u126 126),Z1090,Z1090⟩,⟨Z1940,(R Z5827 u109 109),Z1940,Z1940⟩,⟨Z2905,Z6944,Z2905,Z2905⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4516 u103 103) u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1330,(R Z5423 u109 109),Z1330,Z1330⟩,⟨Z2237,Z6122,Z2237,Z2237⟩,⟨(R (R Z3183 u46 46) u58 58),(R Z7144 u64 64),(R (R Z3183 u46 46) u58 58),(R (R Z3183 u46 46) u58 58)⟩⟩,⟨⟨Z618,(R (R (R Z5065 u23 23) u87 87) u109 109),Z618,Z618⟩,⟨Z1473,(R Z5547 u106 106),Z1473,Z1473⟩,⟨Z2560,Z6454,Z2560,Z2560⟩,⟨Z3517,Z7309,Z3517,Z3517⟩⟩,⟨⟨Z877,(R (R (R Z5214 u23 23) u87 87) u109 109),Z877,Z877⟩,⟨(R u65 Z1694 65),(R (R Z5713 u103 103) u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u53 Z2726 53),Z6733,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3732,Z7481,Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3789,Z7568,(R u65 Z22 65)⟩,⟨Z941,(R (R (R Z5249 u23 23) u87 87) u102 102),Z941,Z941⟩,⟨Z1765,(R (R Z5747 u103 103) u124 124),Z1765,Z1765⟩,⟨Z2753,Z6839,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4220 u23 23) u87 87),(R Z7786 u64 64),(R u65 Z213 65)⟩,⟨(R u32 Z1197 32),(R Z5332 u109 109),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R Z2056 u48 48),(R Z5867 u124 124),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u121 Z2937 121),Z6992,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z464,(R Z4586 u106 106),Z464,Z464⟩,⟨Z1374,(R (R Z5465 u106 106) u109 109),Z1374,Z1374⟩,⟨Z2321,Z6236,Z2321,Z2321⟩,⟨(R (R (R Z3312 u96 96) u124 124) u126 126),Z7197,(R (R (R Z3312 u96 96) u124 124) u126 126),(R (R (R Z3312 u96 96) u124 124) u126 126)⟩⟩,⟨⟨(R u110 (R u78 Z694 78) 110),(R Z5112 u124 124),(R u110 (R u78 Z694 78) 110),(R u110 (R u78 Z694 78) 110)⟩,⟨Z1518,(R (R (R Z5653 u102 102) u103 103) u106 106),Z1518,Z1518⟩,⟨Z2620,(R Z6531 u64 64),Z2620,Z2620⟩,⟨Z3614,(R Z7396 u64 64),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3841,Z7645,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z989 4),(R (R (R Z5267 u23 23) u87 87) u103 103),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1818,(R (R (R Z5765 u106 106) u109 109) u124 124),Z1818,Z1818⟩,⟨(R u53 Z2808 53),Z6906,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R Z304 u23 23),(R (R (R Z4246 u23 23) u87 87) u126 126),(R Z7842 u64 64),(R Z304 u23 23)⟩,⟨(R u57 Z1250 57),(R Z5372 u103 103),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5990,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u57 Z3012 57),(R Z7030 u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R Z544 u79 79),Z4676,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1393,(R Z5501 u126 126),Z1393,Z1393⟩,⟨(R u112 (R u110 Z2482 110) 112),Z6306,(R u112 (R u110 Z2482 110) 112),(R u112 (R u110 Z2482 110) 112)⟩,⟨Z3373,Z7243,Z3373,Z3373⟩⟩,⟨⟨(R u15 Z716 15),(R Z5156 u106 106),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u15 Z1569 15),(R (R Z5672 u102 102) u109 109),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2665,Z6602,Z2665,Z2665⟩,⟨Z3649,Z7429,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3879,(R Z7687 u64 64),(R u4 Z147 4)⟩,⟨(R Z1044 u23 23),(R (R (R Z5287 u23 23) u87 87) u109 109),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R u68 Z1859 68),(R (R Z5787 u106 106) u124 124),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2893,Z6927,Z2893,Z2893⟩⟩,⟨⟨(R u68 Z361 68),Z4366,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1302,(R Z5406 u126 126),Z1302,Z1302⟩,⟨Z2219,Z6066,Z2219,Z2219⟩,⟨(R (R Z3075 u58 58) u64 64),Z7079,(R (R Z3075 u58 58) u64 64),(R (R Z3075 u58 58) u64 64)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4724 u124 124) u126 126),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R Z1442 u96 96) u124 124),(R Z5531 u102 102),(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨(R u112 Z2498 112),Z6370,(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨Z3477,Z7284,Z3477,Z3477⟩⟩,⟨⟨(R u112 (R u78 Z799 78) 112),(R (R Z5199 u23 23) u87 87),(R u112 (R u78 Z799 78) 112),(R u112 (R u78 Z799 78) 112)⟩,⟨(R u32 Z1620 32),(R Z5698 u102 102),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2698,Z6682,Z2698,Z2698⟩,⟨Z3712,Z7458,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4186,Z7724,(R u68 Z169 68)⟩,⟨Z1103,(R (R Z5309 u23 23) u87 87),Z1103,Z1103⟩,⟨(R Z1950 u46 46),(R (R Z5833 u109 109) u126 126),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2909,Z6956,Z2909,Z2909⟩⟩,⟨⟨(R u1 Z398 1),(R Z4538 u103 103),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1337,(R (R Z5443 u102 102) u103 103),Z1337,Z1337⟩,⟨Z2241,Z6138,Z2241,Z2241⟩,⟨(R Z3233 u64 64),Z7164,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R (R (R Z5070 u23 23) u87 87) u124 124),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨Z1487,(R Z5551 u109 109),Z1487,Z1487⟩,⟨(R Z2581 u58 58),Z6474,(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3563,Z7334,Z3563,Z3563⟩⟩,⟨⟨Z887,(R (R (R Z5219 u23 23) u87 87) u124 124),Z887,Z887⟩,⟨Z1706,(R (R Z5717 u103 103) u109 109),Z1706,Z1706⟩,⟨(R u53 Z2731 53),Z6761,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3738,(R Z7488 u64 64),Z3738,Z3738⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30717 ok30717)
