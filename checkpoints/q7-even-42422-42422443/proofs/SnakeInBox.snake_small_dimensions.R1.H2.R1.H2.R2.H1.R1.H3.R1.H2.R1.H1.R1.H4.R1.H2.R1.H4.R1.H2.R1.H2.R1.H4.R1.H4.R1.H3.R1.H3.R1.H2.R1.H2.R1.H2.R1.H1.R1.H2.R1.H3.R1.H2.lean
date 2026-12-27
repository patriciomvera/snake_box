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
private def s39551 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3359055) (lf 855771900197208086) (lf 90119)) (node (lf 125906229436579) (lf 139647037456508) (lf 125906229436579) (lf 125906229436579)) (node (lf 14161584323) (lf 9372026955618059157562) (lf 14161584323) (lf 14161584323)) (node (lf 1049465172316979368) (lf 1022439171941974048) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1646761) (lf 3506547) (lf 1153035864151556122) (lf 1646761)) (node (lf 103915728511141) (lf 94566053789740) (lf 103915728511141) (lf 103915728511141)) (node (lf 44535388872717) (lf 126450683035726) (lf 44535388872717) (lf 44535388872717)) (node (lf 141303419363505) (lf 124809066823768) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 3422773267) (lf 1144013270459334708) (lf 855787294299750436) (lf 3422773267)) (node (lf 33538930286613) (lf 963869284625989684) (lf 33538930286613) (lf 33538930286613)) (node (lf 135804653068439) (lf 1144031961552978006) (lf 135804653068439) (lf 135804653068439)) (node (lf 13872496543862660726840) (lf 936853185493598220) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 102264984453258) (lf 8322187269) (lf 1153029269363392572) (lf 102264984453258)) (node (lf 94300641405253634983526424) (lf 100063611928630) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 811075) (lf 124807321600014) (lf 811075) (lf 811075)) (node (lf 3408159) (lf 1153022669206519822) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1597575) (lf 3408215) (lf 7305739397988488773654) (lf 1597575)) (node (lf 1035920284480454790) (lf 8412535047308448284716) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 125907571876035) (lf 126450682986572) (lf 125907571876035) (lf 125907571876035)) (node (lf 1958125) (lf 936839988602601510) (lf 1958125) (lf 1958125))) (node (node (lf 13624369291) (lf 3473789) (lf 855780696961450016) (lf 13624369291)) (node (lf 2886000655) (lf 1144008871808827436) (lf 2886000655) (lf 2886000655)) (node (lf 62127843434513) (lf 1144046255204073550) (lf 62127843434513) (lf 62127843434513)) (node (lf 9445818464106941382832) (lf 140752723689542) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 12147925139) (lf 102263642095674) (lf 1153030367398641702) (lf 12147925139)) (node (lf 134702322458773) (lf 1080962874669400116) (lf 134702322458773) (lf 134702322458773)) (node (lf 12691900403601495359512) (lf 139646433460314) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 1720444884832141422) (lf 6936651389728249266190) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 1548449) (lf 117656804884566) (lf 8560289158177139441734) (lf 1548449)) (node (lf 11585104749883086422042) (lf 1144014369366966326) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 134705812644005) (lf 1022413882368851988) (lf 134705812644005) (lf 134705812644005)) (node (lf 3408175) (lf 8191327224318187470862) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1613957) (lf 3514795) (lf 8191291199919214952470) (lf 1613957)) (node (lf 11879653543) (lf 94563637755948) (lf 11879653543) (lf 11879653543)) (node (lf 8486466154191170060422) (lf 8322236492) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7584194605) (lf 936845487771353136) (lf 7584194605) (lf 7584194605))) (node (node (lf 79174434898054) (lf 94566926204972) (lf 7231970441589584003104) (lf 79174434898054)) (node (lf 132503030833321) (lf 8412553066105004310580) (lf 132503030833321) (lf 132503030833321)) (node (lf 6107586579) (lf 139646433181780) (lf 6107586579) (lf 6107586579)) (node (lf 2023603) (lf 7674485122781442850828) (lf 2023603) (lf 2023603))) (node (node (lf 963870386017198214) (lf 8926462028) (lf 972881984928546864) (lf 963870386017198214)) (node (lf 105015777091751) (lf 963870381587398710) (lf 105015777091751) (lf 105015777091751)) (node (lf 6376087631) (lf 131949717815408) (lf 6376087631) (lf 6376087631)) (node (lf 17249059056) (lf 7969687072256372719630) (lf 17249059056) (lf 17249059056))) (node (node (lf 1288081172622163982) (lf 125353252028516) (lf 1288081172622163982) (lf 1288081172622163982)) (node (lf 68723570860077) (lf 1080966172667134010) (lf 68723570860077) (lf 68723570860077)) (node (lf 135805324288199) (lf 1022435872735952918) (lf 135805324288199) (lf 135805324288199)) (node (lf 3391803) (lf 7969714097152671875092) (lf 3391803) (lf 3391803)))) (node (node (node (lf 598057) (lf 3441003) (lf 1153012774407028762) (lf 598057)) (node (lf 3959775243) (lf 94564040474668) (lf 3959775243) (lf 3959775243)) (node (lf 14564270279) (lf 139646433460300) (lf 14564270279) (lf 14564270279)) (node (lf 7449927759) (lf 1044959920468590648) (lf 7449927759) (lf 7449927759))) (node (node (lf 10805715087) (lf 98964972617780) (lf 1153035864554209312) (lf 10805715087)) (node (lf 3959840803) (lf 1035926877187457076) (lf 3959840803) (lf 3959840803)) (node (lf 52232775720983) (lf 1026938369496268886) (lf 52232775720983) (lf 52232775720983)) (node (lf 7986798679) (lf 8191075021639542636556) (lf 7986798679) (lf 7986798679))) (node (node (lf 14563877015) (lf 8322138119) (lf 972881985465417784) (lf 14563877015)) (node (lf 9076626847213796245654) (lf 963870381587464246) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 17248805073) (lf 1022424876948422668) (lf 17248805073) (lf 17248805073)) (node (lf 3326217) (lf 8191093037137563779086) (lf 3326217) (lf 3326217))) (node (node (lf 12013838499) (lf 131949449314309) (lf 12013838499) (lf 12013838499)) (node (lf 17047216310) (lf 963872582892437562) (lf 17047216310) (lf 17047216310)) (node (lf 66527500738633) (lf 1022439171539320858) (lf 66527500738633) (lf 66527500738633)) (node (lf 3178821) (lf 140750240251924) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 548875) (lf 3490127) (lf 1153009475603660822) (lf 548875)) (node (lf 8412490009117514285188) (lf 810742496161595436) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8338874188302428700867) (lf 5637783628) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 893027) (lf 1022413883442593828) (lf 893027) (lf 893027))) (node (node (lf 1812045835) (lf 3408249) (lf 1153049058291286042) (lf 1812045835)) (node (lf 103915460010125) (lf 8855464070661142249516) (lf 103915460010125) (lf 103915460010125)) (node (lf 52232238784583) (lf 139646433181774) (lf 52232238784583) (lf 52232238784583)) (node (lf 132507057856689) (lf 17181728958) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 14161191059) (lf 1080963975053443126) (lf 8191327236412815376420) (lf 14161191059)) (node (lf 11363464596172608782356) (lf 98964100300852) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 9076798002144061571222) (lf 125352379449434) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1007707) (lf 5534689832924518449166) (lf 1007707) (lf 1007707))) (node (node (lf 1319067) (lf 139646433132549) (lf 8560289152679581302844) (lf 1319067)) (node (lf 101717040857256) (lf 8855464076158700388406) (lf 101717040857256) (lf 101717040857256)) (node (lf 1859779) (lf 1022431474152505358) (lf 1859779) (lf 1859779)) (node (lf 3195173) (lf 8560136005003482988558) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1335443) (lf 3539287) (lf 855787293360226326) (lf 1335443)) (node (lf 1384489) (lf 9371765739143089799212) (lf 1384489) (lf 1384489)) (node (lf 125357748953220) (lf 139646433132620) (lf 125357748953220) (lf 125357748953220)) (node (lf 1958115) (lf 140748629237798) (lf 1958115) (lf 1958115))) (node (node (lf 9887797105876965343236) (lf 3383707) (lf 7969786161343779700768) (lf 9887797105876965343236)) (node (lf 1360147563826954254) (lf 819754093865517108) (lf 1360147563826954254) (lf 1360147563826954254)) (node (lf 12396716465226540187664) (lf 117653784674388) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 974899) (lf 140751447810128) (lf 974899) (lf 974899))) (node (node (lf 5838675991) (lf 1144016568994218042) (lf 855785096081768496) (lf 5838675991)) (node (lf 9002839869819446395028) (lf 1144013269855338548) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311374549144) (lf 9371981942711529554020) (lf 119311374549144) (lf 119311374549144)) (node (lf 141304358953151) (lf 7674521152677973508110) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 1548429) (lf 8053800965) (lf 1153043564356943952) (lf 1548429)) (node (lf 105015911211163) (lf 102260621803578) (lf 105015911211163) (lf 105015911211163)) (node (lf 9003074085041039229092) (lf 1022424877485293588) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3195187) (lf 1153049057485979662) (lf 3195187) (lf 3195187)))) (node (node (node (lf 581639) (lf 3457381) (lf 8560289131788860375062) (lf 581639)) (node (lf 12416524453) (lf 94566053675052) (lf 12416524453) (lf 12416524453)) (node (lf 4899528773) (lf 125352379449420) (lf 4899528773) (lf 4899528773)) (node (lf 8389501005) (lf 1044959919931719728) (lf 8389501005) (lf 8389501005))) (node (node (lf 1187857) (lf 1080958477495304236) (lf 882809991307231264) (lf 1187857)) (node (lf 1080961228892078224) (lf 9371783757939645825076) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 48933972369477) (lf 125352647884884) (lf 48933972369477) (lf 48933972369477)) (node (lf 1728691) (lf 6051198665889813790732) (lf 1728691) (lf 1728691))) (node (node (lf 2214797335) (lf 139646433067015) (lf 1153030368069730352) (lf 2214797335)) (node (lf 135802102669479) (lf 1080963973643862070) (lf 135802102669479) (lf 135802102669479)) (node (lf 8523604055) (lf 124807724097604) (lf 8523604055) (lf 8523604055)) (node (lf 3260675) (lf 6493974567954688507918) (lf 3260675) (lf 3260675))) (node (node (lf 270361) (lf 1144039658134208517) (lf 270361) (lf 270361)) (node (lf 68723570810925) (lf 963872580610719802) (lf 68723570810925) (lf 68723570810925)) (node (lf 135805189808295) (lf 1022405086678351898) (lf 135805189808295) (lf 135805189808295)) (node (lf 3522875) (lf 7674638249566820237332) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1253511) (lf 3285391) (lf 8191147086930162090010) (lf 1253511)) (node (lf 12550758563) (lf 94566322176044) (lf 12550758563) (lf 12550758563)) (node (lf 15638012101) (lf 131948912214094) (lf 15638012101) (lf 15638012101)) (node (lf 909391) (lf 104466221916220) (lf 909391) (lf 909391))) (node (node (lf 11879456909) (lf 98964972716084) (lf 8560289137286418513952) (lf 11879456909)) (node (lf 12550840499) (lf 1144013269854961716) (lf 12550840499) (lf 12550840499)) (node (lf 103367511432038939215151174) (lf 117656066408534) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17114783959) (lf 1153011673955860492) (lf 17114783959) (lf 17114783959))) (node (node (lf 12416458905) (lf 139647037456462) (lf 7969885253729721565240) (lf 12416458905)) (node (lf 3825655861) (lf 100063611879478) (lf 3825655861) (lf 3825655861)) (node (lf 2105561) (lf 1044959917515800588) (lf 2105561) (lf 2105561)) (node (lf 3293453) (lf 7674593210272011567118) (lf 3293453) (lf 3293453))) (node (node (lf 1351717) (lf 131949717749767) (lf 1351717) (lf 1351717)) (node (lf 3825606689) (lf 1080966172667232314) (lf 3825606689) (lf 3825606689)) (node (lf 108807456308923179341512744) (lf 792721501991600160) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3342661) (lf 1153049057888632852) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260753) (lf 1153012774138593302) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 810742499248603180) (lf 1368103) (lf 1368103)) (node (lf 55531042021443) (lf 126450682937420) (lf 55531042021443) (lf 55531042021443)) (node (lf 909411) (lf 936838889090973732) (lf 909411) (lf 909411))) (node (node (lf 9597722763) (lf 3506553) (lf 7674584212968361459744) (lf 9597722763)) (node (lf 8707709976289488486540) (lf 8855473077860397006892) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 52232104501263) (lf 125352647884878) (lf 52232104501263) (lf 52232104501263)) (node (lf 141303419314385) (lf 1022435875822960708) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 12013756563) (lf 1144014369970962486) (lf 1153018272770555942) (lf 12013756563)) (node (lf 103916265447589) (lf 8855464075059188760628) (lf 103916265447589) (lf 103916265447589)) (node (lf 1777753) (lf 126451891093594) (lf 1777753) (lf 1777753)) (node (lf 208915598884972) (lf 6936642382528994508814) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 12684845197) (lf 117656804606038) (lf 140752388079710) (lf 12684845197)) (node (lf 101716906541208) (lf 1035927977907241014) (lf 101716906541208) (lf 101716906541208)) (node (lf 59930430971941) (lf 1044959917650018318) (lf 59930430971941) (lf 59930430971941)) (node (lf 3162407) (lf 1153029266276384782) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1089541) (lf 3359067) (lf 972881983183716374) (lf 1089541)) (node (lf 7046766631) (lf 7896044227642150830124) (lf 7046766631) (lf 7046766631)) (node (lf 98530627489893313900199942) (lf 1080981565829988428) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1859755) (lf 1022420481317765168) (lf 1859755) (lf 1859755))) (node (node (lf 11610988683) (lf 3506559) (lf 855785095008026656) (lf 11610988683)) (node (lf 7583703085) (lf 819754096281436212) (lf 7583703085) (lf 7583703085)) (node (lf 131955422724240) (lf 117655797940308) (lf 131955422724240) (lf 131955422724240)) (node (lf 13651140118577370775602) (lf 140751984681048) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 84023517546404981246148614) (lf 5637767175) (lf 855787295105056816) (lf 84023517546404981246148614)) (node (lf 31339772796967) (lf 837769592289312822) (lf 31339772796967) (lf 31339772796967)) (node (lf 12765696389844702937114) (lf 1144039658134372452) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 140204310257855) (lf 1153003977508569102) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 6375612443) (lf 8322236423) (lf 6375612443) (lf 6375612443)) (node (lf 9224218816401005428890) (lf 102262635069498) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1892455) (lf 1044959918052671508) (lf 1892455) (lf 1892455)) (node (lf 3424565) (lf 6789095454835348815892) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1630343) (lf 3424615) (lf 6789122479731647971354) (lf 1630343)) (node (lf 15637881001) (lf 963864884029276204) (lf 15637881001) (lf 15637881001)) (node (lf 5436416069) (lf 126451891093580) (lf 5436416069) (lf 5436416069)) (node (lf 16175177901) (lf 1022420481854636088) (lf 16175177901) (lf 16175177901))) (node (node (lf 5435957263) (lf 94566926483500) (lf 140750240350240) (lf 5435957263)) (node (lf 1466419) (lf 98962086920244) (lf 1466419) (lf 1466419)) (node (lf 1531272257522515988) (lf 126452159529044) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2023543) (lf 5903633720499123699724) (lf 2023543) (lf 2023543))) (node (node (lf 3825410069) (lf 117656804573262) (lf 1153040263674527792) (lf 3825410069)) (node (lf 100617327796375) (lf 100061195911222) (lf 100617327796375) (lf 100617327796375)) (node (lf 17047478486) (lf 1022401787203895308) (lf 17047478486) (lf 17047478486)) (node (lf 3514795) (lf 7305631307199385174030) (lf 3514795) (lf 3514795))) (node (node (lf 1335331) (lf 1080990363466727526) (lf 1335331) (lf 1335331)) (node (lf 12685107373) (lf 1080966172667183162) (lf 12685107373) (lf 12685107373)) (node (lf 9076870067985174806694) (lf 828747000475746330) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3350935) (lf 855785094202720276) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1253509) (lf 3457393) (lf 8191183115727181119514) (lf 1253509)) (node (lf 24741897609229) (lf 8486466138791496826924) (lf 24741897609229) (lf 24741897609229)) (node (lf 8560262142083443769540) (lf 117653784674382) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1974385) (lf 1022435875286089788) (lf 1974385) (lf 1974385))) (node (node (lf 14027202705) (lf 1080962874132037637) (lf 6789194542823244169252) (lf 14027202705)) (node (lf 12282388627) (lf 1080962874132299828) (lf 12282388627) (lf 12282388627)) (node (lf 122610110881991) (lf 1026938370838528086) (lf 122610110881991) (lf 122610110881991)) (node (lf 16577650871) (lf 7674638245168773726220) (lf 16577650871) (lf 16577650871))) (node (node (lf 1269787) (lf 117656804573268) (lf 1153035866164822072) (lf 1269787)) (node (lf 3825655833) (lf 8412679167994082541622) (lf 3825655833) (lf 3825655833)) (node (lf 2105505) (lf 1022399588314824718) (lf 2105505) (lf 2105505)) (node (lf 3227925) (lf 6936768483318561112078) (lf 3227925) (lf 3227925))) (node (node (lf 55528894308389) (lf 8322482183) (lf 55528894308389) (lf 55528894308389)) (node (lf 175925618933792) (lf 8486529196882861523002) (lf 175925618933792) (lf 175925618933792)) (node (lf 132506789404901) (lf 1022420480244023328) (lf 132506789404901) (lf 132506789404901)) (node (lf 3260743) (lf 6936669408524805292054) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1597573) (lf 3424597) (lf 8191147084731138834454) (lf 1597573)) (node (lf 6912663591) (lf 819749695416352812) (lf 6912663591) (lf 6912663591)) (node (lf 97926090784102505085681668) (lf 139646433083468) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 811083) (lf 1022418281623388198) (lf 811083) (lf 811083))) (node (node (lf 10403045515) (lf 3375485) (lf 8560036935707285307424) (lf 10403045515)) (node (lf 3288686607) (lf 1080958476891324460) (lf 3288686607) (lf 3288686607)) (node (lf 100949364644899552838074382) (lf 126452159529038) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 9445818464107210014928) (lf 1022431477910601798) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 10182836929063844724740) (lf 1026922978548154426) (lf 8560118003799113007142) (lf 10182836929063844724740)) (node (lf 134702591025317) (lf 8855473082258443518004) (lf 134702591025317) (lf 134702591025317)) (node (lf 66526426865737) (lf 131949717749850) (lf 66526426865737) (lf 66526426865737)) (node (lf 1711436586065690684) (lf 5682272792713718054926) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 12684894357) (lf 1080981567373705302) (lf 1153043563551637572) (lf 12684894357)) (node (lf 11585104750433446281258) (lf 1080963974449463350) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 13134568224772871192612) (lf 140754333843470) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3440941) (lf 1153030365788028942) (lf 3440941) (lf 3440941)))) (node (node (node (lf 565253) (lf 3490139) (lf 1153029266813255702) (lf 565253)) (node (lf 3825606697) (lf 837764096744439852) (lf 3825606697) (lf 3825606697)) (node (lf 127008023060679) (lf 125351037190220) (lf 127008023060679) (lf 127008023060679)) (node (lf 1941613) (lf 1022424879364341808) (lf 1941613) (lf 1941613))) (node (node (lf 139279) (lf 837764097616855084) (lf 8191183119025716002848) (lf 139279)) (node (lf 62125695672361) (lf 837768491972378676) (lf 62125695672361) (lf 62125695672361)) (node (lf 5704933443) (lf 126450683035732) (lf 5704933443) (lf 5704933443)) (node (lf 2007251) (lf 140753059471464) (lf 2007251) (lf 2007251))) (node (node (lf 118209782145171) (lf 125351037075463) (lf 7969840213335401267248) (lf 118209782145171)) (node (lf 11437512781245968695318) (lf 837769594571014198) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 52232909938767) (lf 9372026979807314968678) (lf 52232909938767) (lf 52232909938767)) (node (lf 9445881521099733975230) (lf 6493947546356924235790) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1812127759) (lf 139647037456474) (lf 1812127759) (lf 1812127759)) (node (lf 4094124077) (lf 963872580610670650) (lf 4094124077) (lf 4094124077)) (node (lf 108203214782563847118798918) (lf 1022420479572934678) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3473719) (lf 6789122476433113088020) (lf 3473719) (lf 3473719)))) (node (node (node (lf 335889) (lf 3260777) (lf 8560009910810986151962) (lf 335889)) (node (lf 352291) (lf 94566053691436) (lf 352291) (lf 352291)) (node (lf 7047094345) (lf 131949717749836) (lf 7047094345) (lf 7047094345)) (node (lf 8523751535) (lf 936849884207251512) (lf 8523751535) (lf 8523751535))) (node (node (lf 3288604689) (lf 1144008872412823596) (lf 1153030366995988512) (lf 3288604689)) (node (lf 3557187603) (lf 98964368621620) (lf 3557187603) (lf 3557187603)) (node (lf 48934106587207) (lf 1144046255204073556) (lf 48934106587207) (lf 48934106587207)) (node (lf 8121147447) (lf 6051252709085342334988) (lf 8121147447) (lf 8121147447))) (node (node (lf 5973155865) (lf 131950455947342) (lf 7231970454783723536440) (lf 5973155865)) (node (lf 135801968320663) (lf 1080963973643878454) (lf 135801968320663) (lf 135801968320663)) (node (lf 1826977) (lf 1022413881831981068) (lf 1826977) (lf 1826977)) (node (lf 3211529) (lf 8560009904213916385294) (lf 3211529) (lf 3211529))) (node (node (lf 3422871587) (lf 1144040757645852677) (lf 3422871587) (lf 3422871587)) (node (lf 12819316918) (lf 963872580879171642) (lf 12819316918) (lf 12819316918)) (node (lf 66528037642343) (lf 138001461231642) (lf 66528037642343) (lf 66528037642343)) (node (lf 3473729) (lf 7969840197942238478356) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1384593) (lf 3359091) (lf 1153024869035114522) (lf 1384593)) (node (lf 33538124849165) (lf 9371909854331165917228) (lf 33538124849165) (lf 33538124849165)) (node (lf 6107553867) (lf 117655797940302) (lf 6107553867) (lf 6107553867)) (node (lf 13577312605488510992432) (lf 140752723607612) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1812111379) (lf 98964972994612) (lf 7674638258362913259556) (lf 1812111379)) (node (lf 31339638579221) (lf 963869282344288308) (lf 31339638579221) (lf 31339638579221)) (node (lf 135804250415255) (lf 1035945570361720918) (lf 135804250415255) (lf 135804250415255)) (node (lf 66527500640313) (lf 1153022669072302092) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 50031738707987) (lf 131948912214021) (lf 1153049060304551992) (lf 50031738707987)) (node (lf 66524279119913) (lf 963870384137617462) (lf 66524279119913) (lf 66524279119913)) (node (lf 17248690337) (lf 1022413881966198798) (lf 17248690337) (lf 17248690337)) (node (lf 3162391) (lf 1153018271159943182) (lf 3162391) (lf 3162391))) (node (node (lf 88255274414891845003001860) (lf 139647037456504) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5033730115) (lf 9371972912422530613306) (lf 5033730115) (lf 5033730115)) (node (lf 132506789388457) (lf 138001461280800) (lf 132506789388457) (lf 132506789388457)) (node (lf 3391821) (lf 1153006177068728342) (lf 3391821) (lf 3391821)))))) (node (node (node (node (node (lf 155655) (lf 3408207) (lf 7969714098252183502870) (lf 155655)) (node (lf 99517413531813) (lf 6715425585324827770924) (lf 99517413531813) (lf 99517413531813)) (node (lf 13624729795) (lf 102262903865402) (lf 13624729795) (lf 13624729795)) (node (lf 1080992019110232232) (lf 1044959918857977888) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 7379454317793767374980) (lf 3539315) (lf 1153040262198132762) (lf 7379454317793767374980)) (node (lf 97318390243469) (lf 94566322225196) (lf 97318390243469) (lf 97318390243469)) (node (lf 59928820162573) (lf 131948912263246) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507191877809) (lf 124809469476958) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10134659219) (lf 837769595174993974) (lf 8191201135623248773156) (lf 10134659219)) (node (lf 31339638464533) (lf 9371909858729212428340) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804116066455) (lf 1144031961553010774) (lf 135804116066455) (lf 135804116066455)) (node (lf 1693419987324829752) (lf 1153035863212032012) (lf 1693419987324829752) (lf 1693419987324829752))) (node (node (lf 10805797013) (lf 8926494804) (lf 1153030368875036732) (lf 10805797013)) (node (lf 101717107974313) (lf 100063880364086) (lf 101717107974313) (lf 101717107974313)) (node (lf 811043) (lf 1022424877082640398) (lf 811043) (lf 811043)) (node (lf 3490079) (lf 855787292823355406) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1204363) (lf 3424599) (lf 7969822184643240591382) (lf 1204363)) (node (lf 8486322021408760414342) (lf 8855256905078282829868) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 109964384813188) (lf 131948912214092) (lf 109964384813188) (lf 109964384813188)) (node (lf 1941731) (lf 1022431475763118118) (lf 1941731) (lf 1941731))) (node (node (lf 7453250302387237781643) (lf 3506557) (lf 7231916398394055458848) (lf 7453250302387237781643)) (node (lf 1360113478563840014) (lf 6863008549512073887796) (lf 1360113478563840014) (lf 1360113478563840014)) (node (lf 62127843418185) (lf 8322482254) (lf 62127843418185) (lf 62127843418185)) (node (lf 9445818463007429755056) (lf 1022435876628267088) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 12147957909) (lf 1144016568389681157) (lf 8191291208715307974694) (lf 12147957909)) (node (lf 6936804533563976614036) (lf 1080962874937835572) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12691900403601361141784) (lf 8855473108646722584676) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 1720444884832141406) (lf 855766402102116366) (lf 1720444884832141406) (lf 1720444884832141406))) (node (node (lf 12684796045) (lf 1144031962157006934) (lf 1153043563685855302) (lf 12684796045)) (node (lf 105016045559979) (lf 102259816497210) (lf 105016045559979) (lf 105016045559979)) (node (lf 128108474179749) (lf 1022418280415428628) (lf 128108474179749) (lf 128108474179749)) (node (lf 3440943) (lf 1153040261392826382) (lf 3440943) (lf 3440943)))) (node (node (node (lf 122887) (lf 3375461) (lf 1153035863883120662) (lf 122887)) (node (lf 12416524455) (lf 963864884029259820) (lf 12416524455) (lf 12416524455)) (node (lf 1035945575462789254) (lf 139646433181772) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 8389501029) (lf 1022435874480783408) (lf 8389501029) (lf 8389501029))) (node (node (lf 79174434898054) (lf 94564040146951) (lf 7969840204539308245024) (lf 79174434898054)) (node (lf 132503030833297) (lf 8486340042399976734772) (lf 132503030833297) (lf 132503030833297)) (node (lf 14430134467) (lf 1035953265466703956) (lf 14430134467) (lf 14430134467)) (node (lf 2056419) (lf 8190993956846249820172) (lf 2056419) (lf 2056419))) (node (node (lf 963870385950048390) (lf 8926494796) (lf 999903582692818992) (lf 963870385950048390)) (node (lf 105015777091735) (lf 100061598548022) (lf 105015777091735) (lf 105015777091735)) (node (lf 8523604059) (lf 1144046255204139120) (lf 8523604059) (lf 8523604059)) (node (lf 3162371) (lf 8191048001141289992206) (lf 3162371) (lf 3162371))) (node (node (lf 1288081172622131214) (lf 125352379449351) (lf 1288081172622131214) (lf 1288081172622131214)) (node (lf 4094074925) (lf 102262635085882) (lf 4094074925) (lf 4094074925)) (node (lf 135805324288167) (lf 1022439171270885398) (lf 135805324288167) (lf 135805324288167)) (node (lf 3440955) (lf 8191075026037589147668) (lf 3440955) (lf 3440955)))) (node (node (node (lf 79791760605869320014184452) (lf 3457387) (lf 6789194537325686030362) (lf 79791760605869320014184452)) (node (lf 11611234467) (lf 1026915279752036396) (lf 11611234467) (lf 11611234467)) (node (lf 15638012103) (lf 117653516222542) (lf 15638012103) (lf 15638012103)) (node (lf 909415) (lf 140749837197368) (lf 909415) (lf 909415))) (node (node (lf 11879456911) (lf 98964972666932) (lf 8191327234213792120864) (lf 11879456911)) (node (lf 3959840787) (lf 1080962874132250676) (lf 3959840787) (lf 3959840787)) (node (lf 48934106488855) (lf 1035945568885227606) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986798647) (lf 1153009474932572172) (lf 7986798647) (lf 7986798647))) (node (node (lf 10805780629) (lf 9060712526) (lf 999903583229689912) (lf 10805780629)) (node (lf 9076653869361651826838) (lf 100061598613558) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14966988961) (lf 1022431474018287628) (lf 14966988961) (lf 14966988961)) (node (lf 3195149) (lf 1153011674090078222) (lf 3195149) (lf 3195149))) (node (node (lf 11476983971) (lf 131949449314311) (lf 11476983971) (lf 11476983971)) (node (lf 4094107697) (lf 963872583160873018) (lf 4094107697) (lf 4094107697)) (node (lf 66527500738601) (lf 1044959918455324698) (lf 66527500738601) (lf 66527500738601)) (node (lf 3195205) (lf 1153035863748902932) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 286739) (lf 3178833) (lf 8191093041535610290198) (lf 286739)) (node (lf 8412526037914533249156) (lf 810742496966901804) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1613893) (lf 117653516173388) (lf 1613893) (lf 1613893)) (node (lf 1007725) (lf 1022418281489170468) (lf 1007725) (lf 1007725))) (node (node (lf 2885787659) (lf 3424633) (lf 6789140497428692369440) (lf 2885787659)) (node (lf 6936768500368374268044) (lf 1026915281094344748) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 44535523106831) (lf 1035953265466703950) (lf 44535523106831) (lf 44535523106831)) (node (lf 141303419347153) (lf 17181925566) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10403111059) (lf 100064484589622) (lf 1153043561404153892) (lf 10403111059)) (node (lf 11363464594523139899412) (lf 98964368736308) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 9076770979996205891734) (lf 125352647884890) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1007675) (lf 5682263785514463297550) (lf 1007675) (lf 1007675))) (node (node (lf 10403094669) (lf 139646903238740) (lf 1153043563014766652) (lf 10403094669)) (node (lf 101717040857240) (lf 1026920778652483638) (lf 101717040857240) (lf 101717040857240)) (node (lf 1859747) (lf 1022435872199081998) (lf 1859747) (lf 1859747)) (node (lf 3227941) (lf 1153024868229808142) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1597587) (lf 3211609) (lf 8191201127926667378710) (lf 1597587)) (node (lf 2751782949) (lf 837764093791649836) (lf 2751782949) (lf 2751782949)) (node (lf 1630279) (lf 117653784674380) (lf 1630279) (lf 1630279)) (node (lf 1958091) (lf 140752723427366) (lf 1958091) (lf 1958091))) (node (node (lf 81000834017446539126980612) (lf 3408255) (lf 8191147090228696973344) (lf 81000834017446539126980612)) (node (lf 1360147563424301070) (lf 7896026217641687826484) (lf 1360147563424301070) (lf 1360147563424301070)) (node (lf 12396716465226405969936) (lf 1026938369496236116) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 811091) (lf 140752723771472) (lf 811091) (lf 811091))) (node (node (lf 3691175955) (lf 9060335692) (lf 7674674293757002055728) (lf 3691175955)) (node (lf 9002857884217955877012) (lf 837769591349788726) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 52232909905947) (lf 1080989263216902244) (lf 52232909905947) (lf 52232909905947)) (node (lf 141304358887615) (lf 7969669057857863204878) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 846764701211852940) (lf 8053800967) (lf 1153043564893814872) (lf 846764701211852940)) (node (lf 9224227824150620029098) (lf 1026922976333365306) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8707908163813707907236) (lf 936830092997951508) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3277107) (lf 5903633724897170210836) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1171591) (lf 3506533) (lf 1153043560464629782) (lf 1171591)) (node (lf 15637749925) (lf 94566322110508) (lf 15637749925) (lf 15637749925)) (node (lf 5436416071) (lf 125352647884876) (lf 5436416071) (lf 5436416071)) (node (lf 8389500973) (lf 140752723509296) (lf 8389500973) (lf 8389500973))) (node (node (lf 1140973581) (lf 1080958476085460999) (lf 972881983854805024) (lf 1140973581)) (node (lf 131953275011216) (lf 98961281613876) (lf 131953275011216) (lf 131953275011216)) (node (lf 48933972369429) (lf 1144039658134208596) (lf 48933972369429) (lf 48933972369429)) (node (lf 9224480056518695862450) (lf 7231790286609372577804) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 3825410071) (lf 8926167118) (lf 8191291214212866113584) (lf 3825410071)) (node (lf 135802102669463) (lf 100063611813942) (lf 135802102669463) (lf 135802102669463)) (node (lf 8523604047) (lf 1022395190134030348) (lf 8523604047) (lf 8523604047)) (node (lf 3293443) (lf 6789122473134578204686) (lf 3293443) (lf 3293443))) (node (node (lf 270353) (lf 1144039658604183652) (lf 270353) (lf 270353)) (node (lf 11658900734477227950124) (lf 102260621869114) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 9076870068535266394310) (lf 1022407285701640218) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3244349) (lf 8191147083631627206676) (lf 3244349) (lf 3244349)))) (node (node (node (lf 1384583) (lf 3375473) (lf 1153018271965249562) (lf 1384583)) (node (lf 12550758539) (lf 1144008871808499756) (lf 12550758539) (lf 12550758539)) (node (lf 14564335817) (lf 8053751886) (lf 14564335817) (lf 14564335817)) (node (lf 16175194343) (lf 1022424880169648188) (lf 16175194343) (lf 16175194343))) (node (node (lf 14026940557) (lf 1026919680013271092) (lf 1153043561135718432) (lf 14026940557)) (node (lf 12148170915) (lf 963869282075836468) (lf 12148170915) (lf 12148170915)) (node (lf 103367511432038939215151126) (lf 1144031961552732246) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17114783927) (lf 7674593209172499939340) (lf 17114783927) (lf 17114783927))) (node (node (lf 14563942553) (lf 117653516222469) (lf 8191246182614638837816) (lf 14563942553)) (node (lf 31339772813353) (lf 100063880314934) (lf 31339772813353) (lf 31339772813353)) (node (lf 1777825) (lf 140752723214348) (lf 1777825) (lf 1777825)) (node (lf 3326221) (lf 8191102044336818536462) (lf 3326221) (lf 3326221))) (node (node (lf 55528357404707) (lf 1144046255673950320) (lf 55528357404707) (lf 55528357404707)) (node (lf 175925887434800) (lf 102262635184186) (lf 175925887434800) (lf 175925887434800)) (node (lf 108807751456828358694338600) (lf 1022413883174158368) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3162439) (lf 5903651740395191353366) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1138821) (lf 3342673) (lf 6789194535126662774806) (lf 1138821)) (node (lf 3691323431) (lf 9371756731943835041836) (lf 3691323431) (lf 3691323431)) (node (lf 55530505183301) (lf 131948912164940) (lf 55530505183301) (lf 55530505183301)) (node (lf 1007727) (lf 1044959919126413348) (lf 1007727) (lf 1007727))) (node (node (lf 10403029131) (lf 3539321) (lf 8191093047033168429088) (lf 10403029131)) (node (lf 8707709974640019669132) (lf 1035922480349102124) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100949364644900102929465414) (lf 1144039658134208590) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 141303419314353) (lf 1022439174357893188) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 14161240211) (lf 102260219002885) (lf 855785095410679846) (lf 14161240211)) (node (lf 103916265447573) (lf 1026919679140855860) (lf 103916265447573) (lf 103916265447573)) (node (lf 48934106603593) (lf 126452159529050) (lf 48934106603593) (lf 48934106603593)) (node (lf 1711436586065690684) (lf 855765302590472206) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 1269901) (lf 1026938369496236039) (lf 140753059168360) (lf 1269901)) (node (lf 1531963) (lf 1035927978175676470) (lf 1531963) (lf 1531963)) (node (lf 57731139018789) (lf 140747018625038) (lf 57731139018789) (lf 57731139018789)) (node (lf 3309863) (lf 7674737325460087685134) (lf 3309863) (lf 3309863)))) (node (node (node (lf 106501) (lf 3391835) (lf 999903580947988502) (lf 106501)) (node (lf 3288670245) (lf 837764094731173932) (lf 3288670245) (lf 3288670245)) (node (lf 98531217785703672605851654) (lf 117655797940300) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2056363) (lf 1130506872374657072) (lf 2056363) (lf 2056363))) (node (node (lf 11611021453) (lf 3539327) (lf 7231952427191074488352) (lf 11611021453)) (node (lf 401449) (lf 819754096549871668) (lf 401449) (lf 401449)) (node (lf 1728595) (lf 117656066375764) (lf 1728595) (lf 1728595)) (node (lf 2023669) (lf 140752723837016) (lf 2023669) (lf 2023669))) (node (node (lf 100615582834835) (lf 117656804573260) (lf 7231970450385677025328) (lf 100615582834835)) (node (lf 31339772698647) (lf 8486340043499488362550) (lf 31339772698647) (lf 31339772698647)) (node (lf 12765696388194831515674) (lf 1144039658134405220) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 140203773386943) (lf 5903651735997144842254) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 2214780943) (lf 9060712538) (lf 2214780943) (lf 2214780943)) (node (lf 9224227823600260169882) (lf 102262903504954) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 65428391796839) (lf 140752723279892) (lf 65428391796839) (lf 65428391796839)) (node (lf 3473717) (lf 8191048004439824875540) (lf 3473717) (lf 3473717)))) (node (node (node (lf 204807) (lf 3457383) (lf 6936696432321592819738) (lf 204807)) (node (lf 1400875) (lf 94564040425516) (lf 1400875) (lf 1400875)) (node (lf 5973286981) (lf 126452159529036) (lf 5973286981) (lf 5973286981)) (node (lf 15906676909) (lf 104465953480760) (lf 15906676909) (lf 15906676909))) (node (node (lf 2214731789) (lf 1144008871808172037) (lf 1153029267484344352) (lf 2214731789)) (node (lf 3691421747) (lf 1035926877187440692) (lf 3691421747) (lf 3691421747)) (node (lf 1531270608053633044) (lf 1144040757645852756) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 8523817079) (lf 8191029985643268849676) (lf 8523817079) (lf 8523817079))) (node (node (lf 5972893717) (lf 9060433998) (lf 1153043562209460272) (lf 5972893717)) (node (lf 105015642742935) (lf 963870381587415094) (lf 105015642742935) (lf 105015642742935)) (node (lf 1827033) (lf 1022405085738827788) (lf 1827033) (lf 1827033)) (node (lf 3547567) (lf 7674566188674247294990) (lf 3547567) (lf 3547567))) (node (node (lf 2617548835) (lf 126452763656294) (lf 2617548835) (lf 2617548835)) (node (lf 12685058221) (lf 102262635135034) (lf 12685058221) (lf 12685058221)) (node (lf 1908841) (lf 1022418280818081818) (lf 1908841) (lf 1908841)) (node (lf 3375425) (lf 7969822183543728963604) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1384581) (lf 3482023) (lf 1153022670011826202) (lf 1384581)) (node (lf 33538393350181) (lf 8855401020266358947884) (lf 33538393350181) (lf 33538393350181)) (node (lf 1663051) (lf 1026938369496236110) (lf 1663051) (lf 1663051)) (node (lf 62129856913489) (lf 1022439173821022268) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 7674638256168252850316) (lf 1080962875541815348) (lf 6936768495413189017636) (lf 7674638256168252850316)) (node (lf 12550824099) (lf 98964100251700) (lf 12550824099) (lf 12550824099)) (node (lf 122610110881943) (lf 1026938371106963542) (lf 122610110881943) (lf 122610110881943)) (node (lf 66528440295513) (lf 8191147079233580695564) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 6107127827) (lf 125353251864660) (lf 8191327247407931654200) (lf 6107127827)) (node (lf 8120639543) (lf 8486466144289054965814) (lf 8120639543) (lf 8120639543)) (node (lf 17248755921) (lf 1022405085873045518) (lf 17248755921) (lf 17248755921)) (node (lf 3277077) (lf 855780695753490446) (lf 3277077) (lf 3277077))) (node (node (lf 55528894341157) (lf 9060712568) (lf 55528894341157) (lf 55528894341157)) (node (lf 1441184869865881632) (lf 8855464078357723643962) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 132506789404873) (lf 1130506871300915232) (lf 132506789404873) (lf 132506789404873)) (node (lf 3293511) (lf 855768601662275606) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1138823) (lf 3473749) (lf 1153018271696814102) (lf 1138823)) (node (lf 88859811120682653817520134) (lf 819749695819005996) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 97926681079912863791333380) (lf 117653516222540) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 811051) (lf 1022420480646676518) (lf 811051) (lf 811051))) (node (node (lf 11476787339) (lf 3391869) (lf 1153012774809681952) (lf 11476787339)) (node (lf 3288653839) (lf 9372026947921477763116) (lf 3288653839) (lf 3288653839)) (node (lf 1712209) (lf 1144040757645852750) (lf 1712209) (lf 1712209)) (node (lf 9445818464107210014896) (lf 1022435875957178438) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 10182981044251920580612) (lf 1080966174076698682) (lf 1153022670817132582) (lf 10182981044251920580612)) (node (lf 134702591025301) (lf 1035926878395613236) (lf 134702591025301) (lf 134702591025301)) (node (lf 66526426865689) (lf 1144046255204073562) (lf 66526426865689) (lf 66526426865689)) (node (lf 208915598770236) (lf 5903633721598635327502) (lf 208915598770236) (lf 208915598770236))) (node (node (lf 1319061) (lf 117655797940229) (lf 8560226107782356140102) (lf 1319061)) (node (lf 11585104750433446281242) (lf 9372026953419035902006) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 130307766132933) (lf 1022401787740766228) (lf 130307766132933) (lf 130307766132933)) (node (lf 3457325) (lf 8191291195521168441358) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1155205) (lf 3539291) (lf 7674737329858134196246) (lf 1155205)) (node (lf 7046832169) (lf 837764097012875308) (lf 7046832169) (lf 7046832169)) (node (lf 127008023044291) (lf 126450683035724) (lf 127008023044291) (lf 127008023044291)) (node (lf 7584194661) (lf 1022425978875985968) (lf 7584194661) (lf 7584194661))) (node (node (lf 5301739535) (lf 94563100622855) (lf 8560118000500578123808) (lf 5301739535)) (node (lf 3288702993) (lf 837768492375031860) (lf 3288702993) (lf 3288702993)) (node (lf 5704933395) (lf 131948912263252) (lf 5704933395) (lf 5704933395)) (node (lf 2007219) (lf 5682236762817187397644) (lf 2007219) (lf 2007219))) (node (node (lf 819738705199775878) (lf 131948912148485) (lf 8191201142220318539824) (lf 819738705199775878)) (node (lf 11437512781245968597014) (lf 9371783759039157452854) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 69825364451415) (lf 126452159676518) (lf 69825364451415) (lf 69825364451415)) (node (lf 9445881521099197104318) (lf 6789095451536813932558) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 6375563287) (lf 1035953267681312868) (lf 6375563287) (lf 6375563287)) (node (lf 8389107771) (lf 102260621819962) (lf 8389107771) (lf 8389107771)) (node (lf 108203214782563847118798886) (lf 1022424877619511318) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3522871) (lf 6936696429023057936404) (lf 3522871) (lf 3522871)))) (node (node (node (lf 598033) (lf 3309929) (lf 1153009475872096282) (lf 598033)) (node (lf 483371) (lf 94566322126892) (lf 483371) (lf 483371)) (node (lf 7047159881) (lf 1144046255204073548) (lf 7047159881) (lf 7047159881)) (node (lf 7584211023) (lf 1022431476971077688) (lf 7584211023) (lf 7584211023))) (node (node (lf 5436088337) (lf 819754097153851444) (lf 7969930276531855818784) (lf 5436088337)) (node (lf 3959873587) (lf 1144013269854945332) (lf 3959873587) (lf 3959873587)) (node (lf 48934106587159) (lf 8322482260) (lf 48934106587159) (lf 48934106587159)) (node (lf 8523800679) (lf 6493974566855176880140) (lf 8523800679) (lf 8523800679))) (node (node (lf 10268893333) (lf 8926462030) (lf 7969840217733447778360) (lf 10268893333)) (node (lf 7010591510958326464662) (lf 100063611830326) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14967054545) (lf 828739303894351884) (lf 14967054545) (lf 14967054545)) (node (lf 3227913) (lf 1153009475066789902) (lf 3227913) (lf 3227913))) (node (node (lf 87650737709102135901454371) (lf 1144040758115811430) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 139650796044470) (lf 8412679170193105797178) (lf 139650796044470) (lf 139650796044470)) (node (lf 66527500755017) (lf 1022424877887946778) (lf 66527500755017) (lf 66527500755017)) (node (lf 3522881) (lf 8191201126827155750932) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1646737) (lf 3391859) (lf 972881983452151834) (lf 1646737)) (node (lf 90673421238059478307651620) (lf 1026915279752085548) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 6107521091) (lf 117656066375758) (lf 6107521091) (lf 6107521091)) (node (lf 13577312605488510795824) (lf 140754334220348) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 3422724115) (lf 1144013269854748677) (lf 8560081973902582349860) (lf 3422724115)) (node (lf 33538661834773) (lf 8486466143189543338036) (lf 33538661834773) (lf 33538661834773)) (node (lf 122609976631447) (lf 1080981566367072342) (lf 122609976631447) (lf 122609976631447)) (node (lf 1693419988264484952) (lf 855787292689137676) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 50031738707979) (lf 131950321729620) (lf 999903583498125372) (lf 50031738707979)) (node (lf 66524279119897) (lf 1026920777310224438) (lf 66524279119897) (lf 66524279119897)) (node (lf 1153043564894748832) (lf 828740403405979662) (lf 1153043564894748832) (lf 1153043564894748832)) (node (lf 3211543) (lf 6936804512115580141582) (lf 3211543) (lf 3211543))) (node (node (lf 99517145063587) (lf 139646433460229) (lf 99517145063587) (lf 99517145063587)) (node (lf 97322144410151951708749891) (lf 1035930177198932026) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1080992019110461640) (lf 1022424878290599968) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3440973) (lf 6493974572352735019030) (lf 3440973) (lf 3440973)))))) (node (node (node (node (node (lf 548871) (lf 3440975) (lf 8191075027137100775446) (lf 548871)) (node (lf 125906229502117) (lf 6862999537914772619308) (lf 125906229502117) (lf 125906229502117)) (node (lf 14161600707) (lf 1144016568390189114) (lf 14161600707) (lf 14161600707)) (node (lf 1080992018976014504) (lf 140752723378208) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 1138699) (lf 3252619) (lf 8560289133987883630618) (lf 1138699)) (node (lf 130304007577765) (lf 1144008871808548908) (lf 130304007577765) (lf 130304007577765)) (node (lf 12249124497688531386436) (lf 8053801038) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 141303419347177) (lf 138003609010270) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10403094675) (lf 100064484229174) (lf 1153024869706203172) (lf 10403094675)) (node (lf 33538661720085) (lf 1035926877187555380) (lf 33538661720085) (lf 33538661720085)) (node (lf 9076798002144061571270) (lf 1035953265466703962) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1024123) (lf 1153040261258608652) (lf 1024123) (lf 1024123))) (node (node (lf 10805797005) (lf 8322187271) (lf 1153035866433257532) (lf 10805797005)) (node (lf 101717107974297) (lf 1144014369366687798) (lf 101717107974297) (lf 101717107974297)) (node (lf 1876195) (lf 1022425976594284558) (lf 1876195) (lf 1876195)) (node (lf 3522847) (lf 7969840194643703595022) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1335435) (lf 3473751) (lf 8191183113528157863958) (lf 1335435)) (node (lf 1035927981128999046) (lf 819749698234925100) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1026930679425286276) (lf 8053751884) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1941707) (lf 1022435873809694758) (lf 1941707) (lf 1941707))) (node (node (lf 1155085) (lf 3539325) (lf 7305703374689027883040) (lf 1155085)) (node (lf 1360147563826987046) (lf 819754093328646196) (lf 1360147563826987046) (lf 1360147563826987046)) (node (lf 62127843418129) (lf 139646433427534) (lf 62127843418129) (lf 62127843418129)) (node (lf 974947) (lf 1022439175163199568) (lf 974947) (lf 974947))) (node (node (lf 810731505810817156) (lf 1144016568860000314) (lf 1153043561538371622) (lf 810731505810817156)) (node (lf 9002857885867424759972) (lf 98964368982068) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14564384969) (lf 1035953266674679908) (lf 14564384969) (lf 14564384969)) (node (lf 1720444884832075870) (lf 7231799294908138962958) (lf 1720444884832075870) (lf 1720444884832075870))) (node (node (lf 1220749) (lf 131948912263173) (lf 1153040265822011472) (lf 1220749)) (node (lf 105016045559963) (lf 102260219150394) (lf 105016045559963) (lf 105016045559963)) (node (lf 134705543946405) (lf 1022420479438716948) (lf 134705543946405) (lf 134705543946405)) (node (lf 3457327) (lf 8560289127390813863950) (lf 3457327) (lf 3457327)))) (node (node (node (lf 188423) (lf 3391845) (lf 8191327228716233981974) (lf 188423)) (node (lf 15637749927) (lf 94564040409132) (lf 15637749927) (lf 15637749927)) (node (lf 1035945575395639430) (lf 1035953265466703948) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7315693645) (lf 999895880944042032) (lf 7315693645) (lf 7315693645))) (node (node (lf 9664848006) (lf 1026915281966759980) (lf 8191201133424225517600) (lf 9664848006)) (node (lf 97318323159184) (lf 8855274923874838855732) (lf 97318323159184) (lf 97318323159184)) (node (lf 14430134419) (lf 1080989262411497556) (lf 14430134419) (lf 14430134419)) (node (lf 1859795) (lf 1152999579327774732) (lf 1859795) (lf 1859795))) (node (node (lf 1253401) (lf 139646433067013) (lf 140750240481328) (lf 1253401)) (node (lf 135802505339063) (lf 1026920777310109750) (lf 135802505339063) (lf 135802505339063)) (node (lf 69825364418639) (lf 1144046255204171888) (lf 69825364418639) (lf 69825364418639)) (node (lf 3195139) (lf 8559982882616152113166) (lf 3195139) (lf 3195139))) (node (node (lf 1288081172219478030) (lf 125353386246244) (lf 1288081172219478030) (lf 1288081172219478030)) (node (lf 8389107765) (lf 102262903521338) (lf 8389107765) (lf 8389107765)) (node (lf 128108608413863) (lf 1130525562327777302) (lf 128108608413863) (lf 128108608413863)) (node (lf 3473723) (lf 1153009475469443092) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1106053) (lf 3506539) (lf 6936768489915630878746) (lf 1106053)) (node (lf 12550774955) (lf 1080958476085788716) (lf 12550774955) (lf 12550774955)) (node (lf 14027399365) (lf 6040485966) (lf 14027399365) (lf 14027399365)) (node (lf 8523735119) (lf 140752723574840) (lf 8523735119) (lf 8523735119))) (node (node (lf 14026940559) (lf 98961684070407) (lf 8560262115688654241824) (lf 14026940559)) (node (lf 92484965266054652776169490) (lf 98964100202548) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 65427317907527) (lf 1080981565830021206) (lf 65427317907527) (lf 65427317907527)) (node (lf 7986667575) (lf 855774098549407756) (lf 7986667575) (lf 7986667575))) (node (node (lf 12416393365) (lf 139646903238734) (lf 140750240546872) (lf 12416393365)) (node (lf 9076653868811560468630) (lf 1026920777310175286) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 17248805025) (lf 1022435872064864268) (lf 17248805025) (lf 17248805025)) (node (lf 3244301) (lf 6936723447322287325198) (lf 3244301) (lf 3244301))) (node (node (lf 12013854883) (lf 131949717749765) (lf 12013854883) (lf 12013854883)) (node (lf 4094107681) (lf 1026922976333479994) (lf 4094107681) (lf 4094107681)) (node (lf 66528037642313) (lf 1022407286104293408) (lf 66528037642313) (lf 66528037642313)) (node (lf 3227973) (lf 8191327227616722354196) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 548883) (lf 3211601) (lf 7969741119849947774998) (lf 548883)) (node (lf 8412526040113556504708) (lf 8412526040109193527340) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 46734412128323) (lf 6040436812) (lf 46734412128323) (lf 46734412128323)) (node (lf 893003) (lf 1022420480512458788) (lf 893003) (lf 893003))) (node (node (lf 1812062219) (lf 3449251) (lf 6936714450018637217824) (lf 1812062219)) (node (lf 8707709976289488486564) (lf 1026915281362780204) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 61029271347279) (lf 1080989262411497550) (lf 61029271347279) (lf 61029271347279)) (node (lf 141303419347121) (lf 1022425980218163268) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 12013723795) (lf 100064484622390) (lf 6936768496512700645414) (lf 12013723795)) (node (lf 101716973740197) (lf 1144013269855060020) (lf 101716973740197) (lf 101716973740197)) (node (lf 9076798002144061472918) (lf 1144039658134208602) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2089211) (lf 5903624714399380570126) (lf 2089211) (lf 2089211))) (node (node (lf 12684845205) (lf 139646433132551) (lf 1153049060572987452) (lf 12684845205)) (node (lf 833265998702641304) (lf 1026920778920919094) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1876069) (lf 999877189246369806) (lf 1876069) (lf 1876069)) (node (lf 3260709) (lf 999903580411117582) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1597603) (lf 3277145) (lf 8560136009401529499670) (lf 1597603)) (node (lf 3288670247) (lf 837764093925867564) (lf 3288670247) (lf 3288670247)) (node (lf 47834057990211) (lf 1026938369496236108) (lf 47834057990211) (lf 47834057990211)) (node (lf 1958059) (lf 140748629434406) (lf 1958059) (lf 1958059))) (node (node (lf 9887797121270329483268) (lf 3441023) (lf 1153018272367902752) (lf 9887797121270329483268)) (node (lf 1450033) (lf 819754094268170292) (lf 1450033) (lf 1450033)) (node (lf 16174948553) (lf 1035945568885194836) (lf 16174948553) (lf 16174948553)) (node (lf 811059) (lf 1022439175700070488) (lf 811059) (lf 811059))) (node (node (lf 5838659603) (lf 5637767173) (lf 8191183127821809025072) (lf 5838659603)) (node (lf 9002857885867424645268) (lf 837769591484006454) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12765696389844703002698) (lf 9372026978707803340900) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 141304358756543) (lf 8191029986742780477454) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 2214813719) (lf 8322236421) (lf 1153049062854688862) (lf 2214813719)) (node (lf 9224227824150620029082) (lf 1035930175722324026) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9003056068993060733092) (lf 1022435872601735188) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3309875) (lf 7969669061156398088212) (lf 3309875) (lf 3309875)))) (node (node (node (lf 1237127) (lf 3359079) (lf 1153049058022850582) (lf 1237127)) (node (lf 12416589993) (lf 1144008871808434220) (lf 12416589993) (lf 12416589993)) (node (lf 5973286983) (lf 1144039658134208588) (lf 5973286983) (lf 5973286983)) (node (lf 7315497005) (lf 140754334122032) (lf 7315497005) (lf 7315497005))) (node (node (lf 2214731791) (lf 1080958477629521964) (lf 999903581619077152) (lf 2214731791)) (node (lf 131953274978448) (lf 98961684267060) (lf 131953274978448) (lf 131953274978448)) (node (lf 48933972254741) (lf 1080990361923141716) (lf 48933972254741) (lf 48933972254741)) (node (lf 16443547829) (lf 7674512144379207122956) (lf 16443547829) (lf 16443547829))) (node (node (lf 5972893719) (lf 9060384846) (lf 1153035865627951152) (lf 5972893719)) (node (lf 105015642841255) (lf 100063880249398) (lf 105015642841255) (lf 105015642841255)) (node (lf 12913288357382577635406) (lf 1022398488668962828) (lf 12913288357382577635406) (lf 12913288357382577635406)) (node (lf 3416479) (lf 6936696425724523053070) (lf 3416479) (lf 3416479))) (node (node (lf 1319065) (lf 1144039658134208519) (lf 1319065) (lf 1319065)) (node (lf 103916399665325) (lf 1026922976333430842) (lf 103916399665325) (lf 103916399665325)) (node (lf 9076870068535266394278) (lf 792718203456716826) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3277117) (lf 1153018271562596372) (lf 3277117) (lf 3277117)))) (node (node (node (lf 1646727) (lf 3408241) (lf 6936804518712649908250) (lf 1646727)) (node (lf 837764100167843978) (lf 963864884297777196) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 15638077641) (lf 8322187342) (lf 15638077641) (lf 15638077641)) (node (lf 17114734831) (lf 1022425979681292348) (lf 17114734831) (lf 17114734831))) (node (node (lf 11879587985) (lf 1035926879268028468) (lf 1153049058693939232) (lf 11879587985)) (node (lf 12148170899) (lf 98962086985780) (lf 12148170899) (lf 12148170899)) (node (lf 103367511432038389123694614) (lf 8486529212276024311894) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16577781975) (lf 6936768482219049484300) (lf 16577781975) (lf 16577781975))) (node (node (lf 14564139161) (lf 117656670355540) (lf 1153030368606601272) (lf 14564139161)) (node (lf 66524279136309) (lf 1144014369366638646) (lf 66524279136309) (lf 66524279136309)) (node (lf 2105553) (lf 1022398488803180558) (lf 2105553) (lf 2105553)) (node (lf 3178773) (lf 1153012773601722382) (lf 3178773) (lf 3178773))) (node (node (lf 55528894275619) (lf 8322482181) (lf 55528894275619) (lf 55528894275619)) (node (lf 175925887434784) (lf 102262903619642) (lf 175925887434784) (lf 175925887434784)) (node (lf 108807751488355205487591464) (lf 828750299010629664) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3211591) (lf 6493947550754970746902) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1204357) (lf 3375445) (lf 6936768487716607623190) (lf 1204357)) (node (lf 6912548903) (lf 6863008545114027376684) (lf 6912548903) (lf 6912548903)) (node (lf 55531042054213) (lf 8053702732) (lf 55531042054213) (lf 55531042054213)) (node (lf 909387) (lf 140752723410980) (lf 909387) (lf 909387))) (node (node (lf 11476770955) (lf 3187075) (lf 6789149504627947126816) (lf 11476770955)) (node (lf 8707709976289488437388) (lf 9371981911925203976236) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100949364581849158054887438) (lf 1080990361923141710) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 132506789224625) (lf 1044959921273897028) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 7748434236364146507923) (lf 102263507550266) (lf 7231952430489609371686) (lf 7748434236364146507923)) (node (lf 134702859493557) (lf 1026919679409291316) (lf 134702859493557) (lf 134702859493557)) (node (lf 66526426882133) (lf 1144040757645852762) (lf 66526426882133) (lf 66526426882133)) (node (lf 208915598884924) (lf 8191020979543525720078) (lf 208915598884924) (lf 208915598884924))) (node (node (lf 1548443) (lf 1026938371845161046) (lf 8560226106682844512324) (lf 1548443)) (node (lf 33539064487963) (lf 9371981917422762115126) (lf 33539064487963) (lf 33539064487963)) (node (lf 13134568226422340206660) (lf 140752723230734) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3375405) (lf 8191246159524894654478) (lf 3375405) (lf 3375405)))) (node (node (node (lf 172037) (lf 3440987) (lf 140750240268310) (lf 172037)) (node (lf 3825541157) (lf 8412553061706957799468) (lf 3825541157) (lf 3825541157)) (node (lf 98531217821732469624815622) (lf 117656066375756) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1663147) (lf 104465416609840) (lf 1663147) (lf 1663147))) (node (node (lf 774698310208405636) (lf 94566925828103) (lf 7674674284960909033504) (lf 774698310208405636)) (node (lf 401425) (lf 9371765743541136310324) (lf 401425) (lf 401425)) (node (lf 5839167571) (lf 1144031961552699476) (lf 5839167571) (lf 5839167571)) (node (lf 2056437) (lf 1044959923018727518) (lf 2056437) (lf 2056437))) (node (node (lf 118207768879251) (lf 9060433996) (lf 7305757426680649449520) (lf 118207768879251)) (node (lf 30239992635415) (lf 8855274924974350483510) (lf 30239992635415) (lf 30239992635415)) (node (lf 104576584825607806998102042) (lf 1080990362460094566) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 9445881521099734106334) (lf 6051225688587089690638) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 6375612439) (lf 139646903238746) (lf 6375612439) (lf 6375612439)) (node (lf 1548349) (lf 1144016568389828666) (lf 1548349) (lf 1548349)) (node (lf 65427989127239) (lf 1022405086409916438) (lf 65427989127239) (lf 65427989127239)) (node (lf 3408183) (lf 6051252713483388846100) (lf 3408183) (lf 3408183)))) (node (node (node (lf 335879) (lf 3506535) (lf 855771900465643546) (lf 335879)) (node (lf 368683) (lf 1026915279751987244) (lf 368683) (lf 368683)) (node (lf 7047028805) (lf 1144040757645852748) (lf 7047028805) (lf 7047028805)) (node (lf 1957999) (lf 124807321944120) (lf 1957999) (lf 1957999))) (node (node (lf 3288473613) (lf 1144008872278605868) (lf 7674737335355692335136) (lf 3288473613)) (node (lf 3959857203) (lf 1080962874132234292) (lf 3959857203) (lf 3959857203)) (node (lf 1531272257522401300) (lf 131949449314388) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 8121147495) (lf 5903651734897633214476) (lf 8121147495) (lf 8121147495))) (node (node (lf 3825475609) (lf 125353251864654) (lf 1153049059767681072) (lf 3825475609)) (node (lf 135802505322663) (lf 100061598564406) (lf 135802505322663) (lf 135802505322663)) (node (lf 1827025) (lf 1022407284762116108) (lf 1827025) (lf 1827025)) (node (lf 3383707) (lf 7969714093854136991758) (lf 3383707) (lf 3383707))) (node (node (lf 2885984291) (lf 126452763689062) (lf 2885984291) (lf 2885984291)) (node (lf 103916332548268) (lf 102262903570490) (lf 103916332548268) (lf 103916332548268)) (node (lf 62129454243941) (lf 1022420479841370138) (lf 62129454243941) (lf 62129454243941)) (node (lf 3408193) (lf 8191183112428646236180) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1646725) (lf 3506545) (lf 855787293628661786) (lf 1646725)) (node (lf 26941055082509) (lf 963864886311043116) (lf 26941055082509) (lf 26941055082509)) (node (lf 5302231115) (lf 1035945568885194830) (lf 5302231115) (lf 5302231115)) (node (lf 62129454063665) (lf 1130525564877914172) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1204243) (lf 98964972961844) (lf 855780697229885476) (lf 1204243)) (node (lf 12550824083) (lf 98964368687156) (lf 12550824083) (lf 12550824083)) (node (lf 135804250415303) (lf 8855473100950141190230) (lf 135804250415303) (lf 135804250415303)) (node (lf 66528440295481) (lf 1153018271025725452) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 6107127819) (lf 125351037140999) (lf 1153040264211398712) (lf 6107127819)) (node (lf 3825639465) (lf 8855401025763917086774) (lf 3825639465) (lf 3825639465)) (node (lf 14564335777) (lf 1022407284896333838) (lf 14564335777) (lf 14564335777)) (node (lf 3293461) (lf 7674638246268285353998) (lf 3293461) (lf 3293461))) (node (node (lf 88253503491431971867082756) (lf 139646903238776) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1597507) (lf 1026922977675739194) (lf 1597507) (lf 1597507)) (node (lf 132506789404841) (lf 104464342868000) (lf 132506789404841) (lf 132506789404841)) (node (lf 3342663) (lf 8191048005539336503318) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1204359) (lf 3490133) (lf 6936804516513626652694) (lf 1204359)) (node (lf 100616656707747) (lf 7896026213243641315372) (lf 100616656707747) (lf 100616656707747)) (node (lf 97926681115941660810297348) (lf 6040485964) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 614443) (lf 124807321796646) (lf 614443) (lf 614443))) (node (node (lf 13624270987) (lf 3416479) (lf 6789194540624220913696) (lf 13624270987)) (node (lf 7449485351) (lf 94566322470956) (lf 7449485351) (lf 7449485351)) (node (lf 62127843434573) (lf 131949449314382) (lf 62127843434573) (lf 62127843434573)) (node (lf 8892402629997261095088) (lf 1022439174492110918) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 83418980840614172431630340) (lf 102263507845178) (lf 1153024869840420902) (lf 83418980840614172431630340)) (node (lf 134702859460773) (lf 1035926878664048692) (lf 134702859460773) (lf 134702859460773)) (node (lf 12691760790363645214744) (lf 8322482266) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 2089087) (lf 6493929531958414721038) (lf 2089087) (lf 2089087))) (node (node (lf 12684894349) (lf 117656804851798) (lf 1153035867104346182) (lf 12684894349)) (node (lf 11585104750433446215706) (lf 100063880609846) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 130307766132901) (lf 1022405086275698708) (lf 130307766132901) (lf 130307766132901)) (node (lf 3522861) (lf 8560226076996030562318) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1220741) (lf 3244383) (lf 8191246163922941165590) (lf 1220741)) (node (lf 7046897705) (lf 9371783753541599313964) (lf 7046897705) (lf 7046897705)) (node (lf 963880284776317062) (lf 131948912263244) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 8389533805) (lf 936845486160740400) (lf 8389533805) (lf 8389533805))) (node (node (lf 122891) (lf 94566926155820) (lf 1153022670414479392) (lf 122891)) (node (lf 7583703085) (lf 7896044232040197341236) (lf 7583703085) (lf 7583703085)) (node (lf 6107619411) (lf 8053801044) (lf 6107619411) (lf 6107619411)) (node (lf 2023651) (lf 5903597691702104670220) (lf 2023651) (lf 2023651))) (node (node (lf 963853893275631750) (lf 131950321729612) (lf 8560136023695180660784) (lf 963853893275631750)) (node (lf 11437512780695877238806) (lf 100060793241654) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6376087639) (lf 1144040757646000230) (lf 6376087639) (lf 6376087639)) (node (lf 9408965512754617893054) (lf 6936669404126758780942) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 6375563279) (lf 1080989262411497479) (lf 6375563279) (lf 6375563279)) (node (lf 33539064504365) (lf 1026922976333381690) (lf 33539064504365) (lf 33539064504365)) (node (lf 108203214782563297027211302) (lf 1022425977131155478) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3277113) (lf 855771900062990356) (lf 3277113) (lf 3277113)))) (node (node (node (lf 335897) (lf 3359083) (lf 6789140494130157486106) (lf 335897)) (node (lf 352267) (lf 1144008871808450604) (lf 352267) (lf 352267)) (node (lf 13490512069) (lf 8322482252) (lf 13490512069) (lf 13490512069)) (node (lf 925807) (lf 1022435875017654328) (lf 925807) (lf 925807))) (node (node (lf 5436219409) (lf 837768495663366196) (lf 8191291205416773091360) (lf 5436219409)) (node (lf 3691405347) (lf 963869282075787316) (lf 3691405347) (lf 3691405347)) (node (lf 52232775721031) (lf 139646433427540) (lf 52232775721031) (lf 52232775721031)) (node (lf 8523800663) (lf 6789122472035066576908) (lf 8523800663) (lf 8523800663))) (node (node (lf 10805780631) (lf 9060679758) (lf 8191201146618365050936) (lf 10805780631)) (node (lf 9076653869361651925158) (lf 100063880265782) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 17248805081) (lf 1022418279878557708) (lf 17248805081) (lf 17248805081)) (node (lf 3260681) (lf 6789140487533087719438) (lf 3260681) (lf 3260681))) (node (node (lf 11208532131) (lf 1144040757645852679) (lf 11208532131) (lf 11208532131)) (node (lf 139650796044470) (lf 8486466146488078221370) (lf 139650796044470) (lf 139650796044470)) (node (lf 66527500754985) (lf 1022431474957811738) (lf 66527500754985) (lf 66527500754985)) (node (lf 3547567) (lf 1153024868632461332) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1384601) (lf 3424627) (lf 999903581216423962) (lf 1384601)) (node (lf 90673421238059478307651596) (lf 1035922479141044268) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 13624688778) (lf 1144031961552699470) (lf 13624688778) (lf 13624688778)) (node (lf 132507192074417) (lf 124807724646468) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 5570207763) (lf 1144013270325116980) (lf 1153018272636338212) (lf 5570207763)) (node (lf 29140480991253) (lf 8855401024664405458996) (lf 29140480991253) (lf 29140480991253)) (node (lf 118211661586583) (lf 1080981566635507798) (lf 118211661586583) (lf 118211661586583)) (node (lf 1693419988264484920) (lf 8191201122429109239820) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 12550627475) (lf 8926462036) (lf 1044939579771912252) (lf 12550627475)) (node (lf 8120639529) (lf 1035927976699183158) (lf 8120639529) (lf 8120639529)) (node (lf 827491) (lf 1022418280012775438) (lf 827491) (lf 827491)) (node (lf 3277079) (lf 855785093800067086) (lf 3277079) (lf 3277079))) (node (node (lf 99517413499043) (lf 139646903238780) (lf 99517413499043) (lf 99517413499043)) (node (lf 13356277955) (lf 1080966173204283450) (lf 13356277955) (lf 13356277955)) (node (lf 1080992019110461608) (lf 1022431475360464928) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3457357) (lf 6789122477532624715798) (lf 3457357) (lf 3457357)))))) (node (node (node (node (node (lf 155659) (lf 3457359) (lf 8560009908611962896406) (lf 155659)) (node (lf 6641602578041397330052) (lf 810742496027377708) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14161633475) (lf 1144016568390221882) (lf 14161633475) (lf 14161633475)) (node (lf 909421) (lf 1022408385884373028) (lf 909421) (lf 909421))) (node (node (lf 1006739467) (lf 3375481) (lf 1153043560733065242) (lf 1006739467)) (node (lf 130304007577741) (lf 8486529189186280128556) (lf 130304007577741) (lf 130304007577741)) (node (lf 12249124496039062568972) (lf 8322236494) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 132507057856721) (lf 127558584090728) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12013707411) (lf 1026920779524898870) (lf 140750240383012) (lf 12013707411)) (node (lf 11363464596172608782372) (lf 1080962874132348980) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 8191327264458147414166) (lf 1080989262411497562) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1040507) (lf 1153043559793541132) (lf 1040507) (lf 1040507))) (node (node (lf 12684894363) (lf 9060712532) (lf 1153040264479834172) (lf 12684894363)) (node (lf 833265998702641304) (lf 8486529194683838267446) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1892579) (lf 936826794463068174) (lf 1892579) (lf 1892579)) (node (lf 3457315) (lf 8191201123528620867598) (lf 3457315) (lf 3457315)))) (node (node (node (lf 1597579) (lf 3490135) (lf 1153022669743390742) (lf 1597579)) (node (lf 1035927981061849222) (lf 819749698503360556) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 125357547602052) (lf 8322187340) (lf 125357547602052) (lf 125357547602052)) (node (lf 1941675) (lf 1044959919260631078) (lf 1941675) (lf 1941675))) (node (node (lf 9887652990688889487364) (lf 3359103) (lf 7674638256163890004000) (lf 9887652990688889487364)) (node (lf 1360147563826987022) (lf 819754093462863924) (lf 1360147563826987022) (lf 1360147563826987022)) (node (lf 12396576851988690042896) (lf 139646433460302) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 974931) (lf 1044959922079203408) (lf 974931) (lf 974931))) (node (node (lf 1237015) (lf 1144016568389681159) (lf 6936804530807277813808) (lf 1237015)) (node (lf 9002857885867424759956) (lf 1144013269855305780) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14564384921) (lf 1035953266943115364) (lf 14564384921) (lf 14564384921)) (node (lf 14093884496544902529118) (lf 7305586271203111387150) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1548437) (lf 131948912263175) (lf 8560289163674697580624) (lf 1548437)) (node (lf 105015911276699) (lf 963872580610654266) (lf 105015911276699) (lf 105015911276699)) (node (lf 9003074085041039229124) (lf 124807321649172) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3522863) (lf 1153043559927758862) (lf 3522863) (lf 3522863)))) (node (node (node (lf 319495) (lf 3424613) (lf 1153040261929697302) (lf 319495)) (node (lf 11879653541) (lf 1080958476085723180) (lf 11879653541) (lf 11879653541)) (node (lf 1646665) (lf 1080989262411497548) (lf 1646665) (lf 1646665)) (node (lf 7315693613) (lf 1130525564072607792) (lf 7315693613) (lf 7315693613))) (node (node (lf 9597698182) (lf 1026915279751708679) (lf 1153024869437767712) (lf 9597698182)) (node (lf 131953275011240) (lf 837768495059386420) (lf 131953275011240) (lf 131953275011240)) (node (lf 117661905731730) (lf 125352379449428) (lf 117661905731730) (lf 117661905731730)) (node (lf 1859763) (lf 5903624713299868942348) (lf 1859763) (lf 1859763))) (node (node (lf 1677910037) (lf 139646903238732) (lf 1153029268558086192) (lf 1677910037)) (node (lf 101717107859607) (lf 1035927976699068470) (lf 101717107859607) (lf 101717107859607)) (node (lf 6376054863) (lf 139646433460344) (lf 6376054863) (lf 6376054863)) (node (lf 3227907) (lf 1153006176531857422) (lf 3227907) (lf 3227907))) (node (node (lf 1318945) (lf 125353252061284) (lf 1318945) (lf 1318945)) (node (lf 8389107757) (lf 1144016568389845050) (lf 8389107757) (lf 8389107757)) (node (lf 131407143297191) (lf 1044959918186889238) (lf 131407143297191) (lf 131407143297191)) (node (lf 3506491) (lf 6936768486617095995412) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1187975) (lf 3539307) (lf 855780696558796826) (lf 1187975)) (node (lf 11611234443) (lf 94566053740588) (lf 11611234443) (lf 11611234443)) (node (lf 14564270277) (lf 126450682986574) (lf 14564270277) (lf 14564270277)) (node (lf 1040495) (lf 140749837393976) (lf 1040495) (lf 1040495))) (node (node (lf 10805715085) (lf 963869285229969460) (lf 1153040262600785952) (lf 10805715085)) (node (lf 12282405043) (lf 98964368638004) (lf 12282405043) (lf 12282405043)) (node (lf 52232641372183) (lf 117655797973078) (lf 52232641372183) (lf 52232641372183)) (node (lf 17114783975) (lf 7674584201973245181964) (lf 17114783975) (lf 17114783975))) (node (node (lf 14563877013) (lf 139646433083399) (lf 1153029269094957112) (lf 14563877013)) (node (lf 1515577) (lf 1080963973643927606) (lf 1515577) (lf 1515577)) (node (lf 1777873) (lf 1022439170599796748) (lf 1777873) (lf 1777873)) (node (lf 3260685) (lf 7305658328797149446158) (lf 3260685) (lf 3260685))) (node (node (lf 8338730055520019054755) (lf 131950321827952) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4094042145) (lf 1035930175722438714) (lf 4094042145) (lf 4094042145)) (node (lf 66528037642281) (lf 1022408385615937568) (lf 66528037642281) (lf 66528037642281)) (node (lf 3260741) (lf 1153043560330412052) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 548899) (lf 3244369) (lf 8191102048734865047574) (lf 548899)) (node (lf 8412526040113757855876) (lf 8855247897879028072492) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 55530505150531) (lf 125351037091916) (lf 55530505150531) (lf 55530505150531)) (node (lf 892971) (lf 1022424878559035428) (lf 892971) (lf 892971))) (node (node (lf 5033385995) (lf 3473785) (lf 855774099891585056) (lf 5033385995)) (node (lf 8707655931444491223180) (lf 9371972904725949218860) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 52232238784527) (lf 125352379449422) (lf 52232238784527) (lf 52232238784527)) (node (lf 132507057660081) (lf 1022431477776384068) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14161207443) (lf 1144014369836744758) (lf 8191147093527231856678) (lf 14161207443)) (node (lf 101716973740181) (lf 8486529193584326639668) (lf 101716973740181) (lf 101716973740181)) (node (lf 9076798001593970114710) (lf 1080990361923141722) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056379) (lf 6789068429939049660430) (lf 2056379) (lf 2056379))) (node (node (lf 1269909) (lf 139647037456468) (lf 140751985426520) (lf 1269909)) (node (lf 101717040758936) (lf 9371972910223507357750) (lf 101717040758936) (lf 101717040758936)) (node (lf 59930430971973) (lf 1022439170734014478) (lf 59930430971973) (lf 59930430971973)) (node (lf 3309861) (lf 140750240202766) (lf 3309861) (lf 3309861)))) (node (node (node (lf 7158066364012550996100) (lf 3342681) (lf 1153024868766679062) (lf 7158066364012550996100)) (node (lf 3825541159) (lf 837764094328520748) (lf 3825541159) (lf 3825541159)) (node (lf 56630687948871) (lf 1035945568885194828) (lf 56630687948871) (lf 56630687948871)) (node (lf 1859787) (lf 1022418282294476848) (lf 1859787) (lf 1859787))) (node (node (lf 9731940491) (lf 3473791) (lf 6936804522011184791584) (lf 9731940491)) (node (lf 401453) (lf 8486322028001467220020) (lf 401453) (lf 401453)) (node (lf 16174948497) (lf 1080981565829988436) (lf 16174948497) (lf 16174948497)) (node (lf 679987) (lf 1044959922616074328) (lf 679987) (lf 679987))) (node (node (lf 5838921751) (lf 8926167116) (lf 1153022671488221232) (lf 5838921751)) (node (lf 1499191) (lf 7896044233139708969014) (lf 1499191) (lf 1499191)) (node (lf 12765696389844703002650) (lf 125352648048740) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 140204310388927) (lf 8559964868217642598414) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 2214813711) (lf 8926494810) (lf 2214813711) (lf 2214813711)) (node (lf 9224227824150619963546) (lf 1080966172667117626) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9003074083391570215076) (lf 1022439171136667668) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3375413) (lf 8191029990041315360788) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1368199) (lf 3408231) (lf 6493974574551758274586) (lf 1368199)) (node (lf 15637815465) (lf 94563637772332) (lf 15637815465) (lf 15637815465)) (node (lf 7047028807) (lf 1080990361923141708) (lf 7047028807) (lf 7047028807)) (node (lf 16175177957) (lf 846777891659677752) (lf 16175177957) (lf 16175177957))) (node (node (lf 3288473615) (lf 94566926450732) (lf 1044939577892864032) (lf 3288473615)) (node (lf 1080961228892078224) (lf 963869282075770932) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1531272257522516036) (lf 126451891093588) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 16443539636) (lf 5682272791614206427148) (lf 16443539636) (lf 16443539636))) (node (node (lf 2214797333) (lf 117656670355534) (lf 8191327243009885143088) (lf 2214797333)) (node (lf 105015642841239) (lf 1144014369366573110) (lf 105015642841239) (lf 105015642841239)) (node (lf 17114587351) (lf 1022399588180606988) (lf 17114587351) (lf 17114587351)) (node (lf 3482023) (lf 855771899660337166) (lf 3482023) (lf 3482023))) (node (node (lf 1319057) (lf 1144039658738401380) (lf 1319057) (lf 1319057)) (node (lf 12685107381) (lf 1035930175722389562) (lf 12685107381) (lf 12685107381)) (node (lf 9076843046387410583718) (lf 1022413882771505178) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3309885) (lf 6936804515414115024916) (lf 3309885) (lf 3309885)))) (node (node (node (lf 1187973) (lf 3441009) (lf 855785094605373466) (lf 1187973)) (node (lf 1417261) (lf 8412679162496524402732) (lf 1417261) (lf 1417261)) (node (lf 15638143177) (lf 139646433132622) (lf 15638143177) (lf 15638143177)) (node (lf 17114718439) (lf 1022431477239513148) (lf 17114718439) (lf 17114718439))) (node (node (lf 14027071633) (lf 1035926879402246196) (lf 6789149506826970382372) (lf 14027071633)) (node (lf 12550856883) (lf 1035926877187506228) (lf 12550856883) (lf 12550856883)) (node (lf 119311441748119) (lf 8855464093750886432854) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577781943) (lf 855780695619272716) (lf 16577781943) (lf 16577781943))) (node (node (lf 7969822190145161576596) (lf 117653516222471) (lf 8191291218610912624696) (lf 7969822190145161576596)) (node (lf 3825655849) (lf 963870381855916086) (lf 3825655849) (lf 3825655849)) (node (lf 1712289) (lf 675618016075104270) (lf 1712289) (lf 1712289)) (node (lf 3195157) (lf 6789194530728616263694) (lf 3195157) (lf 3195157))) (node (node (lf 55528357437477) (lf 8926494840) (lf 55528357437477) (lf 55528357437477)) (node (lf 175925887369248) (lf 1144016568389943354) (lf 175925887369248) (lf 175925887369248)) (node (lf 108807751488355205353373736) (lf 1022418281220735008) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3227975) (lf 6789095455934860443670) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1335429) (lf 3391829) (lf 855780696290361366) (lf 1335429)) (node (lf 3691307043) (lf 819749695282135084) (lf 3691307043) (lf 3691307043)) (node (lf 55531042086981) (lf 8322138188) (lf 55531042086981) (lf 55531042086981)) (node (lf 909355) (lf 1022413883576811558) (lf 909355) (lf 909355))) (node (node (lf 13624254603) (lf 3219847) (lf 8191102054232423186464) (lf 13624254603)) (node (lf 3288686631) (lf 1080958476622889004) (lf 3288686631) (lf 3288686631)) (node (lf 100949364644900102929465358) (lf 126451891093582) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 141303419117745) (lf 140752723673156) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1220629) (lf 102263507599418) (lf 8191183122324250886182) (lf 1220629)) (node (lf 101716973625493) (lf 9371972909123995729972) (lf 101716973625493) (lf 101716973625493)) (node (lf 48934106603545) (lf 131949449314394) (lf 48934106603545) (lf 48934106603545)) (node (lf 1711436586065690684) (lf 1153002877996924942) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 10805747853) (lf 1035945571099918422) (lf 1153040265016705092) (lf 10805747853)) (node (lf 33539064422427) (lf 1080963974181027894) (lf 33539064422427) (lf 33539064422427)) (node (lf 13134568226422340206628) (lf 140747018821646) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3391789) (lf 8560181040999756775438) (lf 3391789) (lf 3391789)))) (node (node (node (lf 303109) (lf 3473755) (lf 8191237156723686408214) (lf 303109)) (node (lf 7046766629) (lf 8855274919476792344620) (lf 7046766629) (lf 7046766629)) (node (lf 98531217821735768226848774) (lf 1144031961552699468) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9224444023323630321834) (lf 124807321878576) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1171471) (lf 810742499852582956) (lf 7969822190140798730272) (lf 1171471)) (node (lf 925745) (lf 837768491838160948) (lf 925745) (lf 925745)) (node (lf 6107603027) (lf 125351037190228) (lf 6107603027) (lf 6107603027)) (node (lf 2007267) (lf 140752723886174) (lf 2007267) (lf 2007267))) (node (node (lf 118209782161559) (lf 125353251864652) (lf 7674692308155511570480) (lf 118209782161559)) (node (lf 11437512781245968695334) (lf 837769594302578742) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 1826911) (lf 1080990362728530022) (lf 1826911) (lf 1826911)) (node (lf 9445881521099734106302) (lf 6125012664882062114830) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 6375612431) (lf 139646433181703) (lf 6375612431) (lf 6375612431)) (node (lf 4094124085) (lf 102260219166778) (lf 4094124085) (lf 4094124085)) (node (lf 57731273252903) (lf 1022408384944848918) (lf 57731273252903) (lf 57731273252903)) (node (lf 3424567) (lf 6493974571253223391252) (lf 3424567) (lf 3424567)))) (node (node (node (lf 598023) (lf 3539303) (lf 8191075029336124031002) (lf 598023)) (node (lf 3959791659) (lf 1080958476085739564) (lf 3959791659) (lf 3959791659)) (node (lf 5973352521) (lf 131949449314380) (lf 5973352521) (lf 5973352521)) (node (lf 7584211047) (lf 1022424879901212728) (lf 7584211047) (lf 7584211047))) (node (node (lf 5435957261) (lf 1144008871808172039) (lf 8191246169420499304480) (lf 5435957261)) (node (lf 3557187619) (lf 98964100186164) (lf 3557187619) (lf 3557187619)) (node (lf 1761367) (lf 131949717749844) (lf 1761367) (lf 1761367)) (node (lf 8121147479) (lf 8191048000041778364428) (lf 8121147479) (lf 8121147479))) (node (node (lf 5972959257) (lf 131950321729614) (lf 855787295641927736) (lf 5972959257)) (node (lf 135802505322647) (lf 1026920777310126134) (lf 135802505322647) (lf 135802505322647)) (node (lf 2105567) (lf 1022408384273760268) (lf 2105567) (lf 2105567)) (node (lf 3178761) (lf 8191075022739054264334) (lf 3178761) (lf 3178761))) (node (node (lf 3422855203) (lf 126452897906790) (lf 3422855203) (lf 3422855203)) (node (lf 140200551866551) (lf 1144016568389894202) (lf 140200551866551) (lf 140200551866551)) (node (lf 66527500755045) (lf 124807321698330) (lf 66527500755045) (lf 66527500755045)) (node (lf 3440961) (lf 1153022669609173012) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1253521) (lf 3539313) (lf 8191201130125690634266) (lf 1253521)) (node (lf 33538393350157) (lf 963864886579478572) (lf 33538393350157) (lf 33538393350157)) (node (lf 6107537483) (lf 1080981565829988430) (lf 6107537483) (lf 6107537483)) (node (lf 13577312605488510992464) (lf 1044959920737026108) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1543675923) (lf 98964099989511) (lf 7231916400593078714404) (lf 1543675923)) (node (lf 1482805) (lf 1144013269855010868) (lf 1482805) (lf 1482805)) (node (lf 119311441649815) (lf 1035945570093285462) (lf 119311441649815) (lf 119311441649815)) (node (lf 66528440164409) (lf 7674674273965792755724) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 6107389979) (lf 126452897726548) (lf 1153043562746331192) (lf 6107389979)) (node (lf 8120639541) (lf 963870383869182006) (lf 8120639541) (lf 8120639541)) (node (lf 17248755873) (lf 1022408384407977998) (lf 17248755873) (lf 17248755873)) (node (lf 3326229) (lf 8191147080333092323342) (lf 3326229) (lf 3326229))) (node (node (lf 88255274378863047984037892) (lf 139646433427463) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4765294659) (lf 1026922977944174650) (lf 4765294659) (lf 4765294659)) (node (lf 132506789388489) (lf 124807321747488) (lf 132506789388489) (lf 132506789388489)) (node (lf 3375437) (lf 8559982887014198624278) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1335431) (lf 3359063) (lf 855785094336938006) (lf 1335431)) (node (lf 819747502366670982) (lf 819749696221659180) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 97926681115943860034904068) (lf 125351037141068) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 109412288176133264657432618) (lf 1022424878693253158) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 11476885643) (lf 3441021) (lf 6936768493214165762080) (lf 11476885643)) (node (lf 7449485327) (lf 1144008871808794668) (lf 7449485327) (lf 7449485327)) (node (lf 44535523155985) (lf 131949717749838) (lf 44535523155985) (lf 44535523155985)) (node (lf 9445818464107209818288) (lf 1044959921408114758) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 10182981059645284720644) (lf 102263507877946) (lf 999903582021730342) (lf 10182981059645284720644)) (node (lf 134702859460757) (lf 9371981916323250487348) (lf 134702859460757) (lf 134702859460757)) (node (lf 103972048106303450790821912) (lf 139646433427546) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 14093884496544902529118) (lf 6789077437138304417806) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1319053) (lf 117656670666838) (lf 1153040265150922822) (lf 1319053)) (node (lf 94905178115550791936065562) (lf 1144014369366933558) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 134705812644037) (lf 1022407285298987028) (lf 134705812644037) (lf 134705812644037)) (node (lf 3359023) (lf 1153035863346249742) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1351813) (lf 3318163) (lf 1153030366324899862) (lf 1351813)) (node (lf 11342766245) (lf 94563235102764) (lf 11342766245) (lf 11342766245)) (node (lf 1035937878814244998) (lf 8053801036) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7584194637) (lf 1022431476434206768) (lf 7584194637) (lf 7584194637))) (node (node (lf 647183) (lf 94564040146949) (lf 855787294031314976) (lf 647183)) (node (lf 7583703081) (lf 837768492777685044) (lf 7583703081) (lf 7583703081)) (node (lf 6107586627) (lf 8322236500) (lf 6107586627) (lf 6107586627)) (node (lf 2023635) (lf 6936615359831718608908) (lf 2023635) (lf 2023635))) (node (node (lf 7896026202252887867526) (lf 131948912148487) (lf 1153024870511509552) (lf 7896026202252887867526)) (node (lf 101717107957911) (lf 100061195894838) (lf 101717107957911) (lf 101717107957911)) (node (lf 69825364451407) (lf 1144040757646032998) (lf 69825364451407) (lf 69825364451407)) (node (lf 17249067249) (lf 855768601125404686) (lf 17249067249) (lf 17249067249))) (node (node (lf 6375530511) (lf 1080989263955099748) (lf 6375530511) (lf 6375530511)) (node (lf 68723570860085) (lf 1035930175722340410) (lf 68723570860085) (lf 68723570860085)) (node (lf 131407277777063) (lf 1022431474689376278) (lf 131407277777063) (lf 131407277777063)) (node (lf 3359035) (lf 7674566191972782178324) (lf 3359035) (lf 3359035)))) (node (node (node (lf 598041) (lf 3391851) (lf 8191093043734633545754) (lf 598041)) (node (lf 3959775267) (lf 963864884029325356) (lf 3959775267) (lf 3959775267)) (node (lf 14027399367) (lf 139646433427532) (lf 14027399367) (lf 14027399367)) (node (lf 8523735143) (lf 999900278990553144) (lf 8523735143) (lf 8523735143))) (node (node (lf 9731956877) (lf 98964972601396) (lf 8560226086891635212320) (lf 9731956877)) (node (lf 3691405331) (lf 98962086936628) (lf 3691405331) (lf 3691405331)) (node (lf 65427317923927) (lf 139646433460308) (lf 65427317923927) (lf 65427317923927)) (node (lf 8523800631) (lf 7674566187574735667212) (lf 8523800631) (lf 8523800631))) (node (node (lf 12416393367) (lf 8926494798) (lf 1153024871048380472) (lf 12416393367)) (node (lf 9076653869361651925142) (lf 1144014369366589494) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14967054497) (lf 1022420478901846028) (lf 14967054497) (lf 14967054497)) (node (lf 3293449) (lf 7674584203072756809742) (lf 3293449) (lf 3293449))) (node (node (lf 11476967587) (lf 1144040758250029158) (lf 11476967587) (lf 11476967587)) (node (lf 17047216314) (lf 8855401027962940342330) (lf 17047216314) (lf 17047216314)) (node (lf 66528037642341) (lf 1022435873004388378) (lf 66528037642341) (lf 66528037642341)) (node (lf 3359043) (lf 999903580813770772) (lf 3359043) (lf 3359043)))) (node (node (node (lf 1646745) (lf 3473779) (lf 140750240301082) (lf 1646745)) (node (lf 97318390292645) (lf 1080958476085837868) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535388921869) (lf 125351037190222) (lf 44535388921869) (lf 44535388921869)) (node (lf 141303419363537) (lf 114361960783952) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1812127763) (lf 1144013269854748679) (lf 1153022670682914852) (lf 1812127763)) (node (lf 33538930286629) (lf 963869284357554228) (lf 33538930286629) (lf 33538930286629)) (node (lf 122609976533143) (lf 117656066654294) (lf 122609976533143) (lf 122609976533143)) (node (lf 1693419988264353848) (lf 1153024868095590412) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 12550627467) (lf 8053751815) (lf 140750240579644) (lf 12550627467)) (node (lf 8120639513) (lf 1080963973643976758) (lf 8120639513) (lf 8120639513)) (node (lf 843875) (lf 1022420479036063758) (lf 843875) (lf 843875)) (node (lf 3359007) (lf 8191183109130111352846) (lf 3359007) (lf 3359007))) (node (node (lf 125905692565667) (lf 139646433460231) (lf 125905692565667) (lf 125905692565667)) (node (lf 13624713411) (lf 1080966173472718906) (lf 13624713411) (lf 13624713411)) (node (lf 8855486620552901755048) (lf 1022435873407041568) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3490125) (lf 6936696430122569564182) (lf 3490125) (lf 3490125)))))))
set_option maxRecDepth 524288 in
private def p39551 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf7a3adc8850eb6018a97cc4a925f2018a97fc06325fe07d298ac6430afa0ca419381e9076a165c3899313908e223444f531182be020a3bcc8950ef121ee44e887b0d611d763ae8062a61f4c3c08d882b0edf225c3b7530f88a6148a986c063014e4c2e3b18758a61312bc04147b7911a1eda43ec88d10fa1ac2976d30925da33a2984c53b0a8a321a930c6e109d249842dc5307901a1d8e44b8762a60b0f7c1ae530381de020a980c0b305212b061e283bb15814bfe3c487588ebb1d7408d88690ee54bf6291924380c6490c41652fb80c612ac97cc75b110a203a97bc2c301051e2e442878aa5eb272c4e78082a5e706a414752f1a3720faa977c16d01054bb629f8c7aa5d7052c0ac84ea8f4b1e948e052e9873a4b8429a52e786ca0d74085815f02794b9611981f4a39f0f448e752e38e120b6c0bb91dd0a5e4b863e487dd10754b7e38686e70cde1cda965c6e525954b7612b825f03e94ace9598736a5b720d42768823911a208a404c84110114b660788082a5af1f743e452d58f72214e4398852a5a719a405f92d1855e0a9a453c8a70f7e1c8638387210d520e62967d1eb11314b3644c883191521efc41883bb23f1497e385925ea3f31c2c0bb91bd073618748fc480191522002931c57f24c54b2e097833ca59310bc2dc527b8eaa49ea963c0e301854b162ea86788bfb17f4961c24d07214b0645487d2a57f0f1c15783eea57b11a404152bba486018a95cc38922ed4ade25e84eaa56b171430052b38d820eaa958c6590e3d218e431861ea55f19b439a52ad8dd21cd2955c42f2345226e38286dd0e4514362868b088e9b1d3444d52a9893a19ea937c7090c9249ba936c477238146fe384875524da49ea286c7090a1a2c945798ad70c9211dc8df926da4da20c2953c8a9106149ee38485310a5e185493d47258e0e1c92952c6650e494a8e336873a8e2f1c1432583c7055e1c5c950c3ef253f226c44e87d4a53b02fc7c6529b8dbe1c8a3aac705114e22ac3aa874d113220cc29887a58c1a1c4235fc10b02850b2e12782c4858f0b2c03c82c68a1b1e9458445078a1a1afc28352998cce4a5e38386df0e414a56383871125271e9c948c7070db6197c39045bd8afe16f238dc6490e354a3e122823f0b514a362c3858b044147168e2871e90bb1d5442e861e90bf187c152885f113a1e828d9c61f113222a442e4839907246cc8fa47518ea220e2945c649251314fc383871111321d5441888a723bd4a1e44e8832a50b1c7c8f4d1e910654a0e36592818142101c089802ea4ff0af433c527d90a222b293dc6a70e3d49e62c4858b005d49de36e85450e3d1ff643987fca4eb19e4939c89b113a21b2938d1b710d549be453926d8eaa2264388526b8e0e1c823d3d251114d1d4e3a987a68e4f1c1c39352698b761e8c428c88d10a1499e12d82a4a4cb095415882a487170e2c30f5263885e16f2930c85310e620923d2c54115c91c9e12a87268e9f187c41b887310c51c9e39388af0e9e1e9415782a4a4bf0b6c1cc525d84b60b6c1d0525b82c204ea92cc4b509d11c7e383871ea4af05b41c85255818e031404c80e101c6428480b81ad20cd494e418925191522262927c7070e4e4924154524d90e61e92925c70704b60aac39392498f4a21cc4575247818e03140118077027949160818124843f013c10f524390d21d72920c2f10d96043c1af523f87fa10fa91ec04f0b7e088291dc03f047e0774105432d86860e1a191c3230d760cb291cc04f0482087a91bc345071d041e08481070d9548d617483aaa46704ec378813ca4630b9c1af522f88be12c2872c15502b23d5286fc6c10d92141286dd0df21ca116486d50df88b6115c86f522d807a0594041522b8b8a118c90a52298b0e171c31b522783ba082410392258d9a0c9a911c1dd0411488619383230d9a092c300521b80a2486a90fc04f04c6088290ec241047e0a3290dc4030879486638782650c6d48560279214a42f013c1218082a42b088c0168440a42701442318082a42343b433a90e0a41f42ac39690aca41b161c38686e70d95482e0c18187065548260cb819d0655481e30f85bb10be22744274789912e1e22902c23f009e07741115203809e090411247eb912a1faa900c7050a6220c48ffc7550e33226438c51fd8e0a1efc3e387550ea2226441c85310c1a1c628fdc0bf038147e63578532a3ef09941498193076147d638386df0e4d47ce2368082a3e347bc38c88990eaa1efc43c83990c361ac28f7c6090c1e1ac41cc91ed90fa22343e151eb91521efa8f4c74d1155479e1b483eca3cb0ba419551e3906212dc20b8755102a133a2d3c5850b4d478637886caa3bf1c1c33284790e3e1a9c29647db8ea61f6a8eec1770741476e32583c90e25476638387250c0e1c4a8ebc8ab0f8322743e051d585aa0e628e9c39d0c1e1c4a8e8c707106220cc3aa874d113222ac38886070e3d473e13283aea39b174c37e51cb82ee096c29786af0741472617783e0a38f1c1c39188ab0e9a20cc23b864d238e1aac29651c78e0e199c12a8721238b187c455838b913a217a1c4c38b00fa0e228e1c3770dfd470638491bf896e14b28dec70902ee0e728ddc2af0cce0fac39091b98fa646de45488a6a36b192c1e38716a3671d4445851b1880611128d7c6eb0e7917f603b807d059d17ee2fd80810bf9) (ReplayFast.packedGroup 6 0x3028ddc57f24c146d69aa92e68f4b1c143d248a98cce493a44ec03f244d182e30591ee912f1c148e948958e0e46ea446c57f24d1222e37092c8910b1c3495947278cce1c9a441c6672495220629f91de90ff1c2c8ee48798afe4d9a439c70d24a121c638591d490d300dc96e4867806e4b92432c70523690cb60af832c90c719749324859809a491a426c70725350e76385839c8b2b15f42ca4119806a04622dcc57f0b7107de01b81f683f300dc0fc41f5806e07d220dc0390835106601c8418883b00e420e40ab806602aa053c033014d02a601980a8815b00cc0564131808a04c208ec0350239086e023821a823f00d408f441f8072107a08dc035023510ce0248432886b012421a4431809210c221bc049086d1c8e38387228b7715fc2dd4797913a1e5a3fcc89d0ff1205e44e8816908b227442247ab91521eaa1fdc8a907f52106454884c903f22a440f477f91521dfa008c86900211f9e43487e68f1b21a43c6476790d21d9a408c86910b11fc643488108fdf21a43f84747910a1d1a3f2c8850fc91dc644287708fbb22143f747bb8fba1eea3cec7dd0f391e163ee8784904f2104413481d908220723ffc8410ffd1e0e420878290c321cc43141db90e6076a423c87310e120fe446888a8f6322343d84819911a20623f4c88d108d1f463e887e8905f1f4441748138fa2204a3fac7d10fe91d8641f876090b720fc42d47cf907e1f3a3c9c83f0f251e3e41f878e8ebf225c3af4745912e1d123f1c8970fc51d0e44a87428f2322543c846b191061ac23efc8810d611eb643f86b08f5721e4358461f90ce187a3d4c8650c3d1e1e430861e87f71f7c1fd42e58f560b923b0c7ad05c91d7e3d482e483b71e1c0ed40638ec2018a3acc75f00c51d5e3ac80628e931d5c03140118e9200423a5c74b00211d1e3a380108e8b1d140085391882e191424380a5052607a42cc47c98f921f74459871ea71f150c0bb839b0d5e1c1c1ce861d0d52185c38f8833915622744198534a54b1c1c95243998e160e621d0c70b07410e6e385839a873f1c2c1cf47118e0a1c42298c7090a6114d638485348a5b1c24296452f8e1214ba299c7090a65165e2be85968b3315f42cc525b809a496a88cc70d22314b1e02592c6a647161c99151cf8e1e473a951c70d25454abe38692aea55b1c349565233809a48ca91ec24124794e3611f821ea51f16149475245807a491291fc051247d1afe02686bea4ef199493b52358e1e48d2911c23f244548ae122922a8443013c1104223809e088a113c04f044d11060288440888b0144222443f80a210fa21ec0510879110e0288442a36301448d847398e1a1ce239bc70d0e6d1cee386873a8e6b1c3439a473d8e1a1cf28d7c70d235d08960278224841300fc10443b38e1e0eca0f3c58b03cd10262c48408818f012c06345d18b0e174209ec04d027904fe026813e828701340a14141809a0502062c04b0189030e02580c2816b00ec05a4125807a049209dc04d027516a62c285a88b5b16142d645cf8b0e173a2e6c5870b99172e2c385ca840f00fc103420f807e083a105c03f0415083601f820c8847010421144278082109a212c041084910a6020842887571c3c1d543ad8e1e0eb21d7c70f075d0ec638783b0a3b71c148ed45ab8b0a16aa2d7c5850b5d4d963829364a6bf1c149af5357807e4d5a946c04f25193ba613b82731dd11d0e3a18010a717036406e90b4a713112c97c5387835e3de2060c0c10136027431b538580c604643b78758a70714a49bf5381a0c2426c0d78f6ca6ff45548a886f9225d4df615b82af15314dee15b8d40a6f311042c484050d954dde365811526e14dd6318826b04d21b2c9b9c4c3098a00ba9b8c63126e14c3e0a98039261d4dc631780a324f14dbe8869127066640529b6d0c722be0fa489f536b8056008c23e5369880e11f401184c6a6cf197c2dd53658e121c2c5f653638cce152c05f91f524920aaa9b0c64703e609ea9afc7090e0e34829aec0510a0d4d6e8bb83e921d54d6613283d1030a0a42849d0931f860c0c85c535780d6007c1055355809a013c1b247bf8e0a1efa9a8c57f0cc61b8c9a8535384b64d3a9a8c2190b754d3e33388a78e0a229a38cc6430e0a1c629a6c6430e271c14389534b84ca0a3a3cdc8730f354d268828fdd0606457a9a3c7b7113d4d1623c91c0a58302fc154479fa5821e7a8dcd1b907d943be16983690afa198c371821921de0cdc2e987bb0b761f7442b534384b6497a38ac7050e29475612d91d4a68319ac34d525187ae4462453c71324a2229a403c873100d47fe29d871e8f7f47fc3df533f914a1f6c1f552938e0a4a4c389530f899a4c3a99bc1f3266d4cf616a8306a2270da4889533ba5aa4cd2993c03b007e4c9a424c2e9079e0caa3d9c84910e61eca99cc2570772497a99bc57d0c8e0abc12a83c30b2e09ec3ccc847111a1e6298fc2af263d4cd61698369066d4cce316869ea66349343e251eda3da1ac2934c6630dc6086493482a8a65f22a43cf532d83e63832995c22b1c4d4c2e9858062a653018c98580aca64f099498d532580de01cc16251198cda1cda88ac03b007e1a6c316828ea1df00fc02090ef2232164c88a53238cd6173287fd17921fe164c8b35321a3d61f4a98fc25505494c76177835ca6370f44149531990e6212298bc70d0e1e)) (q (ReplayFast.packedGroup 6 0x1d9c3b954f585aa0edc1cd54f380ee0b32a77c477090d537e15683f0a9771b4c391549d82e20ec2a3cc12f0dca53aaa22c2d1076149ee93d9445293a2ffc41b883b249a1e1496b8177193e096c8fd91bd07ce5152a22d27b28f249eca228d4529671d4445894c6a88b49ec2ab854f19fa327c25e84790a5a20dc41a883b249a1edc4118785297604bc37284ed085610bc69b86e70cde1744108833b017e19a40e183e905514c1e0bb9444a4f749eca4e8751114620ec96b939f260d516610882a8a60f537c5d7528981ae12ac98380aaa4f753bca2c82ef2966538c3a8927b02e24f0ca319289182649b463454f18c2a4702a2ccb5928b21b7ca06872324de308aa77c5570e3a5204a2c54ed821604f2a75c36929d30b4c19c54e784aa5152a45c1772915539613283d10755538e45888a30e4a181c38854e182ee5362a6fc3bb29ad51161dd9444a9bb1bac1eb8736a9b718b41d954d98776225aa6bc25b2379522e1dd948aa9ab0bbc36554d38da6523aa65c83b0ea24b5c45894caa9a307cc2cb54cf85a621f2a66c61d074151e6a3c8c9ea9971c9439186170d520e82a64c3bf10e1531e3338724a98b1b5443e54c384b621faa60c60f0e2552fe36686caa97b05dc1cf549da93a05dc5e89345178152ee5ac948187ae0bbc37594810e6d518e3249462a973175c2cb54b78c86192c54454b5896e14baa2cd45929673364a138c5aa963105c2cc54af840a0caaa53c3e1295551665ac854f289a516429687511146529ca578710a94f228c38282d3078a1c4c3048649294e1f7aa57c64915aa0f3c17486390c92190c3258a47188e08148ea54ad879e48d2a55c3cf28b952a617493752469529e3728c30a94b1d3438951e7878a479aa51c2470599528623c86690931527e1b986fea93b14bc29884b708f231a2a4dd0d1074a416a971c2db25c5526610c92caa92f1eec3585495817e11d415594938ea6187aa48c649291d4ece36693b2a91f1c44a46c7a70e45522e16d9444a9134dd41d8543b8e721cec360943aa90f1b342d354858c3214b2a41c0bf1f4e4edc84354818c5a51fe1d98195075551f6048802ea8f71b8c36c8d34911b02fc4465479a68a335aa3bc6df0db2350aa3ac66523e951ce09784eb8a2a13aaa38c515099d51be37286d919f551b632493aea8d704bc21784eca8d31b8c3728cf4a3a3474493d546782b604ea971c83b0ea24b5c458887f0c2e47d241cc17725c614bc30b8838a8cb08142d454638c96291aa30c6ed0b994b5696a8336a8bf15fc371887ca8bb0ba41d652518cd24942a2dc5d30b99516623c84771825515e41f86fea8ab02fc33482a6a06306b481854538f562262a28c2110ba1513e09792b6a89b12f425b8caea89704bc37292b6a89311e405f8669092d511e16d839aa88b47f41cd544382c20502a20c4bd04b64b8aa1fc243044950f635986bb0e6e50ee31683aaa5071cac3949283243150e61f09162a86f187429a5435855e0faaa19d2530a6150c60b4838ea85f0f34148542d85d20c9aa15c54b25494f0e1e893c2a08b41140d98fa0a853057409d53d7896a4f5a5bfc76f0ead2d9e10286530b5d2d665b38b9916fe50a42a08b58a8532d24a13c649272e49b2a12c3b904ae0e72a11c4b5099d508613283aaa83f0ba436542f9903220fc43e84d105f21bfaa0ec0a5090d506e3699406a83322aca0bc74d0e2150563218710a827026c063541184ca48d2a07d40524d9503625b9400a817100421154098dce19bc39a5407a3a214b430686150e221e9c38f54058ea222c439154018f4a474429688ab2801500e3ee880ea803185438f53ff885613a29fec4170c8a12d4267881b102a4c6440f859509d24fee2e9842b0b954fe68b684e3204d4fc605f8f8ea51f172c2e78621251e4fc410f53f790b617a29fac7a70e254fce40e88a2a7e307742d453ef842210ac2e853eb85aa0efc9f553ed87fa10f29f5c71327d34b3c1cd53e78ffa206a9f2c0bf1f014f3e36b93bd0a2a47042158835279e172a9f1c4bd0a2a4b9a9f0c66f0dce17442e582450c094f7e0d6903481e7064c07953dd848a087a9edd2870a594f6620c87d100c54f5e28a84e8a7ab222c9e9c6fb27a3210444353cf907e174c37d53cd86ce0c929e5c7510fbd4b9e20b92e6a7931d3444453c782be04ea9e2c5d70df94f0e13283b0a78320fc41a53bf879e0ec242ac479097a213c42a92871012209c29a8499037213b29dec4bd0a2a47049ddc4e92773208c41a47c98f924e3a9dbc099018d4d6e9ad9152a76b175c959c64525654b9e973926ca767081419253b18fc610629d7d2530e254eb632587128f4b4a1c3a687a4a75704c43bc8748a75311d424c53a781324b1a9d2c09901854e8e2ca84cf27432074425539f8c921c429ced2530e294e6e28a91aaa73319249b39397a4a61c429cac0e501894e4e4038836a713105c8cc5367897a4d5623b852ca653091c1075315849e17fa974c4790a594b9e267881910694b96015813aa5bb11dc29852c98a0e1414262813aa567105c2ca529b84b60e82934c24f0c054996402882309d1498607180c4a4a30954430524f87fa1102096c079018104a6094812d24971d0c3a452478a2a1bea913c049271147de0199328a3df1c1498a51df8e164ba28eec2490719475638791f6a3a71c148f840c18096) (q (ReplayFast.packedGroup 6 0x481612292b493871be42c989c29b330ff4212497580923e6409f84f71f4613fc26b80471eda10e4231845f08ba48147d48f911ec6164c28184cd1e2e066c2bd4503800a014c02b851d083a1f9c416413f808e3db40248f9924563ea42818fa312ea01fc040845d027e3e440818f17099a25fc37c838f1f0125d62818fa300923e640238f6d24563ea40a181e50056040c78b88f70d9a10947c884cd12fe25d437c85931f020c647b148f783ca011c7b695bb1f021be44bf88f7099a0c0c7c88f630b4a1092281c0491f32058428141e580923e640f2899382c213dc281c4610a510d462e4822283cb07947ad815d008e3db40248f991b3236541a885030b92571409d4503808e3db40248f991b323654a14802b005204341118503010211021a8c1e51eb605740238f6d00923e646cc8d9506a60d641a883472482140c09e41e5808e3db40248f991b3236540f285031326493c1a98f8ea49f01247cc8d9503ca36640238f6d0b9257140a1850389fa140c36541e5808e3db4927835103ca5614a948f80ab0b0fa491c8f78a49f09041218f7907d23e0290ac76f0231264e7d180471eda01247cc8d991b2a493c7c89215240a48ac7b185ad1f52164c4ba89930a2a270a90ad21506a60d641a392410279485603f807d0882485420283592b0949160ad9244ac6b077410356338ba24f742e54efd9dfa440c13a913aac6303849d2562f8d1e1a0c31b562d82e258ae25e8534a8af21341b99457115958a61eb91aeac4f105caf5562584a205a41c85401896e14fca0054a98dda52a2b11c6430bae4f32b10c5350ea222c493b561fa8da4d9a351d3f50e3d1a8635186210d415146a28833a911715fc445561d82ba04f2b0dd2530a655866388925325d1585e432927324fd585638893c90df541b683681b122b94f5632d857f0bb24f52b09c15f028158469e486feac1f210444c560d9142211c33b51ff8dba47fab05c653052158262ef86faa9ab1c3ca6a5607848e0b12b02c6fb27a216e2b01c2ed020e0caab00d26b0c2e0e62affc7b1107e21f418484cb0dfd57f637e95fb907e21ba99ec377267957e617783aaa4ff190493f55f78be219ac34c55f58cda4ab2af9c8610f5957c6a8c926aabdf502c21183fd0a0957b698c8836abd7165424295e98ffe212aaf3c4690851579616987aaa6434c841f555e38e1a1bacaf0c2e70d95577e15e83eaabbb095c1cc52718cb21b4c2ef927124d54f3645788ad263220fc2cb86fd03d24f32ae5d5cb115d576e10286530519576633c85972baf21144364891912222b2aeac5df0b29574e4228888aba346dc93555cf85da048419355cd852a0a440fe8267005d572e4238678ab930efc38954658ca65192a54c70f295149c69388676ab8f0c0c0fa55c5821e043436555c381a202a43b287dd091610c2ae0c4cd01ee0472adfc2f304d20ec2adec6530b5156ee0af8243068e0e32adcc03301ae1d2227ac5c109ea1102adbc0d30066011407b875cab6b11bc30085af0c0656ce3278600ab6315a42b3869eab5f1b342d755ad899a0fdc20c55ab8092011481e55a98cde1cf2ad3c4190fa31f443b555a581025472a79c07d29e5568e3e88776ab431f4c1f652758c7a49d2acfc44f0eb5567604082ccab3718f4accc3c50e250d8e42387d886b70d8c360835aab2f054c07b84e30261565642987acaa4f037ca93559382221b2aac8c0e50185563e0f0820aab1b092c014810706421dd62d0820a8ed3017c02d806103ea1e3c3ba87692b17046400380a6ab1355d40fa558786960cfc365558586a21b2aac1c78b0eca029aac0c5a3084955fe07c811aaafb13fc21e557b8ede046aabcc43f0be212c2abbc007015155d63c78774aae70ff421155718b3e1092ab7c09101be030a390d1b723d61c82ab6c6c70d7a0d82ab5c70b2ad221843e288af0e4155a635286ad2acf49ac8eb8398aacb091c1055275a4ea1c42ab1c249041155861698369060d557e0e981f9043616342d88600a57b010495e555d88ae036c97c555b8b4610a2aabc70f140a1c3caab9559958e0ee450855578e1e55561e183b71475549e04880b497bb2f741dd8cf8912320fc37e4827904e2242a0dc53b28355496a929526aaa712f425a8cbeaaa30f1c518554f8c0e49aaaa6d1ed10e1552e36c86d716f155263d58886aa8f0b6c8e947978f2e0faaaa2d3130b29550e3548398aa830d141a09322aa7f033c06690a6aa7b05941898390aa77036c0688f48aa73059419555379d3638942db8eaeaa6b038c98b80c0aa671e3c3ac553186860502a97c75910b617baa96c07900ee0e42a95c3432a53057c1c75527877628e2a92c3c70772300aa91d3730a11548612d82a6aa3f0244061551d80fe0e3a927c45d249d546e92682a6aa3320fc456551783a607d2a8ac2830411544e6d883051c25544607182c4aa1f2f8c1dc8a76940b0f1c1dd83c51409543610c9362a3c31c3c17791e0aa1305740a0550381c2031293dd27b1a3249eca818d1b187a19243888899236e5422a85c1190ede1deaa84d2a51905541e0dc8f4eaa0b1ec418447978f2e1f52a81d27b0a9e33942ab948116b21b9461e8d190c9232ec25a8711113e208ca398d16a8bf0b4ca2f4edd86063b72a80c237257553fe25a9472a9fb0bbc1eb94db29b953ee17783d7075953e632294b0a9ef) (ReplayFast.packedGroup 6 0x54a67188e3305e20d6480a82290052082c2d086cb02264194a9481692ce306b484f552984520e421acc2291c6238cca948359224e0d1c1a5910d046208ac89e810f21e50d66a9496711c6238cc1178235047a4434879913d06b25bd2a94c2292d42449c0af9528ad9f007400a846526055a860818fc72d4201fc0b0815d22725b3c84f56a1847a44f41148029045e443411185c5226a00ac11a90f31c6238cc2e195c52d42560489983f705ee16c40818fc700c2017407a96ef2272133408e876d0fd610d426b8140addf00ac11a90f3047a44f4ac0913308de5bbc29456f5ad425712b77c22909ae5bbc8939529aa520e32b77c1031f8e018402e822901ea00a47188e33045e08d411e910d21e644f411185c50b8616c489a95c507ee5a8421a82f7242b48543f65671aa52449c117910d06a644c2a94d529227a59c41148e311c665bbc1a386ef221a043c11590f2addf057c114838eaa5308a4118823d221a449c1a39528ace308a401496ef227a08c411e910d2ce2449ab77c2f702063f1c030805d045203d40118e311c665bbcae286cd0c0201ec231846d08de11a489a9137227244cc266811d0ee61f9cad684811dda067c84f96f3add25bc60618f70addf040c08682290d660c9c0af834b071d043e08780292b8a5afc3ba56ed84464432b67c15300565b9c07a811b0eee20bc030851d0a46135c1be9127087a44d427190150216057cb679064add73dc4b74c1b3035e40540859064adcf1334b72c423226552fe17394beadc700ac1fa813d09ae10c2b70c3fd08ba108ab6fc18520c95b7606b848101515b6e2b2913eadb3022405456c7901e20343ee87632d8e5b5e2258430adab094404156d3837e3dc2b68d5c502795b3e0d690152a6244c2b66c10302795b2e3758738ad9309441c856c7801202a2b62c22f0456449c18b90f2ab3f0124acf56c3802a007404156c18026006c04156bf86320c3436556bd88961224253558b8ec6562ab5dc3ff08495ae623596b789e210f2b5ac30d041555fe1288600861f0494187831b0d95489e11a803702aa036c9134097829e55fa04ac095012e18dab59c4f32d5956062349580ac6b08fcb1a56b186a648e23aec0350eb95abe01a815308ae1d72055c087090202aab1cc6512c715ab60b094ec81cf00ec0738082ad570edc43852a1ab360f1495056a98dbe0da4978926aad4f100421356a5899a1db408d56a381f20c0c08c56a18b4248eab4fc16109e604f2b4ec047089e16dc3ac879304355a6e016820aad33490408d569789f6043c09e56958216496ab49c22b03a607e2b48c251049216a29f6c45d27d947ce07891f2ad1f11b4258568d8072114c95d568b89c6371a422c845109d5a26b448e3107d23942b44c3e507ce38bab43c09924f159fe318967ead0b0134027956cad07367c7058e51060a368ab40c0cd1b1159fe1499565052159f66ce81531bfd59ee2ec8cc2acf3120406b80acacef0924a9556698602054408c5655908e20da627c587189e595420b8c5718a317546284c4f8bbe175c627841719992c4e2c28587161e2c4c2ec8b10accf599c74a84511d4d4caeb34932b1c2559d61829516ace71a4c2fd4dad82ae053c6d65671868e088ab37c773023559b601f803b052559ae06996538112029aab2c5850b16559258dd6531635367eb358da505fe367ab35c30106063832a9cc3892a720e3ab34c2370462381ab33c45908aa3a3a97fc1d325fd5996b3087569ac7034c06d8d62acc71d6c3ab87652b171dbcac556618ede047ab2fc0e30599597618b922aacb7011c0218d76acb303e4987565780fe02041c852718c7649c26d3cda7099a39f2b2ac5850b0e3354667ccc70baa333ab29c5d51641594658885d71631593e2c2858704a2180403f8390a45716142c5922aac9b396c72b84811ab9592e2c98dfaac931f9c3be564782be1af436285870b1210fc28556459d72590e75986f91cc9590630e8532ac7f16142c5824b04154e8e3228417274558f674b84cd1d6558ee6fd84cd1bfd58e6161869eac6f16142c48424ab77216c3ac558586ce0faa99dc6e326a2086499d54658582094434d47ef807a1fba95ace131b620c0c730524f8b0a161c6658cd90baa334a921ce6107d23922915c249041548162c983069d3b37bc6f283031b3925fe7028e6507d2392a4bace9d1d5a138c6e148f7848208823f7c105012649e22cfc6590da649aa281c6cd28c90c86231920480a701140298f3083cb490c28e413f889a0fdc26684350a3e1fbc41640578ca6169a029c0471eda01247cc81e500a60d1c7c080570d9a264c7d1832108c611747d4813f1f210c8636680471eda01247cc8d991f2248147d4813f8df2270c4bf8f63099a0c8478b405780923e6402b89931f45015e9228f17008e3db402983471f0207940248f99027e13347c8845d00ad04fe0238f6d11ca0c0c7b1923b0b423ea437c897e80af491478b81e500923e641fe80571b31014e0f280491f3204fc27b8fa312ea48ac78b80531f220ff46cc86cd00af167c47b8fa880a748ac78b80491f3204fc27b8fa309ae011c7b684cd00a62394281858d24763d8c18195bb1f01014e26684d70006014c02b82f7023a49063bb882f0a3948ae4ba80491f3204fc27b8fa303ca011c7b6924506420c6c3668f631f0236647c889c31f52)))) (q (q (ReplayFast.packedGroup 6 0xa2e1458627052904ce24596f081573f1c099909f015600acac09133099a043e2b5913881573f1c0559015021e0d64099909f02ba0bc402e80f5003a00543ae80c9010611b489b80d72443067c776410f9c6238cc0a981512272449c087837989f25bd21acc029005601240239221226a443409c84630b8a11021aac0490eb904ce01596fd1f8e02ac80a814f05e2017407a8023003a0054014835506f244dc236808302c204cc89c84cd24420d643ae52218092011c89a835122190de61aa82f1015640547e380db0eea44e40b0846f06f11dd606d814f00ba03d4011838d899a1d7402196f086ab3f1c0559015021641940a782f100ba03d4015807b00ee03241aa913706f244e4266875d009206c489a957d22750de67e3814f015640547188e3305e204347e3803500ba00a44c98529226a135c27c84f300925714087913b0e921dd491084890fd616c421b43558192053c02e80f501ca3dc4021875d099a159c89c42f181564054015844706aa44d4178913308a6042689c84f7087902ae0158109226a118c17891330156114c2289139226e5ae41a4d13b01ce06d484f40e782d603bcb6140ab821244d4178913308c63f1c0a38045006a017400e802900560de427a952900ee03243ad87650692170484f80e701de038477691371ee202ac137820704120bb491243498046007400a80291c6238cc1a496f5065e4dccb5f838caa530054909921f82d6427c2e0c463005606d4b5b913a86f3042489a82f122663f1c0a38045024e017407a8023002a44e426683790b82487c909816f0eba067c776924181965bc290fc4cd028e011402e80f501921d722e0c147008a017407a85c10eb91f8603b80e701de3bb424091368b83118c00a802b0192484c0b4909f01b655e489b4379821244d417891331f8e051c0228127006a0174014820b05ee0bb4ae08773257603241bc83270d72045405c96fa86f300a41058463005638c471986010b825afc262843c82133f1c0158355021244e41bc96fc8b87035c89b437989c6051c022803500ba008c01483f7099a170cae082f70416163420e87e10fc61fac1bc87568b87138c022805d00461db43b987eb25760de621880c901765bc2084c35502123f1c23782f12266170c1978127003a005401480c906f2020a2e1c3f7065e051c0228127006a017401487490fd6170c90f8223071e4dba90fc46f0b6210d426b85288b870cbc093837982da087c9b7435588920bc489941099f8e051c01a810922720d54273836b8aa644ea1acc0cd2de10d56237804500ba03d400e801502621df495d80c9010605ac84f80db226e5a3c348913e869311bc022805d01ea05b4b6196f50192135c9d542f180565602084c02900565bf4acb877b0ede051c09f95c10b1a0bdc105405d805208a40308359202a04248938235047a43cc89e805d08c611bc2349135227244cc1788fc724820bdc1b5820b0b1a04fa178c109224e08f489e823521e608bc8868229005238c471982f080bb0424893823d227a08d4879822f221a08a40148e311c660174178d58d0b86088c1aa913080bb0424893822f221a08a4014805d044104fe26683f72b2e592420e405d80560424893823521e608f489e958122663f1c117910d06b2405402e85b10b8a44d417891392482138c1bc813e85e30424893823521e608f489e822f221a00a411483490b861dd41ac90151c6238cc178852902d6427cb848359202a0444b8342f18212449c11e913d046a43cc0148229041616743ba8207045e44341ac90150046007400a8e311c664dcc17886cb0522044483281ad213e22760b580e6869300ac0849127046a43cc11e913d2b0244cc7e3822f221a0d6480a822905ee0bb41939221113a1b342e285bf0c0a44d432892412b6244e2178c029243e170c10f82f10d950c8628f957b10550c6e2d1860082130d241ac9015045200ac19091352e0a0bdc17696f902123f1ca94832b2b020c6aa94c1091f8e5be4b8282f7064244d41a48359202a08a401586cd2a520c6e89992412dee44e2084d6f92e0a0bb41a48229005238c4719810906365b14365910d0b86088a920c4e300c20174ae084cd24815be601483492df15c161a48388adf308a489e8231043e44322e4c1b91ee10d462e2822286430d241ac9015045200a47188e332df244e419083511f8e50c41c4838f213e0bdc176832b00fe5c1489e8231221a088c2e497098d96044cb83c1ad20c95c161ac901500c20174015958122661334ae08777105e1474015970389ae10f21a8c349045200a47188e3302ca041c1c696c506a24432b80d1372dff117c21e432186920c841c456fba74a3dc2190c6b90d6638c471996bf0d9a43cc1158237221a0c8489e56f9869208a4b7bc16d071d0d261a490f304565bdaa94c46908490d261978359202a017407a802b2a521bbc1a486f1221a08c489e96f522725be489a84e302621dec3b787e32df60bdc18b8fc72b825bf6ac09132adf701841148029041616342d1913307ee10742668fc702ca5b22b7cc463088154a6a94913d04625bde886834122615bbe07080c280af081c02b820aaa535bbca9456f582da5bd2b77ce311c6656347e3832f00560bdcb5f8385098a560489996ef22725bd62378528addf0d6480a805d005657043b687792b2e44d4b50c4630879) (q (ReplayFast.packedGroup 6 0x17407a801d002a3f1c02f913d01ce02ac89c845b05e204d4190815d065a44dc07796cf010644cc22f84cd06aa44d2196c2f10642057405591391f8e0d242669133065a012402191351ee2117407096c2865b3f1c07a82f10216419419080ab2272039c02f913d08b6017409a803525761dcc08c82f70eae1d8c014819f1dda0224053826f040e43cc1819127065a44c21a4c2f10642057409a805f227a02ac89c845b01ce3f1c02e80f5003a00543ae811b0092010c0008773226a3dc43b380e10106117489996dd24410c8609a82f100be44f4055913908b6039c7e3805d01ea427c1909137069244cc2668775261e1d7403b86f9008e449c8868347071d0d26085906508b6017407a83490eba01240d89135227613fc9f6434980460de403d96f286430bc408581ab1f8e04d402f913d015644e422d80e700ba03d401180eb06d60e34899413581920bc400e8015026a020c0ae909f052b03340698348826b0d4409a913505e2017c89e80ab2272116c0738fc701ea00a4232913307ee5a943f58295086a16dc1ac910d068e449c37c930e852b008c0559139026a44d414a8eed09ba44ecab78f71019a158c84f42958192490209ac0c905e202ac89c8fc7004613d419081352d86117c89b80c3052913d626696e122650c860738fc701ea046c06482f100be44f4055913908b6039c00e80150eee20bc190913308ba020c0af912709e31be429143218192017c89e80ab2272116c7e3802b0642427c3ba970086430bc4064815d09e25b0a178c05f227a02ac89c845b01ce3f1c02e80f50056405402282f1226613343ae832109ae138c89a843d09e3117c1a8d13701ae03441a4ceed2ade3dc2190c11b0eee20bc22d851c85e34054022805f227a02ac89c845b01ce3f1c01a805d06a20c8484f84f105e20d22278c45b06f20d44022803500ba03d4232913701b61d2495d87790ee604c408c836905ee595c893437980565b9a1a8c02b09ae138c89a845d08790c861a8913508ba4054022805f227a02ac89c845b01ce3f1c02e80f500560c8489381692d860324b73875c864344d422e845b01ea00ac37c96e706410d4680a804500be44f4055913908b6039c7e3805d01ea00ac1a895970ef61de43b7811b033e3bb4adc913708ca5b9a1a8cfc700be44f407380ab22724054022845b006a0174014832f06b20d44776956f1ee20dac89b848b01a210dc3fa806286d700ac232842286a300a4197821f065e4054022805f227a02ac89c845b01ce3f1c01a805d01ea4dbc1a896cf070e44dc17b80d727090d662d885b72dd90bc606d81e4852b03447b840ab8156427c14a913508c200ac21e84f709e20bc480a42958156427c14a8349a26e008cb7495911ee10a56073805f227a3f1c01a805d0156427c06d844f009203d495d877302320bdc14a9015035a06d4832913b226205f41ef872d24ae4db214ac0ab213e042c83281b106d502ae055855f227505ae19783d881570d2489a8295202a011402f913d015644dc22c816b01ce0174273848906b2119c89983f708621facadc8eed03765b7a1acc01d002a020c07096d286930a5480a816b003a0054230808301c23dc42af81bf22750a560b5801d002a0a5489a8461039e020a14ac05f227a02ac89b80e71f8e00ac14a913308ce108a14ac0490216419422c803500ba067c776810f8112035c98596dc81cf3f1c0a78153021e427a055c46b01cd017e7e3801d00be02ac0a78153213e0a5489c40ab80be02ac8798fc7003a00541a4913908de0a5484f83590106037cb754359803a0a5484f846f00ba03d4014816102da4054893830302321db43b987910f1a170489a835906f20cbc10f437981ea04643b687790262139c9b6855d22750d66886936f2abd0d460ae816926dd0d267e3835900be00acabc80f500ba0d2489b96af01b6067c84f434980be3f1c1ac802b2af20d2407a811b0ee60174236835122665a340cf909f019a547c7b843518056108a1a4c05d01ea032407596af226d017e7e383591dda22741bc805f2272054c27a80f500ba00ac1a483512b1a1d74226843d226913d602e80f5088e11b42e1875c86a3135c776889d01ea3f1c1bc805f2272054c08d876d0ef21aec35c86b306925b0c09a9015022a04c4285832f00524e941a88f7126de5ba40b4909e869303d40a9811b0ee60d6402e802b01925a34ab8913280bf0d6402e80f5003a0054015846f2ae244cc02f9015028e13d4041852901921d742248451226a44dc278834889eb051c02e816b243e427c89a84492b6d017e237835900ba03d400e801502c2020c064805f0eba11244c9913480bf042c8328089002a11bc00e81610106017c0a78151213e449c07387e101c25bd489b8f7109ae13dc89a83f72b850de67e38e311c6613d40a3815302a2405489c912706f2571227aceed09ea0324ac6c0cb1ee255ee01180c289eb227407a8fc706b20174015875d088e13d422996e489eb3f1c44e835901ea01743ae8447005644e4b728447005638c4719844908a244d489b84f501ce571484f85c12029104e223858d08261094899489d9f8e00ac44e91392af31334899952988d2108a1acc04506b24052912d5c509f214a244ec46f113a4054085816120ca14a42b584f3213e06c489d489d8ad6427c2a982f1836a44ea14ac46f1139) (ReplayFast.packedGroup 6 0x1c4c44c91eb0dbe497c30b93f4aabf226430b955eadb70994afc56d38a8605dc39287230c2e185435391dea58b0adc96256cfa3b61e9ca6341c18cce152c05f81c10e3d5b3617783b0ad8f11dc90055fdabfa19e29fad3f524d54c262569308ad8b572496794c8ad8717549a855dd85aa0ef4aee567b8bbe59eab5ec36d0db21bf2a4ac669292904a60228128883f0bbc20f54898e1e5222ae1c63d2b85023606b808cad3b08c4b4e430f82ca0c3aa2bc6d328ad55760ab955c90ab150442a53bd8dae4ef2a39c6e528e54dd63879374a6f301449bc5255809649528e5c70b23954c861db9320815b11440565133889a44ca2e1c63d0b85170631e85c0827f113409f55b7829256daadac2512b6955a63089568a9ff1b94a7f48398a8620e23e4c5430f915a663379698ad47196494b44f188b613c2886c15122193bb62328eec8fdb01343f6567582a25a8aa5fc585297d571e1159674a8cb1944a3255ad889a56b2ae0c14d2b814f1611a95c6a4f714dc93d52e38a864b8a2c0c6d527890fee2c083fa83b7160c0ed56b988ce14a2981c0e926050c6e125831aa26f092c89b499388da264ab5ac2492d695ade0ad96ccaa2f08aca8b55d58c765752b3fc6232cfd222e330888aabef193cafb557d88be55f2a8ac2472a2954fe068953eaa770374a9d553182be54c2a31c63d28c552de31e94b6a8eb152ca3a48798db621e292ec70b24b921ce375887280a7010c02956af88ba3662b52c4672c6d56a637395a896cf1b345b3538d83ba4e3291fc45d247d488e01f9222ac07578c37584012c0600bab4cc6e72c655a3e1db82b726415a360d981b51efd59c61e282b7267e566ab24c3d72bf1570ea0c9296913b0bb444e55978f8e1d44299559386e61bf2ac6c171278555e60a99698a6434c84b5554498a825122ab8d2d7114a1c52aafd1eb0731556eb7085caa90f4b841cf541f8c0e183cab353d58dde17429b7c0bf0cd2152c38f88af249a201c155861d09314bbe12692eea607091c14182cea483091c103522588da1a541278604a44321ec3da8336a43f115c06e87488fa311ac294441fa7860b1218dc469063502b606b8481083e1f4405651f3840e521c104406180c2016405687d1083546ee07293a4a27b11a4aad5139849a53cc1c751378b46082a89ac6510d3944ce26e852089e3056427847e580721f943ad800508314436181811ea1e700842114fc78c4218b41464eed808203ac0418021084938ce07580b498fb093c8f9409f8142027c31b49938d2a49a244ec2eb005d20b601682088feb192423b84848fdb057498147e18e1e507a3c8d3c324321dd60bf817d24f11d1607180c08b9311d424245c3857a2194939867a8b830adc33c45238b12161c36286bd0a0a13d622f843e886310c463e854119d510c62a3853d1911104e32e82a6871b15fc32b885c86f33e842718f9486d73e4478b84cd1f4507060e0878311610d66370851527a90d46310873c869319ac2e5432d83e643ca14ac42f0bae46ea055c4ff02790236b5e84892d8d017e0af83430275017695d882d0a41003e02f808100fa003c26b832d015640540818fc700be0204015808d2dce0172046c44d011a44d202ec0ab202a003c1a8913509ba44ec1a4804902063f1c07a805d0eba0a54b6d909e86a300ac02f80812e06003a099c64f0b51003e099913f001e44d4055901509fe44ec085906503620bc62b8909e8267003c89a805f01020426015843c811b02ac80a805f010200ac046913d08b60422046c02b0156405402d834902063f1c085906500be01e402e80f5004609141258251221a43cc8938303011a44e4178811d0ee61d9c3c695172d2609bc20996d9016a3bb2046c0ab13264052007c0ab202a017c03e8081005638c4719800f089a11242279139226644f4ab89224801f02ac80a81031f8e017c046910d0486449c11f90f306060d2408590650102017401596a30eda1dcc3f5878d026644ec1a88431001e0fdc1ac81f886a3017c03c802309225bc2099c0ab202a040c7e3803500ba01241a4805f011a443411f90f30486449c08590652d461dcc95d807900460a5484f83510266158c89b4351815640540818fc7006a017402483490ee64aec3b687eb00be02348868243224e08fc879830300f2008c218800f06a25bc2046c05f00f2008c04696f086b344cc2c6842486ab06c4832408d80be01e4011808d0266124489b913b0ac65ba484f408d81564054024834902063f1c01a805d01ea023400784310fda1fac3b78749019a034484f913702360bc42ba9138811b01241a480ab202a040c7e380350216419402f805d011a10dc2db913d04960944879912706060d4495d87732d450d461a480ab202a040c7e3805f00f2017407a802301963bb405a811904de5622046c0ab202a042c832808d0092040c7e3803500be020407a802b0fda1d141fb96e4869302ac80a81031f8e042c832805f00fa01e4040802302a644e429484f32276030c0de8f70865b14a489c43218226564a09ac08702690bc602f808106f104d606580a8815702ac84f805f00f2008c0618f710372062483240ab80be01e401196f280bf017c082810320ca4054055967081cf11ac04140ab80be058c05596c3020a4194081901501c21722055c05f0206405403d810520ca008c0dc96f080bf))) (q (ReplayFast.packedGroup 6 0xa44266865321661b3cb53501d87ce45740da81b7203a5e9c7bd416387a24f0c17a905d20da491409281631f9d41b61e8857120d90ffe1ff847ca0db06ac82890b9016602c40de80c31e9541761f3906c9f6f0adc5cc4351811a3edc04684831f620ab41c4972f07a253948e785572ede1b041a89358a03f0adc5914fb785de53927d8c08d203e1cb4394872b07ae0f447d8817102fa0e9c7db913929e64e9c09d905d21464274bd484b7031e0f4484e920f05ee09bc1c98323064e080c98182850d6e0b348529219019215a4239853310761f6c1f783cb0f961f343b88767014e001c04390e502323c32907c3e5215342a481581b71e4142a60da81b31f0d427680a909ca147073c0c182cd04060c8a82ed01f07ae023439687290e563ec40be8fb729e604ec9d391392e5e41742b8909da1723ff40df8f4aa0bb1cb480ad68d204a06dc78f4fb7874e05f41e883d70e521cb4132826f0726417417b95db202a0bc41e587cb0ee2483c84e85712146063c7db50a385ee045c0a8832702321ae407b8ffb0d7e496c28290a92d5e1334851520faf5644a60c2943104060a2a82ec72d07125cbc80a909c9f630f449e196fd2b7e0bd41c4972f225253cc91c813b1f6215c47e7d051217206ec7fe4fb1a7860bd4b7e94f3024a1b2436383d12b7e071c0d5803b016602c414393030ad20b3406192190a1201ac127802f0b9a0ffc7e7905d241e0c147d881af1e1d483e5918b2516022b9c1ac8b1ca0bb41740d78f5ca2535cbc1c49129213b15c484e5129ae5e0e24bc14fc39f563f0c0df8f0ca14b3b8475e81bf1da1427e1f2800f2029407e046826509060f44a7291cf2c920bd409683892e5e53cc9d38f7d0276155c80f81bf22c5120e1e69410811b4df4046412d87125cbc894408d825a05f40b882c72ef20e941d3872d0e520f5c2b485710ada063c0c99015213e483c85490a71f6e3b6c26690a32dc2429426e808d09065eac84e978d2e5e5ea413c83272ece1ae4366850519e55eae02f9799274a5e6a80ad0151edf5eac02f813b225a01dc0db93a51edd5eae80997852f324e92bd4cd1d06e62e0a80ac3e5227606d40db90151ee25e9e09d97a580ee4e92bd1c4b70a825e8623c8534a553196c954579f8a8249b2bceca99153a2a0cbb08a8caf37483c7fd81bf1e915e16bc281b51e3b06dc78e57918422218abbcc2c7025a05fcbaa85572ef2450abc7c3732e730864b9c578b9ee606cc80b412daf161cb41eb97910e560b1c3878571025a5e3cb97979705d2413c6f5920f076206f40dd86271e923fec060952700ee06ac090813a825b0f5c387838905d20ec431386311e72413c90781bd03763d240968ffa9e733ce40d781ad036240640968f769e7341a40da81b71fda3ce4096c12d2a555e6603c8077071d5e5e1f28354a0c7418c8969783037a42747b79795839e0302bc9c5d90cf15e461e7972f058e0e242b8978faf064272b97d72f164a0da45ce572f86e65cbabc6ca9d06e6289abc5c2c720ce5e26bc3914303625d52bc3c5650a9e42840d781ad1ee6216480b5785a25a3ddc02f81b32031404e89681b520250d561aa913aaf07418c0d8912caf032c2c1bb8d1caeff3504bbecd2b0bae34dabbdc5df1a755de606381b71ee55dde2bf86e304324882bbac1e9040a5dce6999767882e5d9c8acc4b722b15dc641b915ba6321ff49c8515988ee14ca7e7cfcf22b613348ac576fa2ae44a41f390b0aedb1b64aa4970aaed718ec2ef976b2ba957662ef865d2bb15daeaeb8678aed31eac4215767abda1662bb2c3ff0c6d1e7e3cf83eeaec709341c757618c76177c25b841708ee1654af68532aebf197433c575d840200babadd24d0c82197412a8861082637a40db8e44aeb342ac6f4861f837a187c3a982a6a92706bc0d882a71c8a524aba5c7091b9a5d2ababc3e107595d562b890a0894f018c40984a6aea75b842d6575198be0ddc56d574f961a0ddc68f574d8dae145437f4a9b855e0adc54d5743ae862c9c1b48b9e8877014421d802e865b0f0c196574b8e9e14caba4c5d51a7d2106420886aae8f058409e5169849e0b3a811d1732046139c8b457458bb234a2b53d6a70d955d0e1bb837315695d0625b8532880f101c263573f9a3e329429c8d00ae7b14a40b0816d06b55cee28a914ea35f57e431691aeae731b5432b85d90b764f4437e57378c8209f2afdd5fb2b255cd6b988888ae67009c26357318e1212dc43d572f86ee2acab96c0e3059d16f642985bc9137152444d572b8a861c8a9edc5430e4947fe8ff84bd0a764f6c455572988c61812b93c6510d3d5c9692687b8ae47174c33c5721856e572ab8fcf812a623cc2b8ed3b7018e026c1d8571b835e3e2ab8cd5310282056c1935717ae2257ecb8557158cd20abc12a96f8ae2704bc29e904aae23177c2e0570f8da61b7c5b4570d8c86165ab85c5df2b255c2636987d50fa61d348db954f0e25170632e85c0ab271b64ac95707807e01cc01e8071071e0c8aa19c47728665052b82d53906495c0e01684052d315c060fe81e6adfb0ba49e156fbab961b4c1f18890adf311e4a499454ade71944132828c9123177c448859eade356fc9e18208addb06cc15355cb8cb218ec2cf85df2b955bae1e182af04aa4d82b74d4dd0c5a5922b73c3bb04b64d34967925eadcb175c9a856df8776) (q (ReplayFast.packedGroup 6 0x1f661aa913b07de06f4a8d87d89b9b18fc32e825b0e1637341ce87c50f36211c4309737209f11fc33d411184b605dc833872d20d215c4088904f0f4206dc20949e98e5a5e1a4f2c65d124228ec32082550e7e4df44f245a9ab5e54a42d449e597664d945f684b708ee155cba594930ae25d62490c73f07a6248462e8c031a824dec31f93031a3a502c6974921924227944f483d30e7e31649818d191a561914a05c417283927a649089e513d24c0e1e9870d0b0a194c3668b670a060814234828b1f8e502c05995e301820f647b99067037a5e1c8a149e98cba096c39f94cf2ee612dc0bb974b0f9a11dc60b49e58e7e0adc68c8c5902ee0adc4f289e905660ad412d826f05ee456441a883b107e4b5c8de94c307c61aa417086fd0dfe174c28c851b0a061d5c98187890c8a219cbb3541d8e1611dc0bb968d22b207a441b828b0ffa5072490c3d30e7e2ffc18c865d1242247c3868bb3149618fc2c286cd16ce140c10295db0ba6099c13186792c0621bc59c883f2b2504160468104aa1f292ca5fcb670a0652fc200c4012a5104160b8873f020a300c6a0937b04b61974a878a9d284a5a9e3e2924d28aa328aa87c3d318061c2c39f8d4102e23474a878c5d299e34bc23b857d0e9d13ae36b84ea9497292c5d955d996ce54a428154cf8c7e18ec6254a4baed62fda18cc2b717fd041608283190e7e4df40b88a4b17da2a0c12d94250f8a493480bd455190d292e39f817126fa4d94525847722b204442ab883710761f5496b83ef038e535c51d975b17fd292e9be817114962ecc12b87cd182d0c66082936502e21cfc1e9950f06325dcc1b39779007e07a480b800f0302533c013801b016218e4ae6431982e2543c18c9772aa1f2d9c28195db08d2099c211938b8056060218cc3190faa0fac80bd30327164564bb0883b17fe4b5ca6b4319a50e1f048ac91f91765041639f810526fa543c1b383e52eaa0f641739017295e0ed40b883190d9a063c193550f820a52bc39f937d2d4e57642ae854f22821454a8755d9a2861504aec56a78e7e4df40b883d90e5a4edcaec85412f4644b47bb883b06861f6c80c81b307e1576652d83b9178952be5f683b91505405e5d983b914950c66bce83b917ee5d845ff4111a50e1f048ac8bb3284a292a082c3b526ca05c439f977504a6099c0c0810b022204148099773063212dc1b383e307ca5de4ae7975503d21acc1ec94cf06c2181c30682110a6620dc92682a4a0271b34a574319896e5dd413381810226042c31883b502e21cfcbc185572d4e1834299883b0fb60c6480b9755036a450a18cc3d907e2578c80983192bb15e0e39f93032d4e18ec3228c58aef30a2c0c58322aeeb0ed4aed8d8d0e7e18e4b5397739a163464bb7cc410cba0adcbb5c4172ed55a9e1da936502e2533c0f495d983260a2aa67d4cf2d1a312caec8c58ad1b11dc8ac9767106e20ec5fb8d2b25ae197412d94c30d5a2182a67d3032ece4e2e15b8c58a6070adc69551c9a2b25e8c60b5129af3e329a16bc6d9299d0516b7085aa811b023439f814516520b5c5508d4704aa0f0c157837707d61f649269455194d40762e985f120394176376932285af023439f82d7081b473c8e493c285af023439f8651028a0f44690905d274e0b0c1608693055a05c425b935f1a8e2ca41bb8c6122b220d441d87510fb60fac1f881cb03920b5c6908557194e0be605f85411efd0b6605f8ca685af20fc40c8b291a8e28044fd89ff0712595c19796db068648b4aa08d3f0afe1b543ef86fd05f20b5c16c82fb0bba176c28a84d325761d24206877d0e8604c405e8f08a0bb0f441328d8d83260a423e7c07d00ee0b120a2c2e9011a1cfc1e7935f1a421f3c9e194ab0762189c3168631028a54d439f8aa118c219342ab8ca70a8202fc6c697149bd303a405a4145879e0ba43e783b10c6218b4313808d0e7e4f0c550814518c2023439f82af1a424d7c387864d0aae15c483197971bd25c5465347cf811a1cfc690814502e24174156868d22521f3c550474f8e9e4562894c171079e34841748265276634cc63086452eea4294872c18b05254176046873f02e2348482e8aa1055e1f3e12a87cea14b0c8c19381e90d9a5dca82ec171079e348417493b32de634cc63086452ee9407637e86d51a7d0516046873f028a120c5508255055e52ac69081710f9d3ede28a8d02828b023439f814515420abc39f8d211542095465394550a821f2c9a24fb1a156413c0dd8ffa8f9f329c3e6d4552f461f2e94387a0879719344304351849a0b120a2c08d0e7e5bf40b883cd0ca2099438783e11a420d14630847722b220dc98c87fd272234cc5b38503297e17dca05408d87261d040468fb1055a0d44396872907ae3edc82e83cd2dfa4dec1b9817d0f9e5e6402f93a5203a44a415690a505ee09bc85183cb0f961f343b88767028a3f0a852c18b062e0a2a0a2c2f7055a09bc0c9828b214a080c06a80a7071e001c0a28118a167400c0df8f54a1473d347ff81bf218940761f390a88f9f5bf40be83cd203a15c41e696fd05ee09bc1c990af07961f3c851818f1f71428e01a811706464e342b4856d212a42dc9c58047045a054c28c8758a0db042c02f505d855a0e24b9783d102c605f41d3901d20ba060c92281252f4a427282ec3d104ca1c3c2b883891f7237bc2b48193216e) (ReplayFast.packedGroup 6 0x17223d9d3a10b3119ce26994ef022e02940d5439d882e15f423b863f26321ff443092b30ce612121cac25b07390236046800f180e0e5459483772642003c1ca8b29011a301c3a08c6106ee15b43ef82ad0f665aac2e987c50f864c6441f92b3203a34ca3d9c69d226a193c55087b31a651f7e1db82d506ee1c2c33591c91a7d1bd60d683388c1719ac89a4395811a003cb468c0718c234842b8856d0e820e542b4860b04b62792305c6f50c151d3eaf494ee8deb0ee455083b508ee12dc3a0870b04b61d3c340869305820b0c2818d33082e191437a97010c8a105c2be8a0113fa27ec4ff85e30bae34fc37785cb0fbe5d346818439010605be1c28123026e05ba3efc88f1112224c3fe8861102e1f6c2428669099e55741f8474f84b60b9c32883b508ee280438596911a66105c32287df0e9d182e1dc8aa117420b6c36c837308ee12dc3a089fb13fe1c2c1ed825b149634cc2818693203a38d4b9a439598c20e54ba582ad18c211dc25b8a010ca20f4c30582e72d2231846998645082e0ab423b870b04b61f7c89a85d32bce5a9c2ca90c10d524c641f4888f0df91f7e2be86550cd63f1c42e8d3f03d2210ca5c460b97420dcc36c8ba105b6182c38583db1cd2096c4f44395855a28041dc8aa10ca21f7c17396911a66096c2be84170c8a0e543a7d1350ba65c021cac477096e1c2c32a866b0e9e218469f83950daa1eb23efc3b915420f8c1f38ba105b61b6423b84b70e160f6c6fa825b14225cc46998889203a140a37ac3670c8a105c17384b70dea0e548ac90a5106a045c40c84d28deb12dc20b857d0e165a9c37c86f5099e20743ef47b38c9a0edc0f98417267a1ecc2cc574b855e2a82b9bc57f0cc22182b94cd3f1dfa22228fcd2a723d647e2b80d6a70b2a0e5442192a722b15a461e986cd16ce140c102901327665a44234828b016648b2b53c25b082e19142ca884323d621fab46c00f0ce21d02b01c1af07dd577637785cea8e312d4a38550f8cb6543aaeac4172ba9576e36b86fcabaf102c08b84d2a48f1b5c92355978f3609f2a87c49d0ced52be32d85df0c76105c24e95d52bae19daa43d48722b1516e17c94258f8614cc30c887ca79720fc9e5540b85f245629e5c5d32b254dee2e697290ba14c0e32e924d108e218c80f927ea4bb1b8443e51c9ad5615fc36a95ff0f85449e5b3951b04c65b84b195063a49a211c1528679203f0844a2d4f3986ce0d7277ec57f0daa5cc2525c6d906e615f4322841710f61eac91095f30faa22243fb82130cd20fc437f955d090928462be864513d3488414e95f28fb3174c281464185d6543a178c4b70cba096c385863f22b21d3c35286ad05f104b633786e70b99044628a84d0820b094c430400f811a041409683d50e7e003c6018d41164a2a741db8257057a57743e291eb249a1f4c1f782c72262104c39681b72275003e0968641001e0edcb5583770e7e47ac3e9937d07d5003e320812d07aa28ec1e1800f02e21cfc5ff8a3b057a0b1c4f4865d04aa1f62007c641025a28ec1e183770e7e2ffc0968a3b057a0f5416390652262449c088800f27960bc4a968343274a5e12320c12d07aa2b1c32081771615190639f8b2314220af412b8641077250943e291eb0f3649343e9827d04f60fbc05281e914222c8c163913108261cb40db8efc825b1cfc0968c03164a328c9bd825b2d564cc4a2a42f98e1620d441d887d25ae186c1d0412d825a1cfc525817716160ddc17c4a4b8e7e3ce41bb8a4b2f013ce639f8f39076e53d43e391eb0ea21f4c1f582f92f460adc64f4f399616292e80f825b0f9a2b9a17cd68f1a3104b60968ac706ee1cfca7992c317da2f1405f92611efa1cb417c4319a4da06ec0d883390f6a5cc42b88dec825b2b1c1bb873f06324f2c0888bed025a5e2439581710e7e2ffc32e870d1496161432990632a5a3ce41a180c10ae25e6a096cbc5017e15047bb93b720d104461ec812c820b1cfc08282c7020a02340884855885e21544454111a95e0ab439f870d0222350432e825b18ba18fc8e486eb297e34bc2be8d1d0e1605dc3a751c9a81647223a7c4770e9d472612d8b9d2d4e4972088c73f295e0ab4981870d02221bac39f94bf295e0ab4bb98177239154a68748f59037e401aa87c2632e01533e312863505254726a6791c92caa197412d87cd0cf2177c6484111a95e1cfc1e994f32ec61c2ca948110a95f1cfc5ff865d18060ab4386950f07a653ccbb194af2a532d9c28193b32bb25b84210926905d65a62a87c6eb2a1d546e2c2865316ce5d94aec540b82ee34729e5cc030e5a15742a791410a2a2f8a088d3cb17322e0c0bb8110a7970b6c36c940b1a32316469584b702ee45642be93caa81704440bb8c412816342aa57cc0317fe2ce45d9940b17ed524eb998180822304446208d0b28162e0a088c70b096e0444bb09159171a20ec3a882db0db24b5c3ef861b10fd507601f803b0515502e20b970b2ba65752088cc4b169a15f438582db2ed9041604681050221248632e87d882232484088873f26fa2ffc981c25b1a3205dc3e68c9e93cb12dc0bb84772b2e46f2088c9e512420442827c66f0b99373610885cc8223197412d870b0e7e4df40888c41295e2a0c31f8dcd13d21e7c72293031eee0a9ca9387a10ea63bcc1c58877209d4c0e05f8c868f3f06f40d8879f054d))))) (q (q (q (ReplayFast.packedGroup 6 0x56a43828a25172209542bf885d08f22d6a1fcc63d0e2222943ed8899254e30441fc8a48817b18f438880bd114a1f6c44c92a72ce215722f2d159036249b22aecad707f3456493682b7145502f644c92a7096e5bf40b8852f0a66187430a8920811b003c04683f9017915360ee82208993195c2ec86d50b750fe631e83f906ee0dcc264871111422cc43758a33108e37b45f3866f2605132631e870d17522afc59886eb0e2252fc4508be5263257521fcc63d07f21c44450884706e61324396855d056e170416386f922811326423863d1bda211c15b865d0cf61324ad48c3b093a3202264c7290e560f5c50f930316f90fe631e83730e222284423837706ce37b4264855707f113261eb8aad2e220ba41e693b316f50fe624195a916090b7e1eb848282c718f438840bd811a003c05e81630c7a429416f974d0e1a0adc32e967107f22e9c5958ab70dd252fc5d585df24e90fe6b38865d056e18f4bb5871124ea22842e988471c6a140c5f241638aae18f41fc8711114a1f6c0b184c9056e0faa264c3b51cbe287a1fcc63d0e22228445288470fb65c442e085d307f112e632985aa87f3099415b967107d60ed4b248aad0a062dea05ec08d017a003c31e83f90e2222943ed816314650fe636c800f0c7a0b7cba6838d2e16564c2e98711113e1edc1fc8ba7175a2eac374866f0b9a140c1089335156d0fe6007863d0e22564c2e9970b071a2284423832f0c7a1c34b388ac31c6a2f9433786e7224d0cd61ec95a885bf18f410bd417111102f6046800f042e0b1c2ab901d0bce179436c863d0e22227c452883f0fb65d3437f81630a36291415b863d0e2222943ed83eb076a0fc432e88a1108e19ec06d889f0f6e206492687fd113259c424e80bd0a9a094c8a183a91cd241a210bc00f04ca40742f385e50ba659c4b9c865d056e1b6431e87111142227c44c88a50ffa493442388190f6e20fc3ed867b2e9a1bfc1f583f10a360ed48e480bd81b6197431e849d0a9a02f435784bb0972132419c8337008a085cb76861d04ba121c019924a817b1dfc38280bd05520a9c30d87ab05a20cd41d882a182e2071205ecb330e0a010c05e81b325761d2419c833b0ee61ab416e82df054204643a1885d07f2134a2a6c54d107a06d419c833b0d5e011c599875aa39330ec33786e70b9a28b410881b306754076afd85c097e303e408c4ac397e2140c5614b33806a00e42694a2d8cde1b9ca2c85cc945706c41f84921856e07de45287db114249340fb45838a824ba21c6c5d90daa1bf20fbc3f1036e0a9a046c00f0c7a1c4445287db011a0e3449081f7145a160c55b8a2b06ee058a516c171001e18f43888899254e28b459982ef07ae0ecc31696290a6e4d146ad8aca966718f438888a50fb6226495384b7167a285c59992e8945b05c4007863d0e222264953926d0a6e28b46fac2ef07ae536cb144a2d801e18f43888899254e49b445287db166628b26f6c5d90b81304631e8711114a1f6c0b14b33857a0f1c5994a2d914a1f6c50182b7078a28261bb83ea83ef02341c689210c7a1c4444f883f2b26179c1b9832f07125c2c45287db096e28240b181f7140d282631e8711065e0e241b988a50fb6058c31e8711113e20fcac985e72e16228442384b703ee0adc32e867b093a2822490c63d0e22226495388a1108e12dc8ac85330a5e185423c85371bda2cf45d183d72b5228fc5168c10871b02346fa901d12420e32516c5d924fd0e3631e87111142211c3cd88990e0a0e343758a2d14560f1c15e97110b8209545d585d30bb209ec3668bad03d219bcba985ca945b18f43888899254e2284423926d145a0af41e388a521831f6c599c1b107dd28b631e8a2c871b2cac50a847704aa0e34599866f0dce4c0a490c171079e0ba4a5594fb07621cb416382532182285c1e382bd1241430631e871111324a9c450924d24da0adc32e81bd054d40761b9901d0c7a429638888a50fb642940b18a2aa14b18f438888a50fb622844238163145b0adc32e867b093a28b280ec1710c7a1c441e782e90762094c734c8a50fb6228492682b70cba0a9c0d783f09beb18f43888899254e2284423879b096e4564299852f0c3a11e429b8ded17460f3c1638df51cbf0f5c8d74df5879e18f450b83c7057a09ecb88906503d22d140c786cd23c937b645287db06e628fc0b1c3c72bbd02360468df502c6160c55b8d5b86ee59c22c1c63d0e2222943ed8899254e2284423926d0b060f141bb81b107d9160e31e8e3483ef0dcc3d88705078a0b5c72795610b0606a40fb85711ab61e2c6f687652cd538d615b865d0cf6127455c416382e218f438888a50fb62264953889f096e09941e89649239e4f0c1c4872d05a238d40b18e5f1549058e1e2837702c60faa72fd79f154d38d63db870506e61b643d583390376397a6fac63d0e222264953889f096e4564299861908f22e8c382826507a2592459e82d71595023604681712dfa18f438888a1108e5c442e082b70cba174c33d8503175612745de408d8c7a1c4444c92a71142211c25b91590a66187430a808d2e2217043ec8baa811b2284386826509061ca4395951b108e4934b8885c1056e0a942e985d904221734622400f801e02346a34a4b82ee5e8a508c17729e927ee12b91bc93d315fc92e4893a3d652f240bc17722b24b84a7a47df893a) (q (ReplayFast.packedGroup 6 0x52b26d3cda71d012e4645287db11324a9c59ac5e507d92b5e1e283c715b6293456ac3e1090519ce20b8672811b02343a049ab8552187412c969d0931269e1da83c5078e2c3454283e128210236007808d1356269c1dd8715113220c468b4ab1a59e21924d3c557134d2a4623a886094ff55d408c49a78776096c38a889923d60e6417182e10d5e0e54b55889f103222845238a9115620b1c38a889f10322ccc45287db1142493453f89a708761c5c1f581b106fa51542b4856d229e55748a54ab1a6321bac386826f156230f43218ac3a566105c2f184cf09a6166428d958902312ac658394bf1a0d2a461dd8715141e2d62523c3bb259a1c52515c66910c1289637291d2941f0eec43149218fb62482504c1a7065126ae007808d13530eec31e8713134b22943ed889923d6228492689209277013c02885d092430adc32e83952c065482466c6572f25218e45287db113247ac44f87b70deb0dcc36c82db288e1bd41f6483d877618f40e8c71323f2226205ec6d92a8d0236007808d017a07423cfd3451939074668b81d111324a9c3bfc58319390746388864918ad02f6046800f017a074451b886511424934157825528aa2f020e8c1d117d10dbe040822086ab0c6444f871483a31c341aa8bf306de2cd437594bf03a22b122aed39d0b050dbe1aa8bf303a22b141b785032796227a1b7c7110c922eba0e8c3c503a21c521aad41503a322649538583178102f6046800f017a07420fbc3732e9907460e8835503ee0dba28cc1710a5d0dbe38a88a50fb62264163836f0aba0ddc28c91312f120654833455da54e15722c1c541268915761f683eb0bca0fe61578a4686df2c1c21d8a0883ef1c5444c92a7113e20fca5694ab079e094c316817106de12dc299852f0c2a14dc8d7873d16b21ba41b9974d14e60abc0fb436f858e10ec8984355878e0fe453f94ab02e2518c3888899254e0d520e8c3d716b21b641b9870503a20dbc44f8899114a1edc95387db07f20fac1f6843b096e146416982d7067218640d685328a330abc507443b855e29fa1fcc3c5078e283a1b7c865141e0f1438a41d187ae2d6436c83730e561ca439683cf2e0e0744450889f1132229442987b7107e4a9c3ed95932e9a1bfc2e9851106de0dc61e3943486df0f3c17486d9119a29fc539836f04d209ac9ba95230d9a049c544833b2dca08442e68a9086df0ec40b88355af46295a0e8d4630e2102f6046800f017a0744143c3d12db62d620e8c1d109060cbc1b98389050d0c6636c836e850f120c1e88ad5078a455a0e8c6490e22227c44c92a709061c141e894e5239e5b6c168817116b20e248ac83730db22c1c1e28e532bfd02f604683d716b21b641b9872b0e5a0994386800f050e228444f8899114a201c41f92a70fb6564c37f85190a3607441f583f1076a0f1418c80bd0396178c1aa431984ca0c64b7e817d1ede53cc89c93a7027640520e8c00f07ae2d641b986d9050e227c41f86ff0a3614644508807056a0acc0e88355927630f449f8063102612aca248c1283a30acc15a800f0e560f5c5ac8373050e227c41f95930ba6226495388a110a64c6439487050c920d545ac86d9107e1bfc28d85192e9a099438683d103a20e2418c8e4f06df0b4caff41d1855a0f44a0e82f703a10d5632482b3056a0ab41eb8b590db20dcc143889f107e1bfc28d85192b26174cba68899254e228442993190e561ca4132870d076a0f14a0e81d106332d641c48b0722b205c4a22831883a3099413796fd2a3605c40bf817d22b226944d38ce51a0e1d5cb7284170f12343c2cc88670b96074421d42878e5609943868711282a1c5432483c5017b2b54a8d8c46811b003c04680bd0cba0adc31e87111142211c33d8bb1093a2f0a05ec0bd050e0d541b783670aae18f438888a1249a0dc45c08a810dd60bbcbc8835c86e3197415b863d0e22226495388a1249a12dc2ae86eb05de0d746fa821102e214cc30e82a486df0b1c2ab863d0e22228492695a906de2a042c18d1086df0adc8a1863d0e222284423865d0cf6170422c837106de227c40c924d096e2ccc2b485712282428406d83f88b07086443143f98a7a06dc02e804705510d5639687290e560f5c1638355144a2e0415e886504aa12dc32e88a111321c5c92692a70e920a9c0db852e86ab0da415b865d06aa2c2454083cf078e219412a913b114a1e7c3ed9065213e4afa1aac65d056e18f425b871124ea228444c88a50ba6493495387db06aa1d241f7858307f11d260d881af0a5a187415343f9878e29621aac5330a5e187415382a5036e084410c92bf0b9a2a4a143c0bd050e0d540b18899254e0f448e796db02e21dfc5c04355890618f41b48b090e2222649538483239e05c43a4428784ca02f431e872d0e521cac1eb83f917020adc3888899254e0f4441e96fd07622ac436382f5078a4a840e3835529e604ec092920f03560a1ca9a483d82e21dfe8ac8b4a87f30d9c1b4836f06e20adc32e863d0e2249d445088990ba64c644298847254e19ec22c83d70c7a0fe4b7e850c87f30f440b883f916121d268ac8ad687f305c4137850307f226ac4d48c3f1a12129420b96c30eb21664688878f03d217340fa977903a248e21fcd1592f46305205ec0bd187e18f438888a1108e18f415b865d0cf6127464240bd817a0fe22aec63d0cba) (ReplayFast.packedGroup 6 0x5d66451939ea9cf0abca73555b8cd6556a42fc57f0cc6086442f57558c8a5d9a9e0c53d2e9a4f04936549d896e1c2444f889910fa4a9c168949d22b15d463698543250904163fe93190afa19140829390a50b4a14936574f91564a1c2a1926c9b1b194c6c6574b8a764f8aaadc5f12ab6169ab9ac4b72e0305dc2a194cb0a5d5bceaf3842908ca1a62b76c53f26895b7e332926aad4f21f4b47d28729091ac638386b0ad1b507cb6f54fb896a53eca4fc70b0f82527ab2ac66724d5580e44c91b70b3d57ee3779322abd3196431e93f4aba3574444c55e58e9a1c52aefc3c311291e5e1e196eb055e1e5aaebd1e925d11f5e36987070fad55a63e195688d63186c358887d25ae55a64569600a9eb4a4477e88aa8faf0ddc16a83b70fae57fc30dc61b2ad11f5e1db83770f861f5c45694f507da06c4a5d559d82ee565ea658a4a90e355c443855899f1606dc8635577a30e46042668fdcaa93192c1e393f4aa8f1b4ca9ac5432819548e2848507098610faa90c2410589546e0de8f8aa9f72224ba654f18bb2531615b9274a97b01ecace54b9879e5ba2a4fd01d10f5518e2f8869ca8b712dc05e54598f965152a23d79906a151160bb9417af461504a0587cd282320ec1f3878523f5502e23c81770a82477a9e5d2a725414efe38586d905b6516ca2353a1a74247229d9c2652c914e8644386d92bc94e7638582db0db255248e4533d85ce048c1c28326a60719bc2e5492192424b9e15b975e924321b443588770f824cbc49049e584ae0ee44f2527f856e49fa970c3772d1d4b3625b940aa54305dc8ac4e538c7e394cbcf527f8cba19ea92ec041007e16ba907c585241d492ebae85a8a41f1f8417484c3291216a40bf820126e547c63748504a3931b64a4f50df896e4b9a734c0a126d60602729d65525512b0e033802e941f283c38a4111896a0442275c4b509d50c661739064811b192c43282af04aa565c450400f801e0c641dd808d0e7e1c5444c91eb1ca62b0cb558b0c9587003c046873f1ca6310c68f83190c920eec38a88a50fb622648f5889f1032228492693190726096c1ca886307322e1435782d105c20b8c5618a85055e4afc0d783eb054e0f7c15183670cc6084468a86ef06b92b0e17b826f0ca20f4c6c68ac31a19394e0078a470631393e2bf94c49ba314549238e53099d363610295af2bae404a59ac8190e0a15f4959841710fa1bcc26740bd877602f256bc5f10a05252637893748ebf0abc38b8749036253c237bc3e129c90c66046873f001e0c6437b875f176a310cba88adb078a1c5445287db11324a9c1778949286a29324a4d3c302e226d23afc6f70632003c046873f0c921c4445287db0ebe2fbc58683c51291269e0af92c292935d3c1f582ad15ae2516177865104ca0f446c693c28ebf003c046873f0c921c4445287db11324a9c37b875f180a2b241e289448ebf1bdc18c800f011a1cfc17786490e222264953915902e24f0c73488a50fb61d7c5098a9f128b0ddc59a475f8bca1c5a37bc31905ce0cbc007808d0e7e269c62f8bb518860f3c25b8dd1149a0f1c15782550c962194450879b04f607a413e88a50fb6227c40c8949128a0bdc382871707d6034c11a836706fe0c9419186cd022e313426984d10afa07ac22986f70eb61d5c43e87652aee1d7a6e8c70f05ce120cb7e8171136a1d444519415189a41941a294be936b5e8c60c49a7801e023439f86490e2222943ed889f107e2064450879b0ffa4c6418c82e7134e347c5f783cf136a2a141e38255055e09ec1f581e906ce0c9419186cd022e343495984170df213524dac3cf136a26e4173865104ca37441b390651a1a52c49c881e908e65bcc34087909ba3099432883cf0e1e26d44dc82e72e9a33ac37894bf1a1a4e442c084731a2a19ac3c849a7801e023439f89a70c921c4444c92a72f3e2f1a4d3c6490e22226495388a50fb6269c2f292be9723140c3499690934f45640b896fd2f3e297218cc08d0e7e269cba1800f0e0a437c38a889f113222943db92a70fb60fb45c88c5f18862d3c56d86d906320b4c30c8339035a5d025c8c00f011a1cfcba18715114a1f6c1f68899254e0e245c885e517092e460078715114a1f6c1f6889f0f6e023439f87051722347c58686d906320b4c19c8e4f035a06546e84b91801e2e4438a50dfae860ed41e28e69164e2b2455a8b0d15b6194413286d908ee192438888a1113e226498c87fd107e4a9c9c8974d0dfa1bfc9369159162e2c0c2e985110a6e05c49e186bb21be5b842d35127855e29324d3c00f011a1cfc4d38c0517de2ed459d864906e61b6438888a1113e226445287fd103220fc95387db2b261bfc22d851b224e0f1c59a51278ba6192425b8923124e0bdc51e850317f2105c2f194ef0fea134c06b9662934f003c046873f134e1c5444c92a7224e46be621913b8b063062893c00f011a1cfc4d38715114a1f6c44c92a7079e0ba4bab817122b2347c5c2837307d62b5456bc2af1509269e007808d0e7e269c56b50a5a4a650524d3c00f079e0ba4046873f0c921c4444c92a72eae05c48ac89a6a13f4e44686506787761c1416d86e523e1289616d8a24a0cb0f4c9d949e98e0a12d44f4501d8c361ab41cc4a25896a289280ac53926893dbe17493be9d03105c2e44e69878a0f1c5094e538ba6102c2d34e3587c2))) (q (ReplayFast.packedGroup 6 0xcbc1c483730db2003c8af8e63161a0f1c509826515b652749cf57c9a3b60f240f997c9113d5ef60b88f6eaf7314f49cc57598ea25d62bd7c4bd0a724ba29fbd70d26265052985c45308ae1fd2837d30b2cd50cf6bd7832f07260f6cbef82db02d61b641b983bb15625304ba987b50faa222419e8339066e0fb41f595930292036411685d308b65ee433897bf20de0e24bde88d30eb25b9ca7d93f6a0df455c7e8818d035a41babdec5032f795efe07b875caf7b5b9c66557b995361d048b2917f07a60e22a60c3bb29812ac65589338af6f11dc43057afafbe05ac66f5753a3922224a60c7c10e9a530492f572985825efab5ac5852f5d518e3279462a9a3191ca6841e183c25ad2941c70f25055b4e2e985d70b9634faaf9c5d72da61602ae9d5d30b0157660a7875ca9f70b6cbde9342a90b153c9565473896e521438986090c1a21f441a91c0874312dc1d053038dce4c0aa2dc54f0dd24ffe1ec87389d6301fc75853e7a71a5d4a9dfc6e728124c0c29b93fe962317642eb8b10a73b1b9cbc652cda7ce121a954c819107e374277ec5f10b553ac603b84b0941f5054b0796e490c71cfc77e4619890a0e5e24d857a82d705ac9df82db0db20dcca7d8397141e5f7c0078efd10c61c54674416b82d60ee41dd83b7072e283cbef800f1dfa0dcc5858a8319d2554c28a939d0afa398c7588d0b2dea140a0b5c6d90c320e5c50797df001e4a8c1c9816a9dfb153cafa4a0f9dfa4efcbef8a0f1a413bf6bef83b707760ee45948aa11a420e5c1b997df0db20b6c38584b71dfa34cc2be973124424e7444482110a2a564c2c08d030ba6417469f4efd8a06174c2f897292b253aa612d8398872f3aa49df83732fbe003c1cb8a0f25523462754c3bb2fbe003c1cb83731d523bf4954d2a90a6e153c67495532e9a209ca3952a9a8125ce46894efd87760dcc36c82db1dfa4aa430cc5370c314aa625b97df001e0e5c36c94092f723262754c3bb0db23464bfb8c9e8deb18fc9544397afbe0b6c1cb8d2108430eec38a97b711321ed43ea91eb0de90e5e3a083732fbe1b6416d870b065e516c25b93bf1a8a329c1db83b90cb611e45948aa118c24b34a57863f093a0e5c69995f32bb22d9c7318ea908425e6425857f7896e5ee2a4fc50708be548a9dfc4b706e61b6416d949f0f6a1f5419c83ed035a4efa9f4c3bb27d21c52befd7df0db25952bfac66518d95b4eae996d2afdf0edc18357dfafde0eecbef54cd8f824a1ca6657f399ae417466857efafde22ac3e082db29855fbe456883f2fde33a41b9974d197d5fc60978cb2afdf22ac3e088ad107e1edc36c82db06e64ce419b8a83042232fc3eb95931616174c2818d0b2e16160468c905d1a25518e3359462867b011c022833ca99b533429a4a918c922a42bf6c57d0c8a1c2c333825b10c15faebe487c2afd320fcab455d7afb614fcaeb57e7825e33a2b69c6450b2d4b8e2a192e30a61475e9c791d72da55f961b98338afc74b5c45987c70ea212f429d871f0c2a14d2bf0c49d18d95f7e36c968c823b2dfc08e57dd8bb2222abedc6650a7e1c7abecc0dd0ead5a3616d968cafaf1894315869a850b09fc1428636a43f19e433b921f0df510e62f986ed0cd610e42e557d58856124ab05c2652c155f4e3668dd0afa302fca5054e986da53a2be7c2650589492e32786cd24955f16a0f93f4af6b12dcaa745a78dda169a422d6e5108a4ed2a12c6d90a2a14f4a27401d803a5f121d0c2db0e1205dcbda942507415f36328869aaf971efc1cc57a58cd65e92bdcd7b51495553eaa786090c225746ae88710a09f174c108904eaf0b5ee42a488232f09373633786e71b995f263d88306af8f19acbc457c580d20492be1c24d2459514e2be945328295f0607280c0aa0b541444f528f8a2a4ff277ecefd11120e322d3c5a72dc24a3abdfc2491f8e5192bdec2190f861edc19b57bb8fd65b5abdcc54929fd4fee23a867727f6124a9dec4792779521644f889910fa4a9ca4245bd8b7a2092bdbc7c10e9a53041cc578b8a6e5e2aa86c2552a195e9632797a4ab871964ae1564184b65e721d0d641074147b612b83c12f0e4b3c1cc43cb88ea0f2a43fc2450449186616d870b096e05dcbda85350c3a18648f6887eaa9f1c1443d887d1156227caa757b585b605dc17c57b38bb216e2bd8c6d325615a9e384871f115a5a9c45557af8b0e17ec75c4dd1896a3742bd6c47502095eae33586ef2f115ea616a86d32acf199c12d9566af4f21f441a852ca9631914a5892b303d2174c7e3869a9f0706dc7c157a58be21a6abcec66908ea2172bcdc177237a1f1c96b8751114a5e6a515c47914555e6e389860d2e815e5e3168290af27193c2d3554faa9e1c428c7c515231d0dee28d837b0dfd58068db91eb2c0121e62eb8878af231944148578daf1220d2bc5c89f2f131b5c28a84b5104620fc27493fb248d5e1e1e093ac90e30efc43853bd885e4ef2bc2c8ad10995e0e1f290e70df243b2bb3c6452ecd5e0637486caaef3145487355df86ee1b4caef5775836242f2bb9c64d2ad55dc63dd8828a4974974925576d8f425152bb5c03f007a0caaab5c66508ea55aa1b8d29f06e15d9e1b384170fd22064a5892b303d21be4191811709a95d9619c9761824e1422ba7d74f2e554286bc590a0aebf199c9fa575daee24562badc6c10e79) (q (ReplayFast.packedGroup 6 0x1fdc3f488012566174c2ea8d1128124c0c29b97d48c3f345c158c3150c86173c17b84b7056227844f18c57082e1dfc41b88350ea24c643fe8819114653e495987f529de134c267871308b608dc06b815304f2598a158c315214a12dc18a94151142493430f926d296a47040b881770c2a2ec4b7e8a4905621d2438b461f862a505445093190b0614dc0079409182a325c2ea92b28b9f0c542be8d4319ba351c31d87050b9e301468f8c5f08ee0c7c0b896fd153e3dbc129839d106e1974158861f24d9173e6a38d43062a0eec4d2934c867312dc33943158d9a0c5419c8899254e1f546634339862a1b3463f8d3106722e2c2e788651a462a2c1dd82df17e931fe36683150b9e31fc455874d273e312263fd42b191d2f3636f953486731b3418a8cc70b9e0ce45e683c715165bf40b88d09063e31225e6c3150d9a331c6918899254e1f5664785831a111efe44c871486731b3418a85cf17ea0eec691889923d64d0a18ac5cf0d9a1acc18a87bf16ca1b641b987d519960ce45e682db29820eeca7d87b51112330c19b904f2b250ce636683150b9e1efc5b2837306e2298c19c8cb686e30dc443243398d9a0c54b7e8171183e0c5436687bf16ca0dcc2e786d90d721acc23b939f113e22643db883f254e472429985310a221abc25e853706725d8465547bf8d9a0c543df8bcd0faa332c16f8a6307ae173c1e794b9078e0abc898873f058d1f5633386d30faa57442e74c7387764d4a3dfc7bf062a1b340bb8cb68f7f173c3ea839587761efc1ca47d58d9a0c542e78649183d0c563ea8899236e0c545edc6d32ca91f562e78315273e1b4c683431597b60c543ea800f281129fe231824b0c091f5618a854f0a6e1acc5ed866f0b9e1b343ea8ce12f12227c9cf8c388fab0c542a7853717b619bc2e786cd096e1f5463996190c9230b23eac6b3279e5e24306889f0e2117961dd8714863b4e34101937a862b1b342e783150faa1d3463f43158d9a0c5400785cf07be0c741e38a8f2dfa34340b88c4d063f5d648ac431d879e0c741f792bf218e0ab415b8a8f1a5a5bf43289358863b343438a8899254e179462643158d9a173c007831517f2120c1e78a8f078e45fa18ac6cd001e173c17b83bb22fe0c5418e831f07a645948838fe1151e0df41bf91ed05c20b8c53f81f8a87b1a2431b521f906e201ca504d238e2a173a5edc5cf17b61b4cb2a88ab0e9a4e7c683c6cd2a6a30e25edcbdb0d9a173c63f8899254e34342c18c9298ff4e7c62642158cc61b542bf84b70e0a18f42ec84c927261c4493a8217008e085428d88a1113e0a5c42988471456218440c883f0b7219dc23d8b332f76487a5edc71d001e2f6a5f9d3c9273d2f6e2e786cd0d66341c6918c7f29e22fcc43192af10e614dc3d2880317b6096c1dd979a97b72f6c5de842f2fa12fce25b8c8d0b06150441d87512c324b5c45194b729c20b7c5f94c7f8d9a173c6838d230cc615fc2e786cd0d6653c463f8be507ae21cc93d873898ff173c366825b07761c544508c7f0e0a2a4461c4d239916341425b85830a8220ec3a8961925ae228c31e94e11a4621cc5d64d078b9e1b346838c8b1a0a12dc2a096190c923112683c6b30b9e1b34a1e92af1a0e53c45ac8c8d04320dcc2a09177287e4492a78c66329e1341e3668b7b06e65ce4683543d8cc6173c36686bb0a6e153cb07816b04320dccb3d8be518fe33841e7943d017e04bcb8e971eacf712dc3d287a1104253fc63980bf2c2b586430782aaa87b50f418a9164ac1f2e1c5bd8b57277a2dc2a08c7a70e294e4e36a863d0bb25852264c63d0992583c3884d2ba72651222e7c6cd1a5e3324359967b1a66003c64885cf171a02fca5c8bf7282250249578d270bf634ac2ec82b71f5249848aa541184b614dc2a78cf31a1612d423c817714961f34a0891de8b9f1b346648d2f2cf634cc00786b319221aec0b586d917ee0f3cb8e8d0b017e19a423c854106e63e9c2a78cf30a2a53fc09788251052207c40387bb110e126419d8701042210ac2e985b70b9e349ab3dc6cd1a5e1b4c6648c4b2e9e342a662ccc519aa175c6664ccfacf6333ac0cccd719b6177c66458179142211c2e056f98d9a335c65f8cc90cb61c242be863b056e5be4129825b295a2f52c0ac71d001d56ee2ec85d51a5d2fee13884868bdb56ec2f64be7a4da1d4445893da979f2eb45fd4bbfa4da57b4a7c4bad975a2f3c9cf8899254e2f9c2c18bbeb02711842205811856e1bd2980c6512601603e07682ceb01b49cc93f580b821602640c056d588da5b52c04cfa70366412ac03c3770df9601615e86f4b00714e49cc58018e9a5052bffc6d30e3d5ff639297fb8f4a22aabfcc65927b55fde8f4884caecb0904b98c1e3043d085e31e8217248d52764038498a5ff08ac97f53a186aa2bda08ec15301f20472733d2b3082e1d3a1aac00f27420ed4197838906e60cf473387051cc652741aa8ac8a93b0dcc7318705076a0d541e883731426219444c92a7161a068485e85e515b5399e00793a1065e0e247338b288c33144426686189ccf0b4c1da83730db2399c73195ff106a068485e8c610bca34829d0c00f065e0e241b9833d0db2399c8af8e63293a0b4c1e283c3180e2a8469084b72e620b5c9d087b5106a144428a8d0318c2456493681710a6e4f0c36086c92ec95276594833d1592) (ReplayFast.packedGroup 6 0x4fcca1147fb8bae58123e4d5d50f4f4c4c9cf4761a36e4a623a5c5430a9232a2393cb992fbe2ffa23dc37306e10766bf08c26820b191c928408f910604143fd87a711564a1ca5a81710e3a023c19794a6811f04143fd87a711564a1ca5a888302e25bf425b852d08f60c542be81750da61c1c456887d0202023c9a2881916662fec3e482f712c2296c39381d90ec21d2a441c10517f61f243fd888311564a1c9a28bc4820b224445381050f4d229e5fd87c917d9041645383cd114e19441328667115e4c645fd81750ff61c1c18a86b50d6631049da92b3020a344c2e984730cd64c8c91485ca914f2fec54188af249a2fec12a82af202d224618a817517f65c8468c488382ea1b4cb95486982e2529a401c66b20ba172c10888a68f9305d43698315100621a40ba86d30cce200c18a88830c8a1f24620488382ea200c36987c9190e096cab58c4090f3096ca2a480382ea1feca5d83bb0da60c54401940f10f2321a401c7fb1882200c60b4879915e11d4bf647fb82ea29643fd4869a91a4d32433d26f10991fee3fd8bd510ce29a41dc91d7197d219e3fd8bd502ea26044c286d3062a1b3417b826f10f2335cc0c97b10c7628acae5889124e222bc455815908ae08e406e93190f821d642cb878f10d20f8c43382e1073121e60ba87fb17aa1b4c18a8723115a20fc43c8cc719a2175c0ba8bd52fbe2dac369871d0d761acc4414cc782ea1fec5ea88790da61c8c456883f2fbe2dac35993230ba61b4c38e86bb11070f7c79c86fc90f31b4c44147fb97f605d418a87a7115e22b445588b1249a214c3db883f250e1e0c6638b6b2e42335c3fd8cd10cd621e46838a6890f31adcb7e865102e248642398531197d1fee0ba83150d761acc43c858104220d9c1b081271a0e29a4b7e81710ff60712683c255055e3386a2a8c6c998f05d436983150d665c2c1b9959319ae16042e98cd12646084419b86af18da4ba465f4c5788f230225fdc17514b31b4c18a8643291d28ae36997b12a325822453c42b26dd220e10888830ff702fc63647a7a97605d2392c7a70e490ac62a089ec83a318745fd4175862a05d43fd81d1114e0ac24f8d1c10ea2538a453c543298d0ac60e8817505620be644c91b70bd90ac69cf8c3e83a30be468f81d105f2301466e831502ea190c15888a70e260ed41e38a9f0ca20994b7e817118be11dcbae48a785f2337444c92a70b06329228bc6512dfa48640b884732e81074617c831502ea190c1dd851703a2347a405c7250e46185caa1451782ea0c541dd934d113247ac8db86430776145c30b87250a8617b6a158c848a2f229c1cc86650d5e5c04642451384b628aa17cc2b102ea1acc39f8863255e14dc17c85130bda3212289c315056205d4359873f255e14dc431880b0a250c8e35f953102825adc03e96f10645144e18a82b102ea1cfc17c88630d76339c54083c70a262fac43983cf2e3a2e0405f82af025e3dc479087cf02810be618a82b102ea1acc336873f255e14dc43186cd0d7627c464283d305f22fac439971d2dfa1afc28b49f190c627c463c9399182927c6431880b8c86202a4f6d3af2689202e3ea8cb1273230922f6cc7914b20f1cb0f8c148a2f19446738cbd190a2e0405f812f187e5bcc20b8f248a27190c382857d078230fc23a871324a2228217cccbd05f21fa444f84ab8c860eec38942f98ca2190c382857d187e19a412d847529620e2c156976c85bb0be429a41759a3a05d4601817704b6336c25b9417194505d668e82b10bda351c43182b10bda351c66d89f113da19c418a86b319fe14f44f183d7173a04bc39f8ca3017e05d428b851305ba070c3c092870b050b7633480bf0e1227c44f6857d05ee072c1e78c5d0c8a49b42e18bbf2e2a20dc24d81e925fe493462b82a882eb02fc09786e50a7a12dc384857d21be512c41288211052201c943887b0f0a5124a5097a302020b740e180db089610b40ba8743101612aa4f1c73f223117b615883150ce227b44f88cdb13c634742a185ed18b9330e45794c698ff12dc20b84d298af0ab41578a9d0ca23f1c34f4bf581ee051ca854a678a7e4a922f6c477096e191420b87070afa2efc93690df106e20d498c87fd10c220649598487090a197c269823708b2035c0a985ec93c7278c12a8a9c8e9f105c3a794f893c7096c60196fd02e2336c68e84b70c3a150ca5985348b7b16f427647fbb00222aa158c7fb190a0ac42a589e2949317ec8d649e38ff6347461f939f113246dca6382b0934b1964bfe4855a7de13b2401c53f2b391fee1588315100621543fd854302ee565c651485599b631ac1dd853f254a1e9c9a6480385620c544018bd30ff6300a401c80319b631ac9458c2490071c1c2be87fb1a82328c31d865b285611e445788ab10c24a1c12997bd2f451fee2a186430faa1e9464e88ab0ff3196439247d5896e58623bfc177077648022e7c6e110a90ac615883150b9e1b3435c8ca31a82197466d8c5d082e18ec24e8475017e1dfc24b84950a6e151c215800f19fe47c4a0485250ace17ec69d84290baa46523bfc8030ff21f7a2e1cd2b2f3d0ac61588c250b8632f2339d80d273d187ea5e80f10961170e66a831518d6150432d849d0b8650cc533817102ee5bf45e945c98a7a4d9a158c00f0b9e187c15883150c86321461f865b093a11d420b85c90ff6)))) (q (q (ReplayFast.packedGroup 6 0xc542be8ce919fa31ec384863b19422f8c16f971514ed105620a85e10b2921ae5db97af1791144e1dd975286470c8c2898bcb0a2621ac69183150c8615f41dd87131132296460e45139a4605d443583150646144c3348f2517a23ce62ef94c49e4b0c8c3598315020221ac691851310c61cfc9578bc90a6e34ae9cc8ba48a27190c382857d07761c4c28988a09a4731941918bb7062a21ac3218d1582ee0e52524d409149133862a08ca182ee11e428987c5106e1fea435c32317aa096c08086b310d6218c39f92af197e32cc29b81772aa631b4a0584790f022fee29a83e728b121ae1918bd504b60c543668cd7303218ec15b92e710d64cbc6704967856e1974afe478182ee11e48fd8781250e1f043fdc5350d5e4a6a39bc6d7085e19843fd432382ea0c545fd8c550e6e0c545fd86430e0a15f465d832309062994b8a8c688647040439b8cbb17f605d418a83d716b20dcc1b88a652dfa05c419194330a8231a239bcbfb02021acc336873f0e6a1cdc632896718111cde08086b310c61cfc439866d062a2fec32187350a6e1cdc5b18b61097a586239bc1010d66218c39f86bb079e19b439b971d02ea2fec1b983711942331e05f812f2e3d328618a810117f61acc431873f0cda1cd429b87371952297cb7e817128660c8a5fdc3cf020205d435d86b3194219b4431873f0e6e21cc5b58c6d2e3a0dccbf88bfa99430c5466b863b0d9a6064080817525ce21bc41f970b16d60f5cb7c8c6c98ab50542ef981697f702fcb8f4b49890629024b3c5370a9e4e646314101811e04046148315011e040466f86430e0a15f45a488a111324a9c637847512ce33025a4c08f02024e7c66f4b358e9a4e7a52dc0bf0b06150490f41058afa041252cc70b2c81040652c8101011e0c54a0a88a111324c6495392b3235d29660478d21011e0c540808c612566210c4dbd2a722511e9e0ef826c8977190caa2941486d7190c3ea42718f4e4aca080c08f05ee0c540ba84bb06d6296c3af810108ee190c382857d282a228444c92a704e2259e2a0853102e205dc5eb96fd136d09c618a8175011e12ec1b58a5b0ebe0bdc63781018c861c142f185e10afa12dc20b939f063e228444f889926321ff440c92a729f22cd43fa94ef18fe133c599926d0202035c044815314b204643b9876712ce029c24682710795296e2f185d70bc20bdc62a89dd13b2334c52cc417096e190c9cf831f1142227c98c87fd10322cd43fa94ef18fe133c08080d702a64e121b5c31502ea175c0478a59193612ec18a81750bae023c52c8c5506d6334a52cca5909761d7c047836b191129660478cc094970eec5eb49b7a4a229aa4dac899254e160c6504985a28e164c87e48a78dae4f5a28dcc0702d62e8225dc4bb011e329c26ac5411a4112ee359831502ea023c66f85d71a7e12ec2ef8d450cd61b34b57800f0ba63184991851b09aa1a844009389082e14dc4538d0309fe3e4481c85590366434a453c5150dae4ff2400c0e32a41146e047831518c2329c66f864509363a04047866908ea1acc0ba8315097610ac3fb8801017e125226ac651001e1a6225dc5d70bbe351469f866b2da50dae0ba83150c86505445087fd1d0211d420b848701ae4c64a7c80372566178c2f0889f107e206404782f706d6144426784d50d4e12dc25d851b136e4e121b5c3150c8605d4a0a88a10ffa3a0424d808f001e52bc453836b0af5229e18a8175282a228498c92b30ba64ed492688a7011e003c32185370faa346c68a8ceb0d42417415682110cd24b021b5c31502ea229c047800f082e190c36686b90d6615640e7819b130a1414b579199091e03141b5498588621f54675475f811e12ac614875f176a0c546308643001e0eec38988a1249a0f7c12d917f07a629349698c1889570c544c286430d661d7c0478175095626d43378ba91a12003c1dd8c2b28125e2c38949b5895626143af8315282a20c644c92a70b0620c45d144ab983a1d7c5d28177095622649538cc714b112ae3af8ba5062a12ac4c2c75f011e05d43598c27176619bc684800f186a50246208537182e5e34525475f811e05d4359875f18c2309c3378c411a12003c61a94dd169a305ca1293b90b050c8e1eb83cf02ea0c5436686bb167e5c5c61188630e7e306c191812f2e3a302405f8f308ebf023c4c28c2914b65bf45268c43096e21944508899249a4a9c3af89b494b726140478c4302e2261418a90a5136b023c4da8c28930b0c545fd8985169256a429b941511324a9c52d94b496932fec337808f0d662d24684c54f001e1cd25a4c3d7130a2fec3378175062a1adc5a49415168222641b99717254e0dc46188517148526165fd8175062a26141eb8d06969305d436b85150cde023c18a86b3282a227c41f97892392582429b8b49001e4aba683cb4306e65c5c61e9415113e20fcba68863185526165fd866f02ea0c5435995a90a6e505444f978913092fee60e866f02ea0c5435b8bfb07ae2cfc1b9971706e2308ca0a8a411132194490c96fd254e11cc0b88531198f15046044bfbab5214dca0a8899254e296452dc1712955296662b8530930b153c615451b8a361bfc0a884d4811f023c2a1808f130a28ae2a58c86930b199c0ba808f0a961b4c93588ab0e9a4e7c606496196aa5f7c5dd48a78a2a220a448cbed2fbe2e0a441c417273e) (q (ReplayFast.packedGroup 6 0x345c64e83c1085b12dc66a43c18a821e0423c825b02ee2feca0542f38782095c9a742a18dba5f8a12ec38922c904a6375871d13c20bcc5908c9d106e20ec67d924d100e214c3c2889717fa0bbc54b82110ebe34d4ad485370cd2345c05f94490552528415582b50566112c216825304ba096409482a10765225e38e82f30ea2228c41d92d71a820eec81c8896952f2c8438e86eb05de46d454b94fc96431bac38e854f1641413e0d78f8ca03f4a9464e42f385e62ff480f903982ee345a80fd01f1a850bce6a182f302e2407e80f8b218e722a5e0078cd485e70bcc54b95a90e7a37d469a862d172e089c10c83b305d22c841c49112952f32742a780bf239e2a5c16382af1ee6216492a501f8a6e153c67d8d17193a12f4bd050178f6255a27e3c2d52f951d7e370875e9ee312743394f39896e21f2792c5410a61394e12d9455266246f2691c57d0c8646cc9a64d078d561a9435691d299c3161c2c286008ec31d8444c4c55a73e4c4ca7c4b398c7a1c4a548c6450e251ea62be864508ea1ea253fc5d10b9a100cb504a4985aa53241df97ea941f092c10449858cd6161c32797c128c50bce17982690765223e12195389107023c1958327049250c242fd02f03663e2a40fc255055e217a402c2751aa51d7e33092628e6f12f429d86dd280d1c0615b8e5289d30f148af44d1812600ba255d4050a6111ee35786a7077610cea0f97c52abe1c4a20ac08f007e00f41944411811e0ba4bb594a88647023cae781212ac6479218ac5d114fe173210ac6e70cde4c0c9f385cc82eb194cb48410182d62f3a047c2f7062a05d410a83230dae12d428a847b0e12023c321941528a6228444f889926322064411883f254e105426784d10dfe1bec20880fb02a2175c08042958e7e4aba080d015096a14f427492150865023e23d81750646085428a84b50dae040404783150d9a1acc25582950ba6177cbbe866f0b9a003c29e8211277e5e2440f87a30f8620d444386ff23922e64a6e8bff04b605dc8de853507c6185493342958956023c191800f02ea085436b85150df6221c40f8889250e223c423847b096a040429e944f256e13a4215870102e206e40bb8737011e0c8c007847b02ea085428a84b502020c5436686b3052a1d7c5c98b390cde4f842e883cf2b7e020410f475fa9fa2f3c5ff866f056e1d7a39bcb5d29fa2f12380d7a30a6a18349738c9e8957040439f810108f605d419182150a2a12d418a86b3255e14dc9f18c17052a1c0223dc47b190e05d410a83230a2a0c5423d8883181911ee0ba8323042a145418a84ab0e6e220c23d44ab82022614336831502ea0c8c10a85150e6e1acc68985472f8e1e8c40284ab0e7e19b44398bed04b619a405f82ab04221744620842b2751261618a81750646085428a87371a3252bc380475f8cd2493440382a92942084421593d48e031d7c62942958cc20a5228bc177178112ae1918215096a05d436b851509ae0c543598c8717065f9ca7f866906e620a440f82950f76221c689833b203e1c0223dc101095630ea138d21d0449085623d8315282a226495388a1108e0404138854f10c60854191808f02ea003cb88940916b2283c64a85831a1d11ee08082710a9e218c10a8175062a1b34524940908f62d6469b977d2b264f44b72447b82ea085408082710a9e502423d8323062a145cbb7496786e6259a28bc5df0c764b9c4b3886d06e64a1c2c18b5c88f71b5436c8b9284e311ec4c28315282a228462a810104e22a443828215064605d41b9837114da0f3c63886511a0e19a4bd6447b930a0c54a0a8899254e3154359810104e22a44336832302ea1adc28b873f255e14dc1b5847b14a131564c2831506460854a0a8899254e2dbc2c18b5295231acc080821504e20f644f1427184e20c540ba8c55130909c64c28323062a31dc1388ce4930b0c8c047800f02ea0854aa58b7902020c5436686b306e6259c67e866d1522174c2eb8cf926064c8cb57938d19c226141209765247200b401280290286348c3e782c510025d8c0768f81204e06cc85e4d238d664c8c08093030d6a194423e922899c30ab4157869b0ca229da548c175064608545bc83152b26223c98c92b31869259e31d85df12cd2926191808f001d0bc61788b788b2b2e640b58bfe85e305ac5f1421585e20c8c5248315042a09c62a0836a842b16540ba82f10646023c0078315020208542a788632812343c2eb8271187908561788a49020208541eb83150cd21c142be8bd904b60eec9a688a1152230aa2caca490cd205d42ca82f09943011c97f4a498646085408083d705e229245dc825b07765e6c6384a49864604044318a491782096c1dd979b19052926359808f02020c8c684865502ea165679c831485e30bc4080821507ae0c8c04783150d66003c52485950afa33842a78863281234dc5e7863b05bd292663d8c990cde3422178c101042a0f5c0ba8323011e0c5436685d7001e32845248c7b178a05dc4318c9f05e2305a524cce10a9e218c2a08a4899c312dc5f1825b28893286643859599d231040808863064605d418a94af1a310b7e3858ce0842b0c8c047800f0d6604040ba89e3062a1b3439c92df0a9e17ec10a8ce30bae464a10ac31505be04040ba83230d661ce42a7853725be278c1b58c77042a31d216fc1010d661ce42a7853713c6) (ReplayFast.packedGroup 6 0x1bca904bad8b0e162c5d688f71b3d3a8673b86931cf10ef62c28aa1077a2ca26cfcbad01da2764b4280e7220e1af4314862f0c621b1c311835d1b3e3a841ef82c52cda1e42750c0ed030e107c1ef4d9f838e18c436380730582093c1ef877507623dbc0cc92b514261c5c5944bad8ae2441c31486230ade1a7a504ce2f1c1609d46ae49dd846a08e470443bd980e487c1de49d981ce441c4ee95652c7e27624eec03f2d0a1af4314862f0d8e1614311858b13ba091c104928d23e20d724fcc4791e49277636386b713ba0c9c07386310b0a188c2c589f92366283a4fcce611c920f8c73b49dd81ce441c2c2858b235a0f4c50789d9a486273670189c98c52188c34d85790d391e5601f86310c460a4410180eb010502361e3808c87df16142c5803f048e4bdc10441eb8b0e162427b844081cf174c88381eb01ce188c3148ea083d727e407385851a62174c0f593a92c8907ae2c280e71a62161c88385d313f24ba469485dd0bb64cc4288816103d61e5497a82c3151e0f1c1f747958b0a18a4311846b27521a621f7c5870b0a34a433182ad139a272454782c50c96219412a80c9267e22841bf83770f3649343ac827b263e1e3cb4941eb855a161c2c28d290daa27344e4910705822a3c32583c710ca023412a86631142227c38b879b249a20fc069827b263e1bfc8e1969306fe54ca073c9f92d0a4cc4883832f0b0e190c9e782ad0f2a27644ee8d3d0bc2178c5048bad076a1c4c45088a50f361f6c07382c104824f4c046825504f64d9c1f7859303d61be41bf80d30eb21e4c10d8e1f2d4a3892073c5870f2a34f488385d313f24f5c9e793312d0a4ba450486290c464e1434c91fb2c8603c40ad80e6975b1b1c2c285870d6e0c947808377078a3942504c58727ae18a431786c70b0a188c2c591ad048e082450483bb0f222eb2504c58726f639e23cac9f9279e4ba42c393d72d0a174c88386290d8e188c35b87952aca46b4123832702b64c249bd86988f2b367c2c3933113f21b1c2c286b70f2a0c9470683c51e011e564fc93cf220e1b1c35b8a0913f24f3c2eb8587055a4f5cb4286290c5e1b1c2c28623079e3c043c893d32dd609543ca932f28aa32926cfc9f90bae5a1436386b703d2367c894858727ae18a431786c70b0a188c78081f30f222a7a6cfc1e9266227e49e785d725d25a1488386c70d6e30141dd8d9f1413446450483d4a2331af436382c1251a4c126cfc1e90b0e4f5c31886c70b0a188c35b83251ca23c040f98d9f153e040c88c8292a79f4f3c88353d793b6175c4fa53cf8ba6188c31493850d3527e62e991070c52188c2c389f90d364dec9e7532d87924cb29e9ca9f0bae2a529e7c5d30c46441c31489f91d431a6c2c293a893f34cc49df8ea10b0e27e488385d30c4618a434c824d27a64f3c73c53d3a35a38542c98e9708ca58da9e7d1070ba6188c31486990d8e16142c386b7076a0f1478083852ed64c22750d1070ba6188c31493bf0d3209342c285870b1634a49e78ea10b6e088471553cf8b0a273c4e580f1049a1af436386c30b0e1adc22f92f525de591c9bc53bf8b0a4e149d4c00f19954e262c289cf139618a431786c70c460eec3c88bf8a67f1614156910705862a3c43283c7267d4e162c3937b801e4dba4fcc9df0bae27e29b7ccd30bae33729b3d33f26994d0e3ba83b0a66316142c38d331a7e175c6a352e98b0e162c47b956c9003200498252d3ac963792968c6310c460a3c160928ca5835d2469943bd877a383290fcd3303e62a82883d1070e82487a95bc00f19b94a6e6d084cd1c714a6670a8e4b04ea35aa938ce151cca0c0c6d95267848a4a32931c5850b0e01ec03c85fea4ab003c66f521fad6a161c90f525183120ec2927d2431c05487e90e85df0baa34f290ec5850b0e5d1469852158cea392a900ccb518de14e466051fb8d8e1adc19485850b0e3ae470a8e651b660c0c78051f18f220f7a8d9c291032e46beb448df11bde0f8c6f551ad8b0a162c140919d848e08228cace6507ca3812894c3cf0649441e8ca91290b0a34b42c391071a7146562c285870bf544a60078cd8a0df37ec6b08ddb01a6053c8375119816249e2889c10b2d0d441e09485d71d7116ee36a85d727a616ea852c00f249d395672a8e3707d237da81cc6f107ae3baa80fc46d19c13c065938b170bae2c7a77bc6270c5a1a6a775c54f0e71350e07683509a835414389431386260e1a69ac4bd2835345e32485d92c1a4e7a67dcf9f0922467266ac5d32f2532768d491a309163e9a5fec42f0a8e468a5fdc6652ffd24ee33786e712752e5e034806d0a512c867758f011dee0d04121821e952f095432586670e0e11dc43288a1113221848db86a52ca9278612a92d0912f1b7c99a450f809a0144287479f89ba138c82546178206519a216d2cb2e4a0aaa154c15f29d904a66a0812919aa345c2a197fb203d04a62168cfb1a86225c5fe8129172e04bca378d170a7a185c15480bf1939185e6a1889717fa04a45cb8cd5001e086469a927b28110aa666a8129172e0aa41518617106a20ec3db878503870cec1f481c28c2f33543cf8d168553345c3d092870f3d04a61eb812885470aa430b82a2885b3274216889717fa350c2a786e91a2e150405f866919aa003c39c940907ae34d45cb82191a82160c41b924d2c2910b62168d16912f))) (q (ReplayFast.packedGroup 6 0x1604525838706260bdc1888db11c26054c26692ff131603240414a4b9b9e039c2c381651b6213346e945818b0e039c2c582231b9e389c3ca86310c4639dcb36858102ca36c42668cdf1c2e292a2c0c581070d1e56073858713bd160631186312cda18a404182c3226a1e5414640af9b9e039c732816506260e1c73b803d0b16161410480af0106160450040af807a019c70b8121158602bc5d64e659b9e162c2c282091d5e3ae474a83671b6213347328cdf076a0fba69ccbd716da0cf466e49df922208644ef49299b9e24a43a08eb89253162c2c28929049208249158311007e161c69c90a51cde39e41dd93890baa277c70b8bce9cdf16142c392c09a7316142c38d391a5a175c09449298e8224a2732ce770d8e1adc19595131b62133457b4e43ac7636726e3ceb91d2e164c70a4a09a5a6380a494cdcf0b0a3ae474b8e150b2648746964581876a18c431183c7077628244948dc70b020a4a504c6310d8e188c1d8818b141138ee94d8e429c2f18c436393429ba7334c10c8b6c9b9f161c07382510b0a54743004db3969e30a462f816b1769367e237890093b318a4311869b0d3e25fc4e4c251203d24061278ce088cf16142c5919c877b0f9c73543a586ee4c8218dc74d2699039e1de92550636039c75c431b877a0c6c1d291070b0a161c128860108ce11bc4809673034a273c66f490184a2407c314862324aa1a7a3f7c3b7180d0ef618d83a501ce441c3f783bc900b0f141dd8ac88fdf0d9c2c285870fde0944b278601203e54f403685811b9e18a431183ef0d3d1fbe35e86290d8a188c2c385890fde0204126869d0d36003c2b98561087e14149008eb48fdf059431886c72a7a0e4473b83bb0b0224a40c583b08b0300ec31886c70fde0ec46e380b1024249e2233c5850b0e09446d943bd877a119c1da80e7074a0d9c1f78eb888cf0c6c01d80e7220e18a436385850c46162c35b8e77078a0eec1e384670656545434d869d1c9215e41f38e0288cf18a431786c70c462b24480879114250ef618d81a907790fbe2c28587001e16021dec3a50636039c883825106ce18a436385850c46161c2c586b72c9e407c19581e92a2a1a7c0078ccb19a6367c66e431b874a18c42c286230b0e162c40283bd0706119c18b820906220a441f7831b13910fbe1f7858b0b0a0e9440283bd0706119c104831103d20d9c07385871cee0eec9c48bcf1b3e30124e4c5850b0e272430043ef900a119c073858713b20c6c1f749d987be3a1a1f7c8050b1616141d283bd0706119c10491070622188c3188291070a28041f783170b0e272680f967308de2722233c3a5100a0ef41c180e70b0a161c4ec84672a7a2eb4300901f08d2374c5508c0718c20ee46f2cd5f1cd612047374dd38b0a161c6e38e0d1abe39ac7378481149a09d47188dcface639e26e3c3bb078e28f25d6cd691c2639dc13c8aa1077628f2233c3a5100a0ef407386c70d6e0cac5d685690b0e1adc23395b51d71119e2c2858708ce55fc75c4bad9a862eb26d9c4690c01350e2c28589084d2eb61da83a506ce16142c38bad001e49542c0cccb19a633742c0934c975b20141de83a50706039c4e4901f1d7127267558d6b1d2e273c4e449d9900a0ef4318862307a60a4a4e7d63d1b650ef61d280e7220e1af431886c70c4648acb2783bd051e4b44961815f06cb0f7c1b243bd87aa0ef45028e76900b0e940739107100a01ec31885850c46161ca96957f1ad2273c4ec82c3285d276631889d91edd273e03c85850b1609bc1048e1304f20f3c73b4805900a0e940739107139e09bc1a882af0c52161431185870b1639246ac825124ce283c300846308d211bc01980d31c2e3824223846d1c7638e4721804704561a7c71f83f702ae1d5c00784812761273e3188623139e00fc98d88d4939f20141d280e70c621b1c4e789d907663dbc1a1964f1759273e07386310b0a188c6a183cd2dfa0a4c0f489cf0ee9367eae9970c939f273c9fb8a009a870f44b3f4bad9b8e06b46f14581a79216024e4c481185123666a98deb04ea3792402c8d904de0e9431886c7175a0ec40be817f158620141a88d531be209dc6f5480582fa05fc561826f074a441c36386b71a86367c4e4880524152b0e2c5858900de2b0a5d6c8d904de0e9488386310d8e0f3c5d6818707660d0c6cf806f00ce373a6cfc26f1b3d2eb61d283cf01ce374a46cc3a501ce441c31886c7175a0f441e788d911aa27641d983431b9e374eb278e029b9f1af436286c70d861adc0cc937701c2367e1a8962513912eb65d686c70c6249425d6c6c70c620ec41d280e70c46380c4028a098526276646c88d50ee920162c28587007e1dd4036957e9003373c6e983e91b910e965d68801235e06a44ec86c70d6e2eb44008dcb065225fc8d783b50c6216143118587051e0f547328a09100a37ac7048da10606395458b8b1f16520e949a68d9f114206bc331924d13c139960078a6a9b97069c8d7480587d220146f24d9f9b96373c13a8d5090032eb407391071002367c70186931c09367e75083e51cc21a4c732480190020f44883911910032764b4286bd0d8e1adc6cf83d5082a0ca40c68121034620049b84f0184824a326cfcbad01ce16142c38d9f1e4a0b1403d86011e013c961278f019bc6380c0d88eb90aae3ad26cfd6850d7a1b1c1d2877506ba) (q (ReplayFast.packedGroup 6 0x24461c380f1033a032c9d28d828ef7067417b922b1c1e0c14735877b01a6061c6fd477b870e067405c87630ef6243e05380870fdb46ec6c1477b870e15961378564833b1dec0ce8dfb0172376c07c83870ede04640a985751d211dee0ce8dfb05ee48ac7078305034239aa0cecddb033a35841c380b90ec659ac137890f1c72159612680f1059e1a5c74b419d9bb615943bd8e39033a262c07c80b90ede046417b83052456383a0cec169070e03ac01d80b90f12054c0a38e911b7611ac90b87ed1c3e0924707819d1cd609ccae3477b870e00ec07c80b90ede09343bd811902a6051c7488dbb08d61fb23bdc58b0b0a54547078305131515966fd8ddb2ade2a521c3c3871c3e159471c829b1b0655bc58f8911070e387c2b28e39045a011c3bd80351ac2243c8374b1f8aca38e41c38e1f05364edc6c14a95835e360a488c5651c7202e44ef87631222243cb2981891bb5243e2c2858b04de09d4ab18e0e8acb02e43c483871c3e277c3b18a951b06243c6b080870aca37ec053826f08ce2c7c7074565952a360c73e8565035e36ec8368dda921f2a546c1890f0322376c0ce81af1bf5243e2c585852a2a383c05c876f1cd60c140c9819f1bb637ec07c890e952b02e44ef876f00962e547078b7f1bf6053c54a803b012249e407a81a91cd60c1408c4a95806a0e1c70f80b90f12277c5ca8e0f04561dec0238b7f1ac22a547358b9f04de06548374b9f81c60d425cac04b049a02e43b185850b1600fc91582092a2a0bdc1378d612b16594c0a38ddb222636ea5bfc0b90f120e1c70f8e0f033e358458fc1a11cd62a5613c95c693bf3a3c4e4c0d701b635840cf8dfa8ef7111c3bd40b981720e1e121928c8173387c1c38dbb028e277c01a804713921d5c06480b9152927262c38589088e1dec4e48e95089e273621f8e8c8ef716142c38b7e870f0e1c58f8e38870f0e1c06480d5019e27321c3ce1f045a39f43bd8e1f008e00d42c28587172a1d5c2238386972b18c40a98e912d2a0f647b7838896ff55fcb334b1f82be5d8c3bdc77b068639f254ac0c51b05277e11682311c72277c74a4387870e55fc74a477b865e387c023877b006a36ec0a380f70262135c2b28e39045a2dfc7498b1f152a0a6c6c14b1f972a2c7c6c181b31bf52a5635e86c70d86161c35b807b019203949bc8a950ead2e5658f8dfb035a4e946ed4b7f89ae161c2c484e109ce3a44c098e8c963f157c2b18e911d1e115cbec45658aca49846c14565836606fc6fd8e930aca3a5a561c04704621d5a54ace8f08963a321c3c447070e113c0f5c1eb1d19284e36386b7235a0c9cab249df8b0a161cb398e96939b360ca8f8d60931706747354911833e3582487c14f02311a6e1f48e388b0309e4a8b43db819a03646bc431b8bae175409442a58d3606b40d78d7081cf19e49398b38815f02bc18d80e707b625fc0d08e7881cf039c152890f12220ed44ef8ba087b70c6c73c831b01ce16141528b8f235a3a2470a898b07b50c6e0738587054a2e542c28b8f1426174c4e683b51742190c9a688a1108e1604156869306362e6a525cda307d236822c0c6310c46039c2c282a5171e2e8450985d3139a0ed49a688a126325c340f492f301ce16141528b8f1742284c2e989cd076a4d3445093192e1a07a405786c70d6e28a42c094d1156a0ca40cc8dca8b031a4c2c049cd9426039c1528ba10ba6039c2c38b950b0a2e3c9fb81e9139a0ab43498b9b0cae49d2509c0e70b0e0a945ca8585171e284c2eb8b9e9427039c1528ba101ce0a942c28b8f14260ed49a688a126325c340f481a701ce16145c780af0d8e1adc95a91ef1569262e1e783d11315284e07382a5121e244473b89df8776385c59d49cd81ce16145c780af0c621b1c31186b7051a0c94514932d1569262e51481f3156924a62c3858b0482088a3cad3a1164d1dd6024844f16fd1a6e6da81b91ae51606931916887df161c2c5824504450c6e32b8678854b161c2c580e7044e0a941ed8e1d043234fc2c380e70b16089c15283db1c3a161410c8d292dce1602152c6310d8e1a6c1f783b1235a0a9410c85870b0a34a43638631076202bc1e793c3163e2a541b481f31c150a96363863107de0ec41da869b055a161c2c580e7044e02bc2c28e1906d20f3c9e18a13163e2c5c59482550cc60a9418d87a087df161c2c580e7044e0fbc073858713be08644ed87748d3702bc073869b0f2a0f8472a8e372c620a6c6c0479581ce18c436383e107651a6e2c3858b01ce089c1f7458184322f3a28dc51b19bd115622a8e98815f02bc07395a52c6d115675385b71c450fbe1f08e1c870f115422d8e908627161c2c4843e857735846b284cd1a9902be05793bf057602bc4948dcf01ce18a4311869b2ec605944e785850b0e4dbc66542bb9252373c07386290c4605b4189816d0c52188c15d4313aec61a6a057c9291b9e039c31486231d7202bc0b682bbaec615cc34e40af81ce0aeca8e80ae857724a46e7824d1c920aec73b83e713990aee6e782431c4e011c1268e490492384c1148e951d5e114c01c85850626069c6d884cd199629ac0f982bb04ea04746b481911bc50c4e6e78eaf1d723a543188623049a092414783b51b9e0c4c0d18db086270d9c26683ef19bd02be6e78e951d5e114c01c892901ce161c2c582231c4e011c057826f0f2a) (ReplayFast.packedGroup 6 0x10c79695ab048a4104072922e848b10fc76995ab048a41241ed893f06de1712122c45d0ab610fc76980df00863cb4023900f048a166c2ce90372016120445d82752e5a40622e2c43f1da656ac49f84812ae640da22ec55b087e3b4c023900f2b56488c22e900b20920f6c4de893f0b260dbc6cc90368ab710fc76980df008e403cad586510ca61174824855b08be0dbc82083db127d156e06f86530ca2010c79695ab1b3240dc2ad904101ca12c22add5ab008e403c06f86510ca61174824843f1da60f6c240893e88bb091423185c50bfd10fe021956f1e590dbe22f845d2082120481b41e3ad5e40da06fc0431e5a0dbc072904101be3b4c071901900f2011c80795ab087e087c112938d03c6171c2e2900b051e412434e827507b6232a21fc0431e5a0dbc070900501c64064023900f20660d041f4902486df010c7968047201e56ac6e2836e87b70f6c33a901886df030c013802501360274914836f087d0f6e3388047201e010c79682412cbd0a969e295752ce9086e322962683d75f7c55d405b80b6069402d819300b6016436286c7022a07ac10d82a51b91086e0cf805a83d700ec2c5858903d5016e02c805b0ade15b4702405b80b6032c06b80591bfa36fc6c485591d4a03240dd93a51bb9016e6a780591aa6016c0c48d5080b703240dc80c51a95016602c80d3019a352c9ca8d6280b3016432380c92a3d01662c583db0b0e23dc06689cd00b21dec6c2800307b60fbc6c8858b0b0a54546ba8593019235dc2db805b049a365434b82cc80b7362c6c885850b0e35f437c8d2480b303344e6877b1b0a000c1ed83ef1b22162c2c295151aea164c01d80c90b0e11ac02c8d71125235dc2db89bb25de4ba46be8333170d01662358003019a27343bd8d8507ee0f6c1f78d910b161614a8a8d750b2600ec02d80c90d7a161c026816125de020c6be82411aee16dc64580590962156c14a87f31b1e02bc2a2843480b3074c02d80590f261e3c42d821b2d260db42f54929809e24a497792e8939b024496383da8ef7161c2c484f487df11b41f743db87b655bc3bd49c981a6025ca7b96d89317112c95d4975889e4aea488c0f90eb9243e12892bc8fdb16142c385df0bb226ea0c8c04d03211dee06c80d31ab11da627181e48d37055472e464781b65a022bcceaf2d163a7a273c5871626139c18d85df16311596128922c89cf161c58d8b1289a318a42c286230b0e17ec480869e88ff191c1794447828e5efa1f7c5850b0e1a5498a40039a86000a1deceb9242a3aaa189c975062613742708dbc86273a6c2738dc081270574a764003800636a40cd8dfb031e376c0d880931d25082e35e86c5009a014428541eb809651f20c8c10324f1002e3b196528007002c00140938aae3a5a005c0931cae045c11c82351c72284c70740038322024c72b8151000636ec07b81eb1ac2082c08c89df0015082e0498e570b0a162c17b83030602383c7358289041907ae0018dbb01ee01140c88e8f0126395c0a881171a9218a42c286230b16035c005811905ee0c0c1808e0f142648ecb1f820d1c72387cab68e952cce1a7413783330cea47dc5c48b9908fe0a7414b8d22801703dc0228e8f0126395c0a880350b0e16243b687730ef24aec223966708963a3422084d702620cbc19983ef1c3d000e0c88e8f0126395c0a88035009a07ac10587731392000c6c180430eae1e241898e0f060659d408c8ddb01ea002c0fa83bd1ac209e42bc43bd8b16162401d84d08627024c72b81510006360c1058773022e1b1c35b831305ee0c9c08c80f9032a376a189c093022e284c71c858524760a6c70f400383223a3c4e4820b0ee607ac02680931cae054401a85850b160c4c71c80031c1e00fc8898ddb01f2046417b8301247658fc1068e6b1c3e3a541378289158635843b183bc8007082c3b983131c72064474789c903d601340498e5702a200d418196750232376c001800b22261d5c01d87891ac209d40fa43138126395c08b8a131c1e59d49d38dda841706444ef81911d1e07ac0498e5702a200d495d80471c3e082c040928c841700d40c88e8f03d6024c72b8151257601241898e8c83d7111c22b844b03d63a420c8c093022e1b1c35b81910652284c71c8e5707d215946fd41918126395c2b28dfb0d3606446ed80f90126395c0a8820b02321dcc3c681171426383c2c3858b1d2e1a5c47b82c71c3e09bca8b43bd81120354053420b8322376c0498e57077a054408b80350b0a161c2c5858906060c047078e6b1426082cb1f820d051238e40408e9504de358406a96530eca567c4e64191832206246fd4191832203343f641918126395c0a880350b0e162c1f283e91d2e39ac71c8697235a064447b8e0f1ac2387c18181d3058e09bc3b48ca0877b16142c38229047a08e474a8e390d2a11b42ff419d91121bea05cc6452bd5024e04980b91bf6067471c8195077915e60ca8e6a870f021c0534185851e0f5205cc0931c7206741c380b90ec6061c0c28e6b1ac209dc06a890e8acb15e474b4093833a02e43b785850b1615946b0803b012654540c88e0f1cd60c140c28dfb029e046407a80f724f201346dd4565870e02e43b189110ef6360c0438565014d1dee488877b033a02e43b7804b172a02644c58dfb029e562c08c826f01ea4c9493c498b8d8e1adc0b4920b2585)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27f431e8f71128d0d7e00a88f3056e01bc03982cd00ca23f400980c306be238405f8f790e5a3ddc2a088e886bf004c03780c3002a23cc15b8073059a3dcc05f88e0815708647b64015888223d422088f9015623741dd88e30e2a110400a889f107e019447e924710c6239a055c4410156005403288fd0b5e228444f924d107e564c46d88730d261a141af88b704aa0abc48245af888223e44328a95116d02ae032844111fa19b447c803b007e16bc47580ab11121d349a68865076a0eec45b967f299e237432892188157110447a801500ca23f4ac988db0dd6110447c806511fa218c14a88e70a6e23a49cc88de802b110447a844111f2174c2d788eb00ca23f43368071002e01cc2eb839111da1b9c0969303043e17149a6889923d6005446e94d711d1005603880150155171622088f900ca23f41da83c7077622dc9d988dc88830194038806f00e601d41c8844113fa27d41bb83c50b8a174c2d788c125e9171603289fd078a27d41bb88d513961efc2e248d580ca27f41e28377118323049a688d5113219448f596ab124a0d7c15693668b8b01944fa89fd13b61b5437e95e511110d7e01d803f269502ae1eb962905de02ac1af45af807e01044834441807e01042d7890700e601c41c8890d088216bc2e289d3002e08844e0864321de242c48a96c51239245637583d7263917161e2866d002e01cc03a85870f7e1b9c99185cb1382087c9a688a111321e6c8f596eb2d56233c48e865124320f5cb1482ef243613fc1af45af80e601c41c8890d08820f1401d803f0ba616bc4e09337122a4d3446785c5113219448f596ab123a09944398693051d16be00b803f008201cc32787bf0b5e08844e986b30d764cec485835d07ae21c448e491588820f1446088cf0ca24d3444c91eb2d564c9c48e4441878a0ddc220934d113e20fc48a85d30dfa1b5c03780130e7e218c06193e5129d24562208377007e010439f90fe88830ddc03780130e7e218c22080c327ca2552220c03d1fae01048b38071002a006403a87bf0a5211048ba84cd027a4fe44b6490d80e601c41c88015002e00fc0208915138e193c3df85ab0b5e08844ea85d30d661aec99d890d06c2218c09e491593de0ddc0398071072223044688651122a247c39f895b222a0ab4990495b93de0ddc03980710722245448f96ab0f86174c4ad8863133d256e41f83772bb524564608a9511a1230601f826f055e07cc99290f0912b44fc77a827921f911fe2ef915487b715f42bf89c70f7e2752032c06507b6279c15b889500ca27bc460847f11a21b4c03283db13ce199cb9095df2caa271c47c88af011e211c45e447f80ca27bc0388073283a11fc48f83cd11f20e441bb912e91830f6c0378073059922f601f804124ba16b431c9722912b0f6c38e87408b3b023c8f243db8b3a019415788c1117a1b4cb2a88b30fb623e42f583b5117622541ed890c920b515447048c18b3a577c45ec06513dd1676032859d11a227bca0e8651055a59b42f5826511f20e9448f459d80ca23444f78651076a019401d803f0da611fc48f8265079a0a3c47c9655055a0ddc978447f8da60ed4032956705aa0f4c47c4065918222f4032863d0cb22504369859f27ea22ac1da859d08fd2306032939f113246dc2cf87f90a96256a45ec065117a24144859603273d22f6ae180648b3b01943a6959a88ff078c46f4065918225ec324859d15860194471897d117a0f24369975e80cb2b0c2ce8065119622f44b9847f122901960328015002600649254ac3807a00fc561808f16260f348f24b13958619444bd86490b3a2c4c58d866727ea1b4c48e4b1b92f619241e9966d04a64d3a589c3bb12292b0e4bd864918e6194456183b52cda09941e288dc9587199c4bd864927ea1b4c54a891c937b0f4c2f5497b8b3a24ba460c59d12f51efe32789bc8b3b23043df890b0da6595445688ab107e1d34a0a859c8f7f2b0c589891d0e43199c12d83bb0e421efa589cb131636078a589cb13078a0eec46e4b1b876a2c4e36994112ca92b0e1778ac303c610541e683b506ce1c5444c88a5236e1f6c5ed9435119d2b0e5618899236e5954369942b12b52b0e9cf8715078a237a54ac651264d277e3698128937b00fc0208efc922f086444b48c1937a24e436f8917179a23a433383c52a925aa446082ad139b0f44a0e49178dbe237448b82d32f6926f636f808f1272232c48b86672f6a552416888b907a65daa4ddc2d30f2524fe32493af24d924e636f83bb2d1924a68a384811de9111e0228446920f193c2d5459d807e010448389090c9e16acad785d30b3a1bf21edc36707b5232e1e785ea8d470f1435148c7808a4eaa462c1f327ed22ee1b983ea8fe7193c2d747938afa21f2344c6492d8d1a1e0de81b92009191e7ab81bb1e3517fe2a985690e6917ae0f1970688430b6c21045c7a1160c1485745c58b3a23d41b4890a8b3b0dcc1bb88da8b374154a8390008ab705547e9445d885e496221fc90d02d6247a1edc2e708290dbe321864b118909169e4870283c7023c173976a81cb150c2a5895281bf037cad580e50c9e078c1229041008e403c2ad80df01ca193c911900b087e3b4c24088bb127209d42c990190d124122122c047201e156c06f80e50c9e488c805843f1da656ac22f868f0d0e366480c9049206e09d42c988c681cb) (q (ReplayFast.packedGroup 6 0x31b24a5c5370cde58a4a04871d0a82252c0078bb692971bac1dd866f04b6252cbcd873f18d1252e12d83bb0cba0adc31e906311422ce22a6c11706ce0c9a11fc23f0a99025604a80b48ca70f34b7e826505d2404c329820521c9252638497b6896303ac2584947877650449354943893a19ca4a0c033007211dc31f92cd126d223615b888c927b1b8c1d04937896e2cca497c643269a4c4c01b80390b3124a61e283bb156d124eae383050f1a1dcc00441918dc210bc330853908f212f493284928027004c0c849258026385a48fc01312912476009920e9237004c984489d802622723c8c0130f2124660098c7c922b004ca44490d80264dca485c013250524260099374920f004c9bb490580264dc2481c013250123f6009927891f3004c90b48f58026484a017c013005d020e00980828ed305343b448f380261944ae648ed855e290a473c21911cd23ae77f827522090286050847c91d31c34bc048e78ebe49f493b48e38afa0b4c43d48e18f760cea46fd77106751c963928b3891bb004c23592d88ce7192433948db8e0a51ca2e2c0490b8923563848f3891a30efc7e348cf806e3282465c6451d01074630781d0864700a419148c98db25f92366c63b0d9923063158a7e8b9f19842e748bd8c8a399a3a7c6450e9d22e629e944a916f023c9054009828e002245ac0f92cd101be174806e90eb1ba47754849811e4cf2404c08f28591f8604787e08fcb023cae746cf811e578a192c08f06490cae047832a864f023c19346b5811e1b3a06fc04501bd0c3e35a86b70d721acc18747df811e588a3dfc08f27991e3e38294528ec3193c5c846cd8cae4b1233bc08f2e31181604792088be70b54bf745eb8c9e556a1cec709073916a636685a88153313c00140198c7e1f7a004c0f70231000624087e50eca02a400080090031171606d898a8b5f120403a45ad882e2aea24ad0d1232206dc7c7447f8e9a1f0416a95c90c1e0e62220c761273d10fe36e8432883b12f427694a1100e209220ac6b30d72142a1edc15702aa1bfa05dc475093e02ec24b43cba07a122c82043c980a2012c86e8f570916435a1c8d26d2bda4aca152c1d305490ca604783288717057cb4b95870276050428095c486df202443a43638bea4d021afc0132da90bb631d863d17190b8e1fb844908390b261bb811e83c71b4c36d8d1080eb034cb6c40738cb6211c403849d27f501c641f87b70db20db4b5e83370ba63732037c08f079a0c92032d0d107d24592020c0372a0100fe04782ed065500f6009804d262100ee9d79740806317cc34c40198072120422893d8802b188431682928027005400c801300ca26f445c4015802626f403288cf002a019445a8030802b0054009803f008218e4ad7836e806300541dd825b00ca004c17b803d007600c401f8713072a227c44c88a500de20fc8f587db056a0acc1cc82d10d520b84171841506ce0fb437e86ff08b6055c95d87590eae1dcc3c78763023207d4b358ec880cb01941578015078e0064009807112324d9c1b3841505ce240c1b9891c80e309541578015078e192c389806f8026226445291eb0fb60e641f582d106ce1052032c065007e0104009808f2b5e193c1578015078e192c00c891b0cba22f4a52886c80cb00fc02080132b5e193c1578015078e192c0328ab10e26242445282e70fb6561420a4065807e0104009808f0b5a174c00a865d2c2d00664658012802b004c047803d007e212448f801513de10fc4c140158e16004c173841506ce078c1da808f00322344157806513ce197400a88bd06c60faa032c9430032234432683db135e5c544af401980260b9c20a806513fa1bac0378019008201cc03a8b67002a279c33686510e7e218c4f191150682180421e93d480df004c2f583d32649005615b89c70ce20194037807300ea27bc30282cd08fe003c4c140138592174c0378073002a0b34009844100ca01c401f804100ea24f415b835f126e16b42d5892f0d6618840078d0907224e0c4a0435f8026005449e82c90bbe2502164c015002624f40378073002a0b341af806500e20adc00b839113de260c1bb800f225d005ec0b959a8027005c0098065001e252a00bc01500de00ec0208073002e0b2416689288593004c00a82b712ad005e009801512ae0adc037801500e60b3400a806f00ea12c48a64013892a0d7c00a8013093a279c1e491db114a1f6c09483772869004e037801500e616bc16480750962004c061835f00760e2c2e28275002e3b021c5c64d04aa01bc00a80730b5e0b24334847500ea12c41af803d007e39047e490f91c7a0c141c583cb10da228433d871313cd12562d78015119212544684017807a00ec00b803f1d9a3b9c778830305362c822d7c5af002a279c324835f2d8a246c037801500e60b344e645c5802a01bc03a84b10026030c01f85c48b5f01bc03a80150962004c061803f093a16bc2e2c0bf1ebd16be00a85af00de00f403982cd056e3f222d7c35f002a01bc03983030b5e0b3415b912a8b5f01c40398390892b18fc3828711093a18fc334847500de01d400a84b10882004c061835f002e01cc4508899100e211c33d86770ba616bc24a8d8708565e74981829704423da22d7c49d0c7e00f400b803f00e60a6414d979d1c4239fc6d58e11043e0d041818e588883019400a89eb12ca) (ReplayFast.packedGroup 6 0x173c6104dcfa70e279a6b1cd631b9e3d1c0d98ff89bb737146ed89e688270adc2094ddb835e3e7a6e9c0471b123bd48a3912f20d608bc0874dcf835e06b47984d7d9afa41aa6e2d21121592e565ca8dc51e5d045636386c50229227644e83269b9b401c87481bb20b1372e1dd8aba9b8b06d47d24dbf810236fa6e0c07b00ee14a2301c46f0c0636fe03e85289b7b52f4a7985289b2336440da81ad20d136ee31186310525088e1a9822290f71884bcb419d90f60672622c5df0bb231125adc46108852c461b48b5a813b02740634a3ba2860fa4866432d940a0edc5fb832d14752c3e3388b110bbe2c3a2e3c5c71f6a3ee417f8fba9b5336a47df4daba1ba3d4c24890d49a4f56ecbbd8d269b5342d4181909083232f3c5f18bc503222fb26d0c049008e010c7b34181804a06026c4c035007200cc765405780ae563c6c44d719b4203646b84da19ae2037406a8ede9b37009c9c54d99874e1b2a504ca09035a06c48244a099fee06d484248d9941223640e149eb80060a2c6ac8e311c9227ac70441818052060208ac11511f936560db8f189a9703646a54ca19942352a6c8cfed036240626c7c1ad036a41f26c5d02503623fba650c0dd194136262c586ca9b0f011c8fb49db93b6423a6c2cedd1db1171e2e38301060642326c1d0ad1ef206cc80d4d7da15a06b480d4d799f1e43440d990349aef035c0658f9e963700d4b32455b94de156a589cb1b16250e1e78183871f3d2596b3c80a7010e3e4205ad6c10169166e2cd89649aeb42b489f83e5225d35c66b880d301b63bc26b8cedb01ae429a6b7cd6f1ae235ce06b80d11d7935c676f80cb1ea535be06980db019a3b026b1d05b1eb606e48044d61836606d47bb4d4f9f3e06cc8214b919f862e4478481b51e29352ea9f953b1ee925d623289749a933d247fd81bf2155350e0e681cf0105039e31e80e69a5306ec8a9497581d625d2684c2ad1a113496813907303723e02691d08121c206b48214d09a6da0f9c1f190bc96ff053c5bf4ca1819e3d4a645c6031276020a63ec0230169319e07b81308ed301143b44c4f84ee29525d6d04d03663ea25cfc277070d2e560db81b320912e460db81b31f5d2dfe0a9814720052cce0a481571f5925d6b608e32922343b41f3918c883301244ba40979b5e06c46cd4005829e025c4888773000a1f9c20c496192c23212087c451021d16962d2842896430a0c6f44b1fa23608b48974b1b846208f484a4b13a13208bc85d4ac3ab460b8a48fc2ef123d0db6376850a866f0db410c8336848b0f141bb82450e252ade7a6905303723ffa4b2cff320aa06cc79f459b8b3606bc0d68f228d0f191c34381ad03623cb2323c9650d0e191a4b2cf331fd606fc82b400da61e1334003800d12c92a567828481232d2a3e64e848f09123e62475c235047243f2000c4510001225644a8ee911d510b610c8547085e10b2546d79901892a2e32582550e0a11e43348a8b10c222844324a8b8d565862544c4bd27765eba3dcc177254e47aca1b91bc86bf05a4077835e85e7192c179442d817e19a4965842d0f721874a4e4a87848e0a041674a7f88b608f437c805c94f7077c1034a6f82a6055c0ac8fb894c7116c0ab81e494ab00d4b31482d8b4620b4ac04a3583ba48f423485a324465aec1424799ab8a587221fc2d5076e10fa343c1af0d0d09b6014802304d907ce0f993610f3253e2510c4b50dca51aa506c53b24d927f68388fb30606417a4fad1e322b127be25e84b714bd27ae13c85930385279e83590810cea422219bc6df066d276e8678593219127567fa81b31e85273659582d3156d271e55f82d31661070e0e18a8c8df71b4cc0341c394f6298c0e18a8f0a865fec37d41c383861c744e648e1818e03140128079043d03862d88219287e3db49db80c7018a4184011807701c204ec84d81ad2021070e0e18a8c90af12f41e041c390ae153c53781c314f5215e42b8a35138e2a2ca048a870dd64abc54485fb058e176415b915490af215c510888d87ae5b2a42bca5515160dcca048a8704321b544468a892bea29bc3af812f11c2215a446c5d91119274e825953122ed27360078a628387295405f8669097a11e42a089cd106e20d441d924d100e211c3db8785093210ac2178a870dce19bc98185d10ba608444e98a21025e1b940e182a293a719bc1e085c1146a2a2439f94dc939b12f452a84790a8214d40b88177146a273437583d72956278c5068a891ab62a2a4e6c4bd14aa11e42a0853502ee28d40b880bf09ae288409786e5083a10ac2178a872d3200940148269018e050c7b78d6f0b7228321ccc2d5076e0e624e5c4b70781271e5108a8b02d6298a37dd4c70a8629ea2dcc2d30e1212f4097887b0f6a53aa26cc6d710a220fc72785b909b21bea4e0c1e906ce0c924decfdb0606440a4d7cee321a61204870499f84960944194498b878a587a4c1c5f12f2525f6188820692f70934124828a92e7256c19282eb043d25b601980d5257511fe1df847e8c23185430897a692cb5b7424095a692bf150c297495b85ce0c924abc24706490e6e357839a85f715f418282fb2ed216624a5c54112ae252c64c49578a6e1bac14a8541129614dc4ab96cb07ae32544d48bce92af60542a0894b18cd255623b961b273d253e5f18cff25c22c024a5c5372812252c2a0871d001e))) (q (ReplayFast.packedGroup 6 0xdc7da4a6f9bf236aa0a6cb7f1da205347d5455b8ab629bc7d94225844e089401280790185136e26d8bc69f6742dc0a881551f813ec60078af69d8f3b1c7dd815321853d9602380431ec93b1e0ab814f1fb116562ca8cd69b0b36147634fad88ae0792290c4570a413e3e1b98aa895ff2aac1b98afe9f1b59440944ae59caa2b927bbc36906ee2da27bac36906ee2dda784cf092dd93dc616983690ebd39fe1bb86d31cfd3d9e369837705aa5804ad0445d8dc211727afcaed157e05ac5564f53997205ac5be4f518e0e199c12a91c49a5b0abc53949f599b2316c4fa8d2c9e93003c6604f199e322ab41b98b089dd71b747754f438afe0b4c10c836924413ce60b889549e670abc12a827a9e330ddc78c4eeb8dbe3baa797c00f18513c960078c6e9e432dbc654816b19cd3c7668f816b17093c6e65e97df16c53c66584836917013c263a888b117f53c1623c847717453c0e1b98b2a9dfb32140b58b549df34f441c64e1d9c3a093c09642f199fe0bc46594919a9e62462693cd272efd104e12d84129de7306c0b58b409de31f645fc4eeb8da62dda5afcab32fbe2c923d4c4170f522074a3845138e160b54aa644db994a31bc0b58b5e88070b6c2018512833b0b540ce44d9a3d6407452c4403a0ce530426d87b51191028620180a080e30b4c0384331871a0cc426c4ee98bb2564a3afc6e504324b543af4ee786d259c276fc8ad11565a3c46a40738c7e01ca76ec5d901cd3b6e25a9594937b0da416997768c5726f48ae46258c4a18ac34c4ed9a0a606ec7ff4e9f9d3e433276aceb520a9370e6e18de09da325f45bf8fc09d9b08bc11c91109d97374c0658f5a9d93044ca494e998d8e119c1954d9b9d32432a44ec8091b3622722fcc5f90bee020a0efc1df23393b0e34786830e893b0617383269d7f458486583e92281370e0d68dc29d7b564401396fe9d77011c0218f6a9d3f3a7c6c7cd8f1fe53ad60dd90009d5f0bdc2e38ea596420a0c0129240869f04341a781429d43034c0668eba9d3f06b48194e9b835e06b47904e99a06241ea74bc0d3019a3b0a6aacf8d206606cc86649c79aaa271a3dfc5df0f7d10a6214842701025a6a74ac4bd08f25882749c08f2bc13a460d98fa28813119422f840891cf239c6364d518c963542473ccb316d6239c6684e8f84865cc2746ca6907722f52743c74d2f0d025607580949d0b11e441997da9d032ea4bef8b429cff46e4b2a4e7d860609d450344d18c52188c26886989cdf1b4c16a97e9238539ae33697269ccf05b49614e65a07e41342db90109cb33fbc79d81b320a1395e06c80d31de5224668e88911a4111be237846b0d41359e0018d671c0236bc6f08ea5139312044e44e5586e60ddc553451b8a36351a724c5430c29390616082c3010538f632182b09c731634a9746158f4a27c4455861527b5355e16988d491031c5444c92a7236e22026aac2db05aa2ab26a8c64303850a966ae8d511a9a35541528d569c6f413c83e4e219f4e06bc8434df9891e12247a84dd98c7a46fa6cac1bd1e9d27567c79035037241fa323c6870c8e27540da8d9499f737646fc4a09941233ecc04400181ae0002392c6590e49387e85490a298a350fc6284e1d84820b322adc14f0ab51a1e0b886869ae71504be84c6781da581a3c0c5410f010c8e1e783229667051c633497d829e2cca48ec0db1ae520b6125882c921709244be43398c8a0ce21d3c3cf12390c761d3890a840b081418e48038dda200a08ec03502391f7e36a87de9a2f195c68b4dd99d0a06c46ec4e1787be12526edcfe71bb645da032c0652289384681e90490b6e403a6edc3032215311651e833d145128ee51d91628c0731143014dcfae7e37166e2853f0a7631e26e2cc850a8a339a6decdbd01b603648a54dbda156037486e4d89ad9a0f82691c0db019a3e6a64ec0cd01a63afa628d38d044e0bac1924c499daa3b440dd8ee093cf279c82d9009037643aa4f3ce17035a06c482547d1ab364f248e1460398a23122087ce110aa615a408781670ad6502433886030fa2063cb5b8d22821f19c46de86710ad2154ca04810f193a362430196ad2ade159c6e289e71bb6373c33a8e209c132f141db8ae69b9b387c8404c9d821e32740c98d890ad2154c9308e1c99f706dc0da8f30993b362408785670ad2154ca0486710326180c6914a8f951e33ec64e4da187c645e26c4c19f021d2e565ca95289413402487581bf1eb5043e708810e857f28246e6410f8ace043c42c82be96b7065468442bf8ad2154ca0486710c0615a42b5810f1b824e94691410f8ad615a42a994090ce22d6c15f81612d5a510cb5c96cb068636241a98da10c063714704814f021e376a15fc5690aa6502433886030ad215ac15f4e3381aa035c8a64d618e721cec36094da9a9335846a44e2388ee00ea6b0cd611e3a4062710c1b1035e3e9270fcf9f037a46a270ec6470d0e385e7fc81b5210d36466c88fb09c2719c4166485f90be431a5d6c7311b310afe6e28bad1b0619d415f4dd3819a034c7624d4fae06131a15fcd4f21c1043e6e982bf07d23be48b3810f20e5374e6e991109a971adc36386c5120d32866a58ca09c2319c46de4d758e6618da684cd091ae9348e6e289e7035a348c6be86752099383e86893df20fd38267e68fe90cea3f8a6fdc1af1f1d377660e8c091836) (q (ReplayFast.packedGroup 6 0x4b0c6dd81212a22241201cc5850b0e59cc01c8013802646547174039920201ecb2e8dbb06a1003600281a7016218c43118291031e3f0c00680392cba46ba01cc6230c521a7431882910006102c2c289eb11b20f9c70d400d8c62188c14886bd0c521b1436385850b0e162c2fd8a0f0d3e0c942ab957f08c61414b5b8e2f1b220f9c7008dc9037636d2002c0b1000a2494031800308161b1c0068327142659fc71596831ce237946d284cd159900360588005124a06ac0318dad08a2000c04b80dd0aae00e439f808704de59fc02d82f71e024e9c6fe8dff1aa636747218e031ade596c0068a550bc602b2043c0030d7a1b1436386c30b0e1adc74c8467134e595c1c48e2b1cba14249bc832f1ce23694736813f1b71016e9d383df1d0606dc6c040399b5a114400180390d7a18a436285870b1616243a0873d20da4e9c47b805b0a1236dc718844506262f7422a9537022a021c74c85fc810f09bcb3f82f7010d045641587570a4217745ca40dd8c52188c34c80b38006102c4e781152d69025e2c285870ba659cc2bd80b30a9e0372043c11f012e35340438d6c81bb000c20585871d5635ac4e784811bb902ce1ef8e88812f1d8c08f80a71a99018e318862305221b1c2c2858b00c60c9c1068e2b1abd018e3188623052218a4031869d132a0cb470d40638d8e16142c58a0f0656593a002c005235a06546d680b1000616142c3858b0166155cb3980dd023a1cfc05788f71c96025c0318310812f000c2c280471c4e386470389c31c49018e02c8dad08a2000c01c80630eae025c4178763030a0a3c2668ea30b5e377a147cdad08a2359c70a85490a390616001840b1aca0aec6b484f11ab904768d685870b0a59cc2c587410e3a23dc08e826f058d04767258dad00060a942d68dea81bb161c2c280050162065405996730aae46b46d680031e024cac06e873f023a061414783119bfa368c6a9428f9d0606c46eb4185849a1af436286c70d861adca959511120d047678086bd0d8e4f0c1e989a706ca0e2206ec24d0d7a18a436286c70d861adc3a0873d2a56597c48340b3a35a36b43174005832a02c43148623016606141de80dd08a23f044ee80050d8e0ca474e811c800b200406e84510006102c52583111c7638fc6ac84810009061605981850006102c31485850c46162c485828f0d3a23643a0871d0b5b003c00181151d4e36c46b489c91bc504562c2858702290a3e2c285872afe01ecad280c50d7a1b0c6a583431bed061631486310d8e188c9e183d3051e58fc0c283bd8d3a1d0438e85850b0e493c0078115999e3312059c6290b0a188c2c3869f077a015e2fd805711c902c622881a9034a064c05986c70b0a162ca8a832b124a02c4a938e2b1afd02c636385850b16545419589250006161c13780b1022a269cb418b1511ee37bc4948ac1077616b2059c1a9034a064c49286c70b0a162c05995271afe0cb47158a0f132a0c9a059c6310c4602c4059828d11fa04548d782492a5655ec6fb4d7f9be237540d78d7e8c5f3c04001840b139e18ba6e3c6290b0a188c2c3869f077a17ec6e34e518006102c4e78c629c6337c46bf81b71ce5386e001840b0b0a161c6f28e5d1cee180e3018c469bdf386c6f880591bdd33162c28587198938560018ea300023592317c0031d5635ac70a8000802718bc318801324c2028a1dec6290b0a188c2c3869f0bf60ef4b2281289c1b0c4c4b84b158006161457a8ad9082e2c526afc6c7064e59fc001840b1c6236947068d5f1bca39f47284e5d800638342c98e769c97392c11e82311c31392e730822f1c4d37de6fb8d81035e375a6f0cde11c09371e4ca88e58c62188c1478003081616146e3411d9bfe36746e48e4311ca04726f5cdfd1b47390c000431181ba1144001840b10020fa46d18e5d2c9a133400240578006102c35e86c50d86161435b82490622015a6f0ce4b07ce39e26d7cdaf1bc12656001840b0c46162c12491f281bb01646fe80dd1bd506163188623245606124b8c0030b0a24cc4b88417132936be0018ead2cb236ba7e1c6310d8e0ec49228e2b1c5f37c46ea81ad1b7138ae50295552ab1385670a822b1c55386e6f881571ce1382e70a88cf1c5537be70688cf1c35369e001840b1d06369c3a5411f8ede000c205958b0576047a196c6c7065618c42c28623051a2814aac8e8d065a0f9c72149dd9c5e27741198e0a8d3737bc34d8dfe9f8316142c5963f07a6283a228c00308a2114c7514dad9b5a59f2721c0030816390a7dfccbf18da33442e78cb29f77092c1924def82b2055c6f74dc39b863802717c9dd1c5d36de02380451b6d3ee614196069b8f371c94c81c299c301b40358ce0988b311454f4f778cda3dda78fd5f71eed3b3637592309aeb5704ad195ac86b708fc1ad467d8cfa50f258fcecd163d0ea638783a91ae9027604e86369cb3396478f8f4b03723ff278fc1af035a3c7a7dac2d32f913ecea0184a89f573fc40d98f3c9f1f42fc81481ad20e93dde35095b30d3d3d7e37883609e3b1b4caf886fe9da33c745f744e784621062153d6b524e2139a113c667054d087e113821e86c7189c999422786c6089a305d3dd0c16089a4bec5090d721b2448a414d92fa053272ac48f25f11ae635986b90a1137e615b8d0e96233ddc7c78af295cb2b9472a8b109b573d7c5844b7f806a) (ReplayFast.packedGroup 6 0x42b246cc54311b2185461148d98a8637644d28171278629041e387248c5318a42a188d891cb1d4445887f891b3236466b89df2e9d236632c8be70c7e19649ed82b7115e211c0ec867a8c53199c93793da8b0f1864314854311b22d346138c59109a12dc2c388ab294e4a1c0b8895e91b32394a0686df134a2d62314c6190a86186446c862916b251dcba748d991b211dc66d970f19ae2dacbd88373115a22ac25587b7250e05c49aa94a70d5e0e2446481ad21792366056926f109a2d6230cc8f711fa186417788f7120a14dc2bd849b11b20c7c0b893c3058e2a6c0d890ac920b23dc4828d450e02329a483c3911a652416a1388f68c3323dc30c88fd98c2316c0b18899254e44ea30cc8fd0c321504653461991fa23dc324853708ee0c7c9cf8171036222844f390e70ffa185c30c8fc491fb23dca138ba111fa24061aa8d4691fb23dca138d4524da20dc42383cf294e063c2ce81e9177e34cc3298aa1300a329a47bccdf185233644a18c6e91eb15046374629a4da02b43a888b10c5123a604782e90d8624542598f388b0f12dc32c89a5169a161c56c48e5984e308cae18b3e91b3170c65345dd8dca1772460cf1b179510ee15b843a87f312dc02d9284872f0adc1fc433d974a309419e8b3e817311dc20b85df072202e429b839690ab096ca6186ad129120061698ede8fdb0eec51247e1856e3462188c3110a7a33fa3ccd3a5141111161aa9593011e33521d4c54b0889000e00183a88cfb000c33e409d800602723bdc0032f291da60018ec2812b000c04a474580063a4a39ec0032da11b3e00187988d97000c51a438b80060e2a142c00305091b1e00188e8813f000c04f46c580061d12361c0030fc10c8600183208d7b000cb5f46b7800658ba34ec0032b891a6e00194d48d2b000c36746778006478218ec0030639030600180c0820f000c083463780064862318c0030c6d18be00186ca8c531964bd891f51739188e32586491499184e41381f68c2315043ea460b885635ca301c53f268a47a453345fd8a7e3c222eec57f292e52622decf2117b116e665d8cbd1dd232e22d7c00f16c516b6a7f80051a21168663a8b5318c624f45dc4595825e13b42178bcf1a7605ac668458b885e296a21ac3f7086916268fc8bd68b0f1b7c16985859dbe47d22bcc42f25b514b6313862d0d31148e001870d0e523662287cd3b085e33fa282cb8112722faa278d7992af64f1a268c59502511326a65853088a34bb422844a58d5e015a188c3111a3906160018651243223040c2802d004a11f2233c0030e1a2eb2231c6d506fa177437e44558b421ad2228cd030a7a3482222c54918e1107635f8d7887df30d45a68c1718a63dc456c43bd93522ea21d3c9a917750d964d48bea8637058c44f883f1142211c31e93930992345c466838d008e08b4252831a866f1b5c1b9812f10aa0cea15dcef905750cc60b1889f107e1c1432b85d90662132215dc6d505750cb66a38c5d0a8611dca598530863705647d643138a86376210fc21f28910c466018cff28822e72164c00f19ad0aee32b97b2854f0a9c85981b7036a3caa153d04521c506762bf85d903390a960078cb4851f3b640d881b51fe1037674f80dd1b1e3b5213fc00f167d087e61a849d18f50836106821f1b2a415210fc1b1036e3cfa106ce372199082e6a38fb719bd077e7ba8afe834b48e410f4185a472182a09fc53714dd04861db8f66823f01e470e411d85a60cda08ac34f0ced038634a891881bb06c475a40b3814a3b2a058c3b71cdd02be13f81de815b49bc95884770d4e5d6429640a9865e038204bc4d7198d021e04783a6810b016cb5340638dca16e202dc6130c21016629c841c80af1b842de4039829e0b22009c44d0ed1003629c8a88800b151c51040038006014402686bd0d8a00142878b971c1900160018ce100a2013403685850aae154c2aa84d1041600144b885790fda02a44e2400584163384028804d0b0a161c4cc89bf13a20c6c2bc400380260034002803901e20fbc314856d0d7a155439a85670ade000c25697c30a46591402b4003800616142c3858b1c0a3acc73c8eb900b2114c0ab91951a4e597447b83c5078e382a009c1a7001b00142b6800d0ace155429186290d7a1cd44928013015d003601c80050ada0fbc314800d0ace1554291877b095a03c435e87350ade065402d96451b9e36ba02dc6290d7a1cd4057824d007a0c4c728854b1b8500e600280390ada15bc0d38de080af373c75b4039800a15b42b789d9001b159c2b680b2800b003431480050ad2000c2c286230b0e00e46cf86991d723aac6b580a90902180a01cc00d0c5200142b4856b0c4656c46f0897f0b0e161402b400d834a00142b486290c4606a400685850b165454363832b1b3e1a6473382a6801b00142b481a90ad63782002c6290c4600142b885590342066c0cf81cd039e249400680b30d32093c31486bd0e6a02bc36288f50a0a004e1ef8da6801b18c431182911b8d00160068005031e069c0588451000600e402d869b010e09bc7808e4b002637f46a98de701ae12046c34013816200140d3818f001a016c0438451010a004c2ab8062810f1b1c23383251f8502162c5858904de59fc6dd8121048e00bc48280850006102cb2f83e50ce2396cb2692891ab9018e6ea81b11ce5016eb2e8165049a)))) (q (q (ReplayFast.packedGroup 6 0x1924a408be919060eec19bc5e509b22262039c71d00e6155c422800f04fd0cc61e98d8c80e7520437583a7077a12741b2939f1a2e228442386f51bf219bca04853700e509fe4d48bca842b084c056871d042a32ec0078b59197630f427a8ce511b204a210ac213015a1c7413f85af001e058c44f883f197a16e4b85959300e232dc2e98aed011e085213fc213015a13d413f8163113e20fc1988163113e20fc4a18b55190a07dc638433198562d0c0fb8c3e85933bf45dd427f983a32f45b18ca90662058c65c88a10dce19bca04853700e6319210fcb5518e2320425a9776842702b438e821304fe087c1648cd7096e52045ff83c1193d087e13f83370e3a003c13f8337096e520410f833597660f0460b421f84fe520419b863f066a087c2a788750af64e5430f8a0906864d6c684894b0a820ed42ec89211789087e18d926d106e201c10f926d106a20fc411881912821b5c28a811109d6229cbbc93c1248e470c0a7800903960df43ba43378dd61c346138477066e0dbc2ab884519b62f54970817715ea14cc259874486df52045ea8c6d02ee27e219bcc270c7e20dc41d92d706de155c422833686df20ec96b8837184e18fca40833797aa31b432d885484ff1c7413f8c5919ae2d6419b8cfd059213d219bc53d24da20d44119425025109fe13f871d066e003c27a433784fe0cdc5a68c5d186a184ca12433784fe0cdc3808b5c866f0c6c9368837106a201c4118335284a087a19ac70119450c6e29e854118f5087e10f8c7a84ff309c5b58cdb04fe32cc2a784f50ada309c5b583730db218fc32e82b72f1e334418d85d32bf90c6e09688e118da07642a080bf1f3509fe1b984bd0a7a4d5441a87b7104620fc1c68cd10dce19bc19b4213815a1c741b785570426211413f800f123109fe38e800f11fa18f468a8943176d084e056836f08be1c7413f812916b2003c36c86e9184619249cf8d1506e6227c4528bd10f6e20fc3ed84c92b264724578845b078a0b4c99a91e729d6350410981cb088d09fe056836f0e3a003c31e80ad06de1c7418d8c2504fe34541b98ba502c630444508a41108e59c4b888acd0ca6307a18dc63d015a0dbc22f84d70aae128c68a891317a60c6c19a8bce894702b41b7855708be1ba426b856d0b62058c26488a1113e2264452838916224934423883f254e1f6c1c684a30cba0adcb3885c107e22bbc2e981b71459128e23b916f22e642e49aa8531094606b426081712af2362c30b8fd48b6313245798b112ce1117e2ab871d08be2114339871d001e23f43bf894b0a7a16c447b48459cbe06546fa445f8e3a117c339c00f0ce5117e38e800f08bd145e1e7880888bf1c7422f8c2504fe306c25e853d0662058c610889f0dce19bc3db8823066d117e22f8163113e226441f92a70b922d8447b83732b265c2c0388c110ba632ac575850314bd117ebdc8cb086df02b41b788450a9e1ba443a94090af63ac49ca845f2902246425b861f14120d0c485935b063e150428b491998462f44474c6491a2921161b7944d108a5204474890b063e509c0bb853d17bd242e5d783c1182524161dd83c5158923a65e883c118d12116a268b59025219cc4228c3103ee14f43d28888908b04a40b588e9108a2f7a46ccbf303ed211632484770db21c2493d940911d233d4422881f1e8633bc539865315f919ce65797b918450dbe1b7948111b2153c43a857b093624143398918920b18f448593950936187c504834326b6252c2a08d1718d5236646c8905123320c40b148d98c7a2364485cd151749241618f942702ee14f42a08bb891fb26a45d2436f89ea0dba46cc77f0a6e14f4a0488f68eff11dc31e877f11b10dbe1b788fd02c6227c44c883f254e160c60a8c0b03ee2cf247ed4270a6e14f42a0940918ea53c463c436f8c7a0dbc60d84bd0a7a5864604436faf720dba47bc96b19620c6c656436f98c61274c08836f289123a62e493b9284913d62a786e9281215ec758845fa592117c27a92e52a45239629b94268b4314f42a085a091b34e645e447f98a7a15046314619896e1c245e78619165e517c55e46198b9e27a455c82d3165908061e794a70d86063c0bf890d04021672056c0ad0c3234646208d211a3a167c45788473022321a30cc619015a1fe461e939f113246dc41ed42b19051fe630c80ad0e93058c44c91b70ff2152c0b18899236e167c6424619815a310c68d89431911161e2a1970102ee11dc35384aa815b1d0405644c9879e23a205cc6d929d102b62c380b9015a186423b84c9096e0e44b808bfe8723150c472926c8627174c1c840ad815a0c4c25b85432e0226945d743138626308a314c4770a8627c230ccbb32e6a309a264cbd502ee150c264432d97aa2dac0bb92e286272e940bb8312815b19242a180ad29a604a205cc5870c5218646a28cdf18c2301c25b81772542279440b883515422ca440c83d305ce0cb405c8d8d1a65186630c8c5b107a2ed230cc6190c9211dc3a494270a6e15ec24d86728c3330a43248618912705dc16a83bf0e2600ec44c861d112518a62c3862918c22d3c5da82db02ee4fa2314c5870a36161c32483dd0c3218a4a134749980205dc1dd803a8c530c7c0d890d08c3334545eb45878c32161c177862911b2309c62c84b70a86196415b94c7115e22ac926928712be05c43a493c3058e) (q (ReplayFast.packedGroup 6 0x57dc082811c822f00ac014873f10c6045c3fc8b112571045e39f88630a6e15540388117023b2cfc4c58b60822f14dc0388b1107121c1416983c5022e306c61084bd0bb9045e29b81170e0a11dc324961f195a07dc40f8a5e822f04ac6128421174901c65759399159900ae014873f10c600aca04857b052a1b4408b80710a7a15045a9411787124e5408b811d02e614f42a08c0a82e7192438d889f02e60ac429e8adc82e71edc169836911aa53ac0df8d7a823b24fc1004117822e509c1004117878a14f42a08adc80571cfc43185370aaa00ac08b807180e224fc59e8b4116964ef45a34071a84e01c208bc6e725be57dc16b4071878a2a92015c5550a6e19b439f8863005601c437395f7030a354408b893f056228fc5658ae51f6a303a08bd427078a0f1c50340718a6e2394100402b87b219b439f886325be278c368802b11b624fc16d89cc805712dc4948a0526aa19441d08835022e1a62014c863005232a45768b6328f20f149a3871480533c641c487050e7e218c0b98071281215ec14a84ad0d661b043689395213a049c35f814102864f0c03e802b005208541968423040e1c4c3f9889f0f6e20fc08e8b6f2e9a2e0208ec11d04320cea038c73f10c605cc78c83890a6e15540fb8215065a1c4c4508071143e4934a738b5480e33c640388371148907de336870d0ca258e4132863707a21a64060888526d64da40a18e590326119c22a829280e33c64196871b1142227c926883f00e22c240fb8af880e3208c3db870505a6087ca3c807119cd087e10f85ad29ce29b2196c3c5078e282a0b9c9c70b7a36ac1e284b502e62e0459886d723a505ce1e294790fda1ed45d4874d0e3504aeb0f868902ee2f2208bc5d30c310416196810518362b340958c1e820b0cb4082939915d50416324832d08ee1c1416983d9078a1a24b0f871318c625bc65588a1113e0da40b980bf0cd2041440387b11a82528424b80bb14be558408b844b07a207c4763875c865b32a45768cb716c60f14a3c934726990b5e16b8b3d154a2d141e28e3c85af19b449f83d9078a0f1c16b818514050b5e5558aa70b162aba100c20104262b2c567858b15a5084e16983c511b5080637286e3185d04765828ce31a0a1b9425a80bda8f2238c3da4085a6be02f40428d2119be31845d08477023a351c28d83cf15aa529c5508171031e19348ac859d106a07a44119755284a34cc68182010dda207c69f411d817a0214080ccdf12022e82042c0bd020232fc6138b6b08ee1b7c1968543010a529c0b884aa810b02f40808cbf0a862dac36f8af505a6336ca5d8085115e22b42599553100e1edc08e8cb2820302f40808b83169a150c9368751116252ec5ce4101817a084c16b8543096e0404a5381712fee14ba16bc543096e1b7ca07884d10022b62109c0bd00e6224468e8213011e2b541e794a71506063c2ce81e905ae50ac64342d7af0a33a462088af115a4c6441f94f92b26342c2e9864f0b4e321ca868d12842702f468e83890426155c51583732871084e1b983e122c904ae2be8062823b02e408e812719a20db43058c6c820312dc36f940f10722eca05ec21306ca02f44c48d3919ba30a44c68b6d06e6192438888a1113e226445287fd0f621edc41f92a70fb64724ac9930b02021724152812b15ee2b542648a6b0dda0f1c66983ed08c6072c531412b86e60f141698309017204acabc4101842602f466e8b6d18521924388889f107e22843fe836523924c2c44c92a71a724d7c2e482d715aa0f3ca538a6b02e2063c1e3895502023f7216bccdd16da20fc8e487b106e60e2457b8e63078a0b4c18482d702031304abc40bd84260d94039800f06fa040456a8db3017a23a459d41018202192462f8355169d0df6311810106fa2d3c5148477078e279401d886916750df6311871111324a9c89d862302020c7c0b894a706f904061c4974302020d545a7831f2eea509a080cb27078a0ac465240bd87a6023c25b8db308ee192408080bd0e220c7c450889f02e21ff440c883f06723bc4ac941019b6619243288c0505b60eec38d91d32f96228436886e304a604048ad85eb1a610df63118db309b631141e3871b13da228444f88990a6e1ff441f91eb0af64ce424d8c050fea232c205844517f10d961098c4319822e1468f8ed11e920d54a5383cf031e05f4404859d278e5e640f48c551a1a194c54293a5078e217a109c37d0426104cb8784410a8647440b8836488832da4612854310cd104e1be9547179a18a45a5436586ca104c59f8a9714350d96b7e8365159a30241e2888088271b4c33384412a9229021bec21306fa1b4c2098447183a11045b1444787c21bdc8e7848305a2063c1c48f192a9e45842658fd0882708543888899236e2f6a1dec3c515a10df661f8b81273e1b7c44c91b724d61994642421384260ef419e837d0c92150ca6943bdaa8e12dcb808bcd166d0df65b4893917a5084e10985050da60df433282c8874f3d4c5e7438d878e28ca1bed26b128e22ac59a8ba886df19243218c3886cb4a2c2208b50842b192c3248a4484272d8c49c8bca8203040469e40adadfa2902039c0ad042601cc68c8cbf1882605410a948117da321c05f87e108261d4c43b86f4842b32fc27a8b832fce33a468e851506e6411cb09917480e7084c056871d042a01cc65d800f187a) (ReplayFast.packedGroup 6 0x45fc0078c1a85e330cc567837712660bc418883890dd6278c618810f00e50c468ab83c518690bc656782f107860edc5218ba70312473a178cc33159e0ddc8ab83892cae54b40b496c90dd623e44f1917d025a30c42ec8c2e813b504c04e42ab8a8211e433480bf29ae096c0bb8e530f021f143e391df01b24934403878309820aac6b99449038a08b42258149118d0b5e45287db11421e6c13d89c107d50b262bf86e11db6222a153c5d90b9d067636a819c854312f429e87b8850b4e344b942018d0218c20c8c3771e3904560bb82a0804f138c270916a8007000c0c89481004e01cc2a9810f022a0802013c00303225204375866d052a278c2ff8555004e14dc153828505ae2ec49cc8be0854f0a9c16482d79a2a4c1c1dd81770c1e183435791de85933c1416488350ea2206441f88a30e2a5054388939f175618e44948ba52fa62e9a164d1c110d5009e33686eb0e1a031493080c700f601e478f8027004610f47bb86b5098e4f541a6862e854f0a9c1dd85e51a0e227c44c882305ae0b2428a84eb1d22439a164c70518560b2463842d78e0a319460e82c984b61924bce42a797762f645e580bf0a2a3e8a142cbeb187e32141dd821f8c920cda100cdc1040106460c880730aa637040558201a1d60604b569747210e55ec0d78fa6832315440c841f38c9208541b7865315a106460c8857b272a02ac0018e1703e60804b6d8a09024e43ac4e983e52315080600181910af64e5470b81f305de080450494ed05521f3c68442018e1e0ec432386270c5a5adc04a81aa83e71c3c9ca80ab07a20654323820d07460d0c9ad87cf0d6e4dac09e41918006154c2b381911b8203140f982ef04025ab45044201a78608020f9cdbf1b820f4416280ab03e506466e08553015603141ef81912d5a3552100c6472d6e5d1c63e81aa83ef37040c041f38d425bd49ad419187be0374106957b2e8d000e00185531b82510c0c04185863e33720c0c79913cd04762378f76822b04546728bdf18ee51341e041158a7a151c64141058c92190c62340bd832a191a05cc42f001902ae21883a90a8610c2042c3c51b95015e6608cb9183a2bb432f86db0c921a8a015c073010a218c39f80050056000c0028073010a1cfc43180ab0936155425682952546110c36086d100ae32fc6598c6d19a214e4955405780ae02e41e7971d022a02f4153851518f6170c61a40b985e20c6c05c8515020a064408bc16b16b902e625b8c5d173a328c93693b90b29015e6748c870a8e015a055c003000a01cc042873f10c615ec29b80ab197e2dac6598c6d19a204bc37295530af25eba055c5370172015c1ec83cf05d25c7408a8c51017a552c08b8b7918f633e405f80aa822f14dc28a810516ba326409782192019041628a9345001a20d42178823284a2e4a05ecca30a1e296a02bcb8319d25f9c6438d132aa61984217821900ad02e605e82f1013e463c188409f970634740b58bec8007001403980850e7e218c001802ba812155496f802b05d20f62015c08f25be48341ec86e7011e17ac33681850239004e04797048007001403980850e7e218c0018555095a0a5495184430d821b44015809f0ff2060405c8cb112d6306c6568373273e46ac87591a313a6227c0e58013107e118a05cc7f9030202e4082409f997232a45fe8c64805700ac05c85a1022e027ca138ef3174d045e2d0939b284e2ec41d08b4a805700ac05cc3cf2e3a05cc504409fa84e30ca015c5bd059200ac28a919f085e0e9a001c00500e6021439f88630af614dc04f80b9022e0f3c174971d017a05cc39886c326d2000c328864f0239045e08b8181967e4e645b04117820a32c42108bc8820b522c69540b9997a32a45b18c6506e6100c5e583cf05d25c7404b80bc813f0214039873f0af600143368863020a0f64039808510c61cfc002857b017219b438689e30d82027c3288e6b07a61b140b9859b031e39a4142832a813f14dc360809f0c72193c0c083b5022e0eecaa84181927e20c43894117822e05ce30b9613064d045e08b86a102e6366c7c785152a4905ce0c78181141e0caa08bd261022e06042cd409f8d3e1b143e797630282166c0ca818f013e227205cc66d017204161e782e92e3a02f439881150d864da4082812b8ca218da082c0bd0e621b0c082811d85d20f3c19184c7005a045c3508363141e3dbc0c7859c822f1f3c8ce97630649041639886c326d2193c001c0031ac502f61e78483295652b40c78363288e202205cc5bd00560f648c7402b97021fb45f540298c9e17e434c400580e6021439f886300520014a0485552bee00ac65f8b6b19662bd466487090dca554c05e402babee4b7ca0485370dce19b401583d9030a041405c8b0114ee30d40388cf2817302e45a693e3171902e60979425104220a494387bb24da02e456c410598ba2c9454e8d2f00e30f0c157825503e500ae5c18c411a3a33a468586e5251d001639f8863071201c42aa802b000a2c443fc9176800b0c6c00240718e7e218c2bd853700561c240388b6b19662bd466886e5097a0b4ca3c857f292d01c60158005800a2de45ae858b1725001625b870907de49b441a882300e22b9c5808005163901c63db945f28f233e2015cb83197e33a45858c871a2651e4bb88004805301cc042873f10c600a401581170ff2502496f80710aaa))) (q (ReplayFast.packedGroup 6 0x3db40268f3100d2019c035806d01663c5c07f8dd301b201740858f63016b124c13780b48217006c59040ff85ee013479880b31e2e00243b987e70ece1dbc01a8149076a00f47c080511f32013c7b6806900ce0084035806d00a6139c7d480ff1ec60c3409887572b023e441fb814b0b1a404c171841b02163e7c05a84811d89052e0278f6d045a017400f806b041254541378ec5244a0e1a098c0511f320084224833281ff0bdc0268f3101663c5c00487730f1a00d40a480511f32013c7b6806900d6014c11581d30b0207e42e292bb1d8a16347cf84491dda3e42059c2f7009a3cc40a4803d1f0201447cc804f1eda008403683171ec603fc0598ec504f2052c46740b3809a071c05940ff838e01346e980b38316358a01ec04f009a3cc41ca830f033202cc01e8f168167065c762803300a23e64010806d02623d6c05980ff029711242118f9081ff0c3c027804d1eda3cc40a5822301fe0f947a3818d1f1504c6762830f009e01341ca8f6d045e3cc40a5805303063d1c0dd80ff1f4e04c43bc85630abe3e7c7d184572b71065e0cb81a3067e3d6a0ccc01f00d60bdc0cc8f63040e0d2c14482831f160f8c02e434b80d60bdc00f81991ec6081c187804f009a0e547b6822f1e62052c0288f9900a63b14019834b1e2e2ccc180877d1f160a0402e80d512da10642248fa9226e3e421a5c2f700390cfe1f28f8a8333013418182ff1e2e3e2c0cc818d1ac50cceac08f90861f013479880511f32138c7d184d7172d092e00e8f16829f0b3402e403d97ea2cca003c46d04521134003822d04563e0402e8f6301e200f479884e3029e133489e8f90829f11b4078803d1e6203dcabc4007889a3d6c0a780b30066014c11787570f12001c2668f91227a3d8c18196930b1a579a003c05301663d6c0a780330eae1f8c3b192bb0ee644343ae8b1b1ec6001c17b824b014e09bc416820f1f2216341714223845e0ccc463410b899a036e2b38fa281330c140044091a0da342202ec09920360174856856f0ab215ac0c4819f033606848a6915322a241ac77a8fcd227e38cc0448153228a036c3b987770ece20bcb2996dd112a451cb3b96e122925b64048937f2265036e5f888b5060a44bcb3b90fc81870d0c68440998132030c83585591a51030eb188f790ab206fc8a9409980ba42b2048c481227a451a02ec05d038e360c9db8d7c80bb01748a981b120d64514085805f0695017619f809109f6140402e906b009a071c726855500e600ac3508195026e1d14b648d0880bb0cfc04884ff2292140427d84d707de39348a2805f225e026402e8fcd0c2e1d14922405d835e3de48a8830f00ba4e548a64099a25e08a458f823d11d60774111835322aa16fcb19405d81b600d422680490b8a01743b9837717e10246048914d272a0fbc09e815f013102468a2833f22a2115c06d83ef027a057c89796b71f9a00d403b807d02860c3c1a99111163e011c3ad92bb0eca1dcc04880999ef206bc1f640919f9a0c3c06180250122026477a906b2ca659d45f8826f21fa0bdc10343ef82160fba19fc33f2d665a7c1f7d06b004606bc0638f78867f0cfc8a981b107db41ac1a5c1c716b50cfe8a2953120da13cc83581b122a50c3e726815702aa05240a79151225e406c7e6861702065adc1a5833f061e13bc31743879aee0e1c6bb8964804f009c81143cb87963cb21edc0d301963d5a0acc15914fd0bd617a817d27850f0e3ca8ab4875f01b487943a98dca084a1d3c58919810e966908b2919be205c60343a399822bdc1e2868887432bb40738b628737241c66f40e981d23ee21cacf6d06663cc21bfc12f1e610df64318c8286db1a7492d428582ee150423c87fa84830904142436587b60dfc1f6434d8a925d34a8c94ba869301349ae433b8d3a050a19bc497100e330a191c1a706510c6e8f5817707361ee202dc05b0b090bc66c483ae80eb30d403a82f118650c469b486c285e305d461b831118621cfc4398b410cda24cc1b982f106e2290c328863706360c8c04782e92dfa023419b979928ca004ca1881fd0302240c2334337811e2d044998325271a07f488d8903043248346174323863605d461b831118621cfc4398b4106e62b3c1c484e886370c446188175186e1cfc4398b4106e60dc41e88a4285e305d461b831118621cfc4398b4106e60bc48b283cf07110c46605863d1856184460d42e18da657a20bacc2b0a86199cbfe8c1a81cf0f1438a86df113e226445287b7236e1f6ca75884d036a479a046c143021a05ca03acba7186a01d461686430776096c389889923d646f46154075986a0c445d38c33063601d41d28ace80eb30d42c68ba70776096c17b80e714862194325808d0e2e228444c88a5072a01d43cd91eb0fb61d9413d8ea907d61e2c11a82e103f1039e5d38c350776140c2e98175185e17c4618865d01cd05d62818b6708d2174c1738c35174e0eec499866301ce30c48328175070a390218dcc35174e0c4461982ad056e23b4618831b0ba617c461786d506460d9c1bb8319159d0c8e1dd89330dfa22243e0847f1d522b3c168817486370eec3858503159e0b541bb96ab2d8a29243e1860903d256f425c86b318365b84aff83490daa30ba188cba716820eec12d925f25ae22942f242f185e20c4418d8ba70906290c1e38c3486370eec61a43118e3a) (q (ReplayFast.packedGroup 6 0x65c02b8cc0832f32ec4d48bcb07ae32ec15b8c65017e065c1329413058e3dca0cbc2ef07ae1bac15b835f07662ce48da88a10422065a1c3c6d716c60dcc6088a6106e618f432e82b72e2e3b9cafe8cb70fb22bb21bcc63d2fba10bc427885105761d344378b3907c623321b6c2d5076e405c2f9435f876a0eecb248bca86230f1465e86d3183a1924baf40579952226c455874d00ae0f14389814f8c92307202bcca911362bb41738057076a0f1c1dd8a611796194c65e8cb72df61f7c65d8cb90ca219ac3778311029d015e654889b11561d341b68cb700ae32f443282e114c22b5c65d40578e9632e438e8057252222ac3a6886514c2194c5e583bb06bd0db69a68899236e50ac632435f983a19249a9434b858e01721a4ce5721560354770433f8ae215a40394007856e0172002c00700090cde00384c88053001c0144073800e01ca015c0070055000e00380028667001c1af4323800e25f2070c00701c10c760038e408637001c6a1430f800e243a186c00711b90b8e00388f2859f001c2b24289800e1042125c007123d06ce0038760810f001c0434175800e246a0a7c0070f21039600389148107001c486406d800e0c72035c007121101a60038902805f001c0174067800e020a027c18f0a2d012e0da8f4e804311f435b40078042001c027856f009501368d5879f2345012e025804d0c8d014616a86d308650086010804f8aaa001a010c189000e012c026801b8ada2822003c067000e053c0d98958800f019c003804b00a214dc547801b10c603944b4401b80a2012c547894d12ba01a4010806d12a214a428a857b1256108c8d2819f1529001e003824b12c5001e0ba8007049625a2003c86300ce01ac036893b1eee1c34382804b000e0144027801b0042013423e828912a201d44c8899708ea19249cf88a111325cdc95382530a6219f40dc8e648513012c0038289017e24aa144c04b000e4e6405f895282eb092c0ba4283a2e2122c8b6424b80ce06ce02580bf000d05d64ae94bb11561d344b1939f1255019e2ab81750e3a24ec033800f12ed019e025805102ea092c034806700d61cfc0368c8b05c60a0c14482cf1f2a06cc2b883c8850701a4033806b02ea1cfc0368c8b04960b8c0df81750496151c025805102ea092c034806700d61cfc0368c8b050612247cb82e3061a0d242bb81b5027d0c364cc85d913390a0e028804f00960a0c7b485b71f250b8e028804f0096013470882e30922122479442e380a2012c026903b091e3c9a125c71d001e25320bac30d06360b8c12581750ad20d220bac9a3251605d2125c30d05c60144025804d0a720f2c187824a86370b8c028804b009a280429f83cb130e12dc18d830f13410c6e0258051009a14fc1e58479069215dc4f983c917f606b4419430f8a7e11e4028804b009a49dc25e88ab250e14d434381b90aee0de2186c9b305c626e407292a511561d349cf893485c7258c4a9896912ba1b4c4a680e528190b3e027804b0b6e3dac24591228513014402591a11f4a122c8d3428380a2012c8cd84911f39092e007898e846319ac9ea414f8ce2019c03582b7029d00f61a19613278e00f41ee422d927e32d2115c54b09a9088e868907f036246420fccfcf1b1606d40d6907083a70b1c54d805c825b17c409641a386e60da4286419987d64a7c38d4197a49a0a8a08fc11f05990636b6188410d9900162b4800482970c8c19241498a96199405f8336828f20143f74131900a2ca2085d46d0b9103fe0b8875481ef47f418d889929b1036e1dd831b11322ce205ad0bd20e606c48bb40b3847208f433c4099a1a237ec83f405b896e1b7c169805a80c340ac0d690c4807b1ba434e401f86da13e4a21401d8c92388a003c01d000e3e2c02681951ac5007600381a11f15001e0038f5b033e001c7ad819b1d8a00f47c080511f32013c7b6804d1e6201a400f8f1700c23d8c00e8099226e3ea42db91dd2bba23bc1e289d68133008403684251e2e013479882f700121dcc408804f1eda01847b1803d1f020c340a380071eb60ed40288f9900d6014c2c690130b463ea411885b7089e25b42f4805d0ce2603a00ec04d1e62013c7b68ec500c23d8c0038f5b00a23e64033801f00d63e4422483f7003a0bdc047800901321dcc13782770fce082402e858d08360b3c24089832f26264c7cf401d809a3cc40278f6d00c23d8c00e9356813301447cc8f910892013479881471d8a00f4004876d0ee61ddc3f587670fce20bc1c385751f46138c2668d750a3e10d4af982e280c309e4249401d9f220134798814701ee001c7ad80511f32163400e84cd0ad63e8a00ecac30235001e0288f99009e3db400f806b038e02cc04c8f63040e4d5c137858d016a3b146e9801d1e2e0ebc7c883f701fe08c40308fa909023e7c00380da81ff01447cc8f91089209bc0268f310292014c8fb95b70902133406d8f9e816b02cc04c8f6300d6007c103828307ce017204cc0b3009a3cc40a480511f32013c7b6806900d600dc11580b51f2203fc00e8f1709260264137877312ea17147cf40ff809e3db4059804d1e623b1413c8493049502d60278f6d045600dc0268f31029201447cc8053089202d47628dd304f21d5c24987631e2e59ac0c78f46816b02d478b80b3003902d60278f6d009a3cc4034806700d601b405a40b3809e) (ReplayFast.packedGroup 6 0xd044ad4197961e14320c8d4b50a6211dc035400b801620aa0a7c08301cd01a6177869b06c20774034412d88fa18c2089c3830406256a073c6f10e8902ce33880ad856e0d2a035cc2700a3018c0288acd078a01ac61482e118490146031806b185202b415b863d0cb224b402b93db0a8622bc45688b3249a201c42388230fb649fc2e080e718361b7425e811300a251546b980bf09420964b4e82a280a3018c0358c29056e015c2a1865927b622b441188b30fb6039c60d86dd097a044c45788470b8218f493f8459125a24c402881cb094e179c612405180c601ac6148051174a0f3c15b80570a8619649ed88ad104622cc3ed80e718361b7425e8113115e211c2e0863d24fe116424d82e90ce224b449883f1257e0d9c0598a410a2e0c9425396fd0306062c101891d2cbe35c2089c1c925d60fc2073c06b185201445d280ad167e0f3c031865900ae4f6c45592870a860ba404786f10cee03942598171029d02b60358c2900a22e9403196a311561d3436f82e90c7a0f3c61287bf10ca02b2035c063184a309c0738b3f0cba01aa073c113159a039c1b38c2700c60b9c0cb89a918222e94a728a40822730946138d5b00c5039e0968c250226309c03180e718361c34338808f03221cac394872d032e2cfc19d8373025e100c8128c11174a137452082bb00de08146104197984e018c1eb88fc8323023c0738063021e1c343388191167e1bac76686cf00e506466128c2701ce306c0318373080630445a48ba4825b309c0738c1b184a1b5c031810f0ce206443e88acd025a2cfc1b991608323044c61380630e561cb40c88b3f2c5223f20c8cc2501ce306c031810f06e645cc2a38c08825b0b9c04786eb0e1a3b34b5b86cf0e7a3b041948ebf00ee2a1a089cc2500c6044c60480570cb604b459f806b184d04b60738c1b097a0f5c0cb4113984a039c60d806325be30846048379184d039e6138c2500c623f40318c090cb6153c15b806b167e58a472f866f076a3b74610406b80c60adc31e83730db23b9cb8b8c112bfa01ac56640ad983e194c5204063984602b40318ba510c6306c604885700ad018e0568c230e7e018c610866310e62cfc10c80e714824c7c3d0874d10ca309a073c0631842308c056873f10e62cfc10c8863183619b409580e7159a023c1e684832dfa314435f80570c8214f4034812f08ce403a073c0ad1846218c60d806318420b4c1b4875f181102b60318c210cc624b44988c290db6309c028926b174a22b445588b30f6e20fc943874d0fb602b4566891723b60f1459f8a4125260bbc3068c250322601c73f836508c6072c2ed81e52786152407340ad80c630a46138051174a308433186db24d60ba40568a410ca60f3460f87df184902b60318c291842198c36d9549184d01ae2e98a410a06307a031cc2300d602b46148c250da6018c5669655115a20fcc0385d3184a1b4c4018c08815b218c031cacd184a02b461481130ca2018c60f85f1184e4c0cb7085ab06ee0f1439f81ff025a17c432892df2f4a0694aa0828122bd018e10e8acd167e15f460d806300ad08760568c29184a306c36b8acd0e7e21cc5d2870b05aa5aac3e18793097a015a089c0ad18522b345208113183e30940a2c3770f2d044e2f8864f025a4c0cb1a8144815b306c61380ad1482044c43240ad959a309c60d843f174a19ac0958473015a0bbc2a4889b11564a1c9e180e7ac5a015a056cacd184e039c59f40318cd612b4018406b9846309c0358ba5015a014461440ad90c602b2035c0ad184a01ac4318c2880d71bb404782e900ae1b0c259806b0da6150c7b781710e4622ac943814f98ae14d2056cc091836015c612814f015a1cfc61440ad88f214f436b96df11564a1c3a6962b02e205dc43280ad1749053e02b8c1b029e1cdc614414f897a053c439819787822e920a7c6e725be309436b866b167e053c21585d1167e23840b9c373012d053e097853d097a13b441288071ae5044e44c91b7113501466138c730c7a190c60f8c230226023c5668c27184a0edc028411387261c740a78c21022617aa0a7c057252222ac3e0874d29c2309a089c6ef0679015e0898cbb197e015c13f4113997e065c65f814f00ae31cc5e5405782e632fc10f8311011e120cb7e817f02262d8c9d98cc100ae19dc041864103fa08741a089728227087c18896fd02fe194c65b82e9011e099465f8173065e1bdc65e81132e2e32a465d86c70106194432081fd051a223c120431195da0c445b18cbf1dce0e8465d8197832e3302188c21f197e05cc9d983111981087e65f8a61043e32f212ec36306663bda10fc64b04aa05cc15783c710ca22943ed88bb16c60bbc16b83eb06ee2bb20b9c17319820f3c65f831115d905ce1da83cf197e2bb40b9819790c632a40898cbc82e732ec7738b6307ae32f40898ca910c6153c6328cbb2b5219a415b8edd1971044e0898cc102e623041d0889b05d222ac3a688650dee29820b9ccc109ae015a089c11309ae015c660819702e62f2c1dd8c65043e30720b9c6eb07ae278a089c35f0cda135c5b18373080604bc5e5837114c204ac60e825d070e2bb404782e92dfa0f340b983950a46044c2034395879a5bf4174808f0cda04ac81397292f3250c4a9c818103fa01a42334387878a51e49a3871a84bb1cfc241825c86bf32ec1c3819789ae))))) (q (q (q (ReplayFast.packedGroup 6 0x774b58917e82f3431c06984d709e613fc8c3918302ae012422681791fba00d40bd915f03960fa489f81d103ca147441583752cc107468af8fdd006a01248c390c72aee01cc2aa8671035646149d38f8b091655749138147828e44120e5d0c72ade3e2c0c981af20f105ee0e5817b20f1072e0e590c72ade5c6a0e5c179035605ee836917e81a7034c0668eff2ade3e2a0bcc15b020613ec73d813b02a3039c922414588ae0514abe9184828f457c73d822f047208f488e913f0d9646320a2c44d08a6460c1fe918082631be4731411b8ce201ca053c6590cb6329a045c42d025e151c21784a4811350ac92494e680e3195cafe401d84ae0ee4bb9401988f215040bb82df0d561a9435682dc802f0f14c0393c90e3500460a3813080170044035800b17ae01c400b82ef11ea337cac683a2802f0044035800b17ae01c400b81d116da0b4c66f864508ee26341e283691a822a44450889f113222943fe87b1254e1f6c1839205039607a40f88487090a116406b801919b219d4aec83f28033029413286512635004603881d1096e004423b808b04ca0f4400e8583082e20dc04487fd22b600643288d44803b01c40458011096e074400e82ef278605c48ac8089194d00760e88011096e105c00b80710116029c26784d307a2099432284770e1200742ef86f305f6046c98c915b29f2194417e878f1a89007665381d10022005c038808b014e24dc13789f70039046e2be88a10f5a1c6c1698ba0814f0f4413284170c8a11dc25b85d30afa1c2440d881510324c643fe915b254e227ca7c94ef0c4219448ac81e9014a05c414593c32b7e0b4436082ef0f5648e42e680a70baa1b8c5cd40a7a73e34fa045c01103a201c40058c07002e248c13789270039022620b8837106a1d4498c8819114653e426983050e35004600b80110b1e318401bd3972275004600b81d10022206444f80372b32318201bc64318c100466308643002216643f4889f2b3100466308643096e134c267857d060a0bf4389889f11aa1bcc62f400b802e074400585910022226401b95c918c100de0088899102a1fdc00b800b0b2607440f88591006e0b54038826f08ee051466f84b729de31fc13f84cf090a035c182845b13fe1d5c3b19653014e022ca434011802e002c2c981d103da164401b807104de4a9c00884770112263408d8cdf077e05143449355114205e40bd84bf03a9046e044898d03a2005c038800b002247ac2c981ed0b2200dc16a826f0afa1c240a8811b0f5612fc260852b19be11dc16a83bf028a0e7c450826103ab1ff43a38485090e1d9406b80a68237263423b92a70d4e337c0a28533114205e40bd87fd090a121c22c80d70236594a0a8c089131a074400b80710016004423b92a70b2607b42c8803705aa09bc2be8709097a337c3d5814509ca14cc45083fb02f205ec3fe8747090a121c3b280d72ca5046e3b287dd0e8e0fec24485b5086d02260e8801700164f2c008cc290b2207d2005c1d10112183c00581f51851002e08d92a70112097c130861d0c1e074416a807104de005c005898d1312337c1df81451142227c98c87b10b320c2c183840f02a200440e5c0fd01f214ca008c0112cdd002e2be8709096e105cbaa94f90e9e2efc3d581cb1096137c37987ff103a121413f80d700161482044c089096e01ac32281d111a2337a044c1d105aa15f4384811b01121eaa08dc1d11086226408d94f919be05161df871a823731841df87188113074404492a70da2005c2be870908ee191442e85b302364a8466f411b8c8a1c242be847710ba19540e892a705aa005c2e983bf0e3614cc49788a1113e05e40bd93190f6253e42cc830b060e2634669840f02a2046c2e6876d0422076c3a1408998523184321889280e301c40e88a4d028a317a038c1d100e229ac66f91db11421e6cb754071802e074403888d311ae2a8400ec4170c8a11dc1e28713003a228444f93190ffa2064a7c84870fea09fc0f8808908b2035c986407180e2074200bc1ef03aa074400b8c6083eb224c63041ef83aa07bc95987e910de18ec97341ef83aa337c31d81631142211ca878c6e83ab07440ea806b0c8a337c46283c50e26228498c970d03d20f14389889919b229ac32883a704ca0f441498193081907560ea81d118c2190c0f783c518be1c4c1bb889f1a8220fc354980683df0744630864303de133425d41ef848a317a0ead2b3117a210c9539159096e4e8c23b821b08ae035c0ea96530ed6204c0fa41d583a24acc42187e9113e476c4db41d18b1a2b6c47f88fb15ee11dc20b84b703a222f495993a30436035c421884b0a22115c953881d22b231fc13f808917e21dcc3f887672576029c114826f03de083c0ea81f5af3e12a20eac26f045219c415c8073301e43ecaf390f683a32b6c5748af703a220dcbcf41d195ee191420b847726321ff4a7c848529de08dc06b845903ea022c0e8958303a907d657b84170c8a1ff4a778477090a035c98c94f903ea23ec47f857d12920e7424684a925f22034594876304fe205440c92a7113e5d0438982792ca509fe25b841718fe054c26741f595ee49b43a888a3282a2ca20eac1d503a207d2072c6770de212cc28c80e484830f8491a405b8a86016a10fc5090d923d7a10ec5590aa600aa102d61110c9080e33882bd0695072e3d984ce834b) (q (ReplayFast.packedGroup 6 0x1260a982652f22012436083b102aa1d040c48d08809305540a9828b04ca5e4443d960b02f6035c0c0923b062a17ec3a0817900910606b7e818f02f5035e132979110f6582c145870f0ba6060418a85cb2476077404796fd0d860c8420280d6830305ec13297912c16065c0c0818f2df9065e0a982652f22582c0ae8d2682f70994bc8960b051621ec0aa880924760c542fd815302f61d040bc800082f70a2cb05887b04ca5e440aa880924760c540a98d27030205761e2874100010556132960b051607841d881892c160994bc8815312f60a2c0f083ab076241b43a081550e1e01cc92b81fd0d7a05fc04181f682ab0d14b7b94310055054e132979110f6582c9d9815302aa1b0437487290dce0ec435f815d02f625eca18417bac62060c40485fb02f6349c00083c50303065c7c6417b82f246247c481bf205905e66d0805c82bb09940aa887b02a64ecc36083b10dd21afc394815d2f3206020aec15510f6054c3948d0882ab21ec020873482a75d6ca1041478ca20a4a0a0c31d2f99046600c857a81f7339c67586d300ea02ee9cf8899010f46dcb2a40418e7e0cfa00cc5370aae154c10e85550ab201cc08c80410cda218ca6e808701f6006403584b70669006633694dd00322f8c5ea8bf727c6300a00cc019199212dc05d40198c8a006463d8c6d27c6328a07dd36500ae31046748c8717da342c334825b0f52347205dc3c11921021e33694dd0c9e57dc34c869f0ba63efc04380bb0a1a347462e8817180502ee9b280bb19d2321c5f68d1316160b5416440bb896e02ec2bf86d501f62f145738e090a2503ee25b9345106e20d44298e4f11162c0416a8be28177314c58e8817179d021e32786eb0e1a1a54a5f840126d256bc33e87a704da5cca020c1190176329c66f85570aa608742ac80731a8e14dc6908c6124da20d441f84b726be0cbc2aa80410c9e57dc69f86d51c9e0b440438b2923860b541058141180d021e327853719be31849368835107e206425b808f1ba2340c3788087028d010666f85371a4249b441a8819106e1ff425b89ff26be0e6c0698d330bc2178c17b857d0c8a2efc20b90df04fe31fc46594ef0de6127c43e804114aa075c07d89e505c9051e1e08c0682831bc4630926d10761e1441b924d29ce296c05f8aa108564f0c1e8817102fe47540e281ff024e020c28541198176155c2ac855300e6050408c8537028e31bc0358649273e226495381911a2a05c45eb840d151629aa0a3d42718321f541b593450c4631343a888a30e2a17941e28bb50ca62b6a0a0c8630005046602b80bb0ab2154c03985570006218c6218c890c924e7c23a88a126321ff49268141000206540a3815317de103408c4153ad8a2c320a3c3d329ce2a120a0c3b5078e0f141dd8a85161a2fbc328865304ca427a05dc537028202ec0a288ab0e9a1c54388939f0bca0f140f98ba8828b52ec2f640bb8282015c2ac85530aae14dc05d8ce90dba1c8c456883f1a3a0514923974d0ba65e0a0a2c6dd1a3a1c8c0008515115a06548738823210606b427540bb8282310402b85590aa601cc2aa821d0aae14dc68e8c870cca50ac4578807017622b441f924d263211d4369832f011202fc5418499028a342c0a385d30dfa601c1b383191615051e64380bf0da626b43508503055a4984585822711523ea41bd82592d39051636993b52566344c2e9880282831c742ac855300e6155410e85570a6e05042a886f1028a1c8c45592870f8206448e58171028e05460358c170bfa31720a3c6670e3a4a148e38bd5081a29a20a2c6d30db6328c62e8cdb1a76296c33595f7085634bc18985ca828314dc09ed4e30c2a1d4403593550c921a9ca47413b8da65d3a08cca8529ce3222086c3d51c560002084c5d12d421732082c6f1043d036e2a080da81f30adc6964027824e009a002c571000903d631e810481af05fc01740d39a66002c690409386023f82048d03520fe06ec8c8405582760504262810d0d8d000602a818900aa00049db885e80ab0004817907900aa06b486340498092060c02ad079000240bc0dc80548093431c000902f031e06b483c40018092431c000918b2b1206c48bf907924c2024202ad5031f1501260cd8fdd0ad6461c2b7918508ae00048c5805509ae062483c80f92af255dc0cf96e11dfe460c06b848900921d944079653028612a2024c001231615bc8c2856b230e115cb709183091201240a9803502ba1f743b8875b2dc62fc408c842305ee595a02ac15d027a024c83c80012316008cb77951a80a75adc0a88616800315640004039aade06aa000c17901ea051c8c18179218e034c8af81550212461c0a2805327da3af4ab796b7230255dc8c28eff007201540004053828e460c0849187028a431c0bc80d300a65adc01c4109828e460c230817902125a7a0a3d0c7028e5acc83c817b22be06bcb4f8f8b00464b1c1f4805c82f705e407a414782f25adc8c3844d218e01240bc80d3007203d6a98917e80733f748c380392aee046407a414384de080a08cd15f046a051a07ad1871fba00e4abb915f006a431c0ab92bb0eb21ef43b9885b22fe0d3c193817b01ea4d24214913d0b1a463408d85ee81eb04641c080f5065e050a0bdc3770a2a000c5804039a18e00d48af83e9227e055c0bd92bb25fa1dcc01c417ba2be08bc11a911d220a) (ReplayFast.packedGroup 6 0x289c11c95bf04760f14501804505d23dbc04081cd039e14b40148a0f00d108ee02080008473287c11c8a1d0a7a289c1da961f142d08d60208234847301044318234846f19c40a28235815a288a057c3670ce218f415b833f00ba0b1ca5e81d724d24b9c281919310de02bc3f4859703d201bc1ec422f85aa10ca115c22b045e3bbc1398ee4845f09e413b90f48457440489882751df508a60bf93c2843f1f2ca7340f9858e03e210dc00b162d080e1dc89fa8403080414841418cd6019c2fa814080db023c241806d2df907d61dd95e4828b19c419f40e585de039209ed10906063f92038c6d500e104ee163843b00b903ee007804117ad01c62ec807080c7018c2ab805c80c7080c0f7813b01f6018c2b4805c80c70174338813d24aa11448a78063028a317467f86dd2e9d05163698515281e01d2031c063196611dcbfa91fe827b19c40a28063027a4e7c44c91b72f720a943a594ba827b4adc3a5813c828b051495b81578a8604f20a2c14500ea18a415241459a6a5ee479740fb827607bc02b805d0ad23d240a280fb0a921b748a78515292230fa0a2c45119d25cec68e413b8406135c0f7805d0ae215b42b4802b0de2086c723914b1b7a453c22b814502763c9479792550c92509cb0c84b30982039c2849579248a3f2a09dc13d2156055c8a1813b03ea50ac1a983431156443c8969287008e08bc2c189811f59051610d85710ad200ac7a48e47028a34743698c411c8a087c23a942b228622bc926822904563d44541422b928a0f7a114c60f28a905160a288ab0e9a4e7c38a8711282a30e41de94bf0429087e6438c85181a1b4ca48421b841e085c7a4854b190a303405dc6d30175085e2a085431e4904ee60b8c8718da328c09d8ca6841f08ac6438543194d080e19f805c83db15640f641fb9a322ffc66b89cb193d015602092ad0c5a1ba42b581cd034206241d883230d7601520facd91276e35220f8c16b00ad07be020805c81731b8405c41ed8aa601ca00ad4a3002907963938d4483c315c42b4802a81f303e402e41db8776474a0ebc5d30bbe140c03b41d59d1a0eec1e38a2e80270bac32081fd064a090c00941d182ee0eec29e82a111321c4c307860d23bd072e5858d1d25c22fb20dacae719464b845e241a586ee2c2a0bec3cf030605f2013c0272046409426e90208317062c79d9071036e41420c5c18b1e9606c47bf418b835e06f485c4181801e01aa0bec2e9110505a636c896682bf472441388b8819f033c0c0815e819f06047ab80cf215605a40c08f57019e42ac0be94bd09610606ab7817d9dc20f6c930834882d31a5c875415f9a4643740688f56829b13bc0734123836a3b3a079c0bf178103c6646865315c503be7408c3e81d73dfc78a83031ec101de03b80eb171d01de03b8b8901de218c5b840ef97162dec5b2853d0a2a1b5c03b8b8901d62e3c3368b570172160c9ce8b8680ef03bc29b8b8d05da01da057cb87171617645c58b6501de02bc5c7854f16e2085c5c6407780ee2dea077c0af01de003c5b240ef97162e340578b8f281253c45c340af815e2e32075cb8b0da62dec2a18b8d281a2d92057c63d16f6150c03bcb650faa2d5a034c32504a2004a022c069008a11bc174800906c60ec4350818f064e267cb7b8181276e03ca022c04505d2072c0478069031e0ec4be78dc110c6092cbab406980120462022c2e90656011407481aa808b0ba41958327039600240478045090648d43e782c5015e01ecafb838f047e092cb9e8118808b0ba4193906d274e0064504400985d20744077800901e201dc1d8818f064e12b4075400981de15b403481d105d2002477b92350762063c684953105ee0534000805d03260f9c48890e71f8a4024771823b08b6011406a8c4e801315b40778d09010201a4236939502460c5c00440eb830200aa004cd0905d20bdc000805d07ce3f147ad90d12a62402400487730ece057c77180eb03260604bab415f819e2e7a091c56d01de342423682e9065612bc16740ef8ada0ba4256831b039601f41d88ef704ba3eea040c73f00fe02040e886eb0055020603f86eb05d2220c0c18123076256fc03b83ad2dfa189c12e8ef701023eec18d407f80320a52034c86301de0ba403f83b100d21c3c073816502ea07ec0af41658e1e039c17483b1246a06940f3815f82fe020a077c24100ff023c12583e100fd0206040846d08ca47cc91b832480ff51741358269010618d403482e902fa00bc204807f01de01f4033407f811e092c0e8802a80fb060c45b8249064d01de17480f103965f3a034c08f00d2092c0e881d702d200aa034c07d00ee01fc174808f0e1e48d41d8815f02ca0f840c086f1034a2024034823f03161adcbc897a524450596174807f00ee057c0ea824082bf0ba41d8923520da056c404407d80ee01fc0e882e90cfe1a4434581d702ca0604195824102be01f413282691d1e47cca30923f0ac2141a0ebc1231011074617481d1064e05b4195824902e907460b3817505d2059c0e881d70ae63bdc1288fba83af059c23581d710c614a20ebc2e9076248d40c1807902ce074423583e1030215cc68441d583023d7a0e8c30d039709344ab419781e2581a0c0c383070a019a0bdc503061e2d9a0bcc187076505566428a531912577c56f415386ee2ba2024c19f0091035e57285411e31))) (q (ReplayFast.packedGroup 6 0x27658c808b15f902660208019281101be63b83a915c500fe020866f29ba009c386808f079e1b0cb818d4f0212041c9c6803e809b010402683d705de0272026c0270082013410e8738809b0134015804d00e20104a81806f02522d6464f817319f901be0208027009a026439a85632a06073c038950900de047c003406f800e048c89c94bd059a110c123806f2e5e45d47c093f9050631ea04cc0410e66048c1e88049033e05aa038c03d005501360138041009a52142a7803d0246016617a83d124b60154504404d8a22043c0948b59193e33f468c954b025e02fc076837311720164337882908561eeca2840278da21ba437386eb00e20104013802b0a22043c026812916b2000c69b8d19025e08641b988df1171013604c86eb0dd2010439880270056510c373804500060e24b9781f9213a4e9c8dd93a500f20472013c12b01321bac37495090e62010403886e702f212b42ba8443009a009c1e78008804f0e2406b802682f306240e7812b00821b049e1818d02d30d8c165852c8257062404c86eb0dd25424398872f008201c4360870d02d204ac09781790a7a421c0dc8fa70ef6189c0c6c1a1076105e65c08b8302765bf46ad8aac82d32d64097812ba09614f49e1813a81db2d6464f808b1a6d0386b1893a700c9026637586c103ba010437480e1083a0262070c12b00821b04070856301da539416382c5049e14b40bc83aa81c303846b0412b8dd61ba4020812b00ca542436081dd02d2539402e916503460abc014416982fa2752095c6c103ba1bac37483892c2604ac0be94aa825701046bc40e1830e50ea057c0992a122752022c3cf00890276a72812280e31ba4375804103be1cc4386872f0dce070c0fa80710ca2027409591b1015e06342398169058203820c6cf6d224244940f5849116a60dcc0df911b2c264042070c2ad031a2a3c070807503de2dcc67c8cf706e602fc7c08199071250c41da804483df02fc7cc85b71f51063663a821916a505a602086eb0dce1ba4368805d2f9a01d42e98169053a0a6c14b8d971b2606345bc821919f10636324878710c2214441f88a1031a4d44ac98cf6831b2ddc38d83e30df905a67168f6d224244947148299053e124463d8c750c92481a057c87f24065f5a038c6e90dce1bac0e1804103ea06340b48b7916e62dd431e8d5b056e01c40578aaa82d30dcc0b48c7719ea02fc10c81ee82d30dccbc7816919f233b4b38865315f5063667f8b7702520634773850c83eb287453a8373143a29c410c8a51017e07be054911b044a3e020efc04103861ba436081dd03be4fc452841df80821bac37484830712077c8b241eb817e31e20eed413276e0eca0e1c6eb0dd2070c0ef83cf0082077437586e70dd22de467c857f04aa0864674870900ea1934a4a8c7a838709bc37586e70dd20dc45bc8cf900820abc10c805d0f9e480cbb1911a81f30cfc07c418d94ea33dc0948653031a33c20d6cba9176606b40ab8bb481170864331808a835b2ecc0e18baf0c7a2e8c0d68ba8838701045d881c300ea19b403f86b30dd62cac781812f03d61cc44e98547174507ae386873b22ca0e2c81a41dd878e00020e1c1c310c62eba0e1cba9176618f45d181ad8c2201aa0a5cf4902b62fbc0a58b8505b634841dd81ad161a00041e991ed1509052e690815b17de0eec0d68b0d00020f4c54282af02b62fbc12b8d210c9606b458682e707764eb445088a50f361f6c13d81e92b0a052a0adc1ad161a0f3c7a4815a83770b5c9d641ad835a2a140dd83d11a420f147a4800083772fbc12d8bef1a420f14ab88398835b34841e28d1f06ee219445287db2869056e00081bb1a4206b41dd83c7078a063c5f78a85161a1674329815b03d2343468d93f70bbe347a0ddcd210342062400081ad87760f1c1e28bef150a5bf4586415b800201141dd8bee82474df41a541038a8e1504672404b837e012a071cbff05b62e6203dc3bb07190186147806120ed014e62480530362048a029ced3035a3b5a01cc0dd041a33ec0dd803903d606ac11196b700a6130c3649245067e056c081923303de01ec34686850c9e018c21380c503ba0c5c11581f5038501ee081833f248a5adc02984c303de13f4364856902b648cc062807b00f2038caf7806303ba0d1c18b822b0b52070c118860103eb0f9c4ed41dd81c601e41ae895b03ba08844c2820883df498417141ebaade083201cc20d01ba185c01c41bba2f642fc0d8907480ab55bc930887a807b00f4020854f111a015201ec04107b2066ca81948510c61c340d08001033e05ac43d81ef02760754086937d072e509c18f808f1d8206f40dd803d1e6105ae16380ed002903fe42c93b701b9020628681eb01fe05ac55380811556151c28681eb01fe05ac0408aab1b562acc9cc8aa481ff020455e80ff0a8e2ae207fc50d1546020455e812f03d613ac4108ac703d61e946d540818a1a03fc0fa808083d7143407f808103d607d637480410a9e4ffa0f5caf50a1a2aa455d840315d503fe28680ff03d62aa207fc50d03ea2b1c36980fe83eb14343698b5f01ff54d46d5408195922ad40b58af680d30f3c16b40299432289c0148a292856152c455874d03ea1c5450a83c51406529c07f8a1e8053287c0148a15148e289a014c041144e08d4014823904760f14501817d008900a611a866d0082) (q (ReplayFast.packedGroup 6 0x13e01480110ab900fe45288b323b100de22592fa805300a402086eb00fe04ea014c029006e282c020810d00a229b41c38a44806f00a401b8a3303e22a0201bc011079e08ea008c3b5078e004401b803f065a2a04174804f008201641eb80510052294cb8e817314d9013e1e38037007e00441da832d1502013c014815b00ae5e14536802902b638d41f08253051229f410c936314a5013e01b803f065a0ed4008815b078e2a04174808f17b622b440c883f009e3dbc1258a6d013e015a027c011007e056c01b83c715020cb45ed88ad107e1b4c03d86fd009e015203dc171002200fc0ad8037078e2a0436983e500f5013e1c1804e80ab00dc1e3803f150200440ad817117b622bc403924d065e1b4c45f805500fa0b1202ac3c7006e00fc008815b15021b4c0b88bdb115e201c926832f117e015403ec0c914a6199c0454055878e00dc01f801102b62a0436980550ada01f40b88bdb115e201c9268667065e22fc9d28ca114a6022e2a581c1017e0f9c0e489ab044d01f60b881c700f707045294055806e0f1c01f8a810022056c369832d05d20ed403d8009008a073c02a8f6f17b6060c03e88ad10120b1441f8367239a1a8203dc03f006e04ea01fc037078e055c01f807b14b90216022817d294d01ee01f803700220f1c013801500a20a545288537273228fa01fc54102ae00dc00883c7007e01445359427149901464318014807f055c01b83c5078e014401f9399140d00fe00882e9007e01640ee8551253900fe0ab8051006e00441e3807b153e0f5c01f802901162a4a03dc01102ae014401b83c7076a4e6403d83d7149901ee174802906e601ecbab817d02be1444015407b85d20104b8e809680a300dc00883c7011a29e201bc051010a00dc1e280b3155a0ef456f866500f64a5a059c01105d208a41da80850026194c1e281f3006e02cc04186c30dda039c06b8c3e81cf4e7c44c9295236e3204a3a8b7c81af303461c8c3b0a961f7c95240b380220f140f98085006e1c7477580ab291d021601b871d00220f141da82ef045201440f98085012202aca0c94c68123099438780e702ca07f40414085878a014401b850d01760ef203dcb35115501460ab803780220ed403d93b3081a05c4042815b0ca61c3c0488c4d00a2190c01b4091863e255425984bd01ce32d2042c01102b60f1456d831f15ed01ee00883c500f6056c042800f07865bf43298f2f199605c410b9432810b004403d815b076a0214b7e865302e205f402280f50e22227c41f80730a2227d405791c901222e3c5a7976716d902be0c28c5e812347240eb8702810b0f141e1407b811a004202ac00902d100e61619300802301541dd8011035a4e7c0488899236e00e40a5896128ea2cc201cc5410a86136a008c3b50776004402a807b00720d9c1738849035a19249cf88a11132229498c91b70fb6024405781c7039e15bc2b8819b033e0fc40bd832b055a07a443d9727010a53e45f2861117790246324809117d62f4c3ea8bc2815f0eec02a83b5002201ec0d6939f113246dc05780b302962eec36996de816722648db92a7113e206445087fd05ce2f6c5eb84b722b236340b8833917f1024632494d30296509c5eb403980aa00e404883df22ca0f948684091803200441da87e500aa066c0c48ec107ba50a4048403980220ed402a8038815f2fac2a18c04807300642b4857100563b040c783df007102165eb8bd12ff2015a03dc05507760f1c51e81d51472551c03d405580b20f64375804100aa006439a4055877602bc0208059010a0ed433680550e662f040798fa70a822fa2057c3bb035a0f1c1dd8a3307760f1c0428a3710c628c429e942703a902163388085008202b2042c3bb035a021400883bb093a197415b8bb724ea174c2818bbd0f922f0a042c63d24fe21b43a68162802300441dd83c5120a2ae431e8abf0c220212008c3c50a1a02bc00883bb078a2afc3699535010902be1dd83c5157e218c55e97b9035902a608a938e813f04442a6974c813b11fc45583bf10164b3c8ec40998132010404e8be119fe0eec000809f07a629d40548ab116ed02a61978ce7013a2f8467f83bb13360aac63c409f8a1a02745f0887119fd027604680999a02371467f866719ce5ff4658408d802a01c6013807e80df027c02b406597a618445e140598082016400c92a280b3010443a81ed00b215ac07f849480b3010402c887503da01ccb658189015d0166a81807280930cfca4040158082016400a83d705de5ba4a7e94e503ba061c1638d790552019200ac1ed00de0164087802700821cd40399509039e01c41e88049033e0052038c143046e03e4b89813a80b301bc0209039290a21d42a7803d00e20164059406f809a1c14020806f2072521443a854f00e22d6432a866f0a2204a4a3d808d06fa3254634821906e612dc10285bb137a03c452b408d825218b43108b59017e0234687821906e604ec05483d104e2446a046c0bf02522d642a0837322ee2a347d3406f808201bc19783d705de5ba4a7e828703ba061c16393f114ae019415782a9214101be04c8b59011a01bc6578c6901163332046cce51906022c687406f808202640268b59013a31dc64a853d025e086403783cf011a314410e900e813b2d64a348103017e084c04e82e9079e0234628971d06fe33d410c927b1ed5) (ReplayFast.packedGroup 6 0x16c094803900120704022806702b6075c05083ff0ad211c202dc14503aa07dc08d4049804e0624b7e402780b60124013807e80b702bc035805b0022055c17c871480b7143468e8cdb096e020c02d8b9c81070bbc9e181710a8652cc4af406b809202bc369815d0106310403584b7017e0bbc08440bf988201ac25b8ad90da61c1c5a682d329ea314c37b96550d761b0445681831376312a041c15d015e1b4c024808300a21bdc16886c10cce49ac78e80bf115a015c5858b830f6e20fc28a8897122e5af467482111a26174c0c240bf8cce0144369926b115a1edc41f86fd0ba6049c5b58af5017e225c473821102d5049e2a183f8817f2dac57a8897122e0844bf9408382ba02bc369804905de4f0c0b8808308ee150c255408385de4f0c0b882290da6015c0d2834d2caa199c67488af115a22c478e86f1100e20fc3c185110dfa174c1078c87017e11d424c8187038a10ac6898127082a175c2858d0b010607fc099415d815e0406369965501ff22ac3a680b2815f02bc6908d4716520ddc630826507a20124094820f02020bbcafc93c302e24b7441d87db02ba03fc00c804c82bb071ca6f9358815f01241e8815d0116052c9cf889f0f6202bc17793c302e225543578172815f0044057417387a204a417780110002475408181e906ee0c1a0aec3d100220604000404987a200540f6815d002a05cc024817103e2167c455928703b231042a1819083b300540b981d90386150c024817103e2167c455928725b9076631f81f10b3e22bc42386590cf61bd4643839103b107c668e8c5d0722336a0b9c01503da351c024814506ee0adc02e8173274e4b0c16c8f8083db07c456c81ed0a1907c61e881ef828a01c20f6c01516521b4c32c8b0b0a864a1457a4109a78605c40848c16829b023c0a6801e83d73dfc1808f148283009c00a8168806304a4018814083cb004417041df828a050a0eece8b297d01260a2804880a32b94b9780111622157478c40158ce20052024c67100a100860108048808b0114024403980720122042c0850091048e33881228283050402441d7840201220eac67103d900260048048828f051c024415d8ce2057203fc07f0091074e2968048806300c402441d18ce2074a08fc671023d0726bd58048838719c43f041c1af2201220dfc625009106ce3b4804883470c74024419d930601220ccd5fb009104ce0998048831b10e40244187900601220c2d05d0091060e2f5804882f706cc024417582ea01220bcd135009105ce33894f282d74c8c0244169a55e01220b2c5f10091057e2fb804882b71a4c02441498d1e012209dc68d009104c63418048825f1a04024412b8cd60122094c651009104763278048822b1a5c02441118d42012207bc17701ed042629f8e84820f0104152410380823ec2048c3cd012103fe020925481f3004470440f58e3a02aa071c0412909017e02f8eba80e71c2c0ce404981ea01cc66c801500e603d466c80ff01c601245e8804101f2516c657944d03a103e6039897901c60cbc6348857055503d6039804901c600444408c6881c7015c039c07301ea03e4024889b11561d34071407381ea01cc07c80491c92339207fc011009103d6020804900e20104039807d009101ce07a807301f3346c0248011136a1c5207ac04900223924a08883c81c702cc0244073808204a42a7803d00e6016438684d70092004400a83d9065e01341bb80e3029a03ce50493b713cd038e4788ac515c60aac583404d809a4edc5048343217a45dc0db8f80809b279c1a180b480930cfc0268d19009204a40fd804f1a8a335c369940f18b1014620681228093327c0248d45173251d44559287115a346466b97a302e204a441f81e51a8a2e6436c804d1a32529ca2b959316460e240988d568093012402884d0809b34642a08c9e8093038c0b88cfd193e01246a285451d2a3462024c04d173201245ff8c9f01e633f2071c04d173233f40718d45009e2ffc64f80f390ae3462071cc9f01c62ffc3328cfd0a8a1b7438f88ab0f824a1c1428d1881c7199467e85450dba1c7c457924d0e3a539c2068a98809b0cbc071804d1a89038e0948cfd2f0a335a026cc9f19fa2d6468c8547009a12f40978bff01c605dca6687b5119204a2078d0bf1f0645ea076c00308a1026636986dd0131039eb0f822c81af387c84e83011721032600880590032083c8c8405f80be037c064805f24c2037c470950306a628ea064c34709e1017ea818047212e4984063910f0046011c06f911f00be0fa488b40b380221c5201ec03d00b102b637785ca812f351c1e880968117351c00880ad01162a7c1e880af800a0002045c0ad2e8609bc04540ad82960bbc6a380ad278605c405740ad9a8e025e0088029275a228492694e71949022e6a38371005101f60d0800280f7219401440718022000202ac25505ad013e1eb8058806f2adc74d8faa805300a4027814b00aa013c014814b117e230c008871b0e262ce430786070c1a2a04b8486d324d622bc456924d100e20fc1b28a530a96515405f814905660ad401b849880ab22648db942b14a5013e014804f14d6004438a8899254e160c52e404f8a8618540088881149d00a60148041009e00540568a65146e272c52b404f90c600a4008804f14a214f4b0f8a3e809f00a443189ef00e2013c51781d114bd)))) (q (q (ReplayFast.packedGroup 6 0x22ac943808f03c200fc2c3935517aa056c1e780e4801f003c0ab80a0801f02840278011001e02cc0a18898809f002400f864b03c20b9c027801100f60abc02a40a183c2052c05080a700121c845f540a785ce004402780290c960abc12a81ba814304040a5404f87a6013c00f83b5079e02849d68899014e03ea027c0a1079e0ed402780ada3ae39245e9404f87a600a405086d3009e2192053d1eb040502963339549005102861e98029079e0ed405093ad113246dc5ed814a8143052c5f582f31501026e00a96d708963eca046c00d29764a94651404f913246dcb95400d81b6003409980c10192003c0938045802a0212006c0db0136003402280bd007e12dc95089e5029a20d400f82e710320cc2022c03f0012028404d80a7043e5e7a006c00d017e026c09186b501a60b9c01f808d008a029405e824b009d029600a89e502ee007cbaa83d3008207a40a34045802a026c00780d3008a02f44e580a6811b0054091809b001e034c01f84170c8a0b9c2be80a50e9e53bc0f487f70c0a011405e8a59014d003626b81350282030436b809b007e437c09180a7002a02e400680af085604ac0b280ac8017038c005808c82b7554c25b8cb281df056c07741638a86347201ecc0317da5d445ea4007800e00f200fc007003d057600382f082a7001c0a940ed800e03b2073c00701cd022e003808a812f001c04b414b800e052a042c0070109056e003821a82ab001c10b4151800e083a0a7c00702a9034e00380d28017001c005414d800e0e920a2c0070785050e00385888283001c2284135800e082a099c0070a35049e00383548157001c0554123800e34ca08fc007160504760038c9a8237001c5e34117800e0f82087c00707b9042600383de820f001c60240f3800e1542077c0071619038e0038c8881b7001c66f40c9800e2e82060c0071a8d02fe0038d02817b001c60340af800e34fa053c007194d02860038aa08137001c6904091800e2ba2046c0071925020e0038af680ff001c5eb407d800e31ba03bc007196901d617b810c80e7068405e406d801200a2035c71b24a64d52034c0272d5a083201ec09900d21bfc44391b7007901a600a805106e6023c5c18b792e96283403b8835023a4aa201bc3d51c5600dc0d5404f8342494201dd1991e0e12048d440158076004400a87250a861d2201dc06900762fb400a804f1616015c3eb8d1c80d300fc00a865927b622ac3e0803b009e0e445ea8a1115e9017656391d71615016628683b7180500ee004803a809f005401d83d3028a0004004871d07be032201dc05d009d00560038059002a00ec1e981ee8077005402c8029057a00fc0348059002218f40a584771a2a1c4c5eb88a5127e430401d4069879e07ba032c3d31091016666f800f00b200240e84015800e019400a806917ae2f1c31e8611029501a64d48065802a301c59492e11a8d0056004801500bb077c0144015802a337c00a800f0012050c5504059800e029c0038c07007e18fc6908cdf254220dc41d92d710a9013623a8477190d00fe026803f000e3182026c04d035a001c008803f001229343119127275a095445287db07d6317c1b98377169e2b6c1778068809b001c01f8a47188500fe0328059009a00a4008803f0ea61e743258667298e0abc12a96cf1e664c7c4f088ab04fa04d43a68765269a1e2cb49405980121c741ef8059035a0134008847b23ae017403a86f1187e31ccbd486d303ca076c1b7821515a20b440bd81dc80bb06b4026801123ae016421f889b11561d34743934d005201745688c3905ce0f4c0bd800080cb150c2a58c0c80bb058c0264059809a00440d691d701dd013e0a28122809b05446204049a76e55bc7158049009a555c17881ab0c4e18b400c86c501824914031952d07c607e2026d6312dde026c1784049811a38aa01bd6b7006d0106319826704c6053a01ec4512975007e0148aa0800f01b40268049002a016402083d90246007c0e7803d0226384c003401f80920174024804f00b200541ec8065003e2f545e284b70e020cd2026c06d0092005402c8041009e0f6409183d3007a01ac2a7801f009a0ddc563406b807a012402ec10f023500f60248015039606d40278041007a073c4a7806b054e2f3c15b811f00b901b60248041009e18f400880150e262284423806d0a9e007ca048ded179d01b6020807d00e101ae0278015003e043c4d4806b008205dc0398c6d18f601b428a90831d921a540da40739396215c659406d822e31b2035c9a9190e013c02b801f19d20d64689866f002a01bc37585472f121e8c0e18878803f013c386806b02ee010402c80e3007a153c08d866f01e6144400f806d0c7a4fac06d939315c101b60bb807318da32640368ae680e71504a41406d896e01ca035c04f002a26a403780658e1a010402c803d0a9e046c079804d003e0692027c015009e18f44d4806517d5013e68e8ca3002a300c12d8177056e1f3466d4049808201240a0804f0439012600c804100920f6402c4027804e355202dc0f50a7a041a025cf1503723eba024c6eb02d1007e0b0808f029a007c1ab873c804f012c79181b72001004e18091628013009cb7e83d104ca002400a9649025205f4009806d00890026013826507a248d41f080272dfa064c38780272dfa05fc04883d1109253b408982650092) (q (ReplayFast.packedGroup 6 0x43ac0ca92611c41004e0e6802b000a1444293801301020514028850d0012026437f88890e9a01ec559815128ad004e00781cd02c2059c0b68517021e383c0708d78801717b40a54005802a002c009803f000a044401e8649002e00240bc80110caa04ac00d815501ee055c49f807e802f005401f800b00260014088803d273e22648db92a705ee018401f847702aa055c8e08067003d0016009800b0ada15540148063002e00149ca849506a600840ca938105363d1c7d381b11eb500860058005002e004c014856d0aaa4e540618494803700f40a581e327e9004e00b801b002615c40d0819b0042012c000809322c9008600a81a1031215bc005857103a6057403a4013802e006c00282f700464914009802506a6009c98b8020804f005400580050332012c00c82f7004e062c01683d5005e3d647aa8f570df2025c2a1816303c60292017c015004e00b40d480190316156c00582f7005e3e947d08f1501d63a5c02f86f908b608f401a8e39265100be01981b109ae3c2c7a28f411d423cdc01a804702b100b600c818b035600c40748eaf03623cd417f8f3c804f00640ca8193006200cc26b8027005a3d2c1808f0c805b064c0ca802d005d009e7888f7b004e3d32018c1eb1f0d00be0ca8f7b1e1e0c147ae8197002200f408c402d804e0f947884027801600d41808c9d1f0a3e247b28158804b0bdc922801900360094106819501e23c4c1808f7c804b0064010870f301633ea010c0150366046409d812f0d89004e00b801b05ee491400c80b7004208340ca80f100263ef418090b0802706dc0098fde8043006417b804b00421c3caab83d51be606dc73a4021802a002c002801706a60664025803f05ee491400c80230036009c01281b7035e00b408c80211bb500b601e8649273e226495392dd0296078ca474025802a012c2ad800b05ee2c4c017811921b604ec0978031048e490453d802d004a04b2018c0150086424c5bf8e551b5100be00a804b05ee045401090930b8e06f4a4d83d480430054123924114f600b40128020804f005405b82f7248a006400d800501a2033406580cf006604dc0138ea5048e05d46b74027802a36a46c2814902620252011c017004600540b0852503460bdc0028139024a13dc00584ef09e6135c00d85670ad2074c930810d05de51fc33b8353004e06540c980311bb61694017403180e20542017c03b007d009e00a800505de002c0df81d3007e05740d480a31ade00bc2d2803b004e26ba017c0150016074c0f3802f07ea376c6e68027027e026c86c4027836e06c47a34023802e058400282f729da5d1c01180191b7e370496380690096107c6f4803680370bdc4d340178062006c00b82f7258654b40e6802700960d42013c019004d00ce076805b01ea052a00dc0330062002c0148019003500ce018800b006600a400c864680670054018800b022200a400c8195007a004470f403185ee005ca9680c4802f005c9db80150016005c930802900c600fc17b801901ba0afc0fc804b2a4e014c01980d500620ed40d39395022200f49cf8899236e00540059261272a044401e856900320bdc06280c700f20094103804909ae01640aa8061829650ac0a7405980fa037c0ac4049807e02aca6380e7029500c60248060802f005c2b785710061012e0048108806300540e78059000a002c0e98031003201cc2b5819f0312066c0a38d252a420414055862b13fa0c040254031802a073c0e6800518ce0024018810906b501660058017005300542b785710221005e00c80730c8e063c06b400585ee01441c48005022e4592005c2f70016005c006808b10e2041a00bc0150016174c17b80170db600a468e8d3b02ca34bc0358c0300b2475a035c009266e2a72014c015002e1b6c00585d300d6002401491db1142226498c91b729a217b45338c9702ca323a035c00b00d62fac642854b013901ae008800b0159005e005801700d6021c5e18beb28022f4a043c011045d01ae004802923b6552444c8665236e5cac64240178016347465197db115a005c00480891539005e68e82f71806016416a861b11aa336a005c5d30016003437d8887236e00340a894ba8017174c00586d30df6021c443400b802a0bdc0a5806b002e02840b285410015028636a85410239005e2e98017007d01ae0a585d3007e004400b86a700d501f609e917280cf0034545807c807300e40898066813f06840ca8222809f1b4c01e800f10ca22648db972b28562b7a01ec00f009e00f402ecb0b007e0034369974f15e900f6027803f007a002402e8a83001a1b4cba78a6880bb013caef800c809f00fc68e800d0a860234455928724da336a01ec00d0cce013c01e803e809f0034007804f0a1a2c2c369805d02ee150cb9594cb11561f0414280f880bb0034007805d009f00341db82d5009e1b4c09080b10fae0ddcb0086b106da1ebc3e9888706120fac37d80fd01b208cc22d95d923ae26c2027c3b7001a475c68e400f801e0034027809f15060224643409f802a003c006804f1a3a1b4c02b83d3001201bc1738113109205ec68580a124d622bc4569319103220fc04f8ce90072019c0c68d13276a00fa050c00d0cca321a02ac00d0c06575c3698cda807300541e980410071013e007800d0a86013c04688ab250e49b401f404f801e00342a18cdb2976) (ReplayFast.packedGroup 4 0x34001800917da0074541812907a601049c880391a16057c28140098012539c5414013800a00540068007011a22ac943803d24da2bd4636808f00aa161c2598bd50cee0212003c0150026052c02b809901ea1c8c4568823002e33a468e8515007e001c0e48d1308ba321a00bc0130296026407a80ff0e45004e009800d013200fc0ad81412e5622ac94393548027004c01f80ab284d004e01f801102ae042c03b40038026006c42483b5002e059c0b6851700060034293802117aa32cc05480568043005c0b3816d0036145c010803f000600340118c8717da00745414023802e149c0018141007e003404c940e8037001401f8003002e149c006809900350086002803f002e149c001800d0132004c032801b96022bd4585853b281d000e00d8017001e149c0e680028037001400880170a4e1444286801b0296047c04186d70e2a227c44c883f254e1bfc80a8152803700fc00280bb0a19005e00280170a1a006c008803f0e3622648db8bdb000a005400b801b00220734010803f0e3622843fe86490232126c009814b0122600c3fa811f08161bc409b80ef01061f5429b949f0d720672010c005002e143400d8011007e1c6c44c91b717b6040a00fc0050a862b7a00dc005002e01742864017802607341c2816f1092003c07980ab26b6))) (q (ReplayFast.packedGroup 2 0x143438a8899254e46dc004814b01065e7c0484009a9a650ac00f4001800a000c000800f0a1a0514040804f00d9000600a800300220004004808500a20e2400c81a1032a02d2004c10f0032027a001c03f000a00f4003804d02a2023445793190ffa493400980571616321c001804500dd000e00280151616) (q (ReplayFast.packedGroup 1 0xfc324800102ae1c4c44c91b717b6002a000c001000a001c001803f0de2052c008871b113247e4324833702860ac408d4005800a000c01f86490022) (ReplayFast.packedGroup 0 0x30022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39551 : (runProg 6 (evenMask 217) (s39551,get4 s39551 0) p39551).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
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
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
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
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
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
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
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
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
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
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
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
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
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
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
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
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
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
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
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
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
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
  have Z6033 := (m.poolC false [6, 10] [48] 0 0 (by decide))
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
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6089 := (m.poolC false [6, 46] [48] 0 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6097 := (m.poolC false [6, 63] [48] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6099 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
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
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [48] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 30] [48] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6445 := (m.poolC false [18, 63] [48] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6447 := (m.poolC false [18, 63] [60] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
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
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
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
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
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
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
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
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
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
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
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
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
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
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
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
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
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
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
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
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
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
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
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
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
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
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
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
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h23 h32 h58 h64 h78 h87 h96 h103 h106 h110 h112 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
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
  have u31 := (R u32 (R u23 (R u15 Z1561 15) 23) 32)
  have u46 := (R u110 Z2348 110)
  have u109 := (R u112 (R u110 (R u78 Z2378 78) 110) 112)
  have u102 := (R u112 (R u110 (R u78 Z2389 78) 110) 112)
  have u126 := (R u112 (R u110 (R u78 Z2390 78) 110) 112)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s39551 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3680,(R Z7193 u31 31),(R u1 Z8 1)⟩,⟨Z899,(R Z4732 u126 126),Z899,Z899⟩,⟨(R u65 Z1694 65),Z5583,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2716 u124 124),Z6338,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u68 Z173 68),Z3840,(R Z7387 u64 64),(R u68 Z173 68)⟩,⟨Z1113,(R (R Z5169 u109 109) u124 124),Z1113,Z1113⟩,⟨Z1937,(R (R Z5727 u103 103) u109 109),Z1937,Z1937⟩,⟨Z2894,(R Z6582 u31 31),Z2894,Z2894⟩⟩,⟨⟨(R u1 Z404 1),Z4312,(R Z7522 u31 31),(R u1 Z404 1)⟩,⟨Z1300,(R Z5388 u126 126),Z1300,Z1300⟩,⟨Z2234,(R Z5815 u124 124),Z2234,Z2234⟩,⟨(R Z3076 u58 58),(R Z6850 u31 31),(R Z3076 u58 58),(R Z3076 u58 58)⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R (R Z4581 u106 106) u126 126),(R Z7747 u64 64),(R (R Z651 u79 79) u109 109)⟩,⟨Z1418,(R (R Z5485 u109 109) u124 124),Z1418,Z1418⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6066 u31 31),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3462,(R Z6991 u64 64),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3718,Z7241,(R u65 Z27 65)⟩,⟨(R Z966 u87 87),Z5096,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1741,(R (R Z5667 u102 102) u106 106),Z1741,Z1741⟩,⟨(R u117 Z2737 117),Z6425,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z219 65),Z3877,(R Z7425 u31 31),(R u65 Z219 65)⟩,⟨(R u23 Z1141 23),(R Z5192 u126 126),(R u23 Z1141 23),(R u23 Z1141 23)⟩,⟨Z2040,(R Z5749 u103 103),Z2040,Z2040⟩,⟨Z2910,(R Z6650 u64 64),Z2910,Z2910⟩⟩,⟨⟨(R u78 Z472 78),(R Z4416 u126 126),(R Z7617 u64 64),(R u78 Z472 78)⟩,⟨Z1334,(R Z5412 u124 124),Z1334,Z1334⟩,⟨(R Z2267 u48 48),(R (R Z5837 u109 109) u126 126),(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R (R Z3233 u31 31) u64 64),Z6907,(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩,⟨⟨(R u110 (R u78 Z694 78) 110),(R Z4616 u126 126),Z7830,(R u110 (R u78 Z694 78) 110)⟩,⟨(R Z1473 u31 31),(R Z5508 u126 126),(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨Z2601,Z6122,Z2601,Z2601⟩,⟨Z3538,Z7028,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3763,Z7280,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1002 68),(R (R Z5128 u102 102) u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1815,(R (R (R Z5685 u102 102) u109 109) u126 126),Z1815,Z1815⟩,⟨(R u53 Z2757 53),Z6471,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),(R Z4158 u109 109),Z7445,(R (R Z328 u79 79) u87 87)⟩,⟨Z1221,Z5334,Z1221,Z1221⟩,⟨(R u57 Z2102 57),(R (R Z5767 u106 106) u109 109),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2938 121),Z6725,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z544 u79 79),(R (R Z4502 u102 102) u124 124),(R Z7655 u31 31),(R Z544 u79 79)⟩,⟨Z1372,(R Z5445 u102 102),Z1372,Z1372⟩,⟨(R u15 Z2416 15),(R (R Z5869 u124 124) u126 126),(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨(R (R (R Z3312 u96 96) u124 124) u126 126),Z6927,(R (R (R Z3312 u96 96) u124 124) u126 126),(R (R (R Z3312 u96 96) u124 124) u126 126)⟩⟩,⟨⟨(R (R u15 Z729 15) u31 31),(R Z4682 u124 124),(R (R u15 Z729 15) u31 31),(R (R u15 Z729 15) u31 31)⟩,⟨Z1509,(R Z5538 u103 103),Z1509,Z1509⟩,⟨Z2647,Z6214,Z2647,Z2647⟩,⟨Z3591,Z7077,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3805,(R Z7331 u64 64),(R u4 Z157 4)⟩,⟨(R u53 Z1043 53),(R (R Z5149 u106 106) u109 109),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u68 Z1853 68),(R (R Z5707 u102 102) u126 126),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2818 53),Z6526,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4270 u103 103),(R Z7478 u64 64),(R u68 Z365 68)⟩,⟨(R u57 Z1253 57),(R Z5368 u103 103),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2196,(R Z5790 u109 109),Z2196,Z2196⟩,⟨(R u57 Z3013 57),Z6790,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4547 u103 103) u126 126),(R Z7700 u31 31),(R u68 Z581 68)⟩,⟨Z1391,(R Z5464 u106 106),Z1391,Z1391⟩,⟨(R u112 Z2488 112),Z5998,(R u112 Z2488 112),(R u112 Z2488 112)⟩,⟨Z3359,Z6956,Z3359,Z3359⟩⟩,⟨⟨(R u65 Z845 65),(R Z4709 u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R (R Z1604 u79 79) u87 87) u96 96),(R Z5556 u124 124),(R (R (R Z1604 u79 79) u87 87) u96 96),(R (R (R Z1604 u79 79) u87 87) u96 96)⟩,⟨Z2680,Z6282,Z2680,Z2680⟩,⟨Z3632,(R (R Z7144 u31 31) u64 64),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3686,(R Z7201 u64 64),(R u1 Z14 1)⟩,⟨Z913,(R Z5077 u103 103),Z913,Z913⟩,⟨Z1706,(R (R (R Z5653 u102 102) u103 103) u106 106),Z1706,Z1706⟩,⟨(R u53 Z2722 53),Z6354,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u1 Z180 1),Z3859,(R Z7397 u64 64),(R u1 Z180 1)⟩,⟨Z1119,Z5179,Z1119,Z1119⟩,⟨Z1982,(R (R Z5731 u103 103) u109 109),Z1982,Z1982⟩,⟨Z2898,(R (R Z6598 u31 31) u64 64),Z2898,Z2898⟩⟩,⟨⟨(R u65 Z422 65),Z4354,Z7558,(R u65 Z422 65)⟩,⟨(R Z1311 u58 58),(R (R Z5394 u109 109) u124 124),(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨Z2238,(R (R Z5825 u109 109) u124 124),Z2238,Z2238⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6884,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u110 (R u78 Z682 78) 110),(R Z4585 u106 106),Z7766,(R u110 (R u78 Z682 78) 110)⟩,⟨(R (R Z1442 u96 96) u124 124),Z5495,(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6078,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3489,Z6999,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3724,(R Z7248 u31 31),(R u65 Z31 65)⟩,⟨Z970,Z5101,Z970,Z970⟩,⟨(R (R Z1764 u102 102) u106 106),(R (R Z5671 u102 102) u106 106),(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨(R u117 Z2742 117),(R Z6445 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R Z250 u14 14),Z3881,Z7429,(R Z250 u14 14)⟩,⟨(R (R u23 Z1154 23) u31 31),(R Z5317 u106 106),(R (R u23 Z1154 23) u31 31),(R (R u23 Z1154 23) u31 31)⟩,⟨(R Z2055 u48 48),(R (R Z5753 u106 106) u109 109),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u57 Z2922 57),(R Z6669 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u15 Z500 15),Z4420,(R Z7634 u31 31),(R u15 Z500 15)⟩,⟨Z1338,(R Z5417 u126 126),Z1338,Z1338⟩,⟨(R (R Z2292 u106 106) u124 124),Z5856,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3244,Z6911,Z3244,Z3244⟩⟩,⟨⟨(R u110 (R u78 Z698 78) 110),(R (R Z4637 u109 109) u124 124),(R Z7841 u64 64),(R u110 (R u78 Z698 78) 110)⟩,⟨Z1487,(R (R Z5524 u102 102) u109 109),Z1487,Z1487⟩,⟨Z2608,Z6138,Z2608,Z2608⟩,⟨Z3555,(R Z7036 u64 64),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3780,Z7290,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1010 68),(R (R Z5135 u102 102) u124 124),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1822 4),(R (R Z5695 u102 102) u124 124),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2761 53),Z6486,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z334,Z4174,(R Z7453 u31 31),Z334⟩,⟨(R Z1231 u87 87),Z5339,(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨Z2138,(R (R Z5777 u106 106) u126 126),Z2138,Z2138⟩,⟨(R u121 Z2944 121),Z6734,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4511 u102 102),(R Z7672 u64 64),(R u4 Z551 4)⟩,⟨Z1376,(R Z5450 u102 102),Z1376,Z1376⟩,⟨(R u15 Z2420 15),Z5923,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3323,Z6934,Z3323,Z3323⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),Z4689,(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨Z1518,(R Z5542 u106 106),Z1518,Z1518⟩,⟨Z2659,Z6234,Z2659,Z2659⟩,⟨Z3596,Z7112,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3823,Z7340,(R u68 Z161 68)⟩,⟨(R u117 Z1067 117),(R (R Z5155 u106 106) u126 126),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1860 68),(R (R Z5713 u103 103) u106 106),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 (R u23 Z2822 23) 53),(R Z6533 u31 31),(R u53 (R u23 Z2822 23) 53),(R u53 (R u23 Z2822 23) 53)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4282 u109 109),Z7486,(R u68 Z372 68)⟩,⟨(R u121 Z1268 121),(R Z5372 u103 103),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2210,(R (R Z5794 u109 109) u126 126),Z2210,Z2210⟩,⟨(R u121 Z3037 121),(R Z6805 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4552 u103 103),Z7713,(R u68 Z589 68)⟩,⟨(R u32 Z1395 32),(R (R Z5470 u106 106) u124 124),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u112 (R u110 Z2492 110) 112),Z6022,(R u112 (R u110 Z2492 110) 112),(R u112 (R u110 Z2492 110) 112)⟩,⟨Z3378,Z6965,Z3378,Z3378⟩⟩,⟨⟨Z864,(R Z4715 u126 126),Z864,Z864⟩,⟨(R u32 Z1623 32),(R Z5562 u109 109),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2689,Z6301,Z2689,Z2689⟩,⟨Z3641,(R Z7172 u64 64),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3692,(R Z7226 u64 64),(R u1 Z18 1)⟩,⟨Z917,(R Z5086 u126 126),Z917,Z917⟩,⟨Z1720,(R (R Z5658 u102 102) u103 103),Z1720,Z1720⟩,⟨(R u53 Z2726 53),Z6377,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z202 65),Z3863,Z7405,(R u65 Z202 65)⟩,⟨Z1126,Z5183,Z1126,Z1126⟩,⟨Z1995,(R (R Z5741 u103 103) u126 126),Z1995,Z1995⟩,⟨Z2902,Z6610,Z2902,Z2902⟩⟩,⟨⟨(R u65 Z430 65),Z4368,(R Z7577 u64 64),(R u65 Z430 65)⟩,⟨Z1325,Z5404,Z1325,Z1325⟩,⟨Z2242,(R (R Z5829 u109 109) u124 124),Z2242,Z2242⟩,⟨(R (R (R Z3179 u46 46) u58 58) u64 64),Z6891,(R (R (R Z3179 u46 46) u58 58) u64 64),(R (R (R Z3179 u46 46) u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z686 78),(R Z4592 u109 109),(R (R Z7795 u31 31) u64 64),(R u78 Z686 78)⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z5500 u124 124),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2573,Z6094,Z2573,Z2573⟩,⟨Z3498,(R Z7015 u64 64),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z35,Z3733,(R Z7260 u31 31),Z35⟩,⟨(R u4 Z980 4),Z5106,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1787,(R Z5676 u102 102),Z1787,Z1787⟩,⟨(R u117 Z2748 117),Z6454,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u78 Z262 78),Z3885,(R Z7435 u31 31),(R u78 Z262 78)⟩,⟨(R u23 Z1186 23),(R Z5324 u124 124),(R u23 Z1186 23),(R u23 Z1186 23)⟩,⟨(R (R Z2079 u102 102) u103 103),(R (R Z5758 u106 106) u124 124),(R (R Z2079 u102 102) u103 103),(R (R Z2079 u102 102) u103 103)⟩,⟨(R (R u57 Z2929 57) u58 58),(R Z6685 u64 64),(R (R u57 Z2929 57) u58 58),(R (R u57 Z2929 57) u58 58)⟩⟩,⟨⟨Z517,(R (R Z4475 u102 102) u106 106),(R Z7643 u31 31),Z517⟩,⟨Z1343,(R Z5423 u109 109),Z1343,Z1343⟩,⟨(R Z2319 u46 46),(R Z5861 u124 124),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3256,(R Z6916 u64 64),Z3256,Z3256⟩⟩,⟨⟨(R u15 Z709 15),(R (R Z4643 u109 109) u126 126),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨Z1498,(R (R Z5529 u102 102) u124 124),Z1498,Z1498⟩,⟨Z2613,Z6162,Z2613,Z2613⟩,⟨Z3566,Z7057,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3787,Z7296,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1016 68),(R Z5139 u103 103),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1831 4),(R (R Z5699 u102 102) u124 124),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2783 117),Z6494,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4182 u126 126),(R (R Z7460 u31 31) u64 64),(R u4 Z341 4)⟩,⟨Z1235,(R (R Z5355 u102 102) u109 109),Z1235,Z1235⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R Z5781 u106 106) u126 126),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z2999,Z6749,Z2999,Z2999⟩⟩,⟨⟨(R u4 Z560 4),(R Z4520 u103 103),(R Z7681 u64 64),(R u4 Z560 4)⟩,⟨Z1381,(R (R Z5454 u103 103) u106 106),Z1381,Z1381⟩,⟨(R (R (R Z2453 u79 79) u103 103) u109 109),Z5966,(R (R (R Z2453 u79 79) u103 103) u109 109),(R (R (R Z2453 u79 79) u103 103) u109 109)⟩,⟨Z3337,Z6939,Z3337,Z3337⟩⟩,⟨⟨Z811,Z4696,Z811,Z811⟩,⟨(R u78 Z1534 78),(R Z5547 u106 106),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2665,Z6249,Z2665,Z2665⟩,⟨Z3613,(R Z7119 u31 31),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3829,Z7350,(R u68 Z165 68)⟩,⟨Z1082,Z5160,Z1082,Z1082⟩,⟨Z1865,(R (R Z5717 u103 103) u109 109),Z1865,Z1865⟩,⟨Z2859,Z6550,Z2859,Z2859⟩⟩,⟨⟨(R u68 Z379 68),Z4297,Z7501,(R u68 Z379 68)⟩,⟨(R u121 Z1277 121),(R Z5378 u106 106),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2220,(R Z5804 u124 124),Z2220,Z2220⟩,⟨(R u121 Z3041 121),Z6823,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨Z599,(R Z4556 u106 106),(R Z7722 u64 64),Z599⟩,⟨(R u32 Z1400 32),Z5475,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u112 (R u110 Z2496 110) 112),Z6034,(R u112 (R u110 Z2496 110) 112),(R u112 (R u110 Z2496 110) 112)⟩,⟨Z3415,Z6972,Z3415,Z3415⟩⟩,⟨⟨Z879,(R (R Z4723 u124 124) u126 126),Z879,Z879⟩,⟨(R (R u32 (R Z1631 u31 31) 32) u64 64),Z5572,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R u32 (R Z1631 u31 31) 32) u64 64)⟩,⟨Z2693,Z6310,Z2693,Z2693⟩,⟨Z3647,Z7178,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3710,Z7235,(R u65 Z23 65)⟩,⟨(R u23 Z935 23),(R Z5091 u103 103),(R u23 Z935 23),(R u23 Z935 23)⟩,⟨Z1734,(R (R Z5662 u102 102) u103 103),Z1734,Z1734⟩,⟨(R u53 Z2731 53),Z6406,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z212 65),Z3873,Z7421,(R u65 Z212 65)⟩,⟨(R u23 Z1132 23),(R Z5188 u126 126),(R u23 Z1132 23),(R u23 Z1132 23)⟩,⟨Z2003,(R (R Z5745 u103 103) u126 126),Z2003,Z2003⟩,⟨Z2906,Z6630,Z2906,Z2906⟩⟩,⟨⟨(R Z461 u14 14),Z4398,Z7586,(R Z461 u14 14)⟩,⟨Z1329,Z5408,Z1329,Z1329⟩,⟨Z2256,(R (R Z5833 u109 109) u126 126),Z2256,Z2256⟩,⟨(R (R Z3183 u46 46) u58 58),Z6901,(R (R Z3183 u46 46) u58 58),(R (R Z3183 u46 46) u58 58)⟩⟩,⟨⟨(R u78 Z690 78),Z4608,(R Z7816 u64 64),(R u78 Z690 78)⟩,⟨(R Z1469 u31 31),(R Z5504 u126 126),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R Z2585 u58 58),(R Z6100 u64 64),(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3530,(R Z7021 u64 64),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3739,(R Z7271 u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z987 4),(R Z5112 u124 124),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1799,(R (R Z5681 u102 102) u109 109),Z1799,Z1799⟩,⟨Z2753,Z6462,Z2753,Z2753⟩⟩,⟨⟨(R u23 (R u15 Z289 15) 23),Z4134,Z7441,(R u23 (R u15 Z289 15) 23)⟩,⟨Z1195,(R Z5329 u103 103),Z1195,Z1195⟩,⟨(R u57 Z2091 57),(R (R Z5763 u106 106) u109 109),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2933 121),(R Z6710 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z535,(R Z4491 u102 102),Z7647,Z535⟩,⟨(R Z1364 u31 31),(R Z5429 u126 126),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2412,Z5865,Z2412,Z2412⟩,⟨Z3260,Z6920,Z3260,Z3260⟩⟩,⟨⟨(R u15 Z716 15),(R Z4648 u109 109),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u32 Z1502 32),(R Z5533 u103 103),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2634,Z6194,Z2634,Z2634⟩,⟨Z3577,Z7071,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3797,Z7305,(R u4 Z153 4)⟩,⟨(R u53 (R u23 Z1036 23) 53),(R (R Z5145 u103 103) u124 124),(R u53 (R u23 Z1036 23) 53),(R u53 (R u23 Z1036 23) 53)⟩,⟨(R u4 Z1837 4),(R (R Z5703 u102 102) u126 126),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2808 53),Z6509,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z351 4),Z4188,(R Z7473 u64 64),(R u4 Z351 4)⟩,⟨(R u57 Z1245 57),(R (R Z5361 u102 102) u126 126),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2191,(R Z5785 u106 106),Z2191,Z2191⟩,⟨(R u57 Z3003 57),Z6779,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4540 u103 103),Z7689,(R u4 Z566 4)⟩,⟨Z1387,(R Z5460 u103 103),Z1387,Z1387⟩,⟨(R u112 (R u110 Z2484 110) 112),Z5982,(R u112 (R u110 Z2484 110) 112),(R u112 (R u110 Z2484 110) 112)⟩,⟨Z3352,Z6944,Z3352,Z3352⟩⟩,⟨⟨(R u1 Z825 1),Z4705,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R (R Z1600 u79 79) u87 87) u96 96),(R Z5551 u109 109),(R (R (R Z1600 u79 79) u87 87) u96 96),(R (R (R Z1600 u79 79) u87 87) u96 96)⟩,⟨Z2671,(R Z6260 u31 31),Z2671,Z2671⟩,⟨Z3617,Z7132,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3833,(R Z7361 u64 64),(R u68 Z169 68)⟩,⟨Z1093,Z5164,Z1093,Z1093⟩,⟨(R u53 Z1885 53),(R (R Z5722 u103 103) u124 124),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R Z2881 u64 64),(R Z6566 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4306 u126 126),Z7506,(R u1 Z392 1)⟩,⟨Z1291,(R Z5382 u109 109),Z1291,Z1291⟩,⟨Z2225,(R Z5809 u126 126),Z2225,Z2225⟩,⟨Z3072,(R Z6838 u64 64),Z3072,Z3072⟩⟩,⟨⟨Z618,(R Z4573 u106 106),(R Z7732 u64 64),Z618⟩,⟨Z1409,(R Z5479 u126 126),Z1409,Z1409⟩,⟨(R u112 Z2500 112),Z6054,(R u112 Z2500 112),(R u112 Z2500 112)⟩,⟨Z3422,(R Z6981 u64 64),Z3422,Z3422⟩⟩,⟨⟨Z888,(R Z4728 u124 124),Z888,Z888⟩,⟨(R u1 Z1666 1),Z5576,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2705,(R Z6316 u31 31),Z2705,Z2705⟩,⟨Z3672,(R Z7187 u64 64),Z3672,Z3672⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3682,Z7197,(R u1 Z9 1)⟩,⟨Z901,Z5073,Z901,Z901⟩,⟨(R u65 Z1698 65),(R (R Z5584 u124 124) u126 126),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2717 u124 124),Z6342,(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R u68 Z174 68),Z3841,(R Z7391 u64 64),(R u68 Z174 68)⟩,⟨Z1114,(R (R Z5170 u109 109) u126 126),Z1114,Z1114⟩,⟨Z1940,(R (R Z5728 u103 103) u109 109),Z1940,Z1940⟩,⟨Z2895,(R Z6590 u31 31),Z2895,Z2895⟩⟩,⟨⟨(R u65 Z415 65),Z4314,Z7528,(R u65 Z415 65)⟩,⟨Z1302,Z5389,Z1302,Z1302⟩,⟨Z2235,(R Z5816 u126 126),Z2235,Z2235⟩,⟨(R (R Z3078 u58 58) u64 64),(R Z6873 u64 64),(R (R Z3078 u58 58) u64 64),(R (R Z3078 u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z679 78),(R (R Z4582 u106 106) u126 126),(R Z7753 u64 64),(R u78 Z679 78)⟩,⟨Z1422,(R (R Z5486 u109 109) u126 126),Z1422,Z1422⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6070,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3465,(R Z6992 u31 31),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3719,Z7243,(R u65 Z28 65)⟩,⟨Z967,Z5098,Z967,Z967⟩,⟨(R (R Z1760 u102 102) u106 106),(R (R Z5668 u102 102) u106 106),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u117 Z2738 117),Z6426,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z225,Z3878,Z7426,Z225⟩,⟨(R (R u23 Z1150 23) u31 31),Z5313,(R (R u23 Z1150 23) u31 31),(R (R u23 Z1150 23) u31 31)⟩,⟨Z2042,(R (R (R Z5750 u103 103) u124 124) u126 126),Z2042,Z2042⟩,⟨Z2911,Z6654,Z2911,Z2911⟩⟩,⟨⟨(R u78 Z478 78),Z4417,Z7620,(R u78 Z478 78)⟩,⟨Z1335,(R Z5413 u126 126),Z1335,Z1335⟩,⟨(R Z2268 u48 48),Z5853,(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨(R (R Z3234 u31 31) u64 64),(R Z6908 u31 31),(R (R Z3234 u31 31) u64 64),(R (R Z3234 u31 31) u64 64)⟩⟩,⟨⟨(R u78 Z695 78),Z4620,(R Z7831 u64 64),(R u78 Z695 78)⟩,⟨Z1475,(R (R Z5521 u102 102) u103 103),Z1475,Z1475⟩,⟨Z2602,Z6126,Z2602,Z2602⟩,⟨Z3539,(R Z7030 u64 64),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3775,(R Z7282 u64 64),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1004 68),(R Z5129 u102 102),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1816 u103 103),(R (R Z5686 u102 102) u109 109),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u53 Z2758 53),Z6474,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R Z4159 u109 109),Z7448,(R (R Z329 u79 79) u103 103)⟩,⟨Z1224,Z5335,Z1224,Z1224⟩,⟨(R u121 Z2123 121),(R Z5774 u106 106),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2939 121),Z6728,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z545 u79 79),(R (R Z4506 u102 102) u126 126),(R Z7657 u31 31),(R Z545 u79 79)⟩,⟨Z1373,(R (R Z5446 u102 102) u109 109),Z1373,Z1373⟩,⟨(R u15 Z2417 15),(R Z5870 u124 124),(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3317,Z6929,Z3317,Z3317⟩⟩,⟨⟨(R (R u15 Z730 15) u31 31),(R Z4683 u124 124),(R (R u15 Z730 15) u31 31),(R (R u15 Z730 15) u31 31)⟩,⟨(R u32 Z1511 32),(R (R Z5539 u103 103) u124 124),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2648,Z6222,Z2648,Z2648⟩,⟨Z3593,Z7079,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3806,Z7332,(R u4 Z158 4)⟩,⟨(R u117 Z1056 117),(R Z5151 u106 106),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1854 68),(R (R Z5708 u103 103) u106 106),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 (R u23 Z2819 23) 53),(R Z6529 u64 64),(R u53 (R u23 Z2819 23) 53),(R u53 (R u23 Z2819 23) 53)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4274 u106 106),Z7480,(R u68 Z366 68)⟩,⟨(R u57 Z1254 57),(R Z5369 u103 103),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2198,(R Z5791 u109 109),Z2198,Z2198⟩,⟨(R u57 Z3014 57),(R Z6792 u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4548 u103 103) u126 126),(R Z7702 u31 31),(R u68 Z583 68)⟩,⟨Z1392,(R (R Z5465 u106 106) u109 109),Z1392,Z1392⟩,⟨(R u112 Z2489 112),Z6006,(R u112 Z2489 112),(R u112 Z2489 112)⟩,⟨Z3373,(R Z6958 u64 64),Z3373,Z3373⟩⟩,⟨⟨(R u65 Z849 65),(R Z4711 u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u32 Z1617 32),(R Z5557 u126 126),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2681,Z6286,Z2681,Z2681⟩,⟨Z3633,(R Z7162 u64 64),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3689,Z7212,(R u1 Z15 1)⟩,⟨Z914,(R Z5080 u109 109),Z914,Z914⟩,⟨Z1712,(R (R Z5654 u102 102) u103 103),Z1712,Z1712⟩,⟨(R u53 Z2723 53),Z6358,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u1 Z181 1),Z3860,Z7400,(R u1 Z181 1)⟩,⟨Z1123,(R Z5180 u124 124),Z1123,Z1123⟩,⟨Z1984,(R Z5738 u103 103),Z1984,Z1984⟩,⟨Z2899,(R (R Z6600 u31 31) u64 64),Z2899,Z2899⟩⟩,⟨⟨(R u65 Z424 65),(R Z4358 u124 124),(R Z7565 u64 64),(R u65 Z424 65)⟩,⟨(R Z1313 u58 58),(R (R Z5395 u109 109) u126 126),(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨Z2239,(R (R Z5826 u109 109) u126 126),Z2239,Z2239⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6885,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4586 u106 106),(R Z7767 u64 64),(R u78 Z683 78)⟩,⟨(R (R Z1443 u96 96) u124 124),(R Z5496 u124 124),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6082,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3491,(R Z7000 u64 64),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3726,Z7254,(R u65 Z32 65)⟩,⟨(R u4 Z973 4),(R Z5103 u102 102),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1765,(R (R Z5672 u102 102) u109 109),Z1765,Z1765⟩,⟨(R u117 Z2744 117),(R Z6446 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z251,Z3882,Z7431,Z251⟩,⟨(R (R u23 Z1155 23) u31 31),Z5318,(R (R u23 Z1155 23) u31 31),(R (R u23 Z1155 23) u31 31)⟩,⟨(R Z2056 u48 48),(R Z5755 u106 106),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u57 Z2926 57),(R Z6670 u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u15 Z505 15),(R (R Z4472 u102 102) u103 103),Z7637,(R u15 Z505 15)⟩,⟨Z1339,(R Z5419 u102 102),Z1339,Z1339⟩,⟨Z2308,(R Z5858 u126 126),Z2308,Z2308⟩,⟨Z3246,Z6912,Z3246,Z3246⟩⟩,⟨⟨(R u78 Z699 78),(R (R Z4639 u109 109) u124 124),(R Z7847 u64 64),(R u78 Z699 78)⟩,⟨Z1495,(R Z5526 u102 102),Z1495,Z1495⟩,⟨Z2609,Z6145,Z2609,Z2609⟩,⟨Z3559,Z7038,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3782,(R Z7291 u64 64),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1012 68),(R (R Z5136 u102 102) u126 126),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1825 4),(R (R Z5696 u102 102) u126 126),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2762 53),(R Z6490 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z335 4),Z4175,(R Z7456 u31 31),(R u4 Z335 4)⟩,⟨(R (R Z1232 u87 87) u96 96),(R (R Z5352 u102 102) u103 103),(R (R Z1232 u87 87) u96 96),(R (R Z1232 u87 87) u96 96)⟩,⟨Z2140,(R Z5778 u106 106),Z2140,Z2140⟩,⟨(R u121 Z2945 121),Z6740,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4514 u103 103) u106 106),Z7675,(R u4 Z554 4)⟩,⟨Z1377,(R (R Z5451 u102 102) u124 124),Z1377,Z1377⟩,⟨(R u15 Z2421 15),Z5954,(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨Z3325,Z6935,Z3325,Z3325⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z4690,(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R Z1525 u14 14),(R (R Z5543 u106 106) u109 109),(R Z1525 u14 14),(R Z1525 u14 14)⟩,⟨Z2660,Z6238,Z2660,Z2660⟩,⟨Z3601,Z7115,Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3826,(R Z7342 u64 64),(R u68 Z162 68)⟩,⟨(R u117 Z1069 117),(R Z5156 u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u68 Z1862 68),(R (R (R Z5714 u103 103) u106 106) u124 124),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2833 117),Z6538,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z373 68),Z4290,(R Z7487 u64 64),(R u68 Z373 68)⟩,⟨(R u121 Z1270 121),(R Z5373 u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2212,(R Z5795 u109 109),Z2212,Z2212⟩,⟨(R u121 Z3038 121),Z6812,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4553 u106 106),Z7715,(R u68 Z590 68)⟩,⟨Z1396,(R (R Z5471 u106 106) u126 126),Z1396,Z1396⟩,⟨(R u112 (R u110 Z2493 110) 112),(R Z6026 u64 64),(R u112 (R u110 Z2493 110) 112),(R u112 (R u110 Z2493 110) 112)⟩,⟨Z3380,Z6968,Z3380,Z3380⟩⟩,⟨⟨Z871,Z4718,Z871,Z871⟩,⟨(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R Z5563 u109 109) u124 124),(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R u32 (R Z1628 u31 31) 32) u64 64)⟩,⟨Z2690,Z6302,Z2690,Z2690⟩,⟨Z3642,Z7173,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3696,Z7227,(R u65 Z20 65)⟩,⟨(R u23 Z922 23),Z5087,(R u23 Z922 23),(R u23 Z922 23)⟩,⟨Z1724,(R (R Z5659 u102 102) u103 103),Z1724,Z1724⟩,⟨(R u53 Z2727 53),Z6394,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u65 Z206 65),Z3864,Z7408,(R u65 Z206 65)⟩,⟨Z1127,(R Z5184 u124 124),Z1127,Z1127⟩,⟨Z1998,(R Z5742 u103 103),Z1998,Z1998⟩,⟨Z2903,Z6618,Z2903,Z2903⟩⟩,⟨⟨(R u65 Z431 65),(R Z4381 u106 106),(R Z7579 u31 31),(R u65 Z431 65)⟩,⟨Z1326,(R Z5405 u124 124),Z1326,Z1326⟩,⟨Z2244,(R (R Z5830 u109 109) u126 126),Z2244,Z2244⟩,⟨(R (R Z3180 u58 58) u64 64),(R Z6892 u31 31),(R (R Z3180 u58 58) u64 64),(R (R Z3180 u58 58) u64 64)⟩⟩,⟨⟨(R u110 (R u78 Z687 78) 110),Z4599,(R (R Z7796 u31 31) u64 64),(R u110 (R u78 Z687 78) 110)⟩,⟨Z1447,(R Z5501 u126 126),Z1447,Z1447⟩,⟨Z2576,(R Z6097 u64 64),Z2576,Z2576⟩,⟨Z3505,Z7016,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3735,(R Z7262 u31 31),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z982 4),(R Z5107 u109 109),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1788,(R (R Z5677 u102 102) u124 124),Z1788,Z1788⟩,⟨(R u117 Z2750 117),Z6456,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u78 Z268 78),Z3886,Z7436,(R u78 Z268 78)⟩,⟨(R u32 (R u23 Z1187 23) 32),(R Z5325 u126 126),(R u32 (R u23 Z1187 23) 32),(R u32 (R u23 Z1187 23) 32)⟩,⟨Z2083,(R (R Z5759 u106 106) u126 126),Z2083,Z2083⟩,⟨(R u121 Z2930 121),(R Z6686 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z522,(R Z4480 u102 102),Z7644,Z522⟩,⟨Z1349,Z5426,Z1349,Z1349⟩,⟨(R Z2320 u46 46),(R Z5862 u126 126),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3257,Z6917,Z3257,Z3257⟩⟩,⟨⟨(R u15 Z710 15),(R (R Z4644 u109 109) u126 126),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1499,(R (R Z5530 u102 102) u126 126),Z1499,Z1499⟩,⟨Z2618,(R Z6166 u64 64),Z2618,Z2618⟩,⟨Z3568,Z7065,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3789,Z7297,(R u4 Z145 4)⟩,⟨Z1023,(R (R Z5140 u103 103) u109 109),Z1023,Z1023⟩,⟨(R u4 Z1833 4),(R (R Z5700 u102 102) u126 126),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2786 117),(R Z6497 u31 31),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u4 Z345 4),Z4185,(R Z7467 u64 64),(R u4 Z345 4)⟩,⟨(R u57 Z1239 57),(R Z5358 u102 102),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5782 u106 106),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u57 Z3000 57),Z6761,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4524 u103 103) u109 109),(R Z7686 u64 64),(R u4 Z561 4)⟩,⟨Z1384,(R Z5455 u103 103),Z1384,Z1384⟩,⟨(R u112 (R u110 Z2481 110) 112),Z5970,(R u112 (R u110 Z2481 110) 112),(R u112 (R u110 Z2481 110) 112)⟩,⟨Z3339,Z6940,Z3339,Z3339⟩⟩,⟨⟨(R u1 Z814 1),(R Z4698 u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u78 Z1543 78),(R (R Z5548 u106 106) u124 124),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2666,Z6250,Z2666,Z2666⟩,⟨Z3614,Z7123,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3830,(R Z7352 u64 64),(R u68 Z166 68)⟩,⟨Z1087,Z5161,Z1087,Z1087⟩,⟨Z1871,(R Z5719 u103 103),Z1871,Z1871⟩,⟨Z2865,Z6558,Z2865,Z2865⟩⟩,⟨⟨Z384,Z4298,Z7502,Z384⟩,⟨(R u121 Z1279 121),(R (R Z5379 u106 106) u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2222,(R Z5805 u126 126),Z2222,Z2222⟩,⟨Z3060,Z6826,Z3060,Z3060⟩⟩,⟨⟨(R u15 Z612 15),(R Z4566 u106 106),Z7724,(R u15 Z612 15)⟩,⟨(R u32 Z1401 32),Z5476,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u112 Z2497 112),Z6042,(R u112 Z2497 112),(R u112 Z2497 112)⟩,⟨Z3417,(R Z6973 u31 31),Z3417,Z3417⟩⟩,⟨⟨Z882,(R (R Z4724 u124 124) u126 126),Z882,Z882⟩,⟨(R (R u32 Z1632 32) u64 64),Z5573,(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨Z2698,Z6312,Z2698,Z2698⟩,⟨Z3649,(R Z7179 u31 31),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3712,(R Z7237 u64 64),(R u65 Z24 65)⟩,⟨Z941,(R Z5092 u106 106),Z941,Z941⟩,⟨Z1735,(R (R Z5663 u102 102) u106 106),Z1735,Z1735⟩,⟨(R u53 Z2732 53),Z6410,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z213 65),Z3874,(R Z7422 u64 64),(R u65 Z213 65)⟩,⟨(R u23 Z1135 23),Z5189,(R u23 Z1135 23),(R u23 Z1135 23)⟩,⟨Z2030,(R Z5746 u103 103),Z2030,Z2030⟩,⟨Z2907,Z6634,Z2907,Z2907⟩⟩,⟨⟨(R Z462 u14 14),Z4406,(R Z7587 u64 64),(R Z462 u14 14)⟩,⟨Z1330,(R Z5409 u124 124),Z1330,Z1330⟩,⟨Z2258,(R Z5834 u109 109),Z2258,Z2258⟩,⟨(R (R (R Z3184 u46 46) u58 58) u64 64),Z6902,(R (R (R Z3184 u46 46) u58 58) u64 64),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩⟩,⟨⟨(R u110 (R u78 Z691 78) 110),(R Z4609 u124 124),Z7821,(R u110 (R u78 Z691 78) 110)⟩,⟨(R Z1470 u31 31),Z5505,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2598,Z6106,Z2598,Z2598⟩,⟨Z3531,Z7024,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3741,Z7272,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z989 4),(R Z5113 u126 126),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1805,(R (R Z5682 u102 102) u109 109),Z1805,Z1805⟩,⟨(R u53 Z2754 53),Z6466,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u15 Z290 15),(R Z4143 u102 102),Z7442,(R u15 Z290 15)⟩,⟨(R u32 Z1196 32),(R Z5330 u106 106),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R u57 Z2093 57),(R (R Z5764 u106 106) u109 109),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2934 121),Z6715,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z540 u79 79),(R Z4497 u102 102),Z7649,(R Z540 u79 79)⟩,⟨(R Z1366 u31 31),Z5430,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2413,(R (R Z5866 u124 124) u126 126),Z2413,Z2413⟩,⟨Z3261,Z6921,Z3261,Z3261⟩⟩,⟨⟨(R u15 Z718 15),Z4676,(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u32 Z1504 32),(R (R Z5534 u103 103) u109 109),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2635,Z6202,Z2635,Z2635⟩,⟨Z3579,Z7072,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3799,(R Z7306 u64 64),(R u4 Z154 4)⟩,⟨(R u53 (R u23 Z1038 23) 53),(R (R Z5146 u103 103) u126 126),(R u53 (R u23 Z1038 23) 53),(R u53 (R u23 Z1038 23) 53)⟩,⟨(R u4 Z1838 4),(R Z5704 u102 102),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2809 53),Z6510,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z352 4),Z4254,Z7474,(R u4 Z352 4)⟩,⟨(R u57 Z1248 57),(R Z5362 u102 102),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2193,(R (R (R Z5786 u106 106) u124 124) u126 126),Z2193,Z2193⟩,⟨(R u57 Z3010 57),Z6781,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4542 u103 103) u124 124),Z7692,(R u68 Z574 68)⟩,⟨Z1388,(R (R Z5461 u103 103) u124 124),Z1388,Z1388⟩,⟨(R u112 Z2485 112),Z5985,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3353,(R Z6945 u64 64),Z3353,Z3353⟩⟩,⟨⟨Z833,Z4706,Z833,Z833⟩,⟨(R (R Z1601 u87 87) u96 96),Z5553,(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨Z2674,Z6262,Z2674,Z2674⟩,⟨Z3619,Z7134,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3835,(R Z7365 u31 31),(R u68 Z170 68)⟩,⟨Z1098,(R Z5166 u109 109),Z1098,Z1098⟩,⟨(R u53 Z1888 53),(R (R Z5723 u103 103) u126 126),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R Z2883 u64 64),(R Z6568 u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u1 Z395 1),Z4309,Z7510,(R u1 Z395 1)⟩,⟨Z1294,Z5385,Z1294,Z1294⟩,⟨Z2228,(R Z5811 u124 124),Z2228,Z2228⟩,⟨(R (R Z3073 u58 58) u64 64),(R Z6839 u31 31),(R (R Z3073 u58 58) u64 64),(R (R Z3073 u58 58) u64 64)⟩⟩,⟨⟨Z619,(R Z4574 u106 106),(R Z7738 u31 31),Z619⟩,⟨Z1410,(R Z5482 u109 109),Z1410,Z1410⟩,⟨(R u112 Z2505 112),Z6057,(R u112 Z2505 112),(R u112 Z2505 112)⟩,⟨Z3424,Z6982,Z3424,Z3424⟩⟩,⟨⟨Z892,(R Z4729 u126 126),Z892,Z892⟩,⟨Z1680,(R Z5579 u126 126),Z1680,Z1680⟩,⟨(R Z2713 u124 124),Z6318,(R Z2713 u124 124),(R Z2713 u124 124)⟩,⟨Z3674,Z7190,Z3674,Z3674⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3683,Z7199,(R u1 Z11 1)⟩,⟨Z908,Z5074,Z908,Z908⟩,⟨(R u65 Z1700 65),(R Z5585 u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2718 u124 124),(R Z6346 u64 64),(R Z2718 u124 124),(R Z2718 u124 124)⟩⟩,⟨⟨Z175,Z3854,Z7395,Z175⟩,⟨Z1115,(R Z5171 u109 109),Z1115,Z1115⟩,⟨(R Z1945 u46 46),(R (R (R Z5729 u103 103) u109 109) u124 124),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2896,(R Z6592 u31 31),Z2896,Z2896⟩⟩,⟨⟨(R u65 Z418 65),(R Z4322 u102 102),(R Z7530 u64 64),(R u65 Z418 65)⟩,⟨Z1305,(R Z5392 u109 109),Z1305,Z1305⟩,⟨Z2236,(R Z5823 u109 109),Z2236,Z2236⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6877 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u78 Z680 78),(R (R Z4583 u106 106) u126 126),(R Z7758 u64 64),(R u78 Z680 78)⟩,⟨Z1423,(R Z5487 u109 109),Z1423,Z1423⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6074,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3467,Z6996,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3721,Z7245,(R u65 Z29 65)⟩,⟨(R Z968 u87 87),(R Z5099 u124 124),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨(R Z1762 u106 106),(R (R (R Z5669 u102 102) u106 106) u124 124),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u117 Z2740 117),Z6430,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z228,Z3879,Z7427,Z228⟩,⟨(R (R u23 Z1151 23) u31 31),(R Z5315 u102 102),(R (R u23 Z1151 23) u31 31),(R (R u23 Z1151 23) u31 31)⟩,⟨Z2046,(R (R Z5751 u103 103) u124 124),Z2046,Z2046⟩,⟨(R u57 Z2920 57),Z6662,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R Z490 u106 106),Z4418,(R Z7631 u64 64),(R Z490 u106 106)⟩,⟨Z1336,(R (R Z5415 u124 124) u126 126),Z1336,Z1336⟩,⟨(R u112 Z2273 112),(R Z5854 u124 124),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R (R Z3235 u31 31) u64 64),Z6909,(R (R Z3235 u31 31) u64 64),(R (R Z3235 u31 31) u64 64)⟩⟩,⟨⟨(R u110 (R u78 Z696 78) 110),(R Z4633 u109 109),(R Z7836 u64 64),(R u110 (R u78 Z696 78) 110)⟩,⟨Z1476,(R (R Z5522 u102 102) u106 106),Z1476,Z1476⟩,⟨Z2606,Z6130,Z2606,Z2606⟩,⟨Z3540,Z7034,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3776,Z7284,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1006 68),(R (R Z5130 u102 102) u109 109),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1817 u103 103),(R Z5693 u102 102),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u53 Z2759 53),Z6481,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R (R (R Z332 u79 79) u87 87) u103 103),Z4166,Z7450,(R (R (R Z332 u79 79) u87 87) u103 103)⟩,⟨(R (R Z1229 u87 87) u96 96),Z5336,(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,⟨(R u121 Z2125 121),(R Z5775 u106 106),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2942 121),(R Z6730 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z546,(R Z4509 u102 102),(R (R Z7659 u31 31) u64 64),Z546⟩,⟨Z1374,(R Z5448 u102 102),Z1374,Z1374⟩,⟨Z2418,(R Z5871 u126 126),Z2418,Z2418⟩,⟨Z3319,Z6930,Z3319,Z3319⟩⟩,⟨⟨(R (R u15 Z731 15) u31 31),(R Z4684 u124 124),(R (R u15 Z731 15) u31 31),(R (R u15 Z731 15) u31 31)⟩,⟨(R u32 Z1513 32),(R (R Z5540 u103 103) u126 126),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2649,Z6224,Z2649,Z2649⟩,⟨Z3594,(R Z7081 u64 64),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3808,Z7333,(R u68 Z159 68)⟩,⟨(R u117 Z1058 117),(R Z5153 u106 106),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1857 68),(R (R (R Z5709 u103 103) u106 106) u109 109),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2820 53),(R Z6530 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4275 u106 106),Z7481,(R u68 Z367 68)⟩,⟨Z1256,(R (R Z5370 u103 103) u124 124),Z1256,Z1256⟩,⟨Z2206,(R Z5792 u109 109),Z2206,Z2206⟩,⟨(R u57 Z3015 57),(R Z6797 u31 31),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4550 u103 103),(R (R Z7704 u31 31) u64 64),(R u68 Z586 68)⟩,⟨Z1393,(R Z5467 u106 106),Z1393,Z1393⟩,⟨(R u112 Z2490 112),Z6010,(R u112 Z2490 112),(R u112 Z2490 112)⟩,⟨Z3375,Z6961,Z3375,Z3375⟩⟩,⟨⟨(R u65 Z851 65),(R Z4713 u126 126),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u32 Z1618 32),(R Z5560 u109 109),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2683,Z6294,Z2683,Z2683⟩,⟨Z3635,Z7164,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3690,Z7222,(R u1 Z16 1)⟩,⟨Z915,Z5082,Z915,Z915⟩,⟨Z1717,(R (R (R Z5655 u102 102) u103 103) u109 109),Z1717,Z1717⟩,⟨(R u53 Z2724 53),Z6362,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u1 Z186 1),Z3861,Z7401,(R u1 Z186 1)⟩,⟨Z1124,(R Z5181 u126 126),Z1124,Z1124⟩,⟨Z1985,(R Z5739 u103 103),Z1985,Z1985⟩,⟨Z2900,Z6602,Z2900,Z2900⟩⟩,⟨⟨(R u65 Z427 65),(R Z4362 u126 126),Z7568,(R u65 Z427 65)⟩,⟨Z1316,(R Z5396 u109 109),Z1316,Z1316⟩,⟨Z2240,(R Z5827 u109 109),Z2240,Z2240⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6886,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u78 Z684 78),(R Z4587 u106 106),(R Z7768 u64 64),(R u78 Z684 78)⟩,⟨(R Z1444 u124 124),(R Z5497 u126 126),(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨Z2560,Z6089,Z2560,Z2560⟩,⟨Z3493,(R Z7006 u31 31),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3729,Z7255,(R u65 Z33 65)⟩,⟨(R u4 Z976 4),(R Z5104 u103 103),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1776,(R Z5674 u102 102),Z1776,Z1776⟩,⟨(R u117 Z2745 117),(R Z6447 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R Z254 u14 14),Z3883,(R Z7433 u64 64),(R Z254 u14 14)⟩,⟨Z1182,(R Z5319 u109 109),Z1182,Z1182⟩,⟨(R u112 Z2073 112),(R Z5756 u106 106),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u57 Z2927 57),Z6678,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u15 Z506 15),(R (R Z4473 u102 102) u106 106),Z7640,(R u15 Z506 15)⟩,⟨Z1340,(R Z5420 u103 103),Z1340,Z1340⟩,⟨(R Z2316 u46 46),Z5859,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3247,Z6914,Z3247,Z3247⟩⟩,⟨⟨(R u15 Z706 15),(R (R Z4641 u109 109) u126 126),(R Z7852 u64 64),(R u15 Z706 15)⟩,⟨Z1496,(R Z5527 u102 102),Z1496,Z1496⟩,⟨Z2610,Z6150,Z2610,Z2610⟩,⟨Z3560,Z7048,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3784,(R Z7292 u64 64),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1013 68),(R Z5137 u102 102),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1827 4),(R Z5697 u102 102),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2763 53),(R Z6492 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z339 4),Z4176,(R Z7458 u31 31),(R u4 Z339 4)⟩,⟨(R (R Z1233 u87 87) u96 96),(R (R Z5353 u102 102) u106 106),(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨Z2151,(R Z5779 u106 106),Z2151,Z2151⟩,⟨(R u121 Z2981 121),Z6742,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4516 u103 103) u106 106),(R Z7677 u64 64),(R u4 Z555 4)⟩,⟨Z1378,(R (R Z5452 u102 102) u126 126),Z1378,Z1378⟩,⟨(R Z2422 u48 48),Z5958,(R Z2422 u48 48),(R Z2422 u48 48)⟩,⟨Z3331,Z6936,Z3331,Z3331⟩⟩,⟨⟨(R u112 (R u78 Z797 78) 112),Z4691,(R u112 (R u78 Z797 78) 112),(R u112 (R u78 Z797 78) 112)⟩,⟨Z1531,(R Z5545 u106 106),Z1531,Z1531⟩,⟨Z2661,Z6245,Z2661,Z2661⟩,⟨Z3602,(R Z7117 u64 64),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3827,Z7343,(R u68 Z163 68)⟩,⟨(R Z1070 u87 87),(R Z5157 u109 109),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R u68 Z1863 68),(R (R (R Z5715 u103 103) u106 106) u126 126),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2834 117),Z6542,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u68 Z377 68),Z4294,(R Z7488 u64 64),(R u68 Z377 68)⟩,⟨(R u121 Z1271 121),(R (R Z5374 u106 106) u109 109),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2215,Z5802,Z2215,Z2215⟩,⟨(R u121 Z3039 121),Z6819,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4554 u106 106),(R Z7717 u64 64),(R u68 Z592 68)⟩,⟨Z1398,(R Z5472 u106 106),Z1398,Z1398⟩,⟨(R u112 (R u110 Z2494 110) 112),Z6030,(R u112 (R u110 Z2494 110) 112),(R u112 (R u110 Z2494 110) 112)⟩,⟨Z3412,(R Z6970 u64 64),Z3412,Z3412⟩⟩,⟨⟨Z873,(R (R Z4721 u124 124) u126 126),Z873,Z873⟩,⟨(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R Z5564 u109 109) u126 126),(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R u32 (R Z1629 u31 31) 32) u64 64)⟩,⟨Z2691,Z6305,Z2691,Z2691⟩,⟨Z3644,Z7176,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3707,Z7228,(R u65 Z21 65)⟩,⟨(R u23 Z924 23),Z5088,(R u23 Z924 23),(R u23 Z924 23)⟩,⟨Z1726,(R (R (R Z5660 u102 102) u103 103) u124 124),Z1726,Z1726⟩,⟨(R u53 Z2728 53),(R Z6398 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z207 65),Z3866,Z7412,(R u65 Z207 65)⟩,⟨Z1128,Z5186,Z1128,Z1128⟩,⟨Z2000,(R Z5743 u103 103),Z2000,Z2000⟩,⟨Z2904,Z6622,Z2904,Z2904⟩⟩,⟨⟨Z436,(R Z4382 u106 106),Z7580,Z436⟩,⟨Z1327,(R Z5406 u126 126),Z1327,Z1327⟩,⟨Z2245,(R Z5831 u109 109),Z2245,Z2245⟩,⟨(R (R (R Z3181 u46 46) u58 58) u64 64),Z6898,(R (R (R Z3181 u46 46) u58 58) u64 64),(R (R (R Z3181 u46 46) u58 58) u64 64)⟩⟩,⟨⟨(R u110 (R u78 Z688 78) 110),Z4600,Z7806,(R u110 (R u78 Z688 78) 110)⟩,⟨Z1453,Z5502,Z1453,Z1453⟩,⟨(R Z2581 u58 58),(R Z6098 u64 64),(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3527,Z7019,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3737,(R (R Z7264 u31 31) u64 64),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z984 4),Z5109,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1789,(R (R Z5678 u102 102) u126 126),Z1789,Z1789⟩,⟨(R u117 Z2751 117),(R Z6457 u31 31),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z277 u102 102),Z3903,Z7438,(R Z277 u102 102)⟩,⟨(R u32 (R u23 Z1190 23) 32),Z5326,(R u32 (R u23 Z1190 23) 32),(R u32 (R u23 Z1190 23) 32)⟩,⟨(R u57 Z2086 57),(R Z5760 u106 106),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2931 121),Z6702,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z523,(R (R Z4484 u102 102) u109 109),Z7645,Z523⟩,⟨Z1355,Z5427,Z1355,Z1355⟩,⟨Z2321,(R Z5863 u124 124),Z2321,Z2321⟩,⟨Z3258,Z6918,Z3258,Z3258⟩⟩,⟨⟨(R u15 Z712 15),(R Z4646 u109 109),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨Z1500,(R Z5531 u102 102),Z1500,Z1500⟩,⟨Z2621,Z6174,Z2621,Z2621⟩,⟨Z3574,Z7068,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3791,(R Z7298 u31 31),(R u4 Z146 4)⟩,⟨(R u53 (R u23 Z1027 23) 53),(R Z5142 u103 103),(R u53 (R u23 Z1027 23) 53),(R u53 (R u23 Z1027 23) 53)⟩,⟨(R u4 Z1834 4),(R Z5701 u102 102),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2806,(R Z6498 u31 31),Z2806,Z2806⟩⟩,⟨⟨(R u4 Z346 4),Z4186,Z7468,(R u4 Z346 4)⟩,⟨(R u57 Z1242 57),(R Z5359 u102 102),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2162 u46 46) u58 58),(R (R Z5783 u106 106) u124 124),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u57 Z3001 57),Z6764,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4530 u103 103),(R Z7687 u64 64),(R u4 Z563 4)⟩,⟨Z1385,(R (R Z5456 u103 103) u109 109),Z1385,Z1385⟩,⟨(R u112 (R u110 Z2482 110) 112),Z5974,(R u112 (R u110 Z2482 110) 112),(R u112 (R u110 Z2482 110) 112)⟩,⟨Z3341,Z6941,Z3341,Z3341⟩⟩,⟨⟨(R u1 Z817 1),(R Z4702 u126 126),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1548 u96 96) u126 126),(R (R Z5549 u106 106) u126 126),(R (R Z1548 u96 96) u126 126),(R (R Z1548 u96 96) u126 126)⟩,⟨Z2667,Z6254,Z2667,Z2667⟩,⟨Z3615,Z7125,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3831,(R Z7353 u31 31),(R u68 Z167 68)⟩,⟨Z1088,(R Z5162 u124 124),Z1088,Z1088⟩,⟨(R u53 Z1874 53),(R Z5720 u103 103),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2878,Z6560,Z2878,Z2878⟩⟩,⟨⟨Z387,(R Z4302 u124 124),(R Z7503 u31 31),Z387⟩,⟨(R u121 Z1280 121),(R (R Z5380 u106 106) u126 126),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2223,Z5807,Z2223,Z2223⟩,⟨Z3061,(R Z6828 u64 64),Z3061,Z3061⟩⟩,⟨⟨(R u15 Z614 15),(R Z4567 u106 106),(R Z7726 u64 64),(R u15 Z614 15)⟩,⟨(R u32 Z1405 32),Z5477,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R u112 Z2498 112),Z6046,(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨Z3418,Z6976,Z3418,Z3418⟩⟩,⟨⟨Z885,(R Z4726 u124 124),Z885,Z885⟩,⟨Z1659,(R Z5574 u124 124),Z1659,Z1659⟩,⟨Z2699,(R Z6313 u31 31),Z2699,Z2699⟩,⟨Z3651,Z7185,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3713,Z7238,(R u65 Z25 65)⟩,⟨Z945,Z5093,Z945,Z945⟩,⟨Z1736,(R (R (R Z5664 u102 102) u106 106) u109 109),Z1736,Z1736⟩,⟨(R u53 Z2735 53),(R Z6414 u31 31),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z214 65),Z3875,Z7423,(R u65 Z214 65)⟩,⟨(R u23 Z1136 23),(R (R Z5190 u124 124) u126 126),(R u23 Z1136 23),(R u23 Z1136 23)⟩,⟨Z2033,(R (R Z5747 u103 103) u124 124),Z2033,Z2033⟩,⟨Z2908,Z6642,Z2908,Z2908⟩⟩,⟨⟨Z464,(R Z4410 u124 124),(R Z7596 u64 64),Z464⟩,⟨Z1332,(R Z5410 u126 126),Z1332,Z1332⟩,⟨(R Z2264 u48 48),(R (R (R Z5835 u109 109) u124 124) u126 126),(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3211,Z6905,Z3211,Z3211⟩⟩,⟨⟨(R u78 Z692 78),(R Z4612 u124 124),(R Z7822 u64 64),(R u78 Z692 78)⟩,⟨(R Z1471 u31 31),(R (R Z5506 u124 124) u126 126),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2599,Z6110,Z2599,Z2599⟩,⟨Z3534,Z7025,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3753,Z7275,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z990 4),Z5114,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z1813 u103 103),(R (R Z5683 u102 102) u109 109),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u53 Z2755 53),Z6469,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u23 (R u15 Z295 15) 23),(R Z4150 u106 106),(R Z7443 u64 64),(R u23 (R u15 Z295 15) 23)⟩,⟨(R u32 Z1197 32),Z5331,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u57 Z2095 57),(R (R (R Z5765 u106 106) u109 109) u124 124),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2936 121),Z6716,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4498 u102 102),Z7650,(R Z541 u79 79)⟩,⟨(R Z1367 u31 31),(R (R Z5443 u102 102) u103 103),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨(R u15 Z2414 15),(R Z5867 u124 124),(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3263,Z6922,Z3263,Z3263⟩⟩,⟨⟨(R u15 Z720 15),Z4679,(R u15 Z720 15),(R u15 Z720 15)⟩,⟨Z1505,(R Z5536 u103 103),Z1505,Z1505⟩,⟨Z2639,Z6206,Z2639,Z2639⟩,⟨Z3585,(R Z7073 u31 31),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3801,Z7309,(R u4 Z155 4)⟩,⟨(R u53 (R u23 Z1039 23) 53),(R Z5147 u103 103),(R u53 (R u23 Z1039 23) 53),(R u53 (R u23 Z1039 23) 53)⟩,⟨(R u68 Z1848 68),(R (R (R Z5705 u102 102) u124 124) u126 126),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 (R u23 Z2810 23) 53),Z6514,(R u53 (R u23 Z2810 23) 53),(R u53 (R u23 Z2810 23) 53)⟩⟩,⟨⟨(R u4 Z353 4),Z4258,Z7476,(R u4 Z353 4)⟩,⟨(R u57 Z1250 57),(R Z5364 u103 103),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2194,(R (R Z5787 u106 106) u124 124),Z2194,Z2194⟩,⟨(R u57 Z3011 57),Z6782,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4544 u103 103) u124 124),Z7694,(R u68 Z577 68)⟩,⟨Z1389,(R (R Z5462 u103 103) u126 126),Z1389,Z1389⟩,⟨(R u112 Z2486 112),Z5986,(R u112 Z2486 112),(R u112 Z2486 112)⟩,⟨Z3355,Z6948,Z3355,Z3355⟩⟩,⟨⟨(R u65 Z840 65),Z4707,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1602 u79 79) u96 96),Z5554,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2675,Z6270,Z2675,Z2675⟩,⟨Z3620,(R Z7136 u64 64),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3837,(R Z7367 u31 31),(R u68 Z171 68)⟩,⟨Z1100,(R Z5167 u109 109),Z1100,Z1100⟩,⟨(R (R (R Z1919 u102 102) u103 103) u109 109),(R Z5724 u103 103),(R (R (R Z1919 u102 102) u103 103) u109 109),(R (R (R Z1919 u102 102) u103 103) u109 109)⟩,⟨Z2892,(R Z6570 u31 31),Z2892,Z2892⟩⟩,⟨⟨(R u1 Z396 1),Z4310,(R Z7511 u64 64),(R u1 Z396 1)⟩,⟨Z1296,Z5386,Z1296,Z1296⟩,⟨Z2230,(R Z5812 u126 126),Z2230,Z2230⟩,⟨(R (R Z3074 u58 58) u64 64),Z6845,(R (R Z3074 u58 58) u64 64),(R (R Z3074 u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z631 78),(R (R Z4578 u106 106) u124 124),(R Z7739 u31 31),(R u78 Z631 78)⟩,⟨(R u32 Z1412 32),(R Z5483 u109 109),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6058,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3427,(R Z6983 u31 31),Z3427,Z3427⟩⟩,⟨⟨Z895,(R Z4730 u126 126),Z895,Z895⟩,⟨(R u65 Z1689 65),(R Z5581 u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2714 u124 124),Z6326,(R Z2714 u124 124),(R Z2714 u124 124)⟩,⟨Z3675,Z7191,Z3675,Z3675⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3684,Z7200,(R u1 Z12 1)⟩,⟨Z911,(R Z5076 u102 102),Z911,Z911⟩,⟨(R u65 Z1703 65),(R Z5586 u126 126),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u53 Z2721 53),Z6350,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u1 Z176 1),Z3858,(R Z7396 u64 64),(R u1 Z176 1)⟩,⟨Z1118,Z5178,Z1118,Z1118⟩,⟨(R Z1949 u46 46),(R (R (R Z5730 u103 103) u109 109) u126 126),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2897,(R Z6594 u31 31),Z2897,Z2897⟩⟩,⟨⟨(R u65 Z421 65),Z4346,(R (R Z7538 u31 31) u64 64),(R u65 Z421 65)⟩,⟨(R Z1310 u58 58),(R Z5393 u109 109),(R Z1310 u58 58),(R Z1310 u58 58)⟩,⟨Z2237,(R Z5824 u109 109),Z2237,Z2237⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6882 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u78 Z681 78),(R (R Z4584 u106 106) u126 126),(R Z7762 u64 64),(R u78 Z681 78)⟩,⟨(R Z1441 u96 96),Z5494,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6077,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3483,Z6998,Z3483,Z3483⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3722,(R Z7247 u64 64),(R u65 Z30 65)⟩,⟨(R Z969 u87 87),(R Z5100 u126 126),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R (R Z5670 u102 102) u106 106) u126 126),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u117 Z2741 117),Z6442,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z249 u14 14),Z3880,Z7428,(R Z249 u14 14)⟩,⟨(R (R u23 Z1153 23) u31 31),(R Z5316 u103 103),(R (R u23 Z1153 23) u31 31),(R (R u23 Z1153 23) u31 31)⟩,⟨(R Z2052 u48 48),(R (R Z5752 u103 103) u126 126),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u57 Z2921 57),Z6666,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z493,Z4419,Z7633,Z493⟩,⟨Z1337,(R Z5416 u124 124),Z1337,Z1337⟩,⟨(R u112 Z2275 112),(R Z5855 u126 126),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3237 u31 31),Z6910,(R Z3237 u31 31),(R Z3237 u31 31)⟩⟩,⟨⟨(R u110 (R u78 Z697 78) 110),(R Z4635 u109 109),Z7840,(R u110 (R u78 Z697 78) 110)⟩,⟨Z1485,(R Z5523 u102 102),Z1485,Z1485⟩,⟨Z2607,(R Z6134 u31 31),Z2607,Z2607⟩,⟨Z3543,(R Z7035 u64 64),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3778,(R Z7286 u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1008 68),(R Z5134 u102 102),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1818,(R Z5694 u102 102),Z1818,Z1818⟩,⟨(R u53 Z2760 53),Z6484,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R (R (R Z333 u79 79) u87 87) u103 103),Z4167,(R Z7452 u64 64),(R (R (R Z333 u79 79) u87 87) u103 103)⟩,⟨(R (R Z1230 u87 87) u96 96),(R Z5338 u126 126),(R (R Z1230 u87 87) u96 96),(R (R Z1230 u87 87) u96 96)⟩,⟨(R (R Z2131 u106 106) u109 109),(R (R Z5776 u106 106) u124 124),(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,⟨(R u121 Z2943 121),Z6733,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4510 u102 102),(R Z7666 u64 64),(R u4 Z548 4)⟩,⟨Z1375,(R Z5449 u102 102),Z1375,Z1375⟩,⟨(R u15 Z2419 15),(R (R Z5872 u124 124) u126 126),(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨Z3321,(R Z6931 u64 64),Z3321,Z3321⟩⟩,⟨⟨Z758,(R Z4686 u126 126),Z758,Z758⟩,⟨(R u32 Z1515 32),(R Z5541 u103 103),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2658,Z6226,Z2658,Z2658⟩,⟨Z3595,Z7108,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3809,(R Z7334 u31 31),(R u68 Z160 68)⟩,⟨(R u117 Z1059 117),(R (R Z5154 u106 106) u124 124),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1859 68),(R (R Z5712 u103 103) u106 106),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 (R u23 Z2821 23) 53),(R Z6531 u64 64),(R u53 (R u23 Z2821 23) 53),(R u53 (R u23 Z2821 23) 53)⟩⟩,⟨⟨(R u68 Z371 68),Z4278,(R Z7482 u64 64),(R u68 Z371 68)⟩,⟨(R u121 Z1265 121),(R (R Z5371 u103 103) u126 126),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2207,(R (R Z5793 u109 109) u124 124),Z2207,Z2207⟩,⟨(R u121 Z3036 121),Z6800,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4551 u103 103),(R Z7711 u64 64),(R u68 Z587 68)⟩,⟨Z1394,(R Z5469 u106 106),Z1394,Z1394⟩,⟨(R u112 (R u110 Z2491 110) 112),Z6018,(R u112 (R u110 Z2491 110) 112),(R u112 (R u110 Z2491 110) 112)⟩,⟨Z3376,Z6964,Z3376,Z3376⟩⟩,⟨⟨Z859,(R Z4714 u126 126),Z859,Z859⟩,⟨(R u32 Z1620 32),(R Z5561 u109 109),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2684,Z6298,Z2684,Z2684⟩,⟨Z3637,(R Z7171 u64 64),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3691,Z7224,(R u1 Z17 1)⟩,⟨Z916,Z5084,Z916,Z916⟩,⟨Z1718,(R (R Z5657 u102 102) u103 103),Z1718,Z1718⟩,⟨(R u53 Z2725 53),Z6370,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u1 Z193 1),Z3862,(R Z7402 u31 31),(R u1 Z193 1)⟩,⟨Z1125,Z5182,Z1125,Z1125⟩,⟨Z1986,(R (R Z5740 u103 103) u124 124),Z1986,Z1986⟩,⟨Z2901,Z6606,Z2901,Z2901⟩⟩,⟨⟨(R u65 Z428 65),Z4366,Z7575,(R u65 Z428 65)⟩,⟨Z1317,Z5403,Z1317,Z1317⟩,⟨Z2241,(R Z5828 u109 109),Z2241,Z2241⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6890,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u110 (R u78 Z685 78) 110),(R Z4588 u106 106),(R (R Z7790 u31 31) u64 64),(R u110 (R u78 Z685 78) 110)⟩,⟨(R (R Z1445 u96 96) u124 124),Z5498,(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨Z2572,Z6090,Z2572,Z2572⟩,⟨Z3495,(R (R Z7008 u31 31) u64 64),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3732,(R Z7256 u64 64),(R u65 Z34 65)⟩,⟨(R u4 Z978 4),(R Z5105 u106 106),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1782,(R Z5675 u102 102),Z1782,Z1782⟩,⟨(R u117 Z2747 117),Z6450,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u78 Z256 78),Z3884,Z7434,(R u78 Z256 78)⟩,⟨(R u32 (R u23 Z1184 23) 32),Z5322,(R u32 (R u23 Z1184 23) 32),(R u32 (R u23 Z1184 23) 32)⟩,⟨(R u112 Z2076 112),(R Z5757 u106 106),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u57 Z2928 57),Z6682,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u15 Z512 15),(R (R Z4474 u102 102) u106 106),(R Z7642 u64 64),(R u15 Z512 15)⟩,⟨Z1341,Z5422,Z1341,Z1341⟩,⟨(R Z2318 u46 46),(R (R Z5860 u124 124) u126 126),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3255,Z6915,Z3255,Z3255⟩⟩,⟨⟨(R u15 Z707 15),(R (R Z4642 u109 109) u126 126),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1497,(R Z5528 u102 102),Z1497,Z1497⟩,⟨Z2611,Z6158,Z2611,Z2611⟩,⟨Z3563,Z7050,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3786,Z7295,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1015 68),(R (R Z5138 u103 103) u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1828 4),(R Z5698 u102 102),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2780 117),Z6493,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4178 u124 124),(R Z7459 u31 31),(R u4 Z340 4)⟩,⟨(R Z1234 u96 96),(R Z5354 u102 102),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R Z5780 u106 106) u124 124),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),Z6748,(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4518 u103 103),Z7679,(R u4 Z557 4)⟩,⟨Z1379,(R Z5453 u102 102),Z1379,Z1379⟩,⟨(R u112 Z2433 112),Z5962,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3335,(R Z6937 u31 31),Z3335,Z3335⟩⟩,⟨⟨(R u112 (R u78 Z799 78) 112),Z4692,(R u112 (R u78 Z799 78) 112),(R u112 (R u78 Z799 78) 112)⟩,⟨(R u78 Z1532 78),(R Z5546 u106 106),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2663,Z6246,Z2663,Z2663⟩,⟨Z3603,Z7118,Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3828,(R Z7344 u31 31),(R u68 Z164 68)⟩,⟨Z1076,Z5159,Z1076,Z1076⟩,⟨(R u68 Z1864 68),(R (R Z5716 u103 103) u106 106),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2843 117),Z6546,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z378 68),Z4296,Z7490,(R u68 Z378 68)⟩,⟨(R u121 Z1274 121),(R Z5377 u106 106),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2219,Z5803,Z2219,Z2219⟩,⟨(R u121 Z3040 121),(R Z6820 u31 31),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨Z595,(R Z4555 u106 106),Z7720,Z595⟩,⟨(R u32 Z1399 32),(R Z5473 u109 109),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u112 (R u110 Z2495 110) 112),Z6033,(R u112 (R u110 Z2495 110) 112),(R u112 (R u110 Z2495 110) 112)⟩,⟨Z3413,Z6971,Z3413,Z3413⟩⟩,⟨⟨Z877,(R (R Z4722 u124 124) u126 126),Z877,Z877⟩,⟨(R (R u32 (R Z1630 u31 31) 32) u64 64),(R Z5565 u109 109),(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R u32 (R Z1630 u31 31) 32) u64 64)⟩,⟨Z2692,Z6306,Z2692,Z2692⟩,⟨Z3645,Z7177,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3708,(R Z7229 u31 31),(R u65 Z22 65)⟩,⟨(R u23 Z928 23),(R Z5090 u102 102),(R u23 Z928 23),(R u23 Z928 23)⟩,⟨Z1729,(R (R (R Z5661 u102 102) u103 103) u126 126),Z1729,Z1729⟩,⟨(R u53 Z2729 53),Z6402,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z208 65),Z3868,Z7420,(R u65 Z208 65)⟩,⟨(R u23 Z1130 23),(R Z5187 u124 124),(R u23 Z1130 23),(R u23 Z1130 23)⟩,⟨Z2001,(R (R Z5744 u103 103) u124 124),Z2001,Z2001⟩,⟨Z2905,(R Z6626 u64 64),Z2905,Z2905⟩⟩,⟨⟨Z440,(R Z4390 u109 109),Z7585,Z440⟩,⟨Z1328,Z5407,Z1328,Z1328⟩,⟨Z2246,(R (R Z5832 u109 109) u124 124),Z2246,Z2246⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z6900 u64 64),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u78 Z689 78),Z4604,(R Z7811 u64 64),(R u78 Z689 78)⟩,⟨Z1455,(R Z5503 u124 124),Z1455,Z1455⟩,⟨(R Z2582 u58 58),(R Z6099 u64 64),(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3528,Z7020,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3738,Z7269,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z986 4),Z5111,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1790,(R Z5679 u102 102),Z1790,Z1790⟩,⟨(R u117 Z2752 117),(R Z6458 u31 31),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z281,Z4126,Z7439,Z281⟩,⟨(R u32 (R u23 Z1191 23) 32),(R Z5328 u102 102),(R u32 (R u23 Z1191 23) 32),(R u32 (R u23 Z1191 23) 32)⟩,⟨(R u57 Z2089 57),(R (R Z5762 u106 106) u109 109),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2932 121),(R Z6706 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z529,(R Z4490 u102 102),Z7646,Z529⟩,⟨(R Z1363 u31 31),(R Z5428 u124 124),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2401,(R Z5864 u126 126),Z2401,Z2401⟩,⟨Z3259,Z6919,Z3259,Z3259⟩⟩,⟨⟨(R u15 Z714 15),(R Z4647 u109 109),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u32 Z1501 32),(R (R Z5532 u103 103) u106 106),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2623,Z6182,Z2623,Z2623⟩,⟨Z3575,Z7070,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3792,Z7304,(R u4 Z147 4)⟩,⟨(R u53 Z1032 53),(R Z5144 u103 103),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1836 4),(R (R Z5702 u102 102) u124 124),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2807 53),Z6502,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z347 4),Z4187,Z7471,(R u4 Z347 4)⟩,⟨(R u57 Z1244 57),(R (R Z5360 u102 102) u124 124),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2189,(R (R Z5784 u106 106) u126 126),Z2189,Z2189⟩,⟨(R u57 Z3002 57),Z6776,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4538 u103 103),(R Z7688 u31 31),(R u4 Z564 4)⟩,⟨Z1386,(R Z5458 u103 103),Z1386,Z1386⟩,⟨(R u112 (R u110 Z2483 110) 112),Z5978,(R u112 (R u110 Z2483 110) 112),(R u112 (R u110 Z2483 110) 112)⟩,⟨Z3351,Z6943,Z3351,Z3351⟩⟩,⟨⟨(R u1 Z819 1),(R Z4704 u126 126),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1592,(R Z5550 u106 106),Z1592,Z1592⟩,⟨Z2668,(R Z6258 u31 31),Z2668,Z2668⟩,⟨Z3616,(R Z7127 u64 64),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3832,Z7359,(R u68 Z168 68)⟩,⟨Z1090,(R Z5163 u126 126),Z1090,Z1090⟩,⟨(R u53 Z1879 53),(R Z5721 u103 103),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R Z2880 u64 64),Z6562,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4303 u124 124),Z7504,(R u1 Z389 1)⟩,⟨Z1288,(R Z5381 u106 106),Z1288,Z1288⟩,⟨Z2224,(R Z5808 u124 124),Z2224,Z2224⟩,⟨Z3062,Z6833,Z3062,Z3062⟩⟩,⟨⟨(R u15 Z615 15),(R Z4572 u106 106),(R Z7731 u64 64),(R u15 Z615 15)⟩,⟨(R u32 Z1407 32),(R Z5478 u124 124),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u112 Z2499 112),Z6050,(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨Z3420,Z6979,Z3420,Z3420⟩⟩,⟨⟨Z887,(R Z4727 u124 124),Z887,Z887⟩,⟨(R u1 Z1663 1),(R Z5575 u126 126),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2704,(R Z6314 u31 31),Z2704,Z2704⟩,⟨Z3671,Z7186,Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3716,(R Z7239 u31 31),(R u65 Z26 65)⟩,⟨(R Z964 u87 87),(R Z5094 u109 109),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨Z1738,(R (R Z5666 u102 102) u106 106),Z1738,Z1738⟩,⟨(R u53 Z2736 53),Z6418,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z218 65),Z3876,Z7424,(R u65 Z218 65)⟩,⟨(R u23 Z1139 23),(R Z5191 u124 124),(R u23 Z1139 23),(R u23 Z1139 23)⟩,⟨Z2034,(R (R Z5748 u103 103) u126 126),Z2034,Z2034⟩,⟨Z2909,Z6646,Z2909,Z2909⟩⟩,⟨⟨(R Z466 u14 14),(R Z4414 u126 126),(R Z7602 u31 31),(R Z466 u14 14)⟩,⟨Z1333,Z5411,Z1333,Z1333⟩,⟨Z2266,(R (R Z5836 u109 109) u124 124),Z2266,Z2266⟩,⟨(R Z3232 u64 64),Z6906,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u110 (R u78 Z693 78) 110),(R Z4614 u126 126),(R Z7826 u64 64),(R u110 (R u78 Z693 78) 110)⟩,⟨Z1472,(R Z5507 u124 124),Z1472,Z1472⟩,⟨Z2600,Z6114,Z2600,Z2600⟩,⟨Z3536,(R Z7026 u64 64),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3756,(R Z7277 u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z999 68),(R (R Z5127 u102 102) u103 103),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z1814 u103 103),(R (R (R Z5684 u102 102) u109 109) u124 124),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u53 Z2756 53),Z6470,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u23 (R u15 Z301 15) 23),(R Z4157 u109 109),(R Z7444 u31 31),(R u23 (R u15 Z301 15) 23)⟩,⟨(R u32 Z1200 32),(R Z5332 u109 109),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u57 Z2100 57),(R (R (R Z5766 u106 106) u109 109) u126 126),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2937 121),Z6721,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z543,(R Z4499 u102 102),(R Z7651 u64 64),Z543⟩,⟨Z1370,(R (R Z5444 u102 102) u106 106),Z1370,Z1370⟩,⟨Z2415,(R Z5868 u126 126),Z2415,Z2415⟩,⟨(R u112 Z3298 112),(R Z6923 u31 31),(R u112 Z3298 112),(R u112 Z3298 112)⟩⟩,⟨⟨(R u15 Z723 15),Z4680,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨Z1507,(R Z5537 u103 103),Z1507,Z1507⟩,⟨Z2646,Z6210,Z2646,Z2646⟩,⟨Z3589,Z7076,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3803,Z7317,(R u4 Z156 4)⟩,⟨(R u53 Z1041 53),(R Z5148 u106 106),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u68 Z1851 68),(R (R Z5706 u102 102) u124 124),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2817 53),Z6521,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4266 u102 102),Z7477,(R u68 Z361 68)⟩,⟨(R u57 Z1251 57),(R (R Z5365 u103 103) u109 109),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2195,(R (R Z5788 u106 106) u126 126),Z2195,Z2195⟩,⟨(R u57 Z3012 57),Z6787,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4546 u103 103) u126 126),(R Z7696 u64 64),(R u68 Z580 68)⟩,⟨Z1390,(R Z5463 u103 103),Z1390,Z1390⟩,⟨(R u112 Z2487 112),Z5990,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3357,Z6953,Z3357,Z3357⟩⟩,⟨⟨(R u65 Z843 65),Z4708,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R (R Z1603 u79 79) u87 87) u96 96),Z5555,(R (R (R Z1603 u79 79) u87 87) u96 96),(R (R (R Z1603 u79 79) u87 87) u96 96)⟩,⟨Z2677,Z6274,Z2677,Z2677⟩,⟨Z3621,(R Z7142 u31 31),Z3621,Z3621⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3839,(R (R Z7369 u31 31) u64 64),(R u68 Z172 68)⟩,⟨Z1103,(R Z5168 u109 109),Z1103,Z1103⟩,⟨Z1928,(R (R Z5726 u103 103) u109 109),Z1928,Z1928⟩,⟨Z2893,(R Z6577 u31 31),Z2893,Z2893⟩⟩,⟨⟨(R u1 Z398 1),Z4311,(R Z7521 u64 64),(R u1 Z398 1)⟩,⟨Z1299,(R Z5387 u124 124),Z1299,Z1299⟩,⟨Z2233,(R (R Z5814 u124 124) u126 126),Z2233,Z2233⟩,⟨(R (R Z3075 u58 58) u64 64),(R Z6847 u64 64),(R (R Z3075 u58 58) u64 64),(R (R Z3075 u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z633 78),(R (R Z4579 u106 106) u124 124),(R (R Z7740 u31 31) u64 64),(R u78 Z633 78)⟩,⟨(R u32 Z1413 32),(R Z5484 u109 109),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6062,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3460,Z6989,Z3460,Z3460⟩⟩,⟨⟨Z897,(R Z4731 u126 126),Z897,Z897⟩,⟨(R u65 Z1692 65),(R Z5582 u126 126),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2715,Z6330,Z2715,Z2715⟩,⟨Z3677,Z7192,Z3677,Z3677⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39551 ok39551)
