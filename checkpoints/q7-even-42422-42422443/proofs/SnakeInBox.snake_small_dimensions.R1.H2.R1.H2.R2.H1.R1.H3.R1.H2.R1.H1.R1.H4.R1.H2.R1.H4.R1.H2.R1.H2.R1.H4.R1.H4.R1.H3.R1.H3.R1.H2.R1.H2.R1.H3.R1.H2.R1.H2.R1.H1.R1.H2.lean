import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s24551 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 125353386082309) (lf 90117) (lf 90117)) (node (lf 1062952877964951692) (lf 131956831289446) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 114912791167120) (lf 999906878811570188) (lf 114912791167120) (lf 114912791167120)) (lf 974931)) (node (node (lf 2885787659) (lf 98965106638900) (lf 2885787659) (lf 2885787659)) (node (lf 134702591025317) (lf 963872582892437562) (lf 134702591025317) (lf 134702591025317)) (node (lf 8120901705) (lf 1153024868766679062) (lf 8120901705) (lf 8120901705)) (lf 14020088513050675347548)) (node (node (lf 10256777044238822162438) (lf 1035941170838618117) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 34638576148527) (lf 1022438071088152588) (lf 34638576148527) (lf 34638576148527)) (node (lf 1892455) (lf 999903582692556848) (lf 1892455) (lf 1892455)) (lf 3227927)) (node (node (lf 88859811120685952419553286) (lf 12080037940) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14027399367) (lf 1022435875017654328) (lf 14027399367) (lf 14027399367)) (node (lf 2056395) (lf 999913479639531588) (lf 2056395) (lf 2056395)) (lf 3277145))) (node (node (node (lf 1204359) (lf 13825515598) (lf 1204359) (lf 1204359)) (node (lf 105015240155279) (lf 981883680853508148) (lf 105015240155279) (lf 105015240155279)) (node (lf 14698569875) (lf 999890386271125518) (lf 14698569875) (lf 14698569875)) (lf 2056371)) (node (node (lf 1207006482449645572) (lf 102263641554998) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 93696104730988573316399126) (lf 1080989262411497548) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9224371956933029675210) (lf 7674674281662374150170) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 141304358953183)) (node (node (lf 12550627475) (lf 1026940570734198874) (lf 12550627475) (lf 12550627475)) (node (lf 4094107697) (lf 972858890016981012) (lf 4094107697) (lf 4094107697)) (node (lf 66527500755045) (lf 7305766438277950718008) (lf 66527500755045) (lf 66527500755045)) (lf 3244331)) (node (node (lf 7046832169) (lf 15301640246) (lf 7046832169) (lf 7046832169)) (node (lf 13893197963) (lf 1022431477373730878) (lf 13893197963) (lf 13893197963)) (node (lf 1957999) (lf 999917878491414608) (lf 1957999) (lf 1957999)) (lf 3457381))) (node (node (node (lf 1220741) (lf 1089656) (lf 1220741) (lf 1220741)) (node (lf 1369155862660497448) (lf 981883682867068980) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 1098999269854691476) (lf 999920073085517838) (lf 1098999269854691476) (lf 1098999269854691476)) (lf 16443547829)) (node (node (lf 14026940559) (lf 102263507484730) (lf 14026940559) (lf 14026940559)) (node (lf 94905178124558541550665754) (lf 1144031961552978006) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 140202699612367) (lf 1153030367264423972) (lf 140202699612367) (lf 140202699612367)) (lf 17249042672)) (node (node (lf 103364428988556) (lf 125353386246244) (lf 103364428988556) (lf 103364428988556)) (node (lf 11953940559313576148996) (lf 1022435873004388378) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 132506789404873) (lf 1153040264211398712) (lf 132506789404873) (lf 132506789404873)) (lf 3473723)) (node (node (lf 3959775267) (lf 13825065036) (lf 3959775267) (lf 3959775267)) (node (lf 44535523139599) (lf 1044959921408114758) (lf 44535523139599) (lf 44535523139599)) (lf 16040911055) (lf 3359091))) (node (node (node (lf 1384583) (lf 963865986829303854) (lf 1384583) (lf 1384583)) (node (lf 12550824083) (lf 139646433067062) (lf 12550824083) (lf 12550824083)) (node (lf 119311441649815) (lf 1153025968144105492) (lf 119311441649815) (lf 119311441649815)) (lf 66527500640313)) (node (node (lf 14161207443) (lf 125353386082380) (lf 14161207443) (lf 14161207443)) (node (lf 68723570860085) (lf 1135032458745413732) (lf 68723570860085) (lf 68723570860085)) (node (lf 1876195) (lf 1153025969352065062) (lf 1876195) (lf 1876195)) (lf 3244301)) (node (node (lf 10773348921001831055364) (lf 138547525812344) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8486430125394151096454) (lf 1022435873809694758) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 909387) (lf 1153040264479834172) (lf 909387) (lf 909387)) (lf 3342663)) (node (node (lf 12684976269) (lf 139651802185806) (lf 12684976269) (lf 12684976269)) (node (lf 8191291231262545068174) (lf 124809469722716) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 132507057660081) (lf 3416479)))) (node (node (node (node (lf 286727) (lf 12080021509) (lf 286727) (lf 286727)) (node (lf 26941189349391) (lf 138554572243056) (lf 26941189349391) (lf 26941189349391)) (node (lf 1728595) (lf 999913475881435148) (lf 1728595) (lf 1728595)) (lf 679987)) (node (node (lf 9597722763) (lf 981883683873701940) (lf 9597722763) (lf 9597722763)) (node (lf 9002839869819446395028) (lf 981886981401952314) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1794139) (lf 1153029266813255702) (lf 1794139) (lf 1794139)) (lf 114852565098911132447113276)) (node (node (lf 117657878806662) (lf 113258758340686) (lf 117657878806662) (lf 117657878806662)) (node (lf 140200551866543) (lf 1022424877082640398) (lf 140200551866543) (lf 140200551866543)) (node (lf 108203214782563847118798886) (lf 999913478297354288) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3162395)) (node (node (lf 783718705347707014) (lf 117659824472116) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 14564270277) (lf 122058139525176) (lf 14564270277) (lf 14564270277)) (node (lf 7584194661) (lf 1153049061109858372) (lf 7584194661) (lf 7584194661)) (lf 3440987))) (node (node (node (lf 1335435) (lf 14630469637) (lf 1335435) (lf 1335435)) (node (lf 105015105872015) (lf 963869282075770932) (lf 105015105872015) (lf 105015105872015)) (node (lf 14832787653) (lf 7231952417295469838350) (lf 14832787653) (lf 14832787653)) (lf 9224480056518695862450)) (node (node (lf 1171471) (lf 117656804573238) (lf 1171471) (lf 1171471)) (node (lf 3825655849) (lf 138546787582028) (lf 3825655849) (lf 3825655849)) (node (lf 9224371956382669815962) (lf 999913476820959258) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 140203773386943)) (node (node (lf 14698373275) (lf 1080983766262743130) (lf 14698373275) (lf 14698373275)) (node (lf 1441185969646010416) (lf 1022424877619511318) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 62129454243881) (lf 8560145035292481929272) (lf 62129454243881) (lf 62129454243881)) (lf 3391797)) (node (node (lf 12416524455) (lf 16912449590) (lf 12416524455) (lf 12416524455)) (node (lf 44535388921869) (lf 140754334236734) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584210991) (lf 8560280156475442823248) (lf 7584210991) (lf 7584210991)) (lf 3457383))) (node (node (node (lf 122887) (lf 16912449543) (lf 122887) (lf 122887)) (node (lf 16174686353) (lf 8855464075059188760628) (lf 16174686353) (lf 16174686353)) (node (lf 1761367) (lf 6789140490831622602772) (lf 1761367) (lf 1761367)) (lf 8121147495)) (node (node (lf 1204243) (lf 1026922978548154426) (lf 1204243) (lf 1204243)) (node (lf 105016045559979) (lf 9298185953719744233562) (lf 105016045559979) (lf 105016045559979)) (node (lf 139652943790294) (lf 6789194543922755797030) (lf 139652943790294) (lf 139652943790294)) (lf 3416479)) (node (node (lf 120958896734348) (lf 1080990361923141637) (lf 120958896734348) (lf 120958896734348)) (node (lf 47834058006599) (lf 1022420480512458788) (lf 47834058006599) (lf 47834058006599)) (node (lf 1080992019110461640) (lf 140752388030520) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3375425)) (node (node (lf 1400995) (lf 15435874380) (lf 1400995) (lf 1400995)) (node (lf 114912858300615) (lf 1022438075651555408) (lf 114912858300615) (lf 114912858300615)) (lf 16040714415) (lf 3539315))) (node (node (node (lf 1384581) (lf 1035923578652311557) (lf 1384581) (lf 1384581)) (node (lf 33538930286613) (lf 119854821228598) (lf 33538930286613) (lf 33538930286613)) (node (lf 135804653068487) (lf 1153035863748902932) (lf 135804653068487) (lf 135804653068487)) (lf 13872496543862660726840)) (node (node (lf 1220629) (lf 131950455947340) (lf 1220629) (lf 1220629)) (node (lf 1548475) (lf 1135033558257041510) (lf 1548475) (lf 1548475)) (node (lf 1876069) (lf 1153040263003439142) (lf 1876069) (lf 1876069)) (lf 3162383)) (node (node (lf 125906229436579) (lf 1144052852877934716) (lf 125906229436579) (lf 125906229436579)) (node (lf 1646665) (lf 1022418282294476848) (lf 1646665) (lf 1646665)) (node (lf 614443) (lf 1153049060572987452) (lf 614443) (lf 614443)) (lf 3490125)) (node (node (lf 12685025421) (lf 131955757547606) (lf 12685025421) (lf 12685025421)) (node (lf 8781650092016033906830) (lf 17181728990) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 141303419117745) (lf 3539325)))) (node (node (node (node (lf 548875) (lf 442373) (lf 548875) (lf 548875)) (node (lf 34637770743823) (lf 139654889193596) (lf 34637770743823) (lf 34637770743823)) (node (lf 1761491) (lf 140752387670028) (lf 1761491) (lf 1761491)) (lf 2007251)) (node (node (lf 10403045515) (lf 1035926879268028468) (lf 10403045515) (lf 10403045515)) (node (lf 34638441930791) (lf 9371972912422530613306) (lf 34638441930791) (lf 34638441930791)) (node (lf 104576584816600607743361050) (lf 1153035863883120662) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 9445872513900345000124)) (node (node (lf 12416393365) (lf 1026938371845161046) (lf 12416393365) (lf 12416393365)) (node (lf 139650796044462) (lf 140754333843470) (lf 139650796044462) (lf 139650796044462)) (node (lf 135805189808295) (lf 1153042462697816112) (lf 135805189808295) (lf 135805189808295)) (lf 3195173)) (node (node (lf 2751782949) (lf 12080578612) (lf 2751782949) (lf 2751782949)) (node (lf 15638143177) (lf 140749837393976) (lf 15638143177) (lf 15638143177)) (node (lf 7315693645) (lf 1153035867104346182) (lf 7315693645) (lf 7315693645)) (lf 3318163))) (node (node (node (lf 1597603) (lf 15301640197) (lf 1597603) (lf 1597603)) (node (lf 8781505959783715651750) (lf 1080962874132234292) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14832836757) (lf 7010609502809062080526) (lf 14832836757) (lf 14832836757)) (lf 8121131061)) (node (node (lf 1216014783430647814) (lf 131950321729590) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 101716906541208) (lf 981902374564741206) (lf 101716906541208) (lf 101716906541208)) (node (lf 68725718605901) (lf 1153012775078117412) (lf 68725718605901) (lf 68725718605901)) (lf 9445881521099197104318)) (node (node (lf 14832328853) (lf 1144034161046044762) (lf 14832328853) (lf 14832328853)) (node (lf 5033746499) (lf 1022438071759241238) (lf 5033746499) (lf 5033746499)) (node (lf 62129454227529) (lf 1153029269094957112) (lf 62129454227529) (lf 62129454227529)) (lf 3408183)) (node (node (lf 15637749925) (lf 117660227125306) (lf 15637749925) (lf 15637749925)) (node (lf 51132727140365) (lf 1022438074846249028) (lf 51132727140365) (lf 51132727140365)) (node (lf 8523735119) (lf 999920078051573848) (lf 8523735119) (lf 8523735119)) (lf 3391851))) (node (node (node (lf 1171591) (lf 810743599364210734) (lf 1171591) (lf 1171591)) (node (lf 3959857203) (lf 1080962874669400116) (lf 3959857203) (lf 3959857203)) (node (lf 47834326425623) (lf 7010591491709087449108) (lf 47834326425623) (lf 47834326425623)) (lf 8523800663)) (node (node (lf 1812127763) (lf 1135009369605242938) (lf 1812127763) (lf 1812127763)) (node (lf 9224227824150620029098) (lf 9372026973210245202010) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 761945) (lf 7305739406784581795878) (lf 761945) (lf 761945)) (lf 3178761)) (node (node (lf 11208532131) (lf 1135033558861054054) (lf 11208532131) (lf 11208532131)) (node (lf 98530627489893313900199942) (lf 140752723410980) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1080992019110232232) (lf 1153029269363392572) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3178821)) (node (node (lf 11745452171) (lf 17046683724) (lf 11745452171) (lf 11745452171)) (node (lf 114912858267791) (lf 140751447810128) (lf 114912858267791) (lf 114912858267791)) (lf 13577312605488510992432) (lf 3424633))) (node (node (node (lf 1646737) (lf 1080959577141149742) (lf 1646737) (lf 1646737)) (node (lf 93091568025198314593337364) (lf 125352379449398) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9076798002144061571270) (lf 1153049057888632852) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1007707)) (node (node (lf 1220755) (lf 138547391594572) (lf 1220755) (lf 1220755)) (node (lf 2072765) (lf 1022398488668962828) (lf 2072765) (lf 2072765)) (node (lf 107598678076771388835266596) (lf 7010591507102250238000) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3178773)) (node (node (lf 1368103) (lf 11677564974) (lf 1368103) (lf 1368103)) (node (lf 7047028807) (lf 1022438073504071728) (lf 7047028807) (lf 7047028807)) (node (lf 1941707) (lf 999913479236878398) (lf 1941707) (lf 1941707)) (lf 3178833)) (node (node (lf 15906349221) (lf 131956025983066) (lf 15906349221) (lf 15906349221)) (node (lf 7583965263) (lf 1153002877862707212) (lf 7583965263) (lf 7583965263)) (lf 9445818464107209818288) (lf 3441023)))) (node (node (node (node (lf 1138821) (lf 12483338298) (lf 1138821) (lf 1138821)) (node (lf 91277957943850287122169870) (lf 981880384332185646) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14698602707) (lf 1153003977508569102) (lf 14698602707) (lf 14698602707)) (lf 2023635)) (node (node (lf 13624369291) (lf 1135006071070359604) (lf 13624369291) (lf 13624369291)) (node (lf 34638307581975) (lf 1026940568519524428) (lf 34638307581975) (lf 34638307581975)) (node (lf 121510733373595) (lf 6789194537325686030362) (lf 121510733373595) (lf 121510733373595)) (lf 1720444884832141422)) (node (node (lf 50031738707987) (lf 1135024762902249558) (lf 50031738707987) (lf 50031738707987)) (node (lf 516157) (lf 1022420479438716948) (lf 516157) (lf 516157)) (node (lf 9076843046387410583718) (lf 7674692312553558081592) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3162407)) (node (node (lf 3288670245) (lf 622646) (lf 3288670245) (lf 3288670245)) (node (lf 6107553867) (lf 140750105632828) (lf 6107553867) (lf 6107553867)) (node (lf 1974509) (lf 8560280150977884684358) (lf 1974509) (lf 1974509)) (lf 3490145))) (node (node (node (lf 172037) (lf 15436128358) (lf 172037) (lf 172037)) (node (lf 8781505959233624260750) (lf 8043744285419708792884) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14832672917) (lf 8117504219226196017166) (lf 14832672917) (lf 14832672917)) (lf 16980549861)) (node (node (lf 7600842263877932630150) (lf 9060679734) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12416516248) (lf 9371972927815693402198) (lf 12416516248) (lf 12416516248)) (node (lf 16980353243) (lf 8560118002699601379364) (lf 16980353243) (lf 16980353243)) (lf 141304291885296)) (node (node (lf 12684796045) (lf 1080989263820882020) (lf 12684796045) (lf 12684796045)) (node (lf 14161633475) (lf 1022408385213284378) (lf 14161633475) (lf 14161633475)) (node (lf 66528037642313) (lf 8117504242315940200504) (lf 66528037642313) (lf 66528037642313)) (lf 3522871)) (node (node (lf 1400875) (lf 131953878499386) (lf 1400875) (lf 1400875)) (node (lf 100344827939109294114947084) (lf 1022431477910601798) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 17114734831) (lf 1153049062452035672) (lf 17114734831) (lf 17114734831)) (lf 3408241))) (node (node (node (lf 598057) (lf 95666571935790) (lf 598057) (lf 598057)) (node (lf 12550840499) (lf 102262634922038) (lf 12550840499) (lf 12550840499)) (node (lf 12618104419557713690646) (lf 7010609506107596963860) (lf 12618104419557713690646) (lf 12618104419557713690646)) (lf 7986667575)) (node (node (lf 10134659219) (lf 113258757996620) (lf 10134659219) (lf 10134659219)) (node (lf 9224227823600260169882) (lf 1035953266674679908) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 827491) (lf 7010609516003201613862) (lf 827491) (lf 827491)) (lf 3293449)) (node (node (lf 1351717) (lf 1135039056553410672) (lf 1351717) (lf 1351717)) (node (lf 118211393151171) (lf 1022420480646676518) (lf 118211393151171) (lf 118211393151171)) (node (lf 1007725) (lf 999913479102660668) (lf 1007725) (lf 1007725)) (lf 3342661)) (node (node (lf 12685025451) (lf 126457662455886) (lf 12685025451) (lf 12685025451)) (node (lf 122609439694991) (lf 122060287008856) (lf 122609439694991) (lf 122609439694991)) (lf 141303419363537) (lf 3187075))) (node (node (node (lf 7379454317793767374980) (lf 1135002772669693998) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 103915996995733) (lf 1144052852273938486) (lf 103915996995733) (lf 103915996995733)) (node (lf 9076798002144061472918) (lf 6789194535126662774806) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 2056411)) (node (node (lf 1482901) (lf 963883578881130574) (lf 1482901) (lf 1482901)) (node (lf 8523341883) (lf 1022418279878557708) (lf 8523341883) (lf 8523341883)) (node (lf 9003074085041039229092) (lf 1153022671488221232) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3293461)) (node (node (lf 56628540203047) (lf 131953073193006) (lf 56628540203047) (lf 56628540203047)) (node (lf 5973352521) (lf 1022420481854636088) (lf 5973352521) (lf 5973352521)) (node (lf 1958091) (lf 999920076306743358) (lf 1958091) (lf 1958091)) (lf 3359063)) (node (node (lf 1062952877965000868) (lf 126459138850916) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 7583965257) (lf 8560117989505461846028) (lf 7583965257) (lf 7583965257)) (lf 958563) (lf 1105925))))) (node (node (node (node (node (lf 155653) (lf 126452897726469) (lf 155653) (lf 155653)) (node (lf 1433647) (lf 15436021862) (lf 1433647) (lf 1433647)) (node (lf 131955422773392) (lf 1153029266142167052) (lf 131955422773392) (lf 131955422773392)) (lf 974899)) (node (node (lf 5033271307) (lf 837768495663366196) (lf 5033271307) (lf 5033271307)) (node (lf 6936804533563976614036) (lf 9298122885732774887482) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1549304248486510664) (lf 7674701301061115166742) (lf 1549304248486510664) (lf 1549304248486510664)) (lf 14020088513050675347516)) (node (node (lf 83573018345606) (lf 1035941173053407310) (lf 83573018345606) (lf 83573018345606)) (node (lf 69823216705591) (lf 124809469067276) (lf 69823216705591) (lf 69823216705591)) (node (lf 61029942616103) (lf 1153025970023153712) (lf 61029942616103) (lf 61029942616103)) (lf 3277079)) (node (node (lf 88859811120685952352403462) (lf 102266661453876) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14564270279) (lf 990893079735795768) (lf 14564270279) (lf 14564270279)) (node (lf 1663147) (lf 1153035866970128452) (lf 1663147) (lf 1663147)) (lf 3342681))) (node (node (node (lf 1335431) (lf 13825531982) (lf 1335431) (lf 1335431)) (node (lf 131404458762415) (lf 1135006070465806388) (lf 131404458762415) (lf 131404458762415)) (node (lf 14832836819) (lf 1153012773601722382) (lf 14832836819) (lf 14832836819)) (lf 1859795)) (node (node (lf 147339658502148) (lf 8926101558) (lf 147339658502148) (lf 147339658502148)) (node (lf 1515577) (lf 125352379449420) (lf 1515577) (lf 1515577)) (node (lf 9224371956933029675162) (lf 1153022670011826202) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 141304358953151)) (node (node (lf 14698111123) (lf 1026940570868416602) (lf 14698111123) (lf 14698111123)) (node (lf 499769) (lf 1022435872601735188) (lf 499769) (lf 499769)) (node (lf 57731273498665) (lf 7674701319752812838968) (lf 57731273498665) (lf 57731273498665)) (lf 3457327)) (node (node (lf 7046897705) (lf 15435874358) (lf 7046897705) (lf 7046897705)) (node (lf 14698504387) (lf 1022435875420307518) (lf 14698504387) (lf 14698504387)) (node (lf 7584211047) (lf 8560262142076933308496) (lf 7584211047) (lf 7584211047)) (lf 3359079))) (node (node (node (lf 1351813) (lf 1106040) (lf 1351813) (lf 1351813)) (node (lf 16174686383) (lf 9298140896832749518900) (lf 16174686383) (lf 16174686383)) (node (lf 1098997070428668052) (lf 1153042460416114702) (lf 1098997070428668052) (lf 1098997070428668052)) (lf 2007221)) (node (node (lf 11879456909) (lf 102263641702458) (lf 11879456909) (lf 11879456909)) (node (lf 94905178124558541550600218) (lf 9372081014206750490710) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 140202699579599) (lf 1153035864822644772) (lf 140202699579599) (lf 140202699579599)) (lf 3260675)) (node (node (lf 120956615032972) (lf 1135032459349426276) (lf 120956615032972) (lf 120956615032972)) (node (lf 15369543875) (lf 140752723329050) (lf 15369543875) (lf 15369543875)) (node (lf 132506789404841) (lf 8560280143281303289912) (lf 132506789404841) (lf 132506789404841)) (lf 3506491)) (node (node (lf 3959775243) (lf 14362001484) (lf 3959775243) (lf 3959775243)) (node (lf 44535523106831) (lf 140750776721478) (lf 44535523106831) (lf 44535523106831)) (lf 16040911023) (lf 3391859))) (node (node (node (lf 1646727) (lf 981880385204600878) (lf 1646727) (lf 1646727)) (node (lf 837768498751226002) (lf 1135024762163740726) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 135804250415255) (lf 7969876226739257507860) (lf 135804250415255) (lf 135804250415255)) (lf 13872496543863466164312)) (node (node (lf 12013756563) (lf 126450682920965) (lf 12013756563) (lf 12013756563)) (node (lf 8389107765) (lf 1144039658134372452) (lf 8389107765) (lf 8389107765)) (node (lf 1892579) (lf 1153030367398641702) (lf 1892579) (lf 1892579)) (lf 3260685)) (node (node (lf 10773348927599102173188) (lf 139646903238776) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 8486466154191170060422) (lf 1022438072832983078) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 909355) (lf 999920076172525628) (lf 909355) (lf 909355)) (lf 3375437)) (node (node (lf 12685025445) (lf 119861129461846) (lf 12685025445) (lf 12685025445)) (node (lf 8781587041621250719886) (lf 1044959922884509788) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 141303419314385) (lf 3441021)))) (node (node (node (node (lf 548871) (lf 12080685108) (lf 548871) (lf 548871)) (node (lf 26941189316623) (lf 139654083887216) (lf 26941189316623) (lf 26941189316623)) (node (lf 6107619411) (lf 1153035863212032012) (lf 6107619411) (lf 6107619411)) (lf 111830139851395718072385586)) (node (node (lf 10403029131) (lf 1026919680013271092) (lf 10403029131) (lf 10403029131)) (node (lf 9002857884217955877012) (lf 9298140900131284402234) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12765696388745191374922) (lf 999907978994302998) (lf 12765696388745191374922) (lf 12765696388745191374922)) (lf 141304224522429)) (node (node (lf 10268893333) (lf 1135020364855738446) (lf 10268893333) (lf 10268893333)) (node (lf 12819316910) (lf 1022425976594284558) (lf 12819316910) (lf 12819316910)) (node (lf 108203214782563297027211302) (lf 1153035865627951152) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3244315)) (node (node (lf 8486285992611741450374) (lf 119858847760436) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15638012101) (lf 1044959920468590648) (lf 15638012101) (lf 15638012101)) (node (lf 8389533805) (lf 7969930297422576746566) (lf 8389533805) (lf 8389533805)) (lf 3473755))) (node (node (node (lf 1597579) (lf 14630821978) (lf 1597579) (lf 1597579)) (node (lf 131403384938639) (lf 981883680853688372) (lf 131403384938639) (lf 131403384938639)) (node (lf 14832787605) (lf 999900281875922958) (lf 14832787605) (lf 14832787605)) (lf 2007157)) (node (node (lf 1215997189164187654) (lf 125353251864630) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 8120639543) (lf 9298140911126400680014) (lf 8120639543) (lf 8120639543)) (node (lf 1810525) (lf 1153035864151556122) (lf 1810525) (lf 1810525)) (lf 9445881521099734106334)) (node (node (lf 981886983751221386) (lf 119855693889626) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1597507) (lf 1022425977131155478) (lf 1597507) (lf 1597507)) (node (lf 66527500755017) (lf 1153025970560024632) (lf 66527500755017) (lf 66527500755017)) (lf 3424565)) (node (node (lf 15637749927) (lf 17046683702) (lf 15637749927) (lf 15637749927)) (node (lf 42336231399437) (lf 1022425980218163268) (lf 42336231399437) (lf 42336231399437)) (node (lf 8523735143) (lf 1153042464845299792) (lf 8523735143) (lf 8523735143)) (lf 3539303))) (node (node (node (lf 188423) (lf 16912539772) (lf 188423) (lf 188423)) (node (lf 1080961229026295952) (lf 1026919679140855860) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 48934106587207) (lf 8560027921910960783380) (lf 48934106587207) (lf 48934106587207)) (lf 8121147479)) (node (node (lf 1543675923) (lf 1080966174076698682) (lf 1543675923) (lf 1543675923)) (node (lf 105016045559963) (lf 9371972930014716657754) (lf 105016045559963) (lf 105016045559963)) (node (lf 139652943790286) (lf 8560081975002093977638) (lf 139652943790286) (lf 139652943790286)) (lf 3514795)) (node (node (lf 1335331) (lf 1080990363466727526) (lf 1335331) (lf 1335331)) (node (lf 56630151028807) (lf 1022424878559035428) (lf 56630151028807) (lf 56630151028807)) (node (lf 1080992019110461608) (lf 1153049060304551992) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3408193)) (node (node (lf 1532075) (lf 16107044940) (lf 1532075) (lf 1532075)) (node (lf 122609573945547) (lf 124809469624400) (lf 122609573945547) (lf 122609573945547)) (lf 1974385) (lf 3252619))) (node (node (node (lf 1646725) (lf 1035923580733145134) (lf 1646725) (lf 1646725)) (node (lf 31339638464533) (lf 1135026961187029046) (lf 31339638464533) (lf 31339638464533)) (node (lf 122609976533143) (lf 1153040261795479572) (lf 122609976533143) (lf 122609976533143)) (lf 13872496542763149099064)) (node (node (lf 151734014066692) (lf 8926462028) (lf 151734014066692) (lf 151734014066692)) (node (lf 16980091067) (lf 1135039055815180400) (lf 16980091067) (lf 16980091067)) (node (lf 57731139018789) (lf 140752387883046) (lf 57731139018789) (lf 57731139018789)) (lf 3211535)) (node (node (lf 12148088997) (lf 98967723868206) (lf 12148088997) (lf 12148088997)) (node (lf 4899528773) (lf 1022420481317765168) (lf 4899528773) (lf 4899528773)) (node (lf 109412288176133264657432618) (lf 1153029269497610302) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3408207)) (node (node (lf 15906349233) (lf 14362280022) (lf 15906349233) (lf 15906349233)) (node (lf 1712209) (lf 140753059471464) (lf 1712209) (lf 1712209)) (lf 9445818464107210014928) (lf 3359103)))) (node (node (node (node (lf 286739) (lf 1089590) (lf 286739) (lf 286739)) (node (lf 34637770711055) (lf 810743595539005486) (lf 34637770711055) (lf 34637770711055)) (node (lf 1794259) (lf 1153049057351761932) (lf 1794259) (lf 1794259)) (lf 2007219)) (node (node (lf 11476787339) (lf 1080962875541815348) (lf 11476787339) (lf 11476787339)) (node (lf 34638441930775) (lf 117655797940300) (lf 34638441930775) (lf 34638441930775)) (node (lf 122610379350227) (lf 1153040261929697302) (lf 122610379350227) (lf 122610379350227)) (lf 9445872513899808129212)) (node (node (lf 14563877013) (lf 1035945571099918422) (lf 14563877013) (lf 14563877013)) (node (lf 17047216302) (lf 1022407285298987028) (lf 17047216302) (lf 17047216302)) (node (lf 9076870068535266394310) (lf 140752387964976) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3227941)) (node (node (lf 3288670247) (lf 138550545711156) (lf 3288670247) (lf 3288670247)) (node (lf 1663051) (lf 1022421581634715708) (lf 1663051) (lf 1663051)) (node (lf 8389501005) (lf 999917877820325958) (lf 8389501005) (lf 8389501005)) (lf 3375457))) (node (node (node (lf 7158066364012550996100) (lf 15301910628) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8781442908838841073806) (lf 98964100186164) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16443449541) (lf 1153024868229808142) (lf 16443449541) (lf 16443449541)) (lf 8389566565)) (node (node (lf 113811198713999) (lf 131950455947318) (lf 113811198713999) (lf 113811198713999)) (node (lf 12416614568) (lf 9298140915524447191126) (lf 12416614568) (lf 12416614568)) (node (lf 8389369933) (lf 6789194542823244169252) (lf 8389369933) (lf 8389369933)) (lf 9408965512754617893054)) (node (node (lf 12684845197) (lf 1144034161180262490) (lf 12684845197) (lf 12684845197)) (node (lf 13356277955) (lf 124809469149206) (lf 13356277955) (lf 13356277955)) (node (lf 62129454227497) (lf 999907981276004408) (lf 62129454227497) (lf 62129454227497)) (lf 3424567)) (node (node (lf 12416589993) (lf 119859250413626) (lf 12416589993) (lf 12416589993)) (node (lf 51132458639373) (lf 124809469526084) (lf 51132458639373) (lf 51132458639373)) (node (lf 8523735087) (lf 8560280160873489334360) (lf 8523735087) (lf 8523735087)) (lf 3457387))) (node (node (node (lf 1237127) (lf 95666571755566) (lf 1237127) (lf 1237127)) (node (lf 3557187603) (lf 1135006070466347060) (lf 3557187603) (lf 3557187603)) (node (lf 12618104419557713788998) (lf 7674674278363839266836) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 8523800631)) (node (node (lf 3422740499) (lf 1135009369739460666) (lf 3422740499) (lf 3422740499)) (node (lf 9224227824150620029082) (lf 1135026961187274842) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 761937) (lf 7674674288259443916838) (lf 761937) (lf 761937)) (lf 3211529)) (node (node (lf 12013838499) (lf 1135033558995271782) (lf 12013838499) (lf 12013838499)) (node (lf 98531217785703672605851654) (lf 1022413883576811558) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1080992018976014504) (lf 8560181066288524214332) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3195205)) (node (node (lf 12550758563) (lf 117661569302606) (lf 12550758563) (lf 12550758563)) (node (lf 122609573945487) (lf 140752723771472) (lf 122609573945487) (lf 122609573945487)) (lf 13577312605488510795824) (lf 3449251))) (node (node (node (lf 1384601) (lf 95666438078510) (lf 1384601) (lf 1384601)) (node (lf 93091568025196665124454420) (lf 126451891093558) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 8191327264458147414166) (lf 6789149499130388987926) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 1007675)) (node (node (lf 12147925139) (lf 138547525812300) (lf 12147925139) (lf 12147925139)) (node (lf 1564735) (lf 1022401787203895308) (lf 1564735) (lf 1564735)) (node (lf 130307766132901) (lf 8117396151526836600880) (lf 130307766132901) (lf 130307766132901)) (lf 3195157)) (node (node (lf 30239724216359) (lf 117659421818926) (lf 30239724216359) (lf 30239724216359)) (node (lf 5436416069) (lf 1044959919931719728) (lf 5436416069) (lf 5436416069)) (node (lf 1941675) (lf 1153035866567475262) (lf 1941675) (lf 1941675)) (lf 3211601)) (node (node (lf 15906152589) (lf 14630715482) (lf 15906152589) (lf 15906152589)) (node (lf 5436448841) (lf 1153018271025725452) (lf 5436448841) (lf 5436448841)) (lf 9445818464106941382832) (lf 3473791)))) (node (node (node (node (lf 1204357) (lf 12483354682) (lf 1204357) (lf 1204357)) (node (lf 97318524510351) (lf 9298140893534214635566) (lf 97318524510351) (lf 97318524510351)) (node (lf 14430134467) (lf 1153006176531857422) (lf 14430134467) (lf 14430134467)) (lf 2023603)) (node (node (lf 7453250302387237781643) (lf 1135006071204577332) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 93696104730989123407855654) (lf 1080983764853276748) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 122610245066955) (lf 7010555466210603302938) (lf 122610245066955) (lf 122610245066955)) (lf 14093884496544902529086)) (node (node (lf 50031738707979) (lf 1144031961552699397) (lf 50031738707979) (lf 50031738707979)) (node (lf 4228325425) (lf 882786897469407252) (lf 4228325425) (lf 4228325425)) (node (lf 9076870067985174806694) (lf 999902483717783608) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3227943)) (node (node (lf 3825541157) (lf 13825065014) (lf 3825541157) (lf 3825541157)) (node (lf 6107521091) (lf 140752723607612) (lf 6107521091) (lf 6107521091)) (node (lf 16980484325) (lf 1153042464174211142) (lf 16980484325) (lf 16980484325)) (lf 3514795))) (node (node (node (lf 303109) (lf 15436144742) (lf 303109) (lf 303109)) (node (lf 1450033) (lf 963869284357554228) (lf 1450033) (lf 1450033)) (node (lf 16443285653) (lf 1153035863346249742) (lf 16443285653) (lf 16443285653)) (lf 2072821)) (node (node (lf 927837190414786694) (lf 138547391594550) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 101716906541208) (lf 9298194958719975735382) (lf 101716906541208) (lf 101716906541208)) (node (lf 2072797) (lf 1153024869706203172) (lf 2072797) (lf 2072797)) (lf 17249059068)) (node (node (lf 14832279693) (lf 1080989263955099748) (lf 14832279693) (lf 14832279693)) (node (lf 8338874188302428700867) (lf 1022424877887946778) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 66528037642281) (lf 999913478834225208) (lf 66528037642281) (lf 66528037642281)) (lf 3359035)) (node (node (lf 3154468899) (lf 12483231802) (lf 3154468899) (lf 3154468899)) (node (lf 100344827939107644646129676) (lf 1022435875957178438) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16175194319) (lf 140752388325468) (lf 16175194319) (lf 16175194319)) (lf 3441009))) (node (node (node (lf 1188989886728814596) (lf 927837189676056622) (lf 1188989886728814596) (lf 1188989886728814596)) (node (lf 12148170915) (lf 1135009369000722486) (lf 12148170915) (lf 12148170915)) (node (lf 119311441748119) (lf 7674692292762348781588) (lf 119311441748119) (lf 119311441748119)) (lf 17114783975)) (node (node (lf 10403094675) (lf 119855693643852) (lf 10403094675) (lf 10403094675)) (node (lf 1548349) (lf 9298194966416557129828) (lf 1548349) (lf 1548349)) (node (lf 843875) (lf 1153024869840420902) (lf 843875) (lf 843875)) (lf 3326217)) (node (node (lf 55528894275619) (lf 1144046255673950320) (lf 55528894275619) (lf 55528894275619)) (node (lf 127008023044291) (lf 1022424878693253158) (lf 127008023044291) (lf 127008023044291)) (node (lf 893003) (lf 8560226102284798001212) (lf 893003) (lf 893003)) (lf 3162439)) (node (node (lf 11879669901) (lf 131955220676686) (lf 11879669901) (lf 11879669901)) (node (lf 122609439662223) (lf 124809469689944) (lf 122609439662223) (lf 122609439662223)) (lf 132507191877809) (lf 3219847))) (node (node (node (lf 1138699) (lf 1144009971790233646) (lf 1138699) (lf 1138699)) (node (lf 103916265447589) (lf 102262635069498) (lf 103916265447589) (lf 103916265447589)) (node (lf 9076798001593970114710) (lf 1153018271696814102) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2056379)) (node (node (lf 1237015) (lf 963883579015348302) (lf 1237015) (lf 1237015)) (node (lf 4228309039) (lf 1022424876948422668) (lf 4228309039) (lf 4228309039)) (node (lf 8707908163813707907236) (lf 7010609521500759752752) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3326229)) (node (node (lf 88858040197222780681601030) (lf 11677925422) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7047094345) (lf 1022421581366280248) (lf 7047094345) (lf 7047094345)) (node (lf 1958059) (lf 1153042463637340222) (lf 1958059) (lf 1958059)) (lf 3424599)) (node (node (lf 1062946280492531852) (lf 15301804132) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 12396716465226540220488) (lf 1153022669072302092) (lf 12396716465226540220488) (lf 12396716465226540220488)) (lf 958547) (lf 9060139013))))) (node (node (node (node (node (lf 90119) (lf 11678031918) (lf 90119) (lf 90119)) (node (lf 26941189349415) (lf 138553901154406) (lf 26941189349415) (lf 26941189349415)) (node (lf 1080978823360086160) (lf 1153030365653811212) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 811091)) (node (node (lf 1812062219) (lf 837768495797583924) (lf 1812062219) (lf 1812062219)) (node (lf 9002857885867424759972) (lf 9371909862027747311674) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14564384969) (lf 999903580947726358) (lf 14564384969) (lf 14564384969)) (lf 14020088513050675216444)) (node (node (lf 963853893275631750) (lf 1080977169327194190) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 69823216705583) (lf 1044959917515800588) (lf 69823216705583) (lf 69823216705583)) (node (lf 57731273252903) (lf 1153029268558086192) (lf 57731273252903) (lf 57731273252903)) (lf 3293463)) (node (node (lf 127005338443943) (lf 12080218164) (lf 127005338443943) (lf 127005338443943)) (node (lf 15638012103) (lf 1022438074040942648) (lf 15638012103) (lf 15638012103)) (node (lf 9224444023323630321834) (lf 1153042464039993412) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3359067))) (node (node (node (lf 1597575) (lf 14362386518) (lf 1597575) (lf 1597575)) (node (lf 131403519221903) (lf 837768491838160948) (lf 131403519221903) (lf 131403519221903)) (node (lf 14564352197) (lf 1153018271159943182) (lf 14564352197) (lf 14564352197)) (lf 1859763)) (node (node (lf 1155211) (lf 9060319286) (lf 1155211) (lf 1155211)) (node (lf 3825655861) (lf 1135032458745249868) (lf 3825655861) (lf 3825655861)) (node (lf 9224371956933029609626) (lf 1153024869035114522) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 141304358756543)) (node (node (lf 12550627467) (lf 1035947767908483077) (lf 12550627467) (lf 12550627467)) (node (lf 499761) (lf 140752723279892) (lf 499761) (lf 499761)) (node (lf 66528037642343) (lf 8117423177522647384120) (lf 66528037642343) (lf 66528037642343)) (lf 3522863)) (node (node (lf 11342766245) (lf 16107044918) (lf 11342766245) (lf 11342766245)) (node (lf 14698504331) (lf 140750239850558) (lf 14698504331) (lf 14698504331)) (node (lf 8523751535) (lf 1153040265822011472) (lf 8523751535) (lf 8523751535)) (lf 3408231))) (node (node (node (lf 1613957) (lf 16912449541) (lf 1613957) (lf 1613957)) (node (lf 132503030849705) (lf 9371927873127721943092) (lf 132503030849705) (lf 132503030849705)) (node (lf 1098999269451923604) (lf 140752387686414) (lf 1098999269451923604) (lf 1098999269451923604)) (lf 2023543)) (node (node (lf 14026940557) (lf 927843786880041018) (lf 14026940557) (lf 14026940557)) (node (lf 94905178124557991190806554) (lf 8855464095949909688410) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1144036915530088654) (lf 140752387866660) (lf 1144036915530088654) (lf 1144036915530088654)) (lf 3293443)) (node (node (lf 120958896783508) (lf 1144039658604183652) (lf 120958896783508) (lf 120958896783508)) (node (lf 1026930679425286276) (lf 1022408385884373028) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 132506789388489) (lf 1153042463234687032) (lf 132506789388489) (lf 132506789388489)) (lf 3522875)) (node (node (lf 10994520702000933650442) (lf 14630469708) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 12322920481182758551622) (lf 140752723689542) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 17114718415) (lf 3424627))) (node (node (node (lf 1187973) (lf 981880385338818606) (lf 1187973) (lf 1187973)) (node (lf 1482805) (lf 1144031961552699446) (lf 1482805) (lf 1482805)) (node (lf 122609976631495) (lf 1153029266679037972) (lf 122609976631495) (lf 122609976631495)) (lf 13872496543863466164280)) (node (node (lf 14161240211) (lf 126452897726540) (lf 14161240211) (lf 14161240211)) (node (lf 12685107381) (lf 9372081021903331885156) (lf 12685107381) (lf 12685107381)) (node (lf 1859779) (lf 999913477626265638) (lf 1859779) (lf 1859779)) (lf 3293453)) (node (node (lf 12148056227) (lf 139647037456504) (lf 12148056227) (lf 12148056227)) (node (lf 8486466157489772093574) (lf 1044959919260631078) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 811083) (lf 1153042463503122492) (lf 811083) (lf 811083)) (lf 3440973)) (node (node (lf 11879620749) (lf 125358687682646) (lf 11879620749) (lf 11879620749)) (node (lf 8781650092566125297806) (lf 140752723869788) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 141303419314353) (lf 3473789)))) (node (node (node (node (lf 155659) (lf 12080021511) (lf 155659) (lf 155659)) (node (lf 61026184060967) (lf 16912449656) (lf 61026184060967) (lf 61026184060967)) (node (lf 6107586627) (lf 1153040261258608652) (lf 6107586627) (lf 6107586627)) (lf 2023669)) (node (node (lf 11476770955) (lf 1026919677798285319) (lf 11476770955) (lf 11476770955)) (node (lf 9002857885867424645268) (lf 9371927876426256826426) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12765696388745191374874) (lf 1153030366324899862) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 9445872513900345131228)) (node (node (lf 12416393367) (lf 1144027564110495822) (lf 12416393367) (lf 12416393367)) (node (lf 139650796044462) (lf 1044959917650018318) (lf 139650796044462) (lf 139650796044462)) (node (lf 128108608413863) (lf 1153040263674527792) (lf 128108608413863) (lf 128108608413863)) (lf 3277083)) (node (node (lf 1035920284480454790) (lf 126455917625396) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14564335817) (lf 140749837197368) (lf 14564335817) (lf 14564335817)) (node (lf 7584194637) (lf 8117504250012521594950) (lf 7584194637) (lf 7584194637)) (lf 3490139))) (node (node (node (lf 1335443) (lf 14630469639) (lf 1335443) (lf 1335443)) (node (lf 131404458745999) (lf 1026919677798481972) (lf 131404458745999) (lf 131404458745999)) (node (lf 14832836805) (lf 8560117990604973473806) (lf 14832836805) (lf 14832836805)) (lf 8389599349)) (node (node (lf 1216014781350232070) (lf 125353386082358) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 8120639541) (lf 1144027563506466894) (lf 8120639541) (lf 8120639541)) (node (lf 6241869901) (lf 1153042461221421082) (lf 6241869901) (lf 6241869901)) (lf 9445881521099734106302)) (node (node (lf 10403094669) (lf 119855828107354) (lf 10403094669) (lf 10403094669)) (node (lf 4765294659) (lf 1022431474689376278) (lf 4765294659) (lf 4765294659)) (node (lf 66527500754985) (lf 7674728341350577111096) (lf 66527500754985) (lf 66527500754985)) (lf 3522869)) (node (node (lf 11879653541) (lf 12482871354) (lf 11879653541) (lf 11879653541)) (node (lf 51132727140421) (lf 1022431477776384068) (lf 51132727140421) (lf 51132727140421)) (node (lf 7449927759) (lf 140752388227152) (lf 7449927759) (lf 7449927759)) (lf 3309929))) (node (node (node (lf 319495) (lf 17046741118) (lf 319495) (lf 319495)) (node (lf 1466419) (lf 8855473082258443518004) (lf 1466419) (lf 1466419)) (node (lf 48934106587159) (lf 6789194534027151147028) (lf 48934106587159) (lf 48934106587159)) (lf 8121147447)) (node (node (lf 1812111379) (lf 102263507845178) (lf 1812111379) (lf 1812111379)) (node (lf 105015911276715) (lf 9298194960918998990938) (lf 105015911276715) (lf 105015911276715)) (node (lf 139652943757518) (lf 1153018272770555942) (lf 139652943757518) (lf 139652943757518)) (lf 3547567)) (node (node (lf 2617548835) (lf 126452897874022) (lf 2617548835) (lf 2617548835)) (node (lf 56630151012419) (lf 1022431475628900388) (lf 56630151012419) (lf 56630151012419)) (node (lf 8855486620552901755048) (lf 7674701321951836094524) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3522881)) (node (node (lf 1400971) (lf 983116) (lf 1400971) (lf 1400971)) (node (lf 114912858300559) (lf 138003609157712) (lf 114912858300559) (lf 114912858300559)) (lf 62129454063665) (lf 3375481))) (node (node (node (lf 1253521) (lf 1035923580867362862) (lf 1253521) (lf 1253521)) (node (lf 33538661720085) (lf 1144034160575987766) (lf 33538661720085) (lf 33538661720085)) (node (lf 135804653068439) (lf 1153042460818767892) (lf 135804653068439) (lf 135804653068439)) (lf 1024123)) (node (node (lf 1243022085866012676) (lf 9060679756) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 1548469) (lf 9372081028500401651824) (lf 1548469) (lf 1548469)) (node (lf 107598678076773038304280644) (lf 1153049059096592422) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3244303)) (node (node (lf 15369412773) (lf 11677384750) (lf 15369412773) (lf 15369412773)) (node (lf 5436416071) (lf 1022421580829409328) (lf 5436416071) (lf 5436416071)) (node (lf 1958125) (lf 999907981678657598) (lf 1958125) (lf 1958125)) (lf 3440975)) (node (node (lf 15906250893) (lf 138552827412566) (lf 15906250893) (lf 15906250893)) (node (lf 5436465229) (lf 140754334580840) (lf 5436465229) (lf 5436465229)) (lf 9445818464107210014896) (lf 3383707)))) (node (node (node (node (lf 548883) (lf 442375) (lf 548883) (lf 548883)) (node (lf 61026049777679) (lf 837765192095285294) (lf 61026049777679) (lf 61026049777679)) (node (lf 1728707) (lf 1153002877996924942) (lf 1728707) (lf 1728707)) (lf 2056439)) (node (node (lf 13624270987) (lf 98964972961844) (lf 13624270987) (lf 13624270987)) (node (lf 31339772698647) (lf 1135024762163740748) (lf 31339772698647) (lf 31339772698647)) (node (lf 122610379350219) (lf 1153042460952985622) (lf 122610379350219) (lf 122610379350219)) (lf 9335178535360133824700)) (node (node (lf 14564139161) (lf 117656670634070) (lf 14564139161) (lf 14564139161)) (node (lf 4228358201) (lf 1022408384810631188) (lf 4228358201) (lf 4228358201)) (node (lf 9076870068535266394278) (lf 1153049059767681072) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3260709)) (node (node (lf 3825541159) (lf 139650057355316) (lf 3825541159) (lf 3825541159)) (node (lf 5302231115) (lf 1022424880169648188) (lf 5302231115) (lf 5302231115)) (node (lf 16175177957) (lf 1153040265150922822) (lf 16175177957) (lf 16175177957)) (lf 3408225))) (node (node (node (lf 1089541) (lf 15301640199) (lf 1089541) (lf 1089541)) (node (lf 8781505959783715651726) (lf 1135006070465986612) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14564237461) (lf 1153029266276384782) (lf 14564237461) (lf 14564237461)) (lf 8389566517)) (node (node (lf 783705509597364358) (lf 8926462006) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 12416614552) (lf 9371927891819419615318) (lf 12416614552) (lf 12416614552)) (node (lf 16980353243) (lf 8560081973902582349860) (lf 16980353243) (lf 16980353243)) (lf 141304359002353)) (node (node (lf 14832328845) (lf 1035953265466703877) (lf 14832328845) (lf 14832328845)) (node (lf 13624713411) (lf 1044959918186889238) (lf 13624713411) (lf 13624713411)) (node (lf 66527500738633) (lf 1153030368606601272) (lf 66527500738633) (lf 66527500738633)) (lf 3473719)) (node (node (lf 15637815465) (lf 125356808634426) (lf 15637815465) (lf 15637815465)) (node (lf 100344827939109294114947140) (lf 1044959921273897028) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449731119) (lf 1153042465382170712) (lf 7449731119) (lf 7449731119)) (lf 3285391))) (node (node (node (lf 1368199) (lf 837765197128482862) (lf 1368199) (lf 1368199)) (node (lf 3959873587) (lf 981886979388424246) (lf 3959873587) (lf 3959873587)) (node (lf 12618104419557713788950) (lf 8560117993903508357140) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 7986798679)) (node (node (lf 5570224147) (lf 1144016568860000314) (lf 5570224147) (lf 5570224147)) (node (lf 9224227824150619963546) (lf 1144034160576233562) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 729169) (lf 8560118003799113007142) (lf 729169) (lf 729169)) (lf 3227913)) (node (node (lf 12013854883) (lf 1144040757645852677) (lf 12013854883) (lf 12013854883)) (node (lf 98531217821732469624815622) (lf 1022418281623388198) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 909421) (lf 1153030368875036732) (lf 909421) (lf 909421)) (lf 3227973)) (node (node (lf 12550758539) (lf 119860592590926) (lf 12550758539) (lf 12550758539)) (node (lf 131405666967695) (lf 140754334384208) (lf 131405666967695) (lf 131405666967695)) (lf 13577312605488242360368) (lf 3473785))) (node (node (node (lf 1646745) (lf 95666572296238) (lf 1646745) (lf 1646745)) (node (lf 103916265447603) (lf 1135039055815114806) (lf 103916265447603) (lf 103916265447603)) (node (lf 9076798002144061571222) (lf 7674593214670058078230) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 2072827)) (node (node (lf 12147957909) (lf 139646903238732) (lf 12147957909) (lf 12147957909)) (node (lf 4228341815) (lf 1022407284762116108) (lf 4228341815) (lf 4228341815)) (node (lf 128108474179749) (lf 999900284157624368) (lf 128108474179749) (lf 128108474179749)) (lf 3227925)) (node (node (lf 30239724199971) (lf 125356003328046) (lf 30239724199971) (lf 30239724199971)) (node (lf 5973286981) (lf 140752723509296) (lf 5973286981) (lf 5973286981)) (node (lf 1958115) (lf 999917877283455038) (lf 1958115) (lf 1958115)) (lf 3244369)) (node (node (lf 15906349197) (lf 138553095848026) (lf 15906349197) (lf 15906349197)) (node (lf 62127843418185) (lf 7231952416195958210572) (lf 62127843418185) (lf 62127843418185)) (lf 9445818463007429755056) (lf 3506559)))) (node (node (node (node (lf 1335429) (lf 1089612) (lf 1335429) (lf 1335429)) (node (lf 105015240155303) (lf 9298194936729743179822) (lf 105015240155303) (lf 105015240155303)) (node (lf 14430134419) (lf 6789140487533087719438) (lf 14430134419) (lf 14430134419)) (lf 2056419)) (node (node (lf 1155085) (lf 1144013270325116980) (lf 1155085) (lf 1155085)) (node (lf 93696104730989123407855638) (lf 119854821228620) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 122610245066907) (lf 1153018271965249562) (lf 122610245066907) (lf 122610245066907)) (lf 1720444884832141374)) (node (node (lf 1270046982567772170) (lf 1144031961552699399) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 516153) (lf 1022424877485293588) (lf 516153) (lf 516153)) (node (lf 1908841) (lf 8560136028093227171896) (lf 1908841) (lf 1908841)) (lf 3260711)) (node (node (lf 7046766629) (lf 14362001462) (lf 7046766629) (lf 7046766629)) (node (lf 13893198019) (lf 140754334220348) (lf 13893198019) (lf 13893198019)) (node (lf 1941733) (lf 140752388145222) (lf 1941733) (lf 1941733)) (lf 3391845))) (node (node (node (lf 565253) (lf 16107217008) (lf 565253) (lf 565253)) (node (lf 7583703087) (lf 9298122882434240004148) (lf 7583703087) (lf 7583703087)) (node (lf 1098999269854691524) (lf 999917874062229518) (lf 1098999269854691524) (lf 1098999269854691524)) (lf 16980549813)) (node (node (lf 9731956877) (lf 138547525812278) (lf 9731956877) (lf 9731956877)) (node (lf 1531963) (lf 9298239994716249522262) (lf 1531963) (lf 1531963)) (node (lf 122610245099727) (lf 1153025969217847332) (lf 122610245099727) (lf 122610245099727)) (lf 141304291885296)) (node (node (lf 14832607381) (lf 125353252028516) (lf 14832607381) (lf 14832607381)) (node (lf 1613893) (lf 1022425977399590938) (lf 1613893) (lf 1613893)) (node (lf 108807751488355205353373736) (lf 8560226100085774745656) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3391803)) (node (node (lf 3959808043) (lf 138550948364346) (lf 3959808043) (lf 3959808043)) (node (lf 100344827939109294114897932) (lf 1022438074980466758) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16175194287) (lf 1153049062720471132) (lf 16175194287) (lf 16175194287)) (lf 3457393))) (node (node (node (lf 1187975) (lf 927837185984806919) (lf 1187975) (lf 1187975)) (node (lf 12148170899) (lf 126450682921014) (lf 12148170899) (lf 12148170899)) (node (lf 122610110881991) (lf 8560136008302017871892) (lf 122610110881991) (lf 122610110881991)) (lf 17114783959)) (node (node (lf 10403111059) (lf 119855827861580) (lf 10403111059) (lf 10403111059)) (node (lf 4094124085) (lf 9298240002412830916708) (lf 4094124085) (lf 4094124085)) (node (lf 811075) (lf 7674701309857208188966) (lf 811075) (lf 811075)) (lf 3178765)) (node (node (lf 55528894308389) (lf 1144046255808168048) (lf 55528894308389) (lf 55528894308389)) (node (lf 127008023109831) (lf 1022425978204897318) (lf 127008023109831) (lf 127008023109831)) (node (lf 892971) (lf 1153035866433257532) (lf 892971) (lf 892971)) (lf 3211591)) (node (node (lf 12684976293) (lf 13825409102) (lf 12684976293) (lf 12684976293)) (node (lf 131406606491791) (lf 1044959922616074328) (lf 131406606491791) (lf 131406606491791)) (lf 141303419347153) (lf 3375485))) (node (node (node (lf 1006739467) (lf 1144009971924451374) (lf 1006739467) (lf 1006739467)) (node (lf 103916265447573) (lf 1144016568389828666) (lf 103916265447573) (lf 103916265447573)) (node (lf 1777753) (lf 7674674279463350894614) (lf 1777753) (lf 1777753)) (lf 2072701)) (node (node (lf 1252030384766599174) (lf 981897977390645326) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 8523341879) (lf 1022431474018287628) (lf 8523341879) (lf 8523341879)) (node (lf 9003056068993060733092) (lf 1153024870511509552) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3162391)) (node (node (lf 88859811084653856798556166) (lf 138550143057966) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7047159881) (lf 1022424879901212728) (lf 7047159881) (lf 7047159881)) (node (lf 1859787) (lf 140752388079678) (lf 1859787) (lf 1859787)) (lf 3178841)) (node (node (lf 1062952877965000844) (lf 138553766936676) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 132505178595473) (lf 1153024868095590412) (lf 132505178595473) (lf 132505178595473)) (lf 958515) (lf 117656804573189))))) (node (node (node (node (node (lf 155655) (lf 11678048302) (lf 155655) (lf 155655)) (node (lf 34637904994347) (lf 16107110512) (lf 34637904994347) (lf 34637904994347)) (node (lf 131955422724240) (lf 8117504218126684389388) (lf 131955422724240) (lf 131955422724240)) (lf 811059)) (node (node (lf 2885804043) (lf 98964972601396) (lf 2885804043) (lf 2885804043)) (node (lf 9002857885867424759956) (lf 8412697184591615311930) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311374549144) (lf 1153025968278323222) (lf 119311374549144) (lf 119311374549144)) (lf 14020088513050138345532)) (node (node (lf 117657945956486) (lf 113258624122958) (lf 117657945956486) (lf 117657945956486)) (node (lf 69823216672815) (lf 140754333827084) (lf 69823216672815) (lf 69823216672815)) (node (lf 108203214782563847118798918) (lf 1153030368069730352) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3326231)) (node (node (lf 127005338427555) (lf 113261777895476) (lf 127005338427555) (lf 127005338427555)) (node (lf 14027399365) (lf 990893081346408504) (lf 14027399365) (lf 14027399365)) (node (lf 1941613) (lf 140752388128836) (lf 1941613) (lf 1941613)) (lf 3391835))) (node (node (node (lf 1204363) (lf 14362402902) (lf 1204363) (lf 1204363)) (node (lf 105015105904783) (lf 9371783757939645825076) (lf 105015105904783) (lf 105015105904783)) (node (lf 14564352149) (lf 7010591488410552565774) (lf 14564352149) (lf 14564352149)) (lf 1728691)) (node (node (lf 1187981) (lf 113258757996598) (lf 1187981) (lf 1187981)) (node (lf 66524279136309) (lf 1144046255204073548) (lf 66524279136309) (lf 66524279136309)) (node (lf 9224362949183415074970) (lf 1153025968546758682) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 140204310257855)) (node (node (lf 14698111115) (lf 1035947770123173978) (lf 14698111115) (lf 14698111115)) (node (lf 466993) (lf 140754333892628) (lf 466993) (lf 466993)) (node (lf 62129454243913) (lf 999903583229427768) (lf 62129454243913) (lf 62129454243913)) (lf 3309873)) (node (node (lf 11879653543) (lf 983094) (lf 11879653543) (lf 11879653543)) (node (lf 981897982089117834) (lf 140752723623998) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7584211023) (lf 999920077514702928) (lf 7584211023) (lf 7584211023)) (lf 3424615))) (node (node (node (lf 1105927) (lf 16912523388) (lf 1105927) (lf 1105927)) (node (lf 16174686377) (lf 8486529193584326639668) (lf 16174686377) (lf 16174686377)) (node (lf 1098999269854576788) (lf 1153049057485979662) (lf 1098999269854576788) (lf 1098999269854576788)) (lf 8523817079)) (node (node (lf 14027202705) (lf 981886982408585274) (lf 14027202705) (lf 14027202705)) (node (lf 105016045559987) (lf 1026940569861783642) (lf 105016045559987) (lf 105016045559987)) (node (lf 122610177982670) (lf 1153049058962374692) (lf 122610177982670) (lf 122610177982670)) (lf 3326211)) (node (node (lf 120958896783500) (lf 1144039658738401380) (lf 120958896783500) (lf 120958896783500)) (node (lf 1630279) (lf 1022418281489170468) (lf 1630279) (lf 1630279)) (node (lf 132506789388457) (lf 1044957171689521208) (lf 132506789388457) (lf 132506789388457)) (lf 3350935)) (node (node (lf 1433771) (lf 15301640268) (lf 1433771) (lf 1433771)) (node (lf 12322920481182758551566) (lf 1022435876628267088) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 17114718383) (lf 3506547))) (node (node (node (lf 1253509) (lf 1026916381478387758) (lf 1253509) (lf 1253509)) (node (lf 33538930286629) (lf 1035947767908483126) (lf 33538930286629) (lf 33538930286629)) (node (lf 118211661586583) (lf 999913476418306068) (lf 118211661586583) (lf 118211661586583)) (lf 13872496543863466033208)) (node (node (lf 7748434236364146507923) (lf 131950321729612) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12685107381) (lf 9298240003512342544486) (lf 12685107381) (lf 12685107381)) (node (lf 1859747) (lf 1153035864956862502) (lf 1859747) (lf 1859747)) (lf 3326221)) (node (node (lf 15369281699) (lf 1144052852743716988) (lf 15369281699) (lf 15369281699)) (node (lf 8486466157489704943750) (lf 140752723427366) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 811051) (lf 140752388063292) (lf 811051) (lf 811051)) (lf 3457357)) (node (node (lf 15906250917) (lf 126458199326806) (lf 15906250917) (lf 15906250917)) (node (lf 8781650092566125265038) (lf 127558584352872) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 132506789224625) (lf 3506557)))) (node (node (node (node (lf 286731) (lf 12080701492) (lf 286731) (lf 286731)) (node (lf 25841409253391) (lf 17046683768) (lf 25841409253391) (lf 25841409253391)) (node (lf 6107586579) (lf 1153042460281896972) (lf 6107586579) (lf 6107586579)) (lf 2007267)) (node (node (lf 13624254603) (lf 1035926877187244037) (lf 13624254603) (lf 13624254603)) (node (lf 31339772796951) (lf 1026922977675739194) (lf 31339772796951) (lf 31339772796951)) (node (lf 12765696388745191309338) (lf 999913476552523798) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 9445872513900345131196)) (node (node (lf 14563877015) (lf 981902375571374166) (lf 14563877015) (lf 14563877015)) (node (lf 17047216314) (lf 140752723230734) (lf 17047216314) (lf 17047216314)) (node (lf 131407143297191) (lf 999920075367219248) (lf 131407143297191) (lf 131407143297191)) (lf 3178789)) (node (node (lf 1384489) (lf 131953475846196) (lf 1384489) (lf 1384489)) (node (lf 15638077641) (lf 140752723574840) (lf 15638077641) (lf 15638077641)) (node (lf 8389501029) (lf 999913479773749318) (lf 8389501029) (lf 8389501029)) (lf 3539291))) (node (node (node (lf 1597587) (lf 14630838362) (lf 1597587) (lf 1597587)) (node (lf 7010555477762724118670) (lf 1035926877187440692) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 16443482329) (lf 1153022669206519822) (lf 16443482329) (lf 16443482329)) (lf 8121131109)) (node (node (lf 9961593105863866925062) (lf 126452897726518) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 8120639529) (lf 8855419057754612645974) (lf 8120639529) (lf 8120639529)) (node (lf 8389369947) (lf 1153049058291286042) (lf 8389369947) (lf 8389369947)) (lf 9445881521099733975230)) (node (node (lf 12684845205) (lf 1135026961925505114) (lf 12684845205) (lf 12684845205)) (node (lf 5570601027) (lf 1022435872735952918) (lf 5570601027) (lf 5570601027)) (node (lf 66528037642341) (lf 8560172056890246201400) (lf 66528037642341) (lf 66528037642341)) (lf 3359031)) (node (node (lf 12416524453) (lf 113262180548666) (lf 12416524453) (lf 12416524453)) (node (lf 44535388872717) (lf 1022435875822960708) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449927727) (lf 1153049061915164752) (lf 7449927727) (lf 7449927727)) (lf 3359083))) (node (node (node (lf 581639) (lf 17046757502) (lf 581639) (lf 581639)) (node (lf 3691421747) (lf 1035926878395613236) (lf 3691421747) (lf 3691421747)) (node (lf 48934106488855) (lf 1153018271562596372) (lf 48934106488855) (lf 48934106488855)) (lf 8523800679)) (node (node (lf 5570207763) (lf 102263642062906) (lf 5570207763) (lf 5570207763)) (node (lf 105015911276699) (lf 9298239996915272777818) (lf 105015911276699) (lf 105015911276699)) (node (lf 6241853521) (lf 7010591501604692099110) (lf 6241853521) (lf 6241853521)) (lf 3383707)) (node (node (lf 2886000675) (lf 1135033558256893957) (lf 2886000675) (lf 2886000675)) (node (lf 56630687948871) (lf 1044959919126413348) (lf 56630687948871) (lf 56630687948871)) (node (lf 1049465172316979368) (lf 1153025970828460092) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3547567)) (node (node (lf 12550791339) (lf 16912449612) (lf 12550791339) (lf 12550791339)) (node (lf 122609573945543) (lf 1044959922079203408) (lf 122609573945543) (lf 122609573945543)) (lf 13577312605488510992464) (lf 3408249))) (node (node (node (lf 1384593) (lf 1080959577006932014) (lf 1384593) (lf 1384593)) (node (lf 93091568025198314593337380) (lf 1080989262411497526) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 135804116066455) (lf 140752387735572) (lf 135804116066455) (lf 135804116066455)) (lf 1040507)) (node (node (lf 151736094466052) (lf 138546787221509) (lf 151736094466052) (lf 151736094466052)) (node (lf 16980091061) (lf 124807724097604) (lf 16980091061) (lf 16980091061)) (node (lf 107598678076773038304280612) (lf 6936804530807277813808) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3260687)) (node (node (lf 8412526037914533249156) (lf 102266258800686) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5973286983) (lf 1022424879364341808) (lf 5973286983) (lf 5973286983)) (node (lf 1941731) (lf 1153030369009254462) (lf 1941731) (lf 1941731)) (lf 3457359)) (node (node (lf 12684927117) (lf 125358956118106) (lf 12684927117) (lf 12684927117)) (node (lf 62127843434573) (lf 1152999579327774732) (lf 62127843434573) (lf 62127843434573)) (lf 8892402629997261095088) (lf 3408255)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1105974) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 91277957943850287122169894) (lf 9298122879135705120814) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1728659) (lf 999881590177972238) (lf 1728659) (lf 1728659)) (lf 2023651)) (node (node (lf 11476885643) (lf 98964099989511) (lf 11476885643) (lf 11476885643)) (node (lf 34638307680279) (lf 1144031961552699468) (lf 34638307680279) (lf 34638307680279)) (node (lf 122610379350171) (lf 140752387751958) (lf 122610379350171) (lf 122610379350171)) (lf 2089087)) (node (node (lf 1269787) (lf 117656804851798) (lf 1269787) (lf 1269787)) (node (lf 4228358193) (lf 1022418280415428628) (lf 4228358193) (lf 4228358193)) (node (lf 8781695141208057757862) (lf 7010609525898806263864) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3309861)) (node (node (lf 7046766631) (lf 12482723894) (lf 7046766631) (lf 7046766631)) (node (lf 6107537483) (lf 1022431477239513148) (lf 6107537483) (lf 6107537483)) (node (lf 16980517101) (lf 999920076843614278) (lf 16980517101) (lf 16980517101)) (lf 3440993))) (node (node (node (lf 106501) (lf 15301927012) (lf 106501) (lf 106501)) (node (lf 8781505959783715618958) (lf 1144013269854945332) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16443449493) (lf 1153030365788028942) (lf 16443449493) (lf 16443449493)) (lf 7852564533)) (node (node (lf 927820697673220230) (lf 8053506055) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 101716906541208) (lf 9298185951520720978006) (lf 101716906541208) (lf 101716906541208)) (node (lf 1810651) (lf 1153018272636338212) (lf 1810651) (lf 1810651)) (lf 141304291885296)) (node (node (lf 14832607387) (lf 1035953267681312868) (lf 14832607387) (lf 14832607387)) (node (lf 13624729795) (lf 140752723296278) (lf 13624729795) (lf 13624729795)) (node (lf 66527500738601) (lf 7969930289725995352120) (lf 66527500738601) (lf 66527500738601)) (lf 3506487)) (node (node (lf 15637881001) (lf 126456320278586) (lf 15637881001) (lf 15637881001)) (node (lf 100344237589254090412032012) (lf 140752723673156) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16175194343) (lf 140752388292696) (lf 16175194343) (lf 16175194343)) (lf 3375473))) (node (node (node (lf 1630343) (lf 95666437718062) (lf 1630343) (lf 1630343)) (node (lf 3691405347) (lf 1080966172666970166) (lf 3691405347) (lf 3691405347)) (node (lf 103367511405016791359471638) (lf 1153022669609173012) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 7986798647)) (node (node (lf 3422773267) (lf 113258623778892) (lf 3422773267) (lf 3422773267)) (node (lf 9224218816401005428890) (lf 9372081016405773746266) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 193520221225040) (lf 1153022670817132582) (lf 193520221225040) (lf 193520221225040)) (lf 3260681)) (node (node (lf 8338730055520019054755) (lf 1135039056419192944) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 127008023060679) (lf 828753599156125734) (lf 127008023060679) (lf 127008023060679)) (node (lf 893027) (lf 8117504244514963456060) (lf 893027) (lf 893027)) (lf 3260741)) (node (node (lf 11879669925) (lf 125358150811726) (lf 11879669925) (lf 11879669925)) (node (lf 122609439695047) (lf 1022438076188426328) (lf 122609439695047) (lf 122609439695047)) (lf 132507192074417) (lf 3539321))) (node (node (node (lf 1646761) (lf 1135002772535476270) (lf 1646761) (lf 1646761)) (node (lf 101716973740197) (lf 138546787582006) (lf 101716973740197) (lf 101716973740197)) (node (lf 9076770979996205891734) (lf 1153012774138593302) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 2089211)) (node (node (lf 1253525) (lf 139647037456460) (lf 1253525) (lf 1253525)) (node (lf 4228341807) (lf 1022408384273760268) (lf 4228341807) (lf 4228341807)) (node (lf 9003074085041039229124) (lf 8560118009296671146032) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3277077)) (node (node (lf 56628540137507) (lf 126455514972206) (lf 56628540137507) (lf 56628540137507)) (node (lf 7047028805) (lf 140754334122032) (lf 7047028805) (lf 7047028805)) (node (lf 2056431) (lf 1153040264614051902) (lf 2056431) (lf 2056431)) (lf 3260753)) (node (node (lf 846773498378748044) (lf 139652607492186) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 7583965261) (lf 7674674273965792755724) (lf 7583965261) (lf 7583965261)) (lf 974965) (lf 3539327)))) (node (node (node (node (lf 1138823) (lf 1105996) (lf 1138823) (lf 1138823)) (node (lf 97318524477583) (lf 98961147215924) (lf 97318524477583) (lf 97318524477583)) (node (lf 14698569923) (lf 1153011674090078222) (lf 14698569923) (lf 14698569923)) (lf 2056403)) (node (node (lf 147335430619140) (lf 102263507337270) (lf 147335430619140) (lf 147335430619140)) (node (lf 93696104703966975552176150) (lf 1135026961187029068) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 122610245001371) (lf 7010591495007622332442) (lf 122610245001371) (lf 122610245001371)) (lf 1720444884832075838)) (node (node (lf 1270064574753816586) (lf 1144031962157006934) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 516145) (lf 1022431474555158548) (lf 516145) (lf 516145)) (node (lf 62129454243941) (lf 1153024871048380472) (lf 62129454243941) (lf 62129454243941)) (lf 3309863)) (node (node (lf 3825606697) (lf 14630469686) (lf 3825606697) (lf 3825606697)) (node (lf 14698537163) (lf 1022424880303865918) (lf 14698537163) (lf 14698537163)) (node (lf 2072813) (lf 1153049061244076102) (lf 2072813) (lf 2072813)) (lf 3424613))) (node (node (node (lf 1155205) (lf 16107233392) (lf 1155205) (lf 1155205)) (node (lf 7583703081) (lf 9371909858729212428340) (lf 7583703081) (lf 7583703081)) (node (lf 990910679371776148) (lf 1153040261392826382) (lf 990910679371776148) (lf 990910679371776148)) (lf 2007269)) (node (node (lf 11879456911) (lf 139646903238710) (lf 11879456911) (lf 11879456911)) (node (lf 94905178124558541550665770) (lf 9372026971011221946454) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 140202699612375) (lf 1153029267752779812) (lf 140202699612375) (lf 140202699612375)) (lf 17249059056)) (node (node (lf 14832607373) (lf 125352379449351) (lf 14832607373) (lf 14832607373)) (node (lf 11953832472922519257092) (lf 1022431474957811738) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 132506789404901) (lf 1153035866164822072) (lf 132506789404901) (lf 132506789404901)) (lf 3440955)) (node (node (lf 3154468875) (lf 139650460008506) (lf 3154468875) (lf 3154468875)) (node (lf 1695823) (lf 124809469542470) (lf 1695823) (lf 1695823)) (node (lf 17114718439) (lf 140753059430504) (lf 17114718439) (lf 17114718439)) (lf 3482023))) (node (node (node (lf 1253511) (lf 927837189810274350) (lf 1253511) (lf 1253511)) (node (lf 12550824099) (lf 8053686326) (lf 12550824099) (lf 12550824099)) (node (lf 122610110881943) (lf 1153024868632461332) (lf 122610110881943) (lf 122610110881943)) (lf 16577781975)) (node (node (lf 12013723795) (lf 125353251864652) (lf 12013723795) (lf 12013723795)) (node (lf 8389107771) (lf 9372026978707803340900) (lf 8389107771) (lf 8389107771)) (node (lf 811043) (lf 999903582021468198) (lf 811043) (lf 811043)) (lf 3195149)) (node (node (lf 10773132748219717271556) (lf 138547391594616) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 7896134315035445444742) (lf 1022431475763118118) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 909411) (lf 999917877149237308) (lf 909411) (lf 909411)) (lf 3260743)) (node (node (lf 11476967565) (lf 138552290541646) (lf 11476967565) (lf 11476967565)) (node (lf 8781650092566125297862) (lf 140752723837016) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 141303419347121) (lf 3391869))) (node (node (node (lf 1812045835) (lf 98964972421172) (lf 1812045835) (lf 1812045835)) (node (lf 101716973625493) (lf 927843785873408058) (lf 101716973625493) (lf 101716973625493)) (node (lf 8120901719) (lf 1153022669743390742) (lf 8120901719) (lf 8120901719)) (lf 68727329366109)) (node (node (lf 1252047976952643590) (lf 981897977524863054) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 8523341871) (lf 1022435872064864268) (lf 8523341871) (lf 8523341871)) (node (lf 9003074083391570215076) (lf 8117423173124600873008) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3211543)) (node (node (lf 88859811120682653817520134) (lf 139649654702126) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13490512069) (lf 1022431476971077688) (lf 13490512069) (lf 13490512069)) (node (lf 1859755) (lf 1153049060707205182) (lf 1859755) (lf 1859755)) (lf 3211609)) (node (node (lf 1062952877562298508) (lf 139653278580836) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 131955422773448) (lf 1153025967607234572) (lf 131955422773448) (lf 131955422773448)) (lf 974947) (lf 117656670355463))))))
set_option maxRecDepth 524288 in
private def p24551 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3bfe04a80b69dfb014402a82329df719c43378ad69df3139c2bf816f03f53bde1ca83ed078d3bd61938d48943b16cc2d58a1c9de710442214ef180c2008c0b746cf8cda1b3a777c4db0b5e195c0bc85088d3719b434d4eed8c66163c341c66d0d053bae15182829dd31c2408e4ee785fa39b2772c1bd1d391a1633686849bc706f46f14e2783b2161234dc6831c4e1a6a3b7c7bf0edd1cee17f82f910a91b3e367873a9dc71fa43a683289cdb19b473686829dc309441374ecd807e010c7664edf84b20b9c1454edd807e010c12181c703f53b6e12782a505353b662bd85f09daf189c2214ed583222d9275cceb900b53b4e10d822105b13b4602d8eb901453b3e17488d09d9b072c7624ecb8b721ab2764c5b70a291d266fc87489d8f104c25b84448f4f1e9c3e9876c9d8b0ba40ff47a18f7e1e82761c5ab0a0d1b563e586d500b53ab6756805a9d5f016c757815e9d831e7c3e987e29d7f043403c4ebd843a062a37ec7d90df91f0e3f087c30c151b5e36b805a8de71f6c3794ebb80b6027c75cc6df0da53ade06580fe9d6b043c0814eb3853a1fc4399c7d30e651f163e987c50c151ca63f087288dd31f643744a5b85f20bf452d46df8fb61b7a491c0a703f92486491892100f13ac602d81611d5f1c4436946d78dae03ac3da86f69d5b1b543e587748e271f2c3894947928a251c03c4eab818201e26e5cdcb06513aa61218ea78b7a08d2223c19902bd10fe21f8611088d1ec617487b09ccf19dc2e38e669d4b19dc32d85bf0d593a8e33983030f31378633a863b1bc13a2674486ac8ef71f4c3bd44b5882612d2750cd8309d6330a719c74f0e891cd639a87a98f7e1ea23f5c673060638ca34dc7eb0e7619bc34d8603057d3a7e6fc87dc9d3b19cc17a8e329d37102c245450b89b6142a74cc64f0b561a6274bc0bf016d3a562be8623094d3a4e1a785069cab1e1c72a4e9183660aea747c38b00f1396633d8dc305ae371412f82611cb13a362cb86be8e131f643844e239c46016a6e1c67b0b06074c0ea8dc29d17102c22a4e898c360b423d9c5a50d3115ae3d9856a9d0f16e43554e858b323a0e1cf8e709d0319743554e578cf6189c12f82611cae12a23efc67b0946189c16c46c98d921f7a73fc3ef0ba5390e33883970b26390a367c6cf0fba1a0a73ec1cf0b091e163f687849cab19c4247848d0ac2395234fc66f0d3d39ee2d8869e9cf316e43584e778b7638323ccc6530d391e1e33687eb0fde1b3c36487dd0f0e39da365c6cb0f3139de247848d0ab617ec340410981ba042273ac5a51ce7194c34c4479882a105c019447388f2186423943078b6619bc32983070d3539c62dd858487430e841ce80329cdf19bc3408e6d8e4a39ae337864f0b561a6a734c4e30b820d7432f851a9ccf0c243564e6589c6139c0c547af8d9e1ebc2b54e638ad61f743f687ae9cc3166470781f90486062a3c6c6cb0f19397e3378e5d0d0237ae3ee86cf0f0a1fac6f54e5d873216c433785f70bf61a64201848a9cb71f843c34e59874a395e1d180328807100c3c3433981320ce407280329c7338e43f84e558c021a62729c4e509ce00ca728c3f11ae5393e32886989c9b1f943b3c7bf0ecd392e3ef87e10f7139266e487b69c8f104423b4e45872e19bc721c7ef0d921e1c3f586cf0fba12c434085fb091539062d28e3f8cde1a6a71ec1cf04691c9671387ea8d9b1b343924e3b86420a6a71cc7d30f4d38de0de8216856b0ad42b5450b869e142a71ac0c3049538ce12a82be9c6306f412a82c48d3319bc34c4e2f89160ee43c287ed0ec538b608a82ba9c5706f411e82169c531e14713c7ed0fb91c8e3df87229c4b01540c485c31c01388e3da86d69c430ccc1b0428d808606940a8816e85070a0c309828c9c3f01540d3821d0311387620c84a29c3709641684e198c36189c2384e178082044403c450f89c6143c2c24e158c860a1a709c3cb0801384670685850cf204aa707c1a7034a07e21ebc3d7066e0d7a706c67b03961612704c1c71c1111a602a84689c170c2c2e3830e88d30634018836288cb11a423286289c13170c1194e0789c619dc32d86289c0b0ae403a85509c070e3c2f185508e231f6c3884dff80aa37fa700c1a500aa05440c64dff831a007403c475b8fb21d6a6fec5570d1237ee3ee86cf0e761f0415f85670c15155e2ab855d0c160afc3e287d30e7d37e63f6873a9bef19bc12a8653058a37a434d4df59bca135a201c6c90fdd0ffe1ff8071080537ce1f68395077137c612c828a9bdf18ec2cf8ddf8cea0bc46ef44f789c213da6f6c0f9028937ae33785b107321a64300848a8e9b1b343a64de59b921e4a25ec679083212f41cf84a09bb319e420c84bd073e12a239ec66f1bca1b3c3ee8dd90e7a1b243f7869d0d3e17dc2aa86829bb30b042fe8dd89bd31fbc6f3c7e10e793796337873b0fd60b04301869c9bc7094415f4de189761a326efc4bb0d2937762cf863b0d1d376e1f684d69bb30b0c2ae86829baf0e2c2a84dd58cde1e143c386cf0d921f743f786810aaa1a623d8c1cb05a90ad63f087b085670ad403982b29ba718b42c986829ba3097c0c64dcf88fe192c6e6c631055a199a6e5c7491b931fb43f54dc78c761a526e2c4a70c4e0b5a6e1c4a7083e10840194dc1866e0d9a25ac4b50941152e1ca834f078915262a480770a95) (q (ReplayFast.packedGroup 6 0x122a7e4c2d9026e0b4272ac16d050537566ea8e549f8f05b427c4fc58cbe14527e1c65702f23bbc39ac73505350b4e12c82d29f831e1c34e4fbf8c8603e42214fbd8f22199a7ddc6d90fb93ee636a86ec9f6f045c2474fb582f233827d9c62d1e3d3ec62c181fc9f5f09541604fad821e041a7d5c5c7039e1f627d4c2ef1f4f167c33a4fa58c8603e42204fa386fe0d127d0c441087e18fc1a24f9f882211c27cec41108813e6e714848e9f3301b42034f9784b20a1a7a0c2e91e8107c60f885849f2b1bcc3684f9382da3e462ce84fe9cb304a472c4f8f8f221cfa7c6c1cb05a13e2e12c86289f130b5c0e783129f0f0dec0d18ead9d5a0fea7c2c6470c5a3de27a6c0f71e993e0e2c786330d013e060e58e1a9eff074c0eac1d508f13df60b281f89ef7196c2df86aa9ef33754245855b0ac21a047bbc7250d313dd63ca87930d9237247b9c6811ee3155434c4f6f9b92122c2b086989edb1e342464f6b882610f27b4c7250d053d9e199835e9da312cc78f83ed1da21f9a7b2c6831ec73a7c1604f618b7e196c1c183910a253d7e2df865b0a36144c7aec1ab0aa53d6e208843c9eb306ac0c44f579cb6122a7aac33f0e8e016a7a9c7db0cc63d463bc87cc8db71e3436d4f4f812202d27a6c0d902053d2e36487ce9e9306bc15c4f4781ba3d1608681029e8718bc29086649e83072c16b4f3f836e154279ec7910f113cee17382d69e73065c36a4f37839e0b42798cf31091d3cd612882c09e671c8419f4f319c521a22797c1a3032a1f22796c1010dfa1b1a795c63f09ed3ca604880b69e4f12b41cb87ac9e4b104c2504f238b8e3892790c4ad1d793c7e2598f1d8b261a0278dc47f1b293c6671486848a970fb42a54f178c5a3c562c984b11d863c4e71486809e1f030405d4f038ede1e2a77fc5c51c493be623f8db69da711742434ed18d96135a761c40b09623af61cb848a9d6f06d42a64e9b8732122a749c0dd02053a261cb848e9cdf164c2598e6e9cc3163c3444e45836a1542718c5c50d550f862bc83e099d333a42828d949c5f0ccc1b14e13841e15aa6fec5210cc537de01b8ed09bc719c47174dc58cda37f23f6c0511e1d1f862708ef88ab3015473045578ab2155a3edc6551d251f6633b8e888fa7162c72247d18cf637123e5c3031bed152e2d6854a8f93136c78147c78cf63b4a3e0c6731bc51efe0258eb68f7b136c76147b580aa3af23d6c6711d35111e01d84468f470c0471847998cde1e623cec38d1c250b0e33982c289db1364276450789b6141a0b0c03b02c1057e01d815e867f00f419f4341807a0d0204fc037013d028601b80a0814700dc05141018096040207fc04b01fd03f602580fc8157012405540af809202ba056c049015902c602480b082fb01340be417f809a05fa0bdc04d02f5060e026818281df00e407741638076058a0c0c04d030103b601c80ec81d700e40754353809e0d4a1aac04f06a90d4602783508d3b19bc34e450989b614223cdc7e10f391b663f686d88ef31fb43d147778fda1de2397c7ed0e5d1b0e3da86c28eaf1ed43ab471d8f6a1c7238ac7b50e291b8e3da86e28ddf1ed4377475f8f6a1dda3aac7b50ebd1d3e3e587548e371f2c38d47018f961c0237ac7cb0de91ce63a787388e5b1d3c39647698f361da22b5c7bf0ad51e7e3df87bc8f231f4c3e8472b8fa61caa3acc7d30f3d1d1e3a387588f071d1c3c147618e8e1d823a9c7910f591c9e3c887268e3f1e4438f47178f221c5a390c7db0ea51c663ec87188c171f2430546db8f8e182a36cc7c10c15071639081c480b71b6c02d46d38db2016a368c6d300b51b1e368805a802f1b1c00b46c38d86005a362c6c5002d1d163a2874f0fee38fa73dc66f1cf50afe33982be858b19cc16242c18ce60b02340c66d0d011a2633686888d0f19b43434dd38cda374a247c671091d122e338848a891b19c424644918ce21242277c4d909dd13c626c84f09d97014477f4eb580a63ad2764c6771d953a5e0288e969d53138c76447b18cf61ec2743c1c71d5139e633b8e789d0319dc7434e258cee3a026e3c1a51c4919d633a8dc69bbb19d46ee4e2180ae3882084c0530211387633c8e1c9c3719ec70d43d780ae0f5a701c1b71c05062602a8188831701540c5418d80aa06321b1c05706c50d9e02b836686c3015c1b0435f80ae0d7a1b2c05706c9370602b8dc08d5f19dc35746ad8cee1ab2358c6770d611aae33b86aa8d6719dc3594dd180aa3742252c6790949128e33c84a285b319ec16c44a98cf212a2250c6790941129e33c84a6896b19e425a46918cea1a420abc4e702ad0cee272833a8173014405c451b89c6146a082c0530209041e02981068177014405d40b580a202d205bc051016d040e029810289f3138427c44fd89c213f228cc4e30a31145e27185168a2b138c28a451389c6144a0b7c04302dd0d16022834485a319ec16842d38cf60b4a16ac67b05a90b5e33d82d689f7138427d44ff89c213fa34ac6750d291a4e33a86928d1f19d4347468d8cea1a32780c0511e013bee3368efa9de3010c7784edd8b323b7274ac6791d29399602a8e649e2311fc3314f0f816a024c786c0950b093c2e31480e71e0d10762bf81d503a618a420dc41b083a00ca784cd5d09aa3582783c57f0afa026c7294f059a3e0c9c67e4f038b561422780c0c1079a) (ReplayFast.packedGroup 6 0x5543c0846708d204123c0c04f186e013461188b7031a00b449f8c3f1c02307c237863f10ba30bc21d8c47070a153a21dc63f0f02198461a8897087609ac60a493f821e417a45bc04f186e01dc03988b7187e11841b1802f020922de0268c23035230bc0d58c4708de198444b82a5116d11be0278c3708de11ac622446fa1a224fc321804d1846013c61b8b11161e11ba868c10f20a630fa49fc0f9009e30dc1c1837f00ea190c2218411082e04123c0c66109d624fa3abc7570f01223613584eb111911be082802f01be14441b1446788ce11bc31450cf984a0c9c617446980ea01cc23450cd83520632829c04f186e135461d8c4507020f3c829846b005e412408250cb84be074c1684f598a363d64289508d8c5e4232864c5e10bb6161272bc6271cad3ef617e879905563ef43f850c78ca638fa843d0870f993f9e2088fe6a18b194420585f48fb73da434c45f5895e3de22f9c5f50ada17ca24ec4db0fb5124e3138493093a370c16c4e299c521242861c6811c523a6a860c64b095e11fc85fc6811e96198a85ec24f0cb21b6285dc35d1fca42bc23d851b1d6a06ac85cc02d0311111e0ce8446a16f12fc35950b5868e0fac1ef4f538b4e136c2928f52a167043408347798ef21f72858c7e50f3e173a72bc4a9074a395a857c35d0cbe11c2856c6c90d0542ae2ce81fca1530e541e2504784ce13ba0e6c1c9039a411a3cdc79b0cc53d463318f510a0d429e71f8563057d429633287bb8f221eea770c2ad1dc1428e32f8512a14314bc2e8509f8a7e16dc2f5509d849e1b6284dc38b068942663c687e70d0d1d263a48328a12f05440c45095836e0ae20eac6271e46075416b509387460d12848c16d0b3a07e2818d0310fe1423e2088486a11b14bc276479b8f361f3a3e9c5a50fa61a62845c20103fa05940e68032a113104c25b8fa4a10f372434c50798c6a0b843414fc78b3a3f1a20ec67b0839392672485cea0d70ffc20380c107d10386135815e81bf038406f86289e7f032c0764f2384be074c16b46fb86d60cb407586fb067d3bd631f81671d63167427c4cc5800a028242ec10d03520ada3a9c0370096032c36b43e78ec21c1a1f0c3e107cd1c9e2df86b284831b4c0a5c727048101b6036807500ee052c68982b91de9149e26a8db6829701b403b807500e221742e5824b0b8e0ae435881071a92087464b8ceb052a06544ce89a720f211fc791406d90ba3dec2e5814b1b5a13546db9081090e36fc758807300da0454689824b1a92171c0d186b1043a41e20a5c5cb029642146894447809a00ec0a6852702fa1c6438786c70a6205820a5c85d1ef6172c11e823f1dea0c9479f8d671b7e0acc132827b198a00ec8358ceb035211a40c68d9d0296013c1b88753088d41ae026814d088e149c835870e8dcf0cfc3a386e6a10342042a8501380ee404a842c0c7080d36e6036848699d333a46dc508380ee420603984869fff01cc7ff507781fa004c0bd50758c1a18642204f23871a36da37dc7470df53ac66d685cd1b7d149e01d85270a3e3ac242ed07720ea08fc11e8f231dfe0c946d68d6707e20fdc1fc84d310ba37dc6dd813f182141fe08a82b8a0ef3bfc2e583fea0eb3c8c77f85cb20ee41d468950779e4641da83ec0dd1d6941de68985cb20ee092c0c781b3034e41e283dc3710da941e66d68d4919d60fdc1fc8323009a37dc6b381e9182141de06180bf1b5a304462283f107ee410a83ac0c7080a41ce03b824aa0e3162c31a82e30d0541be31e8694a0db06dc7f14425884a10cc314506b8e3205f2834c0e30c51419e06580ea82a7054c0b7506588c2121a372c4f50aa5016602c815f0e2e1be4372906381da003404f5061801e004c82d505f88c2041282ec6e1013d416e04f9059a00603aa82bc14d02c1415606680eaa0a70f3c235835ea0a31efc827c6ff209b1bcc075504b8e2e1be2821c07d20851bae36f86eaa01703b480580fea09301b4200504784ba00ca057c07d015d410e05690430dd54116068811f01fe1c0438550438dbe0282820c07f013e047c38486dca07f022405e80b6a07b17fc303903b9c7e40e66f482bea06f06b40b750098742402281ac24f054a09ba819d02301a21bb438080fe9d1f011474750318f221992817c64308f2110a816c64d0c96298a815c6d90f9940a630182bea04f034407e5025822209f415d5023810a02b2810c70101f9407e2d981bd0d3540761bc8bcea037044414547538e2e1b4a29ec6d30ea614f280cc5550d01405e08682b8a02b193c7358e390f79404e03a82b89c5f0dfc71750118c9e39ac7a187910fe1403e0a6815ea01b03b4805c6f30dfd40262e08584a00f1cac1384fd5839e3f52802c62d0d09400e37186f6a003094416e82c09fff01b41254ffd839e0b627fcce231ff13fee323869c9f570c247d54ff98f02120a7fbc5930d0d3fd606e81049fe718042b0848a9fe30a947f7c24f05393f460e78fd11e6d3fb60e582e905a13fae3fa87e70d3e1a742aa85f70d013fa63238fca9fcf190c3144fe58b82197c1ae85129fc70e442a94fe185c21f027efc6490f893f760e381fc9fb7171c18486b29fb305b41454fd785ce3e2612c8f8905a53f561738e1a85a70b9c169441d84b2107470d4fd381f238527e8c13705b13f3e15586669f9b0e842c24fcb8d021c9434e45658aca))) (q (q (ReplayFast.packedGroup 6 0x46f62c091cca18f162c863514786d6451a0bfc19702fd3ef63238fbca21315bc8844f538caa3d4a6f1c3971bc51d1632987448e930b743a4475786de1d5a8c5c58b2315364e3238d92a1030e4484051a3870e100281ec55f207945062df91cea27b0dfc8a0510d8322443288bc2a3222d03860cd80e09e8719247a15129821e46f227ac1b109e940be1c791a281e703cc81746e583621b9284fc38b2279425e32e9128a01f064480747e18ade1f82846c589211922362cd888c962f15bc58b449d8b5a12727c9c595213d3cbe3278f2e8f93193c3e447bd8c9e1ef23dac1a70f691e8e33987a2834b069484b443b809210ea393c65b0e4d3d9e3208f929c430dfc7b34dc782a2371a3f5c37f1c411d1618187450fd5473e32d8f58a39b039404c812aa3970b8c11e8ee320e1468612e91a0a18f3da486351c985561992770c6311dc11d2617b87490f813f761218fdca38f0bc434951c59bf20afa8e1c5550aba40ea8e0c5c30a2d46fe0da85528eaf0cb422783410eae120a8dec463020946ee3e18731053546e61bc86c6a36f18fc27e44f5871613d28dac07700e217248d9c5bb049508ae0e8822b1e1946c606083d31e5146be2e483e2a35b16642f7400b807a1d3c36a800b067d46ae2bd858307d141868308058a3530ecc8214f5f9ebe15228d3c56d0af607e28d2c0250689025e04c80970b09460631f9180a347179c72251a184b600ca8cfc45d098d46761e980c10801466e2c9839709620ed28ccc65d1d913e2e33d8f8aa32f0b8c1568eed1e963d0a8cac25b04ba0e828c9c1250242394a8c8d125231f02fc3f6518d872a0ed28c5c23d0ba146261c083609b731ba437e80ad001a03f211bc0711b7108be11b857b045d08662d48218a30f059c0ab51858fca1e842784da1883212fc2504d938c5a1f6a3e5c1bd0f9530f661e8da10786364a8c1c7090de129260658a48a2cf1b7c8b351818b2a13e28bfc71502bd44fe3769118a0d30d7c89f836281cb0394834517d80fa02820efc1df0b0945ee196836b067d45e61c18078a277021489d51778da244e636f90368dcf0f4c06080b684030ebc373913883ef07dc2b98200a2eb013c36b517380921b5a832c10f20c940be0138021003600b4817477f890641343bf44f589ea153a8b8c11522a545be1c88486a2db1e040b7516b81961124828516981961bd4075516780fe02828b2c65d098644b28b1c36d06a145860db8078a2bf12dc827c413094d29268278a48a2bb01f4056515b8d4a1aea8acc10f090d455e1c1835ea2ab104c251484d909e213403c5153836e0aea8a8c38d090d41ee027907aa29f006c0108078a29b006400f807885030a0413b8628a0c71b7c831514b876602828a4c3350689451e027832d1ea945160e38ffea28706dc2a75141866638bc1af913f8b821452046c08d011e161289ac45f226944f627a8344a2770f0c05646d780721b5a89cc3af014144de31d8690a26b043c7fa5133882211ea1e6c3cd07aa1612898c38d080d44be1b5832d06a20cfc390875ca25b171435947c185ba0bdc3e0512b8c5a1a0a894c4c31fb53bfe2618efea24f194c17e82a51b9638fa892c21b044a1612891c44f01fd4486066826b01d91b961c586e482ff01341b885050da61c7c0bf511f87b23b2a88ec0d101a61b6c248511b807a0dd47115119810a02aa31ec63d0c7205ba88bcb7b063a2e4a5b5c31f06322daa88ad11516d60c9c5bc511586460c945b44b7b86460c645bd4ba3807a388a5d0cba309aa2e82889c0911ca544465a084d5167d2c5e2bf911096272c4c5a38b7904da2c5a888c1ff163207f26efc59f0c1e377a887c3af0145292606580fc948f13842718a4714961494524510186462c5a87ed0fd176a0dcc5e74ed5a2023b545a7510d84da403a885c5e50a9144262bf84e309ce383e707818ca20f1bdc0755105817a022405a5103808600fc0ff503780fe027a58cc4e109ce40da528ca51149d2c4e8818b1904ce2c4a881c26904d62d2280dc2b320360ae2880c19d032e2d1287fc03d00762d2a87ec37b06ee2eb287dc14d1d5d43e61df90d2a1eb43d436850f78daa1b4437090638de6418a87ac6f301dd43ce110824a84ff09fc82f50f1979e13545ee50db8b9a436a5a9cb5316e6064c5b24b538342065c5a950dd870643725edcbcb09aa2f6a877cb2309aa2c7a876c07500ee0aea528c51f14a143ae27084e3036e153c03a82baa0bf1384273905ea1d30f441b04b2b809e012c59550e797d62f7c3308b8ea1cb439426a84d317ad43965e484d1178d438e27084e7036205ba870c3d3207d437e205848c8fc3019403780c5018e1f8286ec4e309ca11741b150db8416090286ccbdf09aa2f4a86bc38706892e161c390d496e32e141938b70a1ab031420350d3818a1002868c7190d8d417e0d7816ea0a718dc275826e9f8f2e3c1938b7496672efc5ed844f166524fe12185ec85831e3c71982c0916f1ad4740488d85e218e434a4511824e048c019450d8b4a191c71f44698c823f1a21dc04b18322c3c588804d1846013c61b84690a2210ec06f9053127e30fa237c15504c510ee0278c37009a308c234850d188e14442378b11161e184c31f885d051a30bc60f843b187e109421b8c35111a305244bc28d0f03167427b4469809a308c0278c3716222c3c45b818d005a) (ReplayFast.packedGroup 6 0x43222eac6970d761fc43c885d50c5e4a848f491c9159e147449fc5990b7a24fa2eac6970d761fc43c887f30f3e182c32692a115920aac9518de908d208ec121851d159e19a426a85a50ba94a8e1598a4305ba347a950c6970d760c0c15e830f1afa12dc9508d77251e03e4630844908be321c828c0cb20a14a862688d7aa53f16ec1f1529d8c0a3c8294dc5fb1e414a661f885d2a44b0fdc2c685d29dd716942e742c58c16193412a8673096e104c84480f90c8611141c49149058a15747758ea2a1530fb4854417782ee4892775c64301f213643f987f10f421e443e284091f4a111423e833d09e2199c0ac8eea9f9b16ec7e65297896e455294ac4af1f950a86026804b054148ee2c9923aa5270d1422251cd8c624732948c3890889182e16d82f12502182c1768992a51f0acc37cc2ab1a55182e16d830304aa193430587910e661cac81d82a70c624734138826f053a0a6c0cb817d0df2419a0bec14d02f94a3623f84d6a5170aac14e5289838e16f41218230a50f11d432f87eaa50b16f411952838b0608ca940c64d0c5a40f20bec71f0e2e05f47a18160a4ff0d7423d503d84aa0c0c81e527d838e08ca93dc5710af217b293cc65f0b8614520ebc1d703ce161228bc5b70a2d496671085168a83150432f85b706ae144a3e5c5b30f95137e7f289b684af137c12b86d8a157072c855479b867a1e6a7f7c2a71fdd428e8e18f68a123170c8514e1f8b6e424429f865f1c3e3aa2902c4c1073e481492c52778b3217b293ac5b72121492e0b6924aa18f169486350a18b7e196c850526f8b161a027ddc4d91f763e0a803d0070fc50b161818255094e045c162869c8acb1f8c3ee87c50f0a1592848c59524dd42361c784009bd3071c848479b8a5e1e6c84642c59bd20b12283c5250a0d49ce32387b2a4e3138c2a48bea84e70944139503b860a16cc0de903aa0df0bbc8374da1a16e15e46d0526f8a7e17b23d7c5b5072a1eba91cc39924711abe35686af0b8a131a27bc57b03f912a62ca84f6824f049c1d284a8a4db16640fe526b812e0502934c1291e8115162ce81c70b7a090c2f885ed03fa1514869473d85f21cf2933cd611ad2198468f44b989723ea292dc65d0c51382e92d8e0b24ad47c635791f10d653e260948f88a4cb04a425c82d724c7160c253526180860104145525f8b8e42da896c4c1225942de32e90b6a3e316e4360410b821647c28e9c7e71e393a363488e8d0d29159e3378566a07b470c8e9460b8e7e40f22b3c5670c161f14719903d8fe2429a2b3c567207939f62de8e7ca3a316f48e8525d8cee171c73e42d382520b4a92dc65d097e1aba839c07120e549662608e30a4af12fc712522d819648b27d7cfaf1f1e3f3a92acfcf213a1f3279bc3091e6d4276326909c9f031cbc7c0502b8ce60954326902b1f9d494e2df8512970f08f45c3524f847a493a928c7911f9d493e2d485d2a49b011402184fea49707dc09d82829f9f19347e74fdf89b63f7a924c5bd0625491e15591c90652147411d85eea48b0b7c33682f504aa19642ab8dfb0d0549066fc9240a487468431452418ace181c15f47218e421dca679ccff19e548fe01f804102853cee12c8f3aa47b0dec36a523b872a15aa91cc5b50ad53ee67dc9022a46f0a94138523580aa015c28d52338b0607ea38ec17b0e3a1c0a529c5a314a548c61cb83b8a45f04a48f24cff863a33fa284c5a30a4a1924284522da01a03f2915c5250c9219927dcc37b1f7148a608b8144a44f03a404e814085870bdc0de82c29f5f0bd47d752258d861c0a911c59109d9488626d85ad0ad548762d3921ca43f17241cf85849dc30b74770521d87de173a8edc2dd23b5055e12d8156a43716fc32d8514a433059c0fc41578392055a90bc5710b0607fa90ac043007e07da850c1710a2916262c490a0a42726f417b897ca42300bc0954fd981ca04aa320c6411fb1483e32f8ea8a41b0e541dd520b825a07fa904c335074d481e504823d12f93e060b88eda9cff0b947c04aeb8b4e39fa529c5250ba1288e5118a53054a29da511c2ab14452b9e18481cf05a92b765758add0a422b9a574c52f15d1481630c84a8a40728144d4817912f93ff61848ffca377136c32b81792375480668b832519e147fe0d982b8a3fb0e2c2a94b878b5217425c1c51d02b213e23efcb8717061b62252c7df0b06129274bc2311d2e08e28fdceb508f547e64d482fb12f9288e1568a22a3ef16740f184f909fe0e2c7224f5785720a22727ce4f08163d5c3f751f58b3217c27bec1c91ef947ce0868104a3e3036408247bb8c6647bc3dd91e8a3df14bc8c551ed8ca637246fc8e3f0ac63a728f5ceed0fba37e46e486330b1e3d9416186030ac638fa277c58f0c6613ba8f4c52f2391462e2d4918a8843107c28884a3094a10841d28032883f107c1d184a0a39319348e451e7a0360a120abc16502ad479612c8f40a3c716648f0c1cb03f1477e818850ca3bb06dc2a951db854a0bd468b51d9854a0bec68b51d785be06f477691d59d3e3a7239ac1790e6a3bbe2908eeea3a70b7c34187dd1bf20be43298e9d0ac63da28e2c7dd0ac647128e8c1c70b3216121afc38506bd473e31b852f239939de2cc839f1ced3cc61cb84b11e61429685285d09ed33da471f4fe1a0f23a7c7f051cd854e1934332511d881e4472804c4e32011)) (q (ReplayFast.packedGroup 6 0x153a81cc593096248c234dc69b25aa17f481c52d59c7e17dc34d50a78b161a0a28ac251214d0d7e28d8515066e0d7a969cdef0d81074e12f81d305b1406e14281a92035384e1a184448a1716b42854215842a384a8e5c2fb23954b462e586be8d9f18242fd85630aaa1b3c15f52cf8c1218042fd82df238b0be4851d1c3214647143414f578c86010c02082889d17190c03480430082019c7ab43e787ee1634927428f88a63a2c1a9828f07ce03f2966c6f501d94b2e2e586c0a0ef013483b52b185be4ac2964ce4b1d193f763608efe9e23192c7884f598b6e3d62545c5991fb91ef629087bc94d72a2c0b98a6a9ea314847a8431b8b4a191c3f287e30fba1e7c3c88dc90ba2199418d850c86431e7c19052c7833613ba7b7c7851edd4b166ed8a9ea4c704a49318f3aa1a30b7c4db4181a1a20602961c2fd0f314b0617c9028a57f16cc17f869ea0531a7c34e856320514af60de9238a34f16648d385f0a01b032c80651fb8c2218348fd8470a577147c50151eb85f247aa95cc5a50d3d40f6329903ca03f0b7c80f52b7870a06c42a9527385be1a1285dc5c121750c8619085d09dd33ba437847798c92162c29290be8a13162c28487790d011be617e86f8a063191c818927295c3149428f8ae0a56b49cc1fb8df4a433072490c52af87060d8a250c39f09821282789c593095a18042fb8f131e413fae2568e431fd61a743c686011e41248e2cc89229fb3025c7ec5003a006419a955c09102554aa61e18c90a2c30e3c8b052a7855a18c433252518ca21eca914c6470d3113e631f84f8a367165c6f050fb8d921a1a201c2fd095a123c2018798a0ef064487d47018e021c6c83b518f80fa02aa05dc0bf231e46cc05d4b838c621cac3c890351706473236dc6711e4e102c36d51e98d861c3408e51d38c860a2a7cbc3131fd93a6e17380f90c863e5a62cc78d23a52ea62058e9a973313bc7608f828d730dd41bc919a839b0bb407c8f67255619041a181cc853b4aa4316867d057a1ae418682550c9a0bd415582df15ca4ac4398874b0f9e0a8414e829b065247240c9837d15da2ea45cc82b297531aec6954b9985be0bd417680f918b12bb606586d68d734aa431686b904aa0af432682f505562b94398829b02e20c3c9444ae585be48a256fc3970ad5257623f8fce8f3711fc92846b98f364ad43cd867d0d722ea44ae4abf881649124aec2df25620aac17a862d02e60954339864d038e0bb45cc8abf12ba162c34187e30e661e443e2829d0cca113428e84691571257656f895b12ba4aaa55fc2df25620aac17a862d02e60954339864d1dda1f8c39987910f8a0a748f4844d157d1e6e3cd82bd1bde1ae417a92a68f37190c5d4817304aa19cc32681c71bde2b0c576896712d24aac57284d90c5e47a43e787c30812102c957879a97534aa45d492b58cfa1ae415982ab057a0bd41878d2aa567400c81b52b18c5a3f3c3e792299bce1b2474e855d0d053ebe07c8643256211025d4d2a901f20994208867d0d7218b4224817305da3ebc2558ba90fc61ccc12a864d05ea0aac16f829d15d6317a7d7c2ed0c5a0b7c07c8643088211f49148faea56311f47e7527189c249c2932c2eb24c939f633d8e7ca43f19e490f52af896e2b5a956cdef0d754aa66f792a8a557167417680f91ece05b40ff8641068602948d052a982e62842951c397095a0ee27d3c2f11f4d1e6e07c8fa5088a11f43cd4e258ada3892950c09524114a3e1c68400a5030fb469d51c78b3e471a929c65b24a549fe72d87ac88af013c0258456a49b166c92651ad80d2010c020806705720a0a8bfc52f1d19402e29f84fa9ec70fb48c64eef8f2a135a74fce9f1dc93a362d383f10b9d39567c187791ddd386633b865d0c5211ec70c810f01be040a6f4ca050a4a28225d4c6811e3a162c5534aeb8196402a565cf6715952af60de82be957716345754ab785be3d8c3424a3d84860c32305c65f24fd0c0e34b82c58c760b120b9c1731d450a0612191ac82e705cc30582810d2e0b1625d8e8c850318ec0b9c17305be4a020bac0f91ca905ce3f887330606095432682ab053605c43f782c502ea05cc72d87910d2e1aec51e847f1e4e3f3c334862f050128f63f78e5b0fe228f42fd8f21152928f615587910c9a095433991c91f9e147423e8469156e13648f48f430f8a2af455d84090b6e16642f585171f7e0e1c2eac33306890b160ba81730fde396c15582b30c161a5c35d8d1f05ba28f47938a3482eb11243f8873306061a5c32682550d7605d407c82ab053a0b148288c60858b1a5c15e830e850314742348aa482eb1a5c35d8303057a4a9a0b9c7f10f220c0c34b864d057a1aec162830d251e05cc0ba8ab3055611fc6f4417586061a5c35d82bd061a4a3c25b841301f2190c84484450712121c08a86f882e70c0c34b86bb057a0b14186928f04ca2ea45d387f10e66193412a92a114360aac14e829b1a5605cc0bc8175082203e45668c610cbe419c14086f722fe32f2162c6970d761fc43c8860b0c9a17541628ab3055611fc9518de98cce19a4317851d08d22b22162cde90c5e13a41818697057a0b1435d92a7861e4a3a6f4c60b06061a5c15e8de8a54b35142698d3e9bd3104c25b86790d760c3c5d389fd251e35ec31f908901f208dc22281490712134c6b98d7d038e37a42008b850796) (ReplayFast.packedGroup 6 0xda487e836d17560d8c2248101052a4c745ad401380b22eb40518b7d007215341b086f71c062c2402486d10e2203245a5826b01da004c0af40c980b22eb401c854d0146380c58480490da21b7c1b086f700a603a431284e709ca183c0218eaf04ca0a1c07680c9019a00cc59d808b15f6418c8be4eaf814603a458c8b6f009200e4270828d21c62d6c86d8bb49c0701645d683610dee153402980a316fa00e42708e031696010c8898b3b019a03b41328269051a438c5ca8b5b176a07bc997913915f5380e1b086f700b22eb42a680a316fa00e413580ed000e004c7574baf834e087c732436180b22eb42a680a316fa00e42ba856f1c46013c026804917562d6c584836100ee0e0c1c28e65175e2ed410f866116de17bc2e68a0686c300e402c8bad0a9a388c0248b09009e2eac27184e506c20f6c5d9454d86d20de41b6932b175d016605180e90c4a183c02c82ed050d01660518b7d222e016459d80cd01462df42a680ed0dee1c540748b191696138c273831d173e1ed48078b5a8a9b016459d80a316fa153407480390c2e188c312861d09c2138c27384e50c1e09ac1348b4b172a010c0b790e31de20a340f78077176a2d6c57d804d206e1b8436a907b262e2eac8748f0a80b3028c5be803909c6139c191831d064e2e545cf8b6f03c604cc3da8b4b15f62d6c135814d00b241da2a6c4e109c6063c0d1819f176a2dbc2f3838f0a99028e5db80e90c46183c2218039209a2dbc27180a31c062ed40d09329266e2ca498b805b0ec2043493086df25e21bcc1c69301090e2eac22480eb080200541df8350a66f49843799066a663068483d52f1818a03049988afaa09b4bc493086f3209a2bec01f808b03ca04cc5a58b9504da03b406480cb1ca6014c5945331a6222c22826d2610dbe027c006904c9e9f08847a7504da09a4982994c04d219a2d6a978cb3b24c21bcc82a40a3807243345ad804d01462dbc0c993310406082c5849105266e43345ad80a316de064c026932900724bc299bc0a316de43345ad8039009a49840c9933104162c2402882030de6139c2728f4f0122019401980c901d54cc65d6933126520902988c07d013d028e0518b0926222bec03e926126671b7c04f531183d207945a590cd16b649843889332a0bf033407640a3a4c21bcc028905f1696028c01f80891ca603240f48b9504da03b2051c039219a2d6c930871120be2d2c0c89329009a1b7c57d910d172a4bc40519063a62204dc5d8505fa4c2417c0f2826520c62bea999d10d17294ca61b49332a4c3433401c8b5b009a4ca436884e309ca0da49999261176a0dc45d58361079e2eca999c4e109c64cca99ac06f05714cce8a190fca663138427185cb0b9a15245da53298326065c5b7932917694cbe02681970da14cb62bf856f03fd4c5e1b4931706e24cae9808baa9633189430781e3050e2c62994c4e109c6442c5db532786d24c4c87e531fa01e2d2a984d0cd263e2df488bc32716dd285617e8a1496f715fc2b7930896f32dec88b8b78a5eb010497a451f8a42147c50353258aea15fc991c05100aa08e2990c2f5137d4c7e27184e7034e06327abcf5711393e56077804f06e23e5298ec4e309ce06ac0c6531ba6362ee280ed01d06fa0dec5e3501da03a2f7286bc4e109ca435a98dcbcf0a0a2d7a98ad31517d54c660d7907ea30b163c31991851f054c5e1bb837d175d433627184e721994c565b38505178909f613e82b2a61f2fac5db84eb16a14bf62bf862525f90e261c4930e9f8f0e4498945ed8aea15bc2f685f11f8e49860db9260a62706d4918531195f60ec45d6530f89c213941a24749855a1d22513c2e305be289a986c6230c1e110a8cbc649232d4c2e0d5818aa61302940ff5307872248c2982c07100de48c2981c6230c1e1112980c4e309ca11841b152ff8b2612cc3434ee39dc63bb297ed19305ad1b6e32a86daa5f715fc2b781fb0486091c73252f789ce139497b52f996a22e3c1358b24a5ef144474a52f5825e03c409c8f0696eb17345ba52f397360c8c5c752f195f645dc59d52ef8daa4bb671186e10dee027c975c00d01d5444e06e9112a5d30e442a652e789c2138c03783fd0a9949861c79230883b190c930841c9d570e347554e5f8b16397a972cdb509aa36aa971c31f1af5401e26984d11b491a2680386889f0b0b7c343449d8a961e9c24e4d9788163e12620cda718820f0c6cb47798c5a1de2970c51d09514b7e6d68d9d0786311296ec65d083238ea71cc39f1c714b6602f806325b2121a96dc3ed1ddd4b6632e84111c753bbe2578eef25af396c3648f210bf6490a6fec6491bf94b562d89228a3bf017c0318486864316fc32d9234863716ec2b883cb0bd50c56316858b0b4a191c18d8321062a0c5c8524321863618b42c585a50c8e14348ef83210fe50c6e2c5862d063644aa8bcc65305fa3b6a71dc05300ae11ea71bd1250fd91eae2278c968f4b0c9418f8d4e8d9b015c8bc45b58b6a095417a865902f2142c3d287ab1bce1b3439c8ee51c7638da95ec1290f611a6e2d9869aa48712c478e52418826398e25b84a09c7317141f447c99cd638e43e4450b8caa142a6e2c6430cf215f41d29242896b0e7c26084b48c0f19cc34187e50fba490495e460589b2163c7318eec877b18142fc85ff0c0e37121dbc3bd0ab60eda918c4e309c2)))) (q (q (ReplayFast.packedGroup 6 0x121c25d843e96bb12cc87d4b5b808601142578b5b1f063e444194b5b8fba1e14761881c916b164c798448d897612322f2c5e5112a0a9445a448d8b8e019c020804500d610fc5ad848d0d56121c20884450c763b7436045e585560ab443f448d8082011421f848d00ce01ac243801b003212fc095923e891b171c033806500820064022806900d6073c184848d087e2d6c7338fdb090e130c208845d016e3a5c22282350c761b042f285131bfd2d6e0208045168f183430c8444891b019c020804500d612347ed8b418c1a186432e8487088512361848041008a3f443098ed70c36399c18481cf0b8e019c032801900d201ac24384c308ba02dc74b82351ba2494c2f286c10c72154a160c2c1091905f60c8817c965f18b4860436380fa0d8c8c74b2d92c622fc745829d04b2235231cc6392499175602a80510b0615e411c437f86fe1752070c0e120964482591c64305652c7e1358c5c95ff14bc2d2858f0c8e1ecc3f98d9320621e84823485d879e217253ac013067a4c0a1b0c013067a0d82537c013067a4c32533c3d110bb138c27291888ec30e3c537471d865a0d421c4c71d01f9005636f86f314e9004e00983890029112e1b68e22850f0dc471140158026299c143801508962f740cb90cd16c119865a981e51da9112e00a844b032e004c86b866109aa2d7a330d0cd050d112e00990d721e10f9605f8f4e802b0f940098b5b21ae40742718bdb08962bfc00a8e2f08d610e4597875321dd005614382a3089619841f28aff0026435c80e85911776004c5ad90d7178e13842728345087201d487786d100b61d4c5b486df0ec21b5c5979111001a00547fa80a108920fb48b1444b80262d6c86b8287203a1384272843921de0d141bf859116d204d488843e589aa0a1c0098b5b21ae40741f28591163e00e4368805b0de61d842258b692222217409a8afc90bb2ee4075875301de0054596826506aa217498d4b1f80262d6c86b843921dd29d697580a08cc300e401d803716ba2bc22c8d0cd1695112e224801321ae2ee4027844f165a04347fa8b3f16d210e458f43e594ea004a143c01321ae43c400990d7050e2e0426a8b7e850f2d6c0098439168e0f9486b901d09c2139425b834506fe2dbc1438b2315fe04d436b80cd16810a1e255862509c2183c33084d521de2bf45dc8135027e44445cb8287019a09a45198a4b14821dfc2c8844b1bc52dbe00984e109ca0d141bf90d7009e2eec26a8bb896d3033436b4b478afe15bc27184e716de06840d1819d032e2da45a38b5503c6383a5b7c18f09c6139c5c58195031a2d921f2c01321ae40742718bdb21e22dbc87783e51702068c5ba8bbb1c5e11ac3a98b2e96eb068c01b804f20f64bb21f2c01316b6435c8788b6f21de2f6c01b901d008a13545bf866103460f9424b8b751772013c368805b0de61e0c2ba857d20ce120c596844900a6444c1f184c696eb004c2718e2f08d61d4c59643e580262d6c86b8bdb013a138c8888b7517721fac1ed83e496eb03348ba4b6f802610e45ad4b4f834206640cf8b4f04fe2e2a5aecaf504fe2be25a6c1a3033a2dfc13f8b4c96b7004c86b90e49697013c0268b5c94bb29745de4b3b831e399476a4a518bde1b02526c5e90d81291e2718a4714a2147c2978a4c80b31384271805896630be44db4b298afe15bc0fd4b1d836e385a528c4e314a2291a584c57509c215bc2718549262617c257dcbcf07862f02577c6e3013d29d627084e51f4529be27084e30bce3ada533c4e109ca426a52ecbd7089e2cc2389c19d0dad1c4635284ca8dbb163c3198e6c8c0b2fac5ba8bd287cb435c02285750afa188c31284e300ae1fac7178f0707ca10e423580e68a9b0a5445443638dd6027a0b7c3832601004e0098b1d1e9a05bc1b144858c2e188c1d4c05300ae11da0b7cbb309c643745d5816f00aa2d6c1d48bb50a0a20ea1d4c16f041b0184031923082df004c58e804101e2394c03d80f902de2ecc22f8b29041a2ec422483a91676034482280ff0dfe1b7c2428afb095a0282242c16f1766117c594844900262c7407c804101e2394c1d48b3b01a203fc38186ef090a43745d58089161244ec81990f917590ea60098b1d025e04b458b417f89861aea0b7c013163a0ea40898013163a042c594820d02de3a54097812d01f22c5a0b7cbb3099243745d5860516b6004c58e810b165208345d884e301f205bc8b88bb50a0a05fc5db82990d4a2e7a0bfca67095a29720b7cb7d00262c740858b290c0a2d6c14a80f9176643745d584e109ce15340b78b4b21fe0534243839102fe2ed2302c013163a138c27383a9022606342a6c077090d0ea60098b1d02160d8e594820d06c3188c307843c841b004c58e8131167603440098b1d027a04ec5ca8afb00fe40dc37086dd0e261c2408e82dd06464c245be8b5b04fe4c7a0afc5e92109032608991508147280c4f5834f13b901662f185488027004c0518b7d01d2067c0cd8b6f16322d2a009c05900262ca4065815f15f6083406480ec841b028c5be826b04d22d2c0f78b9482bf004c59480cb009601645d680a316fa03a401c8aef0aea13842b780c901da0994135826916962c6414690e316de2d6c5da90fd0bde377c14a85cd1bee29bc1208a750752083410286048193032c0258bad01462df401c84e309ca1bc437b86fd1c46) (q (ReplayFast.packedGroup 6 0xab439d84e90b1e3bb43f287e30f421cac3c880190a3a153c33284ef09da19ac301864b02ba0dd413880410bc600d4129803f09aa2fda129d2ef000a001c82d4041807e00d45fd8f7b0ea64bbc63f804f0ffe11ac69a4019855a1cec1718eed0fc61e44395863500360194020803f006a00640218045016a094c65c8bf91a5e3154616866b02ba01241ba92ee84a70ab401f8035008a14dc29a825317ea30a4024807d1d75094e29a8537055a010402184eb20a6312460e825322e51cee02180450e7613ec419473b8e762104419473b80d201ac23d854e8d6f123435b847b12851ade246895f055a18c400d8877108e23443e0873f0f2212347a189510d6e14748e488ba8d6f196c00d801d00d20624754450d8a1a34741368c548a2b09a462542079bde081c39d89570a2a08f43a4880b040e257c0338069242a1adc46882e511320aec1568cf890171cec00d806500d2092a3a4c73b0d2e1af23a2c6431be11cee28a82070e7637bc4af92150b3208ec88191ad039622643a488d08e7714542d9820705b60bc439d81bd0e8a22ea39dc2071d9d1ade32382db0a2a081c81d825105da226228ac01b040e37bc43b450d84ce2c7a1d5c2df060b0c1446b42078036081c1d587dd1b92215c18388a28757081c28a873b095649bc31688ea840f011410387e51f663c7c40c88b71ece24f2103c06500d614542e58407007e0fdc33e86970d6e302c0228d830756010c6618bd10b4a1cec255880b0b1619bc00d879f0ad6173c2e9851d09d646dc49e8867040e1432405c3f70b161fcc3f7879f0d92174c343823b05b6485239dc5150b9619f434b806500d61cec20386b709660fdc6d5473b8a2a202c475862b0c8618fc4438aff11bd145628a8a070c5a191c00d886f0b6623047bb8f1e8d3711f46e645158082010c28a86431dbe14540228f670b3223042c9801b10b61a6c42a88c90b660bfc3198f690ca6227a34dc8c10b26006c39d82ed008a3d9c00d9103107206e434d886690b70b6c8d645159182164c478851510b6407c2cc886305b6440c0e582e31105218e42d85150b6623c446085931ed2191c42388cc90b718cc31a88aa8a2b23c446085930036214431a847b10ce0b8c7768e6d0fba21ac6e48df909c623d471f85b110b6145442a8e77252a218a47ac01b0c8e21ca478c2f90b32006c17f8ecd10a91f6e32887da9183006c46d88e70b32215c44382ff08f6237c2c7801b10ae16cc01f80431fc223040e581fb05c608ec89388a291b70bb48d648d7837a1a6a45bc62d0c6a2252455c47b111521062ca8840908f166476648418086011480547258f661c94937483d8fe61e7c77548398082010c90a828304760a8c77148259b961a7a410c04b15d920663198f1e89f7165427d4587872e12c4727401b904a20642c3801b114605cc4608821110e12344788839095612bc46d8129247d20e62c7862f0d021f8c76e8791239e239a412c8250b0e206476e852f107920ae0258f2c904b161c274801b0d2e0194034806b1dba154c20386bf007e01146098d89075e36ba410c2591d1520766ed8de525a920662c3801b0d2e123476e88eb09d20194021804500d201ac5038553080e1adc1fb8ea11b5d204e30087b28b0f010c0228587102624f22c3c043008a161c409c63f1f2118e61fb90b08b0f161c46f848d128618b47d987e30f224724455458780361a5c0328043008a01ac28e91b711be3b7449c840707ee22ac49e806700d21afc15c82ab1a7d123631d85868037006c47a801b1dba256c034806b102618e42a9896310321234132896300ce010401f8043008a01a445f82b7054e34bc65c8c5517f2352c13683b31a3a1a2c6a1448d80361232409c01b00820114409889d0c8620747638930903b204c00d8edd12b6258c4b3862d1032490c3f18791103a193445f481d913a190c02080450cc6199423e82a30886189c7ab481980ce0194021804500d201ac28e852f236e251a409c01b1dba256c4b189670c5a010c02284b324de1f8c3c88813236e14748e688be9027258c4ad806500d201ac4a285530a5e101c35b83f71b5d202e0338041008a01ac21f908f0889161e0338041008a01ac2c3841116c1161e020804516dd1236596889c88f7010c022863f0b2a13fa00dc8410082011423d843f003618442098411105620945ad84bb108d006e020804508f610fc255848d0b0e110c31586430c7e18ec4058833108e163c34087e30f22006c6e788248037019c00d84c3020611d223dc48d0b0e019c00d806b08fa121c20890970986206408188132562182c23d864d108e20e41a38639116e20cc41e862f0b463d422c3c067008201140358b40891b019c0208043008a01ac246884716ea2dfc40e8411090e10fc2558821122a241c4958ba90f161e343cf87e71f0624f48db84ff0a3a161c2ca8e8d140d20862468847103a10445ba882111f223f478b88d6904312344238b7516fe2074204841100820114033806b090e10fc255862d00862df48db84ff0a3a161c2ca868121864b24494481d96fe12344238041008a110c23e8841104218b4768881c96ff2dd424688470c7e2df6420882b104220cc257858f1f061f943cf917f1dba20f25bac48d108e01040228b75096e10fa5bac06700d611f4243925f10820c2440992b110312dbe25d844496c3) (ReplayFast.packedGroup 6 0x12c471446078bfa429a1efc2df0c0d0ef61ef838f20d50b961c7840685870b948f281cb04b219042ce816d241508661de81bd0cda162c2d4823d0d0e1f943ee87230f3e15ac6fc8219042e493c5c382c30782065c7dc47638ce22b7a3acc4d109aa3632139c63504e5177e6638cc10a0a32c21ddc58f0776177a01dc037007600f465f81e518051a6e7a08e0d04c20e82182d283235d09ce01d803905c209ca05dc0bb1bde253a05dc8e301762404401803b007a164c2598305230a1d9c49a87e51e3e18d40e6888e87773b044554305806e00f490640bb806e00f405d88e30b260c1444e8924860b238c2c980bb0d36252401e80130cf20e7c2098e7723a226dc43483051cc6255205dc8e30b2600dc451803d113e24941cb83bb0eca1d6445589350ec61e1434d8949100602ec0e689b705c2223a455c03b007a18cc27840bb8b32200c01e801301763edc7a048a39146227e34d8949007a004c73b90d08d3722ac34d889e915712cc471489f91c6162c01b803d0d0e1f943b383f7076d1a6e45589b703960b6c471889f124a0e7c25b869a91570b8444788e3100600ec01e81cd126a12cc8c248a3895e249244fc5cb113e26dc2c58037007a12c41cb83bb0ec61d9c3c287e5248617ec31a8491111e045c8f2489f913e200c01d803d05c2223c47184b1230a073449a489f9292162c01b803d11c6227625883970d0e39341dd489985c60b7c5124895832645da449d10d04da1c5437b8f3e8033006475548918032464a446c01925f9222e00c92f6910f00646e246cd80321b32441c0191cb1073600c81cc90ff00647e644218032108243dc019232921de00c91a08a23006428844938032124a439c019211521be00c8f7e83ab00640ea486b8032395a433c0192011106e00c841a90c70064785433980320ce242dc0191b850e8600c83a088f3006423c48578032394a019c019006501e600c80788f8f16e4924473f81320e9a2efc6331cc1091639f87cc846319dc92d40bb80321884130825f03963f3204ac1cf0cf63a5c11c82310122025412285df0f8e189405d42d180323dfc31381d505a2045c1798fc08f8708dc898463789b218dc12787c28e8b0b9432180f9024a3a6c3a2931908811a3e2e385bf031518f631e868e8897013c225441d84b2107242ac03b20ed2146326928a901718cc4054067895a019a423c2fd26410d7e2bc835e8a1318b428440b7818202da38ec36b0e39210603892e69073130471c48338c863e2a142c6430509207625f92dc903318c492a480b8cda3eea2b2c6710ac920161738f888e6b195c39a47ff8ce244723e8c65f21751d56336923a8ea70bb492547498ce248e239fc63121391cee1938cfe8df70bf48f646ef8afa46f235bc38f1da5028601e9146807f0ebc00586e101420014008803e89df1b246f3825120f2157415f412580324794172864301f204946f8816508f10f9e32891c487a3014402b83d107c2213c27783e709911a6e09487d087cf209c02b8051073e0f8c2dd883f24a21fcc8d788070f3e0f9c40f44ef909e0f4425e8843105e207c32384ef1f4e212a277ce431d321a6441d85a1091b197c91a446d8ada15c41f143d1909e13bc236802500c6208c40f83450d360f44266848d08fa2074421469b903e12cc2f2cdef1095166e469896102e622f229ac0cb0df513be411881f0a6a13bc40786351e3e1f746e492d5108514d629a881b102e05cc4214535903e208c27784b308da0f44266841924c513be27784ed109513ee17f880689df13bc446896089df208c32392d50fe21e44425880f0d36203c31892d50fe21e44323846d09de199c153881689df015c029847f104e106423b861b102e49940b9881a89db166c837448d8832015c0298f6b0c1a11da236c4cb08d911ee64583c3191d11b66f7882307a20f7641784af10950f4602b805118810d467938f030a9502ee89280ba85170534070428987ba0f642c2425d8c860a22129c45f1f59081e4d684b31379041e0868103020e11b406f41ff803245820fbc6ef0eaa02b4008835083130cb41b5834082bf00dc36340b787a202da0aec38d02bd01ae3c887330c9a0a9c8e6829b0a3a4282034cdef0d79019e1fb8f270f0a1e4c94640458c860b9414240438c86097414540418032014c75f403f807a0ebc1b98f54806b15b42bd81fe8033236c00c401d8786367a00dcc471afe084c67640198036201401a823d006a08ec00c803f008601140fb8041003a00642468957003621bc7f0859311cd0196613820b199d011600c801b10de0bec458404185d2232a01ac06900ce0aec00d80650032092c24685e50d8233e200ec019091a006c021804511322144449858b0b5208f443f8895116e179432687bb214a222c28e91b68033006444a8019091a22640208019108e220c246889905be18b400e8035225501062c788aa806b1f8c3c891c910fd007600c88950032147401a888b040e227400d801d00d2148444881892435006624682070036019c032806900d6006443d896705c6010428e8035128e3bb43ee85991bf21f0476688d48083081c4b1804108f62512020c48d040e259c17186351dda1f8c3c891c9117d00d6021804509f50066034806705761adc00c847b127a006c00c887305c6166477687dd1bf21f0476688cc80330b8c31a806900d6))) (q (q (ReplayFast.packedGroup 6 0xc9c07c82650b96235462b8d4501de1bdc37184d11a820e3486a8bfb013e01f420380c1185d23562e588d491cf0df4077875d0dee001457748e381f2190c09f88cb0c4e3f4a46fc0c110d10bbe17792ca91ab235446dc2ef0d8123567e9862711a9235e11481a48a33144c6e3851891ab03e43218149170a1112468c2ed064e23361928d1c919743545c2838d0885232625d86c0918345ac24348bf8706419245dc44f122522de14a88ae916319dc33c84c89157303c6c28cad00fe0cb410048a3914622ac0d0819319a922ae4518cc9032e33da451c1950346067c665489f86e601f4100489d834648f2006c20b00192266801809e911f223c44c8c0f075a300a44cc3af07623612447cd8318160ecc6d5488797de0f0c602479787da135c3cb87950f22396c94d866690d30e1c203484f867600ca405c6351cdd1fd6270859d0b091f4e33883f7072e174c3dc8e5b253a0ad200cc05100311f161c390848eef15f42ba83e28ebb00e487b4001809636e405680010d8d1bee06291a287cf03748f9426384a20b7431a83e6805300a4131415582aa0632365cd4109aa34fa131c02704c519fe02a81ab00f1149e2938dac8ceb327465585cd195d17d62b9856d26451686329829a844f089c78085848b0f156c2fd867f0915158631a82e12079157e32392a689ff0e8c1d2803282c30584825906689bb18b49394491992e42cc6a4445784a20b7415f44558746221a1a0c4b3068110f6314843d067a004a215cdcd1f1e4002201c2a70c9a199a1a0c2fd0ca60b7c12a86fb23861f747c242d1872e100a14bc0751f3105a60d881b704b9024e23685f0802f12ec04980171421034e1768fd2802f0b440b4801701a6024c214840909560a5c1a082df04ae27421a0ca7d152218cc78a42979ece0a5c5138256852f29f444c8a370c6a094414b42d182d2005c0698093096e12ec214840909562b5c54682d1148a29b412a880b15950b462048635248a29b214bc5650d0905a604984bb1422024c25b89f70126213c0b442578b2642647934169802e024c4e88f150c6a04944ca40178126104453284b70126104455a8a97072e247c48d891d09762b0c0698efb084610a42158409095605a451f82d10fc61f743c28491022e0a5c542845504ae095408c811b0f8a136426e86c3002e1bdc3a380ed16362c841ba834088ab18cc7b38ab885a3164c208891f1f0a0494542416988221024308824f15823ecc40587e315721e448e6851d0f01034e0498411097612dc0b480d3156a196453641699586196453c40d38822024c7898a970cb22982049c411096e05a41688455012619445148f131471024e22a816905a2024c21484110812184425b84ab1476290451984570b0e1f4c31985ab140e292c0698a4e88ab05a404984b709763bec2088627081212ac31a84ff08ae2a742c98f1f1f961f8c3ee82f31b921a642af85b30f8a28641288fd115110b460b480930852104420484b709560b445038f6708a913fe2fb865108ae2ac222ac45508ae17dc31987d315450b462148411081212dc2558f6708aa0b4431984579ef243147898a9288ab2ac454e8ac70ca2164c3198fcb05fa29a2168c4290856189c25b84ab05da19045638aa30c3210243088f131ef2390c3198e990d32168419882d108aa3a8c4db80d3151d115653880d314e50cc691a894c852f0b9c0ea41698976024c55484b70976102404981690f1a3c845694169882212ec3fa81690fea4b0c53141698ca21a7434c8e9905e6168431384bb02d228747e88b3082d30bcc30c8627097648d452d886f1f91034e29f84a8812712dc25d80d30812189c20882970c8e108c214842b0c3212ac2b087f10fde1fd43bd87911cb61b2c23f84d708a6115c22a83eb068e0cc40498f2111de23cc0b4862f0c622a940e68a3482d311fc78885250ce9024e23f8611153e2aac95a8acf01263c4428e852109522b22049c5bb125e105c311861f0c2218bc3188ac91486165427f8169074221fc23c809307c511565d492c48663191c23f84d708a611541a3836d06622a7c5558acd256a17042898acf0a3a14fc331862f15910cc63d6833106a61d7435d86f320ce31aa2b0c64709561a6434e85b305e6158450d8fd114d5158632386990ac211fc7b7848b0f9a1e243bd84551b9a4b0c35d922d18d50a5e5598a951e421e343fa888f24520bcc2d98a171fa22a0c0b98a6281a712dc25d8efb082217d44f18423085210ac2048611096e12ac14b862d0c8e034a14bc62d0fe21fbc3c886c91f063c749378a9915364b8478840d381a61a643ee901881a71ddc316864708fe115c22a8f7508a61a6434e84d70aaa157c1b686810db21f8c14b80d30f22292407e8f110cce318c38181a3174517d63168647081217d2401d29108811f9e0e491868e0301fc08e4007800e0014966905c8d3f0b5c791862504c221fa277c2e109dd19d63338f870cc50e267b68674815719d434e869f0f1a3fca007c1a3258d00360c987010dda02ac006800f07111e660d682848ceb1fd495c86751ff6281a33ac6750fea3fec3cc880314ed1e663fa8ffb0fce12bc4344675911e1e642cbc5970ce91e663fa87991ff61d0c16d902905d62962447c4bb0fea3fec25587e710d31a7434f87990bee15543408a7690071fd43cc43df85ee0f7a3b2c3972486) (ReplayFast.packedGroup 6 0x6b41fa8e2302ea0dfc28c89290a5233b40ca8d4a87eb0de41fa8c3f22fa30321dec13f03ca0a0a14bc197104100ee2e5803b071a0a5c203806f057200ec2e58151071a101c060805d00de42141ff80f9052e10b40468265119214cc42088f50aa245bc45f845f16ee197c2e08fe710f60ef2299cd1519f23414627843b034600f41bb90f4807703e404685cb02a210b47b3803b20da12ec3608939189e099407786f3007214cc68a8d0b127a3332299c11503520ae2294c53b0a6614a456c494598164c4461d49439826443c6c4493981f20bb40d6907f007505ae6239119195d00ee0a8842d1ece0bb407c85cb050605ac7f1803a92570c8c62f403b85da023401d81b7126900ee17680f90506054421684bb04ca0794965803b1256360c69f8daf18d2302c0d18377000e43da495c93918ae2fc4638892b18c924e607786f70dc624e48878d310646354249ec37b265d24e65fe832317f5247648e80ee9263171c7ec491d8de21bdc37486e3123a02ba495c1a306ee00fa1ebc3d724a506de2e588c902a306dc23482ed01f2172c0a480a702a244c44954151814a0bb407c8fa5087e105420b8151068a018c47e492b85da03e40a480a7036e11a404685cb25a624c449581e508c124d667e832319f124ae32191d30506189c08a8445100624aa498c1ad08c124ae8d28078923f247c6d783711b21247e1bd836d1b3d06b60d681b3050524761f7917c920f0fdc1f889c091eb0e342e58c4f18f60a5c460471381960dec38948f180a202f403c48d581f2241c7e946ab8b8e1aac3568fd9098e087489e846c91a339348cd4867989e31ec5f9889900fa30923e5c4d11a2114c618e8c98836f172c176853111a206da2e1c879117a1f2c4b444f389a23432230cd1105df134c68541b781f2190c7e982830c4e11820b1c7390f1d023647a891d02c6170c0db85cb1c0a23c42e182ef02c6172c17680170b7e104c20884170c4e187c07c91d302ca2354433808d09e64adc8a0408d8c46187c046926a90cf3dec19081b703a20ae4263886700ea13cc8ee491d82c6172c176853091e3058c47881630b8606dc2e58fbf0716246e8ee82b900be073248ac2ed23a523d60b188f18b86234608a90948eb3017c15c45c385da23421a1c5c30a920d0c6eb45c38b861d62475cc5718fe2fec48a8c2e91b708ec46d489f9b0e36746228dad18220cb444f48d18b96058c46880f9050606c41c881750aa5236e1928f0491a32344069c62701a52356190816508f123462e5816301f23efc37282ed05051d761938d3e868701841a188768eb3186c1c5923510ee0ccc1a18f5d0a350bbe2e588db05dd19d604b847889db0744786823285df058c17785cb119214c483684ed0d8114c607c8fa5087e189c37291d285df0bbc0b180f90b963f4c1418627119203e432184618dca11120b1c8d5047603e4132875911ce23ac33a8163028610b447885cd034231a43ae8c0a82c72354473823b11d619d43ac88d101f2099447a85cd034231a448e905f1b221bdc38a891b04f6330c2308c91104214c40b1446188c242ca48dc8d511ce246c47ac8f5027e24c2475c8d511ce1d6446880f904ca24d448f85cd034231a460580ef0dee1c54495827b1986058c00388ea925703e46348c0b034209940a4842d0ebb360c00383770eb9247e132891f04f624aa49ac8d511ce04cc48f49319b5e134c6de492b982631c411f80070eba4184663492982aa38048e94907835e474a480c65f1c01239e2e592d28eb3240425d875911aa08ec07c82650b961b04483867511ce23c660988f118e1241e46a85cb0eb2240425d86c101f2099448388e78b9a06846348c0b11ce3692483c901026e172c25d86c111e9240646a89010eb203e417781488eb323543ac8907027e247e47a891b8b9a0c946ae490791aa1d64480c91b0b9a36942688daa8eb3172c464875901f2172c46d81448eb303e409a813301163e9420a841702a224042e68fa5082203e483a843f227a235413289070eb2247601c81a11f291d663ac8d8a920323547d2841101f241d421f913d04ca240248dc91b09a613546d9491b9b5213446d14907864a316a480c901007203bc37b823f064a356c2258d5292030c9462e415180aa054246ac2ed11a923ae298875c8203032c08048d591aa172c25d88d101f209944808141120e0e34216840701821b047a388eb007223d407781a10dee10ec71183771806322448a8c34920f240446a85cb07fe03e41328907123624744928fbf10d2030448f49258c3238c400b491f91d600e407786f711ea068421d8e2306fa30346498915187d247607c890102823d1c468491b920e03e448085cb07fe09941e983cf11d600e407786f70dc6246c6099311188d246e0d0843b050e388c1be8d94922b01f444c415190ee00cc0a891d2920f23542e588c8920323542e5864301f2232c00b90d50702494c31391d300c6380447ec157014a11e247ccf4923a5235607c85cb0292031489888d491eb0c946b448eb864a317a46ac0f91f4a10fc3138415070e19041a248d191aa12ec19388d10b9a172c47586c11a7d23ae46a84bb064e03e413285cb11c623ac09b92cb18ae2fec65188f1a566417a477c6e3206d23ae19388eb064a347a475c5cb1192235646a832711a217342e592d31a7d0a1e027828691ab)) (q (ReplayFast.packedGroup 6 0x5ac433866b03ce22ac6cc4143898e12242e6409b91ce172c3e1803f022645bc2188289210640942698846807f050c01f85cb11ce026c25b885702d7171484182370cee43cc0f586af0c2e076204dc143007e10b421785cb0f8604fc04d827503c63e4204dd1df210608dc47385cb0c3e026c3c0820307ae079c6d789430dd605aa01fc8e70286420c2e587c3085a108c2178237007612dc09f81e91f5a131c88f85c507b60774840803e83bb3a9432d8e070a360b1c11490b908dd00fe71686050cee494c48f81dd236e034c0f3884f182600fc6c441e9828604fc01d8fad11ce420c71687c4828707a40a141d987b238da0a1c8e7238e172c3e188e700760fd40a184c108c2241c3ae414391ce050c53a8677098e0764230886707f117364838cab1922302c0689040851336ac68885cd1b79076688281f5038e0a2204dc677049607ac0ec85c701363eb405f85848c0b172c27184e125d21812433c0e7139e12bc4e243f99b560fe421d8cad18da08fc5b44857a07e131c25b8142909f3244634891f1041211e3ae8d0a90833244634889918151f16433832711d51cee3198ed08e2726644cd89a3093a267212bc4af04ad025e0488669012d0556700815504b902fe3128623017d143e0ed81ed0a1d1b960b280328d570874125468f8292125c0a0467599e61cec18f8d2482db07ac71340d381a605b4659819d19ed19ae603836318710f5e7b083d687eb04541fa4669a1ba1dda320c413083e4a4a310c56f0afe07f2299c5711f6113de2b684f6870711e429941f187060d920eec1dd03e1187e7ff9073090d185633485f70cd5154e423899705f226aa299c63f1c2600ca294d14f229a04aa28cc63f1d6114562e382328a1b14341fb8a328a1b14341fb8a348a1b0fdc517877903e728d42578a2a83bf07cc0ef44c58ae248ca1fad0ed090d0ef6019847906750a5e14b8d2306323462104c20906c507a60a181e902890e2e2698d6286f70dec286851519710dee171815395c22ba456d4151a2da054c0a84343800e0aca14bc31d0646353213bc09125560f64865884e84eb0e442a98f5f00e6087a112c4bf0255034e0b680d2844700ac9084221859e18a20f3c1e713f614944fc421f87063b4a10dc21b1a46320c14a8cdc8437086c63e829118e9086e149829919a5079e29792ba83af07947c840e7895a12cc4fa40bf81ce215a057c0af017e314a0dbc9df13b227744c3919713ad06b6193831f18a1057e05380788017002c0af801082db06840cc819f01ba32e2008c03d0daa1b841d9914b00223d520afc6e11989034e06e80d282a3139c31440dd912e228a069c19b034632d205fcd2d18fa34f41bb81a1104102be05f80af0266034c2e688cc81a731e46598cf700961c4a05fcc4d0b9a3152057c0af0b9a134c6a140af98f232cc67b8c99009606741bd8b68805300a4095408d82be1ba4057404380aa069c03c4007807605442e5864301f2001c0db804307fe030443483d3124a110a003c1b70b96010c1ff83bf000e023407c8265017e034c2e5804320264352069c1b702a2172c02183ff077e001c04680f904ca238c05fcc4f184a2fcc07786f10dd24572021c08d000e00ec0db8d0d09aa342a01ac3f707e22362003c0d3036600ec0a884b701f2172c0db803500a202fc12582ed039a087c11081571faa05b40a0809108f23efc3e285cb036602fc1258225043e47f41bf91c1067a004c0ab8051012211e410d864304ca010c13b81e7000e18540eb83350e7e45241d0828906d203746378c9719d60a5c6df40078c522c1c5938bed123e001c11140438122010c095416d843e014425b80f907ea07b447e81ad1f7d00d601d80f90c86172c1a180350f8a0ffc842844305da018c8da861f0c4e474c28c8140806b034c0d980f90b9600d40b6827520e60bb4320855284eb05b401a8343036e034c01d8151096e03e432182650b96080c13a838b0886186431180171cce0ef413d81e7126205020b6c343036e034c0d9803b02a212dc07c86430b96131413d814102da110c30f86190c46105420880170a52092c839816500ba146434785c520d2131c44f45299cce171c37781d6844714a40ba416d8b9605b47ff91ff01a505b60a8834301f2034c26281b7096e09941018275067a004c13d814103660ae40b68075068a4524015802f03ae088c7ea812a898b00d41dec0f9122909d65938b07162224745ea4035868606dc069803b02a212dc07c85cb0c42186c312862704ea096413b8fbf028200d41c5c38b0366246a01ac1b30c86172c15c8035242e11a408691451ffe16141bf847708da1aac2624343836e034c0d9803b02a212dc07c86430b9638d41fa80a50c4e3efc46583430c4e186c2e581b31c6a11a41de82b906fe01d40868477229246bc262c4c50a4d146631181e702ca19d21fac13f03ca474a1dec6250cee38d423480a503b607b42e38585066a45240318876835b18943108051224a21ec9504175807243d2069c03b01f2190c2e581750f8a034c22141758b9603e40a883bd007606dc17681ad1fa60a0c0a086271f7e0fd40ba892b18ad0fd6312862100a202fc048824b03ce21dc19a912482eb099407c8151077a06dc07786f70dc625140db8151007610ec13280f90b960ef41768fd30c36189c7df82830dca03bc37b86e30072) (ReplayFast.packedGroup 6 0x35ea172c0c70bce0b922cbc7a519fa0c6468145818bd21af2001cd67064a344a000cdb900021b1c3768003204115e66da8c95089e366a2bbc79f2449020e41e92b88103020c040856a894718b47f4446f8c8e421c332436188de2832057c361015d105e2058388882b105c6b140af815e10542cf86bf0d2510562cb80af8aee220c05786bd094615e416f82e3082a260a2bcc6bd094628240038519937a0b744c944a38a1e359224fd00725c9081e03a9048815f15dc44182070af2081c35d8dbb0aee02bc33c849f23a20c4418c8d7a815f104c05784a2840f14642bb86790b0213341cf91d106221aec2ec820705be484a2ecc4d11aed160635d85808b9b19e474245778b9a176435e85768bb317342ec84c91ac517662e684c91b7636c426a83251b4e17a468745cd8d7613242c0c4d11b6d105e2688d5e882b3e9407c8ded0c4e105c20a814923a6022c37245798d7635922bbc4c91b7514ee3ee8dc92586295228cc6bb0a1f13446b0450d81824a3a1f4c5d907d113fe2cc8e7089fb15c42bc85f088df26f40b989a8853b29b414e8a8c8867197c7ac442f80260ecc1d68afc884b15d42b78b090bd50fe608a8e9087d317742c243d787220e342f743b18b760fa21c1c1a1033e351a1bdc38d23390da6009837706d62f021aac05100ae0f82123c247049201e215bc6870b0e1a12147c4af051d0a4617b8abc851f39746f5868485171fbc055428993960fb44ed427795f22bcc5788af505162bda13ad315126d08a6712868c844745f4375918e83d7299c0f541f7865a0dac1aa41f18eb60d520f6c2ed051907766f48a0c83b71efc0fb870283af034407f41a7834e1aaa0b6c0610eb105ae2c58e8c82870b7c8f5412b8322415a091c609051d038e31a868881bb106425f84a281b70bec17b899681a715dc2c083e8816b037406940af899213341cf904e8147028c60083ad1811028e1d883b31b0102866ac83231a75026e09484c8807713fc827400d8076003204bc1c70a2900fe47c8e14805300a4473806c805b0da46714029807e00a409685cb0f8600fc01480db0226239c21b84270136130411b821f005a024495580a1016900b626085c501b619dc334846d07c6025c2c1812b025e1f64353802c814304bc7d5409b8052044c2438f6122de10dc21a85cb0f86239c05084fd013502860148113090e3d8401f9083086a172c3e18131226a239c07c8e01056e223c0b580a0805b19dc354802c8143172c1ff89070e2600ee6488ce7052a34fa016c629059e3f62014c03f005204d453a85cb11ce00fc0168391005219dc01d8e4503b646fc75285bf0cb61fd431f849f0dde075c1678424807700b401f80290b9604cc0458a750cee477c13a90810c7e167432d80e524320e0a016c03f005204d453a91df007e00a404591350cee172c3e1813301421a9c354802d0076130424f812303be028c473809b1ec2494c48384871c42342c6ae8115064602ba051c08b03b607b201dc029007e239c0998ddd0b961f0c33b803b07ae494c90d850f03b900ee2e587c3014219dc01f80290116477c353802d0076239c0998ddd08fa0fd40f38142805b29d431f80e500590286014803f11ce04cc2e587c323be44d475280a101c613040f880a281c71abc306861b0c322d1c7c6880304460d12050cddd0116146401681e502460772016c51902ce0e0a014cdef005a1aa4353803b210608dc1bd85cb0f8600fc473867707ea09dc260802901220f941ed92ab016a08a430280e301ca146c212863f085e420444781e7014100a613b84c1005a1a9c1bd85cb0f8600fc33b866902da108c21780290c5105b613b85cb0f8619a4260802d0d521a9c1bd803f0cee05b413a863f0b3a3f620b6c03f226a172c3e188e706f600ec0a482770cd20fd401686a90cee0a241eb816c851319a426083bf0d521a9c01f88e70cee0a4431f843303ce223c6099043188d09de01d83f5005a1aa48ef8237007e44d44738677098e3ca424b849f11161a3c0b6c16d0f89028e4838d911b5e213c29d80a2805b172c4738ea5210200ec8ef9083046e0dec3e1803f226a11f41fa8289092e108c2168137085e131c1118143255e0fe413b802d22da13f40f343f988da3cac0f342899d4a172c0a482890b8a130435682230c1a18645a38803068a47dc0ee42899e52241c144437b807e04a401f84c70b8a477c473867706f6108c2178891026e0fe4110c6a704410fe60e587d886f70ba40a44369852a3232014c0e3007600a2148c2231fb24abc23641ed83da3842144cc3b181601f4420401d803a36ba134c4d31ac907ae30786250c46218a050c8a31b3e02846c4400d9a16339c648800d187507a614c82951a5505166438c77052231fa0a1cdaf1ad231c46a582690a1900fe0a191df0b961f0c25b842d085e10c401d803f11ce377433b847d07ea131c0a085c5028a07940ed80a503da3e447d68275017e16141eb81e71b5e35a41bd850c828b00ec1fa803f11ce07620a1c03f028a044c2438f6122de10d42e587c30076239c6ee83f50285026e483809a83bb219c1444143828648144338d65064635120ecc8db126905ae4e685251391050e263904f0ae2241c795809b83ce36ba01fc8e70b96026c01f8113090e41cc10181391ec20da410f916f021610c421b84350f861e046f78143240a))))) (q (q (q (ReplayFast.packedGroup 6 0x1ddc05a85ef017e1a948ff825d16f102fe004804900be018c21884870d76029a05ac47d09c2239c49d8959120a1cec47440a78892083402b836900a601740288063014e10041df8b37161e2f140ed8b24814f083402b805509c2029c0038ef104e9029e0318425041a015c02a84e311e9012602480a7149a002446d80a70c420102053c009090a083402b805500a6138c5ef8b37262a22ec5e24049801215fc312804914de04c416b90d90082456c99288cc8093002486c820d00be246c8ff825c8083083402b80530c2e188c27084e31c76477c59989171222244c2908be6801312ec0a98041001229345f4400982a600242188bda808301042bf856f001204f40fe40418276002602480090082215c3da8040801301040f18049002602d4431800905321f1497d8beb25f20ddc4644009808201240f18ddf016a04dc4318153002600f419e9327014e090c97d8b3b0012038205ac04105da09da024c625026a010427381e5027e218c8e9857f09c62dec05f8a6f02de01241b480b5048615641fc8b3b162605d488088be816b054c6ef80a78d822fa2020c57f0ade02d40fe80b5222a066c2ba856f026a05440d78ddf014a029c05f8a6f00820f5c36041518afe15bc0fc80b584f604fc09b86230ade15d40f6819b0d161b042f78013067a185c2bf861d09c2183c17681fb02a20a343f080b500ee29bc841840108920efc29e816f03d514f61b48b4b0d12004c01e86d50d8e1b843ad90370e3a2cf213dc13f0ade07b42bf827b03f507b627084e303da06c42a7839114dd07b60f691150c4a474c87541ed8afe15bc09f88b103f5066e5f4815391c607b40a98299033604f497942999bbe29320cdc8e303da2c642be932d11c607b458c856f0f8a054c3b0885d06d201242ba813511fa066c22f829883372c643e285cb21ce004c01e833d171e2fac987819b0a7915f609b813f03da18940a980c70c2e15d42be86230c3a183c2c88a6e90af2c6499641538976238c42b888d03da23e40a9915b16f123e627084e31f8e442c86c48e383da232c3dac1b320fe29ba13bc3f914dd054e2ba84e10ade138c27385eb17362fac0a990d904ee0b7c86e87b5262a26da42bc4bb03da215c12ec13d03c604fc09b886300260cf4993825d0d824bec4838009002600f4070ceb901c1233606d8ba084bb189412e85750ade2452431cfc714dd215e0f681b320fe236a344caf316d22bc22c8c37b251e218c22f868883db07b42c8857f0ade04ec0fe4621a2b623322c8c13d03db12ec53781ed0b22215c31080a511f1164636081ed222a24740f68a6f21ba0da42c88621026a44245a988e2923b07b453784e109c60e448a1911483db247453781ed026e04fc53786170aea188c312861d0ade183c36085ef10ae0dec43141ed827e04dc86e836909c22ca40f68b531696238a48eca6f072248c40d8813f165123365b588cd16d9246e34585750ade29423e2c62504ba1f12465c11123fd09de18c8ba681c3232c13b4009809a00245aa8b45162a038459c49158bd61f12483c9070346065c5aa4907971606545b248fd814a02fa47cc135017d09d6009833d09c2138c987827491eb4c544a548eb80260dac1b98bb88a1b0e34200850d00ba4bd2471cb2516d22d0a024c049175e2d2a46dc13d14dd09ee009833d0c2e188c30e84e10c1e06bc13d8150919b2dac1928b929197004c81b910f167d23265a8885516cd22fe5a4885516b101260278049161522c617690e2915706c414243058b920c12451c06300ba101a44fc5051225215e2ba856f10ad1bbe2688d368d13043c45f915107c50a6608791510d110a4e1e186ee82d718b40b54145828a0a4c14c436186c22842266c8b10999225e503847f13d1215e22f8856912319ac4c082ab1321223e4d3847f133913362648e83099921a6434864d0ca6283a434c9a70c8e26aa42bc3d722b117c62dd8585079617c21f4c3cb07d1213e1c090d2908f33840f48c86899f133c6bb48318be217cc2db854e877720c41dd8844908316e42dd84ca8dcb1834372453389ee14cc1f1483d940e2694505817313711b3620891330d9a11d2143c197050d066e0cd81a3198d0a6614c8cd68fb3073c75347c5a4e24be4523475d8ae63b6223bc62708ed07d63ae8d5e83c307840fa85848f87183430884748f7f0bf43298eb31ce51e961bf84768d5f0be43574781882611023b1c3ff1ab105ae292926f1c9605aa3aec4d51ab1156e7888b2f0f9e156c93f475982b24602389c0a91ded15962058564880718c420146ef86da3ab21d8c05100ae0ec22d7c4db0b5e1d8a375c599248d06d63999178834f069c0da921a82a7054c56e46e58c32110a226c2f508991af631686628d5f0bfc50a46ab8c8e1944540444d8c5a1132354c7410521113612a92b1248a2b94226873110a10cde19b873e8d2718fc254406b849e01aa347c2a52395086617b8218887b185c21e468d89b218bc8154689a2de17aa343c5bd048647d2334cd270cd23212046c049011919a614a8cde86370c6c94f40db81b619a2335c2ad054a269a334c96f05ea25b2249c493094d10f630786250c4610f230fc519000e282416f89b88a331464302c2df05c6260a144c9070511179e03f808517dd14c62f3831f0a61179e64d8327193d176e78085e10bb64642267cd73099e) (q (ReplayFast.packedGroup 6 0x30940429119023a080c17b82bd0616340a03dc0f706d2057426a8d0b00f603bc0a0407b81ee32741b48c4f019a0d4c0838d0506ea1dfc22490b3065631ec03d8085089e309405b8d0681ef0f9c26880f687cf0d4c1b4815d029213546858d13092e0da462783e71e8e13a68288c7a87cf11241f384c718f60f3c2278d0686d30da42a38c9c86d31f2c07c813b17e605740ec836918f6034427482bd0e0223bc38644e999fa12ec28c410786a6041c2748c9c820f041c627854782621f2a274c107189e0da463d80d1020e313c268847f1a2203fc09d86ff22722fca1b4c0d91e89041e6898b7706a611fc8288c7b1646041a1a9c1d902bb057409e87ca82bb313c16d835309a2344409b84bb096e327450689f3139a03340ae82570fca1dfc3b386b886a70d4c63d847f20a10d4e1a98bf31a26135426884811a16344409b8c9d00fe4154195836908d6013c683436986a62fcc01b8d1316ee1bdc711818f055e33e4083810d0c860aea1a9c13f0f950cae68980cd20aa1bc43748709023e122426383bf07a6408c612427984f207aa077c6fb170a16ec077426d826a32720f0c3bf2045077e1e78e20839306740cb8cb711ae33320c5c37906da0dcc6868d071a0a0f6c22e8e2081ef04d468840ef81de0f2c68940ef96ee0e1c1df827b03c2077c1b48cfd196e0724274837f068a341c195854700e603dc627826d01de1bc437b875b0e2a4434666818b0a020d4c1b78d0d022a07622a3c387068a0094062927703fe0762274cb77018a0e1c1b481c903be32dc0f08cfd04f60efc93b84e924ea151c9858ccd02561c3c37485491d1e23c40298c2518f6224c627812d204632722a4cb7703be32dc0f08cfd0a92313c4498c7b021a07622a4cb7703c204440ec44f397e60ecc682843509e514f66158d3b078634ca23dc47b182d048613081211e8114ae0038a068a1b194c94a450786261f1c11944ff82061b32276cc23052a30621afc11706be457a275c0df1d69139e1e7918887bf0d2c2959014837b0b7c0de83df0bf217f43a486a889bb0a941718635224e0ca42aa90ad0e950a466f386c90c0e0a42123c2df037a3a7471987e92562134426e41fd895e0b7c78c848a8363102c815415f848e16640e582e923c607f40d8815e89cb18b485f44e38b26163c55044e183960ba47a0813524d9137e2d982ff1049133632191e6896316640f844a585c6287a212c5950849124e1718a2a890b1a1c233c27b1e023a1a232c64d1fdd10f628e852509bd10be4f289e71caa25ca212c1b903d909760e5825c845b3c3c116822687d303ec428400180020fa21fcc00109990f5e00085f083c300040f043cd8002176a1bdc0010b990da600084fe83bf00040ef433f800213b2113c001044d0c6e000869a820f00040834231800208c214ec0011c310a66000887e851b000473e42818002497213fc001243d09ee00091d0845700041154277800220ca13ac0010799039600080e484bb000486442218002119a10cc0011fcd037e00080de841b00043f64201800211920f8c0011c1907b6000858483d7000431441af853a2b520d3c5bd050105767fb815c8337000433b8220802316640e5801082ff18d43198a2c82df168c283415da00a27320a9c06f034d054618d83e08247124c25240e185be1cf2004c5a90011023e0479208817f12c472187b30bee0e5c3008c59091502d63018122814f12b43cb40958b1a1f4a02cc0371129004e2de8094802319ec34f400b85be0862004c2f71c550006008800b09c2000402e80630012004c30e80b5095a0ecc21e8a7501f2477c7788059085e100457a84bd09d627ba02cc0090016004453a812d1bbe3a541ee4011801602fc00880418892477a000c00b041a0174031800917c6029c00083bf080100061068053166a0144586805516ca00245f1805706d2017c0238061002646a4582866100020a5415c8b8a8023083402b836900aa011c0048013007a2d8c5de8be3032e0cb428281f10d8d002e02c800b0012222c0a8801114ea0104009856f0c1e054c1d980e116061a541bd92f482a70164005800914ea03e40208b17001229d406484490026143497a83bf07a6299c8978bbe81c3138427184b3095a2b4c0708acc80170544008800914ea0164217801306ee134c5a6800b15f9016627384e50012066c53a401182a20104004801314ea054c064805901e205bc5828beb17ce057486e845f16e60da45958b4f002105be27384e502fd0166020815309c2138c7e3854900b217b20a9c04102a2054c2698bce82a7002453a8113002613842718fc7260a0e44983867f2286063c0b784d317962d7c57e90dd009a054a0b7c1392229054e475801082a300240208a7509ce13940a8816f02a6066e078817f814a00ca0b7c00902ba2f920a9c00914ea2ca413f8b7082a3004c004804114ea05445f1837709ce13945e480f1006601ec5f090dd177a0cb410080a51601054600484e109c63f1c1c8914316e103862908ac8817f1214106805700aa014c00484e317c62d8c5de8a5d113d02d627084e311da239429088e0814f014402b8777002608345e78b0d075a2bec46c40498e420cfa020c61d087a002625d80090082017c02e8063009210c424380a7016a05fc20040b58012010403180490862017c24380a7041a015c02885750ade) (ReplayFast.packedGroup 6 0x390c6e982ad05be222474d88c6805b24b44768e431d321a743228330801b004c8d9800c801f004c8d9400d8026014402082f300aa014c1778e7b0fe61fc43f78791001a05b4421800f005a0f0c6488ce7052a22f2016c05700aa014c01688bc801f191c3d085b10cde004c028804105e6015c02a805300c2018c095800f0a3a153c35e85b7091a02ec1e183791786338c0168195115a1fec2c781808177015c02a80531b223244673844f0a99003e2d8866f00ae0154029891f0a2e02ec49b84d90b1e003c0c08c91116e339a0c0c0510082015c02a804700a60f0c1e08ce3005a0ad4107818082571ea400980510082015c02a804700c2018c28083df1e5e153c2258801086e11846c8889d0da61b8438b801300a2010402b805519c617cc09585df03ca4c446024461878614146734437886e4052225c5210f7a10de1e18dae86a30ae41a8400d802600341a9c96106a605b602b805102da01021a9c2ab117900360098f93001a25343168353055622ba1a9c5b100a2010402f805708de0d4428e85f308d23a42006c00d108505b60b68350801b0bcc73d87f10f221fcc00980510082017c02b8061001a147423482bb06a60d4669f83c31a690036009868707be18b432784db0f5216c4028804100a6199480a87c905463cbc1e18c91052a214c953801300a2010402a804700a6083c00688550eaa330c6fb81e518150bbe17989091ff61fbc364890b121218b41778f1d11b10bbe48584b311b1086e7c189208027179433e86bb0bca19f4177821b0d82015c02888390d4a05b4009421b85de179421b86a502da19f436080139086208c02a8053102e0aac10d835105ea0bec40d8013100d10de2f282ef084f130c1fec82707cf210c40f8f17105d0ea620883a887c3015402885bd04710e4602b80530c3611da1b4c58d00ae01443b3879f0772489404e823b0a650d4e15682ab11010d4602b80511a420f0c61342ef80a2015c1f08823255a0bbc1908057105e20ec40e8827069e363c195c3ed103d0bbe956805700a20bbc96c8c3c85df37bc956832b00a2015c029847b07320c8402a847d08e624643fe8913095e136c48b862d090219243ff89c325ae0fb43e78ce51b1e0bbc042866486570c8402b805125b230f423f894d06a223b2177c05500a2141461083c319c905ce0b9899084db132c73484c8815b172c02e8061040608f405640b1a1663d14058830e835704a494b40ef8b4e4a62069cf25073e104c0778f4d016741d47ce843f08e2027e31f837e80333f941c88e690356197c2e092350822182c087807900320f8405987d080331044305810f1fca197c2e09235072239a40d5807907fa00647f180d30c7e027a135c2e305be264453d8a81119e2a2478a8633039a2a3a133c53f2435092e15582a51321091623f840b08062e2412242298f361f8a111c4ef0f9e373a108ce9f0d09054e0a9824a83c7190c43b81ea839312bc2b2419ba0f23d2c201418ba10641fa0aec62d132104ce2c985b10cda12cc78f87e50fba1d9c3b78dc91be63bdc73d869906c608442ff87ae822b071c1218a8b207e3a9a083c30f1d4d040644d82df110903de3c587f31026122a077c4730f8610449438f5a81cf104431d829d058901c6038807500ee13fa06fc63b0976239c11440c9833e068c2e840b18cba037a04fc4eb08c63eb2020c04102da30ba020c05500a6306427680410162032404f8c14819303e4058805500a613b444040b181620c8c61940b18162307c15181e3219d02c60208053183209ac1338c15186604e4097813d17de306c62185e703ae411437f84ad22cd01060298c1900ae30dc2278041187d02b61258004813f40340804085832a0a54415407d809a3ce203dc11f230603aa00ac381079e1002002c07d05de344403d8d0d000a32740988c4f00fa342c0428bf3085a34141b983af002a1dcc6898497020e131c26483bf00520fea03ec07b1a1a01f463d800520fa327203ec07b1a1a027c0ec838d000a327403e8131189e0454460409f800a327409b807d80f634341c6808517e6001464e8d13226a467463d8c2500fa027c44c8c4e813f02145f98005193a01ec686812f013e33f411182030b2e10dc3488437084e03e428c819b0625027e68884f3010b001464e8085013e46c4689409f800a327409a8460810b027c1df808500f63434230838d21a5027e6898005193a04cc0968c2500f6343489a8c7b013e04a462790670de21ba405882030616165a04fc005193a02140968c4f00f6343489a8c7b0266344417780ef1a0a041c26383cf1a0e14d489b80e6810b09b4002c07b1a1a00140568d1105de03240568d111a2601ec6868005086a341404f8c25010a112422f845d18f6341c06880ff208a0cb41b586ff095a3cca056c07b1a1a10c4002409f800a01ec686843108c201ec686838d233a344a002cd13189e033482a86f10dd21bf438480f71a221bdc371803900f6343404f8d0b020e02b4002807f010a2fcc61280bd00a2062c09f8b690b2e07640c78115039201e41c88d14815b01ec686811f091202b461284c707b6341c225815d204e094c63d415d831e0aa483f8cf8820f01ec686844908be13a2056c07b1a1a44ec0568d07077e467a04fc07b1a1a0e348ce8c25010a02b41df90d3013e2fca07bc07b1a1a0bbc1c68d13233a))) (q (q (ReplayFast.packedGroup 6 0x324a00fc67d001a0174031801f089e36dc20084c107b9007e02b84d11b29007602b80530af1004e29f8516801f228c006c00f01760124009800d107e02b40108025003a00a400f88f30b3e00b200ec23b0b4a015c028846d003a0bcc95c87f30f3e4894016cde111e5009602480470026003441f80ad0cfa162c1ee80250052172400e82f3094600b2014c02911b10096023867d07ba003441f8e5f003e2372010c049008e004c006883f00aa014470480850b1600840288055045e0bcc02b8305008200d46738d91004a11840414085802601240e3805500a249f42b6808500ae0c14479801f12150216011806105e218f40fc4049808e004c006883f0b4a02b44328859003e0fdc2568397017e217c07b887905e20da2023c00f096e0f42014c58d0b4a015c02a885f07ee339c6c880250476174c3db8dc91cea229a012c5a500aa0144704822f12060bcc73585051c91007e009800d107e163405680510082017c02b8061025602141ca83ef17a2009455d801f10a60a541a840258b4a19bc3dc87b7056a3724043814f1cea4ae474c818305f21c6c0e2401f80260034028883f07de02142c680ad0082015411d822f05e64ae43f98363064a1e7c00f8d5d243a07bc2238cc28043239405f8926803f015c02888871815007602b80510baa46ba007c00d0026003c41f806d003a130c411401d80520c8402b805500a2127c29384ab104620ec41385c509820f8c2d180ad105e0e4c403881f0f5a0c143c5823b0aed003e009800d001e20fc028805725be04ac0428321008e008400f83f11b221fe441d881b069e0d34413881d044a20bc6558817023604640bb81d6801f009400d800f01da00740248e5110bd0076190883b004a007400780551f6903b6012801b003a003c190805512963ed44384025907e0c240568806803b22cc00e8309015a214a00ec8b306420184031801b10a6154400e400f801e009417d88b2804b003c179832100c2018c2a882fb003b0c8402a805111720094457400f85e6003c00d887505e6003c00d88710092217c190801d10d901261aa84c109862194430885900ce21d200dc5d50bea0a02007c00f100e018419080630092154400d4049801e21d417b88ce803720fc190801b0a4a20ea00dc2f300aa014400d40258a4a006a00ec06100c6154402b80510a4a0074020400f85e619dc2ea85f50b8e071c0f6400d8026015c028800d001e07a40128049233239e407681810baa4a7c47d8909114e11344624181830213041fe4181914e217c18088c481db3b2403ec61b1fd9012602f805d00ae0144030806300924a7c2ea84fb1099012648682ff10be17542fa828d05f22312012c013001a003c0f48025233206440c085cb00be015c02a804700a2014c0208c871ae633846b7836d00920fec63087750072032c37a807d0daa03b46bf819504ca454c695419180be015c0288063107223ec0c889088303466402f80630302243c4968191890e11fc6bb4181864201540c083e1032218b44a688751f6a22e20c0d19900ae01442c1929f030223ea0c8d19906420f8402a8ce11e2a22a44308179122500960f4866d001e0034009805700aa0144012890d253e23dc1c9839f0baa164c499887d12ca18b49218041174a338410a87e4804b00340098025032203e46304191804a099400680131ae6015c6b7836d00a2010402a8ce100a6321c0f4800f0b96011c01c8f3f1afa1bc437b86e90ebe0a1c711902307f635fc0c98ca70966164c0028d7b0946175c24b802c804b00340098d7300ae35bc1b680510082015467081e9001e172c02380251f26083c630803904260fec14987730326064436f8005197a45f40f28bfe842701440208d7d04261bb48118ca709663fac6bd8497124e202c444421380a645a4643420f801a004c6b980571ade0db40288041001e172c02482131ad610d421c84ce80930fec3b887730dd21b7c811917d194e04b45ff4025804a018c7788cbd00920d146b5404980aa33840c880571ade0db40298c87065a083c630821300920fea109c3ad075e35ec09d8bfe841f0db441041e9801e003400991b300a2015c485929f0baa083c45e805519c2014c643805f00c20ae40f4420f90f20bec45e412b80a2010402b80530255003e0068013001d04ae9548c8c801f0214028804100ae003c1098687100d003e6b983c31add0036009812b001a003c8d9890a801f0034009800f06a505b64a9887902f222f2042c0510082015c02a8ce30786339a006c00d017604ac009808510462074190805f00ae018c2438843104e20ec1a78f1a810b004c190867d0256015c02a8053041e208c417883b07ba0cac6c88c9119ce0d2c42184db07321fe4224862d0c921ffc042816c841f004c09583210b7219dc336801f004a0e9c107891711f6270c48789130c5a0e542c992430fca48840dc859903d9083e40f8181803e00941d3832100ae060447f8927069e0fb46c841818b720c8433b8f171e2a3b0c484894d0bf218cc3c585ad0eaa10944a0412b801a004c02b805106aa4a7c1cf8093084e02ee02f805d00c2018c4264093a366212a006c013001a46cc42582f300a2015c0a8851d253e0e7c8d985bb01261a5c0168ffb0c8e18b43f887910cc6199423e80bb11ba0f746cb87871386045c1c88f41147902ee15187ef0d92) (ReplayFast.packedGroup 6 0x947f281e700ae3d0c4bb8a010b3224fc0e382430d7607ec0fc84c3027e02ca02bcfb30fc61e448e6851d1fca0b8c2c9863113f2015c32e8ee713fd015e7d987e30f22473428e8fe513f20b8c201847d054e1f746e487330966008c2818e7313fe130c8b2847505e603ec23240258966093c153859300aa0b8c0718fb30fc61cac318826f07761e448e687e50ece19b41328057036e0e546f98f6320a620d44fc84db1fbe16b49108025019e0cbc040814f02fa1b1202bcfb30fc61e448e6851d054e12cc0128171241e49e44bc91cf12e9015620880538c7e3ecc3f18791239a1474201848108fa1cac3f287670966164c13282b3049e0a9c31882e301c609bc5c180e9033a165422184410d820cf49338f63027e1b2c5fd88df011a30ba028c68f13960bec127864d054e27247e181790a3a0a6c39887390e521f5c0204049849e0b8c17d80e3008f414423240418c6227241718f4304de1d644e3402985c64012012c2e3004718c412784490c9a1a143f1872b0e6609c4828829e80430004173841c803f35d426a8d70803b269c00e89a9003e267426180de803f00744d484b5133e019c4cc401d902220542e2866d134e00844ce865d0986007c00e89a306ba00647cf4021803e00044d3862d0b1619b440888150b8a19dc34087e50f3e008c00e8021134625b4393830b23de462c0e58121134214743fa8ef50741008e4d3862d0b161a043ee87850fc61e443bd864b077e13044cf8f1108fe07243d690df0a4a14e433380d7073602d2010c9a70cda204440a85c5003a268c39382f30612265c11180071301007e2598998803b18b42c586810fc61e443f2879f0f52136c2d185250a121de43248a532456007406485cf072646e42b58719040a053c0bd401d8b4614940b790b50b9d006e2dc81ec802736dc3d58d9c800337bc000400f9bea1a62000c0011095003617e84dd054a093c32982e30c6a16ac73586dd0f7e1fc43958733206a09c476d8199029a0582000c0010d2e1aec030805f001a0aec007880f1036210c40b863505c60bf437c8025218e137418982c9107e08ec00f400f85f20b7c007856102e5003e44088b90c6a094432390a2801b003c00d80130002003402e805500a2018c17986af04720f842e484048027004c006805d00c610042dd88a28027006c0098efd001a01740318243080d004e00780010d2e0c3400e80131141007600e865304aa008443c834110b1008681d82df0b35007645e88530756164c452401b801e000434b800d00aa014417681c70d5e0c342cd801b1142214c16f8d4f19b230c42c0820b19f5006e000800f038e1a5c18686af0027017c02a805300c21aec15c8846801f4794009881b001e0bac1818000801f004c00783dd0252234c25988c28027045c000800d00ba015c02a806305f2006c00e8029200238cc3fb8e6b1076004c20285c10a36191434e40138d2e015c01180210026170c219814304c62442014c1170002038444d4021838e090c00fc5bd1df9007600784ab1f4d006e00782ed09563ea4006805f00c603e40a490d307ba12f48a89088801f003c08b80010d2e015400d882f04da20ec74c87ef1cb6123c1cb881e8037045c000812910360be4070884b003638cc3fb8ffb1085006e80084b9101d003e000800f05fa205a007c0010d2e003c417812900360c3c6bc401b801a0174031849908020ec4451400f822e017c02e806100c61224294800f026e0b2c6bc400f8002015c1c484170c023f0441380e71095000605d8001003a003c006805f00ba018c00d915125b2130c200401b80ba006c35a800d00ae0144031801f00520084190884b1076206c4078843105e209c1ee862d200a192412881c8805b0ae47e940299072100200dc00d0bd200a42f184690036205c403881b23ae20da000c01d00be0184016800080371ad4425400180360c84006805f00ae0154028805300c2003c2f486b5056200044a988bd113605b443c89611446093c6648c7319a20bec3188b572376019420484510d4a1a8c71d89188003003c006867700ba015c028805300c6072c200800110724b6423983fc805b0ae474d401b8612006a014c05500a2025a010c10100420b74469402580aa014c6408cdb052a347a010c2e30201004e02b80550025007e32e83a8803b003402e80630176100400f800f001a015c02888391dfe007425583eb2366209c01083e70049008602f805d00c2018c01084d70f2a396c36480291e4e086c497402991e63e0c47040219232243c77789c2803f003477f805f22a2003c00e805700a220e4006859523660c8477f83bf095619dc02083eb005240bc28e8005005a0f5c00f81b90042246448789c3122e3bbc2c992d71e2618b42408fb30f9e1f9433287670b5e067c046903880431954010892f125a23742c9847f09c9008602388f311da11fc01040479e4e1e143c984d7004a0c9412b402d801a0074007805700a216548d98029064240bc31f8e81076246ac30c802d006b07e409f84c4805b003481784f5088604ec09e926c8053015c02888391dfe0c8402b8055003e33a41fe8025923211fc4b0401f924e23944a989131e2e253200ec00d00ba018c2038093001a0174031801d1dfe100200ec827001a017c224801f22a20072010ceef103d007e224800d00be4544029801f09a2)) (q (ReplayFast.packedGroup 6 0x3b5a01cc29519c100de1ea8227008209d200ac03d1e12010c6aa804b006e30cc01c8c81002a317c06580eb0dee213c371931117f9010e01e8d61007232042278042809700dc01c803d1ac232040258d55089e0efc619801518be076c01e8d6106de3554025c3cf1acd00de6b3803d00963554784803d1ac200e464083d3207e46745fe8387071e00da025c3db007a3c240608146807b00f400a8c5f007232048288a4908920aa4027403d807a357401c8c81002a317c065804b0dae0dcc6a8842d04d100f601e84490087005462f803920a2320201ecd670316005462f8039190229241c68d1f03b2022414a80c71ad2336c01e804281130b940ec403d9a3e005462f80391902012c0d18089021e35441b8803c8113347c00a8c5f0072320402583770346043a01ec1df1aa900566b380b91ac2044c21a84311aa235942698d5d002a0ddc1b58d690d6e355200ac0b91ac2044c00a84311aca134c6ae80c5071a014c0c784351aa200f401c8c8100961b5437680b91ac210c46b284d31aba0e3400a8089025a434c61981e1194902e605c80159ace00e46408bfd017610c46b08f09017a3294068807f002a00141938d1f022203b46aa912326661bfa076c3cf07024cd42004015817610c47848d611ace00e464080c701da113c00a8d54828f0e0420040ed817a329401c8c81017610c46b084391aa20dd402581d70e061c1c88d878309060abc4658d1e817b04c405dcd650a1e359c08984351aa235942698d5d17fa0ecc0a391b1186645f4370874f22f6087c6aa405b847e45da027c18b1a3d00e66b380392166013c6528d1f04a63c246b0805b0072042c62f814121c210ec1938cfd05ca35a40d18b68809f042401cc44908be11ac6aa8f4d017635841b7804f1e12076468f8c5f007235841728d6924ce068c7fc40bb817a04347a68c5f08be35842358d5506de013c78484d1018a359405d81351ad2329406680ed000a068436b40ed821a031405d8d6918be07940768cba817b3d340a640b989a204ec6b2405b86ea0df41b7814f1aa235a46aa8d6706fe0f3c27382e524ea0ffa01bc44f1aa235a41b88037009602e40c487570ea21d1c3ad81f70a5a016a05cc04b1ad235442278371006e02e43ad877d090614dc36340b986e200dc0fb85210a463fe2044c089017a02e40b0815f0b320ffa0b0c1c7173a09d40b0893f07fd058605e908c817302e40afc3d31acd043e01c86d10de61b1c37e810f1902032c79f8c811a3e0a9407e414f86de0dd46aa83331aa102ce20880b2829b04347498140829316c41e3414385be4b02007c4b3001e17dc768412b872a169c2c687670ede1e7c2b583b91dee082407741278d86441a08ec2e923c500966f789bd004a12cc2c9867d137618b47d987e50fc61f743b387330f221e1409384c3097e26bc4d98411072a0fb496d8df3231a430c247847d00fe0cf4304840f023a3efc385851913061bd4156905501c5049e4dd862d0cba19f433b91f1132e0bcc7e7800d08fa260c208821908ea09341f44025804a26c2092c419024e0002012c0251366112478b826b04ad048e316847f1da1040631a862d0a562642012c02501ef37bc4de40f18f4e152a012c9bb248226bc92080f1096e03dc23e8025136103de3168ed081e318b423f8ed1135d029625782b6810311f476840278056009c052808081db06745b440958b1a0fdc92787b91cb608f42d48397012a3af424781bb037e103420791e881cf0efc3b140d3843a07e2043d05110a1020e1b18ef68017162c00580830f72134c927408385be0a42035c5b9096101462de82590c86073c33d85990962090c54591e11efa015c02f903f03d6240411940498b6e150c0c28fc480330d7400c40418af615cc060820c805312bc316855a80473c9c79e8dce801b0034255802310cd003600682a700521f8c3998791080611fc02085930091010600687dd1b920c1c3f1805113a20bec0354023801a008c153859309663ecc3f187330f22100c23f8048804b12fc0694023848e0102006c631004a008c255886701061f3c8e68dcf0a3a00344e1408395ca01064d6803b85d2025a006c0250046219c20984ab12e2003493c9091030e0d5c1ad8087010600ec22e80f11f41003601184ab10ce12f4012841312e227248cb800d138e274431f85c724ae12fc360829d0fd61a4a011c02505c625c412782a700521f8c3958791239a373c28e89c30046272402085251395008e153927902e2008a000c00103c50386000815e8023000400840df8002048a057c001015d00ee000803a81af00041de40cf80020c6a064c001024902fe0008744817700040ff40b580022c72056c00108a9025e00088828127000414c408d80020732043c00108410216000887a810700042884081800221ca03cc00110dd019600081d480c7000443540618002106a02fc00106710176000885a80af00041d04055800211e2019c0010065014e0008078804b3ecc3f18791239a1474201847f0e561f7425982650566093c32682a70c6200944b982e304de056402a89e500a646dc20484290fbd01567d987e30f22473428e840308fe0a9c2978f4313d2279c2de8599127e090c35d85ef0cee01ac1798466804b3ecc3f18791239a1474201847d0e5612cc2c9824f054e18c4208805505c6038c13780e902b2) (ReplayFast.packedGroup 6 0x274c0b584b31385010623f8041135e276c4cd858b0336001c4c3404188fe18b409189c91ea6272a01cc6b10d5a197401484c71d4a19dc02080390bb212dc6bd4039a106062c7d68d2b190e224407c8c6102aa00e45244041890a036a014c0410052186c7f686a70d4636dc32e888e8083197430d818b0052017c9348e9b1332269c4cf8023130100ce25b803280531974039802903163a6c30d8fed0d4622446a4402980e6010402f865b0cba186c7f6816924d21a8c03682e300fa0b0c00b80450052280203ecef9132101ce353807c802f0b9c00b404588fe027c44b404182da1a9c32e861b008204240e582d8808305cc0b7816d0d421a9c02f865b0c360104700804502222e445c680eb01ca11fc03980ca82e705b43538e7f056505be0b686a10d4e186c1698129056604447fe810f1a5505b602f865d00fa1a8c0b6847f01d505b66db818b1d3604446a4405f8cba03d432e805f13120b8c0b4c61b05d205a47c6405f8c360b9c79b82c30cb6197430d9269025a017a0b4c6a30029025e25b809681fb11fc22984590bf6182406a895d0cce03f418e83230e0a2af415f871f038205ea078c0f10a1505960d4901682c314740d3415f8c8e1f8c3f88f712255055e257872482a316dc2ca863f095213e40d2920f24b1009601289ac829f048c4d640d1835e02de0688a45016e09647cb40b781a2291417380b7039e3cec5458135017d02de06880b6823b0a9481a832902b208ec08e40d1835e0ba406882e3028d05361279236828f4ab400a404d812e04e2014c04d140e051c5508a9b0a3e00a20a3ca070c963ecc25987dd09ca1e1428f8f27158902b624d80ac810337bc04040899bde0222006cdef001905166f7861e827337bc28c41339bde0772098cdef03e504b66f78866825737bc7ee41259bde47c2089cdef240d04466f78a22821f37bc8fc410d9bde40b2085cdef109104166f7884481eb37bc4f640f39bde277a077cdef12f903b66f789a881d737bc50640e59bde27d206fcdef142103666f78a0481af37bc50440d19bde2b5a065cdef132503166f789ce80bb37bc4fe403380ba074c06f82d907460e941308032818337bc1b040b99bde480a02fcdef00be27aa05bcad1000e2912028c3f1078e0f14028913e816b033477480ea806f00dc11640af80de0c8c18e832719f5020635d865d23e1003e00789cd016e02043198635132202bc0468ae2810312f478f87dd1bf2020453f80b51559020678f87e50ece12cc2c98f63067a020421f400f939a12f44ee83ed0b6204cc007862b08fa1e0205bc4110cfa04a49319155097e12cc35d80c0816b12fc6d08e1d00b20bcc08b899105c23cd2057c4bf00b1018e04b92690252125403140a389b61b6a050c6ef1a7100fe1e68f0f007e1b9a04fcdef141a027c50780a30b16172c08080a10d01028e25989cc813f172c6f786c1141a19b44e684b307ee269c003899111220acc060863505c641c45c68d3f002a1f9409b82e907fe04ac90289bb013e2afc4f940a18fba372473a89a6813f277477f89ea81370b7c31686730aae37ec89540999a361a9468b40598cba107c02c409184b6055c0b2828503521332045c5c71c7901ce205881880df480418c831f19dd01966f78a4c80a701940378d3b0142014c15582ed1321014e09e8da702722f340298c8f01b2042c894845b00e610d40518a1e80e7190c13c4053827204f40978c091b4e014c654406f80de09f46ac406f864a34240d9907e80cb09941598d3b01420a941568139027a369c21a80a314bd014e03f90270dfe1b7c21a914b1b01014607793311d1900fe2de80b8805b1afc00a4017802e00fc016807304b2004c3ae82d70be613f4161859923ea469c27b8f7d0b6e13d4045854f01e60e1406b402d84b2004c00b85f3005a01dc037805102d100b612c802c807f03e401f405180a602d4455403f84b2385400980170be605a483f401781f2096470a80cb0026190c00b85b923ca404c161859900a217ac703854e802f09648e9801703ca050200bce7f04b2474c70a80130c8619ec1f28f47002e00fc03282011f3a125c265884107c60544048839d213e0342048c67b0c8609641008e4680cb004c293803f84b200fa00bc259002e00fe065825920fe385200bc0130136149a009c2590cf6031401f8065012202dc2f081cb04ba0b5c04f8e15054642cc04c8265015e0fe424c849118de005c7df8aeb24120f2400940b7812200541928004812303b4032c0f904b201942dc80c51c2a404c16184b122921b92032c2590b72190c33d81eb00a2019202fc99d085e27b201fc2590c8602f401f405184b2190c258805f02ca406c0ab403f80a203e401f4051839601441898e1a80a3096416b8073018a133402880f50b7a38540868091048608ca048d1b1012202dc239405184b20b5c321867b1c02197c072805081db0b1435d40d181f21b9201fc259007d031612c80f90189032e0d98798818b385498c91d2808700cc08282210085030644882b31a8902f6208823081771f8c3f88f728173074419f822b0469027e09880ae8113092c2528a22803719dc00d4061a0ea110421f809f0a25016633c8124806b15c401a404f8c5e37f2013c2ed004d01362c584e280330064857404b809a0162021c061067501060a28846807300e4643403d8c26)))) (q (q (ReplayFast.packedGroup 6 0x4616d82e30006003c047803d255a005c4c88a2b146e18b432390c51ef2375405d81571386182408b873314623c8c3d8801105e6287c03b8e1f011216842a28a2f02f2284a00bc003001e023c01e92ad23ca045c00380c904ee005c3228aa70202375454d403d8006020412c8593011e003c16d8e7f05e612cc74d8097016e235405f80c920fe09dc189803d0c8a04047e540978006023c04092ad1cfe0bcc7f58017000e282a040c08f001e0b8c04082e3001e262c18c82e3132218b478e87dd1b9202ac4ca408f80060b8c16d81cb011e025c16a8117130a0b8c4c8862d001e020478e87dd0f0a3a244c54097811e2244001808f012e3d04126800306120bcc171898505c6260417189910c5a003c0408f1d0fc61e44399864d053647240b8851d2436026c0bc896a81370b8c4c64097812e000c18482e3011e2644316800f010200a433d8117059e07ac04d80a1072e3e6c78e40a185c6264400780810006287c509863f145a3e0c3dd87dd14621e140358393091d026e171808f001e262a04bc2e3011e2644316800f0006184420486271e82045c04b849314423ecc3f1879112ba02f451c40978c5a1d944c2408f8006021e01480c904ed0206259813080ef3fac0bf8a2d143e163c286403d8cf609ec5458243026a04ec2708011011e00f2024c2491245003e00182db012d000e16f82db0c0a190c00380f9011a02040018679082612dc2228803212626e413d896f257e1fcc3d089b5132e12dc07c86430826111419e908908fa163c31984f11f7a0564007818b0505000e00182df0c0a0234543863300923c7c4d6404985be000c29d808080070204302800705be26b40018feb05fa295a001c0870b32020416f89ad0c0a023403b82db1c863a6495f89b712de15040e3824300924ab44188003233a041a043c2df135a020403b8e43257e25bc12192ad000a1aac18b869c810301dc16f89be80ff12cc3198f1d0fca1d9c2c78599038e2a2c121827f013a07e406892a302b20fac0b08b9880fb459400f407785be009203ac9b112ba265a039c20707fe49ec1c780e080df04841ff8677018e097401485e91d02081c947810305d20f2c03184cb0802131c01483811c8d01b616f8ee5037a08443a1878d0b0d00be155844d005d019631c8f1e80ab026400a403f8122015201cc0291fb500be03b92b08043021c0a6401f805e19dc01c8041003e1a8400d90b701e6008415980ed01d60aac32680e5021604b406283ed014e11f4240806500da01bc2f485e30bba00fc33a81370a6201cc6288cf11a5206845b4407381da0bd408787d901ed01be69c8d2318a604fc09b82f517ee328403f80b480db03cc06283ed052e17a4057406581da03ac1558065052e17a40374065827a19d403280a0804303b407582ab0c9a039401080f70087010c23e80a70189010e12a82f501f2104407283991f7e0cf409680c507da010c39b885101f602343d240438f1a1da424783b7022e02741768140805f010400d90b7005e010c03689a71336265c4c0899f0c5a0e6416f84af03fa1a1420487e50ece01cc23e8fbf067a26641f6919a80e74b6c4cc406d8b9601b444882ab13ba27cc03a847d00e501b6224806d00fa260c03b899080fb11f4224807500ee26bc4d984111f7e0cf44d68fb307da234203bc64d0c5a0b7c17a825515ca026c398874b10a20a6c19480d501fe13440c987050422052a03ac9bb13ba27cc16f84af08223efc4e6833d07da23447fb406d80da27744f98073a5b62732036c62d256226bc76889ac80871124132866b056600c4006804280bf396c36480a4808718d417189bb13ba27cc8ed8ae505ea0e6425781fd0e621d2c69286011fe20ca409e9051035900c6335863505c6205440889a71336265c4cf839904a212bc0fe86850c02103c20687e30fba1cac3c8878504de09c4953848f02b2147408d9181024e056c4d0402f803642dc01c801f0d4200841598891006200bc4c5898725b62612018c041003e00e4350801b216e11f425887b11fda0cdc39f86131c8e0cd47a68ef2805f0ba431a82e3005e00344cd899f095e0e6434287e50fba1d9c3c289990916123c2c98df30c12045c91380e2805f18d417189a713e647644bd8ae7139a045c45a401b803e131c95e801f098e00e435080410cee00ac00d80ed01d6043407b82ab08fe00bc7e78dcf0c2a18bc065851d08d20172017c0ed04aa0bd43e787cd1bce1cbc14d8171251203bc05c835f0f45006e33b8041005601140178677007201040158045003e131c35082df0062269c02186350c6626444fd80ad0b2a006c4e681b9096647547fb4043934e0bd416f924515ca1b3c3b580431d0e1c4c4e64043934e25ec2da91d7140627ec29f8150806300ac02f8044805703d44ce89eb1362091c17a862d05be25cc572874b0f9e119c375401f8072010433b86b30102183430d8029005603d44ce89eb1362091c17a92b112e611f4233801e805700ac07680eb01ee0aac17a847f1aea062c693402b808a1c9c33b802b005f053c4dd402b80be269c50182f5069e35b41b38e2106ca3704015802f006201d403b901300860634334405f889a048c4cc404593ba03cc4cd89d3089a26ba020d2d300733a94356865d005200e40228041026603d406c80f3093a0312022c09f140d010602089e713d2) (q (ReplayFast.packedGroup 6 0xae015801680e7047400b40138026005a038c507002d00b62e5802c80df0dec00b406d9eb2005a034c93f002d019e545801680c7024c00b406184f6005a02fc5b9002d01662cc801680af090c00b40438c6a057201dc2e9008600ea023c04712d9014e00184de807f0bb401f404f8006057a01ac5830069012e174806280930c240454041800644aa01dd2d3002900ce0018146802f035c01984af0076012c00b82f30112282c4d2804102560112020c0d7008226e40178a0680830efc01d80330096005c24482e9002a1c4414480e6802f035c019805f0fde005c39c84af08220124022828f141619744d280410102171c500897902f2195c03682fb13723b6c13b898e809345940248a0a807727a406b80330006095c4e540338076014c9208032807720f401d80528067281c019804f1395014e0198aaf140e035c31689a5009608a4029403393e200cc25f81ab00664b4c7054033907a01a406b8003002a04a401982c724d1014e06b92ff1535013e06b89e902460112020d1650081012e00180d680934b0c4d240438d2e000c00d4037800a0302010c0032009006e00280de80134ab40044019a55a000c004c2e90029001600c801b022600843cf80d701de16a407580050b120172002c01b0032044c969800500421c8c06b80ef0b52167401b851d0266486c752815302e20bcc0618009042e03dc0dc81a51d8900de00c801b00421e7c07780d7170e16340624021804203dc01b803b896e00ea01bc12d01ca008400c80d7003603bc082810b012a0312010c741003603bc00c80d7000e1f04065401b8032035c06285c7004200a4184801b008244b407a80e500ce03aa010c021018a006406b804507de03b41ff80eb25a60aac1a18d3e8043006409580ed01ea03dc062801905ea008492080e48043035c1fb865901ee09542c6840b072e12b47938de30f161e243c78785000e05143b387330e9a1e4c06582c1076a3b6c26b82a506ea012c194401b8b8e006418490970081006601080f501da196400c80f704aa006c072840b0ce203ac23f803701b2136c021805d0c5e1b643e6804e808700dc06c801901d603dc07682550036008407a80e5018a028c318808d019500de01080f501d611fc00c80ed0cb203dc12a801b01ca102c17a82ab0d1a017413380c502e23c9c0b1829a804303ac01084c3008a197400c80f7003616e433b80ed003e193417a86a50616010c0658599038e090c49f86870a3a00dc8e685151f021f32021c2ab0c9a03dc02180e4804303b4075802108fe03d432e812505e611f4208847501f6120400c80f70b9619dc082810b04aa0aac7a6830b10a2080c39c87d70b32071c1218049239214740d380370a2a059467a83830481012631586310c5e3e7405880cb0ea60172010c0eb003203dc00d80e501da014c02e84d90c5e00840d880f4804303ac029805d0c5e03b4326801901ee095401085b90cee197410c812505e60c2c1558fcf0f9a1cbc14d817105da09ec0e3824324fa01240428eca80a70234010c0eb019618c400c80f704a2006c07280ed08061f3c3e687290e5e014c224865d024a04e4179802080a7032c07580ed08061f3415386310ce203d42058245217a0fd45ec40198036014c07a8019098e006c07285b90b3204840f882e9018a015c07580910046032a029c019005216e4261841101d6011413b80cb055a03141f6801f05661a9469f806f00e601aa00cc01b01ca19c407580ed0556021c06582b3048a03d401481250b72031400c826104be0b3c16682c700e216640678049008a100494040198036039433880eb01da0aac04380cb0566091407a8411049e00e408780ef0b7202f431f805d0e6a036400c8599024207c47a0833723f5006e02981ab00a600a42098277056603ac06582ad018a16e426084bf008a006c07a812922be0fb4352847f1a7e350411b879c80a7014c02c80f5097e12dc84480b3252e04e4097841480b30164920804480b303ac02980c501ee16e420984b72112023c065813901b20ab431882511b9e1f543e787a10e5209c4074878100c210fc31f851d067a488c02e4053a482016425b805301d608dc0c5928f0b7203b400d82ab0d4a4a92029d241008a03d406283ed096e042c20f8f2501d608dc0c59157251e3b2c0298d8f0a7a319c1a482af055a05d202cc4b708fa03dc2dc84bf216e016470e80eb05e6032c08b842b0c9a03b2047c655069e03c424e854b032e1db43b5877b0f22379c07e80ea808b266c04780f3000610444ee80450136261c321825905ce08c40a3409b801a03ca047c9d3008a03cc047802913ba026c4ea8f171381026e4ee80f30006274c022841304ee026a047c0f30006278404782fd1335011e2e3801e808b011c022409b930e373c3e786c91ba6270204bc2f70445011e4d7804705ea266a023c09713c226bc023809b130d011e22480f3000618d412884ef0e62277415680a113aa005c396899b008e09c2050c0f3097e4a5c4e0811709662ada04dc0f31336001c01789dc812f26bc07989c10682266a047c0f313a6194434e89c10fde164c5ae40898006017c14540818b7e007a03bc171036900f61738014802f1e3c3f480a4802310646ec84a1022e12ac55b400f8b3a072c12f90cb02ce1f9c0698f968007003c00182e3007a004425580bf0261) (ReplayFast.packedGroup 5 0x2604128800b0aa626ac96788690acd002e002800b0b262662005c2bd0036267400280011302002c02f807d05e613bc3a5800311220ca44d3830b00ae071c101805904a2204440a80170d061f943f187670e560074770804502b2066400881fb0482267c4cc809d07e64a8a00ec3bf000a000c00b86830fc61cac00d899d0016017c03e82f3000226041288f65022e0af418580570cee01844d38ee102b200d406e8030801700044c082511022205400b80050006162c838801d00161f943ee8045008e1dbc3cf8df90b4e0bcc7b284570ad2014200dc0011302001400d90710fc61e44010401b80022604002805f0036007c17984ef0f9e00866e789a6803700044c08005134e373c04b87cf12da1b240e3802100de04b2007c5630aba01940024001811a190c00280030002104c00789a10036490400384b701f20bb402f8803002a007c3528640803700140018eed0fba37e46e492c11355003e002801715ca1f3c12a82f5000600042098643096e03e48448445100611f48498fcf094e045c7b2858f13f500063218017000a000c00d86770002001c176802f13e627ec55f84af0b1e3bb48eb89eb0fca25ec05e876700c2019c4e68085013a37cc02240018036001400189a10b1e3bb43f287dd0ece1e1415e800700020c2c0074001933e001400182ed002a12bc00380590cee190c02b80671332003c013809d1e4e1a8c352803f1be6267414e800106b2011200dc017003600140018eed0fba0af4187802b1356475c4bf800705da020403f89d0805737e46e481430009006e0028003134240f44ff4017800a010c002862d0c6602344fd400f80be19dc00f899f13324594793802a800b0314007805d006e03b4002801b005a013400d86530cde18dc3f78016805b031401b80ed000a006c016804d819620147eb80e5022e0b42016c5fb001e0174076801b05fa099415280eb0566404406c80eb054a001400d82fd0ca64ab4016869d1a921fc403b826c805b12dc6a284d11f79005e961801a801f00b404380370586032c2ce81cb0cf60014076801b05fa194c090800f018a018c02285b11c7e1fc43999179003603b432982fd000a16c471f87f30ede0e5401b81cb07da052485480a9068e013400b80571f2e02e430d806c802f05c401b81cb01da006c17e8005002e01c468080b9257a09b2026c0a902e208ec105801701dd00b60438037058603b400d82fd0ca6169472087f30ece1e7c01680c50b1a48941fb823b21560274951804d01c900b6002802d010f0ba401b404d85b612dc0264017a50a005a01dc5cb007501fe03f80168103045400b406b80d6005a018c031002d))) (q (q (ReplayFast.packedGroup 4 0x42088faf132d004e008800500821f8c3c8862d0002003c03a4011801e000400285931359003e0028003001e00ec968803c801f001c1738013000a000c917800f025a355c00a838b0d4a39fa007c2e700660012003c0050006001c0008025001712ac0008005137e12dc4d985530111001e173801505ce001c0098147005209dc03c84231c361a940fa4001800a000c00b800100160bd412a8ae50ed600443428211156e1f943f187dd022e1d9c3958df91d3a06e42ae8563001e122400e896b003609fc4c28045010637ca00ec0031bf23a740e1814d019a01ea00dc57122bd003e00280030016005c00886850fba37e474e81c30ad2158c2ae825505ea2adc1088ae50f721d2c398800100360084015800f244a2612007c23f101220342b4855d000a000c34287e50ece261400e8027001e0ed41bb805a805700bc4c840218016001400b800105ea2b943a5801104aa2adc00186850fba37e474e855d0ad2070c00d81190fc61cac3f2876704221cc4152814d206a09cc1948199001a00844e68027803a4a8a010d059206d00761fb83f31e260a84120401b800a000c34287e30e561f943b3898b105220b4152814d206a0ca406681992082047c38589c50daa0fcc1dc4011800a002c00084b3130a00344e6400b8002005c15e80050006) (ReplayFast.packedGroup 3 0x4e00080190009004600080050006004434b80088023269c0028a0f001625ec00885931399004617d8001000e0014021800f00061a0c3f187e90e561d34039400b801e0004035805f00ae00e4184804907b2007a000c001001600944df400b800e00044c189bb000a013c3c8855f0a3a191c6e68697055a003c9568069001625bc188805309a24b8a007c005000e003c01d8011132a26ac0068a0e80230014001858b0b4a364c04f400f800a162c00380010006260c31a90710fba372400789bf0b4a1f6c4d889bb062a4b5421e8044801f00040124007801e00044dd8011000a01043f1879100260014316800f000e)) (q (ReplayFast.packedGroup 1 0x25ac17d82b311220004002800305d20152006c00f0002001c00280030cd60acc008801300be01ac174804b002a00344cf89990046267403e82f30131) (ReplayFast.packedGroup 0 0x1400180010012003400389810016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24551 : (runProg 6 (evenMask 217) (s24551,get4 s24551 0) p24551).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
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
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3939 := (m.poolC true [42] [1, 2] 1 0 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4059 := (m.poolC true [14, 25] [2] 0 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4099 := (m.poolC true [14, 49] [2] 0 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4211 := (m.poolC true [22, 38] [2] 0 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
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
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6137 := (m.poolC false [9, 33] [48] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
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
  have Z6649 := (m.poolC false [34, 63] [48] 0 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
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
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h16 h32 h47 h48 h64 h78 h79 h86 h91 h96 h102 h106 h112 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u80 := (R u16 Z758 16)
  have u15 := (R u48 (R u32 (R u16 Z768 16) 32) 48)
  have u12 := (R u48 (R u32 (R u16 Z777 16) 32) 48)
  have u8 := (R u48 (R u32 (R u16 Z778 16) 32) 48)
  have u22 := (R u86 Z1076 86)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s24551 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3950,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u86 Z1128 86),(R (R Z5047 u15 15) u79 79),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨(R (R Z2078 u102 102) u112 112),(R Z6860 u47 47),(R (R Z2078 u102 102) u112 112),(R (R Z2078 u102 102) u112 112)⟩,(R u57 Z2921 57)⟩,⟨⟨(R u1 Z181 1),(R Z4256 u91 91),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1329,(R Z5556 u124 124),Z1329,Z1329⟩,⟨(R u48 Z2259 48),(R Z7256 u64 64),(R u48 Z2259 48),(R u48 Z2259 48)⟩,(R Z3179 u64 64)⟩,⟨⟨(R Z517 u12 12),Z4533,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1564,Z6014,Z1564,Z1564⟩,⟨Z2613,(R Z7657 u47 47),Z2613,Z2613⟩,Z3425⟩,⟨⟨Z942,(R (R (R Z4937 u15 15) u79 79) u91 91),Z942,Z942⟩,⟨(R u68 Z1851 68),Z6514,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2749 117),(R Z7805 u47 47),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4078 u15 15) u79 79),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1163,(R Z5319 u91 91),Z1163,Z1163⟩,⟨(R u121 Z2128 121),(R Z6968 u47 47),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 Z2941 121)⟩,⟨⟨(R (R Z250 u8 8) u14 14),(R Z4316 u91 91),(R (R Z250 u8 8) u14 14),(R (R Z250 u8 8) u14 14)⟩,⟨Z1367,(R Z5694 u102 102),Z1367,Z1367⟩,⟨Z2342,Z7347,Z2342,Z2342⟩,Z3243⟩,⟨⟨(R u78 Z631 78),Z4626,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u32 Z1617 32),Z6149,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2668,Z7698,Z2668,Z2668⟩,Z3521⟩,⟨⟨(R u4 Z989 4),(R (R (R Z4960 u15 15) u79 79) u91 91),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1913 117),Z6578,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2806,(R Z7834 u47 47),Z2806,Z2806⟩,Z3780⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R (R Z4110 u15 15) u79 79) u124 124),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R (R Z1205 u8 8) u22 22),(R Z5394 u124 124),(R (R Z1205 u8 8) u22 22),(R (R Z1205 u8 8) u22 22)⟩,⟨(R u106 Z2185 106),(R Z7031 u47 47),(R u106 Z2185 106),(R u106 Z2185 106)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u68 Z367 68),(R Z4374 u102 102),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1470,(R Z5815 u124 124),Z1470,Z1470⟩,⟨Z2441,(R Z7551 u64 64),Z2441,Z2441⟩,(R (R (R Z3316 u96 96) u112 112) u124 124)⟩,⟨⟨(R (R u78 Z699 78) u80 80),(R Z4684 u124 124),(R (R u78 Z699 78) u80 80),(R (R u78 Z699 78) u80 80)⟩,⟨(R Z1736 u42 42),Z6274,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2698,(R Z7726 u64 64),Z2698,Z2698⟩,Z3594⟩,⟨⟨(R u53 Z1041 53),(R (R (R Z4991 u15 15) u79 79) u102 102),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1981,Z6646,Z1981,Z1981⟩,(R u117 Z2844 117),Z3833⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4220,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u121 Z1280 121),(R (R Z5453 u91 91) u102 102),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2224,(R Z7144 u64 64),Z2224,Z2224⟩,Z3072⟩,⟨⟨(R u65 Z428 65),(R Z4492 u102 102),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1507,(R Z5860 u124 124),Z1507,Z1507⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7604 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3375⟩,⟨⟨(R Z887 u22 22),(R Z4724 u124 124),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1814,Z6430,Z1814,Z1814⟩,⟨(R u53 Z2728 53),(R Z7762 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3651⟩,⟨⟨(R u86 Z1110 86),(R (R Z5011 u15 15) u79 79),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2025,(R Z6690 u47 47),Z2025,Z2025⟩,Z2901,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4057 u15 15) u79 79),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1132,(R (R Z5052 u15 15) u79 79),Z1132,Z1132⟩,⟨Z2083,(R Z6871 u47 47),Z2083,Z2083⟩,(R u57 Z2928 57)⟩,⟨⟨(R u65 Z202 65),Z4284,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1338,(R Z5563 u124 124),Z1338,Z1338⟩,⟨Z2295,(R Z7271 u64 64),Z2295,Z2295⟩,Z3183⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z4544 u124 124),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1594,Z6070,Z1594,Z1594⟩,⟨Z2635,(R Z7675 u47 47),Z2635,Z2635⟩,Z3441⟩,⟨⟨(R Z964 u91 91),(R (R Z4943 u15 15) u79 79),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u68 Z1859 68),(R Z6521 u47 47),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2754 53),(R Z7817 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4089 u15 15) u79 79),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1172,(R Z5354 u102 102),Z1172,Z1172⟩,⟨(R u106 Z2167 106),Z6984,(R u106 Z2167 106),(R u106 Z2167 106)⟩,(R u121 Z2945 121)⟩,⟨⟨Z281,(R Z4336 u91 91),Z281,Z281⟩,⟨(R u32 Z1399 32),(R (R Z5705 u102 102) u124 124),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2347,(R Z7385 u47 47),Z2347,Z2347⟩,Z3257⟩,⟨⟨(R u78 Z635 78),Z4634,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R (R u32 Z1628 32) u64 64),Z6202,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2673,Z7703,Z2673,Z2673⟩,Z3564⟩,⟨⟨(R u68 Z1004 68),(R (R (R Z4964 u15 15) u79 79) u91 91),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1928,(R Z6600 u64 64),Z1928,Z1928⟩,⟨(R u53 Z2810 53),Z7838,(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3789⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4115 u15 15) u79 79),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u86 Z1224 86),Z5404,(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨Z2189,Z7084,Z2189,Z2189⟩,(R u57 Z3001 57)⟩,⟨⟨Z387,Z4398,Z387,Z387⟩,⟨Z1475,Z5826,Z1475,Z1475⟩,⟨(R (R Z2450 u79 79) u112 112),Z7567,(R (R Z2450 u79 79) u112 112),(R (R Z2450 u79 79) u112 112)⟩,Z3331⟩,⟨⟨(R (R u78 Z704 78) u80 80),Z4693,(R (R u78 Z704 78) u80 80),(R (R u78 Z704 78) u80 80)⟩,⟨Z1770,Z6362,Z1770,Z1770⟩,⟨(R Z2713 u124 124),(R (R Z7731 u47 47) u64 64),(R Z2713 u124 124),(R Z2713 u124 124)⟩,Z3614⟩,⟨⟨(R u117 (R u86 Z1056 86) 117),(R (R (R Z4997 u15 15) u79 79) u102 102),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨Z2004,Z6658,Z2004,Z2004⟩,(R u117 Z2848 117),Z3841⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4233,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1300,(R (R Z5485 u91 91) u124 124),Z1300,Z1300⟩,⟨Z2232,(R Z7162 u64 64),Z2232,Z2232⟩,(R Z3077 u64 64)⟩,⟨⟨Z440,(R Z4500 u102 102),Z440,Z440⟩,⟨(R u86 (R u78 Z1534 78) 86),(R Z5866 u124 124),(R u86 (R u78 Z1534 78) 86),(R u86 (R u78 Z1534 78) 86)⟩,⟨Z2560,(R Z7626 u64 64),Z2560,Z2560⟩,Z3382⟩,⟨⟨Z899,Z4732,Z899,Z899⟩,⟨Z1818,Z6450,Z1818,Z1818⟩,⟨(R u53 Z2735 53),(R Z7768 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3677⟩,⟨⟨(R u86 Z1116 86),(R (R Z5025 u15 15) u79 79),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨Z2029,(R (R Z6706 u47 47) u64 64),Z2029,Z2029⟩,Z2905,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z4061 u15 15) u79 79) u91 91),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1143,(R (R Z5056 u15 15) u79 79),Z1143,Z1143⟩,⟨(R u121 (R u106 Z2112 106) 121),(R (R Z6882 u47 47) u64 64),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,(R u121 Z2933 121)⟩,⟨⟨(R u65 Z212 65),Z4294,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1346,Z5576,Z1346,Z1346⟩,⟨Z2320,(R Z7282 u64 64),Z2320,Z2320⟩,Z3207⟩,⟨⟨(R u68 Z586 68),Z4600,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R Z1603 u79 79) u96 96),(R Z6100 u64 64),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2659,(R Z7684 u64 64),Z2659,Z2659⟩,Z3489⟩,⟨⟨(R u4 Z973 4),(R (R (R Z4949 u15 15) u79 79) u124 124),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1864 68),(R Z6531 u64 64),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2759 53),(R Z7822 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4097 u15 15) u79 79),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1177,(R Z5359 u102 102),Z1177,Z1177⟩,⟨(R u106 Z2175 106),Z6992,(R u106 Z2175 106),(R u106 Z2175 106)⟩,(R u57 Z2950 57)⟩,⟨⟨(R (R Z306 u8 8) u15 15),(R Z4354 u91 91),(R (R Z306 u8 8) u15 15),(R (R Z306 u8 8) u15 15)⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z5793 u124 124),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2356,(R Z7500 u64 64),Z2356,Z2356⟩,Z3261⟩,⟨⟨(R u78 Z685 78),Z4646,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u1 Z1672 1),Z6218,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2678,(R Z7711 u64 64),Z2678,Z2678⟩,Z3574⟩,⟨⟨(R u68 Z1012 68),(R (R Z4970 u15 15) u79 79),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1939,Z6614,Z1939,Z1939⟩,⟨(R u53 Z2820 53),(R Z7843 u47 47),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3803⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4190,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u57 Z1242 57),(R Z5412 u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2204,Z7119,Z2204,Z2204⟩,(R u57 Z3011 57)⟩,⟨⟨(R u1 Z398 1),Z4414,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1495,Z5834,Z1495,Z1495⟩,⟨(R u48 (R u16 Z2467 16) 48),Z7581,(R u48 (R u16 Z2467 16) 48),(R u48 (R u16 Z2467 16) 48)⟩,Z3351⟩,⟨⟨(R u65 Z840 65),Z4702,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1787,(R Z6398 u64 64),Z1787,Z1787⟩,⟨(R Z2717 u124 124),(R Z7747 u64 64),(R Z2717 u124 124),(R Z2717 u124 124)⟩,Z3632⟩,⟨⟨(R u117 Z1065 117),(R (R (R Z5001 u15 15) u79 79) u102 102),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2010,(R Z6669 u64 64),Z2010,Z2010⟩,(R Z2881 u64 64),Z3860⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4240,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1311,(R (R Z5496 u91 91) u124 124),Z1311,Z1311⟩,⟨Z2236,(R Z7172 u64 64),Z2236,Z2236⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u106 (R u78 Z473 78) 106),(R Z4506 u102 102),(R u106 (R u78 Z473 78) 106),(R u106 (R u78 Z473 78) 106)⟩,⟨(R u86 (R u78 Z1546 78) 86),Z5958,(R u86 (R u78 Z1546 78) 86),(R u86 (R u78 Z1546 78) 86)⟩,⟨Z2585,Z7634,Z2585,Z2585⟩,Z3412⟩,⟨⟨Z917,(R (R (R Z4925 u15 15) u79 79) u102 102),Z917,Z917⟩,⟨(R u4 Z1828 4),Z6478,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2740 117),(R Z7784 u47 47),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3689⟩,⟨⟨(R u86 Z1120 86),(R (R Z5032 u15 15) u79 79),(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨(R u48 Z2038 48),(R Z6747 u64 64),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z2909,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4066 u15 15) u79 79),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1153,(R Z5289 u124 124),Z1153,Z1153⟩,⟨(R u121 Z2121 121),(R Z6916 u64 64),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 Z2937 121)⟩,⟨⟨(R u65 Z219 65),Z4306,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1358,(R Z5681 u102 102),Z1358,Z1358⟩,⟨Z2330,Z7332,Z2330,Z2330⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨Z618,Z4616,Z618,Z618⟩,⟨(R u32 (R u16 Z1609 16) 32),Z6130,(R u32 (R u16 Z1609 16) 32),(R u32 (R u16 Z1609 16) 32)⟩,⟨Z2663,Z7691,Z2663,Z2663⟩,Z3498⟩,⟨⟨(R u4 Z982 4),(R (R (R (R Z4954 u15 15) u79 79) u91 91) u102 102),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u53 Z1885 53),(R Z6565 u64 64),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 (R u86 Z2783 86) 117),Z7828,(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩,Z3762⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4102 u15 15) u79 79),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1181,Z5382,Z1181,Z1181⟩,⟨(R u106 Z2180 106),Z7023,(R u106 Z2180 106),(R u106 Z2180 106)⟩,(R u121 Z2977 121)⟩,⟨⟨Z330,(R (R Z4360 u91 91) u124 124),Z330,Z330⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),Z5806,(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨(R u78 Z2384 78),Z7520,(R u78 Z2384 78),(R u78 Z2384 78)⟩,(R (R Z3312 u96 96) u124 124)⟩,⟨⟨(R u78 Z695 78),Z4678,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u65 Z1703 65),Z6242,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2683,Z7719,Z2683,Z2683⟩,Z3579⟩,⟨⟨Z1023,(R (R Z4975 u15 15) u79 79),Z1023,Z1023⟩,⟨Z1948,Z6630,Z1948,Z1948⟩,⟨(R u117 Z2834 117),(R Z7848 u64 64),(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z3827⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4208 u102 102),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u121 Z1268 121),(R (R Z5428 u91 91) u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2214 u47 47),Z7128,(R Z2214 u47 47),(R Z2214 u47 47)⟩,(R u57 Z3015 57)⟩,⟨⟨(R u65 Z415 65),(R Z4472 u102 102),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1499,(R Z5854 u124 124),Z1499,Z1499⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7588,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3357⟩,⟨⟨Z864,Z4716,Z864,Z864⟩,⟨Z1802,Z6410,Z1802,Z1802⟩,⟨(R u53 Z2723 53),(R Z7756 u47 47),(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3641⟩,⟨⟨(R u86 Z1104 86),(R (R Z5007 u15 15) u79 79),(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨Z2018,(R Z6677 u47 47),Z2018,Z2018⟩,Z2893,Z3866⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4248,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1320,(R Z5508 u91 91),Z1320,Z1320⟩,⟨Z2240,Z7227,Z2240,Z2240⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u106 (R u78 Z485 78) 106),Z4518,(R u106 (R u78 Z485 78) 106),(R u106 (R u78 Z485 78) 106)⟩,⟨(R u32 Z1557 32),Z5986,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2608,(R Z7642 u64 64),Z2608,Z2608⟩,Z3418⟩,⟨⟨Z935,(R (R Z4933 u15 15) u79 79),Z935,Z935⟩,⟨(R u4 Z1836 4),Z6494,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2744 117),(R Z7791 u47 47),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3716⟩,⟨⟨(R u86 Z1124 86),(R (R Z5042 u15 15) u79 79),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨(R u48 Z2047 48),Z6837,(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R u57 Z2916 57),(R (R Z3898 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3954,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1129,(R (R (R Z5048 u15 15) u79 79) u124 124),Z1129,Z1129⟩,⟨(R (R Z2080 u102 102) u112 112),(R Z6862 u64 64),(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,(R u57 Z2922 57)⟩,⟨⟨(R u1 Z182 1),Z4258,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1335,Z5557,Z1335,Z1335⟩,⟨(R (R Z2266 u12 12) u42 42),Z7259,(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,(R Z3180 u64 64)⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z4536,(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1566,(R Z6018 u47 47),Z1566,Z1566⟩,⟨Z2620,(R Z7659 u64 64),Z2620,Z2620⟩,Z3427⟩,⟨⟨Z943,(R (R Z4938 u15 15) u79 79),Z943,Z943⟩,⟨(R u68 Z1853 68),Z6517,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2751 117),(R Z7807 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3732⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4080 u15 15) u79 79),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1164,(R Z5325 u91 91),Z1164,Z1164⟩,⟨(R u106 Z2163 106),(R Z6970 u64 64),(R u106 Z2163 106),(R u106 Z2163 106)⟩,(R u121 Z2942 121)⟩,⟨⟨(R (R (R Z254 u8 8) u14 14) u22 22),(R (R Z4322 u91 91) u102 102),(R (R (R Z254 u8 8) u14 14) u22 22),(R (R (R Z254 u8 8) u14 14) u22 22)⟩,⟨Z1394,(R (R Z5695 u102 102) u124 124),Z1394,Z1394⟩,⟨Z2344,(R Z7352 u64 64),Z2344,Z2344⟩,Z3244⟩,⟨⟨(R u78 Z632 78),Z4628,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u32 (R u16 Z1618 16) 32),Z6150,(R u32 (R u16 Z1618 16) 32),(R u32 (R u16 Z1618 16) 32)⟩,⟨Z2670,Z7699,Z2670,Z2670⟩,Z3540⟩,⟨⟨(R u4 Z990 4),(R (R (R Z4961 u15 15) u79 79) u91 91),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 Z1914 117),Z6582,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2807 53),Z7835,(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3784⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R (R Z4112 u15 15) u79 79) u124 124),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u86 Z1212 86),Z5395,(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨(R u106 Z2186 106),(R Z7033 u64 64),(R u106 Z2186 106),(R u106 Z2186 106)⟩,(R u121 (R u106 Z2982 106) 121)⟩,⟨⟨(R u68 Z372 68),(R Z4376 u102 102),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1471,Z5816,Z1471,Z1471⟩,⟨Z2444,(R Z7556 u64 64),Z2444,Z2444⟩,Z3323⟩,⟨⟨(R (R u78 Z700 78) u80 80),Z4686,(R (R u78 Z700 78) u80 80),(R (R u78 Z700 78) u80 80)⟩,⟨(R u106 Z1746 106),(R Z6290 u64 64),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2699,Z7728,Z2699,Z2699⟩,Z3595⟩,⟨⟨(R u53 Z1043 53),(R (R (R Z4993 u15 15) u79 79) u102 102),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1984,(R Z6649 u64 64),Z1984,Z1984⟩,(R u117 Z2845 117),Z3835⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4222,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R Z1282 u91 91),(R Z5479 u91 91),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2225,Z7147,Z2225,Z2225⟩,(R Z3073 u64 64)⟩,⟨⟨(R u65 Z430 65),(R Z4493 u102 102),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u32 Z1513 32),(R Z5861 u124 124),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7617 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3376⟩,⟨⟨(R Z890 u22 22),(R Z4726 u124 124),(R Z890 u22 22),(R Z890 u22 22)⟩,⟨Z1815,Z6434,Z1815,Z1815⟩,⟨(R u53 Z2729 53),(R Z7763 u47 47),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3671⟩,⟨⟨(R u86 Z1113 86),(R (R Z5021 u15 15) u79 79),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨Z2026,Z6694,Z2026,Z2026⟩,Z2902,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4058 u15 15) u79 79),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1135,(R (R Z5053 u15 15) u79 79),Z1135,Z1135⟩,⟨(R u57 Z2095 57),(R Z6873 u64 64),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z2929 57)⟩,⟨⟨(R u65 Z206 65),Z4290,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1339,Z5564,Z1339,Z1339⟩,⟨(R Z2316 u47 47),(R Z7275 u47 47),(R Z2316 u47 47),(R Z2316 u47 47)⟩,Z3200⟩,⟨⟨(R u68 Z574 68),Z4548,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R (R Z1600 u79 79) u91 91) u96 96),Z6074,(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R (R Z1600 u79 79) u91 91) u96 96)⟩,⟨Z2639,(R Z7677 u64 64),Z2639,Z2639⟩,Z3445⟩,⟨⟨Z966,(R (R Z4944 u15 15) u79 79),Z966,Z966⟩,⟨(R u68 Z1860 68),Z6526,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2755 53),Z7818,(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4090 u15 15) u79 79),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1174,(R Z5355 u102 102),Z1174,Z1174⟩,⟨(R u106 Z2169 106),(R Z6989 u47 47),(R u106 Z2169 106),(R u106 Z2169 106)⟩,Z2946⟩,⟨⟨(R (R Z302 u8 8) u15 15),(R Z4346 u91 91),(R (R Z302 u8 8) u15 15),(R (R Z302 u8 8) u15 15)⟩,⟨(R u32 Z1401 32),Z5730,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2348,(R Z7387 u64 64),Z2348,Z2348⟩,Z3258⟩,⟨⟨(R Z651 u79 79),(R Z4638 u124 124),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1659,Z6206,Z1659,Z1659⟩,⟨Z2674,(R Z7704 u64 64),Z2674,Z2674⟩,Z3566⟩,⟨⟨(R u68 Z1006 68),(R (R (R Z4965 u15 15) u79 79) u91 91),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1931,Z6602,Z1931,Z1931⟩,⟨(R u53 Z2817 53),(R Z7839 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3792⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4116 u15 15) u79 79),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z1233 u96 96),(R Z5405 u124 124),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2191,Z7093,Z2191,Z2191⟩,(R u57 Z3002 57)⟩,⟨⟨(R u1 Z389 1),Z4406,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1476,Z5827,Z1476,Z1476⟩,⟨(R (R Z2451 u79 79) u112 112),Z7576,(R (R Z2451 u79 79) u112 112),(R (R Z2451 u79 79) u112 112)⟩,Z3337⟩,⟨⟨Z811,Z4696,Z811,Z811⟩,⟨Z1771,Z6370,Z1771,Z1771⟩,⟨(R Z2714 u124 124),(R Z7732 u64 64),(R Z2714 u124 124),(R Z2714 u124 124)⟩,Z3615⟩,⟨⟨(R u117 (R u86 Z1058 86) 117),(R (R (R Z4998 u15 15) u79 79) u102 102),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨Z2005,(R Z6662 u47 47),Z2005,Z2005⟩,Z2859,Z3854⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4234,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1302,(R Z5486 u91 91),Z1302,Z1302⟩,⟨Z2233,(R Z7166 u64 64),Z2233,Z2233⟩,(R Z3078 u64 64)⟩,⟨⟨(R (R (R Z462 u12 12) u14 14) u42 42),(R (R Z4502 u102 102) u124 124),(R (R (R Z462 u12 12) u14 14) u42 42),(R (R (R Z462 u12 12) u14 14) u42 42)⟩,⟨(R u78 Z1536 78),(R Z5869 u124 124),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2576,(R (R Z7631 u47 47) u64 64),Z2576,Z2576⟩,Z3384⟩,⟨⟨(R u86 Z901 86),(R (R Z4921 u15 15) u79 79),(R u86 Z901 86),(R u86 Z901 86)⟩,⟨(R u4 Z1822 4),Z6454,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2736 53),(R Z7775 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3682⟩,⟨⟨(R u86 Z1117 86),(R (R (R Z5026 u15 15) u79 79) u124 124),(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨Z2030,(R Z6710 u64 64),Z2030,Z2030⟩,Z2906,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4062 u15 15) u79 79) u91 91),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1146,(R Z5196 u102 102),Z1146,Z1146⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z6883 u64 64),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,(R u121 Z2934 121)⟩,⟨⟨(R u65 Z213 65),Z4298,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1347,(R (R Z5677 u102 102) u124 124),Z1347,Z1347⟩,⟨Z2322,(R Z7286 u64 64),Z2322,Z2322⟩,Z3208⟩,⟨⟨(R u68 Z587 68),Z4604,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R (R Z1604 u79 79) u91 91) u96 96),Z6114,(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R (R Z1604 u79 79) u91 91) u96 96)⟩,⟨Z2660,(R (R Z7686 u47 47) u64 64),Z2660,Z2660⟩,Z3491⟩,⟨⟨(R u4 Z976 4),(R (R Z4950 u15 15) u79 79),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1871,Z6534,Z1871,Z1871⟩,⟨(R u53 Z2761 53),(R Z7824 u47 47),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4098 u15 15) u79 79),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1178,(R (R Z5360 u102 102) u124 124),Z1178,Z1178⟩,⟨(R u106 Z2176 106),(R Z7000 u64 64),(R u106 Z2176 106),(R u106 Z2176 106)⟩,(R u57 Z2951 57)⟩,⟨⟨Z317,(R Z4356 u91 91),Z317,Z317⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),Z5794,(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨(R u48 Z2362 48),Z7501,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3263⟩,⟨⟨(R u78 Z686 78),Z4648,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u65 Z1689 65),(R Z6222 u47 47),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2679,(R Z7715 u47 47),Z2679,Z2679⟩,Z3575⟩,⟨⟨(R u68 Z1013 68),(R (R Z4971 u15 15) u79 79),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1942,(R Z6618 u47 47),Z1942,Z1942⟩,⟨(R u53 Z2821 53),Z7844,(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3806⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4196 u91 91),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u57 Z1245 57),(R Z5415 u124 124),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2210 u47 47),Z7122,(R Z2210 u47 47),(R Z2210 u47 47)⟩,(R u57 Z3012 57)⟩,⟨⟨(R u1 Z401 1),Z4416,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1496,(R Z5835 u124 124),Z1496,Z1496⟩,⟨(R u48 (R u16 Z2469 16) 48),Z7582,(R u48 (R u16 Z2469 16) 48),(R u48 (R u16 Z2469 16) 48)⟩,Z3352⟩,⟨⟨(R u65 Z845 65),Z4704,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1788,Z6402,Z1788,Z1788⟩,⟨(R Z2718 u124 124),Z7752,(R Z2718 u124 124),(R Z2718 u124 124)⟩,Z3633⟩,⟨⟨(R u117 Z1067 117),(R (R Z5003 u15 15) u79 79),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2012,(R Z6670 u64 64),Z2012,Z2012⟩,(R Z2883 u64 64),Z3861⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4242 u124 124),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1313,(R (R Z5500 u91 91) u124 124),Z1313,Z1313⟩,⟨Z2237,Z7216,Z2237,Z2237⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u106 Z476 106),(R Z4508 u102 102),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1553,Z5966,Z1553,Z1553⟩,⟨Z2599,Z7639,Z2599,Z2599⟩,Z3413⟩,⟨⟨Z922,(R (R Z4928 u15 15) u79 79),Z922,Z922⟩,⟨(R u4 Z1831 4),Z6486,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2741 117),(R Z7786 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3690⟩,⟨⟨(R u86 Z1121 86),(R (R (R Z5033 u15 15) u79 79) u124 124),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R u48 Z2041 48),(R Z6828 u64 64),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z2910,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4068 u15 15) u79 79),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1158,Z5290,Z1158,Z1158⟩,⟨(R u121 Z2123 121),(R Z6931 u64 64),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z2938 121)⟩,⟨⟨Z225,Z4308,Z225,Z225⟩,⟨Z1363,(R Z5683 u102 102),Z1363,Z1363⟩,⟨Z2332,Z7334,Z2332,Z2332⟩,(R Z3233 u64 64)⟩,⟨⟨Z619,Z4617,Z619,Z619⟩,⟨(R u32 Z1611 32),Z6137,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2665,(R Z7694 u47 47),Z2665,Z2665⟩,Z3501⟩,⟨⟨(R u4 Z984 4),(R (R (R Z4955 u15 15) u79 79) u91 91),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u53 Z1888 53),(R Z6566 u64 64),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2784 117),(R Z7829 u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3763⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4104 u15 15) u79 79),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1182,(R Z5387 u124 124),Z1182,Z1182⟩,⟨(R u106 Z2182 106),(R Z7026 u64 64),(R u106 Z2182 106),(R u106 Z2182 106)⟩,(R u121 (R u106 Z2978 106) 121)⟩,⟨⟨(R Z332 u79 79),(R Z4362 u91 91),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨(R (R Z1446 u96 96) u124 124),Z5809,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R u106 (R u78 Z2393 78) 106),(R Z7530 u64 64),(R u106 (R u78 Z2393 78) 106),(R u106 (R u78 Z2393 78) 106)⟩,(R (R (R Z3313 u96 96) u112 112) u124 124)⟩,⟨⟨(R u78 Z696 78),Z4680,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1706,Z6262,Z1706,Z1706⟩,⟨Z2684,(R Z7720 u47 47),Z2684,Z2684⟩,Z3589⟩,⟨⟨(R u53 Z1036 53),(R (R (R Z4976 u15 15) u79 79) u124 124),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z1949,Z6634,Z1949,Z1949⟩,⟨(R u117 Z2835 117),(R (R Z7850 u47 47) u64 64),(R u117 Z2835 117),(R u117 Z2835 117)⟩,Z3828⟩⟩,⟨⟨⟨(R (R (R u4 Z158 4) u8 8) u12 12),Z4210,(R (R (R u4 Z158 4) u8 8) u12 12),(R (R (R u4 Z158 4) u8 8) u12 12)⟩,⟨(R u121 Z1270 121),(R Z5429 u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2219,Z7131,Z2219,Z2219⟩,(R u121 Z3036 121)⟩,⟨⟨(R u65 Z418 65),(R Z4482 u102 102),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1500,Z5855,Z1500,Z1500⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7596 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3359⟩,⟨⟨Z873,Z4718,Z873,Z873⟩,⟨Z1805,Z6418,Z1805,Z1805⟩,⟨(R u53 Z2724 53),Z7757,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3642⟩,⟨⟨(R u86 Z1105 86),(R (R Z5008 u15 15) u79 79),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨Z2021,(R Z6678 u47 47),Z2021,Z2021⟩,Z2895,Z3868⟩⟩,⟨⟨⟨Z175,Z4250,Z175,Z175⟩,⟨Z1325,(R (R Z5529 u102 102) u124 124),Z1325,Z1325⟩,⟨Z2241,(R Z7237 u64 64),Z2241,Z2241⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨Z493,Z4520,Z493,Z493⟩,⟨(R u32 Z1558 32),Z5998,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2609,Z7643,Z2609,Z2609⟩,Z3420⟩,⟨⟨Z938,(R (R (R Z4934 u15 15) u79 79) u124 124),Z938,Z938⟩,⟨(R u4 Z1837 4),Z6498,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2745 117),(R Z7793 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3719⟩,⟨⟨(R u86 Z1125 86),(R (R (R Z5044 u15 15) u79 79) u124 124),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨(R Z2053 u8 8),(R Z6838 u64 64),(R Z2053 u8 8),(R Z2053 u8 8)⟩,(R u57 Z2917 57),(R Z3914 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4054 u15 15) u79 79),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1130,(R (R Z5049 u15 15) u79 79),Z1130,Z1130⟩,⟨(R Z2081 u112 112),(R Z6868 u64 64),(R Z2081 u112 112),(R Z2081 u112 112)⟩,(R u57 Z2926 57)⟩,⟨⟨(R u1 Z186 1),Z4260,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1336,Z5558,Z1336,Z1336⟩,⟨(R u106 Z2270 106),(R Z7262 u47 47),(R u106 Z2270 106),(R u106 Z2270 106)⟩,(R Z3181 u64 64)⟩,⟨⟨(R Z543 u91 91),Z4540,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1568,Z6022,Z1568,Z1568⟩,⟨Z2623,(R Z7666 u64 64),Z2623,Z2623⟩,Z3428⟩,⟨⟨Z950,(R (R (R Z4940 u15 15) u79 79) u102 102),Z950,Z950⟩,⟨(R u68 Z1854 68),Z6518,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2752 117),(R Z7814 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4086 u15 15) u79 79),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1165,(R Z5328 u102 102),Z1165,Z1165⟩,⟨(R u106 Z2164 106),(R Z6981 u64 64),(R u106 Z2164 106),(R u106 Z2164 106)⟩,(R u121 Z2943 121)⟩,⟨⟨(R u86 (R u78 Z262 78) 86),(R (R Z4324 u91 91) u102 102),(R u86 (R u78 Z262 78) 86),(R u86 (R u78 Z262 78) 86)⟩,⟨(R u32 Z1395 32),(R Z5696 u102 102),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2345,(R Z7361 u64 64),Z2345,Z2345⟩,Z3247⟩,⟨⟨(R u78 Z633 78),Z4629,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u32 (R u16 Z1620 16) 32),(R Z6166 u64 64),(R u32 (R u16 Z1620 16) 32),(R u32 (R u16 Z1620 16) 32)⟩,⟨Z2671,Z7701,Z2671,Z2671⟩,Z3543⟩,⟨⟨(R u68 Z999 68),(R (R (R Z4962 u15 15) u79 79) u91 91),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1917 117),(R Z6597 u64 64),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2808 53),(R Z7836 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3786⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4113 u15 15) u79 79),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1215,Z5396,Z1215,Z1215⟩,⟨(R u106 Z2187 106),(R (R Z7035 u47 47) u64 64),(R u106 Z2187 106),(R u106 Z2187 106)⟩,Z2999⟩,⟨⟨(R u68 Z373 68),Z4380,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1473,Z5824,Z1473,Z1473⟩,⟨(R Z2448 u112 112),(R (R Z7565 u47 47) u64 64),(R Z2448 u112 112),(R Z2448 u112 112)⟩,Z3325⟩,⟨⟨(R (R u78 Z701 78) u80 80),Z4690,(R (R u78 Z701 78) u80 80),(R (R u78 Z701 78) u80 80)⟩,⟨(R Z1761 u102 102),Z6350,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2704,(R Z7729 u64 64),Z2704,Z2704⟩,Z3596⟩,⟨⟨(R Z1044 u22 22),(R (R (R Z4994 u15 15) u79 79) u102 102),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R Z1998 u47 47),(R Z6650 u64 64),(R Z1998 u47 47),(R Z1998 u47 47)⟩,(R u117 Z2846 117),Z3837⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4224,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1288,(R Z5480 u91 91),Z1288,Z1288⟩,⟨Z2226,(R Z7151 u64 64),Z2226,Z2226⟩,(R Z3074 u64 64)⟩,⟨⟨(R u65 Z431 65),(R Z4496 u102 102),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u86 Z1531 86),Z5862,(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7620 u47 47),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3378⟩,⟨⟨(R u86 Z895 86),(R Z4728 u124 124),(R u86 Z895 86),(R u86 Z895 86)⟩,⟨Z1816,Z6442,Z1816,Z1816⟩,⟨(R u53 Z2731 53),(R Z7765 u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3674⟩,⟨⟨(R u86 Z1114 86),(R (R Z5023 u15 15) u79 79),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z2027,(R Z6698 u64 64),Z2027,Z2027⟩,Z2903,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4059 u15 15) u79 79),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1136,(R (R (R Z5054 u15 15) u79 79) u124 124),Z1136,Z1136⟩,⟨(R u57 Z2100 57),(R Z6877 u64 64),(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u121 Z2930 121)⟩,⟨⟨(R u65 Z207 65),Z4291,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1340,Z5565,Z1340,Z1340⟩,⟨(R Z2318 u47 47),(R Z7277 u64 64),(R Z2318 u47 47),(R Z2318 u47 47)⟩,Z3205⟩,⟨⟨(R u68 Z580 68),Z4552,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R Z1601 u91 91) u96 96),Z6094,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2649,(R Z7681 u64 64),Z2649,Z2649⟩,Z3446⟩,⟨⟨(R Z967 u91 91),(R (R Z4947 u15 15) u79 79),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u68 Z1862 68),(R Z6529 u64 64),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2756 53),Z7819,(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4091 u15 15) u79 79),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1175,(R Z5357 u102 102),Z1175,Z1175⟩,⟨(R u106 Z2173 106),Z6990,(R u106 Z2173 106),(R u106 Z2173 106)⟩,(R u57 Z2947 57)⟩,⟨⟨(R (R Z303 u8 8) u15 15),(R Z4348 u91 91),(R (R Z303 u8 8) u15 15),(R (R Z303 u8 8) u15 15)⟩,⟨(R u32 Z1407 32),(R Z5751 u124 124),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u48 Z2350 48),(R Z7394 u64 64),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3259⟩,⟨⟨(R u78 Z683 78),(R Z4640 u124 124),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u1 Z1663 1),Z6210,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2675,Z7706,Z2675,Z2675⟩,Z3570⟩,⟨⟨(R u68 Z1008 68),(R (R (R Z4967 u15 15) u79 79) u102 102),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1935,Z6606,Z1935,Z1935⟩,⟨(R u53 Z2818 53),(R (R Z7841 u47 47) u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3799⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4118 u15 15) u79 79),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1235,Z5408,Z1235,Z1235⟩,⟨Z2193,Z7107,Z2193,Z2193⟩,(R u57 Z3003 57)⟩,⟨⟨(R u1 Z392 1),(R Z4410 u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1484,Z5830,Z1484,Z1484⟩,⟨(R (R Z2452 u79 79) u112 112),(R Z7577 u64 64),(R (R Z2452 u79 79) u112 112),(R (R Z2452 u79 79) u112 112)⟩,Z3339⟩,⟨⟨(R u1 Z814 1),(R Z4700 u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1777,Z6378,Z1777,Z1777⟩,⟨Z2715,Z7735,Z2715,Z2715⟩,Z3619⟩,⟨⟨(R u117 (R u86 Z1059 86) 117),(R (R (R (R Z4999 u15 15) u79 79) u102 102) u124 124),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨Z2007,(R Z6664 u47 47),Z2007,Z2007⟩,Z2878,Z3858⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4236,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1305,(R Z5487 u91 91),Z1305,Z1305⟩,⟨Z2234,(R Z7169 u64 64),Z2234,Z2234⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R (R Z465 u14 14) u42 42),(R (R Z4504 u102 102) u124 124),(R (R Z465 u14 14) u42 42),(R (R Z465 u14 14) u42 42)⟩,⟨(R u86 (R u78 Z1543 78) 86),Z5871,(R u86 (R u78 Z1543 78) 86),(R u86 (R u78 Z1543 78) 86)⟩,⟨Z2581,(R Z7632 u64 64),Z2581,Z2581⟩,Z3385⟩,⟨⟨(R u86 Z908 86),(R (R (R Z4922 u15 15) u79 79) u91 91),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R u4 Z1825 4),Z6458,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2737 117),(R Z7779 u47 47),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3683⟩,⟨⟨(R u86 Z1118 86),(R (R Z5027 u15 15) u79 79),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨(R u48 Z2032 48),(R Z6712 u64 64),(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z2907,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4063 u15 15) u79 79) u91 91),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1148,(R Z5208 u91 91),Z1148,Z1148⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6900 u64 64),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,(R u121 Z2935 121)⟩,⟨⟨(R u65 Z214 65),(R Z4302 u124 124),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1349,(R Z5678 u102 102),Z1349,Z1349⟩,⟨Z2323,(R Z7289 u64 64),Z2323,Z2323⟩,Z3209⟩,⟨⟨(R u68 Z592 68),(R Z4610 u124 124),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u32 Z1607 32),Z6118,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2661,(R Z7687 u64 64),Z2661,Z2661⟩,Z3493⟩,⟨⟨(R u4 Z978 4),(R (R Z4951 u15 15) u79 79),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u53 Z1874 53),Z6538,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2780 117),(R Z7826 u64 64),(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3759⟩⟩,⟨⟨⟨Z35,(R (R Z4099 u15 15) u79 79),Z35,Z35⟩,⟨Z1179,(R Z5361 u102 102),Z1179,Z1179⟩,⟨(R u106 Z2177 106),(R Z7015 u64 64),(R u106 Z2177 106),(R u106 Z2177 106)⟩,(R u57 Z2953 57)⟩,⟨⟨(R Z328 u79 79),(R (R Z4358 u91 91) u124 124),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),Z5795,(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨(R u106 Z2380 106),Z7510,(R u106 Z2380 106),(R u106 Z2380 106)⟩,Z3292⟩,⟨⟨(R u78 Z687 78),Z4673,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u65 Z1692 65),Z6226,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2680,(R Z7717 u64 64),Z2680,Z2680⟩,Z3577⟩,⟨⟨(R u68 Z1015 68),(R (R Z4973 u15 15) u79 79),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1945,Z6622,Z1945,Z1945⟩,⟨(R u53 Z2822 53),(R Z7845 u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3823⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4198,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u57 Z1248 57),(R Z5423 u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2212 u47 47),Z7126,(R Z2212 u47 47),(R Z2212 u47 47)⟩,(R u57 Z3013 57)⟩,⟨⟨(R u1 Z402 1),Z4418,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1497,(R Z5836 u124 124),Z1497,Z1497⟩,⟨(R u48 (R u16 Z2472 16) 48),Z7586,(R u48 (R u16 Z2472 16) 48),(R u48 (R u16 Z2472 16) 48)⟩,Z3353⟩,⟨⟨(R u65 Z851 65),Z4705,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1789,Z6406,Z1789,Z1789⟩,⟨(R u53 Z2721 53),(R Z7753 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3635⟩,⟨⟨(R u117 Z1069 117),(R (R Z5004 u15 15) u79 79),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2013,(R Z6672 u64 64),Z2013,Z2013⟩,(R Z2884 u64 64),Z3862⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4244 u124 124),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1315,(R Z5504 u91 91),Z1315,Z1315⟩,⟨Z2238,Z7221,Z2238,Z2238⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u78 Z478 78),(R Z4510 u102 102),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u32 Z1554 32),Z5974,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2602,(R Z7640 u47 47),Z2602,Z2602⟩,Z3415⟩,⟨⟨Z928,(R (R Z4931 u15 15) u79 79),Z928,Z928⟩,⟨(R u4 Z1833 4),(R Z6490 u64 64),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2742 117),(R Z7788 u47 47),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3691⟩,⟨⟨(R u86 Z1122 86),(R (R Z5034 u15 15) u79 79),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2042,Z6831,Z2042,Z2042⟩,Z2911,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4074 u15 15) u79 79) u102 102),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1160,Z5305,Z1160,Z1160⟩,⟨(R u121 Z2125 121),Z6948,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z2939 121)⟩,⟨⟨Z228,Z4310,Z228,Z228⟩,⟨Z1364,(R (R Z5684 u102 102) u124 124),Z1364,Z1364⟩,⟨Z2334,(R Z7342 u64 64),Z2334,Z2334⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4619,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R u32 (R u16 Z1612 16) 32),Z6138,(R u32 (R u16 Z1612 16) 32),(R u32 (R u16 Z1612 16) 32)⟩,⟨Z2666,Z7695,Z2666,Z2666⟩,Z3503⟩,⟨⟨(R u4 Z986 4),(R (R (R Z4957 u15 15) u79 79) u91 91),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1909 117),(R Z6568 u64 64),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 (R u86 Z2786 86) 117),(R (R Z7831 u47 47) u64 64),(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩,Z3776⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4106 u15 15) u79 79),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u32 Z1191 32),Z5388,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u106 Z2183 106),(R Z7028 u47 47),(R u106 Z2183 106),(R u106 Z2183 106)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u68 Z361 68),(R Z4364 u91 91),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1447,Z5812,Z1447,Z1447⟩,⟨Z2438,(R Z7538 u64 64),Z2438,Z2438⟩,(R (R Z3314 u96 96) u112 112)⟩,⟨⟨(R u78 Z697 78),(R Z4682 u124 124),(R u78 Z697 78),(R u78 Z697 78)⟩,⟨Z1712,Z6266,Z1712,Z1712⟩,⟨Z2692,Z7721,Z2692,Z2692⟩,Z3591⟩,⟨⟨(R u53 Z1038 53),(R (R Z4977 u15 15) u79 79),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1950,Z6638,Z1950,Z1950⟩,⟨(R u117 Z2836 117),(R Z7851 u64 64),(R u117 Z2836 117),(R u117 Z2836 117)⟩,Z3829⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4211,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u121 Z1271 121),(R (R Z5449 u91 91) u102 102),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2220,Z7135,Z2220,Z2220⟩,(R u121 Z3037 121)⟩,⟨⟨(R u65 Z424 65),(R Z4484 u102 102),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u32 Z1501 32),Z5858,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7599,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3372⟩,⟨⟨Z879,Z4720,Z879,Z879⟩,⟨Z1808,Z6422,Z1808,Z1808⟩,⟨(R u53 Z2725 53),(R Z7758 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3644⟩,⟨⟨(R u86 Z1107 86),(R (R (R Z5009 u15 15) u79 79) u124 124),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨Z2023,Z6682,Z2023,Z2023⟩,Z2899,Z3873⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4252,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1326,(R Z5531 u102 102),Z1326,Z1326⟩,⟨Z2242,Z7242,Z2242,Z2242⟩,Z3158⟩,⟨⟨(R (R Z514 u12 12) u15 15),Z4522,(R (R Z514 u12 12) u15 15),(R (R Z514 u12 12) u15 15)⟩,⟨(R u32 Z1560 32),Z6006,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2610,(R Z7651 u64 64),Z2610,Z2610⟩,Z3422⟩,⟨⟨Z940,(R (R Z4935 u15 15) u79 79),Z940,Z940⟩,⟨(R u4 Z1838 4),Z6502,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2747 117),(R (R Z7795 u47 47) u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3725⟩,⟨⟨(R u86 Z1126 86),(R (R Z5045 u15 15) u79 79),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z2066,(R Z6847 u64 64),Z2066,Z2066⟩,(R u57 Z2918 57),Z3938⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4056 u15 15) u79 79),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1131,(R (R (R Z5051 u15 15) u79 79) u124 124),Z1131,Z1131⟩,⟨(R (R Z2082 u102 102) u112 112),Z6870,(R (R Z2082 u102 102) u112 112),(R (R Z2082 u102 102) u112 112)⟩,(R u57 Z2927 57)⟩,⟨⟨(R u1 Z187 1),(R Z4266 u102 102),(R u1 Z187 1),(R u1 Z187 1)⟩,⟨Z1337,Z5560,Z1337,Z1337⟩,⟨(R (R Z2293 u112 112) u124 124),(R Z7264 u64 64),(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,(R Z3182 u64 64)⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z4542 u124 124),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1571,(R Z6028 u64 64),Z1571,Z1571⟩,⟨Z2634,(R Z7672 u64 64),Z2634,Z2634⟩,Z3430⟩,⟨⟨Z956,(R (R Z4941 u15 15) u79 79),Z956,Z956⟩,⟨(R u68 Z1857 68),Z6519,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2753,(R (R Z7816 u47 47) u64 64),Z2753,Z2753⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4088 u15 15) u79 79),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1169,Z5339,Z1169,Z1169⟩,⟨(R u106 Z2166 106),Z6983,(R u106 Z2166 106),(R u106 Z2166 106)⟩,(R u121 Z2944 121)⟩,⟨⟨(R u86 (R u78 Z268 78) 86),(R Z4328 u91 91),(R u86 (R u78 Z268 78) 86),(R u86 (R u78 Z268 78) 86)⟩,⟨Z1398,(R Z5704 u102 102),Z1398,Z1398⟩,⟨Z2346,(R Z7369 u64 64),Z2346,Z2346⟩,Z3256⟩,⟨⟨(R u78 Z634 78),Z4632,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u32 (R u16 Z1623 16) 32),(R Z6168 u64 64),(R u32 (R u16 Z1623 16) 32),(R u32 (R u16 Z1623 16) 32)⟩,⟨Z2672,(R Z7702 u47 47),Z2672,Z2672⟩,Z3550⟩,⟨⟨(R u68 Z1002 68),(R (R (R (R Z4963 u15 15) u79 79) u91 91) u124 124),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z1919 u102 102),(R Z6598 u64 64),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u53 Z2809 53),(R Z7837 u47 47),(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3787⟩⟩,⟨⟨⟨Z88,(R (R Z4114 u15 15) u79 79),Z88,Z88⟩,⟨(R u86 Z1221 86),Z5403,(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨(R u106 Z2188 106),(R Z7036 u64 64),(R u106 Z2188 106),(R u106 Z2188 106)⟩,(R u57 Z3000 57)⟩,⟨⟨(R u68 Z379 68),Z4392,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1474,(R Z5825 u124 124),Z1474,Z1474⟩,⟨(R (R Z2449 u79 79) u112 112),(R Z7566 u64 64),(R (R Z2449 u79 79) u112 112),(R (R Z2449 u79 79) u112 112)⟩,Z3327⟩,⟨⟨(R (R u78 Z702 78) u80 80),Z4692,(R (R u78 Z702 78) u80 80),(R (R u78 Z702 78) u80 80)⟩,⟨Z1765,Z6358,Z1765,Z1765⟩,⟨Z2705,(R Z7730 u47 47),Z2705,Z2705⟩,Z3613⟩,⟨⟨(R u117 (R u86 Z1053 86) 117),(R (R (R Z4996 u15 15) u79 79) u102 102),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨(R Z2001 u47 47),Z6654,(R Z2001 u47 47),(R Z2001 u47 47)⟩,(R u117 Z2847 117),Z3840⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4230,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1299,(R Z5483 u91 91),Z1299,Z1299⟩,⟨Z2230,(R Z7160 u47 47),Z2230,Z2230⟩,(R Z3075 u64 64)⟩,⟨⟨Z436,(R Z4498 u102 102),Z436,Z436⟩,⟨(R u78 Z1532 78),Z5864,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7622 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3380⟩,⟨⟨(R u86 Z897 86),Z4730,(R u86 Z897 86),(R u86 Z897 86)⟩,⟨Z1817,(R Z6446 u64 64),Z1817,Z1817⟩,⟨(R u53 Z2732 53),(R (R Z7767 u47 47) u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3675⟩,⟨⟨(R u86 Z1115 86),(R (R Z5024 u15 15) u79 79),(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨Z2028,(R Z6702 u47 47),Z2028,Z2028⟩,Z2904,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4060 u15 15) u79 79),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1141,(R (R (R Z5055 u15 15) u79 79) u124 124),Z1141,Z1141⟩,⟨(R u57 Z2102 57),(R Z6880 u64 64),(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u121 Z2932 121)⟩,⟨⟨(R u65 Z208 65),Z4293,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1344,(R Z5574 u124 124),Z1344,Z1344⟩,⟨(R Z2319 u47 47),(R Z7280 u47 47),(R Z2319 u47 47),(R Z2319 u47 47)⟩,Z3206⟩,⟨⟨(R u68 Z581 68),Z4592,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R (R Z1602 u79 79) u91 91) u96 96),(R Z6098 u64 64),(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R (R Z1602 u79 79) u91 91) u96 96)⟩,⟨Z2658,(R Z7682 u47 47),Z2658,Z2658⟩,Z3488⟩,⟨⟨Z970,(R (R Z4948 u15 15) u79 79),Z970,Z970⟩,⟨(R u68 Z1863 68),(R Z6530 u64 64),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2758 53),(R Z7820 u47 47),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4092 u15 15) u79 79),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1176,(R Z5358 u102 102),Z1176,Z1176⟩,⟨(R u106 Z2174 106),(R Z6991 u64 64),(R u106 Z2174 106),(R u106 Z2174 106)⟩,(R u57 Z2948 57)⟩,⟨⟨(R Z304 u8 8),(R Z4352 u91 91),(R Z304 u8 8),(R Z304 u8 8)⟩,⟨(R u32 Z1412 32),Z5792,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u48 Z2351 48),(R Z7397 u64 64),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3260⟩,⟨⟨(R u78 Z684 78),Z4644,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u1 Z1668 1),Z6214,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2677,Z7710,Z2677,Z2677⟩,Z3572⟩,⟨⟨(R u68 Z1010 68),(R (R Z4968 u15 15) u79 79),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1937,Z6610,Z1937,Z1937⟩,⟨(R u53 Z2819 53),(R Z7842 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3801⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4120 u15 15) u79 79),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u57 Z1239 57),(R Z5409 u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2198,(R Z7117 u64 64),Z2198,Z2198⟩,(R u57 Z3010 57)⟩,⟨⟨(R u1 Z396 1),(R Z4412 u124 124),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1485,Z5833,Z1485,Z1485⟩,⟨(R u48 Z2465 48),Z7579,(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3341⟩,⟨⟨(R u1 Z823 1),Z4701,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1782,Z6394,Z1782,Z1782⟩,⟨(R Z2716 u124 124),(R Z7740 u64 64),(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3620⟩,⟨⟨(R u117 Z1064 117),(R (R (R Z5000 u15 15) u79 79) u102 102),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2008,Z6666,Z2008,Z2008⟩,(R Z2880 u64 64),Z3859⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4238,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1310,(R Z5495 u91 91),Z1310,Z1310⟩,⟨Z2235,(R (R Z7171 u47 47) u64 64),Z2235,Z2235⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R (R (R Z466 u12 12) u14 14) u42 42),(R Z4505 u102 102),(R (R (R Z466 u12 12) u14 14) u42 42),(R (R (R Z466 u12 12) u14 14) u42 42)⟩,⟨(R u78 Z1545 78),Z5923,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2582,Z7633,Z2582,Z2582⟩,Z3386⟩,⟨⟨Z914,(R (R Z4923 u15 15) u79 79),Z914,Z914⟩,⟨(R u4 Z1827 4),Z6462,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2738 117),(R Z7781 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3684⟩,⟨⟨(R u86 Z1119 86),(R (R Z5030 u15 15) u79 79),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z2033,(R Z6730 u64 64),Z2033,Z2033⟩,Z2908,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4064 u15 15) u79 79) u91 91),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1151,Z5283,Z1151,Z1151⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6914 u47 47),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,(R u121 Z2936 121)⟩,⟨⟨(R u65 Z218 65),(R Z4303 u124 124),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1353,(R Z5679 u102 102),Z1353,Z1353⟩,⟨Z2325,(R (R Z7291 u47 47) u64 64),Z2325,Z2325⟩,Z3211⟩,⟨⟨Z599,(R Z4612 u124 124),Z599,Z599⟩,⟨(R u32 Z1608 32),Z6126,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2662,Z7688,Z2662,Z2662⟩,Z3495⟩,⟨⟨(R u4 Z980 4),(R (R (R Z4952 u15 15) u79 79) u91 91),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u53 Z1879 53),Z6546,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2781 117),(R Z7827 u47 47),(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3760⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4100 u15 15) u79 79),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1180,(R Z5362 u102 102),Z1180,Z1180⟩,⟨(R u106 Z2178 106),(R Z7021 u64 64),(R u106 Z2178 106),(R u106 Z2178 106)⟩,(R u57 Z2955 57)⟩,⟨⟨(R Z329 u79 79),(R (R Z4359 u91 91) u124 124),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R (R Z1444 u91 91) u124 124),Z5805,(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R u106 (R u78 Z2381 78) 106),(R Z7511 u64 64),(R u106 (R u78 Z2381 78) 106),(R u106 (R u78 Z2381 78) 106)⟩,(R (R Z3311 u112 112) u124 124)⟩,⟨⟨(R u78 Z688 78),Z4676,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R u65 Z1698 65),(R Z6230 u64 64),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2681,Z7718,Z2681,Z2681⟩,Z3578⟩,⟨⟨(R u68 Z1016 68),(R (R Z4974 u15 15) u79 79),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1946,(R Z6626 u64 64),Z1946,Z1946⟩,⟨(R u117 Z2833 117),(R (R Z7847 u47 47) u64 64),(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3826⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4206 u102 102),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u57 Z1250 57),(R Z5427 u91 91),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2213,(R Z7127 u64 64),Z2213,Z2213⟩,(R u57 Z3014 57)⟩,⟨⟨(R u1 Z404 1),(R Z4470 u102 102),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1498,Z5837,Z1498,Z1498⟩,⟨(R (R u48 (R Z2475 u47 47) 48) u64 64),(R Z7587 u64 64),(R (R u48 (R Z2475 u47 47) 48) u64 64),(R (R u48 (R Z2475 u47 47) 48) u64 64)⟩,Z3355⟩,⟨⟨Z859,Z4714,Z859,Z859⟩,⟨Z1799,Z6407,Z1799,Z1799⟩,⟨(R u53 Z2722 53),Z7755,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3637⟩,⟨⟨(R u86 Z1103 86),(R (R Z5006 u15 15) u79 79),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨Z2014,Z6674,Z2014,Z2014⟩,Z2892,Z3864⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4246,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1316,(R (R Z5506 u91 91) u124 124),Z1316,Z1316⟩,⟨Z2239,(R Z7226 u64 64),Z2239,Z2239⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u106 (R u78 Z479 78) 106),(R Z4512 u102 102),(R u106 (R u78 Z479 78) 106),(R u106 (R u78 Z479 78) 106)⟩,⟨(R u32 Z1555 32),Z5978,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2607,Z7641,Z2607,Z2607⟩,Z3417⟩,⟨⟨Z932,(R (R Z4932 u15 15) u79 79),Z932,Z932⟩,⟨(R u4 Z1834 4),(R Z6492 u64 64),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2743 117),(R Z7790 u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3692⟩,⟨⟨(R u86 Z1123 86),(R (R Z5035 u15 15) u79 79),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨(R u48 Z2044 48),Z6833,(R u48 Z2044 48),(R u48 Z2044 48)⟩,(R u57 Z2914 57),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z4076 u15 15) u79 79) u102 102),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1161,(R (R Z5315 u91 91) u102 102),Z1161,Z1161⟩,⟨(R u121 Z2126 121),(R Z6958 u64 64),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 Z2940 121)⟩,⟨⟨(R (R (R Z249 u8 8) u14 14) u22 22),(R Z4314 u91 91),(R (R (R Z249 u8 8) u14 14) u22 22),(R (R (R Z249 u8 8) u14 14) u22 22)⟩,⟨Z1365,(R Z5685 u102 102),Z1365,Z1365⟩,⟨Z2336,Z7344,Z2336,Z2336⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4620,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u32 (R u16 Z1614 16) 32),Z6146,(R u32 (R u16 Z1614 16) 32),(R u32 (R u16 Z1614 16) 32)⟩,⟨Z2667,(R Z7696 u64 64),Z2667,Z2667⟩,Z3505⟩,⟨⟨(R u4 Z987 4),(R (R (R Z4958 u15 15) u79 79) u91 91),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1911 117),Z6570,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 (R u86 Z2788 86) 117),(R Z7832 u64 64),(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩,Z3778⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4108 u15 15) u79 79),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u32 Z1200 32),Z5389,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u106 Z2184 106),(R Z7030 u64 64),(R u106 Z2184 106),(R u106 Z2184 106)⟩,(R u121 (R u106 Z2980 106) 121)⟩,⟨⟨(R u68 Z366 68),(R Z4366 u91 91),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1469,Z5813,Z1469,Z1469⟩,⟨Z2439,(R Z7545 u64 64),Z2439,Z2439⟩,(R (R (R Z3315 u96 96) u112 112) u124 124)⟩,⟨⟨(R u78 Z698 78),(R Z4683 u124 124),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R Z1734 u42 42),Z6270,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2693,(R Z7722 u64 64),Z2693,Z2693⟩,Z3593⟩,⟨⟨(R u53 Z1039 53),(R (R Z4978 u15 15) u79 79),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z1977,(R Z6642 u47 47),Z1977,Z1977⟩,⟨(R u117 Z2843 117),(R (R Z7852 u47 47) u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3830⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4212,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u121 Z1279 121),(R (R (R Z5451 u91 91) u102 102) u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2222,(R Z7136 u64 64),Z2222,Z2222⟩,(R u121 Z3039 121)⟩,⟨⟨(R u65 Z427 65),(R Z4490 u102 102),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u32 Z1504 32),Z5859,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7602 u47 47),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3373⟩,⟨⟨(R Z885 u22 22),(R Z4722 u124 124),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1813,Z6426,Z1813,Z1813⟩,⟨(R u53 Z2726 53),(R Z7760 u47 47),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3647⟩,⟨⟨(R u86 Z1108 86),(R (R Z5010 u15 15) u79 79),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z2024,(R Z6686 u64 64),Z2024,Z2024⟩,Z2900,Z3874⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4254 u91 91),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1328,(R Z5539 u124 124),Z1328,Z1328⟩,⟨(R u48 Z2248 48),(R Z7247 u64 64),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3175⟩,⟨⟨(R (R Z515 u12 12) u15 15),Z4524,(R (R Z515 u12 12) u15 15),(R (R Z515 u12 12) u15 15)⟩,⟨(R u32 Z1562 32),Z6010,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2611,Z7656,Z2611,Z2611⟩,Z3424⟩,⟨⟨Z941,(R (R Z4936 u15 15) u79 79),Z941,Z941⟩,⟨(R u68 Z1848 68),Z6510,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2748 117),(R Z7796 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3726⟩,⟨⟨(R u86 Z1127 86),(R (R Z5046 u15 15) u79 79),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨(R (R Z2077 u102 102) u112 112),(R Z6855 u64 64),(R (R Z2077 u102 102) u112 112),(R (R Z2077 u102 102) u112 112)⟩,(R u57 Z2920 57),Z3939⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24551 ok24551)
