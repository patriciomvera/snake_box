import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s38976 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3227913) (lf 6936714439023520940044) (lf 155653)) (node (lf 2080595983) (lf 1135002772535476270) (lf 990906278237306916) (lf 2080595983)) (node (lf 34638710399003) (lf 7600896314765679738910) (lf 34638710399003) (lf 34638710399003)) (node (lf 1040415) (lf 9298239990318203011150) (lf 1040415) (lf 1040415))) (node (node (lf 1646737) (lf 3473717) (lf 6789149494732342476814) (lf 1646737)) (node (lf 127005338427555) (lf 126452763508820) (lf 127005338427555) (lf 127005338427555)) (node (lf 8338874188302428700867) (lf 837764095402262572) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1080992019110232232) (lf 124803965501452) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 3288604689) (lf 3408231) (lf 7969840197942238478356) (lf 3288604689)) (node (lf 103915460010125) (lf 1035914782559158300) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535388921869) (lf 1135002771931168814) (lf 44535388921869) (lf 44535388921869)) (node (lf 17114718383) (lf 1022424877887946778) (lf 17114718383) (lf 17114718383))) (node (node (lf 5972893717) (lf 131950321729564) (lf 990900780007997466) (lf 5972893717)) (node (lf 11289668610479358230546) (lf 1144027563506122780) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 1080978823360086160) (lf 981886979388637242) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 66528440295481) (lf 120958896332860) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 1138823) (lf 3227925) (lf 7969840193544191967244) (lf 1138823)) (node (lf 1318945) (lf 1135006071070359604) (lf 120958090723376) (lf 1318945)) (node (lf 33539064504349) (lf 9371864810638310735902) (lf 33539064504349) (lf 33539064504349)) (node (lf 1859779) (lf 1080990361923141716) (lf 1859779) (lf 1859779))) (node (node (lf 11476787339) (lf 3162431) (lf 8560172033800502018062) (lf 11476787339)) (node (lf 11879653543) (lf 126450683117573) (lf 11879653543) (lf 11879653543)) (node (lf 98531217785703672605851654) (lf 94564711563308) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1941675) (lf 1022420479036063758) (lf 1941675) (lf 1941675))) (node (node (lf 1812111379) (lf 3539313) (lf 1044956069761974292) (lf 1812111379)) (node (lf 34637770743823) (lf 837765192095219740) (lf 34637770743823) (lf 34637770743823)) (node (lf 130306960629957) (lf 9372026949020989390894) (lf 130306960629957) (lf 130306960629957)) (node (lf 16175177905) (lf 1022425977802244128) (lf 16175177905) (lf 16175177905))) (node (node (lf 32437673631771) (lf 927828389891653639) (lf 990888685782564896) (lf 32437673631771)) (node (lf 31339638464533) (lf 136347495727132) (lf 31339638464533) (lf 31339638464533)) (node (lf 48933972254741) (lf 9150620990736868098106) (lf 48933972254741) (lf 48933972254741)) (node (lf 136904835801273) (lf 124809335324742) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 1220741) (lf 3211553) (lf 6493920524759159963662) (lf 1220741)) (node (lf 11476967587) (lf 1080966174210916410) (lf 882808885621538876) (lf 11476967587)) (node (lf 139100906021037) (lf 981871586896986142) (lf 139100906021037) (lf 139100906021037)) (node (lf 108203214782563297027211302) (lf 9371981937213971415130) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 918813498284261508) (lf 3375437) (lf 6051252713483388846100) (lf 918813498284261508)) (node (lf 11745468587) (lf 1135033558256893957) (lf 11745468587) (lf 11745468587)) (node (lf 5436416069) (lf 9372062976718496792620) (lf 5436416069) (lf 5436416069)) (node (lf 8389501029) (lf 124804502372372) (lf 8389501029) (lf 8389501029))) (node (node (lf 46731190509587) (lf 3441021) (lf 6789140491931134230550) (lf 46731190509587)) (node (lf 1071953480082833550) (lf 98962757812252) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 5302181903) (lf 9298086853637220974644) (lf 5302181903) (lf 5302181903)) (node (lf 111830139851395718072385586) (lf 936838890701586468) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 981886983952621706) (lf 783720902088310828) (lf 120957016981536) (lf 981886983952621706)) (node (lf 9002857885867424759972) (lf 7600833264370896437278) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5973385289) (lf 1135019264605585484) (lf 5973385289) (lf 5973385289)) (node (lf 1711436585663037500) (lf 7305550241306580729868) (lf 1711436585663037500) (lf 1711436585663037500)))) (node (node (node (lf 204817) (lf 3391789) (lf 8559964868217642598414) (lf 204817)) (node (lf 99517413531813) (lf 113258623828046) (lf 8560226106682844512324) (lf 99517413531813)) (node (lf 12685025441) (lf 9298239963929923944478) (lf 12685025441) (lf 12685025441)) (node (lf 66527500754985) (lf 9372063008604333998182) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 113810124955787) (lf 3539291) (lf 8560027921910960783380) (lf 113810124955787)) (node (lf 90671650296583557193433100) (lf 1144050653250650117) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1663051) (lf 918829987132964910) (lf 1663051) (lf 1663051)) (node (lf 7584211023) (lf 1022424877619511318) (lf 7584211023) (lf 7584211023))) (node (node (lf 1252017190694215686) (lf 94566925828124) (lf 6936696432321592819738) (lf 1252017190694215686)) (node (lf 11879702697) (lf 927853678659469340) (lf 11879702697) (lf 11879702697)) (node (lf 5436465229) (lf 9371981916323250487348) (lf 5436465229) (lf 5436465229)) (node (lf 8121131061) (lf 1022435874480783408) (lf 8121131061) (lf 8121131061))) (node (node (lf 10478020867438799912972) (lf 1144008871808172037) (lf 8560081973902582349860) (lf 10478020867438799912972)) (node (lf 1405154423310975000) (lf 8855220868584682405918) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 1126020867820241098) (lf 1135020364117213262) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 2072825) (lf 675616914080448524) (lf 2072825) (lf 2072825))))) (node (node (node (node (lf 286727) (lf 3195149) (lf 747674508118507532) (lf 286727)) (node (lf 4228112407) (lf 918833285130780677) (lf 8560081975002093977638) (lf 4228112407)) (node (lf 94905178124558541550600218) (lf 8486340030305348829214) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8523472927) (lf 9372081009808703979598) (lf 8523472927) (lf 8523472927))) (node (node (lf 7379454317793767374980) (lf 3227961) (lf 990883187016384526) (lf 7379454317793767374980)) (node (lf 1384489) (lf 138546787287045) (lf 1384489) (lf 1384489)) (node (lf 55531042021443) (lf 9371783753541599313964) (lf 55531042021443) (lf 55531042021443)) (node (lf 909421) (lf 1022435872064864268) (lf 909421) (lf 909421))) (node (node (lf 10805715087) (lf 3309929) (lf 891794094777942036) (lf 10805715087)) (node (lf 8707709976289488486564) (lf 1144001175226662940) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12248998395249496195084) (lf 9150566940944269787182) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 62129454063665) (lf 124809334964250) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10268893333) (lf 138547391594524) (lf 6125057710773940551712) (lf 10268893333)) (node (lf 12148170899) (lf 131948912214044) (lf 12148170899) (lf 12148170899)) (node (lf 5704933443) (lf 1135009369000935482) (lf 5704933443) (lf 5704933443)) (node (lf 13872496543863466164280) (lf 124807723647038) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 1335435) (lf 3211543) (lf 120955674804236) (lf 1335435)) (node (lf 2214846481) (lf 918836583665713157) (lf 990910677089189936) (lf 2214846481)) (node (lf 68723570860061) (lf 8486430102297896402974) (lf 68723570860061) (lf 68723570860061)) (node (lf 57731139018789) (lf 1117024657037197396) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 7453250302387237781643) (lf 3547567) (lf 990910674807488526) (lf 7453250302387237781643)) (node (lf 12416524453) (lf 131950321729636) (lf 12416524453) (lf 12416524453)) (node (lf 13893181639) (lf 9371927868729675431980) (lf 13893181639) (lf 13893181639)) (node (lf 1958059) (lf 936826794463068174) (lf 1958059) (lf 1958059))) (node (node (lf 10134659219) (lf 3252619) (lf 990876590483390486) (lf 10134659219)) (node (lf 91277957880799342247591950) (lf 981880382318559260) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 8117504253868195217548) (lf 7527109350565335220276) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16174948529) (lf 138003474546720) (lf 16174948529) (lf 16174948529))) (node (node (lf 50031738707987) (lf 86870344892446) (lf 7969822190140798730272) (lf 50031738707987)) (node (lf 93091568025198314593337364) (lf 1117019159478976540) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12544308434414017740820) (lf 9298239979323086733370) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1007707) (lf 138003474939984) (lf 1007707) (lf 1007707)))) (node (node (node (lf 188423) (lf 3178789) (lf 7231790287708884205582) (lf 188423)) (node (lf 12013887651) (lf 1144016568860000314) (lf 7674728343549600366652) (lf 12013887651)) (node (lf 139100905971885) (lf 9298140884738121613342) (lf 139100905971885) (lf 139100905971885)) (node (lf 1071984270166999238) (lf 9372063002007264231514) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 1171471) (lf 3490125) (lf 720657308400746516) (lf 1171471)) (node (lf 11745452195) (lf 1144040757645852679) (lf 11745452195) (lf 11745452195)) (node (lf 7047094345) (lf 8855247898978539700270) (lf 7047094345) (lf 7047094345)) (node (lf 8389500973) (lf 1022435872601735188) (lf 8389500973) (lf 8389500973))) (node (node (lf 83417800140907063963435012) (lf 3359103) (lf 6936804516513626652694) (lf 83417800140907063963435012)) (node (lf 62125695688745) (lf 1135006070465789980) (lf 62125695688745) (lf 62125695688745)) (node (lf 131405666967751) (lf 1080962874132299828) (lf 131405666967751) (lf 131405666967751)) (node (lf 2007219) (lf 1022424878693253158) (lf 2007219) (lf 2007219))) (node (node (lf 18143888236557) (lf 918828887084204037) (lf 990899680899006496) (lf 18143888236557)) (node (lf 9002857885867424645268) (lf 8855211861385427648542) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8120901657) (lf 1144026463994675276) (lf 8120901657) (lf 8120901657)) (node (lf 16980484285) (lf 5682263784414951669772) (lf 16980484285) (lf 16980484285)))) (node (node (node (lf 598057) (lf 3522861) (lf 6051252710184853962766) (lf 598057)) (node (lf 810742502000967812) (lf 1080977169192976462) (lf 990910679236673616) (lf 810742502000967812)) (node (lf 1515697) (lf 9372080983420424912926) (lf 1515697) (lf 1515697)) (node (lf 66527500738633) (lf 9372081028500401651824) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 7600770206283894702214) (lf 3440993) (lf 6936768486617095995412) (lf 7600770206283894702214)) (node (lf 90673421238057828838834188) (lf 1144052852273938437) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 6107521035) (lf 927837186387722286) (lf 6107521035) (lf 6107521035)) (node (lf 7449927727) (lf 124809334931478) (lf 7449927727) (lf 7449927727))) (node (node (lf 1253527) (lf 98964972404764) (lf 990879889286758426) (lf 1253527)) (node (lf 132503030833321) (lf 1035940071326973980) (lf 132503030833321) (lf 132503030833321)) (node (lf 7583965257) (lf 9372062981116543303732) (lf 7583965257) (lf 7583965257)) (node (lf 7852564565) (lf 1022420481854636088) (lf 7852564565) (lf 7852564565))) (node (node (lf 34636831121435) (lf 810743599364210734) (lf 8560118002699601379364) (lf 34636831121435)) (node (lf 11511308765289616048152) (lf 6862999530218191224862) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1126020317460381850) (lf 9298140911126400680014) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3162371) (lf 7674539165976971395084) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 286739) (lf 3326221) (lf 7969786150348663422988) (lf 286739)) (node (lf 88521357582479) (lf 981883680853491717) (lf 6936804530807277813808) (lf 88521357582479)) (node (lf 103916399583387) (lf 9371783745845017919518) (lf 103916399583387) (lf 103916399583387)) (node (lf 5973352481) (lf 1117012562409111636) (lf 5973352481) (lf 5973352481))) (node (node (lf 2885787659) (lf 3391803) (lf 6936804512115580141582) (lf 2885787659)) (node (lf 7046766631) (lf 139646433132551) (lf 7046766631) (lf 7046766631)) (node (lf 55531042086981) (lf 8855355984270085161004) (lf 55531042086981) (lf 55531042086981)) (node (lf 909355) (lf 1022398488803180558) (lf 909355) (lf 909355))) (node (node (lf 11879456909) (lf 3457387) (lf 1044916484390240276) (lf 11879456909)) (node (lf 8707709976289488437388) (lf 927836086473162780) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 121510062301387) (lf 1080959575597547566) (lf 121510062301387) (lf 121510062301387)) (node (lf 13577312605488242360368) (lf 1022408385615937568) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 10805780629) (lf 774706000279355397) (lf 738678303980027936) (lf 10805780629)) (node (lf 12550824099) (lf 119853479051292) (lf 12550824099) (lf 12550824099)) (node (lf 1794259) (lf 8855419042361449857082) (lf 1794259) (lf 1794259)) (node (lf 13872496542763149099064) (lf 15235514430) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 1597603) (lf 3326231) (lf 7969930265536739541004) (lf 1597603)) (node (lf 10805829785) (lf 102263507550266) (lf 7674692312553558081592) (lf 10805829785)) (node (lf 68723570745373) (lf 9371873817837565493278) (lf 68723570745373) (lf 68723570745373)) (node (lf 1892455) (lf 1144050653250650196) (lf 1892455) (lf 1892455))) (node (node (lf 80999653353768227677749252) (lf 3293509) (lf 675621312126959636) (lf 80999653353768227677749252)) (node (lf 15637881001) (lf 139646433263621) (lf 15637881001) (lf 15637881001)) (node (lf 15503777987) (lf 1135001672419672108) (lf 15503777987) (lf 15503777987)) (node (lf 2056363) (lf 1044959917650018318) (lf 2056363) (lf 2056363))) (node (node (lf 10403111059) (lf 3449251) (lf 6493974572352735019030) (lf 10403111059)) (node (lf 97318524477583) (lf 1116988373152940060) (lf 97318524477583) (lf 97318524477583)) (node (lf 8707854109071898083468) (lf 9297996781644673400884) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 958547) (lf 1022413883442593828) (lf 958547) (lf 958547))) (node (node (lf 102815008776331) (lf 1080950781048127518) (lf 7674692299359418548256) (lf 102815008776331)) (node (lf 103916265447589) (lf 1135039055815114780) (lf 103916265447589) (lf 103916265447589)) (node (lf 14564253847) (lf 9372080998813587701818) (lf 14564253847) (lf 14564253847)) (node (lf 2056411) (lf 127558584336488) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1237127) (lf 3309861) (lf 5682272792713718054926) (lf 1237127)) (node (lf 55528894275619) (lf 1080976069681348684) (lf 8560226102284798001212) (lf 55528894275619)) (node (lf 69823216705567) (lf 1116979577060360222) (lf 69823216705567) (lf 69823216705567)) (node (lf 62129454243941) (lf 1144040757645852772) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 81605370651179753903570950) (lf 3424597) (lf 8560009907512451268628) (lf 81605370651179753903570950)) (node (lf 12550758539) (lf 1135039055815114757) (lf 12550758539) (lf 12550758539)) (node (lf 14564270279) (lf 837765193840148526) (lf 14564270279) (lf 14564270279)) (node (lf 16175177901) (lf 1022401787874983958) (lf 16175177901) (lf 16175177901))) (node (node (lf 810731505810817156) (lf 3473791) (lf 7305757412386998288406) (lf 810731505810817156)) (node (lf 11215841098488869093392) (lf 102260219002908) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 131405532684431) (lf 8855419039062914973748) (lf 131405532684431) (lf 131405532684431)) (node (lf 1859795) (lf 1044959919260631078) (lf 1859795) (lf 1859795))) (node (node (lf 33537051025421) (lf 981879285692973100) (lf 8560181050895361425440) (lf 33537051025421)) (node (lf 12013854871) (lf 6641611579735509680158) (lf 12013854871) (lf 12013854871)) (node (lf 136354006106264) (lf 9298276018015710412876) (lf 136354006106264) (lf 136354006106264)) (node (lf 8523800639) (lf 6936642381429482881036) (lf 8523800639) (lf 8523800639)))) (node (node (node (lf 1384583) (lf 3211569) (lf 6936696425724523053070) (lf 1384583)) (node (lf 88859811084653856798556166) (lf 1135020364721520718) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1597507) (lf 9297942734051098345516) (lf 1597507) (lf 1597507)) (node (lf 136905372803303) (lf 1022399588180606988) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1187857) (lf 3539297) (lf 6936804515414115024916) (lf 1187857)) (node (lf 103915460059301) (lf 783713199668314140) (lf 103915460059301) (lf 103915460059301)) (node (lf 13758980235) (lf 9150512897748741242926) (lf 13758980235) (lf 13758980235)) (node (lf 16175194343) (lf 1130491477735243802) (lf 16175194343) (lf 16175194343))) (node (node (lf 1302679) (lf 102263507337244) (lf 990888685379911706) (lf 1302679)) (node (lf 16174686377) (lf 1144026463994478620) (lf 16174686377) (lf 16174686377)) (node (lf 132505178595529) (lf 9371864826031473524794) (lf 132505178595529) (lf 132505178595529)) (node (lf 16712114357) (lf 1022435875017654328) (lf 16712114357) (lf 16712114357))) (node (node (lf 2214846487) (lf 95666437783598) (lf 990895283120865316) (lf 2214846487)) (node (lf 1515673) (lf 8043591150937750011934) (lf 1515673) (lf 1515673)) (node (lf 138553297944780) (lf 1117005965339426894) (lf 138553297944780) (lf 138553297944780)) (node (lf 3293443) (lf 6493974566855176880140) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1138821) (lf 3260687) (lf 7674674273965792755724) (lf 1138821)) (node (lf 87971601793174) (lf 1080962874132037637) (lf 7231970450385677025328) (lf 87971601793174)) (node (lf 9224218816401005428890) (lf 918821192113684510) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 843875) (lf 131948912345172) (lf 843875) (lf 843875))) (node (node (lf 10403029131) (lf 3522875) (lf 882783596854099982) (lf 10403029131)) (node (lf 3825606697) (lf 1117012563281772634) (lf 3825606697) (lf 3825606697)) (node (lf 109964384813188) (lf 9150512896649229615148) (lf 109964384813188) (lf 109964384813188)) (node (lf 1958125) (lf 1022407284896333838) (lf 1958125) (lf 1958125))) (node (node (lf 14027202705) (lf 3408241) (lf 990900779605344276) (lf 14027202705)) (node (lf 26941189349391) (lf 1116987273641295900) (lf 26941189349391) (lf 26941189349391)) (node (lf 114912724033677) (lf 9150620984139798331438) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175194321) (lf 1022420480244023328) (lf 16175194321) (lf 16175194321))) (node (node (lf 14563942553) (lf 837756401035460638) (lf 6936768493214165762080) (lf 14563942553)) (node (lf 31339638579221) (lf 1135026961187029020) (lf 31339638579221) (lf 31339638579221)) (node (lf 14698569875) (lf 1080966172667314234) (lf 14698569875) (lf 14698569875)) (node (lf 136905641107641) (lf 1022431477776384068) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 172037) (lf 3473693) (lf 5534689832924518449166) (lf 172037)) (node (lf 2617548835) (lf 1035930177802911802) (lf 120958627594296) (lf 2617548835)) (node (lf 12685107373) (lf 1080950779504394270) (lf 12685107373) (lf 12685107373)) (node (lf 108203214782563847118798918) (lf 1117012562409193562) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 95117487743115) (lf 3227975) (lf 693635710636474388) (lf 95117487743115)) (node (lf 3959791659) (lf 1080990363332509798) (lf 3959791659) (lf 3959791659)) (node (lf 4899528773) (lf 9371981911925203976236) (lf 4899528773) (lf 4899528773)) (node (lf 7584194661) (lf 1022407285298987028) (lf 7584194661) (lf 7584194661))) (node (node (lf 14161240211) (lf 3219847) (lf 7305631311597431685142) (lf 14161240211)) (node (lf 792729753094504590) (lf 918833285130780700) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 44535523106831) (lf 927840484922605620) (lf 44535523106831) (lf 44535523106831)) (node (lf 974899) (lf 1022424878559035428) (lf 974899) (lf 974899))) (node (node (lf 120409073868939) (lf 1134993975837704199) (lf 882793492458749984) (lf 120409073868939)) (node (lf 134702591025317) (lf 1144052852273938460) (lf 134702591025317) (lf 134702591025317)) (node (lf 118761350283414) (lf 112156897607756) (lf 118761350283414) (lf 118761350283414)) (node (lf 14020088513050675347516) (lf 6124958620587021942796) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 139271) (lf 3260711) (lf 675618013592076302) (lf 139271)) (node (lf 88255274378863047984037892) (lf 1144026463994478597) (lf 120960238354494) (lf 88255274378863047984037892)) (node (lf 1432213954964602910) (lf 9150620975343705309214) (lf 1432213954964602910) (lf 1432213954964602910)) (node (lf 66528037642343) (lf 1144050653250650212) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 96217938927759) (lf 3359067) (lf 738671706910261268) (lf 96217938927759)) (node (lf 33538393350181) (lf 1144046255673950320) (lf 33538393350181) (lf 33538393350181)) (node (lf 15638012101) (lf 8855274920576303972398) (lf 15638012101) (lf 15638012101)) (node (lf 1135039063399170220) (lf 1022408384944848918) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 98966248267908) (lf 95666437472263) (lf 8560136009401529499670) (lf 98966248267908)) (node (lf 11216124826914660876304) (lf 1080966172666970140) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1071971074416656526) (lf 1116991671688265780) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 2007157) (lf 1022424879364341808) (lf 2007157) (lf 2007157))) (node (node (lf 33537050976269) (lf 1080958477495304236) (lf 6789194542823244169252) (lf 33537050976269)) (node (lf 12349390998) (lf 783713202218582046) (lf 12349390998) (lf 12349390998)) (node (lf 6107521051) (lf 113256409235534) (lf 6107521051) (lf 6107521051)) (node (lf 2089213) (lf 990873291277369356) (lf 2089213) (lf 2089213)))) (node (node (node (lf 1384581) (lf 3162419) (lf 7969714093854136991758) (lf 1384581)) (node (lf 127004935774371) (lf 119855693643860) (lf 127004935774371) (lf 127004935774371)) (node (lf 13356277955) (lf 8855247897879028072492) (lf 13356277955) (lf 13356277955)) (node (lf 136904835915945) (lf 1022408384273760268) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 5435957263) (lf 3457381) (lf 990893083023835156) (lf 5435957263)) (node (lf 97318390243469) (lf 927828389891653660) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698504387) (lf 95664223191086) (lf 14698504387) (lf 14698504387)) (node (lf 17114718439) (lf 1022418280818081818) (lf 17114718439) (lf 17114718439))) (node (node (lf 3825410071) (lf 112155286536199) (lf 7969840201240773361690) (lf 3825410071)) (node (lf 3959857203) (lf 1035941170838618140) (lf 3959857203) (lf 3959857203)) (node (lf 1080978823360118984) (lf 8855364999165921312826) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 8121147495) (lf 1022424880169648188) (lf 8121147495) (lf 8121147495))) (node (node (lf 17044242358287) (lf 1080959577006932014) (lf 990899681167441956) (lf 17044242358287)) (node (lf 16711622825) (lf 9150395795362336374814) (lf 16711622825) (lf 16711622825)) (node (lf 1040475) (lf 9150621001731984375886) (lf 1040475) (lf 1040475)) (node (lf 3514795) (lf 7969714092754625363980) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 548869) (lf 3260681) (lf 738667308863750156) (lf 548869)) (node (lf 4228112411) (lf 1144009971790233646) (lf 6789194543922755797030) (lf 4228112411)) (node (lf 34638576115739) (lf 837756397747126302) (lf 34638576115739) (lf 34638576115739)) (node (lf 8523571279) (lf 9372026966613175435342) (lf 8523571279) (lf 8523571279))) (node (node (lf 1384601) (lf 3522869) (lf 6936723447322287325198) (lf 1384601)) (node (lf 15503515811) (lf 131950321729620) (lf 15503515811) (lf 15503515811)) (node (lf 1613893) (lf 8855274919476792344620) (lf 1613893) (lf 1613893)) (node (lf 1117020816129196200) (lf 1022424876948422668) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 5436088337) (lf 3424615) (lf 990895282047123476) (lf 5436088337)) (node (lf 130304812884133) (lf 1080950779503951900) (lf 130304812884133) (lf 130304812884133)) (node (lf 42336231399437) (lf 1144009971320127534) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040714415) (lf 1022425977399590938) (lf 16040714415) (lf 16040714415))) (node (node (lf 3825475609) (lf 131950455947292) (lf 990906277566218266) (lf 3825475609)) (node (lf 1482931) (lf 119852807913500) (lf 1482931) (lf 1482931)) (node (lf 1080978823225868432) (lf 102261292957754) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 66528440164409) (lf 124809335242812) (lf 66528440164409) (lf 66528440164409)))) (node (node (node (lf 1204359) (lf 3277077) (lf 990895281510252556) (lf 1204359)) (node (lf 18144022470681) (lf 1144013270325116980) (lf 7969930285327948841008) (lf 18144022470681)) (node (lf 68723570860085) (lf 927828390294700062) (lf 68723570860085) (lf 68723570860085)) (node (lf 1859747) (lf 1117019159478976596) (lf 1859747) (lf 1859747))) (node (node (lf 13624270987) (lf 3244351) (lf 8560181040999756775438) (lf 13624270987)) (node (lf 12416524455) (lf 126452763508836) (lf 12416524455) (lf 12416524455)) (node (lf 12027736542807803314182) (lf 1144008871808499756) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1958115) (lf 124804099719182) (lf 1958115) (lf 1958115))) (node (node (lf 5570207763) (lf 3359091) (lf 5903651740395191353366) (lf 5570207763)) (node (lf 34637770711055) (lf 918829986595848220) (lf 34637770711055) (lf 34637770711055)) (node (lf 121509793800333) (lf 9298276001523035996206) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175145169) (lf 1022431475360464928) (lf 16175145169) (lf 16175145169))) (node (node (lf 50029859676187) (lf 927828393717252126) (lf 6936804522011184791584) (lf 50029859676187)) (node (lf 33538661720085) (lf 138546787418140) (lf 33538661720085) (lf 33538661720085)) (node (lf 12544308436063486623812) (lf 9298194943326812946490) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1121530463204868280) (lf 1044959921408114758) (lf 1121530463204868280) (lf 1121530463204868280)))) (node (node (node (lf 1351813) (lf 3244321) (lf 6789068429939049660430) (lf 1351813)) (node (lf 12013838499) (lf 1116994971095728186) (lf 936852081955291196) (lf 12013838499)) (node (lf 12685058221) (lf 8486484145493424947230) (lf 12685058221) (lf 12685058221)) (node (lf 131407277777063) (lf 9150666044325327929434) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 7527046280383705464964) (lf 3391821) (lf 6493974571253223391252) (lf 7527046280383705464964)) (node (lf 11611234467) (lf 1135033558861054054) (lf 11611234467) (lf 11611234467)) (node (lf 5973286981) (lf 9372080991117006307372) (lf 5973286981) (lf 5973286981)) (node (lf 7315693645) (lf 1022424877485293588) (lf 7315693645) (lf 7315693645))) (node (node (lf 29139004497941) (lf 3473789) (lf 6936714444521079078934) (lf 29139004497941)) (node (lf 1071952929991475342) (lf 1035926877187244060) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 100949364581849158054887438) (lf 9371873829932193398836) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 2056437) (lf 1022435873675477028) (lf 2056437) (lf 2056437))) (node (node (lf 981886983751221386) (lf 810742499852582956) (lf 1044923081460006944) (lf 981886983751221386)) (node (lf 9002857885867424759956) (lf 8043555122140730982430) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8120901717) (lf 1144026463994544204) (lf 8120901717) (lf 8120901717)) (node (lf 16980549853) (lf 7674485122781442850828) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 335889) (lf 3440941) (lf 5903651735997144842254) (lf 335889)) (node (lf 6641602578041397330052) (lf 981897977390645326) (lf 8560262135479863541828) (lf 6641602578041397330052)) (node (lf 1548465) (lf 9372026940224896368670) (lf 1548465) (lf 1548465)) (node (lf 66528037642341) (lf 9372081023002843512934) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 113811198697611) (lf 3318163) (lf 6936723450620822208532) (lf 113811198697611)) (node (lf 90673421238059478307651620) (lf 1144050653720461432) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5302231115) (lf 8043699246124900122670) (lf 5302231115) (lf 5302231115)) (node (lf 7584210991) (lf 1022425977131155478) (lf 7584210991) (lf 7584210991))) (node (node (lf 10268893331) (lf 95666437472284) (lf 720660606935629850) (lf 10268893331)) (node (lf 11879702673) (lf 112155823800348) (lf 11879702673) (lf 11879702673)) (node (lf 62127843434573) (lf 9150666023434607001652) (lf 62127843434573) (lf 62127843434573)) (node (lf 8389566565) (lf 124809335144496) (lf 8389566565) (lf 8389566565))) (node (node (lf 1302559) (lf 1144008872278605868) (lf 828752495550857252) (lf 1302559)) (node (lf 1405189058262892568) (lf 9150368773764572102686) (lf 1405189058262892568) (lf 1405189058262892568)) (node (lf 1126020867820241050) (lf 1144027563506171982) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 2072817) (lf 990874390789013516) (lf 2072817) (lf 2072817))))) (node (node (node (node (lf 548871) (lf 3244301) (lf 6936768482219049484300) (lf 548871)) (node (lf 4228112399) (lf 918833288956182580) (lf 8560118003799113007142) (lf 4228112399)) (node (lf 94905178115550791936065562) (lf 8855274911780210950174) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 729169) (lf 119853479051348) (lf 729169) (lf 729169))) (node (node (lf 1138699) (lf 3277113) (lf 6936768483318561112078) (lf 1138699)) (node (lf 2751782949) (lf 138547391594580) (lf 2751782949) (lf 2751782949)) (node (lf 46734412161093) (lf 918828887621337132) (lf 46734412161093) (lf 46734412161093)) (node (lf 893003) (lf 124809334849548) (lf 893003) (lf 893003))) (node (node (lf 11879456911) (lf 3342697) (lf 936830091722735636) (lf 11879456911)) (node (lf 8707655931444491223180) (lf 810742494416699420) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12249124497688531386380) (lf 9298140893534214635566) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 13577312605488510992464) (lf 138003474497562) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10805780631) (lf 139646432673797) (lf 6493992592248802672672) (lf 10805780631)) (node (lf 1532083) (lf 136347495596060) (lf 1532083) (lf 1532083)) (node (lf 5704933395) (lf 1144016568389894202) (lf 5704933395) (lf 5704933395)) (node (lf 13872496543863466033208) (lf 114355853721662) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 1597579) (lf 3227927) (lf 1044912086343729164) (lf 1597579)) (node (lf 2214830105) (lf 918836587491065914) (lf 8560262124484747264048) (lf 2214830105)) (node (lf 33538661785629) (lf 8855364983772758523934) (lf 33538661785629) (lf 33538661785629)) (node (lf 107598678076773038304280644) (lf 1135039055815114836) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 1155085) (lf 3359043) (lf 5903633724897170210836) (lf 1155085)) (node (lf 15637749925) (lf 131948912345095) (lf 15637749925) (lf 15637749925)) (node (lf 127007486189767) (lf 1035922479141126188) (lf 127007486189767) (lf 127007486189767)) (node (lf 1859787) (lf 1022431474152505358) (lf 1859787) (lf 1859787))) (node (node (lf 10403094675) (lf 3375481) (lf 8559982887014198624278) (lf 10403094675)) (node (lf 91277957943850287122137102) (lf 95664222879772) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8707800064226900869260) (lf 7600896326860307644468) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8892402629997261095088) (lf 1044959918857977888) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 50031738707979) (lf 1035914784640122910) (lf 990893083829141536) (lf 50031738707979)) (node (lf 93091568025196665124454420) (lf 1135033558256893980) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 12544308436063486509076) (lf 9372026955618059157562) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 1007675) (lf 1044959922079203408) (lf 1007675) (lf 1007675)))) (node (node (node (lf 319495) (lf 3195173) (lf 7674512145478718750734) (lf 319495)) (node (lf 8338730055520019054755) (lf 927853682350473292) (lf 7674737350748855124028) (lf 8338730055520019054755)) (node (lf 1135011022429913260) (lf 9371927861033094037534) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1071984270166999206) (lf 9372081016405773746266) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 43433863553039) (lf 3457359) (lf 7674566191972782178324) (lf 43433863553039)) (node (lf 12550791339) (lf 1144040758250029158) (lf 12550791339) (lf 12550791339)) (node (lf 7047159881) (lf 9297969756748374245422) (lf 7047159881) (lf 7047159881)) (node (lf 7315497005) (lf 124809334915092) (lf 7315497005) (lf 7315497005))) (node (node (lf 83418980732527781374738436) (lf 3383707) (lf 828744798969462806) (lf 83418980732527781374738436)) (node (lf 62125695688721) (lf 1144013269854748700) (lf 62125695688721) (lf 62125695688721)) (node (lf 114912858267791) (lf 1116991671688134708) (lf 114912858267791) (lf 114912858267791)) (node (lf 2056419) (lf 1022425978204897318) (lf 2056419) (lf 2056419))) (node (node (lf 33537319477275) (lf 918828890909671468) (lf 8560172043696106668064) (lf 33537319477275)) (node (lf 12416606375) (lf 9150359766565317345310) (lf 12416606375) (lf 12416606375)) (node (lf 12691900403601361141784) (lf 9371981929517390020684) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 16980353213) (lf 5903624713299868942348) (lf 16980353213) (lf 16980353213)))) (node (node (node (lf 79791760605869320014184452) (lf 3359023) (lf 6125039686479826386958) (lf 79791760605869320014184452)) (node (lf 810742502202318980) (lf 1080977167783411719) (lf 8560262142076933308496) (lf 810742502202318980)) (node (lf 1515681) (lf 6641611587432091074604) (lf 1515681) (lf 1515681)) (node (lf 66527500738601) (lf 9372081032898448162936) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 7600842263877932630150) (lf 3473761) (lf 792714902438805524) (lf 7600842263877932630150)) (node (lf 90673421238059478307602444) (lf 1144052852743716988) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 13893214411) (lf 927837187461464110) (lf 13893214411) (lf 13893214411)) (node (lf 8523735119) (lf 138003474464790) (lf 8523735119) (lf 8523735119))) (node (node (lf 10671546515) (lf 98959536390151) (lf 8560009910810986151962) (lf 10671546515)) (node (lf 11879686289) (lf 1080976068271767580) (lf 11879686289) (lf 11879686289)) (node (lf 7583965201) (lf 9372080995515052818484) (lf 7583965201) (lf 7583965201)) (node (lf 7852564533) (lf 124806918291512) (lf 7852564533) (lf 7852564533))) (node (node (lf 2214846491) (lf 837765197128482862) (lf 846766894060372004) (lf 2214846491)) (node (lf 1515701) (lf 7527082316872943042590) (lf 1515701) (lf 1515701)) (node (lf 139103053766861) (lf 9371927887421373104206) (lf 139103053766861) (lf 139103053766861)) (node (lf 3195139) (lf 7969687071156861091852) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 548883) (lf 3162383) (lf 990888684440387596) (lf 548883)) (node (lf 87421577519247) (lf 981883683739484212) (lf 990893084902883376) (lf 87421577519247)) (node (lf 1126003273486450858) (lf 7600977379558972555294) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 193519952724000) (lf 1135026961187029076) (lf 193519952724000) (lf 193519952724000))) (node (node (lf 5033271307) (lf 3440955) (lf 7674674275065304383502) (lf 5033271307)) (node (lf 3288670245) (lf 119855693725786) (lf 3288670245) (lf 3288670245)) (node (lf 97926090784102505085681668) (lf 9371864818334892130348) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 811051) (lf 1022399588314824718) (lf 811051) (lf 811051))) (node (node (lf 14026940557) (lf 3539307) (lf 7674728321559367811092) (lf 14026940557)) (node (lf 1433647) (lf 981879282806915100) (lf 1433647) (lf 1433647)) (node (lf 114912724082829) (lf 1116988373153382446) (lf 114912724082829) (lf 114912724082829)) (node (lf 13577312604388730732592) (lf 1022413883174158368) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 12416393365) (lf 774706006252159006) (lf 990882088712699936) (lf 12416393365)) (node (lf 12550824083) (lf 1035947767908483100) (lf 12550824083) (lf 12550824083)) (node (lf 1728707) (lf 9298140900131284402234) (lf 1728707) (lf 1728707)) (node (lf 16712114409) (lf 16846127166) (lf 16712114409) (lf 16712114409)))) (node (node (node (lf 7158066364012550996100) (lf 3375389) (lf 990906276626694156) (lf 7158066364012550996100)) (node (lf 10805829777) (lf 981886982274367546) (lf 7969840217733447778360) (lf 10805829777)) (node (lf 11658617006051033448476) (lf 981871586225848350) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 65428391796839) (lf 1144052852273938516) (lf 65428391796839) (lf 65428391796839))) (node (node (lf 81000833945388945089052676) (lf 3342661) (lf 990874391325884436) (lf 81000833945388945089052676)) (node (lf 8560118009301034123428) (lf 139646903238756) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 15503843527) (lf 1144008871808630828) (lf 15503843527) (lf 15503843527)) (node (lf 1663147) (lf 1022401787740766228) (lf 1663147) (lf 1663147))) (node (node (lf 12013723795) (lf 3473785) (lf 6789122477532624715798) (lf 12013723795)) (node (lf 131403519221903) (lf 1135002771930857500) (lf 131403519221903) (lf 131403519221903)) (node (lf 1695823) (lf 9371783757939645825076) (lf 1695823) (lf 1695823)) (node (lf 958515) (lf 1022418281489170468) (lf 958515) (lf 958515))) (node (node (lf 120407194820747) (lf 1116979577932939294) (lf 7969840204539308245024) (lf 120407194820747)) (node (lf 103916265447573) (lf 1144046255204073500) (lf 103916265447573) (lf 103916265447573)) (node (lf 14161600663) (lf 927853679062138956) (lf 14161600663) (lf 14161600663)) (node (lf 2056379) (lf 138004280344680) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1368199) (lf 3162407) (lf 5903633721598635327502) (lf 1368199)) (node (lf 55528894308389) (lf 1117004866700378188) (lf 990910677894496316) (lf 55528894308389)) (node (lf 69823216607263) (lf 1134993975838277662) (lf 69823216607263) (lf 69823216607263)) (node (lf 66527500755045) (lf 1117024657037197412) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 81605370723237347941498886) (lf 3473749) (lf 6493992585651732906004) (lf 81605370723237347941498886)) (node (lf 6862972516324592599178) (lf 1135039056419192944) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 15638012103) (lf 8043618181331607306286) (lf 15638012103) (lf 15638012103)) (node (lf 16980484301) (lf 1022405086409916438) (lf 16980484301) (lf 16980484301))) (node (node (lf 83572884127876) (lf 3506559) (lf 7674692293861860409366) (lf 83572884127876)) (node (lf 91882494582086001678942224) (lf 981886979388424220) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1071971074416656582) (lf 9371927873127721943092) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 1859763) (lf 1022418282294476848) (lf 1859763) (lf 1859763))) (node (node (lf 18143888187405) (lf 94566926286892) (lf 990906277968871456) (lf 18143888187405)) (node (lf 12349489318) (lf 6862972508620426952734) (lf 12349489318) (lf 12349489318)) (node (lf 1794139) (lf 9372062994310682837068) (lf 1794139) (lf 1794139)) (node (lf 8523735103) (lf 666609714825691148) (lf 8523735103) (lf 8523735103)))) (node (node (node (lf 1646727) (lf 3244337) (lf 720654009865863182) (lf 1646727)) (node (lf 10847144904496058220550) (lf 1144027563976278094) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 4765294659) (lf 9371729710346070769708) (lf 4765294659) (lf 4765294659)) (node (lf 132506789404873) (lf 1022401787203895308) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1140973581) (lf 3375461) (lf 828743699457835028) (lf 1140973581)) (node (lf 95119232770189) (lf 810734797835190300) (lf 95119232770189) (lf 95119232770189)) (node (lf 13893198019) (lf 9298086850338686091310) (lf 13893198019) (lf 13893198019)) (node (lf 17114734831) (lf 1022407285701640218) (lf 17114734831) (lf 17114734831))) (node (node (lf 1253401) (lf 102263641554972) (lf 990893083426488346) (lf 1253401)) (node (lf 16174686353) (lf 113255335444508) (lf 16174686353) (lf 16174686353)) (node (lf 132505178595473) (lf 927843783457488954) (lf 132505178595473) (lf 132505178595473)) (node (lf 16980549813) (lf 124809335210040) (lf 16980549813) (lf 16980549813))) (node (node (lf 34636831121423) (lf 981880385204600878) (lf 936838887815757860) (lf 34636831121423)) (node (lf 2039993) (lf 810734801056595998) (lf 2039993) (lf 2039993)) (node (lf 138553297944780) (lf 1135020364117344334) (lf 138553297944780) (lf 138553297944780)) (node (lf 3326211) (lf 6936696424625011425292) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1204357) (lf 3293455) (lf 990893082486964236) (lf 1204357)) (node (lf 87971601793166) (lf 1080962875541815348) (lf 7674692308155511570480) (lf 87971601793166)) (node (lf 1126002723126591642) (lf 8486421095098641645598) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 811075) (lf 136347495727188) (lf 811075) (lf 811075))) (node (node (lf 11476770955) (lf 3195197) (lf 120955809021966) (lf 11476770955)) (node (lf 7046832169) (lf 1135026961187028997) (lf 7046832169) (lf 7046832169)) (node (lf 112163408068740) (lf 9298086849239174463532) (lf 112163408068740) (lf 112163408068740)) (node (lf 1941731) (lf 1022408384407977998) (lf 1941731) (lf 1941731))) (node (node (lf 7674638256168252850316) (lf 3441009) (lf 990906277163565076) (lf 7674638256168252850316)) (node (lf 34637904994343) (lf 1135001672419213340) (lf 34637904994343) (lf 34637904994343)) (node (lf 130306960662733) (lf 9371981913024715604014) (lf 130306960662733) (lf 130306960662733)) (node (lf 16175194289) (lf 124805307678752) (lf 16175194289) (lf 16175194289))) (node (node (lf 14564139161) (lf 918821194328277022) (lf 792721499508572192) (lf 14564139161)) (node (lf 29140480991253) (lf 1144034160575987740) (lf 29140480991253) (lf 29140480991253)) (node (lf 48933972369477) (lf 1116994970223149114) (lf 48933972369477) (lf 48933972369477)) (node (lf 16712016089) (lf 1022435875822960708) (lf 16712016089) (lf 16712016089)))) (node (node (node (lf 303109) (lf 3490077) (lf 5903624714399380570126) (lf 303109)) (node (lf 2886000675) (lf 1035930177937129530) (lf 7969930289725995352120) (lf 2886000675)) (node (lf 16980091067) (lf 1116979577060229150) (lf 16980091067) (lf 16980091067)) (node (lf 108203214782563847118798886) (lf 1144034160576069722) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 112711552835723) (lf 3260743) (lf 7674539170375017906196) (lf 112711552835723)) (node (lf 3959808043) (lf 1080990363466727526) (lf 3959808043) (lf 3959808043)) (node (lf 5436416071) (lf 9150666019036560490540) (lf 5436416071) (lf 5436416071)) (node (lf 8389533805) (lf 1022413882368851988) (lf 8389533805) (lf 8389533805))) (node (node (lf 7748434236364146507923) (lf 3375485) (lf 7969714098252183502870) (lf 7748434236364146507923)) (node (lf 1071953480082866342) (lf 927840484519739420) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 7449747535) (lf 8486430114392524308532) (lf 7449747535) (lf 7449747535)) (node (lf 811091) (lf 1022425978070679588) (lf 811091) (lf 811091))) (node (node (lf 837756402512576650) (lf 1144001175697211422) (lf 891800691847708704) (lf 837756402512576650)) (node (lf 103915996881045) (lf 6420241643651337650206) (lf 103915996881045) (lf 103915996881045)) (node (lf 14497136790) (lf 1035940071327039564) (lf 14497136790) (lf 14497136790)) (node (lf 1711436586065756220) (lf 6493893502061884063756) (lf 1711436586065756220) (lf 1711436586065756220)))) (node (node (node (lf 204807) (lf 3309863) (lf 7305586271203111387150) (lf 204807)) (node (lf 88255274414891845003001860) (lf 1144026464464650316) (lf 120960775290942) (lf 88255274414891845003001860)) (node (lf 12685090993) (lf 9298194927933650157598) (lf 12685090993) (lf 12685090993)) (node (lf 62129454243913) (lf 1144052852273938532) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 113810124972175) (lf 3440987) (lf 7231862348601457147924) (lf 113810124972175)) (node (lf 26941055082509) (lf 1144046255204073479) (lf 26941055082509) (lf 26941055082509)) (node (lf 14564335817) (lf 9150422825756193669166) (lf 14564335817) (lf 14564335817)) (node (lf 1957999) (lf 1022418280549646358) (lf 1957999) (lf 1957999))) (node (node (lf 10256524826167014998022) (lf 131950321729543) (lf 120956345892886) (lf 10256524826167014998022)) (node (lf 97318524526761) (lf 1116994970222805020) (lf 97318524526761) (lf 97318524526761)) (node (lf 1071971074416623758) (lf 1144013269855141940) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 8389599349) (lf 936845486160740400) (lf 8389599349) (lf 8389599349))) (node (node (lf 10478020867438799962132) (lf 1116987274514333740) (lf 6936768495413189017636) (lf 10478020867438799962132)) (node (lf 11946737814) (lf 8043564129339985739806) (lf 11946737814) (lf 11946737814)) (node (lf 12765696388194831515674) (lf 1035941170838667342) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 2089209) (lf 8559955859918876213260) (lf 2089209) (lf 2089209)))) (node (node (node (lf 1646725) (lf 3375413) (lf 990879888481452046) (lf 1646725)) (node (lf 11745435815) (lf 119852807913479) (lf 11745435815) (lf 11745435815)) (node (lf 14161584323) (lf 9297969755648862617644) (lf 14161584323) (lf 14161584323)) (node (lf 136905372803241) (lf 1022413881831981068) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 2214731789) (lf 3506533) (lf 8560117993903508357140) (lf 2214731789)) (node (lf 130304007577765) (lf 86867055984668) (lf 130304007577765) (lf 130304007577765)) (node (lf 14698504331) (lf 1035923578652622894) (lf 14698504331) (lf 14698504331)) (node (lf 16040911055) (lf 1022420479841370138) (lf 16040911055) (lf 16040911055))) (node (node (lf 5972893719) (lf 8926167068) (lf 990895282449776666) (lf 5972893719)) (node (lf 3557187619) (lf 1080977167783411740) (lf 3557187619) (lf 3557187619)) (node (lf 941365585509941392) (lf 9150512904345811009594) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 8523800679) (lf 936852083230507068) (lf 8523800679) (lf 8523800679))) (node (node (lf 34636696870935) (lf 1116988374025961518) (lf 8560172045895129923620) (lf 34636696870935)) (node (lf 16711622809) (lf 9297969747952281223198) (lf 16711622809) (lf 16711622809)) (node (lf 745503) (lf 9298194954321929224270) (lf 745503) (lf 745503)) (node (lf 3383707) (lf 990879888347234316) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 90119) (lf 3293449) (lf 7674584201973245181964) (lf 90119)) (node (lf 34636696838159) (lf 837768490630152197) (lf 6936768496512700645414) (lf 34636696838159)) (node (lf 94905178124558541550665770) (lf 8043618172535514284062) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6107553823) (lf 9298276019115222040654) (lf 6107553823) (lf 6107553823))) (node (node (lf 1646745) (lf 3178809) (lf 7305658328797149446158) (lf 1646745)) (node (lf 15503581351) (lf 136348368306260) (lf 15503581351) (lf 15503581351)) (node (lf 46734143692867) (lf 9150422824656682041388) (lf 46734143692867) (lf 46734143692867)) (node (lf 9150666052579047833768) (lf 1022425976460066828) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 5436219409) (lf 3457383) (lf 8560136008302017871892) (lf 5436219409)) (node (lf 130304812884109) (lf 1116979577059786780) (lf 130304812884109) (lf 130304812884109)) (node (lf 44535388872717) (lf 981880382990008366) (lf 44535388872717) (lf 44535388872717)) (node (lf 9372026984762097385646) (lf 1022431474957811738) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 5972959257) (lf 136348368306204) (lf 990910675612794906) (lf 5972959257)) (node (lf 12550840499) (lf 6711574556) (lf 12550840499) (lf 12550840499)) (node (lf 1728595) (lf 1035930175722389562) (lf 1728595) (lf 1728595)) (node (lf 66527500640313) (lf 138003474776124) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 1335431) (lf 3293461) (lf 8560136003903971360780) (lf 1335431)) (node (lf 18144022470673) (lf 1144013269854748679) (lf 990906279042613296) (lf 18144022470673)) (node (lf 33539064438813) (lf 8043708244528061857822) (lf 33539064438813) (lf 33539064438813)) (node (lf 59930430971973) (lf 1135033558256894036) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 11476885643) (lf 3277119) (lf 7969930266636251168782) (lf 11476885643)) (node (lf 15637749927) (lf 126452897726564) (lf 15637749927) (lf 15637749927)) (node (lf 12027736546106405347334) (lf 981879283478380588) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 2056431) (lf 1022424877082640398) (lf 2056431) (lf 2056431))) (node (node (lf 1812127763) (lf 3391859) (lf 6936669408524805292054) (lf 1812127763)) (node (lf 91276186993368266130636814) (lf 927837185984806940) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 130306960629901) (lf 9372062977818008420398) (lf 130306960629901) (lf 130306960629901)) (node (lf 16175145137) (lf 1022435873407041568) (lf 16175145137) (lf 16175145137))) (node (node (lf 50031738724379) (lf 86870344761374) (lf 828750296527601696) (lf 50031738724379)) (node (lf 64324987297813) (lf 139646433263644) (lf 64324987297813) (lf 64324987297813)) (node (lf 12544182333624451366932) (lf 9371981919621785370682) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 1024123) (lf 1022435876628267088) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1613957) (lf 3277089) (lf 6936642382528994508814) (lf 1613957)) (node (lf 11476983971) (lf 1135009369000722437) (lf 120958896029756) (lf 11476983971)) (node (lf 16980091061) (lf 8855419026968287068190) (lf 16980091061) (lf 16980091061)) (node (lf 128108608413863) (lf 9298239996915272777818) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 918828891447050372) (lf 3440973) (lf 6789122476433113088020) (lf 918828891447050372)) (node (lf 12550774955) (lf 1144040757645852677) (lf 12550774955) (lf 12550774955)) (node (lf 7047028805) (lf 6862999539014284247086) (lf 7047028805) (lf 7047028805)) (node (lf 7315693613) (lf 936830092997951508) (lf 7315693613) (lf 7315693613))) (node (node (lf 46732801155093) (lf 3506557) (lf 6936723451720333836310) (lf 46732801155093)) (node (lf 1450033) (lf 1080962874132037660) (lf 1450033) (lf 1450033)) (node (lf 114912858300615) (lf 981883680853753908) (lf 114912858300615) (lf 114912858300615)) (node (lf 2007267) (lf 124809335046180) (lf 2007267) (lf 2007267))) (node (node (lf 8043618172539877081226) (lf 810742494416699399) (lf 7305793446681575456800) (lf 8043618172539877081226)) (node (lf 9002839869819446395028) (lf 774706004037566494) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 66526426865689) (lf 9371927886321861476428) (lf 66526426865689) (lf 66526426865689)) (node (lf 16980549821) (lf 7969633027961332547596) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 598033) (lf 3457325) (lf 693632412101591054) (lf 598033)) (node (lf 774711505958748292) (lf 113258623959118) (lf 1044956072983199812) (lf 774711505958748292)) (node (lf 1548449) (lf 9298275992726942973982) (lf 1548449) (lf 1548449)) (node (lf 62129454227529) (lf 9298276037806919712880) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 113811198828687) (lf 3375457) (lf 747678906165018644) (lf 113811198828687)) (node (lf 90673421184014633310388236) (lf 1144050653250650119) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 6107537483) (lf 918829988206706734) (lf 6107537483) (lf 6107537483)) (node (lf 8523735143) (lf 1022431474689376278) (lf 8523735143) (lf 8523735143))) (node (node (lf 10671562903) (lf 95666571690012) (lf 7674566195271317061658) (lf 10671562903)) (node (lf 16174686383) (lf 981896874993221660) (lf 16174686383) (lf 16174686383)) (node (lf 7583965263) (lf 9298239976024551850036) (lf 7583965263) (lf 7583965263)) (node (lf 8389566549) (lf 138003474677808) (lf 8389566549) (lf 8389566549))) (node (node (lf 18144022454295) (lf 1144008871808172039) (lf 7674674287159932289060) (lf 18144022454295)) (node (lf 11511308765289616048152) (lf 9297942726354516951070) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1126020867820175514) (lf 8486484171881704013902) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 2040049) (lf 5903651734897633214476) (lf 2040049) (lf 2040049))))) (node (node (node (node (lf 155659) (lf 3260685) (lf 792710504392294412) (lf 155659)) (node (lf 88521357615255) (lf 927840488210939956) (lf 846767993571999782) (lf 88521357615255)) (node (lf 94905178124557991190806554) (lf 9150422816960100646942) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 729121) (lf 1035947767908483156) (lf 729121) (lf 729121))) (node (node (lf 1006739467) (lf 3309881) (lf 792711603903922190) (lf 1006739467)) (node (lf 3288670247) (lf 139646433132549) (lf 3288670247) (lf 3288670247)) (node (lf 55530505183301) (lf 8043699245025388494892) (lf 55530505183301) (lf 55530505183301)) (node (lf 892971) (lf 138003474382860) (lf 892971) (lf 892971))) (node (node (lf 14026940559) (lf 3359083) (lf 972858889278570516) (lf 14026940559)) (node (lf 8707709976289488486540) (lf 837764092583575580) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12249124496039062568972) (lf 9371927869829187059758) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 13577312605488510992432) (lf 1044959918455324698) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 12416393367) (lf 139646903238684) (lf 6789140497428692369440) (lf 12416393367)) (node (lf 1466531) (lf 138546787287068) (lf 1466531) (lf 1466531)) (node (lf 6107586627) (lf 981886980059775034) (lf 6107586627) (lf 6107586627)) (node (lf 113643491687329514818043960) (lf 124808529051710) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 1335443) (lf 3277079) (lf 990899679556829196) (lf 1335443)) (node (lf 2214830097) (lf 927843786745823290) (lf 1044956071641022512) (lf 2214830097)) (node (lf 68723570810925) (lf 9150512888952648220702) (lf 68723570810925) (lf 68723570810925)) (node (lf 107598678076773038304280612) (lf 1144046255204073556) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 42333143965709) (lf 3195205) (lf 6789077440436839301140) (lf 42333143965709)) (node (lf 12416589993) (lf 136348368306276) (lf 12416589993) (lf 12416589993)) (node (lf 13893165251) (lf 1080958476085919788) (lf 13893165251) (lf 13893165251)) (node (lf 1859755) (lf 1022435872199081998) (lf 1859755) (lf 1859755))) (node (node (lf 12013707411) (lf 3408249) (lf 6051252714582900473878) (lf 12013707411)) (node (lf 91277957943849737030778894) (lf 1035923578652311580) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8707854109071898132620) (lf 837768492375031860) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 974965) (lf 1130531060557086752) (lf 974965) (lf 974965))) (node (node (lf 102815008776339) (lf 1035914782559158279) (lf 8560118000500578123808) (lf 102815008776339)) (node (lf 93091568025198314593222676) (lf 1144040757645852700) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14564352199) (lf 9298276008120105762874) (lf 14564352199) (lf 14564352199)) (node (lf 2072827) (lf 124809335472216) (lf 2072827) (lf 2072827)))) (node (node (node (lf 581639) (lf 3227941) (lf 7969660050658608447502) (lf 581639)) (node (lf 1351717) (lf 112159112200268) (lf 7969930291925018607676) (lf 1351717)) (node (lf 34638576082975) (lf 1035914782559731742) (lf 34638576082975) (lf 34638576082975)) (node (lf 1071983720075411622) (lf 1080990361923141732) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 43433863667727) (lf 3244369) (lf 7969714097152671875092) (lf 43433863667727)) (node (lf 11745452171) (lf 1117024657909678192) (lf 11745452171) (lf 11745452171)) (node (lf 13490512069) (lf 9371756733043346669614) (lf 13490512069) (lf 13490512069)) (node (lf 16980517101) (lf 138003474448404) (lf 16980517101) (lf 16980517101))) (node (node (lf 83418980840616371656237060) (lf 3408255) (lf 846759197478977558) (lf 83418980840616371656237060)) (node (lf 62125695672361) (lf 918836583665713180) (lf 62125695672361) (lf 62125695672361)) (node (lf 131405666967695) (lf 1144013269855010868) (lf 131405666967695) (lf 131405666967695)) (node (lf 2056403) (lf 1022431475763118118) (lf 2056403) (lf 2056403))) (node (node (lf 15944730714125) (lf 927836090164428844) (lf 7674737335355692335136) (lf 15944730714125)) (node (lf 12416606359) (lf 9297933719155262193694) (lf 12416606359) (lf 12416606359)) (node (lf 16711885001) (lf 9298239989218691383372) (lf 16711885001) (lf 16711885001)) (node (lf 9335178535360133824700) (lf 6051198665889813790732) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1187975) (lf 3457327) (lf 6493974567954688507918) (lf 1187975)) (node (lf 1368103) (lf 1117005966212005966) (lf 1044956073788506192) (lf 1368103)) (node (lf 1450145) (lf 783720899873718316) (lf 1450145) (lf 1450145)) (node (lf 108807751488355205487591464) (lf 1022395190134030348) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 7600842271574581174406) (lf 3490145) (lf 7674638249566820237332) (lf 7600842271574581174406)) (node (lf 97318390292645) (lf 1144052852877934716) (lf 97318390292645) (lf 97318390292645)) (node (lf 13758980291) (lf 8486430111093989425198) (lf 13758980291) (lf 13758980291)) (node (lf 8523735087) (lf 1044959918186889238) (lf 8523735087) (lf 8523735087))) (node (node (lf 10671546515) (lf 98965106622492) (lf 990882088310046746) (lf 10671546515)) (node (lf 16174686381) (lf 1117004865827602460) (lf 16174686381) (lf 16174686381)) (node (lf 101553901283135817486237712) (lf 918836584202731578) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 7852433461) (lf 1022424879901212728) (lf 7852433461) (lf 7852433461))) (node (node (lf 18144022421519) (lf 918829990421299246) (lf 7674692301558441803812) (lf 18144022421519)) (node (lf 16711622837) (lf 7600869293167915466782) (lf 16711622837) (lf 16711622837)) (node (lf 14832845004) (lf 1035941170838798414) (lf 14832845004) (lf 14832845004)) (node (lf 3227907) (lf 990876589812301836) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 548899) (lf 3211535) (lf 8560081960708442816524) (lf 548899)) (node (lf 720663361889681550) (lf 98964972798004) (lf 8560118009296671146032) (lf 720663361889681550)) (node (lf 1126003273486450842) (lf 918821191039942686) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1859683) (lf 1144034160575987796) (lf 1859683) (lf 1859683))) (node (node (lf 1812062219) (lf 3473723) (lf 846754799432466446) (lf 1812062219)) (node (lf 3825541157) (lf 1035947767908483077) (lf 3825541157) (lf 3825541157)) (node (lf 97926681079912863791333380) (lf 927836086876094508) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 614443) (lf 1022401787338113038) (lf 614443) (lf 614443))) (node (node (lf 11879587985) (lf 3285391) (lf 990899680093700116) (lf 11879587985)) (node (lf 26941189349415) (lf 94564711235612) (lf 26941189349415) (lf 26941189349415)) (node (lf 121509793849485) (lf 1144009971320258606) (lf 121509793849485) (lf 121509793849485)) (node (lf 16175194345) (lf 1022418281220735008) (lf 16175194345) (lf 16175194345))) (node (node (lf 14563877013) (lf 783713205506916382) (lf 6494001599448057430048) (lf 14563877013)) (node (lf 1482805) (lf 1080983764853276700) (lf 1482805) (lf 1482805)) (node (lf 1728659) (lf 9371927876426256826426) (lf 1728659) (lf 1728659)) (node (lf 16712114393) (lf 127558583386174) (lf 16712114393) (lf 16712114393)))) (node (node (node (lf 1089541) (lf 3391773) (lf 990910674673270796) (lf 1089541)) (node (lf 88521290481808) (lf 102261292744709) (lf 990895284463042616) (lf 88521290481808)) (node (lf 11658900734476825231388) (lf 86868130168862) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 65427989127207) (lf 1035947767908565082) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 81000834017446539126980612) (lf 3162439) (lf 5903651739295679725588) (lf 81000834017446539126980612)) (node (lf 1400875) (lf 139646433263623) (lf 1400875) (lf 1400875)) (node (lf 8486430125394151096454) (lf 8855473077860397006892) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9224444023323630321834) (lf 1022405086275698708) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 14161207443) (lf 3506553) (lf 6936696430122569564182) (lf 14161207443)) (node (lf 96218744414351) (lf 1144009971319816220) (lf 96218744414351) (lf 96218744414351)) (node (lf 5436465227) (lf 918833285667848244) (lf 5436465227) (lf 5436465227)) (node (lf 974947) (lf 1022420480512458788) (lf 974947) (lf 974947))) (node (node (lf 120409073901723) (lf 1134993975837704197) (lf 990895282852429856) (lf 120409073901723)) (node (lf 134702859493557) (lf 1135043453861691420) (lf 134702859493557) (lf 134702859493557)) (node (lf 14497235142) (lf 927853680135880780) (lf 14497235142) (lf 14497235142)) (node (lf 2072701) (lf 5460875833932270125068) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1630343) (lf 3211559) (lf 6789077437138304417806) (lf 1630343)) (node (lf 55528894341157) (lf 1135019264605519877) (lf 1044956072446328892) (lf 55528894341157)) (node (lf 1432179320012783646) (lf 1144001175227236382) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 57731273498697) (lf 1144046255204073572) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 81605370723245044590043142) (lf 3490133) (lf 6789140490831622602772) (lf 81605370723245044590043142)) (node (lf 1417261) (lf 1135039056553410672) (lf 1417261) (lf 1417261)) (node (lf 14027399365) (lf 837765194913890350) (lf 14027399365) (lf 14027399365)) (node (lf 16980484269) (lf 1130491477466808342) (lf 16980484269) (lf 16980484269))) (node (node (lf 810731505810817156) (lf 3539327) (lf 7969840199041750106134) (lf 810731505810817156)) (node (lf 11216124826914795126800) (lf 102261292744732) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 936862535504150670) (lf 1035926877187637300) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 1728691) (lf 846773493613166640) (lf 1728691) (lf 1728691))) (node (node (lf 33537319477269) (lf 94567060504620) (lf 990910676015448096) (lf 33537319477269)) (node (lf 12349489302) (lf 7527055295275178770462) (lf 12349489302) (lf 12349489302)) (node (lf 6107586635) (lf 9372081008709192351820) (lf 6107586635) (lf 6107586635)) (node (lf 14093884496544902529086) (lf 7231790286609372577804) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1187973) (lf 3260721) (lf 7305631307199385174030) (lf 1187973)) (node (lf 10847144907794660253702) (lf 1144027563506122759) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 5570601027) (lf 6862999537914772619308) (lf 5570601027) (lf 5570601027)) (node (lf 132506789404841) (lf 1022405085738827788) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 2214731791) (lf 3391845) (lf 7674674278363839266836) (lf 2214731791)) (node (lf 103915460059277) (lf 837756396002066460) (lf 103915460059277) (lf 103915460059277)) (node (lf 14698537163) (lf 9371873826633658515502) (lf 14698537163) (lf 14698537163)) (node (lf 16175194319) (lf 1022408385213284378) (lf 16175194319) (lf 16175194319))) (node (node (lf 1677910037) (lf 112155286536197) (lf 846761396502233114) (lf 1677910037)) (node (lf 8855234388183685070992) (lf 981897974504865820) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 132505178579145) (lf 927843784531230778) (lf 132505178579145) (lf 132505178579145)) (node (lf 138555110105268) (lf 138003474743352) (lf 138555110105268) (lf 138555110105268))) (node (node (lf 2214846479) (lf 95666437914670) (lf 120957285416996) (lf 2214846479)) (node (lf 16711622825) (lf 8486313008707584557086) (lf 16711622825) (lf 16711622825)) (node (lf 16913244364) (lf 1144027563506303054) (lf 16913244364) (lf 16913244364)) (node (lf 3416479) (lf 720652910354235404) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1335429) (lf 3178773) (lf 846753699920838668) (lf 1335429)) (node (lf 87971601760398) (lf 1116991672560844852) (lf 990895283926171696) (lf 87971601760398)) (node (lf 1548349) (lf 8855355976573503766558) (lf 1548349) (lf 1548349)) (node (lf 811043) (lf 138546787418196) (lf 811043) (lf 811043))) (node (node (lf 13624254603) (lf 3244349) (lf 7305793436785970806798) (lf 13624254603)) (node (lf 7046897705) (lf 1135026961791287386) (lf 7046897705) (lf 7046897705)) (node (lf 1630279) (lf 9371873825534146887724) (lf 1630279) (lf 1630279)) (node (lf 2056429) (lf 1022413881966198798) (lf 2056429) (lf 2056429))) (node (node (lf 1204243) (lf 3457393) (lf 990910675210141716) (lf 1204243)) (node (lf 26941189316623) (lf 1144008871808172060) (lf 26941189316623) (lf 26941189316623)) (node (lf 121510062301325) (lf 9150666020136072118318) (lf 121510062301325) (lf 121510062301325)) (node (lf 132507057856721) (lf 137999447212064) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 7969822190145161576596) (lf 927828389891653637) (lf 7674638256163890004000) (lf 7969822190145161576596)) (node (lf 33538930286629) (lf 126450683117596) (lf 33538930286629) (lf 33538930286629)) (node (lf 48933972369429) (lf 1144016568390025274) (lf 48933972369429) (lf 48933972369429)) (node (lf 16712016057) (lf 124809335308356) (lf 16712016057) (lf 16712016057)))) (node (node (node (lf 565253) (lf 3522845) (lf 6051198666989325418510) (lf 565253)) (node (lf 87650737709102135901454371) (lf 1080966172666970117) (lf 990906279579484216) (lf 87650737709102135901454371)) (node (lf 103916399665325) (lf 1134993975838146590) (lf 103916399665325) (lf 103916399665325)) (node (lf 108202919607636519910162470) (lf 8855473103149164445786) (lf 108202919607636519910162470) (lf 108202919607636519910162470))) (node (node (lf 112711552868493) (lf 3293511) (lf 990876590349172756) (lf 112711552868493)) (node (lf 3959775267) (lf 1117019159478976517) (lf 3959775267) (lf 3959775267)) (node (lf 5973286983) (lf 9372026947921477763116) (lf 5973286983) (lf 5973286983)) (node (lf 7584194637) (lf 1022418280415428628) (lf 7584194637) (lf 7584194637))) (node (node (lf 1220629) (lf 3391869) (lf 990879889018322966) (lf 1220629)) (node (lf 8781442908838841073806) (lf 98961684070428) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 5436465167) (lf 8855364995867386429492) (lf 5436465167) (lf 5436465167)) (node (lf 811059) (lf 936838889090973732) (lf 811059) (lf 811059))) (node (node (lf 981871590588432522) (lf 1144001175226662919) (lf 936836688792502304) (lf 981871590588432522)) (node (lf 134702859460773) (lf 6641602572536254922782) (lf 134702859460773) (lf 134702859460773)) (node (lf 14094483606) (lf 1080976068271833164) (lf 14094483606) (lf 14094483606)) (node (lf 1711436586065690684) (lf 6789041407241773760524) (lf 1711436586065690684) (lf 1711436586065690684)))) (node (node (node (lf 598023) (lf 3326247) (lf 7969669057857863204878) (lf 598023)) (node (lf 88255274414894044227608580) (lf 1144026463994478599) (lf 7674737355146901635140) (lf 88255274414894044227608580)) (node (lf 12685090977) (lf 9371981904228622581790) (lf 12685090977) (lf 12685090977)) (node (lf 62129454243881) (lf 9150666050922397696102) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 113811198713999) (lf 3473755) (lf 7674584206371291693076) (lf 113811198713999)) (node (lf 33538393350157) (lf 1144046255808168048) (lf 33538393350157) (lf 33538393350157)) (node (lf 15638077641) (lf 9297996778346138517550) (lf 15638077641) (lf 15638077641)) (node (lf 7584211047) (lf 1022420479572934678) (lf 7584211047) (lf 7584211047))) (node (node (lf 10256524826167014998022) (lf 138547391594503) (lf 990906277297782806) (lf 10256524826167014998022)) (node (lf 11879702701) (lf 1135009369000722460) (lf 11879702701) (lf 11879702701)) (node (lf 1071970524325265550) (lf 8855473082258443518004) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 8121131109) (lf 1022431476434206768) (lf 8121131109) (lf 8121131109))) (node (node (lf 10478020867438799962124) (lf 1135001672419213317) (lf 792723698531827748) (lf 10478020867438799962124)) (node (lf 1515577) (lf 783713203292323870) (lf 1515577) (lf 1515577)) (node (lf 121510733439131) (lf 1080977167783460942) (lf 121510733439131) (lf 121510733439131)) (node (lf 2089201) (lf 5903633720499123699724) (lf 2089201) (lf 2089201)))) (node (node (node (lf 1253521) (lf 3391797) (lf 8560009904213916385294) (lf 1253521)) (node (lf 15503532199) (lf 8926298196) (lf 15503532199) (lf 15503532199)) (node (lf 13624729795) (lf 9371756731943835041836) (lf 13624729795) (lf 13624729795)) (node (lf 1117024664621465800) (lf 1022418279878557708) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 3288473613) (lf 3539301) (lf 846758097967349780) (lf 3288473613)) (node (lf 103915728511117) (lf 981871586225405980) (lf 103915728511117) (lf 103915728511117)) (node (lf 1679437) (lf 1080959575597416494) (lf 1679437) (lf 1679437)) (node (lf 16040911023) (lf 124804905025562) (lf 16040911023) (lf 16040911023))) (node (node (lf 2214797333) (lf 119855693643804) (lf 8560136011600552755226) (lf 2214797333)) (node (lf 3557187603) (lf 1117005965339246620) (lf 3557187603) (lf 3557187603)) (node (lf 8855378520966094717072) (lf 9298086856935755857978) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 2039929) (lf 1022431477239513148) (lf 2039929) (lf 2039929))) (node (node (lf 2080595991) (lf 1116988373152940039) (lf 7674737337554715590692) (lf 2080595991)) (node (lf 1531963) (lf 9371756724247253647390) (lf 1531963) (lf 1531963)) (node (lf 1040463) (lf 9371981930616901648462) (lf 1040463) (lf 1040463)) (node (lf 3178761) (lf 8560009903114404757516) (lf 3178761) (lf 3178761)))))) (node (node (node (node (node (lf 155655) (lf 3326217) (lf 990882087370522636) (lf 155655)) (node (lf 2080563215) (lf 837768495663366196) (lf 990888686185218086) (lf 2080563215)) (node (lf 94905178124558541550665754) (lf 837756398820868126) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8523571231) (lf 9372062995410194464846) (lf 8523571231) (lf 8523571231))) (node (node (lf 1646761) (lf 3211577) (lf 7674593210272011567118) (lf 1646761)) (node (lf 8486285992611741450374) (lf 136347495596039) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 55530505150531) (lf 9297996777246626889772) (lf 55530505150531) (lf 55530505150531)) (node (lf 1117024664621220008) (lf 1022431474018287628) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 9731956877) (lf 3178857) (lf 882786895388983316) (lf 9731956877)) (node (lf 6936768500368374268044) (lf 1134993975837704220) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12249124497688531386436) (lf 8855419035764380090414) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1974385) (lf 1022435873004388378) (lf 1974385) (lf 1974385))) (node (node (lf 5973155865) (lf 138546786828293) (lf 1044956070164627482) (lf 5973155865)) (node (lf 12148170915) (lf 126450682986524) (lf 12148170915) (lf 12148170915)) (node (lf 6107603027) (lf 1080966172667183162) (lf 6107603027) (lf 6107603027)) (node (lf 13872496543863466164312) (lf 1044959920737026108) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 1204363) (lf 3162391) (lf 936825693676224524) (lf 1204363)) (node (lf 2214846493) (lf 1144013270459334708) (lf 8560226095687728234544) (lf 2214846493)) (node (lf 68723570860077) (lf 927828391368441886) (lf 68723570860077) (lf 68723570860077)) (node (lf 59930430971941) (lf 1144040757645852756) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 13624369291) (lf 3350935) (lf 990906276760911886) (lf 13624369291)) (node (lf 11879653541) (lf 131948912345093) (lf 11879653541) (lf 11879653541)) (node (lf 13490512067) (lf 8486484153190006341676) (lf 13490512067) (lf 13490512067)) (node (lf 1958091) (lf 1022425976594284558) (lf 1958091) (lf 1958091))) (node (node (lf 3422773267) (lf 3424627) (lf 693636810148102166) (lf 3422773267)) (node (lf 91277957943850287122169894) (lf 95663149137948) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8707854109071898132676) (lf 9372080992216517935150) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132506789224625) (lf 124809335013408) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 50031738740763) (lf 981871589111578654) (lf 7674674284960909033504) (lf 50031738740763)) (node (lf 93091568025198314593337380) (lf 1080990361923141660) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12544308436063486623764) (lf 9150666026733141884986) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1040507) (lf 124809335406672) (lf 1040507) (lf 1040507)))) (node (node (node (lf 122887) (lf 3359011) (lf 666610814337318926) (lf 122887)) (node (lf 12013854883) (lf 1135009369605242938) (lf 1044938474622795836) (lf 12013854883)) (node (lf 16980091053) (lf 9150566932148176764958) (lf 16980091053) (lf 16980091053)) (node (lf 131407143297191) (lf 9372026973210245202010) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 918828891648401540) (lf 3457357) (lf 6936696429023057936404) (lf 918828891648401540)) (node (lf 11611234443) (lf 1144040758115811430) (lf 11611234443) (lf 11611234443)) (node (lf 5973352521) (lf 810743597149618222) (lf 5973352521) (lf 5973352521)) (node (lf 8389501005) (lf 1022431474555158548) (lf 8389501005) (lf 8389501005))) (node (node (lf 46732801187861) (lf 3539325) (lf 6936768487716607623190) (lf 46732801187861)) (node (lf 62125695688749) (lf 1116991671687872540) (lf 62125695688749) (lf 62125695688749)) (node (lf 114912858300559) (lf 98962758074420) (lf 114912858300559) (lf 114912858300559)) (node (lf 2007251) (lf 1044959919126413348) (lf 2007251) (lf 2007251))) (node (node (lf 18143888236565) (lf 837764097616855084) (lf 7969876233336327274528) (lf 18143888236565)) (node (lf 9002857884217955877012) (lf 8486276979910565527582) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8120901705) (lf 1080976068271964236) (lf 8120901705) (lf 8120901705)) (node (lf 16980484317) (lf 990869992742436876) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 598041) (lf 3506477) (lf 990876589946519566) (lf 598041)) (node (lf 810740302977712260) (lf 1035941170838618119) (lf 1044956073117417542) (lf 810740302977712260)) (node (lf 12416589985) (lf 9372062969021915398174) (lf 12416589985) (lf 12416589985)) (node (lf 62129454227497) (lf 9372063014101892137072) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 6420178585566483398790) (lf 3408225) (lf 6789194534027151147028) (lf 6420178585566483398790)) (node (lf 90673421238059478307651596) (lf 1144050653854679160) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 6107553867) (lf 9371864819434403758126) (lf 6107553867) (lf 6107553867)) (node (lf 7449927759) (lf 1022435872735952918) (lf 7449927759) (lf 7449927759))) (node (node (lf 10671562903) (lf 98959536390149) (lf 7969714100451206758426) (lf 10671562903)) (node (lf 11879686313) (lf 112156897542172) (lf 11879686313) (lf 11879686313)) (node (lf 7583965261) (lf 9372026952319524274228) (lf 7583965261) (lf 7583965261)) (node (lf 8389566517) (lf 1044959919931719728) (lf 8389566517) (lf 8389566517))) (node (node (lf 18144022454287) (lf 1144008872412823596) (lf 990893084097576996) (lf 18144022454287)) (node (lf 1405189058262794264) (lf 9371729702649489375262) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 9224362949183415074970) (lf 8855419053356566134862) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 139654890193136) (lf 6936669403027247153164) (lf 139654890193136) (lf 139654890193136))))) (node (node (node (node (lf 286731) (lf 3293453) (lf 7674638245168773726220) (lf 286731)) (node (lf 88521357615247) (lf 98964972666932) (lf 120957419634726) (lf 88521357615247)) (node (lf 103916399648923) (lf 9297996769550045495326) (lf 103916399648923) (lf 103916399648923)) (node (lf 663585) (lf 1080983764853276756) (lf 663585) (lf 663585))) (node (node (lf 1812045835) (lf 3359035) (lf 990888684574605326) (lf 1812045835)) (node (lf 3825541159) (lf 139646903238740) (lf 3825541159) (lf 3825541159)) (node (lf 55531042054213) (lf 918828888695078956) (lf 55531042054213) (lf 55531042054213)) (node (lf 909387) (lf 1044959917515800588) (lf 909387) (lf 909387))) (node (node (lf 10805715085) (lf 3391851) (lf 120956211675156) (lf 10805715085)) (node (lf 8707709974640019669132) (lf 918828887084204060) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12249124497688531337228) (lf 1035923578652753966) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 13577312605488510795824) (lf 1022407286104293408) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14563877015) (lf 139646432673799) (lf 6936714450018637217824) (lf 14563877015)) (node (lf 1466515) (lf 139646433132572) (lf 1466515) (lf 1466515)) (node (lf 6107586579) (lf 8486484160886587736122) (lf 6107586579) (lf 6107586579)) (node (lf 13872496543862660726840) (lf 124809065988158) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 1597587) (lf 3293463) (lf 990900779068473356) (lf 1597587)) (node (lf 10625473221738958618640) (lf 102260219002885) (lf 846777889176649784) (lf 10625473221738958618640)) (node (lf 68723570810909) (lf 9298086841542593069086) (lf 68723570810909) (lf 68723570810909)) (node (lf 107598678076771388835266596) (lf 1135043453861691476) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 42334217805837) (lf 3260741) (lf 6936651393026784149524) (lf 42334217805837)) (node (lf 15637815465) (lf 138547391594596) (lf 15637815465) (lf 15637815465)) (node (lf 127007486173379) (lf 1116987273641754668) (lf 127007486173379) (lf 127007486173379)) (node (lf 2056395) (lf 124809334865934) (lf 2056395) (lf 2056395))) (node (node (lf 14161191059) (lf 3424633) (lf 6125039690877872898070) (lf 14161191059)) (node (lf 97318524510351) (lf 1080959575597105180) (lf 97318524510351) (lf 97318524510351)) (node (lf 8707854107422429315212) (lf 8855274923874838855732) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 958563) (lf 1022408385884373028) (lf 958563) (lf 958563))) (node (node (lf 120407194820755) (lf 1080950780913909790) (lf 846764695037116448) (lf 120407194820755)) (node (lf 103915996995749) (lf 1117024657037197340) (lf 103915996995749) (lf 103915996995749)) (node (lf 14564352151) (lf 9372062984415078187066) (lf 14564352151) (lf 14564352151)) (node (lf 2089211) (lf 1044959922616074328) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1171591) (lf 3260709) (lf 990873291411587086) (lf 1171591)) (node (lf 29140078338083) (lf 1035940071326973957) (lf 990906279847919676) (lf 29140078338083)) (node (lf 69823216705583) (lf 1080950779504525342) (lf 69823216705583) (lf 69823216705583)) (node (lf 1908841) (lf 1117019159478976612) (lf 1908841) (lf 1908841))) (node (node (lf 81604190059559036492267526) (lf 3375445) (lf 990879888884105236) (lf 81604190059559036492267526)) (node (lf 12550758563) (lf 1117024658043895920) (lf 12550758563) (lf 12550758563)) (node (lf 14027399367) (lf 7600896323561772761134) (lf 14027399367) (lf 14027399367)) (node (lf 16175177933) (lf 1044959918052671508) (lf 16175177933) (lf 16175177933))) (node (node (lf 99516071190675) (lf 3441023) (lf 7231970436092025864214) (lf 99516071190675)) (node (lf 62125695672337) (lf 927843783054671900) (lf 62125695672337) (lf 62125695672337)) (node (lf 113813078204559) (lf 8486484157588052852788) (lf 113813078204559) (lf 113813078204559)) (node (lf 2056371) (lf 124809335062566) (lf 2056371) (lf 2056371))) (node (node (lf 33537051025429) (lf 94566926155820) (lf 990900780410650656) (lf 33537051025429)) (node (lf 12416508055) (lf 9371720695450234617886) (lf 12416508055) (lf 12416508055)) (node (lf 16711884953) (lf 9372026965513663807564) (lf 16711884953) (lf 16711884953)) (node (lf 2089087) (lf 6493920523659648335884) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1253511) (lf 3178801) (lf 6789122473134578204686) (lf 1253511)) (node (lf 10846892702916925472774) (lf 1135020364117164037) (lf 1044956074325377112) (lf 10846892702916925472774)) (node (lf 103366442483872) (lf 9150368781461153497132) (lf 103366442483872) (lf 103366442483872)) (node (lf 108807751488355205353373736) (lf 1022398488668962828) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 7600842271574514024582) (lf 3514795) (lf 990888684977258516) (lf 7600842271574514024582)) (node (lf 97318390292621) (lf 774706000279355420) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698520779) (lf 8855364992568851546158) (lf 14698520779) (lf 14698520779)) (node (lf 7449731119) (lf 1022405086678351898) (lf 7449731119) (lf 7449731119))) (node (node (lf 1237139) (lf 102258473926661) (lf 990883187821690906) (lf 1237139)) (node (lf 132503030833297) (lf 1135019264605519900) (lf 132503030833297) (lf 132503030833297)) (node (lf 132505178595533) (lf 8855355991966666555450) (lf 132505178595533) (lf 132505178595533)) (node (lf 16980582645) (lf 1022431476971077688) (lf 16980582645) (lf 16980582645))) (node (node (lf 34636831121431) (lf 927837189676056622) (lf 7969840206738331500580) (lf 34636831121431)) (node (lf 1515689) (lf 810734799982854174) (lf 1515689) (lf 1515689)) (node (lf 16913244378) (lf 1080977167783592014) (lf 16913244378) (lf 16913244378)) (node (lf 3260675) (lf 6051252709085342334988) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244303) (lf 6936804511016068513804) (lf 77978150488493595035746308)) (node (lf 720663361889681550) (lf 98962757812231) (lf 846773491130138672) (lf 720663361889681550)) (node (lf 1126003273486385306) (lf 8043699237328807100446) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 827491) (lf 126450683117652) (lf 827491) (lf 827491))) (node (node (lf 9597722763) (lf 3506491) (lf 7674692289463813898254) (lf 9597722763)) (node (lf 7046766629) (lf 1035947769988956250) (lf 7046766629) (lf 7046766629)) (node (lf 918844288368394372) (lf 927836087949836332) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 109412288176133264657432618) (lf 1022405085873045518) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 14027071633) (lf 3375473) (lf 7674737328758622568468) (lf 14027071633)) (node (lf 34637904994347) (lf 1035922479140667420) (lf 34637904994347) (lf 34637904994347)) (node (lf 121510062301381) (lf 8855473078959908634670) (lf 121510062301381) (lf 121510062301381)) (node (lf 132507192074449) (lf 1130504672277626912) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12416458905) (lf 810734803271188510) (lf 6789194540624220913696) (lf 12416458905)) (node (lf 31339638579237) (lf 1117012562409111580) (lf 31339638579237) (lf 31339638579237)) (node (lf 14698569923) (lf 1035930175722520634) (lf 14698569923) (lf 14698569923)) (node (lf 136905641238745) (lf 1022425980218163268) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 106501) (lf 3440925) (lf 1044956069225103372) (lf 106501)) (node (lf 1335331) (lf 102263507681338) (lf 8560136028093227171896) (lf 1335331)) (node (lf 12685107381) (lf 1035914782559600670) (lf 12685107381) (lf 12685107381)) (node (lf 57731273252903) (lf 1080983764853358682) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 81000834017453136398098436) (lf 3211591) (lf 6936669407425293664276) (lf 81000834017453136398098436)) (node (lf 3154485291) (lf 139647037456484) (lf 3154485291) (lf 3154485291)) (node (lf 1646665) (lf 9150620983040286703660) (lf 1646665) (lf 1646665)) (node (lf 1941613) (lf 1130491477332590612) (lf 1941613) (lf 1941613))) (node (node (lf 12013756563) (lf 3187075) (lf 720658407912374294) (lf 12013756563)) (node (lf 131403384938639) (lf 837768490630152220) (lf 131403384938639) (lf 131403384938639)) (node (lf 5436465223) (lf 9371864822732938641460) (lf 5436465223) (lf 5436465223)) (node (lf 974931) (lf 124805576114212) (lf 974931) (lf 974931))) (node (node (lf 120409073868947) (lf 1134993976442454046) (lf 8560136014899087638560) (lf 120409073868947)) (node (lf 101716973625493) (lf 1144050653250650140) (lf 101716973625493) (lf 101716973625493)) (node (lf 14497235094) (lf 9371873843126332932172) (lf 14497235094) (lf 14497235094)) (node (lf 1711436586065756268) (lf 5903597691702104670220) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 57349) (lf 3227943) (lf 6936651389728249266190) (lf 57349)) (node (lf 88253503491431971867082756) (lf 1135019265209892940) (lf 972891874627551294) (lf 88253503491431971867082756)) (node (lf 1432213954964701214) (lf 8855473070163815612446) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 57731273498665) (lf 1135043453861691492) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 96216999387275) (lf 3277145) (lf 6936714443421567451156) (lf 96216999387275)) (node (lf 24741897609229) (lf 1144046255204073477) (lf 24741897609229) (lf 24741897609229)) (node (lf 14564270277) (lf 8486340039101441851438) (lf 14564270277) (lf 14564270277)) (node (lf 15906480301) (lf 1022407285433204758) (lf 15906480301) (lf 15906480301))) (node (node (lf 98966046916740) (lf 86870344318983) (lf 990895282181341206) (lf 98966046916740)) (node (lf 11216124826914795094032) (lf 1035930175722176540) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 8781587041621250719886) (lf 1080962874132430900) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1126034062429536434) (lf 1022420481317765168) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 33537319477261) (lf 1080958476085460997) (lf 1044956070567280672) (lf 33537319477261)) (node (lf 101167016493206) (lf 7600842271570151194654) (lf 101167016493206) (lf 101167016493206)) (node (lf 6107586587) (lf 981897974504915022) (lf 6107586587) (lf 6107586587)) (node (lf 17114808558) (lf 7674512144379207122956) (lf 17114808558) (lf 17114808558)))) (node (node (node (lf 1253509) (lf 3309873) (lf 7674566188674247294990) (lf 1253509)) (node (lf 11342766243) (lf 1144027564110495822) (lf 11342766243) (lf 11342766243)) (node (lf 97322144410151951708749891) (lf 810742497637990444) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 136904835915977) (lf 1022407284762116108) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 3288473615) (lf 3424613) (lf 7969822183543728963604) (lf 3288473615)) (node (lf 103915728511141) (lf 918821190502694940) (lf 103915728511141) (lf 103915728511141)) (node (lf 13893197963) (lf 981880382318870574) (lf 13893197963) (lf 13893197963)) (node (lf 16175194287) (lf 1022413882771505178) (lf 16175194287) (lf 16175194287))) (node (node (lf 2214797335) (lf 112159112134684) (lf 7674692296060883664922) (lf 2214797335)) (node (lf 1466419) (lf 113256409186332) (lf 1466419) (lf 1466419)) (node (lf 132505178579089) (lf 8486430117691059191866) (lf 132505178579089) (lf 132505178579089)) (node (lf 8523817079) (lf 1044959920468590648) (lf 8523817079) (lf 8523817079))) (node (node (lf 4228128799) (lf 1035923580733145134) (lf 1044925280483262500) (lf 4228128799)) (node (lf 16711622837) (lf 8855247890182446678046) (lf 16711622837) (lf 16711622837)) (node (lf 745551) (lf 8855473096552094679118) (lf 745551) (lf 745551)) (node (lf 3449251) (lf 7674566187574735667212) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1597573) (lf 3195157) (lf 7674692288364302270476) (lf 1597573)) (node (lf 87421510402190) (lf 1135006070465789957) (lf 8560136023695180660784) (lf 87421510402190)) (node (lf 33539064504365) (lf 9150503881753393463326) (lf 33539064504365) (lf 33539064504365)) (node (lf 1892579) (lf 139646433263700) (lf 1892579) (lf 1892579))) (node (node (lf 10403045515) (lf 3277117) (lf 7674728318260832927758) (lf 10403045515)) (node (lf 11342766245) (lf 1144034161046044762) (lf 11342766245) (lf 11342766245)) (node (lf 12027628456416746422278) (lf 981879282807242796) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1941707) (lf 1022418280012775438) (lf 1941707) (lf 1941707))) (node (node (lf 1543675923) (lf 3482023) (lf 8560262109091584475156) (lf 1543675923)) (node (lf 34637904994319) (lf 810743593928343580) (lf 34637904994319) (lf 34637904994319)) (node (lf 130306155323533) (lf 9298239972726016966702) (lf 130306155323533) (lf 130306155323533)) (node (lf 16175177937) (lf 1022424878290599968) (lf 16175177937) (lf 16175177937))) (node (node (lf 1269787) (lf 927828393583034398) (lf 7969786161343779700768) (lf 1269787)) (node (lf 33538930286613) (lf 131948912345116) (lf 33538930286613) (lf 33538930286613)) (node (lf 46734814781461) (lf 8855473085556978401338) (lf 46734814781461) (lf 46734814781461)) (node (lf 16711884985) (lf 1044959921273897028) (lf 16711884985) (lf 16711884985)))) (node (node (node (lf 1155205) (lf 3178785) (lf 6124985643284297842702) (lf 1155205)) (node (lf 11208532131) (lf 1080966174076698682) (lf 1044956072177893432) (lf 11208532131)) (node (lf 139100906021045) (lf 1144001175227105310) (lf 139100906021045) (lf 139100906021045)) (node (lf 108203214755541699262988326) (lf 9298194960918998990938) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 774698310208405636) (lf 3342663) (lf 8559982885914686996500) (lf 774698310208405636)) (node (lf 3959775243) (lf 1117019160351539302) (lf 3959775243) (lf 3959775243)) (node (lf 7047028807) (lf 9298276000423524368428) (lf 7047028807) (lf 7047028807)) (node (lf 7584194605) (lf 1022420479438716948) (lf 7584194605) (lf 7584194605))) (node (node (lf 29139004465171) (lf 3416479) (lf 8560009908611962896406) (lf 29139004465171)) (node (lf 1071953480082866318) (lf 981883680853491740) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 5302214727) (lf 9150512901047276126260) (lf 5302214727) (lf 5302214727)) (node (lf 679987) (lf 1022431475628900388) (lf 679987) (lf 679987))) (node (node (lf 981886983952621714) (lf 1144001175831429150) (lf 972865486348337184) (lf 981886983952621714)) (node (lf 6936804533563976614036) (lf 6862963501421172195358) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1777753) (lf 1117004865827668044) (lf 1777753) (lf 1777753)) (node (lf 14020088513050675347516) (lf 639588117061419020) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 598021) (lf 3375405) (lf 990874390923231246) (lf 598021)) (node (lf 99517413499043) (lf 1144026464598868044) (lf 7969930296323065118788) (lf 99517413499043)) (node (lf 1548473) (lf 9150666011339979096094) (lf 1548473) (lf 1548473)) (node (lf 66527500755017) (lf 9372026979807314968678) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 96217938911371) (lf 3490139) (lf 990882087907393556) (lf 96217938911371)) (node (lf 33538124849165) (lf 1135043454465704056) (lf 33538124849165) (lf 33538124849165)) (node (lf 15638143177) (lf 9371783754641110941742) (lf 15638143177) (lf 15638143177)) (node (lf 8523751535) (lf 1130506870629826582) (lf 8523751535) (lf 8523751535))) (node (node (lf 1252013892092182534) (lf 86870344319004) (lf 1044956069896192022) (lf 1252013892092182534)) (node (lf 132503030849709) (lf 1144016568389681180) (lf 132503030849709) (lf 132503030849709)) (node (lf 1712209) (lf 9150620987438333214772) (lf 1712209) (lf 1712209)) (node (lf 8121131093) (lf 936845487771353136) (lf 8121131093) (lf 8121131093))) (node (node (lf 10478020865789331144716) (lf 1135001673023848492) (lf 7674638258362913259556) (lf 10478020865789331144716)) (node (lf 66524279119897) (lf 8486285987109820284958) (lf 66524279119897) (lf 66524279119897)) (node (lf 121510733373595) (lf 1117005965339295822) (lf 121510733373595) (lf 121510733373595)) (node (lf 16980582641) (lf 6936651388628737638412) (lf 16980582641) (lf 16980582641)))) (node (node (node (lf 1384593) (lf 3424565) (lf 7674584203072756809742) (lf 1384593)) (node (lf 11745419427) (lf 126450682986501) (lf 11745419427) (lf 11745419427)) (node (lf 14161600707) (lf 7527109346167288709164) (lf 14161600707) (lf 14161600707)) (node (lf 1117024664621465768) (lf 1022420478901846028) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 5435957261) (lf 3359079) (lf 7674692292762348781588) (lf 5435957261)) (node (lf 130304007577741) (lf 86868129726492) (lf 130304007577741) (lf 130304007577741)) (node (lf 44535388921925) (lf 1116988373153251374) (lf 44535388921925) (lf 44535388921925)) (node (lf 17114718415) (lf 137999044558874) (lf 17114718415) (lf 17114718415))) (node (node (lf 3825410069) (lf 8926298140) (lf 120956614328346) (lf 3825410069)) (node (lf 3959840787) (lf 1135020364117164060) (lf 3959840787) (lf 3959840787)) (node (lf 1080978823360118928) (lf 9371873833230728282170) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 66528440295513) (lf 1022435875286089788) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 34636696870927) (lf 1135002771930857477) (lf 7969930278730879074340) (lf 34636696870927)) (node (lf 34638710399027) (lf 7527109338470707314718) (lf 34638710399027) (lf 34638710399027)) (node (lf 647199) (lf 9150666037728258162766) (lf 647199) (lf 647199)) (node (lf 3211529) (lf 6493992581253686394892) (lf 3211529) (lf 3211529)))))))
set_option maxRecDepth 524288 in
private def p38976 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x74c80153e7874e23e647c891f11014f9647b893110c54f563b893d4a7c741bc1d0903aa7ab0104021838327a921ae4a5886aa7c3095479a441b865e106a9e3c06b278e02da9efc14526094f761f983d2a7b71bc432553d987160f4a9ebc91f11f14f561f983c4a7a71b9431c48019252200403548cd919a01aa9e8c7630d82185c1e283c3049a107431687b9279f23dc4988940a79b16c410e4827926e209a9dbc197276d249649f89250e814eee9dd882a903f24e440f53cb98fa4f262118c88a78f20243ff53c583064c1240dc87711c6206a0aec11f02b94f0e4448872a78312e498253bf80a2014c1ed53bd8ed6249e49889270e8121f649f887c902724dc40953bb9252210a404c93910114ee60b883d6a76f045404453b580a2014c1eb53b3884e108c4e153b1822e02229d7c8cf0b4d4eb6035825910961ffa466c801125223329d5c04f06852136494884c956f2acc55b8088a753043404441c1833602220dfc1c1004e06fa9d3c2b9084e10229d2c35f27471bdc19f53a1858600ca9cfc899115223829cec11901114b063d581a525814e6e4548898a7330d7419f4905923e24129cbc949111e1f563d387d50e7210129cacabb12754e4e386834506754e4649f88e6a71f042c074538d8d561d442f3538b85964cea949c7b308764a4a95ec6cb015e4af298bc38b262d4d362b78556a4f313ac29352738f6649cc20c927907220e4c9a65389908a200e401806aa4e71ecc35982cf05a249ca9c3c843111324a4444488d91c622329c2c6450d0524464888696a7071b4427a9360a7031bdc19d53498f661d541c88393269217a29bfc59700651fd63fa893ca6fb158c387537b87164c9a3fdc7fb12761ee29bcc2cb0d694dde072855891b3252c46c52bb8f6606e427d92bb0f660b440dc8418a6eb0204042823491db12cc33f47f98ff223b2945c7b325154c0e035930307d14dce09881bca6e30b440d8933aa5071ecc941536f8f66106a9b6c17104314dae35493698f661f5a992c7b326494d9e0b883daa6cb1b1c3db536382e216ea9b0c6f50d694d7e27b84f300651ede3d387b726464d763d3877b0dca1f529adc2af0d05190630c8640a6b3187c37d84b30c994d5e27592e2a6ab1d946a547c18d8e1d943e053538c3e188c143490d8ff6243434b47bf8f7e4d4634b893b129624329a7c8c911de219a46fc7f911bd4d3627d9348a697029c0db934989f200ca9a3c2c525294d1627884ed00654d0e01781bca683194431d533f9206253a99ec6210c4600ca99dc7b30716106a99cc943118f247c46353378e1a4cd649e893f12314cce93d8916a6371afc98d870d10d6252c48b52e38dae4b8a998c6df265f1e9c3ea532d81ca4cae165833ea6530d1c387532782e20f52992c1b524fd4c8e9858948a6430f5498fc7550b79240e4988902a63b0aec193531b856e0d1c193490f921e1a5a98cc69711ba247c48853178d521a94209531586da0c22989c6bb26231e943db530f8b2205c42de530d91b24c2e4a5893a90db247c436530982520552983c3f30f454c161f3806b2607222c401c91510054c061c78757026a0f5297fc47909690f26021829f047e099a1dfc3bf0e920f2205fc03f05fa02fa97ec81f1272210297dc5910bc54be607d822e825f04bc0968756a5ef0e1420952f58dee031c05f86cf013a0b3435a52f387060f520a8c04107060e3c0a852f180821dc40ac52ef8eaa16d28e6c4bd098e4732976c61f0c8e1ad2975c23f04c947468dd84bf2385472e150829f061147168e291d10972472a8e2c4bf098a4712974c24505a54b9e26684cf0a4d4b9614d8297232e0be48c652e38f660b1435a5189851a0a4c8c452e180a60a8c04452df8256054296ec29907c14b6e095819302a14b6616086d725af13bc35a52d58e46160a969c05509a60222968c30125914b3e96480c1259b1b5c18452cb89ba1e743918684a59300fc05f484b9272212a963c06b093e1ff445ac93711694b06205873f0bb51fde12a842b0fed0fee1fc83fb01114ae626e8088a53704a40ab48c58f624a6a3fbc4910ed202bc30b862f11ee1fdc43188c5251e1a5428652b58e061572943c1af036600ca940c5910f624a042f484f909692aee4a5888e8aff4ad471e87b1250e315c72f8abb15724ae40d781b3258215fc93a85dd02e216dc2de84d1095a00cc1c686230eae0f543cc83f10ba14b161188165043949d63d89274a587084c1ed52c189ea15fe2fe8df68af315e4040857ea57f05c410f52bd8ac2138c28552bb8eaa17a2938d2710bd14ae63d885fd250237da95bc7b3058a10e420b52b58bf2397a947c6cb251d4ace36a844706194a2630b876b0d8a4a22958c587028e169a957c1710b6d4ab61c283c6a55720ac4948816a5531ec427785e6a54f1eb436984ef0f9a1d1c2f352a588560954951c14721ad4a861fb83c2a53f0e2c3ab529d8f62164494dc4f50bc14a663d89280a52f1d9c364842d0f714a563d992938716104a948c94d112324fc448528f815e0ba2946c37908094a2e1c582cb08254a2612a862ea50f180472f52858c9e1e22941c38b08294a0627a927f8b2217a2487c93f121d49f623c84cd093149ee4a58948a4f3179c3aa8418a4ef02bc0ee52758b221782939c5e724e3165c2cc80328cff187c37e82850c9919f633e80870cfd) (ReplayFast.packedGroup 6 0x772a39c4b30aa51e5e37d8747096619243cb85b4a8e310dc97b447b88f6125aa37d3d70c5551b60a381daa8d7193ca34c5bf0f0d519e99187b8a8cb090c1315463828e10bc2d487b928c323544a2545f8f724e54203545d8922168c28388c711a5516e0d093f4a8b3193432482a50d0d035e16680d7067d515e4298494a8ab12742a95453885e1ee2a28c76527f9513e24988a700d551363c3944b917624aaa24c09f01cd511e3fa892c8f7f138c3df544585621a02a21c75d0ca61e22a20c6a9082d50fe43b87fea87b0b2c209543b86f2101aa1cc09f01dd50de3ff887706ad50d632992c18d864b02a19d30d0f7150c636487b8a85f1dc41e1542d82be50ae41387f2a853027c0745427826206ea1b1c36306c20222a12c379081949de1139276a84318aca0ac5a32803235447d53fd8d8e4c429fac2bb08521ee49e9d39508114f4608680eca78f045c11a47bf8f4a0aec21487bea76f0e642d353a785324c1298dc2af0d014bd61b5836701114b963af85c30f0d4b3e3ff887706b14b06248862aa51b0aec2065281855e1a12938c10b01d915563538554929700dc9e3493f8f4a4f4249cc04f284124de1c7940092631394960492f868e4c6a494c03f25e9248e3d89270923f00fc967491d853a4b9248ac0552501244e30c941488371ecc20d488f83aa223a488c7ab25190576024815c921718649e949098da24ff247fc6d127e923de15693b691eb0e2c9ee48ef8f564e9a31fc6190c7d18f630c863c88131eac204462b8c2e18aa0a4c039029118e630c863884b300ec12c425b8076096a12bc03b04ad125601e8494892700f424940b5806e02d2058c037016102ce01b80b2816f00dc05b415f8092057a0b0c04902c1056e024815a819f011c06740d3808e034a068c04701a1035602380d484e3012c1384273809609ca137c04b04dd053601c814c84bb00ec12e4275809609d20a5c0390295128602684a089470134251449f809a127a252c04d094918ee30c863a90c324fc4304835927e20d2461c93f1185238e49f88f48e83252c3a04477929611da11ec94b047922ee4a588fe8fdf24543f748af922a22ba42cc91510b1213e48a884e901b24544064875922a21d240cc915103122e648a88ba8fdb24a43f648579252215a415c929105520864948820915324a445c48839152220a434c8a910d120f6454883c91ab23bc46a48c991de232241dc8ef1075234648f8910917f247c48e48b3926224ba43fc93110fd22b649888d0915724c447b48a7914e22ca450c8a71215226e45388be90f3238c484487791c621da42dc8e310b5214647188508fd724e43f54853927222b2423c93911350e0649b83808fd324dc3f44807926e2282402c93710a51d0649187408d2f244c34b4477915611da1c0c879070108f6423823c80d7201c03547ff900a01aa3fec7ff00d51fce3fe806a802f1fcc00b47ef8fde005a3f8c7f1002d1fb63f680168fd71fac00b542389221b0c3b4850d01560c3c126862ea6831b7430c9340880b1eac202440d8f561032203c7ab080d102e3d5840a8f7b1e943de45db8f52176a316c6170c5918be30b862e8fef1b2c3fb447d80aa11f29c7c04f271d4f6e30f93daa80b15bca0253a585824e9205fc111017d4c260209308a5ff015497f532d8e064cb293fc7b124fd4bee3d892faa5ef1ecc97b52eb853e4baa96dc04125b54b7e02092dea5970ac4965428780a60a1a25ac05509691f5e3d787d684cb010c13245e58f6217922f1c7b10bc517a63d885e88bc31ec42f045e78f62179a953c5eb254d031601f80c4818300fc060424b8c46092a240c6210901055e020815682a701040a940eb809e03aa077c04f01dd193630f864ca537010494d40ed809e03b2073c04f01cd03a602780e8818700fc06140c7807e031a0aac04102a9056602081588c97187c32546498c3e1922131c04304c509ae021826a84cf010c1334269808609a224bc045092d126e022849a8933011424c44138f66104a20ac7b30829105e3d9841688331ecc20c52978f4a4a5a3e6c7ad0f99504e0279412a8171e94a054025808600929c6c7b127194d4e0299352a4fb011493e47e98fd2005aa10c0e70142028c35a541f80d6052440f87fea83b1d5c09d9416a8371ab416882cf0eae50662c985950065505e35686ab01524cf2a0ac6e50c75504e0868547282511f623e84b4a827028c07454118d8a0954171540f87164d9aa06c6010bf23122a05c7a90f4e392a23fc47f00aa16eaa04c6230d5a099c185540382d2500a23fc5bb0b6e11fc25a5029a052443c0e991c0a80f071c0e98feca80b1bd42758558a807173c2dd5401a77e00b4098828707b525569df83db07a605a41fa8088804b01c401282669133226445489548ff71e943fd53fb85764e4622793fa927b184c9c8893ca7ff00fc021841d27fa4ecc503842d138d4ff61b68310a7f71bb4985c7a526154fe60bf93049293252c4a4935ca7ef1d8c36087b98f4a1ee29fac36d058a0c2a9f9c88110cb247c43253f1839a3bba3ddc7a50f754a3615d928ca7d309b41a28326a72f010401f804327d14c2e3dc9247a6164e5a920d241248d232e48f88caa48318a492053efa22240ac0e991c2a7db223c7f981cd22c1223e0e381d31fcd1fee3fd888ea7d716b43ab495592aa4d729f4d0d92322)) (q (ReplayFast.packedGroup 6 0x6d42ff8af0a69317a427d9348ac0f16442da5605896616d2b01d325036a5806359936eabff198c3c355fd8132105aafdc1b5082957e62fc85fd0c022ca45928af10b2257aaafbc283006557d6241862aabe7253c4598786abe313bc93f55ef858a10e494a55ed88860f02af5c1b52a7d57a614383d2abcf570431655e589664d8aaf1c7e3165d578640580b0abbf57043c355dda89618e22cec87f1166249c1d4859d0f15576e3c495d99166246aaebc7850b455476a8e932eabab4f5c46e55d38c56141c46488fa87330e643a055d1855609aaae7c7af2acd573636f86bd0ace1c2aae5c2b90809572632783450e1956de36f87770cc656dc99755bdab7a2542ae3c385255a0f040c9815291c7238c48c5533aa66253aae2c6630c5a57043c455c38cc618aaae0c8e3125951bea378932924321a449055bf8ca218aaadec8bf0e1956ee1f692f2ab731d9c21187b8ab6f4ccc38555b58eca4c42ad9c5790b0604342ae4163805a009c0b19520ab6303d40f3822e826b0e8412b4133826a04cc3ab55af812e041c96480c12a8e039cad6c4eb0e065622ad5c6fd067556a634c86a70a5514c6298869f0a51145629285150d69569e0a483e12b4b223441255a38322054a428c8511161568619b9588ab3f18dc138485d91362172acec827100a056c13781e30626039aacdc03701fe1fcaaccc02d0052070c2f5844aab2f13742c1871d0e2e1ad2acac1d30295564e09081c7029520c63d084df0d05156e44d88308aab15542ad48a78df21f5a1a9c7ff10ee0d4a408c8a71021564608c8582ab1f14742c1558d82261602ac5c6990d4e14b2ac4c6d7299d4eb601d865b0ca24eb2ac3c82702b95616043807f0b01560e3d08684ab0354540a985d10ee204baa9dc6bb2a7555fe25f8800aafb0e0c1e9557b82e24c7c9b355798dfa0a1432555778d3e1acc18455758daa55ce3b987ccaae3144c28f86b4aab3047c0af51d1826e026420781c2a37712dc8dd91c323a213242629559237955be1039136aadb12dc2e8556b826e1d5aab4c6fb0c95559e1c18756aacb090c133480f80ce0194034825710a2209440794f582920034058400f80ce0194007801129e9558e3d085d0aaab04ac0a9554d87a21d5a8ddd1bb237e553425b879b0ba153d605894f5029546ee26191b9097a46ec23c84c7237a12dcaaa556181320302aadc0a503795536aa691bf098646e425e91bb08f212dc24b954d237e130c8dc84c72ab5557e4288824aabb209c0af5559a37211e4aaa550d829254340ad5555aab2125aaa7c31301d5553603e84b72a9e55342bd91bd097613048dd91b908f2125aaa7d54f23725554aadd1bd2ab3145c8e05555aa9e46e425b9554aaaf0e3c0195555897646ecaa9c4790931553e2e7807d010612dc26284b90982470c8dd91bd2a9e55463918580aa9f12cc2b78684aa9b12dcaa7954d25aa46f2aa6c4b709761304aa691baaa9f12dc8e191d1098a553625684972371552e04680d2aa93216c13a5547812e041c07447d5a4f62aec3ea55458ea60f5aaa1d32f2a834a44202553f89ea17a2a9ec2a704cd54ee99b9310aa730aa41324013900601ac416889b02be004c24f55378b2216daa9ad0e921ae0b6c7e8553391661e226a5c7690ed61d746a5524da49a183c8d955318d124cbaa97c78b2a5b1d04495552ba79e18aaa94c09501a1549e37682bb2615529ea5380d490f321443ff466f8ffe21e43375525aa4a35a43b68e30aa4b1d7c3b08d4caa47511c3dd5521a83216daa31c76728c54cfe3bd935d267e242aa8fc7550b6d5476459894eaa3708e412b551985f20992a8bcecf07463d1a94fc7b3253d54560ca815886f70b1420b424f86f6093c1d5551385b60eaaa88c10f018d543e37d82830c99543640f8828aa1702640de5509813e06f2a83c87f075154160a383a8aa070e2c1ea550188764a0aa7fc75b0f7553f63ac87baa9f710c4a7cc765286153de36194c6a9eb203441154f389ca143246bc1470b51172e40188d70b9553c614283daa9df24dc1438029037950be1f6942ea9db01f40a954eb8df612cc32454e9828e2ecaa73c2550ed618b2a72c423122150be1c1942ea9c71e4c32454e188725202a6fc7650f7553761ee83d4a9b70e3414354d98d1a102aa6bc68d0f7953561c183ed0781534e160830ca9a30b0419f54cf85821ad2a66c1a70815532e23583d499231b1c64854c98d821b2465654c7892218baa62c40f0ead530e9af86b4a98321cc44483e8a97f10a45d954738df651caa5ec097006552ee38087d6a9731b2498854b78ece1d946a454538ece514a648c6c9192152d61688416a967193c32554b1859651c2a57c42f295b1d9c3dd54ab913a20840a454a98e8224ea9c4d389045d529e4008816a94b021ca51c0830ba152863ad93fca5431dc4950549f821e14aaa4ed49d1aca10846d4549d885e10a4697549b80fe020c11a49358ff224d2a4cc3e127860d62a4bc07d0b0552560d08406a9270e141e15441a8821f5aa48c3030d69523e217946ca91b207c3fe548b80fa1742a44c3790815521e15c8408a90b1c0c35a548388be1e8aa40c2c5082551fe1c28756919b22b445989270b4e0e643c5456d919a15b2a3ec94d0fea4c42a3dc6c10ec64c42077c0a101dd51e61629470a8ef026c964425f84be0c22a3ac9451076) (q (ReplayFast.packedGroup 6 0x2474b6586d50e8a1f343a996fb1df6072473f82f907820562b7dd6f92db61d4c310874503ae072c7398f0d05f25b541e08ef31e0254541ce86291e0e1e146ac56f99ed2072c77c489d810e2474b65889d26b65bde223891d04ba5b2c16a87b526121d4c35684190c463e1c78696f704ce3d1c1ce8b3708023e52b7bcf870ea6188c3a28395078210d4a8c889f1d1e2034b72c0fb2947023c058489d8d5a111c043891d04ba5b2c36a862305aa1ed41848267072a4d6c0c187e32cd23e1c7b38435113a222496e535b9eee4c263f19668923b187cb72485190a20a647ab81cb1ded21460c1891d03963d5c4288f78923b060c77b8f0110a300f4b43425d8c3e2144a51935b2d961b543a284472612528c356875310a22da41e1953d061e11b478a8eb502fe593c78786212dea3c7c16a8f2b123a18a4b46825d1a8e17444248141031e209c0af8ed2aa7b188ca9e54a38daa1d14223930910a22da43a996cb07861ab431183092946099a5b4c1950ba1214631086d50e8a111c98496f52d961ab43a9862301020214043885116d20c3418480c104ce009cb54c15307852da626d84d109be12dc04380850102188c16a846d1e2a3c6478f8f2b1e463c8414e804d2d5254645b48e7501fe1414b7581531da604ac0bc8eef03a2252ab54cf191e2a1ab43a98745061e0f0478795612a2a0e747778eb5039e5a32428d30909b6134426f84b7010e188436a8745088e5bd4b6586ab0d5a1d4c31184fd0a565aa41e18267061211b478f8f212c9e3c3c2398f2b05aa2474314825d10a21252b7ac4d709314c2631093090936188436a8745088e1f349848499010e5b2c35687530c46148c18782672d3b5a741e156f38786099ab78c6ad0c425b541865309a61211b43a986ad088e1b5418496cb0e8a5aa41e183c92ddf1d4c1e956a9ad965a8e3a9969dadd60f52984c61f088e1f8c33e96cb1e2a3c9478f8f2b007a130c3c2969d00865aa4b3b8eb526120e54b5196ed85f211bab75c1890252054ab51c61f0cfa3c5478c8f2b1cea061c14e87852cd20744777812b02a601bc0c4933d1da6027c0248e9701e64c0ab50c61f0f0a5a8a6afd6a11abd5ba6b748ebf073a3ae2b74c39f07423cd2b73c88b07c95a7678c8f150ea61d1478783c1073a5a72b72c7e30cf95b8e7be86111efd5b8628e80c0ad1b187cb468b4690f321e412e56df807a00ec79c56dd899213147cc56dbadb607540e58eb2adb73afc0e38efaadb303ec0818e86adaf20043fe880b29eb207ca7a4b698c3e3c647958e751d6a3c8c78f81d90a0a2db45b4865316cd5b56291849aada700e401e8ec2ada35b1473f81d31d7d5b160ea96c4ad9f008403680c0876f0edcb2856cdad22054ab65c6d50d5a111c23483092d930facb2856c7812e03aab62c1d71cdd5b0eb5e96c50c223dfcb618fae86a71c241a956c59efa3eac76396c383aa59a2b60d6bf1e4a182c79156bf8c1e18347d256bd9d92184476356bb83365ae626885d0ad6f3c7c0e38f00a88b1c9ca2256b59f4e1c247b155b78d7256dab34c61f2cd15ace0bb817d1dce4a6c76456b1841a0f52b57c19102b15ab60ed96ab9076225ab54c61f1c52388e70d86511c455a9e6df8dbb0ca636e2b41c12b02ad59a6b3496832d4b19643318b9cad47357c6ac96a18ca2358ab4fd2df00de592ab4ec6291ab15a6e40980cead3320fc413815aa613188c1e4826701064c24aa256518c465942b4bcf730f0a3eb2b4acabb10f55a4e7b78f6d0a0a39f2b48c02701815a3e2a584b4ad1b2d0c3298b40ad1718a478f568982ee056ab43c101259d5a163a885b6ad07187c5d3cba70ca62e7ab40c0db0ab159fe793967d9f4e18447d643d78ea60f5ab3dc6232cf30aac13354218d861244a1056779e3e1684792496d8c4212621a9c31d06a525a64b4896d011159d64b18965011159ce28b84d5092d59c615283d2acdf062c1ea53b58ea64ed2b25c0412c9559b63a983d4acd73d1c76783a11eed59a630f8ba997422ebc3288ba88327064c0ac566784f60acab32c61f168a598e5a1865116815986b278b3cacbf135408985190b0559764a68891080d596e30f807300e21a02b2ccf330c523db2ac7c1132b1d50fea1f8350acaf0f2419d43d782de0f5ab2ac1130af5594e0d981af267959461548266ac9f3c5478783a11d6959361508286ac9704ac04c933cac93187c04280830d01591e26e872702321602b22c6df0eee4cba9c2c4d32709590e3ff888d25b9590634c86a1067d58fe21b9282a70b0a949c2563d89ea1562b1dc5b30ead58e611f8262ac6f0444964520586464812b1ac391059e104ab19c6d7061d58c60ca92deab871d74ae154e3a9c61d5aa4fc117293d58be0849448ac5b17f43008bd6ac570144027821eac5306d49a49628a6ff1acc167937f0bc158a60da962726dd4d263aa9348ac4f1acc16782d11245589624895d2ac4713ac2b79472ac4313bc2f0561f8de64da2b0cd55507855846a6f8b26ac031f8c59955f9ac0257e42c88b28abf35844afc961916695876988961ba88e1e1ab00d5f9166a580459487d72c331bfc2fb8b24ac2f18e43c3849d0b7e16d2b0ad5d90e15584e3ec8b32ac2357e49b48b34ac1f12742af8552ac1322ec49d560187165824b0085e8ac1b250c45f870aac1357e459a9609164a582e37f87d6ac13) (ReplayFast.packedGroup 6 0x5da6b96815aaecf023407980b2aecb20b40af5763847209babb0c03d0982200abafc4d101115d7628c80c0adc3044cb7041338f2a04cabadc71d0d0d5d661d083e882c7008c00d8162aad704e4ab5575787425bdabaac1990ba15d3626f974c8623200c416815a860f0c1c3508310aea7137c2e85751811a56560e980651012207c059848b2b295d3e2ad84a2ae9b0664b84574b871e1d5aba4c20f2b5d5d1e01392c8ae8b0734b9a574389b21262ba0d6bb0b795cfe27e85f4aabb557440e573d821e030297ec14925fa08bab9dc10f25915ce623c84cd092d5cde28c857aae6b023c05957338976127ab98c179053a5cbe0ad83e72e5b2234417572b811a03cc0685387845e4e1c1f35729812e041c060572788e6127ab92c9bf13760222b91c099123d5c8609596f0aaff0134abf571f8036008c044571d8032008404452f1a5e2054ab8dc12f02a553d640494f4829b56940a6571980fa02042e85717809207949c452f1a5e204bab8ac04d08e6513a96ac4dd25a95c4e1588682ab2f0bccacb559382fa564ab88c09b013a1ad2b1cc29f2c7154a60fc952884bb00e412e4ba396aa2d042118ba2894311cc31b84a0ae1f023428280b4ae1b2be457e860316115c2e08392c8ae1300fc0878088aaeb151c2a686b490a7136c2c14551897211cc24f849310a622da224c4492ae9153e2a785510d695c1e19783330d695c1609083a102915c0e16d80b485d70a3c1f042e185c21a3417556fd80965bee3ff96f9911a0f82139c85b04e55bde14a83e0ade700ac07556f1832a054a001c8b91006000c24f52b982324ae2b74c331050e00a407556df807a130c4014fc9812a033a447c88f1f92072c7e856dd96122bd42278af0ad971dcc1334a17942e075c0e58e72ad8b3a1c3088e889f1b3e3c3088f8c9f5f18347d756c3813e4cf2b4ccf070c223c129adc6ad26b558663068f8eab635ba47998f6907463af2a55c0f51d5501c63f08070a6b70c3ca9e830ca6130fb4b284efb8cb2385a75fc50501fe02da71cc39f02fe05220aec17502b9355e3a9821107b5355630f8d551ab219646ab489fadba3e7c2608faa90f3004412b48518746546a21ac7250cf90976401814b9046052a038c44705aa1ed4b65825d123a21e40388ebf1c7221449ad81831df64c247b38f0d05320404a558eed2c3210d444f884710ea21041a895b1045e0c4c75881e32d1b041c04b80e6ac330e541cf9587a5363b3aa55c183024a0794981d699045d3bee9848f8690a31b5422386210e8a1f3424c82d52db65be4b75930303963e1c7bc8edd1df61314024958f0e0e2142981cf0d1e023b4477b84c50092214438387092b1e3c1277dcf871eae3b747be96dd0e1201244284e399d7e1d4c356844700e2106431086d50e8a1f3443c8499123a0974b6586ab05f20f0498196db2df25beca8a8f871df63cd47bc8f7f0c521e146cd81a524fe38e2981d6cb00e224749ad83672ded3afe0388879123a0974b6586d50e8a111c3e686ad0ea60c3c18682a72a7a0f0c75f96f716d25bca75fd6fb142f3bec0e48e7e80e3111c35686d5142e01c418782a7061901c636a8447142e020c03f80710e8a1f3443c891d04ba1a8cab0964b0a3a174475f82a70e565b0a75fc08300e21ab444e92f50611285e36a8745088e1f3443c825d04425b2c50b806d00de3afcab0851d0ba25b0275fc06f00461b543a284470d5a1d4c311830f2d52099a50bc6d50e8a111cb6586ad0ea6188cb668a1700fa0444b0c4a178daa111cb6596cd0c421d143e688790932247412e86ad113a0b543da808902e64c0c17c80992ac2592c99e851d023a04c450b968d2d8a5b747bb94ab1d9d285eab0851d05f25b7cb258a171d7e3da250bd5610a3a592c0ea8a171d9e13247634ebf9f0e3afc7bc8edd1efa0a74262804902061fcc1139586a60705cc36a84472d965b34310874510f2126448e825d0d5a22743a9862305aa0c3c1338395078604ac0ca933d0116027cb7e97012de23e1c7bc8e7f1efe3a84265829d007a03ec98156f183ae3a3c7418e891cda132c14e96f0ae033da40eb8e7cadfb5bf47c396690e525b8a44ec043007e0c3a43cc91d04ba5b2c36a8745088e1f3435687530c461ed4039807b0102021404384b7113a5b3443c968d2c330c3cb0c8266adfb1ed421a889f101a4c2474780fb01615bce7bb8f712cd21ca4b69c6111edd5a363a9874505aa0be404c964b07824cf408e96c5142e52ac7bb8f3307465a32a55c17d2dd252ac21a56c58ea61d141e08f871ed25ba4b464879ad9a0b54b628f871ed20a740c196f305f20264ab0964b1e6a4cf4291851d2da65ba40988f791efa3b743148103009221e2b79d5552da14c0e3c2804726055b16b6681d5142e5554b6256f1807a1e1402380f52605285e3a9874505aa0be4ab0964b07823ae4291851d2da63b3c75e8ec71d860a541ce86290306040c50b8878ad9b1ab43a986230e8a0c34184964b2de5227625b80850102247412e96cb0daa1d1422387cd0d5a0b5444e96db2df2060cb7e830d2de25c040e58f0d1dee3c0414e8101007a5b3428e96eb1e0a5c0c7685701830612dc040807b00e63e1c7ab8f79053a040401e970101824cf428e81291efa3b74b81c70900924b3ab80c0852dff009c0a956e790061e14b7356fd888e097444e96db010a)))) (q (q (ReplayFast.packedGroup 6 0x1b7432c863b28961e22492c7a90b0e2492bc3d62726924dbabb2c6cf0dea13aca02855325d65d4693e852aa6ef1c0c9bb493185964dba34bc4e50d2e23449cd88dd12615d2e04c80c4ad530e14b54812b255a54e41e156a9870a571c132808305525aa29f4c6f10e564fa49ed425f8586097aae4c6fd06765724325424b859209fc12557458d821d8c31657178bc617942cc971589f600cab87c59709f21782971c4ef25c55c2e3319533aa665912adec6df0d72591433195bcae0b0adca0853938dfa55e4142864f2725203e49d8691101d4abe2c892aeae070b0436886b4adef00a401681bcadd31b0c35c8dbcabb7576c38656e5815e10ac80055fd818a026cafe56cd885a0adc1a3929728225b1e4348946a8cf519c99756b3ab724e54a72549586f21084a4a55cb86f2107cae54efb8cc63beab4dc1772e2d4eb632e93acac8f12f400055f789725c529bfc2d126fd538e30f94e2abdb1a6cb664003809a000aad3c17f2b4d506e3d9941aab8705dcb7b559fa6a65d2a418c2b11061502634d9408925f1b8c49740b782f602da9d8c0512761565e1f595ecab2b17acbc3558382fe5c129c6c51d271955f607e970289431314250556d81f25c3a428c28b10a1558e0c296b2aa9f042cb7454438522567a09ac2950269187615895828c371de4a2144778c3611da11ec61d047902a627880a8aa370a2ca8d554b8d72570a9adc69b26b554660e496e4a9930fb4abe548b81e6552a97fc2a72a31324635d8c90a5f31aeca6449138ef6244a485c77b121521be07b83572d3621ba590d5f91641004e0838012a5d7025cb855155832255528a8c1072d8d453e26b896ca28b133497f512580864baa76fc70301ca0d0a76ec3892f5520fe0e990f0902b09b41e94811a736251c3dd480f9576101238ed39f08151c5e344868d2a85070615681c08cf70a9c1314545898e04143f9415f8226031a05bc12502bd004e04b95470e06039a000c04d0026000c000976480d301a403180b710221252245c0532bed1216368872a88e3054c0ac80272e3e0984964423782225dd2061c10b2891019e35486b30ab9017e2388fdf046e030c02f91252916453c26191550972454426291590982454c033806500d212dc2e8807d033244d4bd892f9107e21044228813101221d42429147091615ec2c084fd0e0e5d9c059835720ae022caa7448ba916453c25c91510982454c03285330a96415c04680d0801f003c4074485ac8e12ccbd64471a916453c260915300be11c4892423780be4494a45914f098645542609153046e066489a97a31fbe11c60699156846f030ca45914f098655b48aa40d382261474ab040c3a916453c262915909861e6c8aa405fa916453c02f90af098645542629159096e1e6c5b4405f80be04840cf948b229e13048a9806700ca045c089810d226a3f7c9f6905703ce5d44420822e80bf522c8a784c522b213048a984b700be207440995512916453c25c91510982454c032854b2f4a025482b405f81a644d40e3948b229e12e48a884c522b213048a984b71dbe3b748ab84712286017c7ef958f0a3a1c5c38e857b2e221514acb80c280bf522c8a784c522b2034c89a81c708e2450c155812100ce05241ca9593090a122c25c91510982454c032805f00ba01a425b808f2e8a5654405881510e21fb4bd282372c8e160413191470e0e5ed2238d48b229e130c8aa806708e25c140cd914881a7034cbdb905681a7455ca45914f098645540cc84b922a2015426291590982454c03284b7012a034c044974d00863f7c8a181cd08e220744118813101a5e9405984fd0af511c6a45914f09864554262915900ce12dcb8295632291034e090948b229e130c8aa84b922a213148ac84c122a6019c25b82ab05620a941579143229245148a383a10472034c4118149039a3f7c2e8867b2b1d034e04a805f00ba216440c87ef08e2034abdbd48b229e12e48a884c522b213048a984b70a965542bdac2d506b15e9e0f38fc8aeab1a643548308a9175d548a884bf22b212ec8a984bd22aa12dcbd392d50f36522abd3d75522a212ecbd39152af67043407557a58a66152cbd29056a5730abc95c57a9814e029435a5755af525d52bd8c1e303ea415c2a59428af5f045c2c157ad8e4e4a02baec1132eb9034e0328069096e0c7404a827101a618c429984b4aeab454c2639155096e13248ac97550c1e44d2baac79b2ea95eae1c38032af535ce4bd3c51722ad5e9610080d0af4707240e99125215e455cb909155098612f4263914f22a2454c23c9672af431bd4275979f8d9e1ad2bcec923036e00cabcdc6c709ca141a9d8c18b276151fe3d9947eaf331b3c27594052e0e5e5e0858938af2b138c28357938b861e2cbc8c7370b455e3e99a870eabdb0e0caf6578d8c42187c3a885b52f17133c25a43419026209c068800d02b50ce61a086a9067133b637f87010df233b2bc4c6190dba2432bc3c4ef0da617843a387cca71b1ec428f8099271a5c42bb6d76d0a4d554e2cc85e08a53554c294578592864f5c317577187165dc2adfc6b92b7d5e0e310808509315e060849428aeff0fac979577d8e920f52bbdc46d0e555de61c5846528795dde087977581324b22bb9c7cf0fcd5dc61f983d4aedf1aecadc40a981760b1c054576d8dae4b24298576b88d61e8aaa4d5491179) (q (ReplayFast.packedGroup 6 0x23e41d5591f88a64cbac55c6f50ade62ac93e8526b23b067c2f458b38da662cab4ac3790572095420596950755646e134991984aa10ac86b56abad56077ac8bc3790eee550e22786ed0576550ac8ac591253d644ebd481baacbb0684228965d265d6446ba09326872f18b41cb8788b21f03943819377a6ee1acc19f590d83ce4e22bdec3470dc6198cbde870cb21744941ec590988162aec479590787060fac1e959058fae1a9c93a5903859a0d0ac80d80319ad63fea0285f4b1fb07d484a58fb929a2244ae554f98dde138c48648ef884e23bca7c585189ce6142c7cd29d30e617d2c7bc6a9061963d6368830ab1e709fc1e958f18eaa555c27c85e8b1df250445685a6aa6354c498858ed8ebe17141ef878ab1d70d741855715ae1e5c542f058e984fe5eb2c73c653122551aea75946b2c09639614e95a6b1c71b4418654c786da1b449d282c1298d609e30c9826b1c3194ca7358df8dca19029c8c42705721b249c858dd889e62b2c6dd28b2c6a0a1ac6cd5ef30570e2c21b83eb2efe0f4cb75982a926f24dc09883ef07a9635e21b97a4ae835d042db58d586f2634e15d840aac870a64b2158d188521eeac67c42729f1628621198a0b19b0de4a5495b8ab570b041ae95aab1971ae446854cd95765332aa7c2a12a9d632622696b2b18f042407458c585420dd2c61d2f9262163063a291250781555e1c69556a98f551c18653958d86531a477d39511dd0ebe1d78756b17f16f4268847cb17b17d494e58b98f621644c5c58bb808601041e358b98ee6559ac5bc6f30fad531e1ee84910ebe22ac45694c7258209343c283bf027a16aac5ac5ed089160162489804b16717ac3e658b18dea15bc39558af81ca5012c56c6ed265d62ae2b798752fe962a63d886f725b1629e9ae89251299629610e82193147027c07558a1902224429bcc6f726f15c0e37b9702b13f135c2e8589d8ba211fac4dc61909ce609ac4cc1692ea5625e0dc81b726796256bd49834b1271ebc38092d8b0e715bcc39589188221ad2bfac6cf0ade5fd2c47c56f311b13ac295588b8aca1b84bef5889823e05d4a86580faf52603a7f2c1d91fc924d649a8612b10f582c6f6580daea6137cc0658858df21922a67c6d500e2533ac41c5c30ebe606c331988327ae1cdc4998786b1071d7c2489415303562060b8821cb0ff0b04a6897ad2a8e61fa9a5d7ad04fe4d2ac3fc23f061561f6277852cabaf4b0424895d6b0f7194c6e5477f915a1d943d2861725821244493877f0b4561e63dd88839106251ac3bc38b267606c49df81ad267961ce27586f50d9e154ca02927d30e614aac3ad2eb0aad61ce05d80bd01cd61c6b8880c4b00b24ec46c97dd0b0e25044568943118e6014a79586f8d561d5ac36c1a50bb561ae37d8648b0c7193cc315869834e06845cd5867add656eaae4c2812b91619689283c4b0c71dc41f687a2892b18a424a58618e8e1e8ac2fc1cd1ff561760a38a22b0b71c0c2ac5859836a4ceac2bc17f0b4d61563a487a2b0a7138c46840cd819a0cb23dfc6c70dde1efac28c6ef11a1166e3c3859b2a95613e3279578b09b014c02a864cb0971acc185485984de216441656278dba589ac24c49d0c81611e363984589ca142ac21c1b526d5610611f8286b07f1b7432c87790c7560f6347850ab07756b45905839807200f42d44cd78cb21de43c44ccf999e53ac66b536b87164daa097c12f02ad1fc642d87f084970e3412558378ac65e52c1ad56b03755006a00862ea9ab1dc4a6a58338d1e176ac18c6c50c5560be3bc8638b05b186437388d0b05744941df58298b221d5ac13c6e71219609646c97dcabcb16fcaf258238dc237d2c10c5db0d2a1022492c75f1249607e34a840ab03b1c0c27a86b4b0371244aa558198132070ac0bc28507a560560d297dcb027141488d58118e06154a490c9210e1d603eab581c2b01b020c343580b8d72198c38548e391c61c2a38ec71d2fb960260ee883b10cd601e0d28c4ab00b07342d454b390da22fc193870d04da52cac01c26d30030f741e949258c321de4492459d8ebe1672bffc58709ce176a98cc4e526315ff683e8207227d14a634f86b3061d133629884cd0a515fee021803f060d5fe60d081a717311406280870eafef00ac01781baa11b07d484657f589d614b296bc6cf25ad5fce975821a85cf02bc36582e6a6334c64bee57f1a206408c0e991b4afdf1b2c468513ba276081c83c57eda0e2081c89a57eb83b246d2bf4d07b040e44f2bf3c1f103ea415a82ad0552266081c837505583e207d482a57e5a156081c81d57e39f6e081c7ee443d858a0e1421e8418a6fb1b849be56278cb21c329a4d62726921062bf0c6ff26d14dae9b5936eafbf22fc38755d58ed21244aea97dd8b0e5f62bedd1732356072480d5423a7ae231ca1155c58d7257127edc1d503ae3f6abecc4e50bb55f5eb8880c0afab238c38655d5abaa18babe9c111018d5f46371870ca68700ac9a157cfae2258dabe6d1a121de071c8b857cb832a0552be4c055096200cabe3c2a3050d5f163809368af871a9c2f457c182265dd2aeed5dd0f115efe3288e62af7b238ca7355ab850a56aabddc6591ca15ee6186972906715ede2c385daaf6b0c34b9494d0af630144027821ca9d353a46b357ad86764e3c1a157ab87225bdc9b757a5a52a1aa43eb57a38ef2) (ReplayFast.packedGroup 6 0x157c395869f0aa64c9c613400386ca1d646f985c311ca198432f86e50ef20e543a28743044211bc20e8443077a537c4a18941120a22cc320878b030617f41f08885110e222c45a884b0006127c07880fb02020054494825b1ffd0ffe37b85c311ca193c37287790bf217f43008d7507fe537c4a18945120a1fe43208613093a157c395869f0d9e154c6da43ff8b86239432787790f4a109c2148efb0e560ffc2af89350f153bee36786d1191d23963bc944d12250ffe2fe86e50ef218642e1864f0cbe1984395855f0c2623ac47488e5120a22b493d864126ba0ffc3a085890b16127cad388b728ae16aa6c6c6f706ca1caa6bacc071b1a35d494e80e531fd37b67288aa3154a17f43008ded022a3132714ce292976343a76fc7790d761964b0e4e299be61d643a483eb0fba0f4c1368e1d2976344270ec6bb307e58249884df38ee6387472d8e2118a617fcb058df29c474a742fa98f92ec938863a48da49c3b1dcc3a4860118a636961f593269b47386471486531c41368677d8e229b3f38ac71786631c39205640a983e9b0b0b5c2864d7796ae670a13bcb571b463b7c13b860118112d5e13b8c0916ae18046d24b5784ee30243ee87db1b3e2d5c6c286bb2b6a25143fc8da10b86184c2b2960b1aed671604f942696af089c5ab58e3813e06eac4ed3752f5d56ce1b698e2a6ef50dc14c829b0f113b7e3ec8da49b1f05941f883d494771fd4a3d4a3984aa0eaa13bc277147217f46d24a39b16e62723ccc48109aa56ca13bcd772c1636940b88a39147609dcabd9367095a0e3c1c68d8e84ef582c6d28171147228ec3cc82a304ee4c9c3aa838f0b7a12b46c7c03301c2087c9438d8e8f3328ec51c81152c1636949a98287005200b41c68799261e363e2fc8d8e8f3305c41ea8a3b147212a43cc821d01b60fc4044479982e20f540cb80890212087c0e187b10b224abc3ab87990ba104560b8870301ca4afc10e81151dbe09fc13d93772a424d8c2db80a509521d5419f88f707a94dde0cc808909a2136c2aa4edfaaf64d9c76f84ad059a555a08ac0e50e06045c08a9376b13b367cc4e86bb33856276b058d770fae1a9cc4e927f0bee363ace1c7d91b456276a5d960b0fb61f646d199c3013e084c075808100fa6272ce1d60b1aee15943ed8da1338625143fc8d850b86184c1109880b38756d46c259c1805200b40e159bf811a033acdec2fd046d66ee17b9638a8df186c329946eb373064496f59b789d615bc29359b5818a5d2c1688418b367182c91859b18e365c42ca4d297085a0954ca48940a90b0b2ca42583db07a1c2acd7d745335b4f3ca3d59ab834a611430781dcb35322fc44a58e18d8a6382c60c7533181626e3d4989aa6f31ecc9bc58d18eca634224ac4c509294b663d892d8afd7074cbf557ab859e5eaac0ec7b130394b5e3d892d6b2a71ec4ca954f78ed253dac6fc77b31bd623e367988eb0ef1ab4c3b52c18ed24b02a73c6c529cd187626f861c919b1d8446656fd80765bf2cd3c64f0ca61924731596f86ba65bacd2c07f0d0d4f9e36294e704aa4f9acd1d8a502160872cd0c6c333292386210842518f91a4e46d88e1124e4e6c349840ab33f15bc2a9599d883e330accdc61f0de21cacb88836d2c6d66662f595738da655caa23d44728f5665e3319988b32b1244bca59938bfe2e02cc8c943118e5e52ae0c36d0e56595418654358ca650d4ae092e4a88f194ca23598f81ca4ad2ab9c4452ae55e562b09794b31b17fc6fa598b8d72198caff95d93311585636e86592c29662637085650e15661e36e870aa88f511c9725615ac2a4b92a91d5230f1554b630b952d2bfd543608f950ca6fb1af49be580b8dc21594c0559858bf2383acc1c5f91c894a1694294eab303157c39553298aca4ca2cbfc5650e1d65f636f870ab2f71bacbf759798f62187c37e92d89b9b15946e659778d8e1b045b355f58e56149c32795f4aa6324b449587f524f654c2a61c6f52985614e3639852b2eb1eac37682bb11a165ce3d582b90d7e2342affc75d2bfd533e3d694ceaf6b0b04bda59718eba1b0c316596f85820c22cb6c0e506ba534638194d0b2d70b0437b835f06755f660d297d8b2d312cc2de59678842332acb2d7f709690bee17682fb0d69658e36f86eb185565865eb94eb17bd657e60094eb18114b3616292ccb2bb01f4c9e595b8cb2242a9e9c42931a206849e959598bea17822cdc8b30ebe185c2cd59578e2e519ac55c4eb3155655609e83bea99f1c0ca67459b8b36249aca9c61f3051654621282e6a6474c8ca3d594f828e10841d4594d8ff61012c98c75f092264c2ca5c6bb0f4a1d7c98894a9128625049eb88b30b35652643f83a6b28f5f24326558b885602bc7e845018d3214029ccc70127311406ac5852f09aa1602172c6bd068e140417254a98c2e52a4a3d5945895a1202ca1c393036e1052a83d507128165062e885b8b23b1384c8e58fbb1f65912c9fc7470bc164f60b38231314964ee01681bab2731644c9ac5e9326a4beaae4c2c92b9164de0b39752b26b13bc2fa5933885a519a2cdc75f0cc6166ac98c6632bbe552ac97d68302ae0e4c20a592d89de17ac93a57ef89c65fbaa1ac75f286964ae32c8638b2535ea40e157658ade5d92c93c6b9068e539cc92d3e528215cf604c973cb2470de41d55921889e591247cc25529ce))) (q (ReplayFast.packedGroup 6 0x33e4a2843278df613d43b88747096651ccb0284db28b1033606687710ee65dca066cd831a26344419387711b3637fc06698d71af503363b880030eb2371ca5d87d7114e1b6c0664dc783422df26cdd60b064d360e68983271c421dc4b058c2c9a2734441938e210ee217fc62f877100061b04a3d8943117e662432888a718b134461938e210ee21dcc632960b0bfe381267cd339306d33ae221830699cb1dcc3a388c58bea23125d0d47b00050c9e3b8832731b236ba193c7710ee639ac19387710006399c35c8e2118ce1dcc735875917423494226945b176d2e863b88c670ee21d640018e310ee639ac35c8cd51cc219444a98dd30dba2b9c57187470f72250c49d93d7120a2aec315974509060934bbf9907049609b49a0863d0e7212740b79345090200cc1668ba10572330422180bb2c652e8620581a1176d254e96093cf0f71211e32899868d13048421ec17d25f910cebcd83bd8c16168a193c429176d0336a3d893b1576250c45f89050d8233c45be8df927ea0aec214865108161c3439c831b2681000e3b880030e920fac193874900061dc41de8e5907d60f4c13687dd1ca66364219960b1b36250c6f8886d0dc252ec689844d057603321dec0030ee21d241f583270ee2000c219893b24f663646cd845126ba393c66a83bd1a2510ce3b8800331b2366c70d8df331a22e821dec771000663646cd8e1b1be600545d04327a64e3142001c003064e63646c143278866000c1de8cf91be61d6421e8e1f089e0c9ca93443d80060ef467c82bb086637cc3ac843d1c16582c6ec93111276626c4538e16887b10f40cf87472f861f5a21ec003077a33e415d84331be61dc43ac8b8508521ee44a1893b117e2aec204844f1c3e1f74b0587d71c32376437c8da1331110ce00183bd19f237cc34486bb0d92386465087dd2bde387c6c18777089e4cbc4a687f5064e53f46f9440d928222cc4a189050ef21d643a4863b30061e221dec003077a387c6f9875919aa641c3ee8e1704da387470c43bd9be6000c3ac87450e863354bbf83eb1c2e0ef435d86c70d9238646dc8ca106ca4e94ad6844308de0844a6343bda962360c3bb83bd08a205c461a43bd8dca52c46c19467064f10a45c2423f8dee4b5a001c0031be608fc3bb83270d7656d44a088b30b8617f43009456865b1d249934327864e08fc6f985f900061d643a2832d0de21034a2894b9248e34146728c6d25c60ef2206c23f064e000c3b88747081a18042fe8bdd1b6a33aa206c23f0eee250445992e50c9e55e4001432d8eee17e46888e37065a2504459984f25c90cb6a2898c332f2371a193c23f0c0237cc11f86ed0eee1034997894d0fea56d435d86b70d1a537c3ac94b912a61fe44a788ad12a221b42e195310f164b9414e864f0bf2000c1ca832d31a22e7c9f493db0abe09b4309832703060404a4c432d8eb22a9c14e864f072a10f49f493db0abe09b43098327065a060c0808359008e21c49678847098a10cc0ea85aa887b32b46278d991c6e06d421e440d847e114c11f8df300061d242fe946b125a1fd4a2895b50d763694206546b847e17f43bb85c30006515e3ac87490f16515c1ee9326a8af309c986c7590e8e51aa923c00319ab0fac66a4efb89a60aac3434e4d8d7656d2714c4ef0bd137b629585f49b6b53acb02993732d108fe11f88a7000510366138c192c46313a1bfc5c3128224ec45688b31576103439f873906fe169c97298e50f15365ebee930d28a133563a49816847f08fcc6c8d9c847f2e944948c55000637cc3ac83fd047e641c9e982850576345211fc23f1b3924a60b8977e847f1134c8382851a29005637682bb089e10a492398d0800700540018df331b224a4001801531b2335411f8d9c9aef2314a9f821331fd08fe15d83eb1be61d643a4932718aa113411f4cd58dd21de466a932f08a6113cbbf8171180d33561f58df30eb21d244a687f50f76180466a8429264e301a6bac04d0096637a66ac7490c024c9c57f4b2b8ee21dcc3f34aa7807200f42d54935895a16f2494ce511b2e1ddc376844f265e25343fa98d117390ffe2fd8c54847f4f4c5d2401587fe00542e18df3000624a43bc86e9047e641c3ee826d126a250c4a289050ff2190430985372c1637ba49ad8d1173d08fe1108003002a0ffc49486e90ef20aec2e18df306260e543ac99072efe0fac3ee826d15562a9c11f95b51286250443689051166190431d878b097e19840c183e11116200c07a8101065108fe97c844308de0d9c143823f2dd60efa494c7dd1c990ffe00185c31be61d6435d86e31dbe56d44a1894507d622fc3fc8929044224d41ff870e926b0d141a3846f088632aa494c61307ff1594c4340158b8637cc3ac80151dbe635c6bb4015b1ae1f746cc40039c52000c68a874907d600521deccd531a22caa00ac601264e2f72001ce290b8637cc1ca87591bda1de476f8003156a2ac472a94b106ca641cbbf8d9d04f60ef44a0894511661fe4972878b0c9e197c330801503060f844458ba5045a200a1ded8d11749005637b86130abe1cac34f86cf2c8237242b08df50aa603740b484a9156d000e3ac8df30b863b7c3a483eb000618049938c4e80071d646f985c3320e09b4472864f07d652c437287790ee60e543a486f706ca000c2fe83ff0c0251444a18945120a1fe43208613093a) (q (ReplayFast.packedGroup 6 0xc360825f019a1dc43a385c32b6a25143fc86130bd20294991933f00ee26eca87c5d1255d4cfe3a384ef0bd21dc43a497c902625d041ea5323844e664a974c0cd04be1dcc00192e924fa198c734864f0ca6398c9918e4b267e4f4e9e98e08a8af666c29553d384be1dcc3a485ff1b4a31a299fc7730e8e1d0c98688c4a647097c3b985f729d63822986c6cf0ade666cc4752e98ca6198c7348e630de2669a71fc20f2f01366e2ff8dea9b0b4ba496b4d0badd65dfa573c25f114e388461098d91ae21dcc6ea875919aa339c15d844d27a62dc248ac6630dc60d1ca9d47d38df612cccb482130ab9089611280ad03b9097e300825e864f4abc98784d11229097e71080031b361b0457387d30c62097c3d380cd0c2e636466a8e3f089e0c9c5ff849128a25be44a18c0b27ae231c37894f7258209343279457177e3614caf43279a1617f41938c009c7f366c3e98d0b04be03340018e3f17aa58b4193ce53064d38fe36086310f4e185c24894512df2250c5f093d7118e1bc4a7b92c1049a193ca2b8bbb1b0a65826f4c44f17c92b9e3e9825f019a1ddc001875915ce366c3608de90b8656d4a988943128224ec986878b27ae22b493d8c132bae4e54997873f083a10dc348994d180137a60018d9b019a1ddc37593229b371f4c2fe87710ee61d1c6178c09a9d665a4c4c960495cf1f4c68587730bfa2b9c6179623064d2b9e68587733272067c066825f0bfa1f4c3bb80030eb21b04ada953112764c3493d8abb15f24cbc34886ed1b3610a420447d398121f4c5738de88fa7097c06687d30b8638fa3e9c7d31812033400195fb1bd317f46144c099a16097c066877700061dcc3a2874309ea4a742e18de91c7e51eca23894111666364aff8c0918ae113c5ef970325fa17d271fc0cd00061dcc3ac8c5b2f9e641a6f4c0cd1a164a640cf80030ee637a4066825f0eee000c1ca87590d8251ec3db893b24f62aecc6c932f18121a44204842906fd37a662d86530eee1d643a3950e9a1717e471080cd000637a4685860117b6335462186530dca57d2685cde91c421dcc6248d0b296233546c98e3f08a22b9a6f4d33f1c4203343bb87732c82312430494691bd2253c459930cac8303343bb80032c823884c0198d91809600e710981704bd4cfe710825f019a000cc6c933f30063014c0bc01515f9600e3bb9640a67f3884066877700061dcc3ac8747189238fc22994690ca64cfabe7c26d0ca62392be1d3a107c15be6c0d83b9a79e514212fc25f0c023884c6c8c0284bf180400187732df238845ec825f19aa25041dc8c36adf30334300877700061dcc3a486ed089e4cbc4a687f51b4a097a991d323265d590699194698dda647a99fd469267d2b9e573935cabf7194cafac40d28f5543e99f935d28d312744a785b5116651a2a7ec6f50aa552663a287432b5a5d92a35c44f2b79516617480fd05c54fa611681daa74319ac14a9744a6af5be44174e1989de4a1c93f4e17a94236ca6cdcc0129622f5a6bbc4ad0aa52b9e4a783b99166240c06680030e92639cc01861a85e7222c43a835084bf51ec61e40cd8772366c12f82f30c021dc43ac80030d8210a49fd8e2117c617e462380cd0ee61d143a185fd185a385c94e48ef9aee2314a9f85bd25ae5d9405281af095a4e82179d8d905e50ee612f87711c42180458242f38e92369412f87710c02303212fc7711c32000c6cd86c11c624fa44a188c726ae381ccca8dd3019a23bc66087450bee39244a2883b27ae1d645db825f25c60bcc6d78483085218bc12683eb28b1097e70c87710006366c3608e3127d2250c46393571c0e66546e988ef198217dc7248443019a1b441b6825f0e8a62a4378975507720984143874907a50bce70c877115c62b9c0018d9b0d8238c49f48943118e4d5c70399951ba623bc66085f71c922edc0668745315213bc4a2883b0da24b8c96b8daf058e10a41f5945904c20bcc29585770aea03ac04485ff258a319aa2cc44312120efc055946aa6af4fa44a2883b12864f5c0668e190ee223bc66086d11b36000c36087730eb21d1437a94590ade13ac9ab8daf06da110c24295f50c9e18ac3168483049a623c0558bb70bde10a41f583bf28d704f40ef945f833e57c2a2cc0cd0dea4fa44a188c727ae38643b888ef1982366c71880030d82374c24894f725820934327945786da110c24289090abe02ac28753e99c321dc46cd8e3100064ce636095b491df1d246d28e190ee2319c47785fb1c9123be9f498d9033e38643b88c671b36033499c8dd30d9e38c43a287431b5e23bc226977f1a4a04c437b9912a7d338643b893391ba613bc3a385e8a70b113420453398ee23864718800309fa366c36087730eb210cca288e491286231ccca98bd1c0d4bf63b886cf0e8a1d0cbd0856f09d64bf437a9907267249f49c2988f2f9e1caa99cd907048a155c05098d905a54bf637a83650e56641c9c283350aad361646384e31b0a65ea923c4b332d251cca87816f26bd4906057902c92a7138434f86c10922254c283864f330110cea3d8941115a250c4638587092210ca729d8732ec9366e3b887731b3639ac70cc7dd0199385e27a85f52e065d926f9c587092216a26ecd24123d5371e3a385bc9b371dc43b98e210c0231926c1c4290342519c39c945e9a27194462c4d11886e57ea67cc6b90922) (ReplayFast.packedGroup 6 0x49e04d8773024e1dccc6c8d890136033400187712976340415d86ef0fba229c7158d9f1c4a1ae4cc4877904be245ccc58639313616fc24e96071c25097e481891b3312049eb058de08137026c12f81271a0663646c580030ee638cc5c786c10eb21d246d28deb187d049e04d825f00061dcc71986c1024e1d640668ceb171e365c9fb894327ae18ac4828cd5320e389c1368779081a18fc37385509b2f10a42188d8b2bde328a675c4fd04be1dcc04d80cd0ee21d1c67585611bc662f470a85fb187e36d4713877904be026c3ac80cd024e1dcc71993fd128222cc675860b0f0d186e1ee861a99d7000c3ac825f0ee6026c71993fd1286231c27e86c10e8e33acc22850b1c2a1384cac4ceb8ee6049c6cb84fd19d617d471187250e5249b2711d2250e4648b2675c0ab019a049c001875904be1dcc04d8e3327fa250c9eb9971049a0d146754d978006097c3b9809b1c661b0409380cd0eb238b49fe856712864f5c46388bf32e21c4cc1e824d068a02ac675c2db19d6328a595c4d3096929d63bc8a7495cf07dc0ee4a758dd218e24a9c2b7034210949c2409b81362caa2e2c5c530ae1e4204dc1270006254c16b800312a6026c12f80cd15ce372c4ddc779288d254e3b9825f019a1d640018127013637541dad2c127ae24cc2e192e50e6e508204dc25f0ee6026c1da856f27a51dfe12082d28773068420543b584be1dcc710809b18d2254c24183b50d661b3c3a287430a5656bc2ff94051c11026e06683b912a6120c2e18003091e00f41da86b30d9e3884093825f0ee20e543ac87470e8a1d0c360877f2b6a250c4a0893b128a4f5c45688b315761fe497287910e6e1ce49d085a702fe26ec295809b2b5e0bd423292c901e25c64be1888b1006011c4c789bd044e41e24ddc41d0d660ad42af856f0c2617a4991819f0822102c6084953824e000c3ac89530d8254acada4953819a170c1dc83b51c42049c12f80030ee61d644a98cc3306223ec9eb88d512665e44972495398d20b042ff8e231c110ee6093825f00061dcc3ac89531c961b041dc825f0ee6254c72583b51c42049c06680030eb21dfc2418c4b1c961acc354841d27ee250445992e50ef239046cd856f311e12cc17a987492a7388412f89530bee515a4a9c953076a1dcc2f786cf2fea0bd4c5549539c4217dc4a994991ca5254e093825f019a000c3b987590efe3822406c7792c2d0ed61da87450e865e84093825f019a000c3b9875927a61dfe2e186c12b6a250c4a093d7115a22ccba292e50f22093439b83dd32aa169a29dc6c1077366b431543b58e8a1d0cbd0825f0ee64f4c0018127083a4fdc4a088b30e8a1d0cbd08e2104be03349728779076a4b5c3788dfd0bfe31721dac127019a1d64001841d27ee250445985c30f2222b497287370b4e05fc3bc86c112864f5c315848f0e8a1d0cbd08e2104be0ee43a186cf0e8a1bc435a84f10006033420e93f712864f5c0938759128222cc3c893a10d8218ac241974500761dc43b983950bde0ed439185312b5e110c1f092c9111a03c4b8c87ff008e42a21dac6f1076a049c3a4864924de16c41ea43b99bfa17dc72042d787724b02093c0cd0006198c12f812725d226ec6e786531cbe38b4360864f28a2250c46394eb332a380a093c9530bee000c4dd8759019a097c974895325fa2b9c1ca81270c9e53ac6f141278d821e9433586690c9e185c2c3849128a2365c4a18941300a4f5c46388ad29ee1dfcbcd94f31be6168cc1c812701fe023c0c0902d0292208ca75880d14ea02c429d82d72fdd4bf633586530cd20e546e58ac9158a389c816c4910b0e1b04a288d9712862504c0293d7118e22b43bf979b29e637cc2d1812701fe0604a0f49539376000c97486c1019a194c12f877312a6372c7208e272b6a250c4639995317a37f26f5c44d28b5254e32789bb15ce4f6c00192e90d82097c066877312a63854a508943118e40b46f185612f2a18a46f586d10e3e44942fa9200a05b26ec6724deb8ee6033497489bb15ce097ca50893b0de2193c324927d27b6000c36087a50c2e17d45c78deb1946449405792fd205a18a480352fd8e8a1d0cc384deb8de2110c1b68485099e53ac6f195c1056a0b04a7c8d0292a74ba44dd8ae7019a000c36095b512821d644598491115a5e4c9ca841d1286231ccca86f10c9e097c3b9874708c6254c2fa94eb0bc237aa4ddc9bb0006033432986630c9e097c97e857f1c8e17dc99f52fd8d9e26ec00192e90d820334329864f04be1d643a28743261a390471385c30b0e56d44a088ad0b4617dc2418dfd0dea15bcbd0988f0e560bbc97e530d9376193c12f8749261a53ac6d28deb0bfe312a986c64f0de2192493e825f0e921d0c2fb930d1b4a515e2fd8c309377515c00180cd0ca6097c4dd8749175a089c6d28c5ca8af13bc3a385e9019a000c331825f0ca626ec72f86cf1c4e13bc97486c10c9e067c2e195b5128a1fe441d86130abe2eb4a2b81b504ee10a40ee80ab0a5649f498754578d9e1d143a18c5d0bfe37f437a97990e5526ee32787710ee626ec32486f10fcd26ee4dd825f019a000c33194571c42318aa2bc0cd0006198c12f864f0bfe4cfea758e02937749f4277864f0e861b3ca2b864f27b613bc3a186cf25da091402a92e904be157c2ba856f096226ec5478de31c3217fc61f49bb89de))))) (q (q (q (ReplayFast.packedGroup 6 0x15442c885ff1c064a7460485eb1cbe373c627c779286926c66bc84f5264a180463084f5264a4a742f58c1d253206dc4d781b913624cf461c85911cce154460487770afe50d46274e678ede4a7a6bccd630c0217f46154a39948234746bc8a389cbb014402a85bc9473399c4d88e5d0bfa30ac94c81b9135e06dc99e8b03033e64543ac80031bfe2fdc4a08945085e22b443f883b1872313c0a381db0c1a57bc2d38bc90e7e28e2733c6011cbb318c56c8add0bfe380c94c819f036e06e45d9933d044e1644af7929f1cba32f43ac800325fa359c4a2883b03b6051c7164e5d886210bc65e94791acd392e2c88efa9af329046b1c38b2c05290668e8dab147e29046b18da90c0217f46058d790b2213d494c81b30fa62d6413b8e4b1cba250c482930f093a12b4c6f955704da4d9a72ed4df1b0d392e494949c9bdf16fc9574da788c60c2a6ccc491248135be1c687569ac734746d586010bfa302c2c88d79253206cc51f8a412ca61ec46b1876f0eae392c9874d638b2235e427a92990fa609dc3bd8d87325a35bc2a894351b31347668e8d632c16369c2ff8def0fb238026f7d60b1b4e17fc72e947b1bdd39766d38e652c1617fc5bd82270fae1aa40cf89451076582c6ee8b7b31b24a5469e841d28d9390e30591bc9b4f1f5c36d86a91cca52ec6d34dffa8f6313a6d3cb0317c2582ca1c8da71bfe30e44538c570c322c0c0cf87db0fb251c42a88c6117ee52dcb4187790b861e9421794af028e25044a2904510fe233441d843908c61cfc0ef8bc92a2641026ffd60b1856229c62b83230a821f6c3ec94710aa231845fb8779295e58243204da7985650e46d385410a7a30e458187db28e215445fb96830b86051c884910d2216133cb8c85809b4f30e4581947117ee5a0c0a390469ac73474605960b0bfe35e268ed8431a3a582c6bc4d1d8fb614cca5d8cbba61e4abc26885d12e3264f25d7c0552ebd2b3e5678c470c023922567c5f9159b17ec63345518aa2369c9a88e43159e2b34b148bae98bf1b543e64baf98be18042ff93951ccd15465d793a10aa2399c9a88e43159e2b342fe86011bfe317c27a92991cba067cb29894d11224f4c9c28cbb299e347494683791ac54f4e2a88e670c02317c2fe8dff159e2b349e953f585325a1a6b1d8b91ac539769a88e430b2215447338acf159a13d494c87d31cba4d749e9c44f022a34729d0c7e70aa315440cf93511c86399693f86a70fad15469a88e430b2252ec68e82bb0aa239929a8d3510bee4e56b058dfea70b1094a4353518bf2399a195d1450b750c96195869106494cfe21382b9089e4c8e3768de0a61b5364a29530b8d9264ca97ec6c908621ee2974c26d07b139963ec8d631cca0de421187671022102a960c1d3203949be275985aa4af17f43008c2c92431af4371834712420b9a854c379028e40b6b55840a864f0c9cca9927f09f663c26f2c003088a0e0c6f24efb8f6261bc2f44e4b895a555a71ec4f701c21572712c421034a5222711c6173195388630b86c126a24fda3fdc7fb0815385e15d93848a1f044c96a45098a1e1a2c2844deb8c3e1a0a6f2c3eb078137869858de10e6655026f0d32f0e5a4c2a6edc6bb0f7136d636187630f7136960cf98d29b3f0aac1324d9787220b3c9b74d898716000c1f58437078135ce3b3842b29f6051c4a0887f0759345ea3a929699f713e42404ceb8eda051c1d54ce98d8e514a672c099006533563d89828992b0cec1b1816907e20f625d0c16f07b5203e44a890531bd1c5e38b9957101e1ee253ac219013e0872426c003008601041e248218c9a3bec3254551800615423b9c38300060facbbf99072d3a5bac22198648aa31f5c35195ce86ff183c92b412790421fb402d8148819b13acccf409b85260d44439884d1002002412b4003974229d464a837f0136582c06681270b86000c3b98551320e09b42ff8dfb1c021de4c1f944b2bfd3256453809a86ff026c4538003019a049c99c8943117e26ec360809b2c160e543ac94bb0fae1a9c37998d716ae325493f819f06fe33b4ccb8d1686ff11341bf4c959bca665c71e4a759c42033409385c30136000c3b98a75192a1f5c37986f918c2316c3bc998a992b1dcc00180cd0136049c53a86c1267226ec4a188bf0fba665c4538c5694eb582c4538a7486ff0aec9fa837e8cd3123c334862a9743049c04d80cd00061dcc2fd85f7114e582c7108a75985e26ec6144a3b8fba31823b8d60b0bee3772093c09b0fba388467581271bba17fc61c45518fba026a093c1272976026a093c003019a63640938a3b01361544b058d728aa3000c0668127174228ec33186c101361dc43a38c9528f6250c9eb8905117e552c66a870b0ace33844538dbb0aa229d264acc950ee6000c0668127174228ec33186c10f4a185c3b887470dae17bca3d894327ae22fcaa5848319aa1c2c2af852709c213ac46882bb19d132563ac8003019a049c51d809b192a582c6744c95922a582c64a4cd58dba1b8c67d8ce919ee36d42fd8bd89477198c3608a3a9743049c06680030cc61b0466a8ba1128622fccc44ba19742049a51dca3b3311335609380cd0006198c3608cd509fa33946748e170ace1b8cb064cebac16026a66ac127019a000c331809b28f6250c9eb89052a961544b0588a719d229d46ed4a3b9476246212fc4291705) (ReplayFast.packedGroup 6 0x2ac0f0813d25420f142218d9e9d771ab420e8429252a367240ac75b0ea6376c4a1890510290bce2df95310c3e0bcc6ad8ba5085e3aec1f9867d08be3e1a75dc2f3174a16fca9880d70ea6544c6ad842f0ece187c72886dd156a2ac435d8e1f028e1ee47678ec31d7a250c33e967b0986061c45f877d1d720a54385856b26090bce2df95310f6a035c3a287632b821f9c3be83f3260e59b494d8ebb2b620bcc20e9745279e376a75dc7b50b7e54c43f383f30e8a4c1cb36929b296e59243b180d70d761d4c30f8d611a9a1b74ada894327ae22fc993862b0e1608d42d086111d690bceb36929b0b7e1d4c30f825304aa56c4231846507a6593c15293532ac61a0418984dd05e60e84b6942f39d7a3aec1f3810105e557063a996512a830f241e9553181ae1d143279307290d54ae3a98d4d2cd6544e94d83d4aa0f0de421183a6a9d33aec2d08f58a9ab0a949a954b78c3e5266040807f0d012cae30f8621165552263b1953aa90f187ca4386630ca23982a43c61f2f763962a26c75306620f4a9f3c62305ee2b76153826495b71a8c356966d04220cfa56bd6b51f6121b612a8cbc8c7b3d143148f9c8a5b1aac34d862109aa14b424d40d79caa187c72f86ad0d36188ca5b80d7252a36ac31e886d15ae0fbc1f58add04ce521a56bce5515ae2b6c30f8e5f27ce3da478c8f571f0e0a740c181010ca6195498253e7a7ce359c20f8423197a01c473453e79caa187c72f93e70ca615443f09498a7cf0e547958f771ece060c14c810125ba222c43a8359084a2eca436c86d0d5a035c94a8dab1caa187c72f87530c461d141b0835d04ca32f456e83c11ace107c9f0486d8d5a035c94a8dab1caa187c72f87530c4621b465e8add221b59341e94add87ba0fcc1f585511ace1d74329841f06f24f9a436c63d0d5a035c94a8dab1caa187c72f875300e20d9c734935307a6641c1f98d670aa2108c3298f868c7b1ab406b92951b5652dc3a9861f0cfa0fcca6a83d308de0a941ae935281af187c06b867d07e652dc3a983d3054a1e6c34084dd2d81035e20e8e5515ae2b6c30f8e5f0ea6035c1ee83f307d6522422d85512ca2359c3bc875d0ca63d1c1298f6704aa040465e94e100e236ac5d98e6906f21b043dc910d128625040a193d711664b3c31584c30f19035e43680d72782318ca5b8e5515ba2b6430f8e5f0ea60f542e685510ca63cac31e8f94a7831d4c993486da96e395456e8ad90c3e397c3a987450f4615443298f2b07aa3e5431e932718c518f60f981e91d623c34192c1312d85035e56e8ad90d461d4c3118621064a5bbc9a983d5031e02241b180d702de00ca194c5b10aa50c9620e82890b7e52dc72a8ad715b6187c72f875307a609b413d829f05423484374944d0aa21f8473486c10ec64fdc4a193d710da241431e865506520c944b6965886533954787862912da3c7a192c183260a0f9c11480f5020222141928329100e0aec22b463d9eee3cac7b3862b0c7a060c08093c0a89b1de43ae8653289a18eaa5bc465296d5366084833ea9ab193c72a8623197a367c36294d51ace1dacad88379083e04f447c54b784425224a5b85510d5a4a546d58e550ea61f842368e6907aa0f4ca5f8cbd224a63042138f3504aa359aa5fc6ad0d36188c18491cb04ce5baca1754b78d5a4a546d58e550c3e397c3a9877d0ca619f47c3949900e232f420f83d33182359aa4cd4bf1cd1522672a861f1cbe1ab434d83f307d619f42a896511ace194c7a38f2b04aa11742339487861232f2a3aceb11f2a0c7c7b35471873e0e848f8546dae32516e26d8580a89761744c65447a9d238b2a1ac2b7324d507e26e8deaa81f2edc6b481471c61502e6b48d5b0ca635829dfcbb7174a194c5d653a19ad62ee40a38e32a6f738b471886631c3d4dc637b932aa5fb4dc41c5937b25fa4e840d6934d30ee503c141838b277e506494f81712f92371a9e9c4db0ba14ea626d93a8a743503c9bd82a308be636a9cad19323420b6c7fd5385828e2eb29a8c031050612d29a6c97726334a2c942c45f26f525de00e940f26f60a8c1ee838b2c060a1c45395ef07e624a44bb89e913e6280c4fd89c1250a4c6450052858eee1d8494b8603128227bc459928492ef24a49bd83f32bde0074a0782a3050e229c1ee838b2c0625dc4e889e312c2270c4ed87610eee4c644ef842f0f76250430188b3139a57943c5497792524deca0782a300ee01d403d897712fa4c647c0c989085628824bec42d086225a24bbc2b712520074a07937b05460a1c4539353269a067c1c596032632502c7c08a9f14462bac94b893b11b225f494f89770b0a60ca4bec17112f94c669bd83f3003a503c151828700ea01ec0b887e308d61a1c9a84f818dda1e9c15b897692fb0074151828700ea11ac6e384b3314925de9bd846b08be4d340cf838b2c064a5435086b30bde010401f80452fe214bc7c0898912fa25ec4bb997726314d46a7598a4a69b4dec1c592fd82e2105422e8218a483170c3c5510daa0e1ee2884d5570ead4106363875b0cb258349fe4e678eb63b7a725c5912c4135e62c885bc9a3b1bd402a804f09d64d32688c4d109b6154a604d70f250e5c5a520c42f295e220e44183aa94730e1468849b19a3a290451c89b115ba2b64734962915b22b742c88c090ede0e2c94f98971c9530266318e551c5a)) (q (ReplayFast.packedGroup 6 0x1f9439182871bd60cfc26f8097006604c40b596bd2d32071c0f48b089d8359b494d8f371ed60e847604ef98d461d4c34d872b0fca59c46f54ae18ea6035c570846e956b1d4caa08ab51beb1d4c3a296a307852ad63a98443156344941e946618e8a1c8c3d1459d81ae1f942ce44978a32125a32acf2f0c523d222cec59d0c9e035c35187530d3619546fa872b1df2198426d93c118aa2ac455b818f07a92ac62b9998c8cc3193c34d80d70d4637d439587510cc2133c2da46619df2193c34d80d70d4637d439586551cb22acc2ce86610f0a5a149d8860d1e29198606b864f0d361a8c3958f610cc23e3c55b46618c3e3944330865f156a2ac406b87070ea605cc7ca8f25020250dc1898ada9f2b1d4cb374f8f9ee2187c72886610cbe2ad455880d70e0e03c408b81130aee3c947448dc903065a1c7c780af27113be632a8e590b3a1d4c04380830ba2387c2e193271df13e3e0fb8f8e9df331545d2949b044e3c926fac59d15ca035a32ac59d01ae1954572c75315c30dc41b28adba6a60f4a32ac61f0b3a2b6c32780d70d461a6c395855f0caa16fca3d89450ff24f04572865318ce2b843094ae58c3e184c62e8ae1844e4efa32ac0d70c9e1a6c351872b0c4237d426a84970a2e1464b4b861f1cc22b8457286570caa3dcc7458fad1ec6061c07e93049beb035c327869b0d461cac6fa856f2f1937d606b864f0d361a8c395855f0c3e37d4356869b0c3e38c499c894327ae231c24894f70a123db47ac8f9b049a02ac16d8785061633026fad87b1ba5167656d84690b3a37d434d86ad0c3e188c1f783eb08be099ca0583091d7610b49f04ebb9982194c65c4615a52e56e4644459d81ae1f942348adb0c3e394472c87790d360f743d286ad0c2a188c1f783eb08be099ca05929506123674659842306f24a5c4a0859d1c3d38c671386531c6137d63f280d695b7035c72d861f1cc6194c3f28e6a86535a2c7874229adc63c620a0c6ad0d360c2c1af836926a5035e30f80d7028208a4a4387e104c35efc72d42298652098411483950ea60f541e983c9253659aa130c22906521d4c13083d2902b0e04661841f1e6909861ca967b065259b430f867d02820a943f0879b0d02137494d95b108ca593c9d096bc845308a4130881493172b6c11a426186521d4cb36874504c25bac1e14261acda1d4c31187450886367c13048158c3e19f40a087e11ad508a619493b50ea608a440a84451696262c2308f2b07aa52fcac3498b8c4620540388229088a09a47a38c7d01ae1a8c3568f67068e0b6c6668e8f25d60cfa40ac2290282035c35186ad1ad6110c66188151ece0d1c693833b067e44949758f4705b63a3a40ac3290ea61d149f383d504c35bac1e24229865205043a9861f0c461d1440a8d6b0782262c130822906ba57a2114c1410d5a4a546d88f8706524ed4af6822893170ca43a9898a95db0d1c69348159f0e1ab494a83290ea601c440a898bb1820f4a40ac0711a6623845a543298282035c30f83f307d6594433e94871e8e0ca46b5807118fa117c7c382d908d23d9a194c45f0c3e0fcc33e80d7290e0facb288f4702821ab494a8f872a2e0ca423492db1f2a3d9c78682d9080232221c0ce5b04aa330a194cf870d5a1a6c038830f15da36c4b2582299f2a10047864141865220543cd80d71bea0e04194966d296e592432788150efa4ed40a086bb0c3e3dc477c82351e4a060c75d8bad131e262c58486dd045251bc385870d0ad24e9aa37c9190fea4ce45c74ebb846a3c943b186bb0c3e089ca3d8c5d12861b749eb88bf2a7618ac14c8eba9df31d4c30f81e327ba05ac7c782a526a61a04189807b09ba116499e8fa5114a022c06f856b1032033c7564ebb8c3e08d4792822b044e08b41f389bd18ba222c36e97610e1537d61c08329296e592440a8141174a4f0462a8235044e1e6c7924329902a1d149838329158f5baca899514927f060c116930486530e043a983d501ae0e0440a893f28de1d1498381410d761a8c3558ac71d761ef44a287f92782315411386130abe15941948df4958f035c1c08815127e51bc3a293070efa4ed40a0861f0ca219943338ac515922b1ca3d89450ff2549462e816b267a54ac115822d260a3af40e381d31df2026473e552b8d461aac30f86130abe15946fe80e10ab1549635186ab0c3e089c309855f0aca0ca46fe546f8c3e2eb43288ba4927f1d143a9946f174a59b4b75893f16965504b35546fa76a1d4ca378f2b07aa52fcb758ecea97f188c31081c703a63c347478099026200fc019546f8d5a1d4c232846d252a3e1c1ea83d3086210a4a5f8c88902b1ed43f343818f6a07861f987e68283035c30f85bf2a620784241814107ba0fcc1f5867d0702064c767845f08d63e1c0ea8f2a87031aec30f8bb7175a2e943ad946e8283558c0f085bf2a62035c30f86230c421d14ba1896d260e3ddc04280872a4a061c0ac82672cd63b3c7a3952b1ac2356c5a58d69052a05043bc8e1d102a0f84ca5823908520e04442556383c21d4c31187452a265bac4b683c50786021c179c44304c907862df95310ea61d1417983eb03c224fcb75951387d659b2950c6dd0dc237f20f0c2f307d616fca9880d70d761aac3a9869b0c3e188c3a28e51174a1b7475d88151cb24c1c3de8943128a22fc41d870b0abe159c3088dc90a56) (q (ReplayFast.packedGroup 6 0x187c31084b700ca0634a0f8f9f2b8212fc77095fb1f2e20b425a88190a66152ca948ea4831b044c01f8f9b27c25a1425e8f9f031a3e5c15892d288bb119c7ac845d2ab2214609095ed103e073c0a483950746594479c445d832e0344089803f2bda212c0c081751f363b8426d92e127623d241548f3908ba3de416c885086ab3c0409095ed103e3c7cb5b817d02920e54b288f3907463de41aa879d88b63d621aacf1f02fa3c0401c81011002205c1aa8ea52f4e0c7c7c443559e3e00fc068813d0ea21d4c3118621009e025c019813b031a18347cd84db2c050346af6884b00723e6459583551e924c240688f5908d63c7c0be879d1f11580e3cf85d08f3b0a34025831b0f3a50daaacc45d1ef1550631182d505b654e479c40d1abea556475296031d060234af6884b06aa3d24984804b16563e64404803902fa55040e98f392ece0a2c400881701a207cc7c440d18ac20342b01c45b0c464bfc79c83551e9257b4425881f1ef20e8c42882d52c6e02647808121039e05240be95f588ce3c7aaacd5ed10960d547a49309103e013c1568f3908ce3c7c0be9559007e025c99e811d017e3de41d181d5029155661aa8f492bda212c98482ad1e723a0caac956388b63de2156c04f055a57b440486230086594413292ff07620e5416a8e831ef20764a7a94a302ea3c041928ee0aab30b7c42853099f32188c08280f901fe3d647528e83017e4bfcab18f791e720b54428435596563e64151935306aa041407c8f5906623a92595c4b72be90d561aa83cf1dc205d47c495d70072200c416815d03de11ac78f435585464d4c1898f89079e3b843119559105e20b443b881906aa3d641988ea5040a66fc06a8e830a6614e497f8f971e722cac14b8f9e86ab0a8c9a983130c3e188c149829b1e723e7c98482650cfa0b543838354abdb20a4af69559879e5562afdcee10c3e188425b95f52d0a507c7cf84bf1f2e12d42a58ea5040e0572a0fc2b10f42507aafac61f1f32131c44f8f9b0f425c4a3cec61f0e0e1c247cf879d0cf957b67a488552bda3e7c14895f504de08e4b648f38abeb3e2418d84691eb157b63a8861f0f3a5c4caf4c4d309be16d2aaccee102ea5562af2c04b05221ff2aebc04b00923d241e78ee0ab9f194c7cf55c1a7c212fcacbc5b11f2d54f63a9874527ce0f0ca9e55878efa10d630f84348c7f12dc31f889eaac7025cb1b40bf812e02fa157c2af0e4a1a02aa0d3e70b3a3de416a81d7016154c607a81011d393a4e32986510aa1079ea9881e503ce3a4a9e4c1c727113e3638693351bb53c6e7c68f1aa7574f2402986a30d5a4eac9e4c753279154c676981f91d2d54ae02086230c42027c0958032aa4b1aec3608e54aa2761a4c038b08a9d30ae4ca654bfa90e35ac69984291695521ea43842f084236c2a43cbb908462d7a9b8d3711b6266746b554759db23bb431b8ee29ed33da478a81d52e02592c75e5445a88a3c82a37c6212ce5511678886371e554fc636087632f0a51ea9f0c4c509963e6a79dcf970c523cea9e5ce831d12168473753c99f1e24c29e0d6771d694c561d981929f2b18a47a1432986523caa7c7c1ad03624cf27b5d4e91ec121b672a886d1acd050630f84dd2889035e06b87e302813ace26f863e876b1da41da4ab5956a074c0e48eb28c7f0abc6f5459d8c462b721c0cf1305b23c620a0c14107020ac406b86ad0c3e0fcc1f58683283e594426f845f262a4a542ce937108be11ac114459d82820fac6b5965101ae1ab498a92950c7d0e060a0859d07023e3c1f5845f1ed63e1a7c7c1410b3a1ab47c783eb08be3e1c94a93709f1f050406b86ad0d360fac1b6845f2ca20c221c0c14108be05042ce80d70d5a1d4c7c38f8f2ca23d1c7ca969f08324c549b883811ad54dc69b893caa62b1ab434d9314a6e310b42138d329f2b16740a096511e8e3e1c356869b1d1e0c3c16f8cc318fa4a549e44f8f87d605027b5d6512a2e35aa797ce751e260b6c7874ef984ca0ec41864ef7854a0a1a760cef31dee0b6c7394ae19e1e3c541ce8f18956b4fc475a481589be37aa373c2a126a5171e040807f1bd505060a0846501ae2b942e38ab50d5a1d4c34d874507824a541848d6b0c7f20546d845c782822ad42ce80d70d5a1d4c34d861f0c461d141ea83d303161f9423283c106124a6cad88c7d169610c47c382a5050e1a0c040898a82832ad49da859d01ae1ab43a9861f0c462b840a082d515ca171c1ca844b26760f541e98131253659ac39182a51df20a1c03d808126e261dc99e80e32851171e55a87530e8a171cb5183c48c770a5414c8f308b8f050416a8ae1276a167406b86a30d5a1d4c511844b26760f541e98131267a027c2e3833f199a4d4c15294748b8f187c3118f2e82832b8455a859d0e8a0504760841d1ed6187c65c8cb301ae1d4c1e9826d0ec61b043f293f71982250c4a0877927ae241445987870f1218ac31f863b0b8e061cbe184730dce221445ac8b5093d3dae06b861f0e8a565c6ad8d610fca35a44dd8d4c9d8335acacb8cc282832ad42ce83951ed605047604f6b872a4ed406b86ad0ea6187c311933b2bde0f541e9813113c64a6c99e966b013e0a941438f3786ca4dc2797c37106ca0a1a0a0c75307a60f541ca8ae1156a4ed42ce80d70d461ab430f86230c42112c94d836d028259acb27803f054a) (ReplayFast.packedGroup 6 0x1a8c35586210e8a39d401b8ab501e607448a78f271e323c94a37927d262a473479185571e42126cba18f150f4614e427e8f2b030e1e142b644979d4a003424b852d12da5bac064821f26e914b6006852d1e0e0034a37914f1d920734744860b1d0d3b26006946f229e3b1c3058ec89e0f0034296800d28de3c148a7860b1e0d3c7e351869b2ef5125e00684970c42453cb6a8f019f4e182c7d644978c42135424b4ea59d4a0d4c3a8861f001a1a8c35580c901325d742ac8ee1a28a16f2761c44f01ad3a960068ea50a5b14b44b64ea58192003435186ab28de1564006914f0c3e45143a885b48a771d8c29d4e83801a3a0c8a796c086a7014409883529d0751bc7934ce589aa25b25b4c19904692cae08782348caf1884ba1456d8c3e37e46f886510cae15b24c5c20d0469222602794bc90a31f2c2fa48458a3a17d2421c4db16d120ae094933c90335bfc964479d8e4619f20c6c7532995034628e815e80231d1423287cc801b3e740068ec300220344b908f9b0c1a3c7c0c88117046a0834b4240d180221d443a987451df606343a987450ea23bec008800d1d8603440ca84db055a1742068c0ab001a3b0c3a88f9b0c1a3c7c06885b687cb020caaa4355809e54aa156c7e10bdd06362f6851d1d0500467cc800d1d861d443a987450c1e182c78f8f9b2e423bec00840d1832201040288129282e0844012c10904690046355869b2b4617bc2f6802700e214aca4f92c8801b009400682ad1d06004478f96b71f3a034c3078f988023063406887530022095ea4d825707a500467c482ad1d0600440c68f5901a23db40bf875303c60f4c1ea92dd04b608444428f011d4a204c07b831f1f910ab60688025001a06340e68f0103a63c7cb77825b8ea6095cb58949a84af1a8c356935329b21d4cb37898a831b0094006818d1d06074c0ec8f1f08c23de20c6c46d004a003478f96b703aa66f47bc402581a23db409e8299052a3d64a9e8f38801b0344006966c802303447b68623072a0e841cf8f391ef20c04134400d804a3e640688f6d02fe04f401c87530c3e1d140288355031a222c411879d055a3a9402387fd1096003479c83c50742560c0a48f01023a004412b825b06a63a0c16d8f5916860f94ac395ce86a7188c310803f19c900360128f990f3a00e41aa80d11eda05fc1568ea5008e1ff4404818d1046014409e86a30d5a1a6c3118621008654f47ac8353072a052408e800d024200cc78080991d0602c416a8d9f224a3e7c3958f49067a1c2418e8b2e86a7034409e953d1eb2011c7b6817f0072188c1e4967b04d23d247cf82d506a50ab60128f990f3a0634411835500a203447b6817f0072188c40c8f5910563ce402183251e0204840a48395073e0f24b3d82691ef23d247cf82d5060257947418809055920ae0c6882310323d640128f990f3a0d5402880d11eda05fc01c83a12b060524780800700220c943fe803f10963a0c16d8256903303447b6813d2a7a3ce4ac18f0104265134061479d820a040c7ac846d1e3d06360128f99109e063408280f926123d647528f4909770a841989352831b00e40128f9906aa03447b6817f1006012c7a4800701a23db40c683c91e720e844b54355898e12ecacb8f9a831b0e54ad34025831a3c0409080d11eda00941ca83552b4d00960c68f01024203447b6817f004a0524412888d06aa0f82156c08f01fa02c2012c18d1e0203447b6835502fe04f401c87510ea61d2c30f86230c421d141d0839f1e723de4021953d04ce59ec012826907920c047ac80871f3e0b547a48e8301fa012ca51880b100255fcae08f972d1e50720c6c0d11eda063478f82ad073e11947bc42ad81a204f43a98745055a3a0c3ce8f39078a20647bc935b05be2c2a40cc0d1027a1d4c3a2879d078a0ab40c68f1f08c23ce474186ad0d363d6418582db16151e760c68f1f01a21d4cb58879d1d4a063478f882b1dc22064c44482b822e207e0c58234903308147c4479d81a2010c7b6817f009e027c192933d1dc20474aae8148831b03447b6817f027a063408080fb01ea3d647418ea52a7a00fccde804f064a56c477081f12a190d5630f8289053a0a647cf8f590e4e1374340418d81a23db40bf879d01a23db4421884510ea063479c8819072a0d5240cc0d11eda04f4a9e8f59053205fc01c861f0c461884b3d82690792099c7cf82d51e92021cabf83511f2e0c7425a854b1d490d560688f6d027a063479c953d1eb20a64421888902fe0f820c6c843111205060bf975681a3187c068818d1eb211ac78f817d02822064421835525963e7a40cc1010f3b08bc0fb8f8888bb1b0cae94355831a3d6414d846b1e3e04040be95d7007220ac40095c12bf506360c695f50283050406881d31d060ab60698f9c831b0504af6881f0c460634741803f01324bfccde8f391ef20e8c2338f1f02fa052408e811f267a0144770418dabda20241aa818d1d4a023405882d50b3a117479c418d86aa0634af682ad1e72119c78f817d29ea117616f956286ab03ecafa418d872a594479c83a32ac505060c68f1f2bda202478081411d0607341aa84671eb10d5607e95412945063678081411d0657b4404817d2a322144aa0879d1ef1050678081212bae0344af6881f08ba3c7cb5b817d02920e54b288f39031a0d5414982971eb205047cf418d81a2)))) (q (q (ReplayFast.packedGroup 6 0x2fc07f80651e4603f42368f5c817f02fc0a480fd01e6096474e40bf817e052407980651d2e096622d87510b79052613982591d0a019473a87510c3e18842db841b09a212d424a8e6d01ee052224ac05500ca39d4311862109360384072803300f24d4c6ab441b80ca39d40c8827303c6096474280551ce201843a885b709a245542e88e73024a056c417888d0efa019473a81910082018403180f102b20fec1ca83e91cf90bae0c8823484e7019473a80f10ea22da42db42598ea212742de414988da39ea05fc4672cd90196032800d01f603d46aa80bf2db239b42b684bb1d1e39e422d8e8508e618dc0a48e7104b239cc09281e50946156cb444259801a116c742847306aa39bc0f8974f02b9052607d80bf1aaa5b642b68e8f01ea39b425d8e7908b63a1431b8259009e0c940a44259801a187c02182591545052605f80fb1aaa03d473684bb1cf25b642b68e8f08b63a1431b86ad0ea6187c73981491cfe106413b84011d0109663148e7682930524020882b017e03ec6aa80f51cda12ec73c96d90ada3a3c22d8e850c6e00349f38e770c5239cc35186ad0ea6187c740936f03d209dc62680df0fae3b0c687414981f602fc7398d5501ea39b425d8e792db215b4747845b1d0a18dc027800d0c3e05249f38e770c520964551933d1d0207a40b58c4c84b302fc07d8d5501ea39b425d8e791cee08e400696d90ada3a3c737812108b63a1431b847300b2019401e808b002e226c25141499ce639bc0e384bb1cf215b474786ad0ea639fc20c81491d02187c20081e904ee2bd431b80e1103a3a120a4c04f1d0210040f4897115ea05b499e40bf9aaa040c030800d0c3e188c01f92ff04e6195c05f8f3f009e025c25d8f7d267a3d3408e82590c523eac20d882b02923b1c41283a3111a0bac7b788312d7d106e1398d5510de195a0a4cf7d007e052212cc1030c46355497f82731e7e195c25d8f4d0472013c01f8097267a047405f8f7d00c20964424884f1046106c772814986a620acb6d8ec70746052220dc06100c603c4ace42598472018c12c82d52c6d09ce3118d5525fe03d400687450ada106c7588e990c52179c1398ead092a3a8c2968353079e3a543d18e9f03d21e140b88c50892b03d420d82730bce3a9c0068d550ada3ac431192ff1d3218a474d863708d23ab4758861f0e8a1e8c74f87851c9d09ce07a841b0bce3a9c0068d550ada3ac431192ff1d3218a401f80f10c3e136c13986551d3618dc55281c084e7136c42c800d01ea106c2f38ea708e635542b68eb10c464bfc74c803f01e201440c7808905423a6c31b82731162125427e965484e708e4031827290b3106c2f386a30d56157232ac0530381179e6aa80f50836133c75787292b1d07060e0966c88b7152c40e441b88360d4c4378d548837013c01f8097267a355425d856d0c464bfc02c80f10ea6216432a938f01d60c4c20d845b103a05ac08e800d0d561d4430f8ed11dae3b6477194752dc208e4239944304ee179c45c8854903b187c310978a88b7355404b80f10caa03ac1898859009e00fc99e811d097615b431192ff00c2018c7768f511e1a3d1c4158ecf038e116c0a4881d100a5d8a32ac859009e00fc04b933d023a35542b6806100ca0034299854b0caa3e8c7768f0d08e620ac76781c708b6052445a881c88b73b3c31192ff1e8e0e8cb35845b1f0d19563118d5525fe14cc2a588bd03d6195245ec4bb001a1a8c35687530c3e3bd47798f03094208e431b88bd0fae4dbc77e827710b6035c22794428cab188c6aa92ff012e14cc2a587530e8a1d4477d84bb00c603c400684830d461f5c74480d701ce0c4c74886551e76128431b95489d2317e46204e89812e013c01f933d044205ac10c48b9801a00f430f82390c521fac0d58e348adb13742b648599aaa025c027803f267a188c97f811d2dc2355425d806100c603c47a28f4f1e1208e40f288b901d60c4c42c815a91730184032800d0a66152c7d0815b08e620b445c849e9aab040408195311aaa3d7404b96e11ec51e76144829b053a0a5c7448f528193187c3ce400d801a453c0644e898d5a1a6c3118f311df259426aec7fd10120724b9a4ce5838e0976090825c819303240068ce528de5afa672c00d19ca35726f5c61f1bd619843404e8786da1caa741cf09038e3b2a6afcf0903963e0a415c05110553576b3e80c89aab040407d8e7a956b01340258f4a8e4f060c7b84657820652aa064c00d1d060324bc18109046a08440c644978c3e355424b8e930cc63572064c6571d06032400687271d5e453ca378ead1d223ac435187530d361d14232846d08d63a841e1872b1d3e1e8c1cf96a08e4f3abc8a78eb10c4251bcb6a91551cda3a5439381d108ca3a824b6c7e50d01195e32b800c855f187c157486f89761d4c1ed45398c46188402780970066126e3a887530422083c09d44978c3e357c6aa40c9801a125c064849b001a25b426a861f0a66451431097430a72453c393c7451e3e5dacb3445399f5614e47d14557811a21ba24dc61f0a66451479085390e4d032624b849b001a339400686212e86032435186ab24fa155c7d1861f16f22ddc328865316f61f945be456d8c3e15b2393cce51e4515b6393931a8a5b1d442dc449b801a12743a8914f0b69125e0068ea5092e126c79386212da9126e77780470192) (q (ReplayFast.packedGroup 6 0x25860b883d892af1b7c3864931948e4bf44db4669a52e4f3c944459b8cd222cc15c87770f4e0de412a941131da166ca2c937691df125450548bd8856261245cc07700ea00fc022807900f622e44e18a151b3225a245cc0410086011445c849123f2445412a814712c122e6020803f13a625fc45ac0af028e3f62458c041007e01147ec98132229226e024942c91330954cd74889a69a267a437c6591545203e407852e90b3185c9de484f8d761ef2426c1fd20a521268c683a3234520c6867985f22d1207621581a52d29203e27585808f433f4486381c9216d1b9e0c190f68caf2b8c547807700f61f2c2e885c32896010488e465585be270a30dc7790cb24b9220dc07900ee01d403d841a88ab1b24a74441ba97609cc044845508362a3a2f3c617121a217ca08441b8836179c072845504e60224b8e971f02e24d3447692bf033e1b9c987849d125265b45188a810caa25ec50789cf06f20fcc21082b907b2102c136880e88ab106c1398089003e52ec0b8865708aa174430d84b5261e1e8453985f7153d1e862fc85fd14c51e5e3b494208dcf4d340e14681896a16f232bc41b01ca4afc32b827301124d34b8e971f0caa1a04373879724ea070a3cbc7df0be91b9e27a81c28d03039438185832c7a070a32bc2730112106c9a68171007e0114b8e971f0bce1c0c07284eb311e23b493792bf043a157c340865507e60f54b36874f2b121d249ea8221269a010402187a30b7e070cc968465127a195c5108aaf13124a944ef46578eca630a32ac5d1255e070a2f3c2730112106c22a8171003e174430d84b50bcd186eabc82850f420f622f3c1710b7a12863aa845b87e64c9a22ac1710b6e11fc3aa94f0887f539c20f9924883709cc04494bb2e3a5c7c22d84a12e4a13c44d2843f083626da21fd29d253213d42f594cf133626a44c9895f03761fdc945843f132d106e47689ab25324a740dd87b50dca067c4d2841b12ae00fc01a804506260ff4945841d0bea257ca6f988f128625144d788bf1076126c35d855b13664f544cb814703b64fa4307822b0e16115432e865b100622922adc5c31dbd13c62fe899e8943116c13980892e3a5c7c25084f08a5b000c1c18cd489431804a5d84a109ea1c0c06b9299253a14b42f598b9299e296c4c68a2315661fdc4f1452d833e52ec06b8aeb2e7e296c96c89e303762634a7d8431322a089c4a280031076512c0ed44f184e60224a5d8601151d128630085ff14e5126e35d87b688b752ec13980892e3e5c7422d849b0bf25c9224dc27301125c7cb8e85fb08b752ec54f89a70c12298c24d84f1134e114422d84a30942284a251c38307d62132250c9d111da2a5c44c95ca88b7111c22d449ba9762a7c4768a970dca1dec4d38a9d0a5a2a643ad84a314661144250935d1426253c1c1849b109914b654e94bb153e23b454b86e50ef6269c9ea8a1314f21db425084f19466128e0de938a894311441bc842332ad126e459861b1525125600183833175116e16086d51139106e3af876d13664f544cb42fd80a6013c35986a7068509ce02a805300a216f43aa83da824f11cc963405782166312004c10d04e5001e02b800b0012001c00280590746076409395e085af06b41c9893084e3152c13880eb0c8e13c405086b484e7133c2a5857c84e30434267854b2de612d209ac1352abe560a12cc709099250da10bd51500065c6a0f3c1e502ee4c0a0e0d3bb045d04ee0a48b5f03822d3c2fc8b53253a1f0c2fa81c1169e05245af85f916a61d1c3008af52532079c5ac813b0e925014109991083cf04ec5ad81e704ee19640a48b5f0dbe07045a787590bf22d4c94e87c316ba1aec76f93110c1658320f3c1c1169e05245af87470bf218045a98af509ea1f4c94c413b83822d3c09d879704ed04ee3ac8003166e05245af81c1169e2d445aa876f16ba079c5ac813b0dbe4ce44a1890527ae1b043a287430ef61edc328934129ce54ec586831b3075079e3b781c1169e05245af897312e21d1c3a286f50bf218045a988ef15e907060a485fd16bd06361d09104829305245a9960b0bee2d3a0a4c14929762c820a4c3130fb6582c5a785ff19762bd209dcb4d05ae193c32880cba9d609da05fc6c32c4902562fa8e290bdd018e2a0853d24b9005e0328017031a3b4a008c69b0021005eb36846b002d01867b180f71d5d005e05f80650ea21d4c31182171dde04940308065042e3bbc092813b017e09640328eef017e00fc078862302923a5c07b80951e264bfc2b68f0f00c6005c02a84cf03825a12031c62325fe0034241856d06523bbc0a481e7007e1a8c31080530dce00cc9c58215180e2bfc21481a51e32310417e938d02bd005e00680651e4211cc795805900c600f478894450472005c3f5889b10aa12840658270842f019405f8273042e3c8a139c06504e504ee032813b1e4609ce07c81051d2e21bc789413b817e04ec032821781a63c9a09dc0bf00ca0034241869b0c461d1409d827302923a5c07b8f1325fe15b4194821700e2057c28e84630f99085e77781e7042e314a139c13b00ca02fc12cc0272dc23c9a09dc0651dde049405f87510ea6188c030cf2301f2041474b8f13012e052497592ff02760b5412c80651e1e12ec788823900c2018c07883952a3656744244259832659b20a4c03f0c46188444440bf8292) (ReplayFast.packedGroup 6 0x280403587e313f101ae20d806b13e1093e22397fa80d7106c4f4841b003628044fa86b90dbe1c1c3b58041007e010c03c807b049e27042238307068a1f844fd868700d61ddc33195db031b0e740c6424f8836006c50089f504aa1f84035c41b13ea1ae4383876b0c2e1e9c0208043008a01e403d89fb0d0e1ddc33195c50c5a43848fd88f30b3e0e6200dc41b00ea01e403587070dbe1aec12788b1003622841ba827113e227044cf89e9252e10b44a1894127ae22fc43f89f508362564020803500860954a7386630cca199c4fd83f30b360d3c32490d7075a11949e290c08c93106c0a389628b37010401f803500861c3c7ff90d323b203fc9ef42718036267c00d806b04e2166cb668601269a26a22cdc06b0d761b7c1388347049e22c400d9313128622fc387855f007e01142cd8a1309de14ac350860130b2265a2cdc01b083625dc4bd4271849e006c450841b12ee18044c9401b916201ac35d859b0036128c1388907138d09c600d824f00d61aec45c846104e213bc2758a330c0628b2138c06b049e22c436f88ef083a376c4a188bf0d76006c45c8461146e28c436b841b00ea00fc02180450a56157c385870f0c9e19441a28b570616187c35886a912e2192c324814704e2256c18f94670e6e1ce4a3186291481256e0208043008a40f4314904891df1b5c35d803f008601141838529068a14ac2af978f262522e600d84a300ee01d403c807b140e283c00a896888c3108c336401b8836006c25189e8880b612c295401b883627ac035976f12762aec1bc8423049e166c4e086d7007e010c00d8405056a369cb19401b883601ac4f5976f12762aec4a188bf049e166c4e086d70d761b7c01f801b0032010c0228451132a22e41a2870f0abe14ac29484ef08c2070c9b648b986f2108c36b841b00ee01d401f804300f201ec18582b52cea102c0d2819f2be227ca2cdc8b100d61aec20d8035117225644f889eb084e0ae4c67894312824f5c432887f094627a41bc88ef069a0d3c4fa859b04aa539c33283a727be0eaa477c41b282227d245cc8b100d64e442518a072d9a28da458c7650ec629f2450c03f00860b1421c96328cdb113c336424f80d61aec20d824f114227b4515844f0cda5acc20e88ee914301ac12788a100ea01ec38385830f6a106c03b80791172128c4f485f5116259d245cc4a300d61aec36f8567049e2284a288943117e1c3c3b2834500ea01ec38385830f6a22e450385f512e222c60a388b0917301ac35d803f0086113c3368907083a0c1a450c06b0d76106c4f88a31089e19b4b59841d092a283a127c6010f6a093c97e93d5134a266caf785f511710b9e21c8306849f1ed403587072ee501ae03588a0812710b4363861704aa024c94492971286219417388d0812722ac4a0929680d701ac20d89f1049e01ac4e784a300d629f403b807500f201ec4be82b70dda024c3d3807700ea01e403d93f71c42250c9eb895b015e140c944896892b74fdc4a1886501260adc363806b05d209545074907a7664fea173c50305d1093e25186d101261b1c03582e712b6093c48383fd27fe549a483c06b007e010c483495b85ce024c20d89e90ece1b44363803f008623fc1b693ff13d60c2c1bc82b532990b9e035895a812701ac04984a3114229344e782e712b7106c01f804313e2113c483c8ff14610b9e17386c114f90b9e5078767120e51f41734907807e0114c47841b0ef627c45308a812d66180c30f86f114624b8c53c48a180d62a0a444c2c5113919b615d93228127128c049437d884e3782049c09300d60df420d8a0f252e24ec93d8a8513e21ddc9c8946914624d344d2437d8eb61d9c50e424f8ece283a049c06b0fca2a0a035c06b0fca128c20d837d049e1ddc3bd89fb143a2afc0498a5328a224ec55d89ab148657bc4ed89731559024e30f841b13f61ed401f8045311e29b43ba860315326454049437d807e01144a688910fea5144336988f06f919b6251841b13da282c4d5929709e328acaf789ca86fb25343fa8765007e010ca6f841d121252e42fe89cc849f00fc022824f06fa19b4a34899b311e13c2336c24f06fa0b9c227803f008a19b4c47934d145519b60f185fd111228b21bec41b007e01144f6988f0bfa27ba173c41b007e0114c56932f13da1bacc4789ee849f128c3da841b008213f412798ad13d2258c0a385f5221d093ea28894310ca128c20d8075008200fc00c824f28d2113c1be899701ce257c4cc8147085e57bc4c982b7015e0b9c18f8fb486fb093c22784fd09461ed420d8041003600641be85f312ee05c450389710386051c217821908ca440a2f2c5f50bc90df603b807b2a1d093ea28893b11b213f420d807700f6258c127899512ee27acc0a950f13e5093e20d87b50c0e18244f998bd13dd024e5218015130901ae4d3893b157649ec4a0887f128621949eb841b13f21bb44ad87650f4e00d400e80790946286c4d58a3f2bde276436482b7085a2aa430b825529ce4a24a0888d105d2516414d848f0912024c4d9877d11ea0a1c318866d120e228403581450756093c1be87e8936728fc20d89f90aa21ddca348977135d26ae22794e4934f106c4fc87651356269c4ec49ab883627e40219391252e28fc6c48a1a934f57bc51f80151301267e0208043000610dc956497b8c0e265a4b9c4910cd1))) (q (ReplayFast.packedGroup 6 0x53e200dc529092a0f7c0c6801b083601dc03a807900f6280c5758ad914e61b8c3d287670d7616042b2865514b6138c9fe8943117e1c3c1738a490576388c55b4655831a006c57586bb0836280c371803f008601149898943117e1c3c1a2834713c6101636b84048c931acc29545e7868e5c122cdc767262514a600d841b2c16280c2948a4905760634575849508460de41ef8ad90d762634adc893b1576102c0cf81a525322a7a294c01b07be582c56c818d15d61aec24a87670836280c37182e70a52278c4508a5b27fa159cbc74529831a006c575841b14065b3455942e78036106c5018345068e278c01f804305cd140e35d98c8892b12544cb85030bfe2832281c01b2c16288a24ac01b1446582c00d8a230836007400f807900f6229c14384b52af50f7e00d87dd151e140c1ef85290872006c3ee89e3056e26340c68aeb092a107420d807700ea010400c804300f201eca2594fb128621949a680e7156e0954a0890d9063e40f2294c01b0a521f7455945298fba140c24a83df031a006c524844b05760de40c6801b15d61b043b5841d007e010c368836d131a0c2c35987b912762aec205819f034a49fc54f45038036106c3ee8a0287bf1f9400d83df0fba2b8a1efc01b07be1f7401f80431212006c4f1818d15d610b400d8077008201ec54785d10b86512c880449580360f7e3ee8a2287330e64437418d8fb206321cdc6632869093e0a385c32239063600d87e1031a111432b418d80362acc3f08ae30eba1f8c56c86630d72106c50186e300f201ec3438041092a288c1cd89e3049e0d14234870d123622ac316818d246e0e8c87d439b883601d4021807905aa0d1c12a837523c1018e031909f0a6e42721ccc6630ca62ae2035c7a90d2d00d6875900d03a6466a00dc01b07361f841cc84a3143a111c36a889d058a290c01a8421130900d6035801b07361f841cc84470daa22741628a43089e2ab401a85510d721aa415a97fb068a128c50e86ed075a24443bd889529662afa1cdc39900360f7c03580350736006c1cc83470fc215421cdc01b09460e641cd87e114390e6e1cc801b07360f7e3f089da873700d400d8399073601d420d807906ea010c12a87e107be22f48ed43df8036010c3f0803f1ffe0104869841d0876119428181d323150e6e3f08aac8733006c1cc843b07361b54444439b87be006c1cc843b00f200d403d877d0d0e1ddc251806b0dda106c03a804306ea14a42cd89d3142a0e6c8ed842b12fd0e6e1cc801b00d61bb4251877700f200d403d877d0d0e10ec1ef807508360dd4294859b142a1d844e98041008a179c8748f55073648622f3c041007e0b7c1d18fce8b3700fc021875d0d72198c8f095db202a487c1ce86548a5301d401a841b00f20dd4251806b00862aa450d89d904aa4d348ee8453135d0f7e00d8399087601e401a807b0efa1a1c251806b007e010c0228345049e0f7c5548a1b13b209549a689af08a6376416e900287bf006c1a2824f073210ec03c803500f61df434384a300d6106c1a389d313860f7c229897713250f7e331875d0eee010c022970b1bb20e748fb439980f200d403d801b0efa1a1c3bb84a300d6010402183df07320d141a3824f13a6271c4e1875d0cc6113c1d69533073a0e7c87043df8eee00d40358a3f14360eb421089808733006c3bb84a300d60e6422383df146e28541d6842112fd0f7e03c803500f61df4343877700d61bb4020875d0d72198cade870d2bb6113c48d8a07115606343164399806a01ac20d807500f20dd41cc89d328d6271a1ccc079006a01ec3be868700d60e6451b8a15089e63ea1ccc0430cc656f48f0844f04aa281a00dc01b006a2b4c035841b00ea00fc021807907320d141ba84630a520f7c56f8aaf003656f422795ef148d0f7e00d803515a601ac376803f008a2abc1ef86b9122e1c3c2af856714ae1b5c2954399803600d4569806b0dda1e9c020803f07320d1c4ef97fb08861074232843914422624523844f05760eb448890290ef622545618aaf0c02388c2f789b70bfa138493f85910fa629c21ccc0350f9e1f9c00d803515a601ac37683df122e0e6455743df803601ac376886b0c0226dc49883f302e2113c974931c87331ae4386870f0c9e19442b28ac329d629c201ac01b07321f8c2518a21006a095455740358fc6006c01a806b07be128c51087e515be1ddc1d6898908ca166c9cb40358fca1f8c00d83df006a0e6403b803f00f62b7c2f382db151617442e190208bcf006c3f1806b07be128c5108adf0eee0eb402191eb0b37114c49843df80361f8c1cc841d0b36006c1ef450380d625c4c8b8984806b1f8c01a841d0036140c2cdc4951441140e00d803507320f7e1ca8f80806b006c3f18035155d0eb61bc9542806b006c3f184a3144201ac1cc82b70dda1e9c36282552822179c43188ab2512539c26283ad00362574020803f006a010c3f2845f08ca118c56f91d923ba462c8698fff0cd60f7c22980fb03a64e221d6c4e1007e010c02291db20021ca439085030a56295a1cdc7a7142a2ab453e83a107361ddc2d0859f2a5d0e6600d83990fc600fc021890913bd0e6600d87e313be0e643f28ade8733006c01f8043073223fc52343998eee1074035801b2a860de42218a2084e3177c0e1406b80d6106c00d8a01088a1254035c41b0036) (q (ReplayFast.packedGroup 6 0x122e00c848a9383006476e49bf80325e724dbc01926fd26ce00c92b8935f0064b2949a9803254824d3c01928310d8e00c8362934b0064a0449a380324bd247bc01911ed255600c8954933f0064939499b80324d7a4ccc0192689248e00c8922932f0064970499580324b4a019c0190065022600c808887f700641fd49938f661ec40df498d851a0a64840498b85ba0b648024115803204524c4c7010df20a1a4c2c01909b64e724c0c17902b525fe2178d1688671da421948cb8006232a0f3c12503cd20763b5881c81271e9404949158eb624524bec767329122863b188a092f71ecca42497789ba37aa21fc2b9087d25c60c5898a92d3188c6b749638ed237ca4afc75b1c3921be3b6886e90d3107c434495d8d865752271c12109c5256e25c972680af0cc402b400785be001a4acc28b2ec524c62c999449223000ca49490f800651fa1e0c00307810f1e00183c68787000c1e1477580061dd2483c20f2c5d23fe001967891fb0d8413d833885cb1a5417248f9805261fa477c2c12f71232e1c1969c917b000cb5448b985265bf2458c7792c2922863d294a88a031a9c280489d8d9e62aa444c7a530a521be1bc994e90d71db4a8248698ed65a523ffc76731411f4e3d498508e231ddca9946ef82f6591a34bc03d2bed1a1e00195c68cd71af4c1b465785824e6232ac3bb337518de00183c88c2b35a4a078cc1176e646472c45ab886210b45a545a5a53e60d22bdc01903721a9c27a934a8ac7013c02a85550ac501ce3b7806f00aa014403987473281158e2b18a770bfe26fa2b1c5fd0c02268a2a1c05500a235e2294c46b07b113c60ca9580826b08e409a44e3839e38e21e2c0030789128e01c810103d24f22076c0192aae4d9a074d41301da03a42c0857b01421bdcbcf44958bfa17dc625441b806e3572202c29306365d8a1fac03701fe1ffa1efc03701e61fca1d2c3f507a50e661ec94db07a90e2637085650cb2186caec87108503006438184b30c9a663c71e828126be50640b685bc86431d6c3b39354863300e401b8fca842f065410b42e78032625c66a425d851e06361f3972d02c102ee18f831d241d01ee84790890636426a03cce1f04aa1dac36283790572107c03c94e711f223cc47e8abb10d2102c17481cd171d01e603c8e1f0d8a0b5471983fd1522185420f82b906f209543b586c51286250449d93d710ca21fc55d928905c6516417495070756102c2628299039a05fc12e40798fc21f8c9bd4077805600bc0e140758dae0b1c05d830a80c700643aa8e5d328a00ca00fc1c9003d01160018389078d010e2d587310b49010636a8307061a0904133403f8eca50ccbdb401f806e03ecb4d40198946006200ec6990d520c3a00dc2b50615006603a807b0a520f7c00d8581008a00fc00c801f003a294200fc01f00ea01ec29483df003616043ed8019092a063420d803f00860114370804115be27ec52987670d7615949888943117e2ab438796cd068a10144ed404180361f6c00f806300820f7c453839880c701d403d852907be16040c6841b00ee010c35d86bf1402277c2b28319151617442e191fe8083007c00c8495031a010452b998912321fd494b976f09e1010603a807b0a520f7c00d8581007e011400e401f80ea01ec29483df0036160400c803f008a292c00ed5a90fad006600d8529092a0f7c0c6841b003229c44f78a690ece1b1c37187db14da159c9fe8943117e1c2c3318a648033006c453841b07be0b9c4fc85630dc2125403a807b0a5213f42be801901d6007400f804500f20a1c25a89f700c60c842a0841b07be0b9c4fc85630dc2063450086c7092a1d9c03a807b0a5213f42be801901d60104021907f2096421c1d187b90c6e5832190c18d0836280436387670082010c88b91fd07461ee44a188bf0e1618a44fa42e785ce158403a83df083601e4190837500f614a427e857d003203ac01f83a5068e195416d85431f850e9636582b700ea0f7c20d807906420dd437784e300f614a427e857d092a063402080431ebe43b48ef8f5b074a0e8c48797ef1232250c38787b915a50b9e19083df031a276417389de8a8700fc807831f204d0c86190853d00ea01ec1ef852909fa15f400d8019083603ac01f801f008a229c25a80630a0a14dc7e0432187be150c24a807500f614a427e857d0032106c07580410caa0c8482583a30742425c22f90928643150c32a83df031a2b4c36384950ece1e9403a807b0a5213f42be8657063e0c8433594f912764c42335c49500823b147ad83a308c63dea32bc3df031a2b4c363807500f614a427e857d092a5acc51f8981085e10e4921465587be063456984950ece1e94377807500f614a427e857d0032106c07580431e7a41fc9fe894330a60c848f9454380ea01ec1ef852909fa15f400c841b01d6010c2b182e706323cf47a0907f23e61af418f832126fa53e448b4319803201d420d852901d61254020803f00860c648258543060e43fc234839d21e9150e231910b063e43b218cc49507460e8418c9231007e40640c684651312074c8d34319807e010c22f8469060d0b9e35e84950f4a1d9c98885630d7a1bbc271807500f60f7c29484fd0afa006c00c841b01d6007403c89431276232c45f870f0e16193c17385431d521274a7c9885062a0a1c84342e78ac61af418f83191f16) (ReplayFast.packedGroup 6 0x277c0a386870bd60e543ec843b0b4a1d24af799b5196664bcac545a58fb2035c3d685a493bf1a1c3ec8ba48b4b54040da81b90bba1692343c5eb0fb21a1c5b887d90fc62ecc3f0868fb1062eda343c5eb05ca1f6434395ef13be324a343d5ef05ca1fdc3f187d90fc22842172c7d90d0e0b94c6c8d4c8d0f1f643f198d91acd0b963ec87e105ca63646b442e58fb20b94c6c8b4a85cb57bc50587d90d7a159c45885c305ca289c63e8d610d0e184c11389c717f91a1e47588c7257a25bc6a142e594161f643f098830d7a159c45885c30fc6000c51c94b1070a1a1c1268a13015e0b944758613044e654c62e42e58d7a231c43288bf0a161a3c1728d149427328c65e8c7d1982159c35e83851162654c65c4a11994632cc65e98831981282e3ec8a0b31b234da505c43b2b291a1e21d99430d0d277e21d959505aa4aec06287d9072a10ac12a8a0b04d25b9452f89df036e055c9518dc294170b3c9494a09afbe2542503c6fd05960a149c588ed2f5a027c1a14a05810a525a501c2ab05620f124ffc6bd0ace661a4bac37910b112f66a58d590eda386a05bc049016e12f4a15496f8b22275a2bdc2cb27160bf42bd489587060f0243ec03902fa04043f9425985360962203c73f080d1dbe3ef85ee81b7036c45380db0bee17ec3ee87db12de582c3ec8df91bee30a46fd89290d764bf43ad93111a7609dc49d837908460aec55d840b034a2de206dc5f70bf617e44ba876f159631746fe92fd02e209dc4948d6101b639443b5889507ba0fbc1f883f30112398425493630b7a16fc2c28e2713fe398c3f1857f0cc61e44496887d10de2eb244ac31325fa09dc15d8e51125235841bc817115964c9c1cc83d90eaa0a842de84ad13b6038453a821f0442067c0528099175a10842058895112e4e6c9eb88651076251c0ee93f71cc64acc65c9411251202bc1a384831b96623c72f40db81b608cc10e49ff88461db42e194df128222b49c285a693d70a7cc20476f92ea27ac2fc85f70bf630c497e8d7f13fe24a46a183790576174c501840b112e237c3b7868b0bb6161c6f14a039a8610845c0476fa5fa35fc4948d4306f229dc06b840b112e4e6c41d89472b7238245c0876f0442076c0a38de28edf1eb40b892fd14ea086403b81c313b61654ab593270ede5d024ffc1a5170127ae4ba83130bf2035c259443f868e10fa4f0cd8f258a03844ed49dd94ea276a4c8c5732d011bee955972a8ceb09f433a93da89ef13742c144b38df661349ac84b329d60a0c152899113ae1d344d384f728e6157426e810d011224e4a01975a93af53ac9ac82a5050612cc37d984d13d616d4cb4816f031e266c500855c932305c44eb49758bee17ec2fc897513221becc2688ed17ce4d6425981710506275e71e89a70b7926462fb85fb0bf230c453b8cf5130f05c433f82850dfa53c425889db01be640a4bacd1b1596317408a8dfc92df33b43eb47f180961fc44ac478d8eba579c3c64967846608c4044485f868e5f42291c0c5018e009ca7644038fc2100c21c8437007a00dc01d803907e60e2c47a963907aa4a6c86f8fcd21b6148c2fa4837833e4cea201ca030fc210744ba885f0886261c201896f140a1d9c41b94531282282c51748378d761f9451e440394061f844ba885f0886261c20e840312ce1d9cc3c8a068807280c3f0897510be110c4c3841d007600e441b819f034a100c4c889c98ece29024c8d5f11421100e01b803d00720ddc20183f307aa4a6c8878fd30a46441a41bc0370072077c41b883d10fe251c50394d713221ccc3dc87e50d7628624c3c41d006e00ec01c8987148a287c1bc89c903be20dc43f83ab0eda2a224e4c19f034a57c454d4991806e00e4816485f8fc2107430c8037007600e42258991130e29144ee87ab05721f9456886dd0d7e0ba442f8867121a20ec27081df033e069493f8a9a932327244c887db13c1264630089291321272601e803b13920ae49f88a3493931b2401b803b13fd25d63f0841d12ea110c01b803b0fca27244eb8a4515a2277415c86bd14364d3c17449d7806e00ec01e86c70f7a250c46388650a1a1a541748a1b13ad272601b803b14aa27245148c91057227fe50e87bc92eb280c3f0841d007600e422587db0fca25d44ff86c70f7a250c4a088c710fe286c50449ff930e291450f8ae906f21dec37283ad2cba27fc4da996d0bfa29ba504ca3d1432281e3b38a1292eb29544ba8a09140e28a250dc037007a286a507c765141e51849894a21813206ea2bec4d50af9282e01d803914152876b6382e8942700ec01c84233245280e5098a9514062b0450e992d149d28765108abd007629fc50e88d327ae53dc5504a2194061f845604a1d807a00e42e180429437159c2844a15807600f43b5862e9427280c56087d90bf22b12507c587307128361d593f305d1282e456887f30721cfc1d54a078ece0de45204a03807600f49f88aa0905704040f34019803220aa500c01927510c9600c832493f700649d549f980323e3a29cc0190a7127de00c8bae93eb006488449f380325e1a193c019064d27c600c8c0893df006464a49ed803238624f5c019248d27a600c94c293c70064ca349df80324d224edc0192aad276600c928693a70064b8a49d1803263c24e7c0192835273600c987693970064be449c7803258a24e1c0192761)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29fe14c814c94fb1bf4c26414d82fe05341f44a79a9820d4253bc2db02c929ce023905a943b0b6c50e4a7181ee03f47db4a6da97603aa49ec3f70fcd22be26596e6800b202400280b0904b0c6c18f903e9047044c2c1474f88f200ca3a1c6cf336d124e49e94b8804b1eb43d880250e8617bc794400b82fa564c6728823001622bc24947438f621eb42f7860f1f51119e01e944e82531d3c1ea4025804a1ec43d684650bde3e12012ca71004a08344c940258f621ebc3d6812908d600943f384670bde3c2a233c77d0f621eb43a184670bde3b323a1c7b10f5a17bc7ba4467873e138c0bf8825111a0f8a012c74f025229b4538846d08ce11ac01286a50d3a1cac3a1810f14560f4a3a1c74f083a0f0c3d887af0d621a743d987ad061a4dc40b88a0a825304a453844678f5e1a9434e87430f5a29cc39587e708d617343d142f988ce0f0497f82f900525cea539c74d2bd129c63a794ca932f1ec43d685ee804b1abc35285530952156453680250e9e265a537c39f311129b63a6818b033216da012c6af0d4a00942ac4a6988d64c9a4cbc109264e265c9b3481f8212207a532c5fb1b35298e34d86ab0a5529867fc81d122cd04a609495a285232984148829b051a482a148ca6124060a4490a4a61851e0a7414c920894bf0e7c1d191e2910f063c4fb4879852a5d62425c2952b8622144438827109621e40ad4a5b82ea4d5c0ae4a57a96a00ca4e7c38b139d223e3d081d7111d29560e781d11f951e869f687a083db449c8b181ed20c9294e0f5884d94a608044264a53a0c6081c8914a51abf2051c5ec425d82f209720cec07f0731059e0b3819c949f03d484b4a4d838633ec01948d78eda235a525d8bf13510df615c837c875f000c1d74a498d924cfa523c04f14012916120826294870a7401c817f2afd29060c08185030e431251fc09f014a0cfa51ec0392dad135608984d52e6d28e626e9550946f1e94c664a35a382443c0e3917e9467544c608419d84620672518c10b011128be53a81c2945b014402983d89457014c1528088945305c41cc4a19844e0684b5683b89317262c50c4a278ed21db46ad499fae1a181c3048b7487370e6c7fa91af03b243221cdc99f03aa0e6a511c5670ac22dea50fc2df143b18a40b24a1b823e5cc21bac081010e0dd250cd1ed05b6407a035c42500d501e66a68ca300f2362a1b0d63904d60d8419d48fb907623ea509d1c30c5246e2508d1a523220e848644a0b8bfa17e43008c2491f702bc36599aa80d70ae4365806a91ab124447d88d5008519be31484c50cdd22ae662845317d120762268ccc8fa7051c40e47138dea58f2347c421075905963898cb302ca18045e24165915605943f08cb082cb1c4c659868f19022c540b28cab0fa64d744a687f531a232824ead6eb12411f4e3478c810e2632cc2278c6d13aa1f4a0b2c7b511561a3c640871319662754505844f18da0fcc142957929920f6433b8679089605941b18089046611ba505cb150d1e3204455871319660fcc5058c6d002a3282505cb150d1e320421487b511560a14abc94c907b2574463b844b2536279e8f5922f074243f2455c9e711562f124f3c7130c0232ca455c68f1902279c65888ab195d279e6578a0b13ce3292505c7131966282c2fe929d192d282e3898cb30fc632b44f38ca50bd6328464785670d7a17f44588c9712de32aa4f3c7130bf232ca4efc5df0379267e96090fc8d1f1c4c3478cb29243532489283ec91571c4c659877713aa24a463b83790846550c63687d3822a17f464b478d889e1ffa398c38704c91c4e3ee87d919621f6c657875b3186250c45f92f9195a582c64b99890cb2229c65544098576113c204468f93aa18045e285f9138e32921f6c38307da0f12167c65129cd093ec6c82cf0fb235346ad82cf0fb210ec9458ccd049e354c3d485870ed21f8c3f08d671ad2170c347877901b50e4e1c981ad08291a3e33195ff0d7254b44998377117e538442f8c7c8d0f1d7c92046158eba22ac459862d0f1209341ee83c0873743240eb8fd285cb1af42b38712859f1f84af7824f0fb20b941cd8e3b173638540a3839508764a4c167992f323516962c384e5092253dc2d288fb0c162324283439b85ca093c3ec843b07361cc439d873f0b0e387c12a92932a020e2c94592fd056a340c30a8881171e556c215816f29ba0e9a30ac6c527ae1f4ca738de30c9e53ac718439b8fb20e6c70f839b05ca1f6421d928b1a062e3c21587e31c5a4deca1a45a589225054a7b439b85ca10ec3ec9293059e0e54134839b0f5264bc30a85c301b61b1412a86170eda1de432998e10f1a23cc47d874111aa4eda1cdd2fd07fd0b963ec824f195217ec97e8bce849f57bc3f0843b0fc60b943ec824f171e387c7168ca326f610aca1a928b1a05093e3f087d9087616943f182e5049e4a2c1cd424f872a2c7465e8cb31982279c0a38663133e06d4b418bcf049e448411397530332433a1cdc39507364a9cb418687028e10ac8814687974a2ecc5db95f90d8a5ef21cdc39b0d0e2e943478bb28d0f051c21580af2206148c811439b96e237246e78dd319ce10ac1cd45a58fb216942f582e508761f8c3e395ef1b8638b42b38b8f01ae328c057842b0d0e2484681981d2bfa15e480f4921856e2482343c2b50596248468145a58bd61f643438dc905ca) (ReplayFast.packedGroup 6 0x57e41a583471c363b148eb4edd88ca620276bd3cd261d3b5635586a30ab13b462de8ec989a212d2552caa5052d3a2608e8e8895371ecca62487d9fba0b6c89648139fea0b6c8c840d5a05235646cc8cab1a1e0a6c023831f097e150406a881310fa3f6487c818315353b1e7638b810bf22dd2763c5f70bfa2e6a762cec5247d2ba60808ec4948746849099013148603ec5744ec585322ba2551c31d2011290e14896391545205e85084bf21390d065398d991ab203cc814829b0682343c65584bf063e035454d88172036290c7ec4341a39e12fc1a04eb79d1255aa727ce4f2591238e471862c94373adc76a8f1714363cb2687cd0f22313b0eaa3968d2e524bac27594ce9d634cc499989569d473a8c8c14ce38d321a8419d4c8d991a0d1c67141c7838e3c2a54eca9d234d0cf638180671512091c19e4ea9a1de1c248904d9b9d52366c86781cb2179366e75481d51b353aa688191b5038e45ea752d2b728ee4dba751d1710e12461a750ca2d13453a7e11b8cb09d3b440c87c839d21bd1f163e28e9b8f2a1f9a74ace9523a53a666ac8d990e122ae474ad11b03a640ca748ce4f2f813a267758fb32e623dd2547ca8f06453a1601c93f89d03045c4294e7d8d721afc0b24e7b885210945e6415182a20f5273ccf651ec6085a70dce1b02c939ce8278fc7039a419a20bd2b728ee105a689cd1303d607c48944e71821a5122737d6912b4539b626f92809c3302640df9553037537eea388a5a9b3337ec8eb4ac59c325ff2538cac51b3103ce53880f29af35fa40f88d3a991f35e464740f981fe041407c8fba872306c41c880329cb3026420781ba9c3f387c8de4e4f8dae0bd435a4e3d97f62ef42138be88a634aa429885972de935e66bc90e7073a434a538c10114e138e60e681cf204538c636b830c9aab1b5c161830a8fe308e43f84d4b9aaa352c8da4e298396071c8824a55839240ca418c7e10be919e652a88308647460c88d81c723a502ee33c808880f702ec03d83232441388688d9033039a460a1efc33107b10d0652991d7235644f483d8ffb053a0d041ef4e1fa04e074c8854e1da222074c8154e1b8ca22c5a70cc1f503e24182324c6a10c9137f6298802b093135566aa9023039245ea6aac1cb1aa937ee89081d3206d35666fd91a0995f35646574cab9956413a6fdd01303a643ba6fcc69b0d56149a6f9c69b0d5614ba398c731078532de65b91b6951f5f343848a8e94af58d41c98a568e631cc41df43238646481a6f5c3830785369eb1c946507a5366e0e791689b3344fc0fe916a9b1f55dc2ac4d79991e0e8c1cf91d894e701245394d6f870e0f12559c04d009244e2557d45b0a550a5e5578ab323b20a5c90a43af875e213255ccab923a5357632d866518992956a0390bd03923f62447d0cb03b23fda3d0c88f0f4229547f290b49ab33f6c81281d32209355e0ea81d71fad35560eb8fec9a973fec0e891689a773f8c0e990b29a372ed45ad8423168d345e2b38b229a2b199432d8b9c9a2744f48e081fb22d102ee05d807a9a1f074c8174cfb8052099a187c69b0d5a0c3a672cff703a24592663cb010cb22c12060d76d018132ee87f81c722ed32de8cc8709236132ce34c98f6996332cc65890ce99675fc40eb81d51fb132c6bf58ffa995f46dc86881d91ff92ea63838ba8951f475c8c381c7224105d65478174995b1c1c511856516c12ea6b528ba88f230bc4a48478f8f1e1cb43c84cab83a63f1a652c383078932861208268992f1ae43ae95e72bfd325636f92a0992328b4b338088991f476c90883a121d1320634f984a98ef47b49288629249131b6a5d839898132efc2118bcc8d0b229c3424baf807205f49c4484990924304862839d218d2b8e5d78ae321fe0e848f64bc5934611ba5d7cae3073e0e7486e4b578d7658345754b559422082c9f19068962b331c9fb8cca95d71d9c6ed4ae983064e1a571d1e521ea0e8c9184ad3809a012c0239084955b00e401e80371fa92136133956515590f2e1e587570d5a2132549ca9315a529ce0268a7282eb05d4855817921892b7e0fa90a695b3198c65b4aaf95662aba549c10115252b4e549810501fa3fda568c039007600dc7e64acba33608248984ac583d607c48954ac386523cbc0b24a1f801a0c1c73d8f571ece287c7984ac19582314432c8c4c909b0cfc9a941ed83da2132560c6631a252afe01c803d22252af6b058a6d820e025c5364ab9a3421c248eb4a4f8206293a54fca9f21952adeb0588a71dc12a3e0be8a8e95670a6c1498299154a47a2557caa515452ab6311875695530494b984aa587920a42551c295053a4782550c2d902c92a7e861870921a12a768cb87092359053614a83a102992a6e1ef88132915294e0248a529427284c8c84a95952a45041d19148909321241cf83a1231d2a6654c90fb052e435254cc295053a438254ac39f0742450a529c04720a522be14e88ae8dcf2904373417582fe05f40ba91329463013c51841ed94a607b40f981ef20a12a4e54980fb0206403a549cff101fe4672544c99b256903ce544906d01e63fc207ac0f5152a2a4a54bc5670aca304a54ac0ff01f23eda549cff701e641da07ac0fb020603d47e14a8f830605dc8564a8b809e041c0444a8981f603d47dd4a858d761d6c7c64a8393961202407c80f0b052a0614c817f14f1)) (q (ReplayFast.packedGroup 6 0x1f2c2f785130366164472e87950f6255ac54d85f50a2e335438385cd2b1e56140ce83af279a29341c38d552b31144e00087cb03db64e42f7413389463ada03dcaf90c022e02028c1312a150006000807b00a204cc3ec80d70c02187c383867d15823ec2099c61f0e0e19f43f3960b28da2b5a03dc07b00a200043838465320a1f9c3e48447088a4a742c887072e3251b4a8a81330bc650a4bba987d301a1c1ca368e99195a2b7c8e94133aa2a4a74383946d2e32641497d977530fa2a5c74a813282b7276c1ea407b8d0a158c3d7815b0002119403d80512e32085c0f681bf0a263a64ba9819b031e540a0f6ca8f0cf25d4cad781ec892b137c24a46858ac6056cb0585fb0bfe2dd22b1c15b0002119403d80510e0e1f9c222843b037e158ca8a8a8f0cf25d4c76181ed831e07b22b1c15b094717ec3008b9a892b5d4c041868482b7056c000807b00a21254b05800100a201ec24a87af042e5c6423288a709463a645478513837e10e4bba44a395f2331c2b2926c892b119438387e7088a10eca8a81bf151e3ada03dc07b02b70144383980c80f701ec000846509b6014438385d128da06540c794eb2c161f9c223843b037e07b49758a710cf22ea206ac495141630c203dc00108ca136c02887070ba25c64a368173032a28140cd818f29d613acb0587e70f5a1b4cab9843b037e01ec33c97cd146a597c7618e4f154a1524560926714e6475c890918724ca12e4251407b837e331c8eb922d22be20ac8c3405180a21e6c56b805100021f6c23287950f3617340ad87b10b224a7410b807b01aa2ae20adc79b0002173c02887db0ac611943ca879f0efa144c75b815b0f222a3c04c96f7134e3b123c8d71b02a65bac744451388ca01443cd8ab900021f6c2b1879503d63a8cb7b8ec50b5e269c04f851282b73adc0ad8e9887235f9cbf641ad835a0e42373c17d0dcd1d360bf887884e3029c13846a58dea26422e2c6bf10bd156e35d99888a8f043c737432583222caa066c6f50199013e027832489e713cc49845318dc652ca28fc2c131d5106e3af85c4813700ec04d434188a2360a19ec0fb08350ace3af855a84b3041412c41f38dba410206ac5910f6207cc65692a91cb203520f9d25903ee04ce58481278bfa2be206ac7b10a6237f476e407b9d32396454740518e0e1734028807b0b9e00043cf87c508ca14cc006803d1f623c9c7b18f731f220a6c0c184c501aa01942a581271f4103567b1829b001a00f430f80611d5e0c7c0f980471aba529a03dc5792b1a290a028c341253a1f842e7800108ca0144a09854d148e01ec06a85af0265071e0f581f71dfd04ce3ca87c51d8a04cc79481eb1e1504ce3ca929f0f2a1e7c3ab954d07060acc3c8844a81ab01ec02883410a964a7400084650b7a1654a848d1280f701441a087db08ca1e5494e800100f616bcb758eb71d8a19e4ad780a99d9a071c794407b80020d0494e80510a961f6c23285bd0e9a165410b95af1d6e542433c40518682173c3e287db08ca1e543cf929d0b9a000438380d50a2601442d785b10d4a085c099929f0eae55341c18969067a266c03d8e590226597c411808900c60acc054826880f706fc03d86790c022cd2289c4652fd207dc0f8915a81ab0d042e787c50fb611943cf85cd0efa0004383854701aa044c4118ab30a3e144c089929d1d6e286c3d984391c9e5f042a4931f1d49286e28f85130226386499085491436393a2a3d29d0f2a01442d785b10d4a1d5c099954d067a01ec5ed85f917cd03561a0929d0f3e14cc0ad84650fb61e542e787c50f3e151c07980011d6e035433c85ad1d892acea8a84431031286e50d81c71d990d063838e1b0e0e15e440d85cd2b1a06742e680010fb60d0455989931dc10d0600087db0f2a085c1a085af253e06fc770434180021f6c770879f02ea1e542e787c5037e3b1c54d8d790b5a12541a04ee18cf23b1a76fc1eb03ea419a72cc7572ad6396276ed56b153606ea762ca9b037d29965058a649d6f2c242fc8afc9c9f5c447274e91a11a466a73cc38d13e1000622f80009ce70874bd881310065386e94e8e4b0af1366697582f52ae9343e22397f28d5f025c0838a8b22a24bac96895a105651a9635286af0ab9056e3be81952dd654540a98395023a39e410b8eeb1eea05e40ad82992e5a0fa2093c04d024d2ba63de876531dd2ace0ca8153005e12646f982170d3b1a74357852e9487453c6f9400188ca0002500d6f524fa164c2de447b88f65ce42de49d39c4214f4739481b89b6045c2c0400180024db23e2c79b2ea51bee494844a8b07206c1a84547a0f6433c89e8ffb0df605720cec10d28b5000676e809f04260004b0594bb114e067407540018e0e1f1476e809f009e00043f387ad0876151c2c8970f135e27d22a3c09f097f070c09b932680031c1c3e28edd0426013c2e6879b00021ec40d78591253a49d4b8789af13a61d5c2de84b50d4e091c32540018efa084c1079721013e078c0008ad7157212fc0e18439086e4bac74c8a9314863b143848ae9247912fe08e8eb68003173c2e6877d0426083cb908175013e013c0f187071402043414495850b0614cc072854d0a96151ca7585bd08061d343a885950b263a440e18439086e126470d8d991ab2000455991c51ff6473c8e480fd024d00060808d0f1a7612fc0004e1b9486) (q (ReplayFast.packedGroup 6 0x1ffa1fdc17104f60f6200ac7e100290fe635589af24fd0fde006803d002e3ba40248179024a0c4200ac7e507f20fdc00a86ad0ea61d149b782e78a860b9a1fcc01500020fdc3ed89cd10550fde00a85570d561d442f083f7088617d400a84630aae1d4c2e6854332720fe41fd859f86a60f521fdc5cd0d5a1d4c34d89a5061601fc14f895487f30fe41fd80bd13490fde22583f7002a155c3a986230b9a64e4b9083c5224a099403f89548aaf1bec00a8001088617bca8a8ecb0fb6003430f80d70afe1deccc285570bf2660c2cf8e371aa20de445046fb802a000437d87db1057035c411c60110450dbe141803286d30da41b78088802b118c00a481393ba0f523c8c7910bf617fc6f34791988a17dc615476d9026466a2b9c57301111b4e3cd866f8d9e62c22f1c4ad0199155e3e48daa802b1f6c00a44f1863e155a00ac7e50029077e58e8b4b16e225cc5d2401b805264ea00ac795002a5dc42d7929e802b006c00080150c0217e443c401580361b4c232879b0fc21df4000841d0b7e112ca8a80150bea26440ef876529be25044568aa710fe20ac2fc84f11aa217f494e8d3c89e30de40a3886f19d6010c87790cf22420a54080822b0c522aac33741dfa9be24ec55d81de802b1f84225801b0da6119422f8001002a2e246a48d87295e180449d8c39157617e44d58e0f09e233f200ac76d0da600043f0844b0036119422f882b0bf2180400a85e31aa22fdc2788cc88bc7107400d86d30002537c2df845f0f361db441580150c02250443f88ad128624143b287e108961b5c2e785cd06f2051c67580430b4e0934241858500ea1e442f18be08f2328b40b8932713b60f64276848104da127425898df0afd1db63698001083a537c49d8abb0036077e5ac8b450c0226ac2fe885e80371b4c000841d0b7e38b45d989830eca537c4a0893b128a22b443f8abb1076006c21b8439288e359c2d3873f10da272200dce2d0eca2ecc3f0841d1b56214400d8443197a1b2415c87fb0e7e169c09e8920803736ac5d98e2d083a112ca238d670dae077c1bc8ceb0156102c126801a8da71f840008e690da624c447446d380021f847158bb115aa39a4232879508be1db4a8a8d650da6051ccc185f519aa443c73c87908edb24a42968c610c0e3912369c0011b5238ac5d88e69083a16fc2258d6506f21db40a399830da665e496c857f0db61decb2e84f118c11b4e6d48d1f0da61bb415d95430faa1cdc9d749919b7a361c30086c7187219b467e996d0bfa37724c1c7e10bea000420e85bf1cd238b46e78bb30eca1b1c3dc8943128224ec46388ad11b2260c72398150b0e36ac2d38437288d260e6e78e2d253a380ccd08e5492632b544e3998291d318046304879925214b4622485f93062cbc581811516f521460d2945f1c8d213e1bc81db106620f455d8947261920ae4d887c8904717e462247c98bf236423c8cda908a23182369cda9089e347a342c17133451a06325868086670ccc93845ad8ace15946db45638d7619b2289c6bb266e213a24ac6bb2f1e213a000c4630001018e1009072809f07ac786400188be018c3a980010f96013c28983d5229e0d4c53185f4809f117c03185130e0e59b435186ab0d5a1d4c2d8804f0aba0cfcac28ada80c7018c00087070ac61f2c24a87e684fb09f41ec45638f36018a0cec5e909f62742031c0630002067438387cb0fce582ca36419d833a21440004387a5d65dd410f419d80c6000438387cb0fce1194b05819d031e1f5cc4f95a914da62042d79719012a04c4bba8099087206ea0cec70700c600043e587e7114e582c232838714da08740ce84d10b5a158c25a419d833a16f22b1c02b2e32025496484392fed0e1e38380010f961f9c3eb95a9156e06762c885ee80c7119400087cb0bea17bc277879519aa16443d8819d0f3e17342b19299153655ac342844b00c63964bfb81bb0932027cad4855880c70e1c94c84ef03661b4c031821314011a163d892990b222a6c2778cd50b9a1b5c342854325321644369821307b216f412384ad13d91b4e9e685548ac700043e585ef0f2a16442b18513153614b422546af8aca2dfa2b1c0010f3e1e540ce87cb0bea17bc21c85630dae13bc2c887b10b9a144c342ce592fee126429545e38a3e02f464845638dae13bc3d885cf0b9a4c3c9e686af2ea113c6af884ef0f623b5c10995a107b10676232819c838f071c77882031e390ebe4de8d751359090e1a38c88833b1f6c00087cb0bea144c2f787b10a361e542c88a9b033a6254ab581bb013e1b6c66a85cd09e20e0c38380010f961734ac780f3005217d428b8aad06ee17bc2af879f0efa10742df8aa5089601d412683c904ce0ce41ec95850b6225bc5698243075e1aec3de8943128a22fc3fc870b0c26158c1138c350ca230da2b1cafb16a22c9c2818b3c875f30f47198d0108a60eba121c2430d7639343b289431282251445f887f0ff21c2c309856319d6089c5f9865117e9158e68a93c5074e598a121c3af0486158c30981f717ca31a42278c0e8ac723a4473887f0fea33ac58a8d6b089e34c21d7c243075e43248dd93f923490ebe70e822718a6194462d4243960e18045dc419d80021f2c2f785910a2639743ca87b12ad62a6c66a85f50a2e13bc28d87070b9a563c0d9819d09e6018c4e0824904860c2cacc419d8002) (ReplayFast.packedGroup 6 0x45e2781c2ad1d6e1f9a76bcf0322693a26571860b1dae3a227a5c1711e953d367a085bc9e970ab47a4c231046611ac4fb4f418a9616024fbd3271aae1d544fb4f3d81323c7279dcf3123513ce6836870920f93cc60bf8183219938de7e28e3720f13cbe26084c924c53cb604c92fd1e393ca626184cb24c1070e04c81c300463c7277acef523653c76ce089a902da070a259c61f09653c5e2e785cd011119de024804720ad02ee33b80ba9c6f074c8264d5782e2547c9934cbb997646c2447ce371aae223a783ca171e313c0e85781d31fbd3bf60e49020842b05c410a4a5f94be43641ce90f29d1b0c7c8414e37a1fe38dc7464ce59dfa339477fc1cb03ae3fa277ed01f22ee07247464ef99dae48ca77ad10103a64082779cef30396075485d4ef3a2ca073c8654e3783a6407a714d23528e2440a69cce371c510c8619082b3127e34e2778c7cd19621d24776c0990826070a771d29b2a2a16da0b1c15902ae54540b14ee18c1a182c8d84eddac6a67026a0c9fb1a81160626785809daf44041d091ee93ef16f4a5289f69d8b16ec23f85b709a6618275bc7db2c1605c4a5d8ec5314a3adc03f85912e822282762d60b0fb6229c0b8846b1142021ca52847e9d6f5ec40b88a750432229c97e94bb338201dc25f97c701d93a96902908a9d2b07348814e8da3a61f2c8d84e89b36648ca741c4cf2f5d39e612a86c505d10b5e0da82d68b070ae43d59826819f160c067493f8cb24c4c99a855a8b83170449f4dcd868e12522b0c5611b99369637093289a630de46d24cc58f9611ba4fcc42913f1321e2239594938f271c2178429198919ce63d86731a6131ee2158421085e321a2d5cc7b0b5610bc63e416b8d72238a0adc16b02b527fecd489fe9c8b46848b881c92025365e87c91ab03a6406a41fd017107e468a695c2192536347264bd6831961027637a92eb280a02721b7d86b2ad212bc1b743edb0ce0fb217bc24b04fe0bdc961833898f735ac2158cc28d271bf419f406b89ca01ac21286928e5f198c64b46938e5e1a4a339c421084a31ea255c673095529f63ad8786851b0a34137473d8eee1a3a39dc26d29910a0653e82808d271cec39a873d0d26176a31cc30b089514de3bb98ac87bf250c45f89050ef618e429b997c868709fc19d83df06851fd64a687f529fd0e5e45987610d72198c1cb885893f710bc2148d2a93ab0fccadd8e4513a9101e20398208813113c20449af935e62a216bc9fb05ae4de46cb82fc9cdf5f1c1ed4e598cc6539a17ec4fb09f20bf40194e4f849a3622349c7ab0d2523f614299068ae30d94072990f11fa4b142b84a858cb22a1251bc767146d12ae255986a9c8b110c4654e3d8eb6586ca7f4e379c6e072c0e790d09c6f42fc0ea916a9c5345f471491b69c570d1424a4a55a3a629548c146d39d063c9a1b4c3690da53876b6d8f189a3b19e43e587a086d334741b448178ea23872204d8ad252210221efc09f0216084c1ef80ea90275ec4409471f8e3e074c40b4e1d8ea626bc77d4a7794ee485a554d25522f648d455491569c334dbc2254e038f621a7c35384ef2fad37f60fe91630412448a271ca2d02b500e601c948d09c535d601b829905ba35d2120c24111fd37a66248c0508462fc26eed4df1871298e006848314c5376615483d89b5300e401b8fd09b0f0aa413141ff8ea616741e34085810a01f42c041f983fe426c8ad81f922fd07fe0ff906703f6417a6c1c2c12cad35d60828d750ace4b3a6bec7450f4529de6ec91eb14ee407256ec24115b935e634f86a70e5530266048e3c9aeb041414c894a9acb0e341ea4d5d89b228aa6a8c3d907aa28acc2a4d3b86360a34a1f4d2f8a3a009428a4d1f8d421aa439541fd83fa080c89b4d15809a011c83a4c099812107c2168c0e9a033eb43068f2699930facc858894998f1c8423741e183c211ba655c3f308dd158e21185628ff71d9c1bc87fa99074a6c10c4c75822631d40af41df83be2ee263ad4772ae131b6914860d234129fe81a860d1ff515ce1cf85a114fd15c62b88572986b113c9464b1596ba2d2420f8b1a95bf4e34964486d995a21b256dd93f18bd2b565dc85ab16392ae627784f50af12ade2108d7c9567521c69984291ad52aae3c98756954f52745a28bb108462d62552c1132ac12a8e04099a48b5b16b44124a97990610b46974a8f850a0f62539c0032acd29c692d860d238122be0c388ae8ec71d943b187671a8d0dd61ba9590949b4a2cafc4a43b36258da51ac3eb1195288e3bf82d304920f0250dd4871695077e0ef8b8e94030fc41f7808893f310c463a49dd884e10b459b49d1a4b6496430891c0939b2734607845319b927362288de8938f2ccccb38cdc92eb1eac4ba49bda93213da4d6c9ad0c1a183c93449ada3aa182c8e949a58aee15d40444991858600ca4c1c7b1270525ce57f8b050ca62c02102c71904092556368936092631ab43a989f926dd027697580c502be02742ac49219e52072474648e99a7644f2450c7d702e21be46364879995641ea436ca2316d520966e785611c05205e40b831b063e3ee240bcaa31f7d1c7e41290e5063a411a074c10d01d112e640b84c50972428a102c71f0d6907fe0ff820522512146364885090bf137c26d872a90a30ae43fd482b8dea157237dc6fb234203f47fd46fb820203ec8094557889a)))) (q (q (ReplayFast.packedGroup 6 0x91e03687e3048e07b2124cee12499091e12382492a2a4aba124c06d0fc609242fa427980aa11e44ec424984f2091c0d7806d04921c543918a6325ae0a2c16196792f621d3c987428b84f2091c03687e31ac6112c33982490e461f9477083051de9092603686cf048e09e42ef866f05160bd403686cf0a5615dc33797b1135e0922145c06d0cde1b3c12382790bbe0a2c17ac5170e561bc48a2930e851701b43f18d6308961b3c29585750aee11bcbd88a0084f301b43f185f5048e177c03687e504f20c14957824684f301b46b187b10fc6112cbd880bd05ea26bc1fc8955049305c4c5240bb808e02ea123c06d03871f8c2f7416d8f666242096c6cf1af214aa07cd189232a0a2c8c540cf83a642c205dc31f286d01b603680f924ea1a7c97d8eb7025a0834118823308d6119405d87e70f9a033cb5c8dc6817749d4353970f253a16442a180bb0b7a27c43e285cd1e2e11f413c8680825b01b407c92750d564bec0b687e1255e58c40968cb12e32380a096c06d01f25c3c096416d80da03e493a84fb0d565c3c2c887b11d6e1f9c2a192af0f2a27d20aac46d08c6086494d87a081f301b407c962b32721f0c19340f982da11b40b6820d046208cc23580f90fc227da07cc16d08ca11ac119820d041e66e403681b5036606bc0aa85910f623adc0f187e70efa150c2db85bd07f21e543cd8f1727d60a241ec8247053e27d4177830715a211e440d867314ee070c12480f9131631dc0b240f98cee03e42648709065a42442789016865b4c149fc827d82f242ba124d147191e43a452d92108387456491b818d82f206320b6c16d0f861f1c0e1806d036606bc23497b107f205c4409930f07b2087412484b12a9d09262c887b119aa16f417782490a9d05b60e1827d00da06d40aa85911d6e078c3f384690efa150c771816d0b9a173c3cd89a3195e19cc41f829d02e220fc0ba818d1dad070e0e187e102da09f4036830588de0bfeb5d930e838709f475b87e7038605b213ec06d1d6e1f2c3f38015255d06b626584c5238d05560368155021e06b493f86ab1c0506b60aa806d021e11ac11080ab0b221ec475b819f036a034cb9e820f041a5ddc2f585250fce11b423285430b6e16f41fc87951e2e12749f583d906ee09b414f91cb04fa31ec15a81ad156617f410ac9fb156e35020d6c1dd107220cc41e89051576251c205827731be36c46c58a270f750556036859102aa150cc40972925d657c410985b70b9a173c3cf8015178905560368eb70fce64b4b6783f902da5c64ab0815482db4abc03641559c0649fa096c45f1e5101b60b6806d032205540968a6882db4bf40b88cc502da01b40f18231046611ac23684650fc24c9c1ec8a2d1aca1d243aa838f060a3c5c144829f042a0bbc070821f30320c1c33981ac842b05b40b8806d046208cc23593270e921d541828cc50fc2119423692fd03c60bfc10a4305a60e354426985b8842b1df43cd881b042a2aa217fca2d25fa05c403b8d570b7a173478b827d09690bbe01989a712690856a4e8ea3039e3aa488d40bb8b76033c762805501761e8a0d6d103246a37ec8ab41938b7601544d4416d80da056e118823308d605c44fb411188d6355a067c7470b6d03068118e9522f501ce91a90f9039e45ca036c073190601cc6628eb71b3619e4687806d198a01cc75b80c10cf2366c975830502263d0422f84470fce02a42da875130c2366451c40c1842a01ceb418cc500e601b46588aa50a32044c060945b09e6044cbe097b1019e60646aa816d0b2a3d32067c1ad29c10306bd88f2c80e75a0c06787e1002a1df475b806d00e6117c2318cc503c635646cb86e705321bec0c688e904264bf4ce0807708960b5406040cf9d6e1f9c21d80cf253604ac51740cf9d6e1f9c21d806d00e6117c6628ef2818340a40f18e7310f2022c18f80ce80e75f042238439303205b42ca87e7002a16da036ccc500e6064c039806d198a11a406096311d3e04442e785cd1d4104460398cc5018258c4658806d1d3e0bfc177809908d23adc3f38ef1005e008c0ad40c180e6331464b806d08d201cc088823705de0d9c0609683065a16d40b3899530aa4c9a196c7550b2a3bb2060c06d046e0bfc2348073198a3adc3f3832d0f9901ce231806d998a01b40608cb100e6352a060c0c108be34aa781d03503924752695cd2b02ad03060368cc51d6e030400a87e708be10ec779cf2f0cf1030666289ac80db3314060806d0327366c0ab81931a5704b499340c180da3adc0608d0f802a343c3f340c188be355a036c06d1a5603040e1c79f08dd030697e81c280db02646628eb70fce34ac03692fd00ee67047798c5f2e325294b7a80c12d9655da039d2db08dd01b66628eb70fce34ac0368c5f25fa01cc79e406daeea01b47964d2b88be47449934cc59e963c0c78e8cc508d234ac97e8f2f80ee3ca60b88812998b3c747818f4b1a564bf47a582ad33823314bd8817114ea269cba049f9af6205c44fc4f1d9e061f0c3d68f4b25fa3554975817100e20864ab59818998b3d2c6628f029de70264b8c92c89b1f182c8cf4d55843a086c0b6981899033204794926b098a497a65dcef3197532062638f2e94833ef482181d320dd1b9e3738a411e751d3e64086d700ea35543a7852a98f75d546c749f994ea3c72339c67318f627e277ed1b31dfa) (q (ReplayFast.packedGroup 6 0x100416f82952d2631fa026c04d06b6003424186ab0d3614ac083818505aa01c4187824d020a3c8c79080ff0a0a3afc239894b101601a445499af0ac25cca082c2d506b60194238880910825a640c2822f03d23c6a026c04d09762ad2069c3f300320a2400587530c464bfc05cc3c1253659b200cc1070d5a1d4c144800b07e606146be80bd0d36188c1148019061a0d6c6cf83c103aa007c7918f1515c23c3c1c08f13138a35d200fc1072d32007c94d80d280330a241f98753001635f431180191b3e0f04123401987e60a24082800b1afa02f4356869b061259ec1558395003202e478a82991e2502e6b4c96eb03ce034a00cc2d5020a041c1f981851afa02f43be800d007a006478a8f1307d229e44458313100653540258f108033041c006803d2d325a6c06980190312025c05c8995055a0134c8642898f961d4404a40d39dca1844773400b87e606146be80bd001a120c35687530d36187c00583c32cf656c406989770cc215b42878289137a0c2427e869f16162d0459e896b1d82123c19e93ca81a70fcc6be8753078659ecad886ad083202f478d822906023bbc06984011a590c0603296bd2d3204840f4843c80170fcc6be86ad0d361f2c00589770ada143c155830b07e635f43a98a030d5a1d4c70c400b8f96003424186ab0d3637b41f987cb1afa188c2fa84fd08c60c0405e83f30d3e0194005469f8ea60f1406996608017075408380bd0efa0034b5e96990762002c2d08f712b0656943a643299e1e0ca41c0816487633d0c3088f3e85531d443a5874505520ec44264677801a39fc79a8a1d1f0d18ee3068f7e8983019478980fd1ce911c600694a31d7e3c121add6c51ce90ab674b8eab0c223ab212bc6232a7104160328f23020a3c4a0eac7090c760a4c7994185830a1c9c792404d809a011c7534107801a13042618fa481a7003424193c0817b0ab43cf81071bea0ab405e846d0f3e1d4c0298256817b0ab406981070d3e041c06980bd055a1d1cb90835a81a702f408385110d02034c7c18f2703aa3b2a083c015055902f61568107002a5c841ad82ad002a041cb908677032a05642e687530c461e7c1e0847100fe099403880bc8d3f5c8433b454f9f4e183c793435b9abe3c9a083c2ad020e014c00a942e820f003424186d3113e0ab43be803d0ea21ab434d861f0c42005472e85cd0b9e14443408353002e16f425a8ed52d1a041c9758a8b06b60a248e597230d3e0aa42a793051ed11b4e3cd82ac86030c046cf466f8fca596a1f2c3e512ed0fde15583c125bd008e011964a83cb00347d68f271e123d147b98ee909860a540f283f6855b0fccb5182ac8a1f147428742ad8ea60ab4337874f1afa5ac4369466f8e3e0ab400684830d561d443a9869b0e8a3bec3a78d7d0da6014c50189770a5617b4337474f88d60ab238fc2ad0ea6188c2358d7d0da6014c50183c50e3e0f0a369c61f26ea526c4b642ad9a021b4c2888745055a1d243e585ef29061c8e35687530d36187c2b692cb0e4625dcb2d8a0305561c1431c47498da6003424186ab0d3614ac41846d38e8e5b02156c7510ea61d1477d82ad0da51d1e422807101a11c7e1808264830b061c0c28f148e1318ec7a947058d56188c31081b9137d1a7e02580491db11a0670e96db1dde073c75a4677942e3c1c73a81d11ddd19be7848e8b039a3b2a0a9c1311441008e011806f02a5191681d81d91f6d16e62128431181d15de1f588948aeb284c0b2454f8a9e3c540bc8ed28a9f05dc0c18eda8a935bac2e896848a8714b42f643e18eb624fa169c77f1ade0b4a1abc29906ae4f0c1f0451988562fea288d6d11cea3c640ec8eb489e339bc1ea44bf885e10c45de4485806a1c249f743a18a3614440b640218052008401382c713d102f605e85f486ef2acc1bb89c681370e8404d447d885e10a45f44377889e273421788aa865b15bc2fa432b95be057a0ebd01f039245da0e5cefd14c2075c0e58fea864f4b9c25a431d860e360c67d80e682a30e64041815086235c645b442f59b0658e20d8ca57036200ca151c3271d490a0e3bb951d0f15083618f831b0419090e6719378845b05c497e92af3382064a107c22d04560c420aad0ff203e074c8d840ed8486337a03bc85710e501b62a4870480a7014c036846d08d20dc41b280ed02e24bf47948399334625bc03b40ed80da014c1b6846d04364bac0aa405380a603b42c892af261e4a7493a970f1cba134425a84fb13e2276c141936681db01b407681710fca3d22076d2fd02e2014c17a97b10432087453a8077338227e496d80ed134e066c15185bd09a22a2c10742f5a5fa05c410c80771025096e3228ef6848f05640ab807d2e8d083e22f846b1961083638f906a825b48d48b981d12035014e03687e30bea05c40368247046208cc10686cf00a61c541528a2b132a217c2dd4053848e01b4106846b046208cc107832b05ea096c02984650fca04b438c89a5053e0fec036890925fa01b4367831d0366361218ec1292f5212fa096c6cf0e5604b4378831c86571b3c2b7988d1aba19ba193c31b1d190c76c4f832a841f091c232846b046601b417a820f2ac25dd404c80d30d9e4e941068053063a0a94ba68d56863b347c242891f23961bc4c20420d848e0bd41068528860b483490b831d21290bd6036828b8fc607b213ec17f04f9) (ReplayFast.packedGroup 6 0x14003800f00e2007c0118117143e19dc082875300e2045c1e3804f00a611ac3ec95b101ae18045de402383ca003a00fc69b00e2002c35187530c460344bbb846b078609a4ad881e50e56125c7b38f871e8e3b3c78682d9039e013a007c0070d5a1a6c007830d003e045c50f8677020a1d4c08b83c70d5a013c2098672803f003c00cc00b0192079a007c00b0d461a6c3a3800f0e56070a007c005021e001c3a886ad0ea611ac1e1967b2e460252003c465000b00140078019000e144400f80710b3a07fc23495b10016187c5a08b43168e2c2c06986530511007e00780070a22001400c800b0ea6187c00f953d078656c41878b4116862d1c5858b4901a6194c12b99ae803f11a4002401980163acc2b696c0801f001431192ff000e08bc3a983c700160034241861f001e08dc06886810c7e11a4ad88b4116862d1c4b586530031003e002807106da0aaa003c463000b003401e86ad0d3600e400f8023061a14442608117029a287c33b810502ca001c262879d031218a43838e771d720d640be8871000a5a1a003c105001a3d1c7678e8f2a2e0a4c003817d147a123c007404f82ca002c30f8b0b16322c5c329951680471d143a8874b0ea6007c01183c3009e21340058747294a5b02027c03900461d4c00f83c3029a56c4356869b0612002c35180d10e56125c3078faa8047007c01c86a30d36008c08b965100e21d1c39587d71279008e00f803900161a8c35687530d360c240a683c701a2019439580230d0259a47c38ecf1e1a013ca8b868880470d4c04c8106803f1d4c01182a9003d008e3e5869b0d4600e4155872b0e8e1ab43a9830b08be0f1403480231c310aae00586a303871f5c3f340398016032430f867d0072298c3f185f48073002c064861f00720aac34184df2d8100e601c82ad0016187c33e87510d5a1d4c3a297231df6070a01cc7cb0016032401c81e6855b002c2e3403988be1f2c3a887530b3e025200ccf871e563ddc7a38ecf1e1a019400c829500710a267a3825785be3a3a117c00b086907a6082818883cb002c48e41898016187c0b28e9315b232d20a6c6ad0d360c2400684830651045e3a98623022e09a2034c6ad0ea61a6c034404d8016187c6d0804c822f095c1e141078d461d4435687530e961a6c3a296510612247c975807f07960f6a026c00b0c3e368a00fc01f053e0f4a005c00b0f3e4ed402640bd884e1152005c04d001611ac3378d7c809b002c05e8199009a045c26d80890ea6041c14f93dc820f002c05e846d0f3605340838134817b041c0a6869b0016013408b80bd0efa003424186ad1f5a3e0c2358f731afa25dc330856d09ba0aac041880f1ec60c2440c85731d95041e00581e50332013408b84db0112041c0a686ad0ea6188c23687e51d02563c71881e9053e09a40c483c283d30534026800b03ca136c3f2958f08da1ab47408e310fb6035c3cd87e103324f1c49885bf020e157c11080bd0ea60f0450f95150c2619dcad888eb154e599445f8e7d32f9041e235800a809b002c23681e9020e1e6c0264107829a07a43cf810711965452083c14d03d21f943cd87e10f3e041c00581990d361aac0068483293e08d43a28229902e17ba083c753078602f431181072b62099c1e483a483d33c040f2c7e107e635f43f285ef296e002cb2483f90469013600684831bf21a6c351872b00990536232800b87e64ed400540d3801a3cd43148f86801705341f9875301a608a41e0800b03ca065415389850c464bfc0f4879b017a55540068483113e1aac34d852f1e4e3ec47b98fa71d163c240c1829d0a0a25e419e422983ca4a6c11441e9801607941f9814d01a607a2114c3f32cd907a60ca87530c4654541e092ff054e16744c2807103cf298c2fa41e58fc20fcc0a6953d01a656c43a983c5068a02f43f287db01ae187c5a08b43169259945a286e5291106261eb96f0829b034c237879f001504d6356869b061200342418f831ec63ec47a2863d1541013605e804c820f2ce45a296650ace3eaa082c2d905ba39da069c015001501a61e28638809b2b5c0068b89173e12445b540238e0a17ba00cc17d0031007e3a8874b0c461d14179884c8033060c75e400b87e635f40058019003e008c4bb87492cfd008e3a9808307ed007e00c800b07e635f400f9555010625dcb3f401f80320fcc6be800b07ca1f2c00c800b001a120c355869b004637b200cc00b07e635f400684830d5a1d4c34d8019078659ec00f967f12ee198426e856d00fe5c8c407401f87e600646be8753078659ecad8864f017a1ab434d96c10abe19842b6850f06120034241861f16822d0c59e8b4516161da47b593cb1cfa1b7416d88e28033002c1f98d7d001a120c34d80192cfe25dc33084dd00fe203c1a9968480331f2c2fa85ef2d821474391400b817a0fcc6be800b003225dc15282ab0cc2007c00684830d3601fc26e880f010620641f98d7d003225dc155800b017a1df40068fad1ee63d1476585a10299007e16a8f731e1207947a28f4f2dd604d47654019acfe002e005828900320fcc3a98d7d12ee0aac1e082a52536551200cc6ad0ea60a2420c800b07e635f432780bd001a120c355869b0c46006439282af09a608a4069852b06b601346cf83c11e36007c7918eef15c214142008d28803f003424186ab0d3614acb4c83b1003e))) (q (ReplayFast.packedGroup 6 0xdba28ac44314691346226845316bd04de2898b35026e17e4594413789a204dc59244d18a2617f459a4137826e2c841e38b1f08462ccc59387e116621344597929d12de17ac5968b231a2e1af445844d1ac0204dc20e8b21084628d458f41378a262cd44b28137165e17f43008b2515e213d4352930f255e05c494c84d1095a06cc50084e2826f145445d8513166a18045788591261e05c424e851916621f841f98d65326a4c9c4b08137036609b44e598df165914662898b35117617f4cad8b2512de2cb228ac92b1276584459987e116622c9caf18513166a17f4592861b09662cb2289d6130fb61f745988b2f114e582c59683e11649144632c8b5687c705e4bb483e283cb1934341418583ca0612287c76708465dbc1bc88828a0b2c4c59f8b9104aa1cba26ec2c7132106560ca8b1489b71d6cb0e4089aa262d7c0a68d9480d3022403444c3933635dc01944c18682504c9d244bf889e65d439a9330897723b460d4497834e1d941bc84230f7200fc49d86952999123e3718dcc8197193c32c80ca89171f845e54485813e5eca117c8bf045d07360e6839a8743068c0d28c0e800b00141d04473800a150a121c00504850086002802082db00140b64471800a34ba11fc005047d11560028a42887b00145554435800a31d2102c005040910660028982880f00144aa43f9800a29ca1fbc00532250fa6002989487cb0014c0743db800a64a21ebc0052e910f2e002897a85f7001417d40e9800a03a21e3c0050a59085e0028216878b00144fa43c3800a33521dbc00513d104be002812e876300149bc43a5800a62a21c0c0052f510df6002989286c30014bcb435b800a56b21aac00530390d4e00292d686830014b814329800a5e82193c005121d0c3e0029574861b0014b834301800a55aa17cc0052e350bce00292f085db0014b1d42af800a5532156c0052b5d0aae00285148553001449c4293800a4c02144c0050d69095e0028756845f1aeccbe4229963a4a5c5a541ff8eb6079a0fec943120a618c39d891283df1b7c28941e99252014a0f3d90112bd01ae0d2806a83cb10a42188c8483ab075428c8bcc83ab014c25f41cd84123b5a04bc0970735070e27a9810836310a41a0872d0e6659720cdc1a32ff2364a0ccc6e50ca620320cac9dd161a108c5854189ac6a06c20c2cdad084a32fa0bdc1a5080d053e3bc8116829b068c51941358e062f6a08bc6dd3255041e89d81f503e24172082c04b12be2b2206bc29b287d034e27a985a81930e6c70f8463090902e6258848a80d301a46fe81f1224d02de4538e652c16659204bc1f7041602563229070811307dc6fe406380c6080c0fb820b20c5018e044806322c502260f581f520c9021e1f58dea81070014c8a4071800a177454d406f88461fea026c1770099008e212802280d307ac0fe4065830e3cc2030c2ed15b9013e72e8a4a809b07bc425403d873e2a0201ccca106c1008e46488fa803f01bc4f0401982f602da00bc7690b49004667188ee801f11a4750400d9d3e366a005c6c906f9001e01d87f0800b00340038199000a002c35185d12ea6136c00887d71e3e1f9a006c0051f5a001c006803d09061aac3a9869b003237cca4f801f1f62003cad196af029e5bac40c8395002e3ba42218049115e0be409a83b71ee5003e0028fb1001a120c6f98df909fa3eb400386ab0d36187c3108ecb001e16840c08743064e3e84394802300c214e404b98c6803f003424180051bf2002c0644019800a3eb4003800d007a00e47d880192d5e5bac1ca80171dd20124457801e803300147d8800d1f5a130c003800b007a3b2c00785a1030200640268e8b0a0a3e9c394846b1ec61e74b4b80fd150e172a026c0051f623eb40068ecb0b42060400784c3000e00f4b948eaf008e0134394846b1ec60184b4b829b0b95013600395110d461a6c7434039800a001c01c8ecb1a165aba01cc00500723a2c005800d009a14140648fa6809b00147d6800d0b4200e474582ad000e1d445b181cd1e1225c42db40398016187c33e8707001a00147d684c3000e00f4a8897290a8e0b541b68eaf00c23b2c7b1804703024b3c14c801f88d63dca003c007000a3c9c032801f00165c64a5280390112136c002854e8073003400280391f62131401e8173032a066c0c78ecb1ee63ba408f829d113500e6005881480470014006804d0d2e1ca414d8f62803f001468040198016187cb53400f8016187c33e8005001a3eb47d88ecb0b420132002c005000f1d4472e4005800e0064038859d001e00143a980b908d2001a00cc007055611a4572400f88c6001e003807100321d4c2358ab1001e1d4c00c800508d60f040b14019800e1f8c00387cb00e2008c068801f0032001400586230072099404380830a9100e600684831586287c31d81e91f5d008eb60801f958e001200cc1e5000d003e3e58007800a1d140078191000e08a49e34007800e079a007c0050032003c1db846e801f006400786a3029a1f5c00386ad0d360c3450f8677020a0594002800b0d461f9c3958843001a3ebc3068f948033001400c83bb02c5006600580050d361a8c00782ab0e56210c22f8185000e130400684830d5a0c2c56185ef03aa1c1c006803d0d561d442f483551f5e586430684c51ec202ec756400f8032001e00287512c960252002c00508da) (q (ReplayFast.packedGroup 6 0x29ec3bb816b1a8a0de425f8951129e4f5c45f88b310b2552c31695cd32fa57fc23a82530ad615a42e48466897f0b9c6c09645097e114461944bf85ce3604b22844f097d05ae331875d0dbe1ddc2bb824d0e5e182c0b544bf8b6633da173c4bf1c2a5e9421b8d450876384c2ec8cf70bca38543768439193e2e0c0298c3308a60b9c29b8e108bcb10742ec8cf7087610dc21c8e13193e587c70786e30a6e0d1c7088a85114e38322ecc4bf297638522ead88b128514de3ed8e150baa14da12fce130bb233dc12f85e50cd9097e12f8e128bcb384c3608e0a8bb316cc29b45d580a62e0a2d9c5fd022a375a25fc4bf170514fe02985378c0230ca25fc60103d230ca1efcb6f0fb22dc2196d57b01250b9e3b0877726150aa61c582e683cf16cc21e41278d521a8408682a88087051c02140938de62c240498b030e6a2c1c39181e716021b7c1ef8aef0d92250c45f812703fb167409b412783ce2c0439a8b070de62c240498b0307be2bbc3918943117e171432794eb024d079e3798b0901262c0c39a8b070e4625044598943120a1dec0fe8b050eb619640a78a7d093a16fc97781e683fb1bcc39a8b0707be2bbc36481fd002a04ccc9c819f065a2bd415c806f0e5a2bca196c735160e1c8c0498b0307be2bbc4a193d7065907f639a8b0701262c0c39183df15de250c9eb81fd15ea0cb6c6c8af3059e2bfa0fec6f316121cd4583872301262c0c3bd86190dbe0f7c57786c912860ae4cb984e103fa2bcc51b806f0b0a17540cf85e915f9024e3798b0901262c0439a8b070e4624ec93d935d0a6e1cd458387230de62c2419681370dda024c580877b12862414b6e84bf0c8209b447a8972897f1cd4583872312761bcc584832d026e1bb41ef8aef0d920adc3d380931602186448684e1093a14fc57c882b29fa033473885e5097d14de29b8735160e1c8c49d86f31612024c4a48b008a6f1bcc584809316021cd4583872312862414489826d065a1dec4a088b32dba0e2c47a8b050eb660043c44093865a04dc39a8b0707be2bbc3648723127649ec4a193d70de62c24049864f0ce22c1457f875b0a6e539c31696dd1c9e2bca049c6f316120f7c577832d026e1cd45838a4915ea4f6c15b86ed0e46250c43293d715fe44946c48af3085a024c73c928915ee02ac241988f024d0cb63798b09024e1764196896f1601176657e832d16021bcc584860311da2be225fc6f302650cb63798b090dca1dec37b8735160e1c8c4a1890506ca17f40998af909ea0cb40e18519093a193c3208d8d04da338a196c6f30e6a2c2409985fd15f20cb494e43df897e04dc16083df16061b4439943df897e04dc39a8b070e4624ec93d86f316120f7c9ae95ab16010f7e57f8735160e1c8c4a188bf0de62c2436f84bf026e0b0435d939316020d743e889052682194413683df06761c0c57c44bfabde2bd439a8b070e4624ec55d927b12861bcc58489ab089e2bcc3938b030d7612fcc568739186a17641e38afc8e4f1bcc5848735160e1c8c49d927b2bde2bd422785370e4d1cd63798b09024e1bcc099929d12de2bec2f58b0115ee1f845828c4f15fd1cce3798b090bfa04cc1aa8af88e5b619ca1747278fca2c12391caff0d8256d457d46f38de610743ec8b070e4657bc51a8aef085a2bca379d60b15f62be43ec8b070e4e2bbc36494df128622fc3eb86f30e022c0c6d281368e4f57bc391caf50fba2c0c3ec8b070d76582c57c85f715fa52ec1e38e65026e2bcc0cf8621857601ba139c2730c411676139859c832f09cc0cb471f84e6261a1dbc273076d137613984dc898709cc261419d84e606720c4c27303111c5e1398f1685df09cc177470984e6259a2b8c2730ae11c161398a008da709cc54443c584e60f12366c27313e51b1e13989ee8d6b09cc4f6411584e60452356c27313b51aae13989d88d4709cc4e7469f84e65c2234dc273136d1a5e13989b28d1309cc4d3436384e60d8a341c2731335167e13989988a8b09cc491403384e600ca1bfc60f24450c56306837e8477496430791c0822f1d6c35d9311128222cc4a188bf120a186436e865912be399c3bc962719ae045c2cf870b030e13842a288d1100a0c5411d826e822f1b7432c81172c1e1c2a340d60b03d230bc4538c290d021f6c616468183d20acc61146238c46467233bc615123519ce0f890728cdf1ae442346619412591232fc7770e2d171e36185c68c9b197c32d85508c971b1ccc895b48c8b1b84cbf463f97ea53ac5f6463d8eee57ccb22463b945e086231cd2270c1648aa169c91105a5188e3078d8e8c43000c4e082568c3f193c66745cb8862123a2e3c58709ca51722ddcb4700a62fe430085ff1ad2582c69f45a58e064caa2cfc299053a1c32175c10905d505b60b683f6876f1eb436683b6896723b4259459da7260a1433f86fd2b920b3425889e313b605bca784573898e566a2b6c99f2e1a2e6c3028b8083830054b8c415d838205722b0c0150ba1153e02981368a93014c5d945478c022d2a2a1c3071966360a010c6d10041035653280d48a73183c306923a8a630adc1a385308a5f1b1c3b187b88a5b4f94944451daa2636520cac67303290b8e36494312d8e0b8a23dd73908f617342dd4519a8aa242a1b7cc5f02c9065e37e82850c96193454782b109a623dc0cb899502120ce202ad86b00aa) (ReplayFast.packedGroup 6 0x161c1118a5d14b2324c6b886c504aa0de420f82b90fa60b84274941128b20ba414d8433043e02cc0a2880b075621a442b888110f606a49eb8abb0e8218bcae584890fda08f418d827489d3107c1bc82550b0e1dac431886510fe25d44a183a70f024a5c6e987e11ba910ce3e982b9083e0de412a86c50b0e1dac400880b086613a4174886310fe25d41d387811d0909d631a827489d31f4c10f80b288670ae420f837904aa1b143b58869141a06ac05942e18b0e132c2628562843f107c04784e9043d096612a86c50ed6283417485a10a59088e0ef8079017e11743278259044617dc64e94eb1d76193ca758cb90ca21f7c65e425984aa1b0c00b4223994610cc66141df8ba6088c17381de844702fc22e8053049e16ac2b486c30446161c24887f728c6330a111ca91151a328c61f8e33015e09540d18ce912fe250c11188c710ca611c73c82e1056e0962252c2e71ba90fd6137885b07e911de2528476817f02fc27fcb8f00a61bca05fc56b0b0e11743b584e50f2e182c05f41818b0e12444b181810b4511766a6845d1a6e17dc6a18587144e171c3cb84ff0c9e10cc6b394eb1ad61f7ca05445d9a6e35342fb8d43144e124427285c30b76182c219845d1ad6193ca758d610fbe19446b3421f8b0e0ae41bc840b112e237c2ed40eb843e086408480ea89ff159c69b441589d60f2a173c24f082a17e41734415882a093c21d85050bf24a2c32484ff049d141620a87e10fb22b3a20ac4150bf2093a20ac7e108761054b1a8b9700a651e445e963e882b093c32487770876170c1c59635082a538445e80530a0919de2fc8b948c934bf43f18823049d18ae3af87610eba351a298c6630cee573227fc777087657bc98b98d909fe39f4298866312ae246c459862a89ff57bc21d931731b214c43bb84ff126618aeaff85c305cd13feaf7843b262e636429886630eba39f494a82b52a020294b1a87e10dbe1e9c9eb88bf1c4618accbe84ff0906157c64686492eea556cb8c8131032514c673e87771a0a31040b2845328d20d1c4a88eb127ae19642988ca71a9e396471a43e9a5324a743e187c707d119c64d88d908c3f1c8c66f861f0fb2337230fc6710e4e336435d8cd12b6a0acc4a088b30e5a337c3bb85fd0c3e4b92396c6710e4e336466882b3114e09da393c7230fba337a391c7230bf2334a391c5910f6218045e9813707f2014a338c6710a9e1c8c1e38cd28e47336c3ed85f919bd19c666d87db19be18045e9462d841621e230ac4fd0082111c51a8615190e3b1a2ecc0410bb218542ec81e93332035230ac053190e03522ecc447170217dc5cd85eb09de2b6a020c00b0bb2111c31686152bde1eb41ad81330e4619c444980411b2a3434625844d292a28d46a940418c2a17ec02047238c5a05ac379c5fb187d19c64598671116618b43f08e490c3612cc72046718c5a18543f08acf0c36036a316c5eb2539176600585d90c2b57bc3f087ad06b664b40b884b30bca11acba08219027218ea2f2c1711aae52941cc45d98c0201062238a352bde111caca81bf09661cd43f087ad06b61c1c0b1867d158234e42359375293611b41cc804103161a7a2d9caf70bca3082005c5b30daa1f8422395ef0c0617645918b4d16da113c3bb9645129e22cc00585c32bfe2d9a2ecd5ef0b661764224c4730891180e381835d2f6917663f085d909ea533c30085e580a62fac60f8bff0e7a2f522ecc0530bf2180460b45b38b66371427a94cf19ce0f1c5b88053184234dc00581470b92093c6b845c9857610841bc8a188b67174cc5a856b96e2014c2b4c5fb1841158e3b494010b4514fe2fd8c3f1842257462a45399ab6620c69b4537917e231c35e850b0e1e02ac1a294d2897f0a7c6ec44758a7246a430591a6881b313c06d425f8c1641e2005c00b1b8614fc3ed87d91b7e3704b0588a71b660f846dd400b84be002c4948c148017002c67084bf1b7e097ca588d6d0a7e1144b228951120a641c1368285307e36ea12fc4bf1b7e1ddc0058ce10a7e1b7c69a825f182a2d8c23a8d6d05964a545039293083a36ec6e086070cb22bac0b5840d010512fe3f085f90bfa05acc5e8db2801736e429f800b1b821aec25f8d3508c235b4b668536897f14fc0058dc10d7663646b685690cd9002e005853f0fc236fc3318db8801714fc36f84bf0ac635b4227856b088a110c6e0800b191515ae25f83830ac635b415d844f0a7e1c1c2b58dc10fc236fc3bb9645129e36e4b7486148ad714fc36f86bb0ad237822b1d8d9097f15ac69a853f0b6635b425f8dbf0fc2158c6e044bf8a7e15ac2d98d6d0dbe1ddc25f45b38a7e57bc64586bf068e24bc758826d0eee23d46df456b88a615aa29fcdbd0a7e15ac3ee86011b8515ae12f8c148a7f24a429f456988522d8a29fcc1500060e0c1e185fb02d514deaf78c8a897f2d8c23acd3506f21084029965d1829097e0298b6282d71dcc1738d8108ce097c70a8e131a8a1f7470786bb02d65acc23a416b88ce0b9c6c0825f1c2a1f74707816b0002117c25f8d57186512fe1738d8108ce097c70a844d08eb52ec67b44678fb22e0c70a816b08ce11146a24467872a14fa0b5c4671c2a1f6c70884671c2a1f74707816b1c26582c4538dd707c23832233c16b05ce097c6c0416b8fb238543f18e0f0fc2384470586630d721d741738d810f56))))) (q (q (q (ReplayFast.packedGroup 6 0x2494480982e8123174c763403f8072005c2e987b3007e02b41628329012102b601f85d30072005cbb28091a5fa15b201fc0530f6600e400b85d3007e0b1419480d4807f093c01dc0530072005c2e985ef113a035201cc039007657bc05f40398166024401c87e1007e02b45768e68815b00ec01c803f01da02443f080ad016609543be84ff0b0e289c2e98899252e0a6c4a088ad01fe17bc0588053028e35cc2d38465030e0f9cbd5888504d2201c8fa919303ee115a07fc0b3015a10b401d8039007e03b404887e104aa174c07f85ef23e103feb1a826881db03b46d5403f815a02cc3628039007613fc07f842d252e250c4329411056a1a5415b803f106e187a07fc0910fc202b405986c5007239a469386e301b6398c13097d5059d036e31880da81632d7cafc8bb317722b540588228812302445d9805301bf17ec631409189fe0244056803b0b0e1ae406f8db11b5e2d7ca4381470b862ba206fc01709fe02b401c809101be2edc0298acc81bf198c06f8d27113257bc63940df8cc6037c5dc95ef198616aca1a40df8dc6198c3d485870d72289c48a947b2a7666bc29d894312820d141a58349049a4f5c45f88ad10fe22cc1cb870b0836037cbb0888b01fe107421792cd15a903fe39c80ff0b421e0c1d440ff95d205043c740dfabde2792058d6c70bcd024601d85d301220b9c5af40918076014c12780b08073174c01c82e70076174c048803b1b56005c01c80ad09fe185464480df1afe1f846d78e5927ae24cc476861b04ed037e01d801709fe02b401c8dab0c2a322406f88dd2ffd037e9eb8e590fc236ba01cc03b007202fe5af8053016317ec608409196be014c044403989fe00e404886c101622e0402994568163139c9c5928b033e107401f4091807238240488053177102463028c68807300e400b84150d6e1ecc1ad80ad09fe289c9c5928b033e107404887b9007e250c34a8865016202ce2fd8bcf00a62c72058d28b083a4e2c38182cb0cd250442418345067628fc13f801509e6064c0b78032812317ec97e8c6880731c0c3d9801706b602b427f80b1271623b433e80910cc602cc661825500724e84b4190e08167198c3d48a0f020a226408b8cb8812333047358091113102c665e8e690aa2226432988ed1cbd02b65a580530bf62ff201dc4ff002e17ec0568053034a2ff4631837908421f4c01d8bcf12764fdc30a8c68815b2d2c27f8379144e0ff400b85fb176602b450d86b90ba62ee43dc894310ca4f5c584898f0bde02c436b8b1d04aa0ae444c897d1cb2516428786650cce3a12058c01709fe289c35c87b90bee2e042758943117e2d2c058853b0906149c2af8b57108e1b8c5d68281026d02c6327865129d62eb2056cb09015a185458e40ad8fc22edc33185f7087e2e0403cc115026d00ee46c8abb303e02b200bc03b002e362caf7807881233a4c730403b807612442c3801708ba174c0488b5f00a6235c0449825119d024601d849109ca161c03c845d0ed60b1405988dd11b6237c9eb88ad128a53dc04885a9074636d40588bb8816701e4162803b106e5f72058c4410daa508a01dc587002e01e405f864f08ba35c43d982c5007618945b880531842068c05986050bb636dc270840729d602c2059c8df128a514c1278dd48163372c3288dce8077005c6b8845d00762dc42c385d328c6129201dc5d30d82129200bc0bf08ba005c31480b3119e00ec6e18b710123161c46b403b8166233c46080bf002e18a422e82530c4e00ec1bc807905aa1dac27284ff0b0e53cc46b89630302168c28380ff0746132c4c787fd1012528c05880910e3902ce0598a9108ba02fc03c801701be2aec314825304a2189c01d837905aa1dac30b87a902421d042c6858f0bae048c0a28b8f08426352091c4e506f20ff42e987b50846087c2058943057e231c3f687e90a0e143440584c901fe02c4acd805302e6050c2f981bf02b242f2090c8d90e6e5f645c740b388ba02fc1fe80170c4e18a406f88d9302a02cc2c384e50ed6521c5dc87c11286250446388ad077a141a059c45d06f21dac30b87a90b0e1d0405f801701be2364c0a84e50c4e193c2e980b3121a18cc5d694eb1d8d02ce22e801701be2364bee85d32a2606ac0d49815056a0aec09b8079131e1b5446c97dd033e161c27280bf0c52117412886270076093416a876b0166171c2d184c911a6231ca7980ab01fe0c2ca51835f10162ecc45487ed0ca219ac23b40b38b7e02ca06fcabb11b2370c5b88e250d2a02b2059c24b02e24afc06f8192802f02cc34a813f11b2005c6e18b71015b161cc364017827e2aec46c80b305760af415f86950d1a11741bc8079017e1dac00b8a91151a0514211821f128625044a293d710fe20ec31783ab074e1234243817f053a04843f4814b0fe6014c0d2817b015a2b9c61f4121824604842ed414b8fde052a0a2cd03171e38cc02986d5187e181422386031bc504fe05982bd057e1a3422e8379017e1dac479883310f605143178a1529ee12342438b8f1522014c0d28421187e0eac1d38143027e0a743f482250fe502ce0598587171e014c0d2853e816702cc22e88f3028a53dc0ef8b8e843f108c29741dfafb24e7c712414590f60de46e18b71084233aa059c45d157638945b8845d157638943618017171d01e605f845d0ed6185c3d481df00f2) (q (ReplayFast.packedGroup 6 0x12c414382a102c64abc00a89eb191e03a418b819f0fb61f946b181b316be549403741b38fc264e40d98d630b22076402987b103e604ec1f98171261e138c4b4827909e607ee2fe8b4e83e7014c03c842329be24ec55d89ab026e077e1f992af07f6173c00a85cd0e120d8c23741d980a61f84c9c81b307e605c498784e31aca09e427985fd16e505060a0918483af05c4979805282e72d6c2138bb480f305cc5a580790bf22cfa03cc17300f2151c049407983ae4a6403c8b4509ea06cc352930f02e212b4254870509c501e603c81d90eb605cc5a581d712de2d0c9898e670cb2250c305822e83b32d2403c81d90bd62ce459e81d712de2d0c6278b4083b34a740eb40798b7601e43f08b4880f316ec59e87b503ae05cc5a580790071075e0b98b4b0bfa2cea0b9d60b0fb21f743ed8b49168a05cc4538b4280f32d243b2807909662d0c0eb85cf0b9a4d943db849b16721b245a283691615075e0b884a10b6d01e697e8b37089e01e20eacb6f00222ec20e8c1471a0507262cb8480836b2354a7b41ab896603520d4c5ab15a9068e77f81d6833b1c8422a419b93260fda0c9c05303a90646029847c8313044c19541278d62049a0c3c213338906063aa819c82f718ac25e4177871e24da0b9c3210b750536113820e817703dc05d414b871a0bda025c04b1a75051600489d2809f1a2402741438842213a090c01718a90436608842318d104160828bfd103a34ca082c1031156113c5e8410388a2114c30f40fb8a72359a074ca5f13cd030607f810503b23efc1038fe0815308241059056811f11f4049404d8bf217f4602929d180100663bb844f0fea62b2004c04d00120ab400c808f08be04a2047c009009a0ab497580190886119494d80a8809b002497580190886014a00cc00900323c2c0f482ac80330024975837b009a07a41568ec30f623e4c7758f852efe00640fd847c809b002402682ad1f0a073cb758ecc809b4bac02982110aee0facb76401983360482004c009003203048b48f0b0c1a03ea00cc01900a603040c880091e16000c17c401981820bac00480c12dd644a47f691691a9600641ca83bb076645b48b9808f01d2040c0268e4482070cc493840e9801203046a58019076645cc1dd916d052a3c2cb7580e901f5013616d804d22fd023e00480c11a9600641d99173077645b41ca8f0b2dd6023c07dc2172309023e894916f052a3fb48b480fb02ee012401b80e90206460c9e8831312b220143f984b7011d040e11c8295098e0fd445c831324e245c2074cfed22d203ec8948177009200dc29986ef2302152c8c18d1302060582047cf0b01d1006600480192a2a030200cd1690c1a4612004c0c12dd6053423280191e06117c0048a7e8033053423280c11242085a004c14d08c6052c0a68465018224840a180492fb605e40928d13130220b4414880902e6023c0e488270ae629540868145006e20bc43b8e450df64e54abe801906b213f48e787070011043608683bb0caa58e402986fb05aa0bc418194132dbe02d4102830f239213f42be4173852a0a640a286551c89040e263882d104e200c2b981031ff505360608d4b2dd65abc979846b1a95052ec8380c10296352c94d845f07b1052eb5780c0828b464c0e4900682873f8c0e4913c828340d40e892528247048c7f1413f89be28aa091c1d122ad04861d08c48818319e40908465018238e40e88fd8824342f47f681d90182119433c4117848a096a082d0b1040e411a07fd14d040e4252059c0b303e207d47f082ad20b102ce89b8ff5040e0ab48394011816603fc0088105171e2ee467c8ba4820b17f400840b381fe5cfc05980ff020a1f6c5da41058166004408287db1715041667c85f7320a2e42059c0ff002202cc35e9905020a22c42fb88a7172504165c681f3114e2e1a07fc7d901db1f8407680ad176d03b600880ed0bfa2e92076d8830bfa2e3a066d2af0125004607f8b7f01da02cc0918b81020a2d3c0088121026d00460668b1102462e0407f8b7f01661af427e811732fa246c481844706ba56ac09f8010819b048c0828b4f17021e9c06680b30d7a0ae40a18137022e0504cbe8b75122e1394bc48b790e3e15b20a1c44f068e19820a0c123020a2d3c5c0877701661af408b997d1236245c459927b2c8a11440498b730ebe37bc3c3410582462e043bb80cd01fe2dfc05986bd2bde2c44173843b149a0d1c387891724f6358c082413f84da60fc5bc412381fe1f645bf40cd81fe2dfc36f80cc81ff03fc5be80b303e62de409188a71701048e07f8b7d016607cc5bc94a1128622fc35e87cf0dbe3b1c30080931ac62d3c0fe80ff16fa02cc090c44f2b6e2dda08bc64f0cb255e45bc4105a8d2024a07fc7b509fa17d427e87070af200943ed8b810d7a3b1c30092fb2e1e164404981b503661aac2f08b4f04e61acc3538b3b08c204dc1f9834281db1f845be40cd8fb22e02059c4fd195902c609981151d8d02b62fe8b7c81232e9400b8b9a807f52ec289403b8726062201cc6010125007e5fe8255179d005e01c80170ba600fc00f8053029a06fc056803b0bde3c2c04880d4815b1f8c01c409186b6394a00fc03f16be2d2c1bc801700721b3c27f85d3012215bc066927d24f21dbc099988f019a1274a0298af026e02b433a84ab095e007c54540ad975a1ba45d68bb7277e) (ReplayFast.packedGroup 6 0x1f6427e824f015a1f842bc8ab9140a4f4c0ad90112016170c2128d8a82b71eb41ba9591061a1c0c267855c827b04f4819929d0af104f60af97d3244903ee12680170ace000c05782d509fa1f8416c8de501f604f4a88974b02be091c191413d8fc2408c8198465140a4f4c53f40fb80a60b543e58111131603ec50282210c1a05649e98ef482235444ba5815f0a4632ea07dc98b313a3fca075c089037e3fb43e58fe6803f093c00b87d9000602b407d813d0ace02bc16a84fd0fc2044422287cb08ca014c0df80eb0012018c00f411185b20b5408880c702be2a8c928413d8ace02bc36582e51232230c43098450a16365434a99508223093416c898b204a2a8c96a40fb8c9e198c32c8e511c763674a75982300d503ae1ff8e3a8007005c27e80eb089203ac2228003002e04443ec84fd015a328cc41847306dd03ae00b81110ace1f6412780ad01d6014c00b87d9015a03ec61f988318a903ee056824f002e1f6409084fd027a03ec6a6413d802e17ec0d082270daa111c2b387d9015a108409e86130bfe170c6f1816b09ea25bca678e271a0619644ff8e16827b10841bc81a111d6239c448883531aa0ee40ed86910d2a051c29b8d028243362cc418d9c82231f6400b824f015a32f422386d51b5613f471685c30222021c1f588951caa04f412681b48223014ca238d6718c617242108227034234840ed8603107a16b4478861281d7014c6448ca318fa2f3c47085c3028e089c0d081db0c2620d447340bf80a6359c63181a12151005e3ec80171b92005c05f80eb0bb21f8c72a40eb81d62e940ef80530bf60482075c0eb325a2e6a075c0eb0fc202b42e1824f0fc664b4723861519520ae42128111088a24a428e8c4b037e089c8bc831122c104466a9805306f2051c50c8c4a81d764b423340bf849e35c405f992d1b2902fe1278111049e02fa00bc24f01d61f646b8824f325a365400b81118bf624a46084017802e3652075c7d90fc602b43da811107be373c0ad8d3700a630840d080eb1926002c2ff8db682b704440ad83c71b89056e08885fb12523082088c11102b6666472385fb1252318a0adc017325a391a088d92d0222005c22285d902b504460568615195204440efc44502b7021cb758cc882232e6c0298d532a2603ae1bc8e590572107cc8440ad8fc21f640758bb702b603ac3008093022203ac3f080ad0b2205c44b797410bc9056e0ad80eb0071056e088992d01d61f843f185510fb204540768b6c82231f643f080eb176e17e43f08b9701d71f8407585bb020f111451a40eb8fc21f641ca8053159e1f841ca805301d610ec12795950c02314460f8c3b0fee57bc24540eb8fc21f640758107022218046d741118fc21f8c3ec80eb020e089c1ca80530842154430085ff1c0e4a743e585eb1ba65a0ca078567218e627487f4107833e0e5402987ad181a319c21092570b22275c62c83e90ef61c0c2048be281d71f841ca80530fb203ac633929924ad03ae30085ff2532381a070c15b26d900ee01d815b02221e54119871702e20384235846508da08c4083829f1aca077c03a86d72eaa65bc18486b105f20efc029806f07ca0a4c17780ea83bf08cc0b883870076056c08887950b9a1f84070846b08ca08c40ef86b5093217bc34e82f9077e07cc0ca8e2883bf056c11981110e2e05c407087e50fc211ac232802b005e164c27682ef2b4616f4ac283bf099a014c03785ee8077056c11981110e2e05c407087e50fc211949a3803b2c6a0e4c6b183870056164c27685ef05de16f4ac284cc820f05c429440e181c211ac0eb40e182b61f943f0877d08d611940b8846d046208cc0f1806f0be2083c23d84f30076041c01282f301c248e48ad924514de443a070d90f026e12cc0ef8deb12c25df46b2829313d603846478c7b033a0c7c0ca9044820f13dc4298106841f15e4436915d244a063491e420596ca00445ca40e181c20bba0fec093026e4a5426841f380a601e2042c7070109063614c818c83bf37ac03c41d9871a63ca0d9d51f07a906be9b4898927b1004e19c801306750676a3891e7074648d2083d8611d0616d207acba9174e1542050d7e503ea07c481c40958d9e14aa030d63500350036236836d00c2118c0068729004a26b40ce97211a9501863f185ef020e018423681b30f6202540298d63035e118c23480f4812b1ec408387e300c20284236836506da0dc40ec85df0186118c234871b0e421ca41c0963d05120b4c522819302aa183c04a88490a7a2fb20ecc10700c211b40d9c4630f41041e1b9836d28ee5f4c38d847080c30a2c4cb806081eb0d941b6846d198e1c6c07a406188da5c8409580a106ca0db423184690e361c843f187290492064c07a838525ee01841e040f58702288c1388288814311b41b281e30142030c0d996eb2e42041c1b6823703b20e541138a532fc600dc23487250e52415456280f5115d076605081b32dd604ac96d81e30e361c84a81819a836702840f1836d06ca08dc061846d08c6025a050c46d00c6078c1b2837301ce49c4014802701421bd41db85f506a617ba0c0c3151c8646fa037c5910f621f841f983f902e2116c3f283d9255e4c3c03c81631aca077c0c080150d5612c4256828713d65614571806f0d5e2ec2037c1df026e1ec42c883f900f205c41f983d91aca4c3c22d81810d56))) (q (ReplayFast.packedGroup 6 0x33ca119c0031a4d08c60018e62845f000c700422980063822112c0031ba9088e0018e68843f000c66142118006112a107c0031ad507f60018bfa83e3000c2fa41eb800631c20f0c0031935077e0018bcc836b000c36c41a58006314a086c0031c5d042e00185f081eb000c3ba40a3800604345fe408780d25bac07a8087014503d607a81f70406458207ad1af03d645d2051c1c700c6078c15680a300061f5cbd2960b066632cc0ca40a3a506000ca5f8195038e018c0f182ad00d25bac3d081a500f2028c35086a90d660b1c16082c306c21514081846f060e0fcc1e783cd1a3606d409d824108460de4ab48b8d1732629c5d540a3800652fc0ca81c700c6078c15680692dd61e840d295b3154e03d4085835d06ce039c0fe80a303be15343f387170301077e0018345032a01e417d8ba301d256f41f98d1a81eb000c0ca95b3154e52fc03c846f0a860c1c65983dd07e60f3c0fe88211a3603d43b08710836b1aa435982c1024e0bb42a941a580c6078caa380692dd61e8403dc1e300f5067600181e082f739b430e846e82bf42cc0e7912882b71c0437c8d18829f067474e413d8e361c841c0413596c200445bd4121824204d480682d9200504d616f82dd23b904868f5921705b64072088c03b2935041e2bc89ac81f7188c306837e81db55bc839407b8bfe01ea075c6b30d4e13ec27c98e90d5a0bf42cc825681a31d84aef94e6819f16442bd85e0815b02b463280930d76033c6338681297615942fb8be3188e172c73283c71796067c2dd95ef0c423032067c707015a5dca066c4f30065031e0198689150503168dc81f5213102fe0f880ce8163452c0f891a481130824474401f8c1e007a035d4bb0c3d01361518304808b3a44020c20b03ee41b2014c0030fcd007e30690a4802f000c2f7400b8702277c144400380060b9c21d929532861a6c3e180828007005c00f800300521f2c38380011c3626b2001c0030c02002a014c465002d002e00181070016014c5058107002e002c02981bf02c6007c000844700061eb423287cb1a3a26b453884350bf201342278134803f041c00580530006007c3f18822803f007c3e58016803f000c2fe8601020e002c02987e3253a30aa00bc0030bf2005c08380ad0006002c02980290082014c3bb87ad0c0217f45f78c230d1e007c5ec40418c02300a014c16b002f000c3008017020e02b400187770f5a1f8c005805317ee302c622868f17c217f4615801f8e060fa200bc107008a007c05680030b8617f408380170ebe00a432c88e50c7a01ac35f86b90082565460c40418f9e282c0208bc280d702b430d8933120a053c24e88bf0cb2000c458855f2c4e0c6c0358a0b182e2f6c27587030a3101ae00187cf0fc256542d981c3182500a608387e100061f3c01195950b6612ec6094017815a041c00187cf0d7a159c45886010016014c00b80238356310a00fc0530015005e35e85670eee170cc9885fd1162309c4b78c4c8017002c08380788017002c00b843b2b2a0b9a00bc0290006008c09b80ad0eee007c1d6841f00061f8c00b87cf0cee17e42fe8b1300822dd200fc01f00531f8c0058023026e17ac014813b16b262cc223846508c62c341a3800118d900a600186ed015a1ddc22782bb075a4cbc20e894d254e22440cf942480171f8c00b8b6b001602b43318b66801702b4001801716d6008c09b877700162c3c1a386bf1d62113c2298b4d0126358c173400b8006005c5b587cf0016000c00b85fd16c1008e00180170046180404985fd022a2d82011c0030f9e64b4058401f800617e45a94017802e1f8c00187cf01da17f45bd4017800602b400f84450fc61ddc01186bd002e2e141c1853080471f3c5cf8b89189e0ed42bf864f29d5007e00180ad003e008c01487e3173e10345ca40298052024c022c601000500a66b180030fc202b403c801f0046170c0bd8777005204dc3768045075a113c14187e3073a0e7c0da8b9e808b1f8c5ac4029850215c407a83b5173d008e3f18b88803f1ddc00b8b850cc6573448d88b32bfe17e42df816b0c02033200bc5670d7a17e4c4188b1172225bc5ce400380061f645c780ad003e005cc418ba4803f000c3ec87e31765000e3f180170fb2093c3d680030d9602bc00f8dab084a0ae401487c70f96022405f8e4701d6008c0d2806b00a6219c7f386db05d20f6c126812b008902fe00b8003003e093c3ec8dab057210940578e2d078e02fa044c24f0fb236ac15c8425002e02bc16a84fd1c5a148c04380be8053000c12787d9003e36ac21282d5002e13f401497292a225d2c0af808922f6493c0d28825253a391a044c7d9088a014c0318c628053000c12787d9003e36ac2128017015e408c222846500a63fec1138c62803f000c16a801709fa02bc2b3801f01a200a40af8579049e4a74088929d0fb2093c7f681e9011100a68199201018e031403f802904c9034605680170006007c16a87d909fa093c3f087cb01f615e450280d10bda4f4c2b386cb253225bc0cf81211b1622c413b4121815e109415c9021251e1834c04411183d206fa07dc7cb002e159c00180af05aa1f6427e824f015a044480f84250241007e00b8567000602bc16a87d909fa093c056801f01f604f43e5811102b6407c807842508da362c4478ce50b865c84818415b8f961f1c00b80af05aa) (q (ReplayFast.packedGroup 6 0x4a41ec977d2b3d02860fb98fc813709240d48453030101ce1c89055073e028202ec87d226100f69ba949b08ca00f40c589c3046a1a7c08481ed2dd607ec04981451c42034430585550b62050201ed375007a1f6c18888a72c1611fa01ec1ed007a4bec099403d88ca07b4236800903f211ac04d877d007a04b402e8073024644a2039c17900e60f8cb978395073e0a64b5790ee80e70474092811f2b4642f202ec1f901ed00f600481f908da0c940878073082e017401e80f7a2ae063490e403d8012057c182815120ce42f48b880f7063e00f20a8c401024a092c21783e2813711ac18881b280bb491488781cf22fd016e4028857110a228c1f384590efa0542016c38f005a12cc278405980b2016c02e82db0135084e109827085fb027c098963509850bc616c821f04aa083a175cc1117fa2f3c3b3828285cb56a40f842e383e217820e4d89f03910b1eb168cf481bf208c06f8e468557180417c40cd81c60332128c26f04a1078609081e0852715ec1d84283884e2142137c1a50fb60a2c14188bf04de08e4c05828dac160342141c93304de08e412987db114e0a2c30d824484df1c1c17540d1858e0344c6c8bed2bde2f042168c2304de39344a18865050630a45038bd70bce309a141c0d12bde2f04c6c8bed058e308c1378e4d12864f5c1678c2684df09bc3f28c2a84df30ac13780d501a209d607a808284df587c06841ef89fa07c2068cc23050652ec18982c7180226844ce8c3101a230b43f2827507e630accb18bed03b21aec72683790846250c49d8027120a22fc55d80d505fa16742c885e91852067c30c877b081628dc15f82bd0b12162c3f588b710aa09bc489828d03dd09be32d865d093e09bcc6f40d1858e170c3bb80d1185226ec61340d191fa56acabc8bed1782193c0688c2685070b1c6008bd7050630c422787ff04ea2fb2141c0930fba0c5461542758bf20f1c6124273802a5292138c09f26e5080626b8aae83f707ec8338203213507ee105820122fd075676f9169040241ea0a8c7cf005105262ab81368277024c2fd8280821719644538b788197159424a4039807205245af403983f600e42fc8b530b221ec409d86f525324a740f886cf0bc60e041e2403982162d4413a8b5900721aec2fe8b5b01962d3a085c77b04ee17f42598b4e807317e45a9806f007103860708423021609dc45382f102a22d3c3bb86bb16a2032e2e180cb09b505460708423021609dc45385fd05e1038613a8379021609c41ca81950efa229c12795ab026e64844a68891186a03842fe826881c3067c4b780e105ca024a085c395032a107432c829305060bc417183dd073a0e7c08594bb320a0542085c7af0cb20e540ea810b02a20b041ae87010556150a0a8c631072a04dc0a8929b02e209d404981bf089a0b9485c41d58cb218c4383960b03aa09a41be815104e60e241a287d702e205a42378b2b19650b8e149828305e21de432c86dd0ec25774bd1849d04da0b8c140960b04d217fc987809285c717ec1964151873205441ec84bf054a4382149c42305662d42141c77d04831f3c0864185abde056a0bbc1770e0e07a4198815b2bde043428a85bb2c1606142ff8292830b1aecc6485ff1af505de0f4815b2bde090435d87070662187c0bb83331a4905de38383312c1617fc678415b80061c1c0ad83310c023304b0585ff1931056e00181e91631000e001810d8e0e00a2001c6bf00061dcc3eb85bb048210b4575894302b622fcb058cf133121c1c3268645069a0d3c45389fd19fe17dc6848e6502ee043495785ff066104362b28aeb128a1fe438385bf00025f2ca36861321fe17fc0a38bae80070b543838347021a0a0cc6c818500050a0e2dd841f085a0a0a086c773021a0d1c35f87070b760a0cb668aeb128622fc322960b1be10a0e14182a300a60cc49b597e12f4a119423194390089043617187730b7604341a386bf2ede250c45f960b0c8a377a171c2b70e0e0b8c15187730b76014c1bc814714320cc2171c2b7068e1d94171848f049a15941a483eb2efe5bac65243498e0e16ec28183312c16014c5be43438576113c37687d486671b7c0d84331815a1542195c42901250c8e07a86a282e705cca1c936e85d314cc49d927b128622fc48293d70dbe1aec99884b304ee1944adf890b12265d14386895b063621744ac402f8b220ba2013c02f004e05bc27143218dea1744ba98d791a21081e103867282e70b2c0774003800605ca18bc00306ed064e001819283ab000c0ea431580061a02187c0031d350c360018e7a830b000c0c24195800606520d4c00303510c2600194be860b000c2dc4215800608520f6c00303d90c0e00185aa85f7000c6f442f980063022130c00304c10bde00189cc85e7000c55342f18006521a176c00327410bae0018a3a85d3000c46242e7800664e2172c0032ff10b86001940c85bf000c4dc42dd800626d216cc0031cb50b4e0018cca858f000c61742c580062f92151c00317690a860018e56853f000c65f429d80063742149c0031c090a2e0018c648507000c6d6428180062e6213cc003163509d60018b5c84e7000c5c6427180062eaa134c00316fd09960018bb084b7000c6244253800630f2128c00318d1093e0018bb88497000c60742458006316a120c0031a4508f60018e6a8473000c63042378006) (ReplayFast.packedGroup 6 0x5fd4014417986a600a20b6c3410051059e194802882bf1f94014415d8e3200a20adc7150051055637b802882a31bd4014414f8de200a20a6c6d1005105163678028828715bc01441418fba00a209ec7070cf904e638381b4826b1cac01441338fba042a096c029025a04cc30082c4826704cc3008bd8826758b435d85f90c022f6c2c8929912de56d41938137033e2f7c4a1894517a222fc41d8a51085e076c307866f17b904b6014810b04661aec5f3812d1a1a16441938ccd0bfe33d494c8137033e089c2179453128a20ec0e881da825b042c2fd8be682174dacbe2810b2fc204b401487db2f4a107421c840f0266000c6374133914e1f5c3e7813304a217fc11b41338d7604cc3de8ced128222cc0ff413387c217fc5ef412daf8a042cc6c854e8197094406580d08217042c23197a4821704b4014810b0626582c3eb88a70d5204cc1c5841326de05cc000845f27b2229cb058313003e56140d794ef00625e2cb03401f83020c7c00f825f20ed04ce189802902161f6c0c298d7068e014caf7827916220f8458b410b82160c4c09681e307165f840b98044825b1194bd2410b825a042c01486bb0fb602b43ad960b26221754068410bb1ae582c01486bb0dc6014c0f987670fb6166ca9d8943117e19140858b7c825b1f3c12898432c16635c02982690bee0a02092c2d70525048e1048206819f358c067411f8076620208ec75d0331037e659831c8187060c9fa40bb932605b2030c053062d00a605d80290ee2018205dc0291c5a17e4030409b8076003a030c061013600a461c89b100520f1c6a480bb0c0238b4a5d855719f9026e01481e9171101860b5802980c200ec494806100521f5c45394bb2c1602ecc4092fd02e200ac55e99a30136030a014c061125200a497e806080530bcc014806103d20184494807880530e5406f806100a601bc01440df81be02eca6f893b023a0d0c2fe8061023e341c08a8de6823f17e406f411d80c24bf43e440df80c21524494806181be047c08e80610bf60f1c72340df823e047406f80610176359c5d99447044e06840a1411f8c02047605d8dff00c2318c06f80bb12762aec08e877b0eee15fc2a883f313aa2fdc4d58be10cfe55e414286fd03b2009c26989cb059a1b1a08ec93b24f6018463180df0bf263746228be10f62018463180df01761d942fe83c70b2203445fb953f253a108c1bc819f10a22f24087c35b03e1037e03089b101bd0186030810f0bf619c4a5d810f0bfe02ec3b9960b1a7a155c677406187fa5f84030410f821e311405d8765297639941e38be1033e2fdc4d8842310226352087c5d32c161e42083c19f050504060d3849708460de4346868b08164e7cbdb40c3952e108c2138c78805752ecb05817131020864c52848500fe00ac22f88a0817702ec11c81e904c902ee30085ff0446582c11740a1a5164a640db81b909ea0f2c381929d0b22118c671827f0066130c256851b0f3101864d887908057003c3eb87012c16030c45387cf00c20284a1c801d04a21e9412487db02f60cc43ad802b0aca315c5f08bc9056e1b24a1889430a6a60b2015c2492362425c9288a4f008e150492597210b62451476490ff22a6492455f802b02fa047c0ae84c502aa0534b1b829b243502863ed8249018662043eb87012c1601ceb8c98a280c31f5c380960b01860184a1c801d01a10186b0587d70e021a14b058249114e1f6c0bd85bf08de0f74030860f196e15446fb822f0ef21d6ca9140618fae1c04b05800f32ba078c12488a70fb605ec061921b24a246c4921810105365c84c4f90ff157e49240be84c500c229ac05d8baf212e29b40aa4061853604040f1815b03d219645339388803b02848d7820b20e1003e03080c32c16003c536801d114e5e94c4081532fee3b42030c0c3001e00742db81312f4a582c5369881144100763aa85950b225204c0c400f8fae582c659836b001e164400e80170a02041a00ec7d70e0232cc007875529021644b0580c306d6628c2d7821d037d003e453960b0fae32cc00e802b06d61a9c34c80611d9216f40c7800f0402582cb7581f1196201ca030c7d72c16229c2da80610b024514172401d8fb6229c3d780c30fae1c046598469021e00741b380f50602047412b83832ac904763aa859129020712087ccb306ce28a2061d36d316e1f5c06180870db61c0437f87cf04a251046058be105760cac3e782511bba1f3c12880d1114e315c30c894311123074af887908187021c3e782510fae1bfc061808701a2229c08787cf04a21aec4a188bf3312196473281198bee310a061c0c30eb6043e3ed833081871f3c989825081371aa434c8cb30616117c25f8398804b0094b05846d29761a12039c135320a17dc1024061801a11b44d685b502321602012c469001a0094014806f002d0096012892902c50096030846d02ce00946f589ad02ce0034014869730aa0f249dc4061801a00a4037846d0b9e17340078025054e28c410d8edd2aaa50bc33d40258aee01e40ac814e801b0dc41b2800d004a11a42598a28804b11b400683650d0900363948463001a024c1b2813706da11b401298b703021344c6c809a804b00343f2846301260db41b2837106e611b404380252e42030c09e806108d21cc403c867b00e6053c098818f110e005c0f880330b3e072207bc1310272)))) (q (q (ReplayFast.packedGroup 6 0x550c1418bba821f004c02d808f01d6001c17c86e50ece1eec2fe80d101ba043c27a8943120a1dec2c88074821f004c3b387bb128624143bd86e505920b3408784f505920b342a280670b22061c2de40dd81d6004c02d8767011e001c17c87bb0bfa03444a1890512821dec37286190bf21e946028bc306f2550c36482b9124e2f6c46885850e06138403a82c9059a043c06e8552821f127425686410d5a00cc1368ba081bb157c372877b00ea1c0c009805b0ece16d403385bd0b7e063c688832f01ba124c5238705044209cc23740758e0601d42da855d0b7a154c0c78d11148e09ec36340758e061274254864104da1b1a003c0eb0ef61b9430c85f9011e004c02d87670f9e1e9400382fb180a0de4aa18bdb06ba0b043dd894312822414493858501aa1c0ca68833b01c609b413d827f0c8212742da85bd031e05bc52384c2800f17f40689299033e17f406887b101d61b94047801300b61d9c3e78093295e250c4a08945120a22b441d83af000e4a746018075028e523c39f860d0b4d01d6047801300b6024ca5789451076250443f8191033e17f40688c0303e221ac675948f07ba09343078027037600847158074800f004c02d8093295e251441d893b157649ec4a0887f1286241404781910bfa034427a87b105aa1dec30c87670f4a0de4c6e840b124e0ad415f82bd034e043c1ad8bd910de051c675858b0b12523c0c193e9000e4eb4489410f8bfa034427a858505c503ae2fc808f0026016c3b38c4304ee1ec41bc85fd01a24a6494e819f05061e345e3810f17bd03361ae8703253228fc0dd408f8f9e023c06a801300b6024ca5789411166023caf787cf0bf22f0c1c584b31886033456781ff013a05ac0b18017116a05ec60b40cd8026016c04994af2bde023c5e1894327ae057c1678c40811f57bc009805b012652bc4a088b3128624142fe80d1019a023c372877b02861644009838b010607fc05688f50f2a09b4c2485b4811f004ca57896f128a20ec04780eb0d9a067c0a185cb0c1e523c61b41438106057c07a40cd8bfa03444b785fd01a2016c04980a1019904760f880ce819b004c2fe80d105961b340db819f295e25044598943120a4f5c00681b5036607e408e80cd183630640af98e1183d04765e381650b22057c08e8bca819b004ca5789451076250c463842f015e07743078509090609fc06640eb92de2f1a047c96f17bd016e02d8013011e016c04995ef0325016e009805b0b7603ac5f986c127ee250c48288bf0bf22fc40af86df0b3a2fd4328866f0bfa242c2af80d1093a070a097c5fd01a103ae5e8815f17e6004c35d866d17d24fdc4a188bf2bde2ef41a385c50c8a193c328863e80b7004ca7f89411166250c48285fd01a217e45f8859113ae2fd408e8bf280270944009828b0eee016c075932f05c217f43d883c701a24a6427a812f04960bdc381815702da00341558a3f0286009c0dd4157802609bc086412f84a2004c13a82e081d7004c1458251129e22cc4a88905043616442fe80d112de091408e81a4810b0b043d8816d02aa06bc0d4814d03d204d4aa388f901d623fc100405b84a21bb437586e5058a0344476824480270fcc049821d07fa086c02d808503fa10842c8812f058a056400a85b7043608741fe83f300b6021412981fd0126108409782c52b5609140ac8465002a009c0ab835d03b20b040b083d30026338cc2a9679061505860fe821d0842057c0a3812f058a0fcc0ec821b0b221ec43be82df05ba09ec1e8843d034a099c54c865121a243ec2e0911e82b3009c1ae854314420b9a097c21d043609441d6877b0bfa081c1224085878e086a02dc21b078e0874049830d04a6057c1f983fd04361df40fe8211028e016c097822b010a43c4857816104ba20bc871888d2c720f9c14a90d6810b08843d8968302b2091c10b9299010a072c30881a2825f0fcc3d8877d031a5df4097418da1e242bc863846d031a43a202dc253012607f40a3821d07fa084418681df07e64a6c0b4910303e213f402d90c708da4dd4a4d869f1b4e54d202dc3f303fa051c10e830d21e209440af81df04de08841158223071a0f440ce90fd21c619ec227828f21ae016c4ac42238436164410e83790572057c3d882df078610f43ca81a5220a440443486670cca0cf412c421d84361df416f82dd04960e2c12995ef03be057c1f9977111ea6364049929b2c7207f40a383c30f26069454c991904aa118c23290e121aa434c8608665069e4f1210dc2e104a1081e4b780d08287081c22f814303be0ae40fe837907ba086c49688910816067c12885fd01a24a64170421b84a21ddc34382528287050c103c3f30515050e0fe8251322e0b1416081fd0ec209441ee84692b56150c122801304da5e8c0a6820706aa17e412d412d821a050a092c7070259042e383810a81371c1c04d402b8e0e00aa050c7070141016e383805a80530494014400f8e0e003a103d4c7005108161908028812b02540144201b1ea00a20fdc707061d07e69c08028801b003401441e9898200a20e8c24300510086010802880db1c1c036409d813a00a20e7c713005107266bc8028838b347c01441b59e6e00a20d9c23f005106be9d180288353106401441a7880e00a20cec7070339068642f802880af1c1c02b4199b2d600a20c2ce53005105f61d2802882f7) (q (ReplayFast.packedGroup 6 0xc4ca68869301ae5e2c68a4069800e04141e48b548003117c0868a41114e000432b8e3702ee1e1409e907c80c7009c0c38019037e008402dc0012a6d013e814803f0412061c474403bad06009a010c45f0032009c01098e300760064013802131c608440a6802d1326147c0cc8637060100ee04f80e700fe03da010c021002200640038227007500860af801108be0034108814d005a0b5400c80272fee06fc4c98007253604c40c394270336137407981af008a029c010814f02ba056c18589eb052200fc1ac8871101205a402785b1313e2b4c02d820b03ea387c062956d1fe9016e5568a410972030c967817f2075013eb039145008702540f8403f8c5a40a201dc02b01d900b600c802713260ab40a980ab000e02cc015c12303ee082c82940278032001c013802b038e0ab4031402b8022009c01581ed0cf100ae00c8027253601a40034027803200f2008c019000e00e403c83790022057c013803b005a1d9c211803f172e00ac5cd403f807201e4016803b0032001c0808607171d00ee0088140804f00440a080790032001c01c8011007e052403c8019000e00e40088027007e18043b383790076084458e8107010d00fe0a0802f000d00ee0068084804f004400c8007004e0504017c601049d00ae228865e804f00440a080790032001c01c860108da1d9c0088379004e155c09b802b163a0a0c10180bc805705540a684652f69009e03c8019000e00e43008423029200440af8bb70032526c03c817d042209ac23596af171e0c442e18ef8802300e403c83790032001c013802d0ece18040158503026e004403d87b125320d6c0cf8283163900465b8802f002100b600c8007007600b4127403bac1617fc134402d80321804003402b80f200e400c80070a0600fa013c0790072006400380270c02140c09b85fb29762e6a013c13b00330064108803b02e2086453a822d08c60004013802b005a0bbc31d82c3035100ae0b8821914ea08b400a8073023d009e0a6811f02e2045438f80d90296055402781a102da1c140944019804e014c0128018804f014c0ca81f3004e0c240128039084600ac029819503e6009c184803908460384151806f0bf20a02015c03b00720de4237815f07ba0a8c0b8811f0ec21ddc53a8219045a067c2df878b125a224461a85fd026e039413440278136050200cc019028200ec01540198076047c0b8819d08de086453a815f07e20fbc1168a47040a00ec0b8821914ea08b40ce815f08de0bfc0298ec68007000c14f4013843e0d1c11940078032001c62a8007003230fc00980070032010c62e80271376319c0af8651335e09341f640438032001c01380db078e312a013c0070032009c62e81ab0032001c5fe8c3f00b6024c003801902be319c2e180130ece52bc2178147128222b402185a70e6e1cfc71e89c90c52315202dc0070032009c62e896f01a2004c5fe86bb0b36250c45f855b0c8a193cabc8be7068e2f3caf78c1100b6067c173405b8032001c5fe837907fa009c62e801305d61884ad58be6804f00640038bfd00ea028c00994ad12762aec608837900d6009c02d9299033e0bac20582b50351016e049806b0b22016c0688027001a00640038bfd00ea028c00994ad12762aec60886190ece023c61087bf010a2f9a047c019000e13bc0be85e91a622f9a02dc0d10032001c5fe80750146004ca56893b18220de40358bcf05d61b24c8e8582804f001c00c802700b6319a013c019000e01d40518c1100d6004c5fe876702be0fcc36e8ddb128624ec4a288bf157620ec61f808f05aa02b40cf943b31aa2f9c22c8027114a0334049887501a2032c0a3855b05364fa41a840ad82be0064003929901a215943378c54811f00640038bfd00d601d4051801302be1d9c6ed89430dba30441bc8619179e0baccb9819f09c249fa03ac019000e2ff400995ef179e4a5c4a193d700ea319c0af82cf18a901d600c80072bde2f3c0098bfd252e250c9eb98e118a901ae30c8019000e312c035815f18ce1de461f80130032001c5fe87a50b86161c4668941252e537c5e795ef014501ae003801900d6194462a406b8032001c5fe8019000e004c3b386dd0d76312c2cd8943117e1c2c4a088ad0126182c9588c3e80b7004c00c8007056630fa00cc14100b6006403583c7114e2fd2035c28d002605043ed80ad0eb64c4c4a188bf301617dc6204019802605043ed80ad0eb6582c06888a700324c4c4a188bf0ab6196408c4019a976229c0a0960b01a21b842b287db015a004c35d8133003201ac13b8621033e3992035c14100b7582c06887db015a0f8400940198266004c0358bdf08461442003c019078e001a011d29d030a07c200cc00731b200642fc8c048033004c01180750bf22f6c00c866d00b6311a03ac32b0025008e009832b0046057c00383eb011e0374013990703b201d206ec0130bf253fc623408f800e23f42fc8c4280eb250c482826d0f9e1b943bd8641093a03543698683066a038c34480748047001c4ea8240800f1f3c2fc80070c62008c003896f025d016e35d815e800f023c00382f901d61dec372801300b61d9c3dd894312762194482927b26ba17f406880dd09ea043c94c819f02862efc0ab877b002605441748c0682af187c15b8157093a190418d9411180d055e2ae8e710aa5050e009876706f2) (ReplayFast.packedGroup 6 0x57c73e80070266009400996eb15a2011c208841d0032157c73880f3009a1a6435386db007e07c400b85170006006c4a188bf0e160084027d2ed00d9008673886e7000e089c5aa81ad1a2a5bec010404d9ce21eccb758131000e009401f800b83e2146c0054047a50a0022014cd870cf611ba00cc01908ca4a54168931725060e2cb1a846b00261ecca4d80f707a61a24c6d89cb29c60c8a011d10d08dd004e945846529624c64af7938b002600a40da8213002e008a014c013026604349c5928b004a4c6400394b12ee2119494d80278426014400b803e802700a43d993190b22011c1c594b125161074009801b128a20ec23282cb07e64e2c013843d08c657bc47a9639052e1df42bd819f004a001c09980cf03e201349758337051200142908a93190207dc0ed8a9d1d0a180401c404d808e4c64503928b08060e2c01487b30b2252c420e80130036251441d8943117e4e2c0dc81b711ea09fc019843d08c60fccaf796392ee24a6c23280270efa1aec2bd80250266169402684790b6901360038481094e325423180410dce10740cf831302d23244078804d0abe1c2c0fb820b0042076c0ee81ad20d201649d3404d823602ac573404780b600a60148145023900e651281471521008e012800700564bacb41808880274a2c23280230efa4e2ca58802500a6004c9a1928b0266118c01c810d02aa06d451f821309c500e622f928a8047004c01194b1004a014c1704023a96200940298007271657bc099823d041e5dc447a83f32dd6084cb1c822716a9004ea58802500a6001caf7813300465de4009810d2ee223d4b75963900720bb41788227218100e6a58805e802752c4165802500a615ec00395ef0f6600340da81d10366057c1569639053a0a7c2dd80af054209541138fee8007008c0f187b1071657bc00188f50026526c23292bb32864c5cc6d80b90b22538a009c1332bde008c00188f503c60e2c01c817300ae32ac94c8015037206dc73882a90f26015409284530026098431c4039826600e40f180410026114c092403988c64aecb1b802f804a00acb75809680471df402d95ef026600343008023059652c40da81f92c72009410f81b3044a02bc0f187b1055a083c1818009033e089c93b883927ae0b6417898e11fde08c440f81968047180409981e300460132012c0390032001c012802e80334bf400c4025804a050201cc03925fa006401cc0070c0200940a08047007257bcc1580908073011c5cd80010bf600e2023c047004a07c40a284ef00c22e042c8804f2bd60f2c01140618a66011c0f884ef009e4c9403d8006808f4a745c08b8f1c962dc43258491174900e64948006804b00944948025008e636401c404787fa00f601e8008804b0004af7805f004a04dc03c80610002042c58e96cd17490096000810b008e009400380630945009699684630049018e0508000808f0004085805f170217dc5cd8d63008d017e02f800080c30004085824f00bf180497e800680b7042c086403d80020f1c0df400980121dcc0004009826600f41738007002e075400484a2809f0f1c000404ba89204c42d8803b31c6070494a403b8d521acc07781270aa500ae015812320b207d489b40278f2a020a010c20b03ee41ba00dc7631bb50066494800080230044217842b03d50046635843105a500060008465000211b400c8027132600ec0ca801b0022241c1eb85428037000400c80270036054c0888020802300ec0ca800108da009ccdc801108d60064003804b042a5344a4d960b00c2030407b8a2080970064023c5ff000d00ee00080270032001c01d8e3f008e02a407f4047804e000400c81bf0b224dd402387db016e0c442da40478032009c00081bf0b22264ca1380a508da4dd401d8e3f2fee011c157804b0d2606bc25a81fb0b69012e00c8027037e00042c889930076006ca4d815308da00841318047055e1d64003804b009a040c30481e0809b17fc114404b8022006400387bb0bfe180449d8c9d1afe33d455d8952808f009c0008e3f08da0064003804d067217fc163403b800211ac23680273372006400d81bf09ea00ec0c3818b02a6582c2c889d7278e034c0e785590aaa526c14386db196616c46d3804d008e3a2416940478c3e009c00099b9002211ac00c80070d7606c47448ccc8077582c00c800108d6009ca4d899307b200ecbbb973d14420d6c07b403b8032009c4c9801b000211ac236949b0076001ccdc8da9041202a48a490af00be3f7c8a38907066e09f407e831305ea450c54a80592c8500eecdc800701fe0f5c08480df04c600b609080e9001f180463e4001808e000400c8027002200b40ca800f0075011e0a0803b800200640138011000e00b43008308805b264c003801d31c6061c156812b0399008613383068003008400c8027037e00040c3805a800300b400884630076000401a8019000e009c027821105aa03cc022831920e646ec7fa90c9008e023422f91a502fe0a64400880b009501160fa904703a63efa000c019000e118c0318045005a03cc01381bf002200ec02785dd0042084416a97f71326082c0fb802b1f6e509c0458001079a0f44106898d06a221c4404804b83de02d2000c007005604c426e81f70632082c231804501e60b5400087db07e6290400a843d00ca38dc79c907d20ee132c025906b00d2))) (q (ReplayFast.packedGroup 5 0xaa2007c10d02a9002e09881e331b257bc00188f502be58e4007846508c6005401296eb002606f400880830af61e4c0058337003240a406481f10a2e01143b685748033005400184652bde006a008c00f0262078c00184652dd6004c0de80152bde0044018801900375f040c04019804a118c23295ef03c6636447a963902be000c01a902900e21e4c09280c9068e59cc0b282271425004e01281b90132005c81440118f665bac0128015082211940af88f502620e2caf78003026600cc0de84f90b2e10f40058699002240a406481f10a2e013c2404011826200cc0de85972eea01fc14386470b69002e208846502be57bc00180bb0272002cbe0852513a1002e012815f00061ecc814800b0191003eaf798d911ea58e41f9838b000604cc3d9943d2c6a4a5498b82d1253603a400d846d2eee048400740038f66004c00c838b000658d49419295262e0b4497e800700225dc447a801b87e604c401186890172538a008c019003600ac001929505a21acc9419635071600640098131003a031c0088469004500760019635252a0b449418131006611e4010401180260064af78003250658d4098929505a211bc00d80410d12007401998d90d6612042d884a70e0a0044089802e8023007c00880248043000c94a801b00ce4c5c00c81330042043400681c508de0ac426c83cf03c90086001801909aa00ba00dc1e300064c5c9418013287239c417e8003252a1a8498b801303c61ecc1b08019026606749418e71026a512407896352bde636401481e32d1a00ec0fb8209022e2b2c02e912d225e03e41ac80770809000e00c801302661ecc21b9285004a001c02384110006006c015968d2872512403e92df011204340b381f080374a14b758047004a001c00c802700260064af7838b250a011c20880030266043422f801b08c610dc1e996392dd600942088007004207040c78561009604fc9e984d7007e07240214021804a001c113802102f207c401f8e7113590086373800702a205740b98a9308ea03ec5aa801f06ad006ebba974b013a020403f807d02f20f4c2b0814f2c0e4d441434003808e067c9428007004a1074009977102be006c055805100061aec3de89451076089c0ee401b91ea1ecc94297712dd6011c0988411000e00941c58019002604cc00d843d0f260a940f38021007e00e400585dd0c8653ba01cc0070aaa00fc2ee80d480435dc41548212803757bc21b88f52c724a14bb880152dd6057c1f9877d000e00942318019002604cc14b801b15263a6400b960724fa32040fb8125153e2a7422980391d09006e23195ef086e23d4b1c83f30f664a14bb88015052e) (q (ReplayFast.packedGroup 3 0x4340f187b3000a0094c6c802b055a000c05995ef001a002c1ec96392d0602c401b8175006a02fc07e8299237644dc50880492df5002e0f187b3000a0094c6c802b055a000c96d845f0735001600284652bde63641c5800508d60f4cb1c99b92eee11b40018133005900160f180052c6a04c494a82d10066000caf78011262e4d0c0c480252dd60e6a002c00f0022002cc6c95ef000604ccb75801303c639c4be08025008a4324814855f03e217fc300800505da33d464e85cb02b9004eb7580032bde5f040129029026604b40f840118022005c00582748023000c11d400f80164a2c23182cb0266003c19f821301ea) (ReplayFast.packedGroup 1 0x4a000451a8005000e000c01e400588be075a000c00100a6001c001c1e300120014001846b2a05000e00297710266)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38976 : (runProg 6 (evenMask 217) (s38976,get4 s38976 0) p38976).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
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
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3899 := (m.poolC true [14] [1, 2] 1 0 (by decide))
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4049 := (m.poolC true [14, 21] [1] 0 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4079 := (m.poolC true [14, 38] [2] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4535 := (m.poolC true [38, 50] [2] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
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
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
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
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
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
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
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
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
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
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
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
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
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
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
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
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 51] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  intro h46 h47 h48 h64 h78 h91 h95 h96 h106 h107 h112 h114 h128
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u43 := (R u107 Z2189 107)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u107 (R u91 Z3041 91) 107) 121)
  have good : Claims4 f s38976 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3353,Z6796,(R u1 Z5 1)⟩,⟨(R u47 Z720 47),Z4246,(R Z7553 u46 46),(R u47 Z720 47)⟩,⟨Z1450,Z4968,Z1450,Z1450⟩,⟨(R u48 (R u47 Z2411 47) 48),Z5748,(R u48 (R u47 Z2411 47) 48),(R u48 (R u47 Z2411 47) 48)⟩⟩,⟨⟨(R u68 Z170 68),Z3568,Z6960,(R u68 Z170 68)⟩,⟨Z956,(R Z4570 u106 106),Z956,Z956⟩,⟨Z1706,(R Z5109 u114 114),Z1706,Z1706⟩,⟨(R Z2715 u114 114),(R Z5994 u95 95),(R Z2715 u114 114),(R Z2715 u114 114)⟩⟩,⟨⟨(R u4 Z351 4),Z3786,Z7132,(R u4 Z351 4)⟩,⟨Z1119,(R Z4746 u78 78),Z1119,Z1119⟩,⟨Z1928,(R Z5275 u106 106),Z1928,Z1928⟩,⟨(R u117 Z2847 117),Z6262,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4034 u78 78),(R Z7379 u46 46),(R u4 Z561 4)⟩,⟨(R Z1256 u27 27),(R Z4858 u78 78),(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨(R Z2081 u112 112),(R Z5543 u106 106),(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨Z3061,(R Z6553 u46 46),Z3061,Z3061⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3415,Z6843,(R u65 Z24 65)⟩,⟨Z758,Z4306,(R (R Z7656 u46 46) u95 95),Z758⟩,⟨Z1506,Z5001,Z1506,Z1506⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5779 u106 106),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u65 Z213 65),Z3606,Z7014,(R u65 Z213 65)⟩,⟨(R u68 Z1002 68),(R Z4673 u114 114),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1788,(R (R Z5151 u106 106) u114 114),Z1788,Z1788⟩,⟨(R u117 Z2741 117),Z6062,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u1 Z392 1),Z3832,(R Z7168 u46 46),(R u1 Z392 1)⟩,⟨Z1143,(R Z4770 u78 78),Z1143,Z1143⟩,⟨Z1967,Z5309,Z1967,Z1967⟩,⟨(R u128 Z2900 128),Z6322,(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨Z602,Z4079,(R Z7430 u46 46),Z602⟩,⟨Z1302,(R (R Z4891 u78 78) u114 114),Z1302,Z1302⟩,⟨Z2151,Z5578,Z2151,Z2151⟩,⟨Z3098,(R Z6638 u46 46),Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3470,Z6889,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u65 Z843 65),Z4408,(R Z7733 u95 95),(R u65 Z843 65)⟩,⟨Z1535,(R Z5030 u114 114),Z1535,Z1535⟩,⟨Z2639,Z5831,Z2639,Z2639⟩⟩,⟨⟨(R Z276 u78 78),Z3671,Z7068,(R Z276 u78 78)⟩,⟨(R u117 Z1053 117),Z4701,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u4 Z1831 4),Z5191,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2758 53),(R Z6134 u95 95),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z447,Z3876,Z7204,Z447⟩,⟨(R Z1180 u95 95),(R (R Z4793 u78 78) u114 114),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨(R u47 Z1995 47),Z5371,(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R u57 Z2929 57),Z6379,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z649 u78 78),Z4122,(R (R Z7457 u46 46) u95 95),(R Z649 u78 78)⟩,⟨Z1336,Z4910,Z1336,Z1336⟩,⟨(R u48 Z2253 48),(R Z5670 u106 106),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R (R Z3184 u46 46) u64 64),Z6724,(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3528,Z6915,(R u4 Z152 4)⟩,⟨Z901,(R Z4514 u106 106),Z7806,Z901⟩,⟨(R u96 Z1646 96),Z5052,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2675,Z5867,Z2675,Z2675⟩⟩,⟨⟨Z322,Z3741,Z7093,Z322⟩,⟨Z1097,Z4725,Z1097,Z1097⟩,⟨Z1871,(R Z5248 u106 106),Z1871,Z1871⟩,⟨(R u53 Z2809 53),Z6202,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R (R Z518 u27 27) u43 43),(R Z3978 u78 78),Z7297,(R (R Z518 u27 27) u43 43)⟩,⟨(R u96 Z1213 96),(R Z4838 u78 78),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u48 Z2032 48),Z5411,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u57 Z2950 57),Z6474,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z678 u46 46),Z4185,Z7510,(R Z678 u46 46)⟩,⟨(R (R Z1415 u27 27) u32 32),Z4933,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨(R Z2342 u111 111),(R Z5715 u106 106),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u128 (R u96 Z3303 96) 128),(R Z6755 u95 95),(R u128 (R u96 Z3303 96) 128),(R u128 (R u96 Z3303 96) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3373,(R Z6809 u95 95),(R u1 Z10 1)⟩,⟨(R u47 Z724 47),Z4265,Z7576,(R u47 Z724 47)⟩,⟨Z1471,Z4974,Z1471,Z1471⟩,⟨(R u47 Z2421 47),Z5752,(R u47 Z2421 47),(R u47 Z2421 47)⟩⟩,⟨⟨(R u68 Z174 68),Z3583,(R Z6967 u46 46),(R u68 Z174 68)⟩,⟨Z970,(R Z4581 u106 106),Z970,Z970⟩,⟨Z1720,Z5114,Z1720,Z1720⟩,⟨(R u53 Z2721 53),Z6010,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u68 Z365 68),Z3799,(R Z7138 u95 95),(R u68 Z365 68)⟩,⟨Z1124,(R Z4750 u78 78),Z1124,Z1124⟩,⟨(R Z1946 u46 46),Z5289,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2878,(R Z6278 u46 46),Z2878,Z2878⟩⟩,⟨⟨(R u68 Z574 68),(R Z4042 u78 78),Z7398,(R u68 Z574 68)⟩,⟨(R u121 Z1271 121),(R (R Z4864 u78 78) u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2091 57),(R Z5549 u106 106),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R Z3074 u64 64),(R Z6570 u95 95),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3424,(R (R Z6852 u46 46) u95 95),(R u65 Z29 65)⟩,⟨(R u48 Z767 48),Z4373,(R Z7678 u46 46),(R u48 Z767 48)⟩,⟨Z1510,Z5007,Z1510,Z1510⟩,⟨Z2576,(R Z5783 u106 106),Z2576,Z2576⟩⟩,⟨⟨Z225,Z3620,(R Z7027 u46 46),Z225⟩,⟨(R u68 Z1010 68),(R Z4678 u114 114),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u107 Z1796 107),Z5171,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u117 Z2745 117),Z6077,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z415 65),Z3854,(R Z7184 u46 46),(R u65 Z415 65)⟩,⟨Z1152,(R Z4776 u78 78),Z1152,Z1152⟩,⟨Z1972,Z5328,Z1972,Z1972⟩,⟨(R u128 Z2905 128),(R Z6336 u46 46),(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨Z618,(R Z4098 u114 114),Z7439,Z618⟩,⟨Z1311,(R Z4895 u78 78),Z1311,Z1311⟩,⟨(R Z2161 u46 46),Z5582,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z6660 u46 46),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3488,Z6893,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u65 Z854 65),Z4418,Z7742,(R u65 Z854 65)⟩,⟨Z1544,Z5034,Z1544,Z1544⟩,⟨(R Z2660 u123 123),Z5836,(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨Z281,Z3677,(R Z7073 u95 95),Z281⟩,⟨(R u117 Z1062 117),Z4707,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u4 Z1837 4),Z5204,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2762 53),Z6150,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z461,Z3880,Z7238,Z461⟩,⟨Z1189,(R Z4797 u78 78),Z1189,Z1189⟩,⟨Z2009,(R Z5378 u106 106),Z2009,Z2009⟩,⟨(R u121 Z2934 121),Z6418,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z654,Z4141,(R Z7464 u46 46),Z654⟩,⟨Z1340,Z4917,Z1340,Z1340⟩,⟨(R u48 Z2261 48),(R Z5697 u114 114),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u128 Z3199 128),Z6732,(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3534,Z6932,(R u4 Z157 4)⟩,⟨(R Z915 u114 114),Z4538,(R Z7833 u46 46),(R Z915 u114 114)⟩,⟨(R u128 (R u96 Z1650 96) 128),Z5056,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2680,Z5871,Z2680,Z2680⟩⟩,⟨⟨Z329,Z3760,Z7108,Z329⟩,⟨Z1101,Z4729,Z1101,Z1101⟩,⟨(R u53 Z1891 53),(R Z5258 u106 106),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2819 53),(R Z6218 u46 46),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u107 (R u91 Z529 91) 107),(R Z3986 u78 78),(R Z7303 u46 46),(R u107 (R u91 Z529 91) 107)⟩,⟨Z1221,(R Z4844 u78 78),Z1221,Z1221⟩,⟨(R u48 Z2047 48),Z5416,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u57 Z2954 57),Z6494,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z708,Z4190,Z7520,Z708⟩,⟨(R Z1420 u32 32),Z4938,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R Z2347 u111 111),Z5730,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3317,Z6773,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3380,Z6824,(R u1 Z15 1)⟩,⟨Z736,Z4281,Z7633,Z736⟩,⟨Z1481,Z4978,Z1481,Z1481⟩,⟨(R u48 Z2472 48),(R Z5765 u106 106),(R u48 Z2472 48),(R u48 Z2472 48)⟩⟩,⟨⟨(R u1 Z181 1),Z3591,Z6982,(R u1 Z181 1)⟩,⟨(R u4 Z980 4),(R Z4587 u106 106),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1729,Z5134,Z1729,Z1729⟩,⟨(R u53 Z2729 53),Z6030,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3806,(R Z7143 u95 95),(R u68 Z372 68)⟩,⟨Z1128,(R Z4757 u78 78),Z1128,Z1128⟩,⟨Z1952,(R Z5299 u114 114),Z1952,Z1952⟩,⟨(R Z2884 u64 64),Z6298,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u68 Z583 68),Z4049,(R Z7402 u95 95),(R u68 Z583 68)⟩,⟨(R u121 Z1279 121),(R (R Z4877 u78 78) u114 114),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5562,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R Z3078 u64 64),(R (R Z6586 u46 46) u95 95),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3430,Z6869,(R u65 Z33 65)⟩,⟨(R u96 Z790 96),(R Z4382 u106 106),Z7691,(R u96 Z790 96)⟩,⟨Z1520,Z5011,Z1520,Z1520⟩,⟨Z2613,(R Z5787 u106 106),Z2613,Z2613⟩⟩,⟨⟨Z249,Z3639,(R Z7044 u95 95),Z249⟩,⟨(R u68 Z1016 68),(R Z4689 u114 114),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u107 Z1805 107),(R Z5181 u114 114),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u117 Z2750 117),Z6094,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z424 65),Z3861,Z7190,(R u65 Z424 65)⟩,⟨Z1161,(R Z4781 u78 78),Z1161,Z1161⟩,⟨Z1976,Z5338,Z1976,Z1976⟩,⟨(R u57 Z2917 57),Z6354,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z639,Z4108,Z7447,Z639⟩,⟨Z1325,(R Z4899 u78 78),Z1325,Z1325⟩,⟨(R u107 Z2224 107),Z5586,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z6694 u46 46),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3495,Z6901,(R u68 (R u65 Z116 65) 68)⟩,⟨Z873,Z4498,Z7757,Z873⟩,⟨Z1569,(R Z5044 u114 114),Z1569,Z1569⟩,⟨Z2667,(R Z5856 u114 114),Z2667,Z2667⟩⟩,⟨⟨Z303,Z3710,Z7080,Z303⟩,⟨(R u117 Z1069 117),Z4713,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u68 Z1853 68),(R Z5225 u106 106),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2783 117),Z6170,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R Z487 u78 78),Z3884,Z7250,(R Z487 u78 78)⟩,⟨(R Z1203 u32 32),(R (R Z4816 u78 78) u106 106),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2022,Z5393,Z2022,Z2022⟩,⟨(R u121 Z2942 121),Z6442,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z660,Z4158,Z7472,Z660⟩,⟨(R u91 Z1381 91),Z4921,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R (R Z2294 u106 106) u112 112),Z5705,(R (R Z2294 u106 106) u112 112),(R (R Z2294 u106 106) u112 112)⟩,⟨(R u47 Z3230 47),Z6738,(R u47 Z3230 47),(R u47 Z3230 47)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3546,Z6936,(R u68 Z162 68)⟩,⟨Z940,Z4546,Z940,Z940⟩,⟨Z1659,Z5071,Z1659,Z1659⟩,⟨Z2697,Z5962,Z2697,Z2697⟩⟩,⟨⟨Z334,Z3764,Z7118,Z334⟩,⟨Z1107,(R Z4734 u78 78),Z1107,Z1107⟩,⟨(R u117 Z1907 117),Z5265,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2833 117),Z6236,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u107 (R u91 Z538 91) 107),(R Z3994 u78 78),(R Z7339 u46 46),(R u107 (R u91 Z538 91) 107)⟩,⟨(R u96 Z1226 96),(R Z4848 u78 78),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2062,Z5531,Z2062,Z2062⟩,⟨(R u121 Z2976 121),Z6514,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u47 Z712 47),(R Z4214 u106 106),(R Z7527 u46 46),(R u47 Z712 47)⟩,⟨(R u96 (R u91 Z1426 91) 96),Z4944,(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨(R (R Z2398 u78 78) u112 112),(R Z5740 u114 114),(R (R Z2398 u78 78) u112 112),(R (R Z2398 u78 78) u112 112)⟩,⟨Z3325,Z6781,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3386,Z6833,(R u65 Z20 65)⟩,⟨(R (R Z754 u95 95) u111 111),Z4297,Z7644,(R (R Z754 u95 95) u111 111)⟩,⟨Z1498,(R Z4996 u114 114),Z1498,Z1498⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z5775 u106 106) u114 114),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u65 Z206 65),Z3596,(R Z7001 u95 95),(R u65 Z206 65)⟩,⟨(R u4 Z987 4),Z4638,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R (R Z1762 u106 106) u114 114),Z5145,(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨(R u117 Z2737 117),Z6046,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z379 68),Z3827,(R Z7154 u46 46),(R u68 Z379 68)⟩,⟨Z1132,(R Z4765 u78 78),Z1132,Z1132⟩,⟨Z1963,Z5304,Z1963,Z1963⟩,⟨(R u128 Z2893 128),Z6310,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R u68 Z590 68),Z4066,Z7424,(R u68 Z590 68)⟩,⟨Z1291,(R Z4881 u78 78),Z1291,Z1291⟩,⟨(R u121 Z2128 121),(R Z5573 u114 114),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3094,Z6606,Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3455,Z6884,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u1 Z814 1),Z4402,(R (R Z7701 u46 46) u95 95),(R u1 Z814 1)⟩,⟨(R u96 Z1528 96),(R Z5017 u106 106),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2634,(R Z5825 u114 114),Z2634,Z2634⟩⟩,⟨⟨Z257,Z3645,(R Z7059 u95 95),Z257⟩,⟨(R u53 Z1032 53),Z4694,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1822 4),Z5186,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2754 53),Z6114,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z431 65),Z3868,Z7195,(R u65 Z431 65)⟩,⟨(R Z1176 u95 95),(R Z4787 u78 78),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z1984,(R Z5363 u106 106),Z1984,Z1984⟩,⟨(R u57 Z2922 57),Z6370,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z645,Z4115,(R Z7453 u95 95),Z645⟩,⟨Z1329,(R Z4903 u78 78),Z1329,Z1329⟩,⟨(R (R u107 Z2239 107) u123 123),(R (R Z5666 u106 106) u114 114),(R (R u107 Z2239 107) u123 123),(R (R u107 Z2239 107) u123 123)⟩,⟨(R Z3180 u64 64),Z6718,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3503,(R Z6908 u95 95),(R u4 Z144 4)⟩,⟨Z887,Z4509,(R (R Z7783 u46 46) u95 95),Z887⟩,⟨(R (R Z1578 u27 27) u32 32),Z5048,(R (R Z1578 u27 27) u32 32),(R (R Z1578 u27 27) u32 32)⟩,⟨Z2671,(R Z5861 u114 114),Z2671,Z2671⟩⟩,⟨⟨Z315,Z3733,(R Z7086 u95 95),Z315⟩,⟨Z1087,Z4718,Z1087,Z1087⟩,⟨(R u68 Z1860 68),Z5231,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R Z2805 u114 114),Z6182,(R Z2805 u114 114),(R Z2805 u114 114)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z3907,Z7255,(R (R Z492 u78 78) u106 106)⟩,⟨(R Z1208 u32 32),(R Z4822 u78 78),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R Z2027 u111 111),(R Z5405 u114 114),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨Z2946,Z6462,Z2946,Z2946⟩⟩,⟨⟨Z669,Z4174,Z7501,Z669⟩,⟨(R (R (R u91 Z1392 91) u95 95) u123 123),(R Z4927 u106 106),(R (R (R u91 Z1392 91) u95 95) u123 123),(R (R (R u91 Z1392 91) u95 95) u123 123)⟩,⟨(R u47 Z2310 47),(R (R Z5711 u106 106) u114 114),(R u47 Z2310 47),(R u47 Z2310 47)⟩,⟨(R u128 (R u96 Z3294 96) 128),(R Z6744 u46 46),(R u128 (R u96 Z3294 96) 128),(R u128 (R u96 Z3294 96) 128)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3553,Z6941,(R u68 Z166 68)⟩,⟨Z947,(R Z4558 u106 106),Z947,Z947⟩,⟨(R u65 Z1689 65),Z5084,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2701,Z5978,Z2701,Z2701⟩⟩,⟨⟨(R u4 Z341 4),Z3780,(R Z7124 u46 46),(R u4 Z341 4)⟩,⟨Z1114,(R Z4740 u78 78),Z1114,Z1114⟩,⟨(R u117 Z1914 117),(R (R Z5271 u106 106) u114 114),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2843 117),Z6250,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4003 u78 78),Z7357,(R u4 Z554 4)⟩,⟨(R u57 Z1242 57),(R Z4854 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2077 u112 112),Z5538,(R Z2077 u112 112),(R Z2077 u112 112)⟩,⟨(R u57 Z3001 57),Z6538,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z716,Z4238,(R Z7542 u46 46),Z716⟩,⟨(R u96 Z1438 96),Z4949,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u48 (R u47 Z2404 47) 48),Z5744,(R u48 (R u47 Z2404 47) 48),(R u48 (R u47 Z2404 47) 48)⟩,⟨Z3337,Z6788,Z3337,Z3337⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3355,(R Z6797 u95 95),(R u1 Z7 1)⟩,⟨(R u47 Z721 47),Z4250,Z7567,(R u47 Z721 47)⟩,⟨Z1459,(R Z4969 u106 106),Z1459,Z1459⟩,⟨(R u47 Z2415 47),Z5749,(R u47 Z2415 47),(R u47 Z2415 47)⟩⟩,⟨⟨(R u68 Z171 68),Z3570,Z6961,(R u68 Z171 68)⟩,⟨(R u91 Z958 91),(R Z4574 u106 106),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1712,Z5111,Z1712,Z1712⟩,⟨(R Z2716 u114 114),Z5998,(R Z2716 u114 114),(R Z2716 u114 114)⟩⟩,⟨⟨(R u4 Z352 4),Z3787,(R Z7133 u46 46),(R u4 Z352 4)⟩,⟨Z1120,(R Z4747 u78 78),Z1120,Z1120⟩,⟨Z1931,(R Z5276 u106 106),Z1931,Z1931⟩,⟨(R u117 Z2848 117),Z6266,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4036 u78 78),(R Z7384 u46 46),(R u4 Z563 4)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R Z4860 u78 78) u106 106),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R Z2082 u112 112),(R (R Z5545 u106 106) u114 114),(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨Z3062,(R Z6554 u46 46),Z3062,Z3062⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3417,(R Z6844 u46 46),(R u65 Z25 65)⟩,⟨Z759,Z4310,Z7673,Z759⟩,⟨Z1507,(R Z5002 u106 106),Z1507,Z1507⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5780 u106 106),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u65 Z214 65),Z3609,Z7020,(R u65 Z214 65)⟩,⟨(R u68 Z1004 68),(R Z4674 u114 114),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1789 u43 43),(R Z5156 u106 106),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u117 Z2742 117),(R Z6066 u95 95),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u1 Z396 1),Z3833,Z7173,(R u1 Z396 1)⟩,⟨Z1146,(R Z4772 u78 78),Z1146,Z1146⟩,⟨Z1968,Z5310,Z1968,Z1968⟩,⟨(R u128 Z2902 128),Z6326,(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨Z603,Z4080,Z7434,Z603⟩,⟨Z1305,(R (R Z4892 u78 78) u114 114),Z1305,Z1305⟩,⟨(R Z2157 u46 46),Z5579,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R Z3102 u123 123),Z6646,(R Z3102 u123 123),(R Z3102 u123 123)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3471,Z6890,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u65 Z845 65),Z4410,(R Z7735 u95 95),(R u65 Z845 65)⟩,⟨(R u96 Z1537 96),Z5031,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2646,Z5832,Z2646,Z2646⟩⟩,⟨⟨Z277,Z3672,Z7070,Z277⟩,⟨(R u117 Z1056 117),Z4702,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u4 Z1833 4),Z5192,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2759 53),Z6138,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z452,Z3877,Z7205,Z452⟩,⟨(R Z1181 u95 95),(R Z4794 u78 78),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2000,Z5372,Z2000,Z2000⟩,⟨(R u121 Z2931 121),Z6382,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z650 u78 78),Z4126,(R Z7459 u95 95),(R Z650 u78 78)⟩,⟨Z1337,Z4913,Z1337,Z1337⟩,⟨(R u48 Z2254 48),(R Z5671 u106 106),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u128 Z3196 128),Z6725,(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3530,Z6917,(R u4 Z153 4)⟩,⟨Z911,Z4522,Z7810,Z911⟩,⟨(R u128 (R u96 Z1647 96) 128),Z5053,(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨Z2677,Z5868,Z2677,Z2677⟩⟩,⟨⟨Z323,Z3756,Z7097,Z323⟩,⟨Z1098,Z4726,Z1098,Z1098⟩,⟨(R u53 Z1874 53),Z5250,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2810 53),Z6206,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u107 Z523 107),(R Z3982 u78 78),(R Z7298 u95 95),(R u107 Z523 107)⟩,⟨(R u96 Z1216 96),(R (R Z4839 u78 78) u106 106),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2033,Z5412,Z2033,Z2033⟩,⟨(R u57 Z2951 57),(R Z6478 u46 46),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z705,Z4186,(R Z7513 u95 95),Z705⟩,⟨(R (R Z1417 u27 27) u32 32),Z4934,(R (R Z1417 u27 27) u32 32),(R (R Z1417 u27 27) u32 32)⟩,⟨(R Z2344 u111 111),(R Z5716 u106 106),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R u128 (R u96 Z3305 96) 128),(R Z6760 u46 46),(R u128 (R u96 Z3305 96) 128),(R u128 (R u96 Z3305 96) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3375,Z6819,(R u1 Z11 1)⟩,⟨(R u47 Z725 47),Z4266,Z7586,(R u47 Z725 47)⟩,⟨Z1472,Z4975,Z1472,Z1472⟩,⟨(R u48 (R u47 Z2459 47) 48),(R (R Z5762 u106 106) u114 114),(R u48 (R u47 Z2459 47) 48),(R u48 (R u47 Z2459 47) 48)⟩⟩,⟨⟨Z175,Z3585,Z6972,Z175⟩,⟨(R u4 Z973 4),(R Z4582 u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1723,(R Z5128 u106 106),Z1723,Z1723⟩,⟨(R u53 Z2724 53),(R Z6014 u46 46),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3800,(R Z7139 u95 95),(R u68 Z366 68)⟩,⟨Z1125,(R Z4752 u78 78),Z1125,Z1125⟩,⟨(R Z1948 u46 46),Z5290,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R Z2880 u64 64),(R Z6280 u46 46),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4045 u78 78),Z7399,(R u68 Z577 68)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z4865 u78 78) u106 106),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u57 Z2093 57),(R Z5550 u106 106),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R Z3075 u64 64),(R Z6577 u95 95),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3425,(R Z6854 u95 95),(R u65 Z30 65)⟩,⟨(R u48 Z771 48),Z4374,Z7680,(R u48 Z771 48)⟩,⟨Z1517,Z5008,Z1517,Z1517⟩,⟨Z2581,(R Z5784 u106 106),Z2581,Z2581⟩⟩,⟨⟨Z228,Z3621,Z7038,Z228⟩,⟨(R u68 Z1012 68),(R Z4679 u114 114),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1797,(R Z5178 u114 114),Z1797,Z1797⟩,⟨(R u117 Z2747 117),Z6078,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z418 65),Z3858,Z7186,(R u65 Z418 65)⟩,⟨Z1154,(R (R Z4778 u78 78) u114 114),Z1154,Z1154⟩,⟨Z1973,Z5329,Z1973,Z1973⟩,⟨Z2908,Z6342,Z2908,Z2908⟩⟩,⟨⟨Z619,Z4102,(R Z7440 u46 46),Z619⟩,⟨Z1313,(R Z4896 u78 78),Z1313,Z1313⟩,⟨(R Z2162 u46 46),Z5583,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6666,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3489,Z6895,(R u4 (R u1 Z91 1) 4)⟩,⟨Z859,Z4470,Z7748,Z859⟩,⟨(R Z1551 u78 78),Z5035,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R Z2661 u123 123),Z5837,(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨Z291,Z3684,Z7076,Z291⟩,⟨(R u117 Z1064 117),Z4708,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u4 Z1838 4),Z5206,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2763 53),(R Z6154 u46 46),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z462,Z3881,(R Z7239 u95 95),Z462⟩,⟨Z1192,(R Z4798 u78 78),Z1192,Z1192⟩,⟨Z2010,(R Z5379 u106 106),Z2010,Z2010⟩,⟨(R u121 Z2939 121),Z6422,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z655,Z4142,Z7466,Z655⟩,⟨(R u91 Z1369 91),Z4918,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R Z2266 u43 43),Z5701,(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨(R u128 Z3200 128),Z6733,(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3536,Z6933,(R u4 Z158 4)⟩,⟨(R Z916 u114 114),Z4539,Z7835,(R Z916 u114 114)⟩,⟨(R u128 (R u96 Z1651 96) 128),Z5057,(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨Z2681,Z5872,Z2681,Z2681⟩⟩,⟨⟨Z330,Z3761,(R Z7109 u95 95),Z330⟩,⟨Z1102,Z4730,Z1102,Z1102⟩,⟨(R u117 Z1900 117),(R Z5262 u114 114),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2820 53),(R Z6220 u46 46),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u91 Z531 91),(R Z3987 u78 78),Z7305,(R u91 Z531 91)⟩,⟨(R u96 Z1222 96),(R Z4845 u78 78),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u48 Z2050 48),Z5417,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u57 Z2955 57),(R Z6498 u95 95),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u47 Z709 47),Z4198,(R Z7522 u95 95),(R u47 Z709 47)⟩,⟨(R u96 (R u91 Z1421 91) 96),Z4940,(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨Z2382,Z5731,Z2382,Z2382⟩,⟨Z3319,Z6774,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3382,(R Z6825 u46 46),(R u1 Z16 1)⟩,⟨Z742,Z4282,(R Z7639 u46 46),Z742⟩,⟨(R Z1495 u95 95),Z4991,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R (R u48 (R Z2480 u46 46) 48) u64 64),(R Z5766 u106 106),(R (R u48 (R Z2480 u46 46) 48) u64 64),(R (R u48 (R Z2480 u46 46) 48) u64 64)⟩⟩,⟨⟨(R u1 Z182 1),Z3593,Z6986,(R u1 Z182 1)⟩,⟨(R u4 Z982 4),(R Z4626 u114 114),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1734,Z5137,Z1734,Z1734⟩,⟨(R u53 Z2732 53),Z6034,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z373 68),Z3809,Z7146,(R u68 Z373 68)⟩,⟨Z1129,(R Z4760 u78 78),Z1129,Z1129⟩,⟨Z1954,(R Z5300 u114 114),Z1954,Z1954⟩,⟨(R Z2885 u64 64),Z6302,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u68 Z586 68),Z4050,(R Z7407 u46 46),(R u68 Z586 68)⟩,⟨(R u121 Z1280 121),(R Z4878 u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5564,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u128 Z3089 128),(R (R Z6588 u46 46) u95 95),(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3451,(R Z6870 u46 46),(R u65 Z34 65)⟩,⟨(R u96 Z792 96),Z4390,Z7692,(R u96 Z792 96)⟩,⟨(R Z1521 u32 32),(R Z5013 u106 106),(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨Z2618,(R Z5788 u106 106),Z2618,Z2618⟩⟩,⟨⟨Z250,Z3641,(R Z7049 u46 46),Z250⟩,⟨Z1018,(R Z4690 u114 114),Z1018,Z1018⟩,⟨(R u107 Z1808 107),(R Z5182 u114 114),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u117 Z2751 117),Z6106,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z427 65),Z3862,Z7191,(R u65 Z427 65)⟩,⟨Z1165,(R Z4782 u78 78),Z1165,Z1165⟩,⟨Z1977,Z5339,Z1977,Z1977⟩,⟨(R u57 Z2918 57),Z6358,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z640,Z4110,Z7448,Z640⟩,⟨Z1326,(R Z4900 u78 78),Z1326,Z1326⟩,⟨(R u107 Z2230 107),(R Z5653 u106 106),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z6696 u46 46),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3498,Z6902,(R u68 (R u65 Z117 65) 68)⟩,⟨Z879,Z4502,(R Z7759 u46 46),Z879⟩,⟨Z1573,(R Z5045 u114 114),Z1573,Z1573⟩,⟨Z2668,(R Z5857 u114 114),Z2668,Z2668⟩⟩,⟨⟨Z304,Z3712,Z7083,Z304⟩,⟨Z1070,Z4714,Z1070,Z1070⟩,⟨(R u68 Z1854 68),Z5227,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2787 117),Z6174,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z3885,Z7251,(R (R Z488 u78 78) u106 106)⟩,⟨Z1205,(R Z4818 u78 78),Z1205,Z1205⟩,⟨(R Z2024 u111 111),Z5396,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u121 Z2943 121),Z6450,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z663,(R Z4166 u114 114),(R Z7475 u46 46),Z663⟩,⟨(R (R (R u91 Z1389 91) u95 95) u123 123),Z4923,(R (R (R u91 Z1389 91) u95 95) u123 123),(R (R (R u91 Z1389 91) u95 95) u123 123)⟩,⟨Z2295,Z5706,Z2295,Z2295⟩,⟨(R u47 Z3231 47),(R Z6739 u95 95),(R u47 Z3231 47),(R u47 Z3231 47)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3547,(R Z6937 u95 95),(R u68 Z163 68)⟩,⟨(R Z941 u27 27),Z4550,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u1 Z1663 1),Z5072,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2698,Z5966,Z2698,Z2698⟩⟩,⟨⟨(R u4 Z335 4),Z3775,(R Z7119 u95 95),(R u4 Z335 4)⟩,⟨Z1108,(R Z4735 u78 78),Z1108,Z1108⟩,⟨(R u117 Z1909 117),Z5266,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2834 117),Z6238,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z546,(R Z3996 u78 78),(R Z7349 u46 46),Z546⟩,⟨(R u96 Z1228 96),(R (R Z4849 u78 78) u106 106),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2066,(R Z5532 u106 106),Z2066,Z2066⟩,⟨(R u121 Z2979 121),(R Z6518 u46 46),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z713,Z4222,(R Z7533 u95 95),Z713⟩,⟨(R u96 (R u91 Z1427 91) 96),(R Z4946 u114 114),(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨(R (R Z2399 u78 78) u106 106),(R Z5741 u114 114),(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨Z3327,Z6783,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3388,(R Z6835 u46 46),(R u65 Z21 65)⟩,⟨(R (R Z755 u95 95) u111 111),Z4298,Z7646,(R (R Z755 u95 95) u111 111)⟩,⟨(R Z1499 u95 95),Z4997,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z5776 u106 106) u114 114),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u65 Z207 65),Z3599,(R (R Z7005 u46 46) u95 95),(R u65 Z207 65)⟩,⟨(R u4 Z989 4),Z4641,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R (R Z1763 u106 106) u114 114),Z5146,(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨(R u117 Z2738 117),Z6050,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z384,Z3828,(R Z7159 u46 46),Z384⟩,⟨Z1134,(R Z4766 u78 78),Z1134,Z1134⟩,⟨Z1964,Z5306,Z1964,Z1964⟩,⟨(R u128 Z2894 128),(R Z6314 u95 95),(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R u68 Z592 68),Z4074,(R Z7425 u95 95),(R u68 Z592 68)⟩,⟨Z1296,(R Z4882 u78 78),Z1296,Z1296⟩,⟨Z2138,(R Z5574 u114 114),Z2138,Z2138⟩,⟨(R u128 Z3095 128),Z6610,(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3456,Z6886,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u1 Z823 1),Z4404,Z7718,(R u1 Z823 1)⟩,⟨(R u96 Z1530 96),(R Z5018 u106 106),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2635,(R Z5827 u114 114),Z2635,Z2635⟩⟩,⟨⟨Z264,Z3647,Z7062,Z264⟩,⟨(R u53 Z1038 53),Z4696,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u4 Z1825 4),Z5187,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2755 53),Z6122,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z436,Z3873,Z7197,Z436⟩,⟨(R Z1177 u95 95),(R Z4788 u78 78),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R u47 Z1985 47),Z5368,(R u47 Z1985 47),(R u47 Z1985 47)⟩,⟨(R u57 Z2926 57),Z6374,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z646 u78 78),Z4118,(R Z7454 u95 95),(R Z646 u78 78)⟩,⟨Z1331,Z4904,Z1331,Z1331⟩,⟨(R (R (R u107 Z2240 107) u111 111) u123 123),(R Z5667 u106 106),(R (R (R u107 Z2240 107) u111 111) u123 123),(R (R (R u107 Z2240 107) u111 111) u123 123)⟩,⟨(R (R Z3181 u46 46) u64 64),Z6719,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3505,Z6910,(R u4 Z145 4)⟩,⟨Z888,Z4510,(R (R Z7787 u46 46) u95 95),Z888⟩,⟨(R u96 Z1643 96),Z5049,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2672,(R Z5862 u114 114),Z2672,Z2672⟩⟩,⟨⟨Z316,Z3737,Z7087,Z316⟩,⟨Z1088,Z4719,Z1088,Z1088⟩,⟨(R u68 Z1862 68),Z5232,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2806,Z6190,Z2806,Z2806⟩⟩,⟨⟨(R Z514 u27 27),Z3959,(R (R Z7261 u46 46) u95 95),(R Z514 u27 27)⟩,⟨Z1209,(R Z4823 u78 78),Z1209,Z1209⟩,⟨(R Z2028 u111 111),(R Z5407 u114 114),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u57 Z2947 57),Z6469,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z675 u46 46),Z4178,Z7502,(R Z675 u46 46)⟩,⟨(R (R (R u91 Z1393 91) u95 95) u123 123),Z4929,(R (R (R u91 Z1393 91) u95 95) u123 123),(R (R (R u91 Z1393 91) u95 95) u123 123)⟩,⟨(R Z2320 u46 46),(R Z5712 u106 106),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u128 (R u96 Z3297 96) 128),Z6746,(R u128 (R u96 Z3297 96) 128),(R u128 (R u96 Z3297 96) 128)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3563,(R Z6942 u46 46),(R u68 Z167 68)⟩,⟨(R u91 Z948 91),(R Z4559 u106 106),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u65 Z1694 65),Z5086,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2710,Z5982,Z2710,Z2710⟩⟩,⟨⟨(R u4 Z345 4),Z3782,Z7126,(R u4 Z345 4)⟩,⟨Z1115,(R (R Z4741 u78 78) u106 106),Z1115,Z1115⟩,⟨(R u117 Z1917 117),(R Z5272 u106 106),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2844 117),Z6254,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4010 u78 78) u106 106),(R Z7358 u46 46),(R u4 Z555 4)⟩,⟨(R u57 Z1244 57),(R Z4855 u78 78),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2078 u112 112),Z5539,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u57 Z3010 57),Z6545,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z717,Z4242,Z7544,Z717⟩,⟨(R u96 Z1439 96),Z4950,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u48 (R u47 Z2405 47) 48),Z5745,(R u48 (R u47 Z2405 47) 48),(R u48 (R u47 Z2405 47) 48)⟩,⟨Z3341,(R Z6789 u46 46),Z3341,Z3341⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3357,Z6800,(R u1 Z8 1)⟩,⟨Z722,Z4257,Z7568,Z722⟩,⟨Z1469,Z4971,Z1469,Z1469⟩,⟨(R u47 Z2416 47),Z5750,(R u47 Z2416 47),(R u47 Z2416 47)⟩⟩,⟨⟨(R u68 Z172 68),Z3581,Z6964,(R u68 Z172 68)⟩,⟨(R u91 Z961 91),(R Z4578 u106 106),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1714,Z5112,Z1714,Z1714⟩,⟨Z2717,Z6002,Z2717,Z2717⟩⟩,⟨⟨(R u4 Z353 4),Z3789,Z7135,(R u4 Z353 4)⟩,⟨Z1122,(R Z4748 u78 78),Z1122,Z1122⟩,⟨Z1937,(R Z5286 u114 114),Z1937,Z1937⟩,⟨Z2857,Z6270,Z2857,Z2857⟩⟩,⟨⟨(R u4 Z564 4),(R Z4038 u78 78),(R Z7388 u46 46),(R u4 Z564 4)⟩,⟨(R u121 Z1268 121),(R (R (R Z4862 u78 78) u106 106) u114 114),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2083,(R Z5546 u106 106),Z2083,Z2083⟩,⟨Z3072,(R Z6556 u46 46),Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3418,Z6846,(R u65 Z26 65)⟩,⟨Z760,Z4311,(R Z7674 u46 46),Z760⟩,⟨Z1508,Z5004,Z1508,Z1508⟩,⟨Z2572,(R Z5781 u106 106),Z2572,Z2572⟩⟩,⟨⟨(R u65 Z218 65),Z3610,Z7022,(R u65 Z218 65)⟩,⟨(R u68 Z1006 68),(R Z4676 u114 114),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1790 u43 43),(R Z5166 u114 114),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u117 Z2743 117),Z6070,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u1 Z398 1),Z3835,Z7178,(R u1 Z398 1)⟩,⟨Z1150,(R Z4773 u78 78),Z1150,Z1150⟩,⟨Z1970,Z5311,Z1970,Z1970⟩,⟨(R u128 Z2903 128),Z6330,(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨Z609,(R Z4082 u106 106),(R Z7435 u95 95),Z609⟩,⟨Z1308,(R (R Z4893 u78 78) u114 114),Z1308,Z1308⟩,⟨(R Z2158 u46 46),Z5580,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6654,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3472,Z6891,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u65 Z849 65),Z4413,(R (R Z7737 u46 46) u95 95),(R u65 Z849 65)⟩,⟨(R u96 Z1539 96),Z5032,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2649,Z5833,Z2649,Z2649⟩⟩,⟨⟨(R Z279 u78 78),Z3674,Z7071,(R Z279 u78 78)⟩,⟨(R u117 Z1058 117),Z4705,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u4 Z1834 4),Z5194,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2760 53),Z6145,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z456,Z3878,Z7217,Z456⟩,⟨Z1182,(R Z4795 u78 78),Z1182,Z1182⟩,⟨Z2004,(R Z5374 u106 106),Z2004,Z2004⟩,⟨(R u121 Z2932 121),(R Z6386 u46 46),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z651,Z4127,Z7461,Z651⟩,⟨Z1338,(R Z4915 u114 114),Z1338,Z1338⟩,⟨Z2258,Z5686,Z2258,Z2258⟩,⟨(R u128 Z3197 128),Z6726,(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3531,(R Z6923 u95 95),(R u4 Z154 4)⟩,⟨(R Z913 u114 114),(R Z4530 u114 114),(R Z7813 u46 46),(R Z913 u114 114)⟩,⟨(R u128 (R u96 Z1648 96) 128),Z5054,(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨Z2678,Z5869,Z2678,Z2678⟩⟩,⟨⟨Z327,Z3758,(R Z7098 u95 95),Z327⟩,⟨Z1099,Z4727,Z1099,Z1099⟩,⟨(R u53 Z1879 53),(R Z5252 u114 114),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2817 53),Z6210,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u91 Z525 91),(R Z3984 u78 78),Z7301,(R u91 Z525 91)⟩,⟨(R u96 Z1217 96),(R Z4841 u78 78),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u48 Z2038 48),Z5413,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u57 Z2952 57),(R Z6480 u46 46),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z706,Z4187,Z7516,Z706⟩,⟨(R Z1418 u27 27),Z4935,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R Z2345 u111 111),Z5727,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u128 (R u96 Z3308 96) 128),Z6764,(R u128 (R u96 Z3308 96) 128),(R u128 (R u96 Z3308 96) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3376,(R Z6820 u95 95),(R u1 Z12 1)⟩,⟨Z732,Z4270,(R Z7588 u95 95),Z732⟩,⟨Z1473,Z4976,Z1473,Z1473⟩,⟨(R u48 (R u47 Z2461 47) 48),(R Z5763 u106 106),(R u48 (R u47 Z2461 47) 48),(R u48 (R u47 Z2461 47) 48)⟩⟩,⟨⟨(R u1 Z176 1),Z3586,(R Z6973 u95 95),(R u1 Z176 1)⟩,⟨(R u4 Z976 4),(R Z4585 u106 106),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1724,Z5130,Z1724,Z1724⟩,⟨(R u53 Z2725 53),(R Z6016 u46 46),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z367 68),Z3801,(R Z7140 u95 95),(R u68 Z367 68)⟩,⟨Z1126,(R Z4754 u78 78),Z1126,Z1126⟩,⟨(R Z1949 u46 46),Z5291,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R Z2881 u64 64),Z6286,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4046 u78 78),Z7400,(R u68 Z580 68)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z4866 u78 78) u106 106),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u57 Z2100 57),(R Z5560 u114 114),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3076,(R Z6578 u95 95),Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3427,(R Z6859 u46 46),(R u65 Z31 65)⟩,⟨(R u48 Z773 48),Z4378,(R Z7683 u46 46),(R u48 Z773 48)⟩,⟨Z1518,Z5009,Z1518,Z1518⟩,⟨Z2582,(R Z5785 u106 106),Z2582,Z2582⟩⟩,⟨⟨Z243,Z3633,Z7042,Z243⟩,⟨(R u68 Z1013 68),(R Z4682 u114 114),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u107 Z1802 107),(R Z5179 u114 114),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨(R u117 Z2748 117),Z6082,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z421 65),Z3859,Z7188,(R u65 Z421 65)⟩,⟨Z1155,(R Z4779 u78 78),Z1155,Z1155⟩,⟨Z1974,(R Z5330 u106 106),Z1974,Z1974⟩,⟨(R u57 Z2914 57),Z6344,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z637,Z4103,Z7442,Z637⟩,⟨Z1314,(R Z4897 u78 78),Z1314,Z1314⟩,⟨(R u107 Z2217 107),Z5584,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z6674 u46 46),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3491,Z6896,(R u4 (R u1 Z92 1) 4)⟩,⟨Z864,(R Z4474 u106 106),Z7754,Z864⟩,⟨Z1567,(R Z5042 u114 114),Z1567,Z1567⟩,⟨(R Z2665 u123 123),(R Z5853 u114 114),(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨Z301,Z3691,Z7077,Z301⟩,⟨(R u117 Z1065 117),Z4710,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u68 Z1848 68),Z5207,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2781 117),(R Z6156 u46 46),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z466,Z3882,(R Z7248 u95 95),Z466⟩,⟨Z1195,(R Z4814 u78 78),Z1195,Z1195⟩,⟨Z2013,(R Z5381 u106 106),Z2013,Z2013⟩,⟨(R u121 Z2940 121),Z6426,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z657,Z4146,Z7468,Z657⟩,⟨(R u91 Z1370 91),Z4919,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u107 Z2276 107),Z5703,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3209,Z6734,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3540,Z6934,(R u68 Z160 68)⟩,⟨Z917,Z4542,(R Z7838 u46 46),Z917⟩,⟨(R u128 (R u96 Z1652 96) 128),(R Z5067 u114 114),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2691,Z5954,Z2691,Z2691⟩⟩,⟨⟨Z332,Z3762,Z7112,Z332⟩,⟨Z1103,Z4732,Z1103,Z1103⟩,⟨(R u117 Z1903 117),Z5263,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2821 53),Z6226,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u107 Z532 107),(R Z3988 u78 78),(R Z7316 u46 46),(R u107 Z532 107)⟩,⟨(R u96 Z1223 96),(R Z4846 u78 78),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2053,(R Z5522 u106 106),Z2053,Z2053⟩,⟨(R u57 Z2956 57),Z6502,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z710,Z4206,Z7525,Z710⟩,⟨(R u91 Z1424 91),Z4941,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R (R (R Z2396 u78 78) u106 106) u112 112),(R Z5738 u114 114),(R (R (R Z2396 u78 78) u106 106) u112 112),(R (R (R Z2396 u78 78) u106 106) u112 112)⟩,⟨Z3321,(R Z6775 u46 46),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3384,Z6827,(R u1 Z17 1)⟩,⟨(R Z752 u95 95),(R Z4290 u114 114),Z7641,(R Z752 u95 95)⟩,⟨(R Z1496 u95 95),(R Z4992 u106 106),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2507,(R Z5767 u106 106),Z2507,Z2507⟩⟩,⟨⟨(R u1 Z186 1),Z3594,(R Z6992 u95 95),(R u1 Z186 1)⟩,⟨(R u4 Z984 4),Z4629,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1735,(R Z5138 u106 106),Z1735,Z1735⟩,⟨(R u53 Z2735 53),Z6038,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z377 68),Z3823,(R Z7148 u46 46),(R u68 Z377 68)⟩,⟨Z1130,(R (R Z4762 u78 78) u114 114),Z1130,Z1130⟩,⟨Z1959,(R Z5302 u114 114),Z1959,Z1959⟩,⟨(R u128 Z2890 128),Z6306,(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩,⟨⟨(R u68 Z587 68),Z4054,Z7411,(R u68 Z587 68)⟩,⟨Z1288,(R Z4879 u78 78),Z1288,Z1288⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5565,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u128 Z3090 128),(R Z6594 u95 95),(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩⟩,⟨⟨⟨Z35,Z3452,(R Z6874 u46 46),Z35⟩,⟨(R (R Z806 u78 78) u112 112),(R Z4397 u114 114),(R Z7693 u46 46),(R (R Z806 u78 78) u112 112)⟩,⟨(R Z1526 u32 32),(R (R Z5015 u106 106) u114 114),(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨Z2622,(R Z5823 u114 114),Z2622,Z2622⟩⟩,⟨⟨Z251,Z3642,Z7053,Z251⟩,⟨Z1023,(R Z4691 u114 114),Z1023,Z1023⟩,⟨Z1814,Z5183,Z1814,Z1814⟩,⟨(R u117 Z2752 117),Z6110,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z428 65),Z3863,Z7192,(R u65 Z428 65)⟩,⟨Z1167,(R Z4783 u78 78),Z1167,Z1167⟩,⟨(R u47 Z1979 47),(R Z5353 u106 106),(R u47 Z1979 47),(R u47 Z1979 47)⟩,⟨(R u57 Z2920 57),Z6362,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z641,Z4113,(R Z7449 u46 46),Z641⟩,⟨Z1327,(R Z4901 u78 78),Z1327,Z1327⟩,⟨(R (R (R u107 Z2236 107) u111 111) u123 123),(R Z5657 u114 114),(R (R (R u107 Z2236 107) u111 111) u123 123),(R (R (R u107 Z2236 107) u111 111) u123 123)⟩,⟨Z3158,Z6713,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3500,Z6906,(R u68 (R u65 Z118 65) 68)⟩,⟨Z882,Z4505,(R Z7764 u46 46),Z882⟩,⟨(R (R Z1574 u27 27) u32 32),(R Z5046 u114 114),(R (R Z1574 u27 27) u32 32),(R (R Z1574 u27 27) u32 32)⟩,⟨Z2669,(R Z5859 u114 114),Z2669,Z2669⟩⟩,⟨⟨Z306,Z3713,Z7084,Z306⟩,⟨Z1076,Z4716,Z1076,Z1076⟩,⟨(R u68 Z1857 68),(R Z5229 u114 114),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2788 117),Z6176,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R Z490 u106 106),Z3886,Z7252,(R Z490 u106 106)⟩,⟨(R Z1206 u32 32),(R (R Z4820 u78 78) u114 114),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R Z2025 u111 111),(R Z5403 u114 114),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u121 Z2944 121),Z6453,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z664,(R Z4168 u114 114),(R Z7479 u46 46),Z664⟩,⟨(R (R (R u91 Z1390 91) u95 95) u123 123),Z4925,(R (R (R u91 Z1390 91) u95 95) u123 123),(R (R (R u91 Z1390 91) u95 95) u123 123)⟩,⟨(R u47 Z2306 47),Z5707,(R u47 Z2306 47),(R u47 Z2306 47)⟩,⟨(R Z3233 u64 64),Z6740,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3548,Z6939,(R u68 Z164 68)⟩,⟨(R Z942 u27 27),Z4551,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u1 Z1668 1),Z5074,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2699,Z5970,Z2699,Z2699⟩⟩,⟨⟨(R u4 Z339 4),Z3776,Z7122,(R u4 Z339 4)⟩,⟨Z1110,(R Z4737 u78 78),Z1110,Z1110⟩,⟨(R u117 Z1911 117),Z5267,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2835 117),Z6242,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4001 u78 78),(R Z7353 u95 95),(R u4 Z548 4)⟩,⟨Z1231,(R Z4851 u78 78),Z1231,Z1231⟩,⟨Z2068,(R Z5536 u114 114),Z2068,Z2068⟩,⟨(R (R Z2998 u106 106) u114 114),(R Z6520 u46 46),(R (R Z2998 u106 106) u114 114),(R (R Z2998 u106 106) u114 114)⟩⟩,⟨⟨(R u47 Z714 47),(R Z4230 u114 114),(R (R Z7535 u46 46) u95 95),(R u47 Z714 47)⟩,⟨(R u91 Z1429 91),Z4947,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R (R (R Z2400 u78 78) u106 106) u112 112),(R Z5742 u114 114),(R (R (R Z2400 u78 78) u106 106) u112 112),(R (R (R Z2400 u78 78) u106 106) u112 112)⟩,⟨Z3331,(R Z6784 u95 95),Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3412,(R Z6839 u95 95),(R u65 Z22 65)⟩,⟨(R (R Z756 u95 95) u111 111),Z4302,(R Z7648 u46 46),(R (R Z756 u95 95) u111 111)⟩,⟨Z1500,Z4998,Z1500,Z1500⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R Z5777 u106 106) u114 114),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u65 Z208 65),Z3601,Z7009,(R u65 Z208 65)⟩,⟨(R u4 Z990 4),Z4642,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1765,Z5147,Z1765,Z1765⟩,⟨(R u117 Z2739 117),Z6054,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z387,Z3829,(R Z7163 u46 46),Z387⟩,⟨Z1135,(R Z4767 u78 78),Z1135,Z1135⟩,⟨Z1965,Z5307,Z1965,Z1965⟩,⟨Z2897,(R Z6316 u95 95),Z2897,Z2897⟩⟩,⟨⟨Z595,Z4077,Z7428,Z595⟩,⟨Z1299,(R (R Z4889 u78 78) u114 114),Z1299,Z1299⟩,⟨Z2140,(R Z5576 u114 114),Z2140,Z2140⟩,⟨(R u128 Z3096 128),(R Z6614 u46 46),(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3458,Z6887,(R u4 (R u1 Z39 1) 4)⟩,⟨Z833,Z4405,(R Z7719 u46 46),Z833⟩,⟨Z1531,(R Z5019 u106 106),Z1531,Z1531⟩,⟨Z2636,Z5828,Z2636,Z2636⟩⟩,⟨⟨Z270,Z3649,(R Z7064 u46 46),Z270⟩,⟨(R u53 Z1041 53),Z4697,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u4 Z1827 4),Z5189,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2756 53),Z6126,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z440,Z3874,(R Z7198 u46 46),Z440⟩,⟨Z1178,(R (R Z4789 u78 78) u106 106),Z1178,Z1178⟩,⟨(R u47 Z1986 47),Z5369,(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R u57 Z2927 57),Z6377,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z647 u78 78),Z4119,(R Z7455 u95 95),(R Z647 u78 78)⟩,⟨Z1332,Z4905,Z1332,Z1332⟩,⟨(R (R (R u107 Z2241 107) u111 111) u123 123),(R Z5668 u106 106),(R (R (R u107 Z2241 107) u111 111) u123 123),(R (R (R u107 Z2241 107) u111 111) u123 123)⟩,⟨(R (R Z3182 u46 46) u64 64),Z6720,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3506,Z6912,(R u4 Z147 4)⟩,⟨Z890,Z4511,Z7797,Z890⟩,⟨(R u96 Z1644 96),Z5050,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2673,Z5863,Z2673,Z2673⟩⟩,⟨⟨Z317,Z3738,Z7089,Z317⟩,⟨Z1090,Z4720,Z1090,Z1090⟩,⟨(R u68 Z1863 68),Z5233,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2807 53),Z6194,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R Z515 u43 43),Z3967,(R Z7279 u46 46),(R Z515 u43 43)⟩,⟨(R u96 Z1210 96),(R Z4824 u78 78),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R Z2029 u111 111),Z5408,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u57 Z2948 57),Z6470,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z676 u46 46),Z4181,(R Z7503 u95 95),(R Z676 u46 46)⟩,⟨Z1394,(R Z4931 u114 114),Z1394,Z1394⟩,⟨Z2328,(R Z5713 u106 106),Z2328,Z2328⟩,⟨(R u128 (R u96 Z3299 96) 128),Z6749,(R u128 (R u96 Z3299 96) 128),(R u128 (R u96 Z3299 96) 128)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3564,Z6944,(R u68 Z168 68)⟩,⟨(R u91 Z952 91),(R (R Z4566 u106 106) u114 114),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u65 Z1698 65),Z5087,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2713 u114 114),Z5986,(R Z2713 u114 114),(R Z2713 u114 114)⟩⟩,⟨⟨(R u4 Z346 4),Z3783,(R Z7128 u95 95),(R u4 Z346 4)⟩,⟨Z1116,(R Z4743 u78 78),Z1116,Z1116⟩,⟨Z1924,(R Z5273 u106 106),Z1924,Z1924⟩,⟨(R u117 Z2845 117),(R Z6258 u95 95),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4018 u78 78),Z7360,(R u4 Z557 4)⟩,⟨(R u57 Z1245 57),(R Z4856 u78 78),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2079,Z5540,Z2079,Z2079⟩,⟨Z3052,Z6546,Z3052,Z3052⟩⟩,⟨⟨(R u47 Z718 47),Z4243,Z7546,(R u47 Z718 47)⟩,⟨Z1447,Z4951,Z1447,Z1447⟩,⟨(R u48 (R u47 Z2409 47) 48),Z5746,(R u48 (R u47 Z2409 47) 48),(R u48 (R u47 Z2409 47) 48)⟩,⟨Z3351,Z6791,Z3351,Z3351⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3359,(R Z6802 u46 46),(R u1 Z9 1)⟩,⟨(R u47 Z723 47),Z4258,(R Z7574 u46 46),(R u47 Z723 47)⟩,⟨Z1470,(R Z4973 u114 114),Z1470,Z1470⟩,⟨(R u47 Z2417 47),Z5751,(R u47 Z2417 47),(R u47 Z2417 47)⟩⟩,⟨⟨(R u68 Z173 68),Z3582,Z6965,(R u68 Z173 68)⟩,⟨Z966,(R Z4579 u106 106),Z966,Z966⟩,⟨Z1718,Z5113,Z1718,Z1718⟩,⟨(R Z2718 u114 114),Z6006,(R Z2718 u114 114),(R Z2718 u114 114)⟩⟩,⟨⟨(R u68 Z361 68),Z3793,(R Z7137 u95 95),(R u68 Z361 68)⟩,⟨Z1123,(R Z4749 u78 78),Z1123,Z1123⟩,⟨(R Z1945 u46 46),Z5288,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2859,Z6274,Z2859,Z2859⟩⟩,⟨⟨(R u4 Z566 4),(R Z4041 u78 78),(R Z7393 u46 46),(R u4 Z566 4)⟩,⟨(R u121 Z1270 121),(R (R Z4863 u78 78) u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2089 57),(R Z5547 u106 106),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z3073 u64 64),Z6562,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3422,(R Z6850 u95 95),(R u65 Z28 65)⟩,⟨(R u48 Z762 48),Z4312,Z7676,(R u48 Z762 48)⟩,⟨Z1509,(R Z5006 u114 114),Z1509,Z1509⟩,⟨Z2573,(R Z5782 u106 106),Z2573,Z2573⟩⟩,⟨⟨(R u65 Z219 65),Z3613,(R Z7023 u46 46),(R u65 Z219 65)⟩,⟨(R u68 Z1008 68),(R Z4677 u114 114),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u107 Z1793 107),Z5167,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u117 Z2744 117),Z6074,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u1 Z404 1),Z3837,(R Z7179 u95 95),(R u1 Z404 1)⟩,⟨Z1151,(R (R Z4774 u78 78) u106 106),Z1151,Z1151⟩,⟨Z1971,Z5312,Z1971,Z1971⟩,⟨Z2904,(R Z6334 u46 46),Z2904,Z2904⟩⟩,⟨⟨Z615,Z4090,Z7438,Z615⟩,⟨Z1310,(R Z4894 u78 78),Z1310,Z1310⟩,⟨(R Z2159 u46 46),Z5581,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6658 u46 46),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3477,(R Z6892 u95 95),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u65 Z851 65),Z4414,(R Z7739 u95 95),(R u65 Z851 65)⟩,⟨(R u96 Z1541 96),Z5033,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2658,Z5834,Z2658,Z2658⟩⟩,⟨⟨(R Z280 u78 78),Z3675,Z7072,(R Z280 u78 78)⟩,⟨(R u117 Z1059 117),Z4706,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u4 Z1836 4),(R Z5202 u114 114),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2761 53),Z6146,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z459,Z3879,Z7228,Z459⟩,⟨Z1186,(R Z4796 u78 78),Z1186,Z1186⟩,⟨Z2007,(R (R Z5376 u106 106) u114 114),Z2007,Z2007⟩,⟨(R u121 Z2933 121),Z6394,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z653,Z4134,Z7463,Z653⟩,⟨Z1339,Z4916,Z1339,Z1339⟩,⟨(R u48 Z2259 48),(R Z5694 u114 114),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u128 Z3198 128),(R Z6727 u46 46),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3533,(R Z6928 u46 46),(R u4 Z156 4)⟩,⟨(R Z914 u114 114),Z4535,(R Z7828 u46 46),(R Z914 u114 114)⟩,⟨(R u96 Z1649 96),Z5055,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2679,Z5870,Z2679,Z2679⟩⟩,⟨⟨Z328,Z3759,Z7107,Z328⟩,⟨Z1100,Z4728,Z1100,Z1100⟩,⟨(R u53 Z1885 53),Z5257,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2818 53),Z6214,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u107 Z526 107),(R Z3985 u78 78),Z7302,(R u107 Z526 107)⟩,⟨(R u96 Z1219 96),(R (R Z4843 u78 78) u114 114),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u48 Z2044 48),Z5414,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u57 Z2953 57),Z6486,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z707,Z4188,(R Z7518 u46 46),Z707⟩,⟨(R (R Z1419 u27 27) u32 32),Z4936,(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2346,Z5728,Z2346,Z2346⟩,⟨(R u128 (R Z3311 u112 112) 128),Z6769,(R u128 (R Z3311 u112 112) 128),(R u128 (R Z3311 u112 112) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3378,Z6823,(R u1 Z13 1)⟩,⟨Z733,(R Z4274 u106 106),(R (R Z7601 u46 46) u95 95),Z733⟩,⟨Z1479,Z4977,Z1479,Z1479⟩,⟨(R u48 (R u47 Z2463 47) 48),(R Z5764 u106 106),(R u48 (R u47 Z2463 47) 48),(R u48 (R u47 Z2463 47) 48)⟩⟩,⟨⟨(R u1 Z180 1),Z3589,(R Z6978 u46 46),(R u1 Z180 1)⟩,⟨(R u4 Z978 4),(R Z4586 u106 106),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1726,(R Z5132 u114 114),Z1726,Z1726⟩,⟨(R u53 Z2728 53),Z6022,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z371 68),Z3803,(R (R Z7141 u46 46) u95 95),(R u68 Z371 68)⟩,⟨Z1127,(R Z4756 u78 78),Z1127,Z1127⟩,⟨(R Z1950 u46 46),(R Z5298 u114 114),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R Z2883 u64 64),Z6294,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4047 u78 78),Z7401,(R u68 Z581 68)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z4867 u78 78) u106 106),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u57 Z2102 57),Z5561,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R Z3077 u64 64),(R Z6582 u95 95),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3428,(R Z6865 u46 46),(R u65 Z32 65)⟩,⟨(R Z779 u32 32),(R Z4381 u106 106),(R Z7688 u95 95),(R Z779 u32 32)⟩,⟨Z1519,Z5010,Z1519,Z1519⟩,⟨Z2585,(R Z5786 u106 106),Z2585,Z2585⟩⟩,⟨⟨Z248,Z3637,Z7043,Z248⟩,⟨(R u68 Z1015 68),(R Z4686 u114 114),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1803,(R Z5180 u114 114),Z1803,Z1803⟩,⟨(R u117 Z2749 117),(R Z6086 u46 46),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z422 65),Z3860,Z7189,(R u65 Z422 65)⟩,⟨Z1158,(R Z4780 u78 78),Z1158,Z1158⟩,⟨Z1975,Z5336,Z1975,Z1975⟩,⟨(R u57 Z2916 57),Z6350,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z638,Z4106,(R Z7444 u95 95),Z638⟩,⟨Z1319,(R Z4898 u78 78),Z1319,Z1319⟩,⟨(R u107 Z2219 107),Z5585,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6682,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3493,(R Z6897 u46 46),(R u68 (R u65 Z115 65) 68)⟩,⟨Z869,Z4493,(R Z7755 u46 46),Z869⟩,⟨Z1568,(R Z5043 u114 114),Z1568,Z1568⟩,⟨Z2666,(R Z5854 u114 114),Z2666,Z2666⟩⟩,⟨⟨Z302,Z3707,(R Z7078 u46 46),Z302⟩,⟨(R u117 Z1067 117),Z4712,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1851 68),Z5224,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2782 117),Z6162,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z469,Z3883,Z7249,Z469⟩,⟨Z1198,(R Z4815 u78 78),Z1198,Z1198⟩,⟨Z2016,Z5392,Z2016,Z2016⟩,⟨(R u121 Z2941 121),(R Z6434 u46 46),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z658,(R Z4150 u106 106),(R Z7470 u46 46),Z658⟩,⟨(R u91 Z1375 91),Z4920,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u107 Z2278 107),Z5704,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3211,Z6736,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3545,Z6935,(R u68 Z161 68)⟩,⟨(R Z938 u27 27),Z4545,(R Z7844 u46 46),(R Z938 u27 27)⟩,⟨(R u96 (R Z1653 u95 95) 96),Z5070,(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨Z2692,Z5958,Z2692,Z2692⟩⟩,⟨⟨Z333,Z3763,(R Z7114 u46 46),Z333⟩,⟨Z1105,(R Z4733 u78 78),Z1105,Z1105⟩,⟨(R u117 Z1905 117),Z5264,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2822 53),Z6234,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u107 (R u91 Z535 91) 107),(R Z3993 u78 78),(R Z7328 u46 46),(R u107 (R u91 Z535 91) 107)⟩,⟨Z1224,(R Z4847 u78 78),Z1224,Z1224⟩,⟨Z2059,Z5528,Z2059,Z2059⟩,⟨(R u121 Z2973 121),Z6510,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z711,Z4210,Z7526,Z711⟩,⟨(R u96 (R u91 Z1425 91) 96),(R Z4942 u106 106),(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨(R (R (R Z2397 u78 78) u106 106) u112 112),(R Z5739 u114 114),(R (R (R Z2397 u78 78) u106 106) u112 112),(R (R (R Z2397 u78 78) u106 106) u112 112)⟩,⟨Z3323,Z6779,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3385,Z6829,(R u1 Z18 1)⟩,⟨(R Z753 u111 111),(R Z4291 u114 114),(R Z7643 u95 95),(R Z753 u111 111)⟩,⟨(R Z1497 u95 95),Z4994,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z5774 u106 106) u114 114),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u65 Z202 65),Z3595,Z6995,(R u65 Z202 65)⟩,⟨(R u4 Z986 4),Z4630,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1760 u106 106),(R Z5142 u114 114),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u53 Z2736 53),Z6042,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z378 68),Z3826,Z7152,(R u68 Z378 68)⟩,⟨Z1131,(R Z4763 u78 78),Z1131,Z1131⟩,⟨Z1961,Z5303,Z1961,Z1961⟩,⟨Z2891,Z6308,Z2891,Z2891⟩⟩,⟨⟨(R u68 Z589 68),Z4058,Z7423,(R u68 Z589 68)⟩,⟨Z1290,(R Z4880 u78 78),Z1290,Z1290⟩,⟨(R u121 Z2126 121),(R Z5572 u114 114),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3092,Z6602,Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3454,(R Z6879 u46 46),(R u4 (R u1 Z36 1) 4)⟩,⟨Z811,(R Z4398 u114 114),Z7695,Z811⟩,⟨(R u96 Z1527 96),(R Z5016 u106 106),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2623,(R Z5824 u114 114),Z2623,Z2623⟩⟩,⟨⟨Z254,Z3644,Z7058,Z254⟩,⟨(R u53 Z1027 53),(R Z4692 u114 114),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1818,Z5184,Z1818,Z1818⟩,⟨Z2753,Z6112,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z430 65),Z3866,(R Z7193 u95 95),(R u65 Z430 65)⟩,⟨Z1174,(R Z4785 u78 78),Z1174,Z1174⟩,⟨(R u47 Z1982 47),Z5362,(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R u57 Z2921 57),(R Z6366 u95 95),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z644,Z4114,Z7451,Z644⟩,⟨Z1328,(R Z4902 u78 78),Z1328,Z1328⟩,⟨(R (R (R u107 Z2238 107) u111 111) u123 123),Z5662,(R (R (R u107 Z2238 107) u111 111) u123 123),(R (R (R u107 Z2238 107) u111 111) u123 123)⟩,⟨(R (R Z3179 u46 46) u64 64),Z6716,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3501,Z6907,(R u4 Z143 4)⟩,⟨Z885,Z4506,(R Z7782 u95 95),Z885⟩,⟨(R (R Z1576 u27 27) u32 32),Z5047,(R (R Z1576 u27 27) u32 32),(R (R Z1576 u27 27) u32 32)⟩,⟨Z2670,(R Z5860 u114 114),Z2670,Z2670⟩⟩,⟨⟨Z310,Z3729,Z7085,Z310⟩,⟨Z1082,Z4717,Z1082,Z1082⟩,⟨(R u68 Z1859 68),Z5230,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2789 117),Z6178,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z3899,(R Z7253 u46 46),(R (R Z491 u78 78) u106 106)⟩,⟨(R Z1207 u32 32),(R Z4821 u78 78),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2026,(R Z5404 u114 114),Z2026,Z2026⟩,⟨(R (R u121 Z2945 121) u123 123),Z6454,(R (R u121 Z2945 121) u123 123),(R (R u121 Z2945 121) u123 123)⟩⟩,⟨⟨Z666,Z4173,(R Z7484 u46 46),Z666⟩,⟨(R (R u91 Z1391 91) u123 123),Z4926,(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨(R u47 Z2308 47),(R Z5709 u106 106),(R u47 Z2308 47),(R u47 Z2308 47)⟩,⟨(R (R (R Z3263 u95 95) u111 111) u123 123),Z6742,(R (R (R Z3263 u95 95) u111 111) u123 123),(R (R (R Z3263 u95 95) u111 111) u123 123)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3550,Z6940,(R u68 Z165 68)⟩,⟨(R u91 Z945 91),Z4552,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨Z1680,(R Z5082 u114 114),Z1680,Z1680⟩,⟨Z2700,Z5974,Z2700,Z2700⟩⟩,⟨⟨(R u4 Z340 4),Z3778,Z7123,(R u4 Z340 4)⟩,⟨Z1113,(R Z4739 u78 78),Z1113,Z1113⟩,⟨(R u117 Z1913 117),(R Z5269 u106 106),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2836 117),Z6246,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4002 u78 78),Z7356,(R u4 Z551 4)⟩,⟨Z1235,(R (R Z4853 u78 78) u114 114),Z1235,Z1235⟩,⟨Z2072,Z5537,Z2072,Z2072⟩,⟨(R u57 Z3000 57),Z6526,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u47 Z715 47),Z4234,(R Z7537 u95 95),(R u47 Z715 47)⟩,⟨(R u96 Z1433 96),Z4948,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u48 (R u47 Z2403 47) 48),Z5743,(R u48 (R u47 Z2403 47) 48),(R u48 (R u47 Z2403 47) 48)⟩,⟨Z3333,Z6787,Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3413,Z6842,(R u65 Z23 65)⟩,⟨(R (R Z757 u95 95) u111 111),Z4305,Z7650,(R (R Z757 u95 95) u111 111)⟩,⟨Z1505,Z4999,Z1505,Z1505⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z5778 u106 106) u114 114),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u65 Z212 65),Z3602,Z7010,(R u65 Z212 65)⟩,⟨(R u68 Z999 68),Z4646,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z1787 u43 43),(R Z5149 u106 106),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u117 Z2740 117),Z6058,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u1 Z389 1),Z3830,Z7165,(R u1 Z389 1)⟩,⟨Z1137,(R Z4768 u78 78),Z1137,Z1137⟩,⟨Z1966,Z5308,Z1966,Z1966⟩,⟨(R u128 Z2899 128),Z6318,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨Z599,Z4078,Z7429,Z599⟩,⟨Z1300,(R (R Z4890 u78 78) u114 114),Z1300,Z1300⟩,⟨Z2145,Z5577,Z2145,Z2145⟩,⟨(R u128 Z3097 128),Z6622,(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3469,Z6888,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u65 Z840 65),Z4406,(R Z7728 u46 46),(R u65 Z840 65)⟩,⟨Z1533,(R Z5020 u106 106),Z1533,Z1533⟩,⟨Z2637,Z5830,Z2637,Z2637⟩⟩,⟨⟨(R Z275 u78 78),Z3651,Z7066,(R Z275 u78 78)⟩,⟨(R u53 Z1043 53),Z4698,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u4 Z1828 4),Z5190,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2757 53),Z6130,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z446,Z3875,Z7200,Z446⟩,⟨(R Z1179 u95 95),(R Z4791 u78 78),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨(R u47 Z1988 47),Z5370,(R u47 Z1988 47),(R u47 Z1988 47)⟩,⟨(R u57 Z2928 57),Z6378,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z648 u78 78),Z4120,(R Z7456 u95 95),(R Z648 u78 78)⟩,⟨Z1335,Z4907,Z1335,Z1335⟩,⟨Z2242,(R Z5669 u106 106),Z2242,Z2242⟩,⟨(R Z3183 u46 46),(R Z6722 u95 95),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3527,(R Z6913 u46 46),(R u4 Z151 4)⟩,⟨Z895,Z4512,Z7803,Z895⟩,⟨(R u128 (R u96 Z1645 96) 128),Z5051,(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨Z2674,Z5865,Z2674,Z2674⟩⟩,⟨⟨Z321,Z3739,(R Z7091 u46 46),Z321⟩,⟨Z1093,Z4722,Z1093,Z1093⟩,⟨(R u68 Z1864 68),Z5234,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2808 53),Z6196,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R (R Z517 u27 27) u43 43),(R Z3974 u78 78),(R Z7288 u46 46),(R (R Z517 u27 27) u43 43)⟩,⟨Z1212,(R Z4825 u78 78),Z1212,Z1212⟩,⟨Z2030,Z5409,Z2030,Z2030⟩,⟨(R u57 Z2949 57),Z6471,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z677 u46 46),Z4182,Z7506,(R Z677 u46 46)⟩,⟨Z1410,Z4932,Z1410,Z1410⟩,⟨Z2330,(R Z5714 u106 106),Z2330,Z2330⟩,⟨(R u128 Z3301 128),Z6754,(R u128 Z3301 128),(R u128 Z3301 128)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3566,Z6953,(R u68 Z169 68)⟩,⟨(R u91 Z954 91),(R Z4569 u106 106),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u65 Z1700 65),Z5103,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2714 u114 114),Z5990,(R Z2714 u114 114),(R Z2714 u114 114)⟩⟩,⟨⟨(R u4 Z347 4),Z3784,Z7131,(R u4 Z347 4)⟩,⟨Z1118,(R (R Z4745 u78 78) u114 114),Z1118,Z1118⟩,⟨Z1925,(R Z5274 u106 106),Z1925,Z1925⟩,⟨(R u117 Z2846 117),(R Z6260 u95 95),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4026 u78 78) u114 114),(R (R Z7366 u46 46) u95 95),(R u4 Z560 4)⟩,⟨(R u57 Z1254 57),(R Z4857 u78 78),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2080 u112 112),Z5541,(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨Z3060,Z6550,Z3060,Z3060⟩⟩,⟨⟨Z719,Z4245,Z7552,Z719⟩,⟨Z1448,Z4967,Z1448,Z1448⟩,⟨(R u48 (R u47 Z2410 47) 48),Z5747,(R u48 (R u47 Z2410 47) 48),(R u48 (R u47 Z2410 47) 48)⟩,⟨Z3352,Z6794,Z3352,Z3352⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38976 ok38976)
