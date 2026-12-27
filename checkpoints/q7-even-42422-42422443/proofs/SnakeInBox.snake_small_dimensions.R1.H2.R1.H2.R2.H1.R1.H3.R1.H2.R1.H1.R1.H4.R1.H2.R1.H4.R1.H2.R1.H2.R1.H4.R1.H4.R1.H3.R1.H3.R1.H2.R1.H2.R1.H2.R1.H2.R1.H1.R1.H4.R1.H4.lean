import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s32619 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3285391) (lf 155653) (lf 155653)) (node (lf 127005875298467) (lf 963869282344288308) (lf 127005875298467) (lf 127005875298467)) (node (lf 5973286981) (lf 1022420480512458788) (lf 5973286981) (lf 5973286981)) (node (lf 16175194287) (lf 1153018271965249562) (lf 16175194287) (lf 16175194287))) (node (node (lf 1646761) (lf 98964972994612) (lf 1646761) (lf 1646761)) (node (lf 8781505959783715651750) (lf 1144016568389828666) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 117661905731730) (lf 1022439174492110918) (lf 117661905731730) (lf 117661905731730)) (node (lf 8389566517) (lf 7969822192339821985828) (lf 8389566517) (lf 8389566517))) (node (node (lf 1220629) (lf 139646433132551) (lf 1220629) (lf 1220629)) (node (lf 9002857884217955877012) (lf 1035953265466703956) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 17114587351) (lf 6493929531958414721038) (lf 17114587351) (lf 17114587351)) (node (lf 3416479) (lf 1153043562746331192) (lf 3416479) (lf 3416479))) (node (node (lf 12684894357) (lf 837765193840148526) (lf 12684894357) (lf 12684894357)) (node (lf 8389107771) (lf 1022418280012775438) (lf 8389107771) (lf 8389107771)) (node (lf 7047258185) (lf 6789140490831622602772) (lf 7047258185) (lf 7047258185)) (lf 3350935))) (node (node (node (lf 1335431) (lf 3449251) (lf 1335431) (lf 1335431)) (node (lf 7046832169) (lf 837769591349788726) (lf 7046832169) (lf 7046832169)) (node (lf 1663051) (lf 1130506872374657072) (lf 1663051) (lf 1663051)) (node (lf 141303419347177) (lf 7231862355198526914592) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1155085) (lf 100064484622390) (lf 1155085) (lf 1155085)) (node (lf 131953275027624) (lf 1080966172667232314) (lf 131953275027624) (lf 131953275027624)) (node (lf 48934106488855) (lf 6051198665889813790732) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986667575) (lf 6936768496512700645414) (lf 7986667575) (lf 7986667575))) (node (node (lf 100615582834835) (lf 131948912263175) (lf 100615582834835) (lf 100615582834835)) (node (lf 105015642841239) (lf 1026938371106963542) (lf 105015642841239) (lf 105015642841239)) (node (lf 1712289) (lf 6936696425724523053070) (lf 1712289) (lf 1712289)) (node (lf 3227925) (lf 1153043564356943952) (lf 3227925) (lf 3227925))) (node (node (lf 1812127759) (lf 1035923578652622894) (lf 1812127759) (lf 1812127759)) (node (lf 4094107697) (lf 1022424877485293588) (lf 4094107697) (lf 4094107697)) (node (lf 893027) (lf 5903651740395191353366) (lf 893027) (lf 893027)) (lf 3293511))) (node (node (node (lf 1613957) (lf 3441023) (lf 1613957) (lf 1613957)) (node (lf 3959808043) (lf 100061598613558) (lf 3959808043) (lf 3959808043)) (node (lf 16040730823) (lf 1022424879901212728) (lf 16040730823) (lf 16040730823)) (node (lf 958547) (lf 855785095008026656) (lf 958547) (lf 958547))) (node (node (lf 2214731789) (lf 5637767173) (lf 2214731789) (lf 2214731789)) (node (lf 12550856883) (lf 139646433132620) (lf 12550856883) (lf 12550856883)) (node (lf 118211661586583) (lf 7969732107153134878732) (lf 118211661586583) (lf 118211661586583)) (node (lf 1024123) (lf 7674692308155511570480) (lf 1024123) (lf 1024123))) (node (node (lf 5972959257) (lf 1144039658134208519) (lf 5972959257) (lf 5972959257)) (node (lf 466997) (lf 139646433460314) (lf 466997) (lf 466997)) (node (lf 107598678076773038304280612) (lf 855785093800067086) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3227943)) (node (node (lf 11208532131) (lf 1035923580129165358) (lf 11208532131) (lf 11208532131)) (node (lf 14161633475) (lf 792718203456716826) (lf 14161633475) (lf 14161633475)) (node (lf 1941675) (lf 6936723451720333836310) (lf 1941675) (lf 1941675)) (lf 3408215))) (node (node (node (lf 598057) (lf 95665833492485) (lf 598057) (lf 598057)) (node (lf 26941189316623) (lf 8855464076158700388406) (lf 26941189316623) (lf 26941189316623)) (node (lf 12396716465226405969936) (lf 140752723607612) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 2023651) (lf 8560226086891635212320) (lf 2023651) (lf 2023651))) (node (node (lf 7674638256168252850316) (lf 139646433067015) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 101716973740197) (lf 126452159529036) (lf 101716973740197) (lf 101716973740197)) (node (lf 12691760790363645214744) (lf 1153024868095590412) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 14093884496544902529118) (lf 1153043562209460272) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 6107127819) (lf 139646903238780) (lf 6107127819) (lf 6107127819)) (node (lf 94905178115550791936065562) (lf 1022413881831981068) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 108203214755541699262988326) (lf 1153043559927758862) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3309875)) (node (node (lf 1026913085091496068) (lf 7896044232040197341236) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 12027736542807803314182) (lf 1022418281220735008) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7315693645) (lf 8191291199919214952470) (lf 7315693645) (lf 7315693645)) (lf 3514795)))) (node (node (node (node (lf 548871) (lf 3457393) (lf 548871) (lf 548871)) (node (lf 8486322021408760414342) (lf 1080962874132348980) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7047159881) (lf 140752723410980) (lf 7047159881) (lf 7047159881)) (node (lf 2089199) (lf 1153022670011826202) (lf 2089199) (lf 2089199))) (node (node (lf 5033271307) (lf 1144013269854748679) (lf 5033271307) (lf 5033271307)) (node (lf 1450033) (lf 1035930175722389562) (lf 1450033) (lf 1450033)) (node (lf 48933972254741) (lf 1022439175163199568) (lf 48933972254741) (lf 48933972254741)) (node (lf 16443547829) (lf 7674692301558441803812) (lf 16443547829) (lf 16443547829))) (node (node (lf 10182981044251920580612) (lf 117656804606038) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 31339772698647) (lf 1080990361923141716) (lf 31339772698647) (lf 31339772698647)) (node (lf 1827025) (lf 8191029986742780477454) (lf 1827025) (lf 1827025)) (node (lf 3383707) (lf 140750240579644) (lf 3383707) (lf 3383707))) (node (node (lf 1548449) (lf 8855274920576303972398) (lf 1548449) (lf 1548449)) (node (lf 8389107765) (lf 1022425976594284558) (lf 8389107765) (lf 8389107765)) (node (lf 132506789404901) (lf 6936768486617095995412) (lf 132506789404901) (lf 132506789404901)) (lf 3473729))) (node (node (node (lf 1335443) (lf 3187075) (lf 1335443) (lf 1335443)) (node (lf 12416524455) (lf 8486340043499488362550) (lf 12416524455) (lf 12416524455)) (node (lf 1663171) (lf 1022431476434206768) (lf 1663171) (lf 1663171)) (node (lf 132507057660081) (lf 6789149504627947126816) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 79174300680324) (lf 1144014369970962486) (lf 79174300680324) (lf 79174300680324)) (node (lf 1466419) (lf 9371972912422530613306) (lf 1466419) (lf 1466419)) (node (lf 103367511405016791359471638) (lf 6936651388628737638412) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16577781975) (lf 8560136018197622521894) (lf 16577781975) (lf 16577781975))) (node (node (lf 963853893275631750) (lf 8322236423) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 135802505322647) (lf 9371981935014948159574) (lf 135802505322647) (lf 135802505322647)) (node (lf 17248755873) (lf 8191075022739054264334) (lf 17248755873) (lf 17248755873)) (lf 3162391)) (node (node (lf 1288081172622131214) (lf 963865983809404974) (lf 1288081172622131214) (lf 1288081172622131214)) (node (lf 1441184869865881632) (lf 140752723279892) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 909411) (lf 855768601662275606) (lf 909411) (lf 909411)) (lf 3490125))) (node (node (node (lf 581639) (lf 8926494727) (lf 581639) (lf 581639)) (node (lf 12550758563) (lf 1144014369366638646) (lf 12550758563) (lf 12550758563)) (node (lf 14966907023) (lf 999900278990553144) (lf 14966907023) (lf 14966907023)) (node (lf 974899) (lf 8560118000500578123808) (lf 974899) (lf 974899))) (node (node (lf 5436088337) (lf 117656804573260) (lf 5436088337) (lf 5436088337)) (node (lf 12550824083) (lf 1080981565829988428) (lf 12550824083) (lf 12550824083)) (node (lf 9076798002144061571270) (lf 6936768482219049484300) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2089211) (lf 1153024870511509552) (lf 2089211) (lf 2089211))) (node (node (lf 12416393367) (lf 126452763689062) (lf 12416393367) (lf 12416393367)) (node (lf 101717107974313) (lf 9372026978707803340900) (lf 101717107974313) (lf 101717107974313)) (node (lf 134705812644005) (lf 7969840194643703595022) (lf 134705812644005) (lf 134705812644005)) (lf 3375405)) (node (node (lf 8338730055520019054755) (lf 1144009971320455214) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 55530505183301) (lf 1022420479841370138) (lf 55530505183301) (lf 55530505183301)) (node (lf 1859787) (lf 855780696290361366) (lf 1859787) (lf 1859787)) (lf 3227993))) (node (node (node (lf 1253511) (lf 1144009971924451374) (lf 1253511) (lf 1253511)) (node (lf 11142328842871013425166) (lf 1035927978175676470) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 16174948553) (lf 124809469476958) (lf 16174948553) (lf 16174948553)) (node (lf 2056403) (lf 1153040262600785952) (lf 2056403) (lf 2056403))) (node (node (lf 5570207763) (lf 117656804573268) (lf 5570207763) (lf 5570207763)) (node (lf 134702859493557) (lf 139646433460300) (lf 134702859493557) (lf 134702859493557)) (node (lf 12765696389844703002698) (lf 8191327223218675843084) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 141304358756543) (lf 8191201146618365050936) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 102264984453258) (lf 810743596075876398) (lf 102264984453258) (lf 102264984453258)) (node (lf 105015911211163) (lf 1022424876948422668) (lf 105015911211163) (lf 105015911211163)) (node (lf 135805324288167) (lf 7969669061156398088212) (lf 135805324288167) (lf 135805324288167)) (lf 3473717)) (node (node (lf 1368103) (lf 9371783757939645825076) (lf 1368103) (lf 1368103)) (node (lf 15503794375) (lf 138001461280800) (lf 15503794375) (lf 15503794375)) (node (lf 893005) (lf 1153043560464629782) (lf 893005) (lf 893005)) (lf 3457381)))) (node (node (node (node (lf 548899) (lf 3391859) (lf 548899) (lf 548899)) (node (lf 2751782949) (lf 8855464075059188760628) (lf 2751782949) (lf 2751782949)) (node (lf 15638012103) (lf 124807321796646) (lf 15638012103) (lf 15638012103)) (node (lf 62129856913489) (lf 999903581216423962) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 11476770955) (lf 100064484294710) (lf 11476770955) (lf 11476770955)) (node (lf 401449) (lf 963872580879171642) (lf 401449) (lf 401449)) (node (lf 12544308434414017740820) (lf 1044959922616074328) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 974951) (lf 936853187104210980) (lf 974951) (lf 974951))) (node (node (lf 12147957909) (lf 1080981567373705302) (lf 12147957909) (lf 12147957909)) (node (lf 105015777091763) (lf 1144046255204073556) (lf 105015777091763) (lf 105015777091763)) (node (lf 17248805081) (lf 6789095451536813932558) (lf 17248805081) (lf 17248805081)) (node (lf 3260681) (lf 1153040264479834172) (lf 3260681) (lf 3260681))) (node (node (lf 1548429) (lf 963865983540887598) (lf 1548429) (lf 1548429)) (node (lf 140200551866551) (lf 140752723230734) (lf 140200551866551) (lf 140200551866551)) (node (lf 132506789388457) (lf 7969822183543728963604) (lf 132506789388457) (lf 132506789388457)) (lf 3195205))) (node (node (node (lf 1089541) (lf 3416479) (lf 1089541) (lf 1089541)) (node (lf 15637749925) (lf 100061195894838) (lf 15637749925) (lf 15637749925)) (node (lf 59928820162573) (lf 1044959919931719728) (lf 59928820162573) (lf 59928820162573)) (node (lf 141303419117745) (lf 6936768493214165762080) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 11745239183) (lf 963872583764852794) (lf 11745239183) (lf 11745239183)) (node (lf 3691405347) (lf 9372026955618059157562) (lf 3691405347) (lf 3691405347)) (node (lf 119311441748119) (lf 855771899526119436) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986815033) (lf 6936804530807277813808) (lf 7986815033) (lf 7986815033))) (node (node (lf 1677910037) (lf 139646433181703) (lf 1677910037) (lf 1677910037)) (node (lf 9076653869361651925142) (lf 1035953265466703962) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 843875) (lf 1153011674090078222) (lf 843875) (lf 843875)) (lf 3490079)) (node (node (lf 270353) (lf 963865986091106350) (lf 270353) (lf 270353)) (node (lf 175925618933792) (lf 1022424877619511318) (lf 175925618933792) (lf 175925618933792)) (node (lf 811083) (lf 1153006177068728342) (lf 811083) (lf 811083)) (lf 3260753))) (node (node (node (lf 1630343) (lf 95666437718062) (lf 1630343) (lf 1630343)) (node (lf 3288637453) (lf 963870384137617462) (lf 3288637453) (lf 3288637453)) (node (lf 1071971074081079438) (lf 140749837393976) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 679987) (lf 1153024869437767712) (lf 679987) (lf 679987))) (node (node (lf 11879456911) (lf 125351037075463) (lf 11879456911) (lf 11879456911)) (node (lf 33538930286613) (lf 131948912263244) (lf 33538930286613) (lf 33538930286613)) (node (lf 9076798002144061472918) (lf 1153018271025725452) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1711436586065756220) (lf 140750240481328) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 12416458905) (lf 1144040757645852679) (lf 12416458905) (lf 12416458905)) (node (lf 101717040857240) (lf 1144040757646032998) (lf 101717040857240) (lf 101717040857240)) (node (lf 9003074085041039229092) (lf 999903580411117582) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3522861)) (node (node (lf 3557105701) (lf 7896026217641687826484) (lf 3557105701) (lf 3557105701)) (node (lf 97926681115941660810297348) (lf 1022435873004388378) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1663147) (lf 855785094336938006) (lf 1663147) (lf 1663147)) (lf 3359067))) (node (node (node (lf 1253509) (lf 837768495663366196) (lf 1253509) (lf 1253509)) (node (lf 97318524477583) (lf 1144014369366966326) (lf 97318524477583) (lf 97318524477583)) (node (lf 16174948497) (lf 17181925566) (lf 16174948497) (lf 16174948497)) (node (lf 9224480056518695862450) (lf 6789194542823244169252) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12013707411) (lf 125351037140999) (lf 12013707411) (lf 12013707411)) (node (lf 103915996881045) (lf 1080981565829988436) (lf 103915996881045) (lf 103915996881045)) (node (lf 104576584825607806998102042) (lf 5903624714399380570126) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 9445881521099734106302) (lf 7969876246530466807864) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1319067) (lf 810743598760230958) (lf 1319067) (lf 1319067)) (node (lf 9224218816401005428890) (lf 1022439170599796748) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9076870068535266394278) (lf 6051252713483388846100) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3473719)) (node (node (lf 56628540203047) (lf 1144013269854945332) (lf 56628540203047) (lf 56628540203047)) (node (lf 15503909063) (lf 1022439171941974048) (lf 15503909063) (lf 15503909063)) (node (lf 8523751535) (lf 855771900465643546) (lf 8523751535) (lf 8523751535)) (lf 3408231)))) (node (node (node (node (lf 1335429) (lf 3252619) (lf 1335429) (lf 1335429)) (node (lf 3288670245) (lf 9371981916323250487348) (lf 3288670245) (lf 3288670245)) (node (lf 14564335817) (lf 1044959919260631078) (lf 14564335817) (lf 14564335817)) (node (lf 13577312605488510795824) (lf 1153040262198132762) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 13624270987) (lf 100061598367751) (lf 13624270987) (lf 13624270987)) (node (lf 7583703057) (lf 963872583160873018) (lf 7583703057) (lf 7583703057)) (node (lf 48934106587207) (lf 140753059471464) (lf 48934106587207) (lf 48934106587207)) (node (lf 8523800663) (lf 1153029267752779812) (lf 8523800663) (lf 8523800663))) (node (node (lf 3691175955) (lf 125353386082394) (lf 3691175955) (lf 3691175955)) (node (lf 135802505339063) (lf 1080981565830021206) (lf 135802505339063) (lf 135802505339063)) (node (lf 1777873) (lf 8559982882616152113166) (lf 1777873) (lf 1777873)) (node (lf 3244301) (lf 140752388079710) (lf 3244301) (lf 3244301))) (node (node (lf 6375612443) (lf 1144009971320061998) (lf 6375612443) (lf 6375612443)) (node (lf 1144019321196298414) (lf 1022407285298987028) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 1049465172316979368) (lf 7969840197942238478356) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3162439))) (node (node (node (lf 565253) (lf 3539325) (lf 565253) (lf 565253)) (node (lf 1400875) (lf 1080963973643862070) (lf 1400875) (lf 1400875)) (node (lf 14027415751) (lf 1022420481854636088) (lf 14027415751) (lf 14027415751)) (node (lf 9445818464107209818288) (lf 7674638256163890004000) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1140973581) (lf 102263507877946) (lf 1140973581) (lf 1140973581)) (node (lf 12282405043) (lf 125351037141068) (lf 12282405043) (lf 12282405043)) (node (lf 135804250415303) (lf 6789140486433576091660) (lf 135804250415303) (lf 135804250415303)) (node (lf 1693418338862825560) (lf 1153022671488221232) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 2214797333) (lf 1080989263955099748) (lf 2214797333) (lf 2214797333)) (node (lf 1515577) (lf 126452159529050) (lf 1515577) (lf 1515577)) (node (lf 1859747) (lf 7674638246268285353998) (lf 1859747) (lf 1859747)) (lf 3260709)) (node (node (lf 2617548835) (lf 1080959575597465646) (lf 2617548835) (lf 2617548835)) (node (lf 13624713411) (lf 1044959918186889238) (lf 13624713411) (lf 13624713411)) (node (lf 1958125) (lf 855771900197208086) (lf 1958125) (lf 1958125)) (lf 3424597))) (node (node (node (lf 335889) (lf 1026916381478387758) (lf 335889) (lf 335889)) (node (lf 11068532865974057385996) (lf 1080963973643976758) (lf 11068532865974057385996) (lf 11068532865974057385996)) (node (lf 1712209) (lf 1022431477239513148) (lf 1712209) (lf 1712209)) (node (lf 2007267) (lf 1153029267484344352) (lf 2007267) (lf 2007267))) (node (node (lf 14026940557) (lf 8322121735) (lf 14026940557) (lf 14026940557)) (node (lf 93091568025198314593337380) (lf 1080989262411497548) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5973401673) (lf 1153022669072302092) (lf 5973401673) (lf 5973401673)) (node (lf 14093884496544902529118) (lf 8191291214212866113584) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1269787) (lf 131949717749767) (lf 1269787) (lf 1269787)) (node (lf 1531963) (lf 1022401787203895308) (lf 1531963) (lf 1531963)) (node (lf 1892455) (lf 8191291195521168441358) (lf 1892455) (lf 1892455)) (lf 3457327)) (node (node (lf 88255274414891845003001860) (lf 819754096549871668) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 125357748953220) (lf 140754333941786) (lf 125357748953220) (lf 125357748953220)) (node (lf 8389533805) (lf 8191201127926667378710) (lf 8389533805) (lf 8389533805)) (lf 3490139))) (node (node (node (lf 1384593) (lf 1026919680013271092) (lf 1384593) (lf 1384593)) (node (lf 96218744414351) (lf 1026922976333365306) (lf 96218744414351) (lf 96218744414351)) (node (lf 6107619411) (lf 1022439174357893188) (lf 6107619411) (lf 6107619411)) (node (lf 958549) (lf 8560081973902582349860) (lf 958549) (lf 958549))) (node (node (lf 14161207443) (lf 8926494804) (lf 14161207443) (lf 14161207443)) (node (lf 6936804533563976614036) (lf 126450683035732) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8523604059) (lf 8191020979543525720078) (lf 8523604059) (lf 8523604059)) (node (lf 17249067249) (lf 8191291218610912624696) (lf 17249067249) (lf 17249067249))) (node (node (lf 12684845197) (lf 819750795330633774) (lf 12684845197) (lf 12684845197)) (node (lf 499771) (lf 1022399588314824718) (lf 499771) (lf 499771)) (node (lf 7584161895) (lf 7674566191972782178324) (lf 7584161895) (lf 7584161895)) (lf 3440955)) (node (node (lf 88859811120685952419553286) (lf 1035926877187506228) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5436416071) (lf 140754333990944) (lf 5436416071) (lf 5436416071)) (node (lf 8523735087) (lf 6936768489915630878746) (lf 8523735087) (lf 8523735087)) (lf 3359083))))) (node (node (node (node (node (lf 548869) (lf 3375473) (lf 548869) (lf 548869)) (node (lf 127005875364007) (lf 8855401024664405458996) (lf 127005875364007) (lf 127005875364007)) (node (lf 7047028805) (lf 1022424878559035428) (lf 7047028805) (lf 7047028805)) (node (lf 17114718439) (lf 6936804518712649908250) (lf 17114718439) (lf 17114718439))) (node (node (lf 7379454317793767374980) (lf 98964368424967) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 8781442908838841073806) (lf 963872580610719802) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 48933972369477) (lf 1044959921408114758) (lf 48933972369477) (lf 48933972369477)) (node (lf 7852564565) (lf 1153022670682914852) (lf 7852564565) (lf 7852564565))) (node (node (lf 46732801122323) (lf 139647037456468) (lf 46732801122323) (lf 46732801122323)) (node (lf 9002857885867424645268) (lf 1080989262411497556) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 2089183) (lf 6789077437138304417806) (lf 2089183) (lf 2089183)) (node (lf 3482023) (lf 1153049060304551992) (lf 3482023) (lf 3482023))) (node (node (lf 1319061) (lf 7896044228741662457902) (lf 1319061) (lf 1319061)) (node (lf 499765) (lf 1022420479036063758) (lf 499765) (lf 499765)) (node (lf 7047258153) (lf 7674584206371291693076) (lf 7047258153) (lf 7047258153)) (lf 3375425))) (node (node (node (lf 1204363) (lf 3473785) (lf 1204363) (lf 1204363)) (node (lf 7046897705) (lf 837769591886659638) (lf 7046897705) (lf 7046897705)) (node (lf 6107537483) (lf 124807321878576) (lf 6107537483) (lf 6107537483)) (node (lf 132507057856689) (lf 7674584212968361459744) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 5167521805) (lf 1144014369366392837) (lf 5167521805) (lf 5167521805)) (node (lf 131953275027600) (lf 102262903619642) (lf 131953275027600) (lf 131953275027600)) (node (lf 52232641372183) (lf 6789068428839538032652) (lf 52232641372183) (lf 52232641372183)) (node (lf 17114783975) (lf 8191147093527231856678) (lf 17114783975) (lf 17114783975))) (node (node (lf 118209782161559) (lf 131950455947354) (lf 118209782161559) (lf 118209782161559)) (node (lf 100617327796375) (lf 9371972927815693402198) (lf 100617327796375) (lf 100617327796375)) (node (lf 2105505) (lf 855771899660337166) (lf 2105505) (lf 2105505)) (node (lf 3277077) (lf 1153043564893814872) (lf 3277077) (lf 3277077))) (node (node (lf 6375563287) (lf 1080959575597416494) (lf 6375563287) (lf 6375563287)) (node (lf 4094107681) (lf 1022435872601735188) (lf 4094107681) (lf 4094107681)) (node (lf 1007725) (lf 6493947550754970746902) (lf 1007725) (lf 1007725)) (lf 3342663))) (node (node (node (lf 122887) (lf 3473791) (lf 122887) (lf 122887)) (node (lf 11745452195) (lf 1026920777310175286) (lf 11745452195) (lf 11745452195)) (node (lf 14027382927) (lf 1022431476971077688) (lf 14027382927) (lf 14027382927)) (node (lf 958515) (lf 7674674284960909033504) (lf 958515) (lf 958515))) (node (node (lf 3288473613) (lf 8926167116) (lf 3288473613) (lf 3288473613)) (node (lf 12282388643) (lf 117653784674380) (lf 12282388643) (lf 12282388643)) (node (lf 122609976533143) (lf 8191093036038052151308) (lf 122609976533143) (lf 122609976533143)) (node (lf 1040507) (lf 7969840213335401267248) (lf 1040507) (lf 1040507))) (node (node (lf 5973155865) (lf 1144039658738401380) (lf 5973155865) (lf 5973155865)) (node (lf 3825639465) (lf 1035953266943115364) (lf 3825639465) (lf 3825639465)) (node (lf 107598678076771388835266596) (lf 8191183109130111352846) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3260711)) (node (node (lf 11476967587) (lf 9371981913024715604014) (lf 11476967587) (lf 11476967587)) (node (lf 8338874188302428700867) (lf 1022413882771505178) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1958115) (lf 7305658333195195957270) (lf 1958115) (lf 1958115)) (lf 3424599))) (node (node (node (lf 79791760605869320014184452) (lf 95666438111278) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11142049619144025096206) (lf 1026920778920919094) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 1513271052884049936) (lf 140754334220348) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 2023635) (lf 1153035864554209312) (lf 2023635) (lf 2023635))) (node (node (lf 1204243) (lf 139647037456460) (lf 1204243) (lf 1204243)) (node (lf 101716973740181) (lf 1144040757645852748) (lf 101716973740181) (lf 101716973740181)) (node (lf 14564384969) (lf 936853185493598220) (lf 14564384969) (lf 14564384969)) (node (lf 141304358953183) (lf 1153049059767681072) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 6107389979) (lf 139646433460231) (lf 6107389979) (lf 6107389979)) (node (lf 11585104749883086422042) (lf 828739303894351884) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 108203214782563297027211302) (lf 1153049057485979662) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3375413)) (node (node (lf 8412526037914533249156) (lf 837768492777685044) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 98531217821732469624815622) (lf 1022420480244023328) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 893029) (lf 1153035863883120662) (lf 893029) (lf 893029)) (lf 3375461)))) (node (node (node (node (lf 155659) (lf 3482023) (lf 155659) (lf 155659)) (node (lf 8486322024707362447494) (lf 98964368736308) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 13490512069) (lf 1022413883576811558) (lf 13490512069) (lf 13490512069)) (node (lf 17114718383) (lf 855787293628661786) (lf 17114718383) (lf 17114718383))) (node (node (lf 1812062219) (lf 1144013270459334708) (lf 1812062219) (lf 1812062219)) (node (lf 401455) (lf 1080966172667183162) (lf 401455) (lf 401455)) (node (lf 12544308436063486623812) (lf 1044959922079203408) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 16443539636) (lf 7969840206738331500580) (lf 16443539636) (lf 16443539636))) (node (node (lf 83418980840614172431630340) (lf 1026938371710943318) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11437512781245968695334) (lf 126452159529044) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 2105567) (lf 1153003977508569102) (lf 2105567) (lf 2105567)) (node (lf 3178761) (lf 1153029269363392572) (lf 3178761) (lf 3178761))) (node (node (lf 12684796045) (lf 837765196524503086) (lf 12684796045) (lf 12684796045)) (node (lf 12685107381) (lf 1022431474152505358) (lf 12685107381) (lf 12685107381)) (node (lf 132506789404873) (lf 1153018271562596372) (lf 132506789404873) (lf 132506789404873)) (lf 3522881))) (node (node (node (lf 1597587) (lf 3219847) (lf 1597587) (lf 1597587)) (node (lf 15637749927) (lf 8855274924974350483510) (lf 15637749927) (lf 15637749927)) (node (lf 1663115) (lf 1022435874480783408) (lf 1663115) (lf 1663115)) (node (lf 141303419314385) (lf 8191102054232423186464) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1171471) (lf 102263507484730) (lf 1171471) (lf 1171471)) (node (lf 3691421747) (lf 1035930177198932026) (lf 3691421747) (lf 3691421747)) (node (lf 103367511432038389123694614) (lf 6051252709085342334988) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16577781943) (lf 1153024869840420902) (lf 16577781943) (lf 16577781943))) (node (node (lf 7896026202252887867526) (lf 9060712538) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 135801968320663) (lf 1080981566635507798) (lf 135801968320663) (lf 135801968320663)) (node (lf 17248690337) (lf 8560009904213916385294) (lf 17248690337) (lf 17248690337)) (lf 3211543)) (node (node (lf 1288081172219478030) (lf 8412679163596036030510) (lf 1288081172219478030) (lf 1288081172219478030)) (node (lf 175925887434800) (lf 1022405086409916438) (lf 175925887434800) (lf 175925887434800)) (node (lf 1007727) (lf 7674539171474529533974) (lf 1007727) (lf 1007727)) (lf 3178833))) (node (node (node (lf 1171591) (lf 810743599364210734) (lf 1171591) (lf 1171591)) (node (lf 12550758539) (lf 963870381855916086) (lf 12550758539) (lf 12550758539)) (node (lf 16040845455) (lf 1044959920468590648) (lf 16040845455) (lf 16040845455)) (node (lf 1007667) (lf 1153022670414479392) (lf 1007667) (lf 1007667))) (node (node (lf 5436219409) (lf 6040420357) (lf 5436219409) (lf 5436219409)) (node (lf 1482805) (lf 117656066375756) (lf 1482805) (lf 1482805)) (node (lf 8191327264458147414166) (lf 855780695619272716) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2056379) (lf 936853187909517360) (lf 2056379) (lf 2056379))) (node (node (lf 14563877015) (lf 126452159528967) (lf 14563877015) (lf 14563877015)) (node (lf 101717107974297) (lf 1144039658134405220) (lf 101717107974297) (lf 101717107974297)) (node (lf 128108474179749) (lf 8191201123528620867598) (lf 128108474179749) (lf 128108474179749)) (lf 3391789)) (node (node (lf 1351717) (lf 6863008549512073887796) (lf 1351717) (lf 1351717)) (node (lf 55531042054213) (lf 124807321698330) (lf 55531042054213) (lf 55531042054213)) (node (lf 1859755) (lf 8191147084731138834454) (lf 1859755) (lf 1859755)) (lf 3277145))) (node (node (node (lf 1384583) (lf 819754091852234757) (lf 1384583) (lf 1384583)) (node (lf 105015240155307) (lf 9371981917422762115126) (lf 105015240155307) (lf 105015240155307)) (node (lf 1974481) (lf 138003609010270) (lf 1974481) (lf 1974481)) (node (lf 1859795) (lf 8560289137286418513952) (lf 1859795) (lf 1859795))) (node (node (lf 3422773267) (lf 8926216276) (lf 3422773267) (lf 3422773267)) (node (lf 101716973625493) (lf 117653784674388) (lf 101716973625493) (lf 101716973625493)) (node (lf 12765696389844703002650) (lf 1153040261258608652) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 140204310388927) (lf 1153024871048380472) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 10805797013) (lf 7896017207143898185774) (lf 10805797013) (lf 10805797013)) (node (lf 9224227824150620029098) (lf 1022425976460066828) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 128108608413863) (lf 8191029990041315360788) (lf 128108608413863) (lf 128108608413863)) (lf 3522869)) (node (node (lf 30239724216359) (lf 98961684267060) (lf 30239724216359) (lf 30239724216359)) (node (lf 127008023060679) (lf 1022424878290599968) (lf 127008023060679) (lf 127008023060679)) (node (lf 16175177957) (lf 6493974574551758274586) (lf 16175177957) (lf 16175177957)) (lf 3506533)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424627) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3288670247) (lf 9371972909123995729972) (lf 3288670247) (lf 3288670247)) (node (lf 14027399365) (lf 1022424878693253158) (lf 14027399365) (lf 14027399365)) (node (lf 62129454063665) (lf 140750240301082) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 13624254603) (lf 963870384741597238) (lf 13624254603) (lf 13624254603)) (node (lf 7583703081) (lf 8412679170193105797178) (lf 7583703081) (lf 7583703081)) (node (lf 12544308436063486509076) (lf 140752723837016) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 974935) (lf 140750240383012) (lf 974935) (lf 974935))) (node (node (lf 810731505810817156) (lf 117656670666838) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 101717107957911) (lf 139646433460308) (lf 101717107957911) (lf 101717107957911)) (node (lf 14967054497) (lf 855768601125404686) (lf 14967054497) (lf 14967054497)) (node (lf 3293449) (lf 1153043563014766652) (lf 3293449) (lf 3293449))) (node (node (lf 846764701211852940) (lf 95663552036910) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 140200551866543) (lf 140754333843470) (lf 140200551866543) (lf 140200551866543)) (node (lf 1080992019110461640) (lf 8191183112428646236180) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3227973))) (node (node (node (lf 106501) (lf 3441021) (lf 106501) (lf 106501)) (node (lf 12416589993) (lf 963870381587398710) (lf 12416589993) (lf 12416589993)) (node (lf 12249124497688531386436) (lf 140752723509296) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 9445818464107210014928) (lf 855780696961450016) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 11745222795) (lf 102263507599418) (lf 11745222795) (lf 11745222795)) (node (lf 3959840803) (lf 1144016568390221882) (lf 3959840803) (lf 3959840803)) (node (lf 122610110881991) (lf 7674566187574735667212) (lf 122610110881991) (lf 122610110881991)) (node (lf 7986683961) (lf 855785096081768496) (lf 7986683961) (lf 7986683961))) (node (node (lf 2214797335) (lf 139647037456474) (lf 2214797335) (lf 2214797335)) (node (lf 9076626847213796245654) (lf 125352647884890) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1876195) (lf 1153012773601722382) (lf 1876195) (lf 1876195)) (lf 3178789)) (node (node (lf 1319065) (lf 9371909855430677545006) (lf 1319065) (lf 1319065)) (node (lf 1597507) (lf 1022425977131155478) (lf 1597507) (lf 1597507)) (node (lf 811051) (lf 6493974572352735019030) (lf 811051) (lf 811051)) (lf 3342673))) (node (node (node (lf 204807) (lf 95666437783598) (lf 204807) (lf 204807)) (node (lf 4094042125) (lf 9371909859828724056118) (lf 4094042125) (lf 4094042125)) (node (lf 1071978771065159822) (lf 124807321976892) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 111830139851395718072385586) (lf 999903581619077152) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14026940559) (lf 126450682920965) (lf 14026940559) (lf 14026940559)) (node (lf 31339638464533) (lf 8322236492) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076798001593970114710) (lf 6936804511016068513804) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1711436586065690684) (lf 1153029268558086192) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 14563942553) (lf 1144040758250029158) (lf 14563942553) (lf 14563942553)) (node (lf 833265998702641304) (lf 1144046255204171888) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 8707908163813707907236) (lf 140750240202766) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3359023)) (node (node (lf 6778331173) (lf 819754094268170292) (lf 6778331173) (lf 6778331173)) (node (lf 109964384813188) (lf 1022439171539320858) (lf 109964384813188) (lf 109964384813188)) (node (lf 9224444023323630321834) (lf 8191183113528157863958) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3391835))) (node (node (node (lf 1384581) (lf 98964972666932) (lf 1384581) (lf 1384581)) (node (lf 105015240155279) (lf 102260219150394) (lf 105015240155279) (lf 105015240155279)) (node (lf 1728595) (lf 1022425980218163268) (lf 1728595) (lf 1728595)) (node (lf 2007157) (lf 6936768495413189017636) (lf 2007157) (lf 2007157))) (node (node (lf 14161191059) (lf 126452763508820) (lf 14161191059) (lf 14161191059)) (node (lf 134702859460773) (lf 117656066375764) (lf 134702859460773) (lf 134702859460773)) (node (lf 1826911) (lf 6789068429939049660430) (lf 1826911) (lf 1826911)) (node (lf 9445881521099733975230) (lf 8191237175415384080440) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10403094669) (lf 9371756733043346669614) (lf 10403094669) (lf 10403094669)) (node (lf 9224227823600260169882) (lf 1044959917515800588) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9076870067985174806694) (lf 6493974571253223391252) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3522871)) (node (node (lf 88858040197222780681601030) (lf 963869282075836468) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8486466154191170060422) (lf 1130525562998865952) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7584210991) (lf 8191075029336124031002) (lf 7584210991) (lf 7584210991)) (lf 3424615)))) (node (node (node (node (lf 1597573) (lf 3375481) (lf 1597573) (lf 1597573)) (node (lf 3825541157) (lf 1080962874937835572) (lf 3825541157) (lf 3825541157)) (node (lf 15638077641) (lf 140752723427366) (lf 15638077641) (lf 15638077641)) (node (lf 141303419363561) (lf 8560289133987883630618) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 11476885643) (lf 1026920779524898870) (lf 11476885643) (lf 11476885643)) (node (lf 132503030849705) (lf 9371909862027747311674) (lf 132503030849705) (lf 132503030849705)) (node (lf 48934106587159) (lf 5903597691702104670220) (lf 48934106587159) (lf 48934106587159)) (node (lf 8523800631) (lf 7969930278730879074340) (lf 8523800631) (lf 8523800631))) (node (node (lf 5838659603) (lf 126450683035653) (lf 5838659603) (lf 5838659603)) (node (lf 101717107859607) (lf 117656066408534) (lf 101717107859607) (lf 101717107859607)) (node (lf 2105561) (lf 1153006176531857422) (lf 2105561) (lf 2105561)) (node (lf 3260685) (lf 1153043563551637572) (lf 3260685) (lf 3260685))) (node (node (lf 2214780943) (lf 963865983540953134) (lf 2214780943) (lf 2214780943)) (node (lf 139650796044470) (lf 1022413882368851988) (lf 139650796044470) (lf 139650796044470)) (node (lf 1080992019110232232) (lf 1153024868632461332) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3211591))) (node (node (node (lf 1155205) (lf 3359103) (lf 1155205) (lf 1155205)) (node (lf 385067) (lf 100063880249398) (lf 385067) (lf 385067)) (node (lf 14966989003) (lf 104465953480760) (lf 14966989003) (lf 14966989003)) (node (lf 9445818464106941382832) (lf 7969786161343779700768) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 2214731791) (lf 1144016568860000314) (lf 2214731791) (lf 2214731791)) (node (lf 12550840499) (lf 126450682986572) (lf 12550840499) (lf 12550840499)) (node (lf 119311441649815) (lf 6936714439023520940044) (lf 119311441649815) (lf 119311441649815)) (node (lf 1693418338862825528) (lf 855787295105056816) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 3825410069) (lf 125353252061284) (lf 3825410069) (lf 3825410069)) (node (lf 3825655861) (lf 1144040757645852762) (lf 3825655861) (lf 3825655861)) (node (lf 1876069) (lf 8191147080333092323342) (lf 1876069) (lf 1876069)) (lf 3309861)) (node (node (lf 3422855203) (lf 95665833852974) (lf 3422855203) (lf 3422855203)) (node (lf 14161584323) (lf 140752723296278) (lf 14161584323) (lf 14161584323)) (node (lf 1941731) (lf 7969714098252183502870) (lf 1941731) (lf 1941731)) (lf 3473749))) (node (node (node (lf 598033) (lf 1035923580733145134) (lf 598033) (lf 598033)) (node (lf 11068532865973654683660) (lf 100063880364086) (lf 11068532865973654683660) (lf 11068532865973654683660)) (node (lf 62127843418185) (lf 1022435875286089788) (lf 62127843418185) (lf 62127843418185)) (node (lf 2007251) (lf 8191246169420499304480) (lf 2007251) (lf 2007251))) (node (node (lf 11879587985) (lf 9060712524) (lf 11879587985) (lf 11879587985)) (node (lf 93091568025198314593337364) (lf 125352647884876) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5973401625) (lf 855787292689137676) (lf 5973401625) (lf 5973401625)) (node (lf 1720444884832141422) (lf 1153035865627951152) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 3959644179) (lf 1144046255673950320) (lf 3959644179) (lf 3959644179)) (node (lf 11585104750433446281258) (lf 1022405085738827788) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 57731273252903) (lf 8191327224318187470862) (lf 57731273252903) (lf 57731273252903)) (lf 3522863)) (node (node (lf 125906229436579) (lf 9371765743541136310324) (lf 125906229436579) (lf 125906229436579)) (node (lf 1630279) (lf 1022407286104293408) (lf 1630279) (lf 1630279)) (node (lf 7584194637) (lf 1153024868766679062) (lf 7584194637) (lf 7584194637)) (lf 3539291))) (node (node (node (lf 1646737) (lf 1035926879268028468) (lf 1646737) (lf 1646737)) (node (lf 105015105904783) (lf 1035930175722324026) (lf 105015105904783) (lf 105015105904783)) (node (lf 6107586579) (lf 1044959921273897028) (lf 6107586579) (lf 6107586579)) (node (lf 958517) (lf 1153018272636338212) (lf 958517) (lf 958517))) (node (node (lf 12013756563) (lf 9060712532) (lf 12013756563) (lf 12013756563)) (node (lf 9002857885867424759972) (lf 131948912263252) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8523604055) (lf 1153002877996924942) (lf 8523604055) (lf 8523604055)) (node (lf 17249059056) (lf 1153035866164822072) (lf 17249059056) (lf 17249059056))) (node (node (lf 1269901) (lf 819750795733286958) (lf 1269901) (lf 1269901)) (node (lf 8389107771) (lf 1022407284896333838) (lf 8389107771) (lf 8389107771)) (node (lf 7047274569) (lf 7969714097152671875092) (lf 7047274569) (lf 7047274569)) (lf 3473723)) (node (node (lf 127005875314855) (lf 1080962874132299828) (lf 127005875314855) (lf 127005875314855)) (node (lf 5973286983) (lf 1022408385884373028) (lf 5973286983) (lf 5973286983)) (node (lf 16175194343) (lf 855780696558796826) (lf 16175194343) (lf 16175194343)) (lf 3391851))))) (node (node (node (node (node (lf 90119) (lf 3408241) (lf 90119) (lf 90119)) (node (lf 6715398561535624495238) (lf 963869284625989684) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 5973352521) (lf 1022439172210409508) (lf 5973352521) (lf 5973352521)) (node (lf 1958119) (lf 855785094605373466) (lf 1958119) (lf 1958119))) (node (node (lf 1006739467) (lf 1144013269854748677) (lf 1006739467) (lf 1006739467)) (node (lf 8781505959783715651726) (lf 102260621869114) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 48933972369429) (lf 140752723689542) (lf 48933972369429) (lf 48933972369429)) (node (lf 7852564533) (lf 855787294299750436) (lf 7852564533) (lf 7852564533))) (node (node (lf 46732801155093) (lf 117656670388310) (lf 46732801155093) (lf 46732801155093)) (node (lf 1499191) (lf 125352647884884) (lf 1499191) (lf 1499191)) (node (lf 17114587351) (lf 6936651389728249266190) (lf 17114587351) (lf 17114587351)) (node (lf 3514795) (lf 936853188714823740) (lf 3514795) (lf 3514795))) (node (node (lf 12684894349) (lf 837765194242801710) (lf 12684894349) (lf 12684894349)) (node (lf 8389107765) (lf 124807321600014) (lf 8389107765) (lf 8389107765)) (node (lf 7584161833) (lf 8191093040436098662420) (lf 7584161833) (lf 7584161833)) (lf 3408193))) (node (node (node (lf 1335435) (lf 3506553) (lf 1335435) (lf 1335435)) (node (lf 11342766245) (lf 7896044233139708969014) (lf 11342766245) (lf 11342766245)) (node (lf 6107521091) (lf 1022424879364341808) (lf 6107521091) (lf 6107521091)) (node (lf 141303419347153) (lf 8191093047033168429088) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 9887797105876965343236) (lf 1144014369836744758) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1080961229026295952) (lf 1144016568389943354) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 103367511432038939215151174) (lf 6936642381429482881036) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17114783959) (lf 1153018272770555942) (lf 17114783959) (lf 17114783959))) (node (node (lf 118209782145171) (lf 8322236421) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015642742935) (lf 8855473100950141190230) (lf 105015642742935) (lf 105015642742935)) (node (lf 17248755921) (lf 7674566188674247294990) (lf 17248755921) (lf 17248755921)) (node (lf 3293461) (lf 1153049062854688862) (lf 3293461) (lf 3293461))) (node (node (lf 6375563279) (lf 95665833803822) (lf 6375563279) (lf 6375563279)) (node (lf 4094042145) (lf 1022439171136667668) (lf 4094042145) (lf 4094042145)) (node (lf 893003) (lf 6789095455934860443670) (lf 893003) (lf 893003)) (lf 3375437))) (node (node (node (lf 188423) (lf 3506559) (lf 188423) (lf 188423)) (node (lf 12550791339) (lf 1080963973643927606) (lf 12550791339) (lf 12550791339)) (node (lf 14966988943) (lf 972878681226281016) (lf 14966988943) (lf 14966988943)) (node (lf 974947) (lf 7969822190140798730272) (lf 974947) (lf 974947))) (node (node (lf 5435957261) (lf 5637767175) (lf 5435957261) (lf 5435957261)) (node (lf 12282388627) (lf 1026938369496236108) (lf 12282388627) (lf 12282388627)) (node (lf 135804653068439) (lf 1153011673955860492) (lf 135804653068439) (lf 135804653068439)) (node (lf 1007707) (lf 8191201142220318539824) (lf 1007707) (lf 1007707))) (node (node (lf 10268893333) (lf 1080990363466727526) (lf 10268893333) (lf 10268893333)) (node (lf 466985) (lf 9371981942711529554020) (lf 466985) (lf 466985)) (node (lf 130307766132933) (lf 1153022669206519822) (lf 130307766132933) (lf 130307766132933)) (lf 3309863)) (node (node (lf 11476983971) (lf 1080959576402952238) (lf 11476983971) (lf 11476983971)) (node (lf 1613893) (lf 828747000475746330) (lf 1613893) (lf 1613893)) (node (lf 1958091) (lf 6789194535126662774806) (lf 1958091) (lf 1958091)) (lf 3490135))) (node (node (node (lf 1106053) (lf 95665833492487) (lf 1106053) (lf 1106053)) (node (lf 11142328842871013457958) (lf 9371972910223507357750) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 12396716465226405969936) (lf 124807724646468) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 2023603) (lf 8191327234213792120864) (lf 2023603) (lf 2023603))) (node (node (lf 1543675923) (lf 117653516222469) (lf 1543675923) (lf 1543675923)) (node (lf 103916265447589) (lf 131949717749836) (lf 103916265447589) (lf 103916265447589)) (node (lf 14564384921) (lf 140750240186380) (lf 14564384921) (lf 14564384921)) (node (lf 141304358953151) (lf 855787295641927736) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 12550627475) (lf 139647037456508) (lf 12550627475) (lf 12550627475)) (node (lf 105016045559963) (lf 1022418279878557708) (lf 105016045559963) (lf 105016045559963)) (node (lf 131407277777063) (lf 5903633724897170210836) (lf 131407277777063) (lf 131407277777063)) (lf 3391797)) (node (node (lf 1026919682161262724) (lf 8486340042399976734772) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12027736550504451858438) (lf 1130506871300915232) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 8389501005) (lf 1153040261929697302) (lf 8389501005) (lf 8389501005)) (lf 3391845)))) (node (node (node (node (lf 548875) (lf 3539313) (lf 548875) (lf 548875)) (node (lf 8486322024707295297670) (lf 1144013269855060020) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14027399367) (lf 1022418281623388198) (lf 14027399367) (lf 14027399367)) (node (lf 1958063) (lf 8191201130125690634266) (lf 1958063) (lf 1958063))) (node (node (lf 9597722763) (lf 837769595174993974) (lf 9597722763) (lf 9597722763)) (node (lf 7583703087) (lf 102262903570490) (lf 7583703087) (lf 7583703087)) (node (lf 12544308436063486623764) (lf 140752723771472) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2023543) (lf 8191201135623248773156) (lf 2023543) (lf 2023543))) (node (node (lf 10182981059645284720644) (lf 1026938369496236039) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 11437512781245968695318) (lf 1144040757645852756) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 1826977) (lf 5903651735997144842254) (lf 1826977) (lf 1826977)) (node (lf 3211529) (lf 1153030368875036732) (lf 3211529) (lf 3211529))) (node (node (lf 1220749) (lf 9371783754641110941742) (lf 1220749) (lf 1220749)) (node (lf 12685099188) (lf 1022435872199081998) (lf 12685099188) (lf 12685099188)) (node (lf 132506789404841) (lf 7231952420594004721684) (lf 132506789404841) (lf 132506789404841)) (lf 3547567))) (node (node (node (lf 1597603) (lf 3375485) (lf 1597603) (lf 1597603)) (node (lf 11879653541) (lf 837769594571014198) (lf 11879653541) (lf 11879653541)) (node (lf 44535388921869) (lf 999895880944042032) (lf 44535388921869) (lf 44535388921869)) (node (lf 141303419314353) (lf 8560036935707285307424) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 3154255887) (lf 102260219002885) (lf 3154255887) (lf 3154255887)) (node (lf 3959857203) (lf 9371981919621785370682) (lf 3959857203) (lf 3959857203)) (node (lf 122610110882003) (lf 6493974566855176880140) (lf 122610110882003) (lf 122610110882003)) (node (lf 16577650871) (lf 1153043561538371622) (lf 16577650871) (lf 16577650871))) (node (node (lf 963870386017198214) (lf 139646433181701) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 7010591510958326464662) (lf 9372026971011221946454) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1153043564894748832) (lf 1153009475066789902) (lf 1153043564894748832) (lf 1153043564894748832)) (lf 3277079)) (node (node (lf 1318945) (lf 8486466139891008454702) (lf 1318945) (lf 1318945)) (node (lf 175925887434784) (lf 1022413882503069718) (lf 175925887434784) (lf 175925887434784)) (node (lf 909387) (lf 8191048005539336503318) (lf 909387) (lf 909387)) (lf 3211601))) (node (node (node (lf 1237127) (lf 819750798618968110) (lf 1237127) (lf 1237127)) (node (lf 2885984269) (lf 8412679167994082541622) (lf 2885984269) (lf 2885984269)) (node (lf 1071978771065159878) (lf 140749837197368) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 811091) (lf 855787294031314976) (lf 811091) (lf 811091))) (node (node (lf 9731956877) (lf 6040420359) (lf 9731956877) (lf 9731956877)) (node (lf 29140480991253) (lf 1144031961552699468) (lf 29140480991253) (lf 29140480991253)) (node (lf 9076798002144061571222) (lf 7674638245168773726220) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1711436586065756268) (lf 972881984928546864) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 12416393365) (lf 1144040757645852677) (lf 12416393365) (lf 12416393365)) (node (lf 833265998702641304) (lf 1080990362728530022) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 130307497435301) (lf 8560136005003482988558) (lf 130307497435301) (lf 130307497435301)) (lf 3440941)) (node (node (lf 3557072931) (lf 819754093328646196) (lf 3557072931) (lf 3557072931)) (node (lf 55531042086981) (lf 138001461231642) (lf 55531042086981) (lf 55531042086981)) (node (lf 2056395) (lf 1153018271696814102) (lf 2056395) (lf 2056395)) (lf 3293529))) (node (node (node (lf 1646727) (lf 819754097153851444) (lf 1646727) (lf 1646727)) (node (lf 97318524510351) (lf 1080963974449463350) (lf 97318524510351) (lf 97318524510351)) (node (lf 1712273) (lf 127558584090728) (lf 1712273) (lf 1712273)) (node (lf 1859763) (lf 1153043561135718432) (lf 1859763) (lf 1859763))) (node (node (lf 10134659219) (lf 9060434004) (lf 10134659219) (lf 10134659219)) (node (lf 134702591025317) (lf 1026938369496236116) (lf 134702591025317) (lf 134702591025317)) (node (lf 12765696389844702937114) (lf 1153043559793541132) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 140204310257855) (lf 999903583229689912) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 10805797005) (lf 810743596478529582) (lf 10805797005) (lf 10805797005)) (node (lf 9224227824150620029082) (lf 1022431474018287628) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 135805189808295) (lf 1153003977911222292) (lf 135805189808295) (lf 135805189808295)) (lf 3408183)) (node (node (lf 56628003282983) (lf 963869282075770932) (lf 56628003282983) (lf 56628003282983)) (node (lf 14430036163) (lf 1022431475360464928) (lf 14430036163) (lf 14430036163)) (node (lf 1957999) (lf 6789122479731647971354) (lf 1957999) (lf 1957999)) (lf 3539301)))) (node (node (node (node (lf 1138821) (lf 3506547) (lf 1138821) (lf 1138821)) (node (lf 3825541159) (lf 8855473082258443518004) (lf 3825541159) (lf 3825541159)) (node (lf 14564270277) (lf 1022425978204897318) (lf 14564270277) (lf 14564270277)) (node (lf 13577312605488510992464) (lf 8191291202118238208026) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10403045515) (lf 100061598367749) (lf 10403045515) (lf 10403045515)) (node (lf 401425) (lf 8486466146488078221370) (lf 401425) (lf 401425)) (node (lf 1761367) (lf 1044959923018727518) (lf 1761367) (lf 1761367)) (node (lf 974903) (lf 8191237164420267802660) (lf 974903) (lf 974903))) (node (node (lf 1237015) (lf 1144031961552699399) (lf 1237015) (lf 1237015)) (node (lf 105015777091751) (lf 1026938369496268886) (lf 105015777091751) (lf 105015777091751)) (node (lf 14966988961) (lf 7969687072256372719630) (lf 14966988961) (lf 14966988961)) (node (lf 3326217) (lf 1153049060572987452) (lf 3326217) (lf 3326217))) (node (node (lf 2214813719) (lf 1080959575597350958) (lf 2214813719) (lf 2214813719)) (node (lf 140200551833775) (lf 1022401787740766228) (lf 140200551833775) (lf 140200551833775)) (node (lf 1080992019110461608) (lf 1153022669609173012) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3260741))) (node (node (node (lf 172037) (lf 3473789) (lf 172037) (lf 172037)) (node (lf 15637815465) (lf 100061598548022) (lf 15637815465) (lf 15637815465)) (node (lf 12249124497688531386380) (lf 140754334122032) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 9445818464107210014896) (lf 7231916398394055458848) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 783705509597364358) (lf 1026922978548154426) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 3959840787) (lf 117653516222540) (lf 3959840787) (lf 3959840787)) (node (lf 135804653084887) (lf 8191075021639542636556) (lf 135804653084887) (lf 135804653084887)) (node (lf 7852466233) (lf 7231952435987167510576) (lf 7852466233) (lf 7852466233))) (node (node (lf 3825410071) (lf 1035953267547095140) (lf 3825410071) (lf 3825410071)) (node (lf 9076653869361651826838) (lf 1144039658134208602) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1892579) (lf 6789194530728616263694) (lf 1892579) (lf 1892579)) (lf 3195173)) (node (node (lf 1319057) (lf 1026916379263713326) (lf 1319057) (lf 1319057)) (node (lf 4765294659) (lf 1022435872735952918) (lf 4765294659) (lf 4765294659)) (node (lf 614443) (lf 6789122477532624715798) (lf 614443) (lf 614443)) (lf 3375445))) (node (node (node (lf 335879) (lf 963865986695086126) (lf 335879) (lf 335879)) (node (lf 4093943821) (lf 1026920777310224438) (lf 4093943821) (lf 4093943821)) (node (lf 1071978771065127054) (lf 1022424880169648188) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 2023669) (lf 140750240350240) (lf 2023669) (lf 2023669))) (node (node (lf 10805715085) (lf 8322121733) (lf 10805715085) (lf 10805715085)) (node (lf 33538661720085) (lf 139646433181772) (lf 33538661720085) (lf 33538661720085)) (node (lf 1777753) (lf 7231952416195958210572) (lf 1777753) (lf 1777753)) (node (lf 14020088513050675347516) (lf 1153030368069730352) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 14564139161) (lf 131949717749765) (lf 14564139161) (lf 14564139161)) (node (lf 101717040758936) (lf 1022395190134030348) (lf 101717040758936) (lf 101717040758936)) (node (lf 9003056068993060733092) (lf 1153029266276384782) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3408175)) (node (node (lf 55528894308389) (lf 8486322028001467220020) (lf 55528894308389) (lf 55528894308389)) (node (lf 1026930679425286276) (lf 1044959918455324698) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1941613) (lf 1153022669743390742) (lf 1941613) (lf 1941613)) (lf 3440987))) (node (node (node (lf 1646725) (lf 98961684070407) (lf 1646725) (lf 1646725)) (node (lf 131404458762415) (lf 963872580610654266) (lf 131404458762415) (lf 131404458762415)) (node (lf 5839167571) (lf 1022431477776384068) (lf 5839167571) (lf 5839167571)) (node (lf 1024117) (lf 855780697229885476) (lf 1024117) (lf 1024117))) (node (node (lf 10403111059) (lf 131950321729620) (lf 10403111059) (lf 10403111059)) (node (lf 134702859460757) (lf 1144031961552699476) (lf 134702859460757) (lf 134702859460757)) (node (lf 69825364451415) (lf 6936642382528994508814) (lf 69825364451415) (lf 69825364451415)) (node (lf 9445881521099197104318) (lf 1153029269094957112) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 12684845205) (lf 6863008546213539004462) (lf 12684845205) (lf 12684845205)) (node (lf 1548349) (lf 140752723214348) (lf 1548349) (lf 1548349)) (node (lf 1908841) (lf 6789122476433113088020) (lf 1908841) (lf 1908841)) (lf 3359035)) (node (node (lf 88859811084653856798556166) (lf 98962086985780) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1646665) (lf 1044959918857977888) (lf 1646665) (lf 1646665)) (node (lf 8523735143) (lf 1153009475872096282) (lf 8523735143) (lf 8523735143)) (lf 3457383)))) (node (node (node (node (lf 1138823) (lf 3408249) (lf 1138823) (lf 1138823)) (node (lf 7046766629) (lf 9372026952319524274228) (lf 7046766629) (lf 7046766629)) (node (lf 15638143177) (lf 1022418282294476848) (lf 15638143177) (lf 15638143177)) (node (lf 141303419363505) (lf 1153043560733065242) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 13624369291) (lf 1035927978779656246) (lf 13624369291) (lf 13624369291)) (node (lf 132503030849681) (lf 1026922976333479994) (lf 132503030849681) (lf 132503030849681)) (node (lf 52232775721031) (lf 7674485122781442850828) (lf 52232775721031) (lf 52232775721031)) (node (lf 7986798679) (lf 8191291207615796346916) (lf 7986798679) (lf 7986798679))) (node (node (lf 5838921751) (lf 126452763508826) (lf 5838921751) (lf 5838921751)) (node (lf 135802102669479) (lf 1144031961552732246) (lf 135802102669479) (lf 135802102669479)) (node (lf 1777825) (lf 6493974567954688507918) (lf 1777825) (lf 1777825)) (node (lf 3178773) (lf 1153043563685855302) (lf 3178773) (lf 3178773))) (node (node (lf 6375612439) (lf 95663552102446) (lf 6375612439) (lf 6375612439)) (node (lf 139650796044462) (lf 1022418280415428628) (lf 139650796044462) (lf 139650796044462)) (node (lf 1080992018976014504) (lf 999903580813770772) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3227975))) (node (node (node (lf 1220741) (lf 3383707) (lf 1220741) (lf 1220741)) (node (lf 352291) (lf 1144014369366573110) (lf 352291) (lf 352291)) (node (lf 14027415695) (lf 124807321944120) (lf 14027415695) (lf 14027415695)) (node (lf 9445818463007429755056) (lf 8191147090228696973344) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 3288473615) (lf 1144016568389681159) (lf 3288473615) (lf 3288473615)) (node (lf 12148170915) (lf 131948912214092) (lf 12148170915) (lf 12148170915)) (node (lf 135804250415255) (lf 855774098549407756) (lf 135804250415255) (lf 135804250415255)) (node (lf 1693418338862694456) (lf 7231970450385677025328) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 5972893717) (lf 1144039658134208517) (lf 5972893717) (lf 5972893717)) (node (lf 3825655861) (lf 131949717749850) (lf 3825655861) (lf 3825655861)) (node (lf 57731139018789) (lf 1153018271159943182) (lf 57731139018789) (lf 57731139018789)) (lf 3162407)) (node (node (lf 2886000675) (lf 1144009971320176686) (lf 2886000675) (lf 2886000675)) (node (lf 13624729795) (lf 1022405086678351898) (lf 13624729795) (lf 13624729795)) (node (lf 2056429) (lf 8191075027137100775446) (lf 2056429) (lf 2056429)) (lf 3490133))) (node (node (node (lf 335897) (lf 1080959577006932014) (lf 335897) (lf 335897)) (node (lf 1433647) (lf 1144014369366687798) (lf 1433647) (lf 1433647)) (node (lf 62127843418129) (lf 1130525564877914172) (lf 62127843418129) (lf 62127843418129)) (node (lf 2007219) (lf 7969930276531855818784) (lf 2007219) (lf 2007219))) (node (node (lf 14027071633) (lf 139646433067013) (lf 14027071633) (lf 14027071633)) (node (lf 93091568025196665124454420) (lf 1144039658134208588) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 5973385289) (lf 7231970430594467725324) (lf 5973385289) (lf 5973385289)) (node (lf 1720444884832141406) (lf 8191327243009885143088) (lf 1720444884832141406) (lf 1720444884832141406))) (node (node (lf 6107127827) (lf 1144046255808168048) (lf 6107127827) (lf 6107127827)) (node (lf 11585104750433446281242) (lf 1022407284762116108) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 108203214782563847118798918) (lf 1153040261392826382) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3195187)) (node (node (lf 125906229469349) (lf 837768491838160948) (lf 125906229469349) (lf 125906229469349)) (node (lf 56630687883331) (lf 792721501991600160) (lf 56630687883331) (lf 56630687883331)) (node (lf 925805) (lf 999903580947988502) (lf 925805) (lf 925805)) (lf 3277151))) (node (node (node (lf 1384601) (lf 1080962875541815348) (lf 1384601) (lf 1384601)) (node (lf 105015105872015) (lf 1080966172667117626) (lf 105015105872015) (lf 105015105872015)) (node (lf 14430134467) (lf 140752723673156) (lf 14430134467) (lf 14430134467)) (node (lf 8389566565) (lf 7231952429390097743908) (lf 8389566565) (lf 8389566565))) (node (node (lf 14161240211) (lf 139646433132549) (lf 14161240211) (lf 14161240211)) (node (lf 9002857885867424759956) (lf 8322236500) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1576329145188302934) (lf 5682272792713718054926) (lf 1576329145188302934) (lf 1576329145188302934)) (node (lf 3162371) (lf 8191327247407931654200) (lf 3162371) (lf 3162371))) (node (node (lf 1548443) (lf 8855256906177794457646) (lf 1548443) (lf 1548443)) (node (lf 4094124085) (lf 1022408384407977998) (lf 4094124085) (lf 4094124085)) (node (lf 7047274537) (lf 8191075026037589147668) (lf 7047274537) (lf 7047274537)) (lf 3506491)) (node (node (lf 100617059360931) (lf 98964368687156) (lf 100617059360931) (lf 100617059360931)) (node (lf 7047028807) (lf 1022413883442593828) (lf 7047028807) (lf 7047028807)) (node (lf 17114734831) (lf 7674638252865355120666) (lf 17114734831) (lf 17114734831)) (lf 3457387))))) (node (node (node (node (node (lf 155655) (lf 3441009) (lf 155655) (lf 155655)) (node (lf 8486285992611741450374) (lf 1035926877187555380) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7047094345) (lf 1044959919126413348) (lf 7047094345) (lf 7047094345)) (node (lf 16040911023) (lf 8191183115727181119514) (lf 16040911023) (lf 16040911023))) (node (node (lf 1812045835) (lf 1144013270325116980) (lf 1812045835) (lf 1812045835)) (node (lf 8781505959233624260750) (lf 1026922976333430842) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 46734814781461) (lf 1022435876628267088) (lf 46734814781461) (lf 46734814781461)) (node (lf 7852433461) (lf 7231970443788607258660) (lf 7852433461) (lf 7852433461))) (node (node (lf 10182836929063844724740) (lf 117653784674311) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 31339772796967) (lf 1144039658134208596) (lf 31339772796967) (lf 31339772796967)) (node (lf 1827033) (lf 855766402102116366) (lf 1827033) (lf 1827033)) (node (lf 3547567) (lf 999903583498125372) (lf 3547567) (lf 3547567))) (node (node (lf 1319053) (lf 8486340039101441851438) (lf 1319053) (lf 1319053)) (node (lf 1024061) (lf 1022424877082640398) (lf 1024061) (lf 1024061)) (node (lf 108807456308923179341512744) (lf 6789194534027151147028) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3440961))) (node (node (node (lf 1597579) (lf 3539321) (lf 1597579) (lf 1597579)) (node (lf 11879653543) (lf 837769592289312822) (lf 11879653543) (lf 11879653543)) (node (lf 6107521035) (lf 1022425978875985968) (lf 6107521035) (lf 6107521035)) (node (lf 141303419347121) (lf 1153011675298037792) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 9731940491) (lf 1144014369366392839) (lf 9731940491) (lf 9731940491)) (node (lf 131953274978448) (lf 1026922977944174650) (lf 131953274978448) (lf 131953274978448)) (node (lf 103367511432038939215151126) (lf 8191020978444014092300) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17114783927) (lf 1153022670817132582) (lf 17114783927) (lf 17114783927))) (node (node (lf 819738705199775878) (lf 8926494810) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 135802505322663) (lf 1035945570361720918) (lf 135802505322663) (lf 135802505322663)) (node (lf 14564335777) (lf 7969714093854136991758) (lf 14564335777) (lf 14564335777)) (lf 3326229)) (node (node (lf 6375530511) (lf 1144009971320127534) (lf 6375530511) (lf 6375530511)) (node (lf 3825606689) (lf 1044959918052671508) (lf 3825606689) (lf 3825606689)) (node (lf 892971) (lf 6936669408524805292054) (lf 892971) (lf 892971)) (lf 3457357))) (node (node (node (lf 319495) (lf 3539327) (lf 319495) (lf 319495)) (node (lf 11745452171) (lf 100063880314934) (lf 11745452171) (lf 11745452171)) (node (lf 14966939791) (lf 1022435875017654328) (lf 14966939791) (lf 14966939791)) (node (lf 974931) (lf 8191183119025716002848) (lf 974931) (lf 974931))) (node (node (lf 3288604689) (lf 9060384844) (lf 3288604689) (lf 3288604689)) (node (lf 12550824099) (lf 1035945568885194828) (lf 12550824099) (lf 12550824099)) (node (lf 135804116066455) (lf 6789194529629104635916) (lf 135804116066455) (lf 135804116066455)) (node (lf 1007675) (lf 8560136023695180660784) (lf 1007675) (lf 1007675))) (node (node (lf 10805780631) (lf 126452159528965) (lf 10805780631) (lf 10805780631)) (node (lf 466969) (lf 1080989263216902244) (lf 466969) (lf 466969)) (node (lf 134705812644037) (lf 855787292823355406) (lf 134705812644037) (lf 134705812644037)) (lf 3326247)) (node (node (lf 12013854883) (lf 9372026949020989390894) (lf 12013854883) (lf 12013854883)) (node (lf 46734412128323) (lf 1022418280818081818) (lf 46734412128323) (lf 46734412128323)) (node (lf 1958059) (lf 6936768487716607623190) (lf 1958059) (lf 1958059)) (lf 3539287))) (node (node (node (lf 1187975) (lf 1144009971790233646) (lf 1187975) (lf 1187975)) (node (lf 11142328842871013457934) (lf 8855473083357955145782) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 1712329) (lf 124808529952848) (lf 1712329) (lf 1712329)) (node (lf 2056419) (lf 8560262115688654241824) (lf 2056419) (lf 2056419))) (node (node (lf 1812111379) (lf 117656670355540) (lf 1812111379) (lf 1812111379)) (node (lf 103916265447573) (lf 1144046255204073548) (lf 103916265447573) (lf 103916265447573)) (node (lf 119311374549144) (lf 8191237151226128269324) (lf 119311374549144) (lf 119311374549144)) (node (lf 141304358887615) (lf 7674692312553558081592) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 12550627467) (lf 6862999539014284247086) (lf 12550627467) (lf 12550627467)) (node (lf 105015911276699) (lf 1022420478901846028) (lf 105015911276699) (lf 105015911276699)) (node (lf 135805324288199) (lf 6936651393026784149524) (lf 135805324288199) (lf 135805324288199)) (lf 3424565)) (node (node (lf 1026919682362613892) (lf 837768495059386420) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 14430052551) (lf 124807321747488) (lf 14430052551) (lf 14430052551)) (node (lf 1024109) (lf 8560289131788860375062) (lf 1024109) (lf 1024109)) (lf 3424613)))) (node (node (node (node (lf 548883) (lf 3359091) (lf 548883) (lf 548883)) (node (lf 1384489) (lf 8486529193584326639668) (lf 1384489) (lf 1384489)) (node (lf 14564270279) (lf 1022420480646676518) (lf 14564270279) (lf 14564270279)) (node (lf 1974385) (lf 1153024869035114522) (lf 1974385) (lf 1974385))) (node (node (lf 10403029131) (lf 100064484229174) (lf 10403029131) (lf 10403029131)) (node (lf 7583703087) (lf 1144016568389894202) (lf 7583703087) (lf 7583703087)) (node (lf 102762974708232082422267924) (lf 1022439175700070488) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1040503) (lf 1153024869706203172) (lf 1040503) (lf 1040503))) (node (node (lf 12147925139) (lf 1026938371845161046) (lf 12147925139) (lf 12147925139)) (node (lf 11437512781245968597014) (lf 131949717749844) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 14967054545) (lf 6493947546356924235790) (lf 14967054545) (lf 14967054545)) (node (lf 3227913) (lf 1153035866433257532) (lf 3227913) (lf 3227913))) (node (node (lf 1548437) (lf 95663149383726) (lf 1548437) (lf 1548437)) (node (lf 105015911309487) (lf 1044959917650018318) (lf 105015911309487) (lf 105015911309487)) (node (lf 132506789388489) (lf 7674674278363839266836) (lf 132506789388489) (lf 132506789388489)) (lf 3178821))) (node (node (node (lf 7158066364012550996100) (lf 3391869) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12416524453) (lf 9371783759039157452854) (lf 12416524453) (lf 12416524453)) (node (lf 44535388872717) (lf 1022439173015715888) (lf 44535388872717) (lf 44535388872717)) (node (lf 132506789224625) (lf 6789194540624220913696) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 3154239499) (lf 102263507550266) (lf 3154239499) (lf 3154239499)) (node (lf 3959873587) (lf 1080966173472718906) (lf 3959873587) (lf 3959873587)) (node (lf 119311441748167) (lf 6789122472035066576908) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986815065) (lf 1153049059096592422) (lf 7986815065) (lf 7986815065))) (node (node (lf 963870385950048390) (lf 139646903238746) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9076653869361651925158) (lf 1144031961553010774) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 827491) (lf 6789140487533087719438) (lf 827491) (lf 827491)) (lf 3359007)) (node (node (lf 270361) (lf 8855401021365870575662) (lf 270361) (lf 270361)) (node (lf 175925887369248) (lf 1022420479572934678) (lf 175925887369248) (lf 175925887369248)) (node (lf 909355) (lf 8559982887014198624278) (lf 909355) (lf 909355)) (lf 3244369))) (node (node (node (lf 1368199) (lf 837765197128482862) (lf 1368199) (lf 1368199)) (node (lf 4094042149) (lf 8855401025763917086774) (lf 4094042149) (lf 4094042149)) (node (lf 999913480043151502) (lf 140752723574840) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 811059) (lf 8191201133424225517600) (lf 811059) (lf 811059))) (node (node (lf 10805715087) (lf 125353251864652) (lf 10805715087) (lf 10805715087)) (node (lf 33538930286629) (lf 126450683035724) (lf 33538930286629) (lf 33538930286629)) (node (lf 9076770979996205891734) (lf 8191147079233580695564) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 14020088513050675347516) (lf 999903582692818992) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 14563877013) (lf 1144040758115811430) (lf 14563877013) (lf 14563877013)) (node (lf 101717040857256) (lf 9372026979807314968678) (lf 101717040857256) (lf 101717040857256)) (node (lf 9003074085041039229124) (lf 1153024868229808142) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3457325)) (node (node (lf 6778298403) (lf 819754093865517108) (lf 6778298403) (lf 6778298403)) (node (lf 97926090784102505085681668) (lf 1022424877887946778) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 2056363) (lf 6936804516513626652694) (lf 2056363) (lf 2056363)) (lf 3342681))) (node (node (node (lf 1187973) (lf 819754091852234759) (lf 1187973) (lf 1187973)) (node (lf 105015240155303) (lf 9372026953419035902006) (lf 105015240155303) (lf 105015240155303)) (node (lf 16174948553) (lf 17181728958) (lf 16174948553) (lf 16174948553)) (node (lf 1728691) (lf 1153049058693939232) (lf 1728691) (lf 1728691))) (node (node (lf 10403094675) (lf 125353251864660) (lf 10403094675) (lf 10403094675)) (node (lf 134702591025301) (lf 1035945568885194836) (lf 134702591025301) (lf 134702591025301)) (node (lf 12765696388194831515674) (lf 5534689832924518449166) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 9445881521099734106334) (lf 140750240546872) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 12684894363) (lf 8855247898978539700270) (lf 12684894363) (lf 12684894363)) (node (lf 9224227824150619963546) (lf 1022435872064864268) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9076870068535266394310) (lf 1153006176934510612) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3424567)) (node (node (lf 56628003266595) (lf 98964368621620) (lf 56628003266595) (lf 56628003266595)) (node (lf 15503777987) (lf 1022435873407041568) (lf 15503777987) (lf 15503777987)) (node (lf 7584211047) (lf 6936696432321592819738) (lf 7584211047) (lf 7584211047)) (lf 3359079)))) (node (node (node (node (lf 1204357) (lf 3539315) (lf 1204357) (lf 1204357)) (node (lf 7046766631) (lf 1035926878664048692) (lf 7046766631) (lf 7046766631)) (node (lf 15638012101) (lf 1022435873809694758) (lf 15638012101) (lf 15638012101)) (node (lf 13577312605488510992432) (lf 1153035864151556122) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 11476787339) (lf 100064484343862) (lf 11476787339) (lf 11476787339)) (node (lf 925745) (lf 8855401027962940342330) (lf 925745) (lf 925745)) (node (lf 52232775721043) (lf 140754334498910) (lf 52232775721043) (lf 52232775721043)) (node (lf 8523800679) (lf 8560172045895129923620) (lf 8523800679) (lf 8523800679))) (node (node (lf 5838675991) (lf 1144031962157006934) (lf 5838675991) (lf 5838675991)) (node (lf 105015777091735) (lf 1035945568885227606) (lf 105015777091735) (lf 105015777091735)) (node (lf 17248805025) (lf 8191048001141289992206) (lf 17248805025) (lf 17248805025)) (node (lf 3195149) (lf 140751985426520) (lf 3195149) (lf 3195149))) (node (node (lf 2214813711) (lf 95665833738286) (lf 2214813711) (lf 2214813711)) (node (lf 105015844192430) (lf 1022405086275698708) (lf 105015844192430) (lf 105015844192430)) (node (lf 8855486620552901755048) (lf 7674692292762348781588) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3342661))) (node (node (node (lf 303109) (lf 3506557) (lf 303109) (lf 303109)) (node (lf 15637881001) (lf 1026920777310109750) (lf 15637881001) (lf 15637881001)) (node (lf 12249124496039062568972) (lf 846777891659677752) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 8892402629997261095088) (lf 7305703374689027883040) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1187857) (lf 1080966174076698682) (lf 1187857) (lf 1187857)) (node (lf 92484965266054652776169490) (lf 6040485964) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 122610110881943) (lf 1153009474932572172) (lf 122610110881943) (lf 122610110881943)) (node (lf 7047159865) (lf 8191183127821809025072) (lf 7047159865) (lf 7047159865))) (node (node (lf 5972893719) (lf 1035953267681312868) (lf 5972893719) (lf 5972893719)) (node (lf 9076653868811560468630) (lf 1080990361923141722) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1859779) (lf 6936768483318561112078) (lf 1859779) (lf 1859779)) (lf 3227941)) (node (node (lf 1335331) (lf 1035923578652672046) (lf 1335331) (lf 1335331)) (node (lf 13356277955) (lf 1022439171270885398) (lf 13356277955) (lf 13356277955)) (node (lf 109412288176133264657432618) (lf 6936696430122569564182) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3391829))) (node (node (node (lf 598023) (lf 95666437832750) (lf 598023) (lf 598023)) (node (lf 11068532865974057386020) (lf 1035927976699183158) (lf 11068532865974057386020) (lf 11068532865974057386020)) (node (lf 1071978770662473870) (lf 1022425979681292348) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 2056437) (lf 8191237162221244547104) (lf 2056437) (lf 2056437))) (node (node (lf 11879456909) (lf 8926494796) (lf 11879456909) (lf 11879456909)) (node (lf 93089501971846011145191444) (lf 1035953265466703948) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 5973401685) (lf 8191183108030599725068) (lf 5973401685) (lf 5973401685)) (node (lf 2089087) (lf 7969930285327948841008) (lf 2089087) (lf 2089087))) (node (node (lf 7969822190145161576596) (lf 131950321827952) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 101716906541208) (lf 1022399588180606988) (lf 101716906541208) (lf 101716906541208)) (node (lf 9003074083391570215076) (lf 1153030365788028942) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3440943)) (node (node (lf 6778429477) (lf 8855256909476329340980) (lf 6778429477) (lf 6778429477)) (node (lf 125357547602052) (lf 140752723329050) (lf 125357547602052) (lf 125357547602052)) (node (lf 7584194661) (lf 855787293360226326) (lf 7584194661) (lf 7584194661)) (lf 3473755))) (node (node (node (lf 1253521) (lf 963869285229969460) (lf 1253521) (lf 1253521)) (node (lf 131403519221903) (lf 102260621803578) (lf 131403519221903) (lf 131403519221903)) (node (lf 6107603027) (lf 1022435875822960708) (lf 6107603027) (lf 6107603027)) (node (lf 958565) (lf 7231916400593078714404) (lf 958565) (lf 958565))) (node (node (lf 12013723795) (lf 8322187269) (lf 12013723795) (lf 12013723795)) (node (lf 134702322458773) (lf 125351037190228) (lf 134702322458773) (lf 134702322458773)) (node (lf 6376087639) (lf 855765302590472206) (lf 6376087639) (lf 6376087639)) (node (lf 9408965512754617893054) (lf 1153030368606601272) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1269909) (lf 819750794793762862) (lf 1269909) (lf 1269909)) (node (lf 4094124085) (lf 1022398488803180558) (lf 4094124085) (lf 4094124085)) (node (lf 7047274597) (lf 855771900062990356) (lf 7047274597) (lf 7047274597)) (lf 3391803)) (node (node (lf 88859811120682653817520134) (lf 1026919677798547508) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4899528773) (lf 140752723378208) (lf 4899528773) (lf 4899528773)) (node (lf 7449927727) (lf 6789194537325686030362) (lf 7449927727) (lf 7449927727)) (lf 3342697)))) (node (node (node (node (lf 1204359) (lf 3424633) (lf 1204359) (lf 1204359)) (node (lf 3825606697) (lf 1144013269855338548) (lf 3825606697) (lf 3825606697)) (node (lf 8560262142083443769540) (lf 1022420481317765168) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 132507191877809) (lf 855774099891585056) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 7453250302387237781643) (lf 1080963975053443126) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 97318457376912) (lf 1035930175722438714) (lf 97318457376912) (lf 97318457376912)) (node (lf 52232775720983) (lf 5903624713299868942348) (lf 52232775720983) (lf 52232775720983)) (node (lf 7986798647) (lf 8191327236412815376420) (lf 7986798647) (lf 7986798647))) (node (node (lf 84023517546404981246148614) (lf 126450683035655) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 135802102669463) (lf 8486529212276024311894) (lf 135802102669463) (lf 135802102669463)) (node (lf 2105553) (lf 6789122473134578204686) (lf 2105553) (lf 2105553)) (node (lf 3195157) (lf 1153040265822011472) (lf 3195157) (lf 3195157))) (node (node (lf 6375612431) (lf 1026916379263664174) (lf 6375612431) (lf 6375612431)) (node (lf 139650796011694) (lf 1022420479438716948) (lf 139650796011694) (lf 139650796011694)) (node (lf 909421) (lf 140750240251924) (lf 909421) (lf 909421)) (lf 3260743))) (node (node (node (lf 1351813) (lf 3408255) (lf 1351813) (lf 1351813)) (node (lf 483371) (lf 963870381587464246) (lf 483371) (lf 483371)) (node (lf 14966988999) (lf 882806688678707256) (lf 14966988999) (lf 14966988999)) (node (lf 974965) (lf 1153018272367902752) (lf 974965) (lf 974965))) (node (node (lf 5435957263) (lf 1144016568994218042) (lf 5435957263) (lf 5435957263)) (node (lf 12148170899) (lf 8322187340) (lf 12148170899) (lf 12148170899)) (node (lf 122609976631447) (lf 7231862344203410636812) (lf 122609976631447) (lf 122609976631447)) (node (lf 1693417238545760312) (lf 7305757426680649449520) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 3825475609) (lf 1144039658604183652) (lf 3825475609) (lf 3825475609)) (node (lf 466999) (lf 1144046255204073562) (lf 466999) (lf 466999)) (node (lf 107598678076773038304280644) (lf 6936804512115580141582) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3211559)) (node (node (lf 3422871587) (lf 9371972905825460846638) (lf 3422871587) (lf 3422871587)) (node (lf 14161600707) (lf 1022407285701640218) (lf 14161600707) (lf 14161600707)) (node (lf 1941707) (lf 1153009475603660822) (lf 1941707) (lf 1941707)) (lf 3359063))) (node (node (node (lf 598041) (lf 1080959577141149742) (lf 598041) (lf 598041)) (node (lf 26941189349415) (lf 8486529194683838267446) (lf 26941189349415) (lf 26941189349415)) (node (lf 1513254010118275088) (lf 1044959920737026108) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 2056439) (lf 8191291205416773091360) (lf 2056439) (lf 2056439))) (node (node (lf 14027202705) (lf 139646903238732) (lf 14027202705) (lf 14027202705)) (node (lf 93091568025198314593222676) (lf 1080990361923141708) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 5973385241) (lf 8191201122429109239820) (lf 5973385241) (lf 5973385241)) (node (lf 1720444884832075870) (lf 1153040263674527792) (lf 1720444884832075870) (lf 1720444884832075870))) (node (node (lf 3959644171) (lf 139646433460229) (lf 3959644171) (lf 3959644171)) (node (lf 11585104750433446215706) (lf 1022408384273760268) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 108203214782563847118798886) (lf 8560289127390813863950) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3227955)) (node (node (lf 810740302977712260) (lf 837768492375031860) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 12027664485213765386246) (lf 1022413883174158368) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 8389501029) (lf 140750240268310) (lf 8389501029) (lf 8389501029)) (lf 3318163))) (node (node (node (lf 1646745) (lf 98964368424965) (lf 1646745) (lf 1646745)) (node (lf 131403384938639) (lf 102262903504954) (lf 131403384938639) (lf 131403384938639)) (node (lf 14430134419) (lf 1022435875957178438) (lf 14430134419) (lf 14430134419)) (node (lf 8389566549) (lf 7674674287159932289060) (lf 8389566549) (lf 8389566549))) (node (node (lf 7748434236364146507923) (lf 139646903238740) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002839869819446395028) (lf 139646433181780) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1827031) (lf 5903633721598635327502) (lf 1827031) (lf 1827031)) (node (lf 3195139) (lf 1153040264211398712) (lf 3195139) (lf 3195139))) (node (node (lf 10805747853) (lf 837765193303277614) (lf 10805747853) (lf 10805747853)) (node (lf 68723570860085) (lf 1022413881966198798) (lf 68723570860085) (lf 68723570860085)) (node (lf 7584161893) (lf 1153009475469443092) (lf 7584161893) (lf 7584161893)) (lf 3522875)) (node (node (lf 127005338427555) (lf 1144013269855010868) (lf 127005338427555) (lf 127005338427555)) (node (lf 5436416069) (lf 1022418281489170468) (lf 5436416069) (lf 5436416069)) (node (lf 1974511) (lf 8191147086930162090010) (lf 1974511) (lf 1974511)) (lf 3539307))))))
set_option maxRecDepth 524288 in
private def p32619 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fa616c87e910161da2838c23f06f23e8a837c6850a5e178c145823b0706150412b87e710421d327d3c28b1f4d41b6155833b061541ae2e38638a0d33e5c3bd4f5f9ebe194a833c4ff0a59419641e8752a0c7075c600506184e631b282fc2111831410e8218062a0bb17fc2358632a0b71804122838f050d41660378073053d415e2fe86f0a0ab17ec2b84f039e063a0c29e8ef4a0a73d6c3c1505190161fa2827c6c90d9609cc1ce504d8bea1572387c8190e1e018a825c463206740cc03150498cfa177c29782ff05fa072c1ba85410d9e411e3f388211065411613782068e5320a4394503782a240da408c8311022194a388c71100c51c7e415871ea0871c5c386447188e2020a820c30d10821dbe410876ea07f1a14409c8211026194a3b2c8310ec91f2640c87c8a07b0e6c14046e18d2e17d4229845109e60f6c3708fc10ab91c5e4158716a0770e74197503982a640de06d8082a06b037404147118e22042440087229f1f018c7c787caa0671c3c40c87ae8e6f206439b5031927e250c041502f81a6020a816cf33075540ae0aa8082a05308fc1c0835ea04f04d40a184a6a04b3ce433f85a50d99408e1af901d09e1408619b832f01ea05240944fcd8d92182c7e6501f8d8a0abc0b18f4909d640763bf878d0fb5406e36486a30c061bc280cc6c71e593fde7fb86f08f8720843e1501789f21b7a80ac78d0efd1dc63b887f590161fd2809c28b04cd40461c08f36907720ec3ba86db8d861b6c324835aa01f3d6c4164fa38d8e3e8a7b3c6c702c63cdc1ae85b51ecd40361508ed0a0171a5c2fa86d8a0131654803c23306ad401641e8782a0070e1c800c28b075d3ffe7c780629ffb11e42534ffb8d960e4c37a4ff98ad61662384c7090e911f462f887d09fef19941b54ff58be21b623fec7fd0b6d3fce2fe86ee9fe31a94377482f8d821a6436e47018e0220ba7d7c6c5084617947d74fdd848a174a7dfc6cb048a0e4c30586f70cca0dca3e8c6c51fba1f447df4fef8d9609141c9860b06d6199437b47d18fa21b64384863f105a1b327f6c83d0fa13efe36284ed09d616b47df4feb87e23ca27f4c5fd0de93f9e36085e7070e0a2c3698fe5875e3f8e41788310f093f861648fdf9fb2174a7eec6c1107620fc3848701105a1f4c27684eb0b4a190436644d181ea04ba151c235053d0a8615180790541132e268866309953f6e361869b0db53f662158429005d3f5e36186cd1fab1d6c7e84fd387e21aa42b98457089a09f406980b49fa31b0c34b85f50db5158e29885629f9f14d430283f10d5215ca7e6c3930de13f2e1ca86f09e5714d429c82068ff31c243fc85b68ff716dc13287fb10621d523ecc7d91e563d92382c7050fb13f2641887d29f8f1b647accf590fa53f162ee883b0e12200c7e1c2970c2d3f063f988409f7f191c36c4fbd8a6e14e401746df8d861b7a7ddc8350f4f202c3d347a58f4a10da7dcc45908a53ede30b8fb5905e20c44024fb1851e3ec27d9cf3110053ec62ee8f9d0c2e1d4c41e88029f5f20fc38087d310761c2441686cd0c8213a27d6c5f11f571b0c36d4fa9852e18623adcf9910751c1e383875a8e071b0c38147578eae1fce41087f29f3b08ec7ce435186a216da7d3c23b04c93e9606b82a48e0708ec38147598b6e1f5c40587fc8e071b8442187030eb20a2c1324fa3855e0d6a7d0c14b024d1b6636186d88f4b1f4441e87a49f3f05541ab4f9d851e09927cdc7d11f3320f44164f9790161d627cac7591016210a7c9c2050c0e08227c8c0ed02253e3e40087109f1b0b1433880f906613e2e01f82250382078a181c31706990be617c865d06053e26027822704de0812078c0f301e219c27c3c2bb06d53e1609386ad02513e0e15c83309e531aac79444b58cca19bc26444ad895a12d43384e679f06399c2038e5c9f0710242028e609f0315ac2088f749eff07040f081df1efb1a2417e4f7b838207827bcc2fd05f21a2411885988eef0e043bb4f75809e3dd27bbc3970c160e6a7bac209005a0fca7b9c0510822020a7b8ce6f0c26398a7b7ce3d0dd238fa7b6c16b02de0c02325c64f0c9619242db855f0ff620c43f8473590561cd27b5c225009e0704104420b809e089c105479990521e6236ac6c11ed213b41ae87d10c861c2441686d49ed31b043ba877d0e121c1441687d909d613b432085a50da93d9e32884ee9ecb1b0c34d86e09ec7106c0414f61905a1c243ba880f06b616cc32945a18b42169c329835b1ebf204c41087789ebb183422b4f5b907a1dd27acc701107d3d1629786850bc63d127abc33b07593d5615d83008a9f14cc2a74f538d5a19c27a8c1cb0512095a7a7c847075e1e2e383878a9e93058c1b14f438d02179c1c486ce8eef1b0c7a48709105a3d0c3bb8701107e1b7436f863f0b3e1b3a7a1c35d0c863d0a7a6c83f1e9720c43bb4f498d861dd441d835d0c921b727a3c2ad06b53d160eb85429e870d7c2d386ce9e831b0c3e887d30e121c04416883f0d9a167c36c4f3f8d8617e411d86db0b6e20fc1a8c8310ff50d3e1a8807d069d3cf633a85e50d9d3cee33d83410d793ce6362847709d13cde362816306bd3cd614585f907561b6c799c7831e6320f441d4f2f8bce0e1c3694f2d8d361b72795c70510893ca629a8607040615ca793c6a70ded165603b807d054d164e2c980810b29) (ReplayFast.packedGroup 6 0x15ca87dc195094d43e636790f7a01e0d72861c67708f2135c82650bb832a377a810c22b0409299e8108a59218629645338a4f14da430451c4a67a04242ec53350f59f9213a2861c4f709f2430a3c0c3cf0f02018a879c4d7094943c63df881aa1df0ce417d475f8e0a1d7a826c3cd209943b604a80b4a19f1c0440e50bba176433c53750eb81ea43a60a48126a1cf19dc2bb86baa1cb0e2c1b850e384660d32870c70d0e8a07ca86fc7c30fa94376122836aa1b7434c276477f8efe1f4a86cc57720531784814504da09a3dfa86bcfc91efd3c967fb8f24a043299c53684f30a0629bc8059021107d43563b083cea1a73e6c36748319f921c0441850d1823e1ca437f50cfa01629645368faf147143363058ff0a197179c36650c98a7e431e24587bd0fd543162f286cca18729bc85d8a4ea18319d485fc5e5217242f67cd86cca17718247f850b988f242de21184e8a16b182428186eea13b1a942829022a11b08b40f3507d846a165a826c48b0f721f52824c4f914b1411621184eca06f132c264847f024d40a61e6853ea04b08b40ef50238c121bba810c7011f9229644188a44889f17142274ff79e021adc7914fd3876e0fca7e5c0791e593e762bb86b88237045c08d86fd0dfd3e6626b86b89eff108c79c46e18d861b827a4c6051fa53d1e02490b69e6b1b048244f2f8d8e408a796c04b216920f6846902090631b0481245a3807e3dfa2d0c5a30b4120ae3618f3490531b247fb47038bf21c0a410c6c71e91207e298909c90331b2483e48178d923f2a40ac6c71e8d203e298904c9017013c8224809846640da400c6c31f311ffe36390288ffb1b04797430382920c0a3f7c5f31f391f963618f2c8ac314c42b0435f8d8e0d7a29fc52f0a7d041e01a81068abb14c42ae41d9806e07621e7c039079d0f4601c83d0814b00cc052411f808a047a085c035021507d602381f483ef011c0fb41f3808e07ca086c035021907e602381f8821300d408443e180920f821f1c04907c50f7e02483de87cb01241f246dd8d861b722afc5310abd1d2e418874a8f6f20c43db47e190621f923aec83d0eb91efe41e87ee8f6320f43df472f907a1cba3cac8010f291d0e40087428e73200439c471b90021c6a3cfc8010f611e76400879e8e2b206438a479390321e4a3a0c8190e811c8640c87208f1b20643ce47738f1a1dca3b5c78d0ed51d463c687508f8b1f843e247bd8fc21ef23d4c7e10f511cc63f087308fef202c3fe47e7901620223efc821103d1d9e41087668f7320843dc479790421f9a3c0c7810f2d1f3e3c087f68f671e043e747a38f021eca3c8c7810f450ade3ef82b68e8b1f7c3a2473b8fbe1cea389c82b0e25004e41580128ec320ac3c846fd90521bf239ec8290e79194e40b86528ebf2054329475d901e194a2dbc7ff0b6d0ade3b082b68e2b1d7c15b47138eba0ada031c71500c51c3638980628e171c3403146ff8e16018a009c6ff00251dfe3bf878d108e1b623e9c4f902c60d7432886c306be16d432485af0db220fc41887d309e10d6e363835a86c71b1c1b1435d8d8e0d721b0c6c706c11b3636086cc8da71b043694f3d8d823cf2276c6c509d913c636284f089d31b1427444eb8d8a13aa277c6c509dd150629785408a8714bc2a14fa1809a3e8282bc6c920ad415629a90549fd31b247f44ff38d923fca7fdc60b1ff53fc63648ff09f0b01347c24f93809e3e4a7c8c03d1f21134602684d09f0f1b2c7c34f7b844a3dea7c0c22b1f0108160278204840f013c1034209809e0822106c04f04190fce02883f28de71b2437946f18d921bc237ac6c90de91bbe36486ee8def1b2437b4f278d923c9a0f0c03f03c10dce3658372839314e40e443c38a6e0f0a2b9c5350ae504a6026812882570134095412f809a04ba096c04d025902d602580b4815300ec0544113807a044a093c04d024d154629985508aab14cc2aa45718a6a15c22b7c5350add077e01f81de83cf00fc0f341e3807e078a0f2c03f03c90f4e02083d287af01041eb43d580820f521ecc04107b10dae365836a86db1b2c1b6436f8d960dba1b8c6cb06e13d0e3608f428aa714cc2a945578a66155a84cc6c1213142563609094804300fc0104f2b809e3caa662c253049e331237ec6fd002542de1fc904aa16b02d404b90b38132174a858c063020e1c7c3864eaf83e215e475750af9dc63b7c35b8eb8a15b0a5c14589c4a1570fcc29b83bf0ce142a633880ff2145429e2e5824b049219c4852c47d08fe00ba851c5cb0b92027c7de50a19d423ac41848dc6a13f394477583a71d9142762fa855e850b09141c78284a137012c0278282a1331b143638aa2a12f178c0eb8256a12b1b143618b40a127014426550918bf217d44e0508f9c4a35f41698e46804301ac01081e2a11b01340278336a1173cc43f150898a6217dc34f9088907719f4120883aa11307c42af483b8bf21dd6360883a8e131c243ba50878cfa177c367c6c10d9d1d3e405874ea00b00f401f8b9f18020b4c61c4753a00a1d4a842c5ff08d61152841cf33075942061208fa28da31b043684f4784823d1a83fc5ff08d618e283ec39120ad3e6623c84f509d520ee3678f99107541ee27a86d8a0f320e483bc78b07553f563608fd50d9d12be2578670a0df075c8375075855a0b623b8c77120d941ce15d838b0601)) (q (ReplayFast.packedGroup 6 0x1c643c683dea4bb00a401280cf028e02d40fe8126a4b71224072810aa4b30b1c1248370a4af1ebc22f5255829208a418d83528e8f156c0fa83e50f221d1a929c033018a1bfa928c417087a174c2a2c54507a9493e2b384b907e549360608033008a0394388524b85d6044a924c41d0b32155c2cd92478bd61662922c51b0a3218e2921c6890aad115608082d309120bfc4fb444f889e1152918c6030ded1cce9188732a48302048ec523f8d4e408a91ec719014948ee3c183ac9f6f17647db52399eae3f8c8a5c5d90d02452a91bc305023a47346f252358d56181c1018570866b1f9c3c4432d866a19941965233827a0394250811ea4631cf40fa5203819a480a917c0fb0ce10bde118802901e20bdc916c54903c548ae18f83130ce148a61918670a44f152c1ea522581ce0422005c00b0149488e39e87328e4b1cec3925221861206e40fb521f8a8e0f5236dcf311eb61b6a90ec7850f063d2c79886daa43719b43308332a4331b1c32287f70ef6210c36d46458c8a193c90bcfab242b3d341ad4fb79f6e1b328e7cfd9239d484e11781e0a4230aac19d82d8a41f06e40ec81f70a7615642cc400f9ffe018c3968791023e003c1ef520d880a0324825520b8a960f62904c3870d96481e1c1920586f2279a901c08d01514806058839c904b1f7c35d47c58f8a20928ffc47908ea2bf28fec6770d1e1aec411881b20a23cc429f91fb8b3e3eaa8fcc75d10351d2e3a583aaa3ef19241ad51f586320c5482a51f3817a02ec71c51f1829a0b9c1ab51ef819202fc68e51ed829a0c028f5c0d104e6413c79651e98e761c328f3c3170259479603c807706ad478e18b91e182920d528efd0a50999203e34b8fd11f82203a8eec24104cd476e04680b4a3b301fc1aa4fd388163f4a8ebcf9704cd47563ef8840a3a72e9c16a8c06a3a309cc068829e9ea71b2c1608f52a3770b048dd51cd828e04b28adc605040215ca8abd15b167a456c8ab8b3f15f62b4433f85e522ce1a648e651cf8c0a174a8e6c4ff1631472e3b382da8e971d2c3c25157a2b6140458c850b22ba25f43508ad1167a179457d84750cfe1b3441987c322ad45261559148a3930b4c6575171872645c28e3c24522e53f361c982451f9a19941b951c58cea1b428e1c47522ad47062f09176a37f1c6c39151bd855a0ddc1ae51bb871e46e61228372a36f0efc24051b5884610da8d8c68f0db9464e0ac8370a2f3047435091aa90530e4c414515ba2f2456c8c98aaf02c6140c8c88b52a2b745e48ad91790a062d4c8d8897d0e0a21148b7918d138945be160838f22dd46ce34c86dca36345e48ad917b8d3644327b4c1631ed109a60f48268a2f345ec8bc91a90e0a46c47bf90b909fe2bc28d8cabd0f7613fc34c8ac8a35f16b479c517b8dae45ea8d6c0f5025146ae19d82ab061945be122916f21b946a642288370dbe1b742cf863f0d993da61bd8f68a34f1a9c1c886f0a34b171c1b951a384823cda8d0c2c10ce1467e3479166a3231f6c3829015108a46428cec6050d520fc42b7519b883a16728ccc1d70d0a15028cbc2ab102546562da8362a32713fc89d84eb09d2058c2118a7ca2b7456c27f8b2aa3231b7c36e85af0c920d8a8c7c37f102946362fc86dea31719fc36848178d4e182c40b51898d22204a8c3c241104146162d386cea3071a24338518183ae0b628aec39105821a9c8ae86f0a2ff11dc275517d8c160e4c37b517b8a0645e65888ae7217b19fc85e5177879a150a8bac38b0576447c8a3517387163e1a8a3c38b228d3d5e1c28f56a2e309147e688290cca45be0be8372a2db0cfc35e501f855e407a8b5c7070b6d45a62f291678d9a45963ad86dca2c7429c1b851178c0a445a8b0c6890a9d457e2d884e8a2bb171c1b9817d06d5456e23c84e922b3108c5725157823a455626b84a6a2a7135c24551518bca434a8a7c145024d407e3ed8705202a211441085af1ec91f660b1901f09d616bc3ec514d880e11828a5c3890d9d4526298869f1025451e15d836ca28b092c1b751438aea15c28a0c7df0d7944fe09784d101ee0db289ec11d1ff944ee23c847715e144e608e86a11ff944de157835c9ed33da41ae5135829604b2414c60b048a20a2899c5b509e144c614583aaa25f05441aa512d85760bf2895c60908a5443e894882d1eb61ffa879c3451489299e0a38126949f11d48794a458e3e1c2a4beca4514da443c5338a590df611dc33f912b09ee293c30486a50dee28e421185e50d9a20b47f684ef0332058c515839312f944ae33f8a39217b179485e8f7e92fb3f9c4be51298cfe432a893c379047e0d7a892c4750915448e1b2839aa2430aec338511f86e209141cf5033880e088c230d03308c144668868800a09320fc38086cc94df177c33e86cc94cf299c887911514de412452c911914d94476347911ba21a3dfa88cca67221e4454537868f148a1eee23b87baa22f0fc422643bb87760f4a88ac6a30c061bba889c83f22231c04865510f89e6140c5378a5909fe293c52284790d321eec536510d8e0a211436e4f418d0e204a3ddc67f10623d04274883f0f75442e40d8f310db9442679884e90f7716b436c47b1879a1784341847509161eec3da90510f6214fc25291078aea0f6c2b74ef79dee12846ea51058aea440e26a86b8a2031d6c36750ff8f7a20da87ec1e907b6) (ReplayFast.packedGroup 6 0xbbc33852258c0a15c2049c1392449024604880930ba54c7e25b9316a44f105c91352d7844a4b5a98ec3251f111c4601a8710a63700d409e84050e214c661da855b07c14c5e0a591ac81ab00ec06a8082a62b182437b481586ee2052989c50522f91b6e11f86daa6231a6c19d902d1f5509de2f5905c84db09b413b85d2a61f122438e8108a61b036404980a8a617039c16981069f1715247c55309829612dc0945307808e0ff42ad870d0e8a07da914d22902114c1625f80f902514c0e07a8fa0a60308440dc81d880071e747ff800307bd1d7e3af84ee9ec7037c7b152ff807210047ff4bb989422ee297ed2fd183e0e9c61c52fd87460e9460e52fb812a3ef297cc04d009e486a5cccb9917fe30e416a8b9c971702ec5c552f7972e04f45f752f58af22c02979c41908994bc611791e2a5df0b4409d8106942314d42bf857715be0f345844a0f8a6614d4507857914214b9607f8fbca0bf4b9463d83ff19152fee5fd905f180d4bb631685929747050409c8ba2a5d70c6c10452e9819a476a5ccd2e9173e0b3c5cc52e985a20b4c60051ed869e47b41aa4bfb843a085c5fd52e7807200dc60152e5880e100c63a52e3a3aa3f425b6c0c101922db2970c03500722e8296fc5c30b92113296ec2eb176d4b6e023804316f9495603f808106ad43262998535046e166403f8356976f14cc29c8bb6a1133d6c3b14c43988631042178b649ff31e543964fd382923e3e330866b099e10fc2664f8d9932324e64986b7189d3dd62da84ee9ac717841e690c89abb31f42448c929aaf2fac2448bee9a6714cc29b83d49a630ce41d547718d3e42240f8877099f7301c5d382d31895323e62583a71861320639e86fe976f08bc0f147cb97c22f6c1698b968a8f2fdc62783a718650fae6408c8f09422eda1dfc5f10d1e3eaa0e3c4111f19001e02280071a15015e7c784e080a7052c25d812a800f011c69980491aae071c003831b1a8a014c5c98d5d077e104402b43bf8d12011c69980491fa6355a029c0491aae014c5c98d5c80a73e4467d80471a66001c18d8d45038e01246ab83bf091235542058052877f011c699887505a634c47c5854900af1adc6b14053838e01246ab80531f01001e0e380491aae0efc25d8d5d07d6001c6aa8f810d12014e2a38f751ac5001e7fc8cfb0092355c1df84bb1aba12540238d330912001c43a87cb0a763e2c69882d324aa3512003c489092a001c02980570596042c914c7270f6613827fcc3eb0092355c1df84bb1aba071c0238d331f220bbc3448d451fa71adc6b18f8d84563fe27c0c3b707a90fae0248d57077e12ec6ae84c3092a011c69983eb082210342058f6b1ac63554698853d0f96122467d88f1830614b23e5c00900a6015c27083d10f2a1f2a1dfc0471a6601246ab8f811ac60efc6ae88f100fe020435b83551a8923c61df8d5d0092355c0238d331f02358c09781c7005603b467d8f750d120f546aa848911e21adc29e8d4505da34c27bac0471a66495435b8d44877f01246ab814b077d071e0248d57038e2e4e0a58b9189760efe20784e6864715b410441c7838e34b40a380471a6601246ab8b9317220c8c1df856d24c2049a1dfc0471a6601246ab8b931722299c015802901ee0824263808107e50c8e0e38d2d028e011c69980491aae2e4c5c8832506560c8c18d8f8d098e04a20e3c0471a6601246ab8b931722071c26383bf1eea0c946a94f758092355c5c881c71726011c699856d24c204bc263c4c1098e19c20e3c0471a663dd419181c71fa647846a24fd3874e34f47c48d529eeb089c1148d3d074e3512486c71f020d0efe6ae80471a6601246ab8b9317223f4c6aa83bf1ed63e0469885551ac614f447884d712190efe1df832506560c6c7c68128877f01fc03e83f31eea0efc1959228a5b308a41044f91828a3e4296bc1c103bd0b1e163824906d540862b990210add49b62ab82310a9d3a3633b926c99bf337c74682511d894b5606790eca5a718a430f85d2a5a311e427851418fca0cfc8a08840a59f0e4479352cd879a4a2a965c23702a20d5a932d26510354b2640d86bca2a3454485c463da2021b6231dc63d0b7218ea963c14702514b167cd84eea587432c7da8fc2a5831b3495fd0cf0d714af62ae86b907b6135426452bb87e2467495984d30ae63e84115802904094ae61ed845908994ade0a4812c8f7f1efc41652b5906a1f9c30a52b387e21aa4264507b8d3241ea958c7010d9d4abe2bf86b8a55b0dec87c52ab82c636c28d0c6cb23414aa6116829ea54f49ac35c52a58eca2072951cfab0b5e0d6a950c7670fbe204c16d84850d794a7e35d929d8fbe201a83ac34120e94a6e354856ea5330b041b54fc38bba3f0a94bc5890bf618ca7f8c5fd1fe14a5635b848aa52747547d552918a064452947c3bb07a60edc264528da0a21f5a945c53f08661ea63d487eaa51308c40f35287882e0f623aec2ab0eb94a162f89218a507058c8de5281867e41c4829d053075549fe36486a724fb0ae4338527b852e0eaa93cc23f06b549de3558670a4eb070410250ef9086210482887df0a821aec0e590eea4cf499c42152738fc22012938c825108149be2bf854124d61aea936c57f0a7d49ae3f0881ca4d30afc08782fca4cf1f9c30b52659e621b62931c68106fe1b3a930c0f901ee19c292fc0bf014a))) (q (q (ReplayFast.packedGroup 6 0x5c0148c1f184215a49ac8305214a0b841a9525b802e3dcc2a4c1531c620f860ce8ec508924d3a0f1c0291d86078c0ef40d580ee035406e8cc9085e3b020f1c1e30a92362417b8ebf06563af40988045006a0174011801705960afc92d82fd0e463ffc05b8f730152054466480c11c61078e17b8ebf06563af42088d890262011408a803500ba038c01481e305960afc92d871d0e461ca439e8fff07c23de42ac856b1d42428408f81f9093e02b497543e1802e02dc7b981511c620324193c0bb1d82110c69b42f79b1200ac19382f71d860f849af478f818a3b021f0c4a1026200a41da848907c6496c16581e30a760f441f0878e87c7128438e83e18f320f7a17bc32705ee362420e832b1d7a0f841828115003e005c01480b7010605540a990a11c62081405d935487c30ed41828131008a045401a805d00521bfc3cc83e107c608241aa90a087c710742ac83e3092a139a1f0c305022a055485082090ab20f82193c3f706563af217bcd8902620c9c761832b1d7a0bdc25192778a0e3b127fcc0c901763b042d1c4451a6d0bde1da80e305ed15a620e804500ba038c0aa932726b202dc24a90d0865700ac9134327805200ac9af92330e561c7c098856d24b614ec16581e285ef047c396879d07bd017602e8eb104463b1c10d8e73042a3a841078029183e308419582f70ad208241938eba8adb12241da92331ff20f42195c32b00ba3ac410d8e730052083c0ef456782a60352195c05d1d62086c73982151d42083c15f85a2863b00a41028207058a49da177c565040e18042cd40618a96166202ec31d0656371c107802b00c23afc2b682cb057e159c1778d8926520c04913805ca6530bbc6c485670ada0b2c0308ebf063a0cac6e3820f00561a24486805d9d7a01749b08ec285df159c2b682bf063a083c0148c1f184203cc17793290ce23a842b4820880bb128402e925b0e3a1e649ab456780520c740308567041e3b1c10b8ea104121a8c2b682bf0656198c10e8e7305d603fc0b2839b1d7515b618e834e8acf083c76382171d4208247c9856e8647068469b40f18ad60822030c31d0656371c1078029183e30849b18ec326ca03c46c4912f069e38c416582bf0602018476382171d4208242b6867101fa06546fc40618656371c030805d0056489c75e848924b61c9c3d984e10656371c0158c1f1842125424f935b1d8a159c22486711a6e03f40d08df881e30c741078029183e30840a680f106a64ca41918ea0a6cb0c741a7865b0caa307c61082e10d1239cc108821d1d42071c7635363863a083c9b0c15506a94d760aa932ca6af01841da83de863b0c74739821126ad243620b83d4863b0c141958dc700ba038c015890d0d560c743568ea1042e3b1c9ac8ec326b63afc250811f0e561c7c3b0935d05960bac6c4925b26bf489c75e535d80c2083c01481e30a76152c75e83b507a212246c4814d26594d6e20883f2921b2434763821726af3a8418a8eba921b4d5c486535982aa4d629abcc1f18420bdc6c4830500560b2c170834b08fe03f49138df91d7a4d5c7619359883a139a9abc32b1b8e0174071925b0e3a1ca408f9233093e3afc999c1a125d73b142248d36921b307c61082c50656371c107802903c6152433880fd1bf224340a891e1832a38c2486c20f06ad0cae1078c1f184224341958eb106360c7c750821704223b1c07c8e72865724349758c1f1842085410d82231d4239cc763832b26b12436107890d1d6205248f05035803e005c2099034921b03b46c4820f005200ac10a821b04463a847398ec7041215ac75f92271d7a4d5c03f814b028e3b0c718890d093a4ccc762535784463b1c1078029042a3a84104856b1d7e00ac10d8e73183e30842b492611f16489c75e83b5059615640768d8900c2017407193571d861224085871d0f320f8c24a812ca6af00ac10d8e7304463b1c9138ebd083a4d5c27353599f1649829abc20f092a243475891e1a3c20d4a486c0ed1b12018402e820f01c600a460f8c21042a086c1118ea11ce63b1c104856b0ad2156475f9261076a3e2c1f182cb121a1e6a975d1e11d62085475083251d7547868f08ec725d6083c60f8c2126ae0c6c3558ea101f2084473953578292083c1aa5355a67234da8f0c20f042e088c7508eb106364782975c20f00524d54763821704463a849758eb0a6ab0b2c0768d8900c2017402c820f01c6307c610935524c21a242c985990c1e106c20e84171d823b0c75e848902161c8c3cf8462a6ab03b407b820f0caa0bf40a4831f06a903e607c802924c20b84916535384123a82999c13d00564d2c07181090e4e1ecc03084e1092a4d341a28d371d62112475f84a11b8e03d40a493331bf14d46069934f9a6e4d360cd81971b8e03d46fc534b89124d261e98ebca3070ae48c1534780560ecc094849507bd4d161db840b07a54d0e0b68df8a683031421780a4a67f145c764532b810e0292282c6a50a0a4c523d6c7af0f5a1e3438b932b267b0fe41ef533b846e020a0bfc17f19914ce613e8ebaa66f069c69b5335a4c204a2999c1951b8e479c75d533181da04a2188c319062219c2997c6090de94cb611b8356a65700340525329842a084475882eb1ce54c9e00b801f0105007600a801d01050b8617682e10ce14c961fc845ea6470ee41ea5321846e1662171c11305c6) (ReplayFast.packedGroup 6 0x102c17bc08302920f8a13cc15301ea37e406a8ec7019a3b0c2048d8904f238c47bc832684f3054c05b8147264e10349ab415381aa3b1c0668ec3081204846c4805d01c6371c02281531d7a12243888279093e128476280f91d7d09e608487270f66102427041539b8e011406a8ec7019a3b0c20481211b1200d402e83e104f238c42a4815305ed152620484b307c2011401a805d01c6104c76080c90dfe3ffc3948723023e041c19d82cb24aa3ac2259c02b26950f86022805d01c600ac24f84a11d8a3afc20580f907c10f8e35b8eb084f309e475f840b1b8e011406a8ec7019a3b0c20481211b120174071802b0d6e3ac40a89327016e0f869a5871084f3371c02280d51d8e033476184090242362402e80e3005609e4919872b0e521c7c08481871992494c7608413269509e61f1827919910bbe3c8806284f300a406a8ec7060a0f840668ec3081204846c480e304f24284177834d0596041c259871c84f30c1406a83db00523e4c104856f0cca198c13c43e380520354763830507c2371c0668ec3024236241f182050a9202e49aa4549808a102401a805d0dfe12ce3cc83e487c70c146e3804501aa3b1c0668ec3081204846c4803500ba038c85082ef206a0d3476082cb018a42c21f0c5590ab64d4a0a9c0c900ad03e621f84491d8202fc69b40cd81f238c40a98ebf081e0f846e3814b264e03349a743e187c23afa066c0cd1c621124762819d1b8e03d40c9415381f238c40a98ec108320f8c6e3814b26a24c9a1f1c0f91c62054c17bcec105c306749a685a31d89054e09080d51d8e362401a805d01f238c406483fd0092038c7ff8723020e0b2c0a98dc70dfe1cf40ca819d269a37e47628d371d760594170839b073a0c1412e827d1d42156c0fc42e18dd23e7c84f415381f238c407a8df9033249da07cc0f90a263b1207cc2f71d7e0b846e3804501aa3b1c07c8ec1080e054c090805d09460f8c20a8ebd076a0f7c3cc92531992068c9a143e3803e005c04180cf266d0bde1708dc702a6007c00b840f0106033c69b8513034e3b12170c153003e005c1708ebf081e06d404142e181aa3b1c07c8ec10242362401582e11d7a10541e942e1809203d46fc8407006a01740c38cc9010e031482193408243362409c813d03c638c207cc41905c103566c4801f01aa03e409c813d1c620bdc76140f981aa03e47398d89003e005c0908ec3083a0bdc71883e3010603349a743e3803e0bdc718841d00ba038c014814b02aa371c75882d3020e1c74391873d0e720f8475f8ebb07c612cc182820504fa4d3a259c0e3020e1c74394811f0946427c2888ec487c73a84850920e85df051c0a890a0824303546c485670056495c0908023015109e60b680fe8243017407180b701b24c6c76040d59b12159c66483e304f20354761813d0a92038c084872300ba00ac25982ef264e3b0c06080c5017238c476081211a6d152602e80e307ea106c3c787108967038c09e81090e46159c02e802b016e0bbe97f921f1d7903562b3805d01c6007c00b802b083a487c75e80d51b8e04c4177808309ce02dc38883f707fe3afc76084b30ad10bbe098805d02a615247188ebf07ee493206ac41d0ace0174071801f002e052c04180b701aa1c441fb8b931d7d035607a8df9010e005c20e801f0296020c02f8139027638c475882e101aa033c9ac8ec11a6e125425d8ebf076a497a13ccd89183e308413c8131027a04ec6e38ec31d6248b4930427999920f8c6c480e3003e005c0849363016e030406280b91c623b0469b841b05c2020c7618121828e05449ad8dc708361c743948023005200ac60f8c212466048485083b5016a0bbc13c92511d794d8e1f180e31b12159c02e802b0e220fd49b1840126914d8e6c483e30ace038c02e871107ea00ac761934907ea00ac60f8c2107ee0ffc75f8ec1249e0b849308e3107c2371a9afc3f50a760f241eac3d51d794d6e2218ebe87c7362401583e31d86495e2448ebd244f105c1e94f7d8e1e495a2b3c0451efa371a25ed261097a139a1f1c41d07c6371c07a814b1bf2139c28e84b71c62066476243e38a3a38c4283819d1d890bde20e856682430fec1f140f99b12048471880f90056489c75e848903c7147476140f99b12078c6e380f91efa0484718814705ee0174071801f002e1c4405b808308364d5e7609329818a4bae0c38cc881f3307c610813d02763b0c75880f9245b12f49ac4f7d805200ac0248047245a3afc7508125082215ac1f9432b80921c42090c02b26be36240f18dc702720bdc02e80e30046007c00b80291efa0cac760841b0106052c0908ec3091248b438880c124b702a4664522d8092011c75f80f11d410cae17b81e31b8e03d46fc8d8901923de4761814b083a0caa7bcc0c9027201740718f789efb36240f18dc701ea37e409c82f700ba038c03d8077016e0cac7618f7989121c44024804303324bac75f432b9b1204e40f18dc7183e308417b80f71b1200d402e80291726139c75f8495097a012493080f90dfe48b47bc87990ab20f9217bc1e31b8e0fd41958ebd08020ffc7618ec1029611b499341e385ee3afc208832b1d7a078c20083ff1d863b0421f85699d8a0b840ce8e3085c3054c06e932683c70bdc75f84111b1204c401a80290056078c927925b00ee0b840ef81e1057e3df2170c023003e)) (q (ReplayFast.packedGroup 6 0x3d6c1ad4ebda68a15ba750c59f0b4e485a739c6ab0ae53626119902a999308b41534ca9883618bc11a859c984320443b6830a97230c547c4490d880a032c37f472d871e0a7a030c41700c1003e02484a10003003c00180010e5a047a3d6c1df22c207823cec08100f60a7c30082a68f2717fc152427f848e09fc85947918b7e114a3c7c60d08a11d1e20b920a8e8700e43c9870f00120f3a39cc0d121d91c9e2e385d108ad168e0528ca88ad303640544567846a3d8a04dc09d0136174a2a4c2bd005d12f62f28423086512ce365912089530e141a09087219e439a1fbc37925010f960b381651f790f8e29a86cb06d20e7c8e786ab040215c21f0c26d07ab03447964327851e185a191c5f304cd0bbe25281a309510b8629885ef0ff1078e517898d1e522ab2090c2c121b903fe2ec926281f3075c73940d5898604a2066c7ad2649022e0a48317024d017e1e993450772113202ec0cd010201f40458495024203546e380ed1b120334040802b00be4d2c02e405f87f603fc75f405d81aa371c04580f91d7e1274762805f009203b46c480e300ba1c447fc933f1c6103e607c80cd00be03546e380ed1b1201740718711008e3a84114822b1d621adc76340f9819a0204015808b092a0fcc2ac805f01aa371c0768d8900fa01e402e80e3004603e476080bf1a6e04b405a830503f6042412e8ea10e3a1cf40fc40f9888634dc06a8dc701f23b1407a81a51bf1054e38b932a8117054c76180d51b8e03b46c480cd010200ac9a581531d86022c75f80ff00be03546e380ed1b12038c914417f8a4638c20a9c08b02a63afa07fc0cd010200ac07f8ec708064d2207fc02b01aa371c02d805f01da362407a8df9019a01e40718023045608c411b8ea11ce63ac416981531d8603fc08587230e361ce4980935f2656496a0a9c0d51726371a045c0d51b8e033403e80810056307c610808b07f60fdc1fe8ec31d7a3b1c90f84bc811703546e380ed1b1203340458ea104523ac41128e7305a6017c07a8df901020174015930b0e3a1c8c3cc873907be00441da817f03b1022e0a98eb100be03546e380ed1b1203d46fc80cd011608c4739930b019a022c1188e7301aa371c0768d8902a63ac4169808100561c7439187990e720f7c98083b502ff14ec1ea408b82a63ac40458d37019a01e401180b504ba017c06a8dc701da362402e80e31d8e156c1f2879b0f421c7c3a281f9067a041a0a9c08b1a6e008c0668079016a097402e822f046e39cc76381b90e8d03ee0cc8df8811703546e3804900be03b46c4803500ba038c045801107be1e6c3cc871f0dfe02ec05f8e311d82042407f85271d85022e024805f01aa371c0768d89006a03d46fc80cd00ba022c1f2855b1d8e08c411b8e731d6203ec7ff8723261503ee0668079004602e492d408b81aa371c07a8df9011601240768d89006a033404080e300561e6c00983b52691017e06a8dc701da362407a8df9019a01f403c808100ba008c02f813d02763b0c7588229172208bc11b8ea11d7e39cc76381b909ce125425b8ec501f6069469b40fb816a09743a340d581aa0334040849500fa03ec090c4e71d8503f607e922e81f70354250849f1d7e3b142248d37024237e49a68326810b021407d412181aa127c76284a11d7e112419140d581aa054c718852b1d9103fe0668081096503ee05c80a481ab054c7188ec101aa04dc0f140d581aa3af4066808100560f4a06ac0ff01f636240778df9008a0174071803901aa1cb4177811e81ff03ec6c481531c6203140bf40fb806a0114066805d005603ec39c80ff01aa3ffc75e84071d8e08ac11882371d4239cc75881b905a6076429d890c81ff054c71880c519924d0c07d879d0e8602fc69b805b019a01e402e8023024202d475d8ebf04ba09f4170933d1d4200440f940fb82a638c4396932901c6047c01a82ef1bf203f407d80fe85df0114066807900ba008c0d081211a6e3afc05a83f905de0b8207fc101022a03fc0a9832782e238c2170c11507ca4ce475090a10ab608dc7634153808a0454066807900ba038c0158133032a37e407e80fb01de362401a82e11d8203240a98fff0dfe1cb43cc811f033a4d347628ebb1a6e43b413e84491d42428475f8237064e0f92195c1b903e50c9e2ad8ec681ab00e41ff8ffe819b033407780ed1bf2371c06a91e085ef10640414279881e020a0a9c3f5080e0fe47638ebf183e30841ff84051d7a3b0c90f924f0ce104860d1933281ab060c066c05d01c6007c00b8d8901aa3b1c09080cd1d8610240a9827905ee051c1938ec101ba40d40418ebd081a12241958ebe864f054c17b8147019a3b0c6c4832709123af41f0804900863afc69b840b019e4c9a1f0cd8901c6054c0668ec302420354763840900ba09e401a8fff0e46041c165802903be39cc1698eb106063aea193c15305ee051c13c80d51d8e033476184090242362402e80e3003e005c38881090092010c00287231d7e34dc38d80cf0106102c75e934125d50bde0a98e3101ea37e476481990a163b1213cc0b702a6035476380cd1d86007c00b82f7064e09e475f80d51d8e033476184090242362407184131d7a0ed4987879907be033476182791d7e127476284451a6e02ec28a8e30864f3b0406480c525d638c213cc0b702a6035476380cd1d86007c00b82791d7a) (q (ReplayFast.packedGroup 6 0xda40ac834b069211bc18a831907162d0415d89c9015617fc574936b0fae3e5c13385f716a2415493392490c420bb41e04dc592ca25841d88e3d1b661e2427b81a71f2e2cbc13392490bee2d426dac6f9073d35f6119829e819b033437d4d219a4236dc0d38e4e9ae703d40454d4b9a82066c6e84d37867e28ea682cd371bb2067c6824d37833a066c6a54d039a06391c6da81a71a3d340e7fc8dd3033e340a68ecded1c8e068c6da44319aca35f40d38cf0819b033485683930c1610c42818f2688630e4c12291730c160d3c98984310a163fbc37b8eed02de1a9472084d1033a3742218c3931f7e46e470285170a020b24720812f032a3742066cfcb019a142c0be8fee86cf0d3c9898eb2819b3f2c0b2815905424ddc1b283670dd21b941c8851b0a46147c0bb817b1a6e38c47b78e3b1c7235cc65684891c6a4d1471b849d019a10c468e8e2f2626371c12a82fd26ce196c34484c916413476045938121da347269bcd371b8a022c0938eb700ee067c8768d349b8b3714680938121d9371e19f8a5a9a6f0e8c762819d033e371c69b812700ee43b268ecf6f1b66069c68e4d01a6e606740cf8d00a6ef3f2c9bb93838d4e4dee2819314a6ef0a849aa85031d9e1414268819d1b913f2e7e5850b1f7d3f2e9bb86e907224dec37382a10d96148c7e5937926264dbc15d8deb17be3dbc1b881a50346170468e8db31e5a480c03b8193021e049a7e5c3910d960d3c15d83710b82172c6878deb1ede06940d18d1d1f9636ca687cd0f032e06540cc8dcb1f9634ea687cdff033a067c6d18d0f1f973f2c8f1538180f201dc1aa536f874603ea6fbcdf71d6e4dbc0d28e2f1a6a4dfe0da8f2ca6fb15e430b537b87164c4c150834f0a464de69b78e2ea6270cfc9895377854237ec9bac5031d9e06649aa53739d6e34ec045819b1b95371675b819d1b894dc6122836e81f703ec762536f9bee066475b4b47968e15dc5a651b9872646e29b6cb4b26cf1a0c1e6936726d711dc9b5526f8bae49ba9b5c42309dd4da67728eb3074a3902939c5d70afe3a349398616a6cf4a342a153658116049c08882fc8ea71d4c1d74765867648443b283aa87730ee41eb536384660d529afc6830bae15fc23b83cd084614fc94684eea6b717cc30b535783b600ba090c38f02412f767cb85dd0be608ec3fb832317ba067c61645b79c7a2f740d285b70e0e099a8b5c1970332099c616916aa23f1b145e0934a86db447c1b653558a4638ca9a9d3450aa94d461a089f0a69f0d04506534d8d26135c35e47658eca1e1207cc38301f14d2e3ac84eea343052c09443c18d9614d4355860523420f042e95349846a0a9a4e3c2970516271a9a1c57916894d061a0833f13b54cfe23b84eea67b037c15343c18782120299cc4b5266f3e84269526da4da166c2a7533389ce052c0aa832ca663135c76e5329a532171c79353258bba096298cc02709012046362847710214c4e1a089d8a61f0d5417f530b89f620ba983c4f90db943d683d847909ea43d441f52ff9d26095467252f584061aac91a832f0aea0ce435d52eb8aea185a94fc2451f0d4a761479088a52f19f4940929d24e9433628090cca50315fc19352798d363cc47ad8fab0b5e3e8a121c24303fa072293bc5df0cfa150293ac57f1ec549c634786750f0a1e0c3808f3123f61b3a933d2710ba209241259266a4e30dc493181671fb2499e01783ef08990c9e2f98326a4c708040e44f638d2a3d8a92fc03f00e600f4038835505f147b68f682faa49f493c367525ba1121a3c1d0857f24af49c41df5253a4b20782844c5f10bae0efc2bf92669d8f0ddc0eb922d21123b1a384c7092459469e1c1828b0476425a7c9d1a70b8e3e4a928c37b0482421c927d00f1f4549361bd86cf105a3d6c34d8fa30b5e11c275fc82d0b5e3afa925c4f902c61b7c36e85af0b5a191c797524987e213fc2e690b31fb11d6e367875b0fc948ce1608370a1b7108c86d52318be617e4588522fa53e185a880c751107111c68808faa88df11bc238518fa4c6403c8c7522d855a0df493c52298afe4bd2907c33d0d2a1aea8e7c211241d046e022811aa2c714d48e74001808a00027a4c6cb22c51b8629886e08b9b14d47a4409d8b9a02722a4c5d90a913e262ec8f88801f0fec00740cd818a033290fc217260d0b8e0a682e28007012400151418d1e4502906c1412419429e36590a6a1570144855481586ee2052892c67f22490c9e2ec83268db70de436d431d9e560c722b6c3fb0ad9485e11b92488c8b16a432251c38d42470a3ecc4f90fb11dfe27c877ea09b1a0c8264fb18be63ec2905c5f11fb547ce09d930aa3df100c98c51838a66460a8f3c1390211455e2799156a03f13e480f50e78d22439a664c0d71991018611880608a8b106c2a251e1828a4cc2078c22b01e1458635293129d1b175c746515b829a492a890c5eb252d42ce355915aa14308b40f05075817e47ca829c0cb23dd41260a491e6903f1a5c40f480b844e202a40cc6a710313e061129274800f010c003440b88163e02821c4151a6540d635192309ef700fc7bd409d81fa02740b4502b86ee0a3c40a4ff9833606746a14f9f870a0a3c83c914a9f270e4494c4549a0923f6a15fc2bf0a913e268808fda9ef31df438284ee9ec70cfc35d4ec78cf641d2761c13d2451205682988149d7f) (ReplayFast.packedGroup 6 0x10843fb4753834a06643a9826697bb03ec76283af034a475c3c44bc18bb617cc12086c717820d7c3bd874f0fce1fdc992842d885a18623b2c24102c637ec3748dff0a460ef46f58755033e0c8a1f1c98b0be6177411d86f9215a0f8a2dbd243244e15421f1ca7f1316426455184770846140c88f916b0a4616da04ec0cd01390bb63499154813b0f8c04e40858fde177499285f30646095c042861703721c642bf873703b1027637c90ad02b21b2465787651546371c59e89bb15a60bb435385db0be6449c29986892306027407e877b02d21f9c01380950c32120422c850122551d960ac86f90eca1a2437c81590eca14cc8568caf213234dc211936b077a140c3eb87db0f0a40541d781ad224e2abc5ee898a9a6f42b40ac86c91a6e29fc4cb8ae50d4e177489385f3013a03f43bd81690fce182428180951f7218623b2c3bd100a1d944cb8ae515b617cc6e2c57f1f851d969b587650fb62a9c80a9126995f0eac657878515463d2c8934caf87560ef43c247a5805605a23b2d36b26be1f6c55789c5202a468a1f1c6f9215a1e9419c83a326aa0e5c15c876518420dd40ac83e30d1230ee0bb82fc8f4b1e94610c37915451e963b286f9215a05641f18503077a14cc34487850f4a3acc1d88ecf033a372407a81491f0a4c523d2c6c9072e1b941d880fd02d202546809373062e067c69a476586f229fa1f1c379154e4d7c55743bd9f923d2c9b5912714fd0bb65998b3d13762b4c2f9828f079a49ca066c2ed019a1be433c83e30512189c31683bd143e0d041c187a5237629c434a82ab0eca0eac0e581d70f0e2d2c3b787df0aa20c3435e86550cb6045408e84d5165e142c26647a5943e05641c1834116822ba49b590770fb50ef61768245057643940ac82bb019a1be417683e30c4e1804122896512c21b2c1c5816502ce04847de8b4114e2174c19f8dc50cf20e2c0908a710d2a108423b84ef0faa1f7c35e84d7165e1354122917304de0aec045896512c22ba42f4850b09960ef401781c90396076c9b6475f8b7e18da1f1c0cd0df22d0406686f905da1e9450f8e051c6e308406686f905da091430083410cf20f8c8dd8a7118760aac34a847715d2108c3af8523195e142c9bc4caf8682142c28f81910c6e32bc2ba8251241e4a949084caf99ae0664657475f8d8a2f143af4c3b92ca25843658c3924b23f841b84c218cf20f8c23b86c506821804122896512c21b2c0b281671f7a174c7df8365050207a46108a7103fa3f62610c3410d2a0aac61d8c209f7f180412286cb12ca059c4b081651f7a174c210815908ee1b1433c8121186e29c41e087d509dd0f8e2ea85eb15d22d2c0eb83cd07c6150c0ac87ed23761dac9088a709c6f287c300824512ca2584365834f23760e3c0ac816502ce0a047de8b4103fa3f6457485d30bd217ac1f18e3583ae2d2a702c383143d1e9606686f905da091415d838b06e204840ac8a7116820cfc3d28e0508ee17542f583e315d22d2c21183cd09de1f5c3ed87a70f1610dc12883aa8f4b033437c82ed0716091415d837102b22d0470284770baa17ac1f18ae91696095421183cd0f4a13ba702c0cd05da180412286cb0df225941c582bb06e2059c4b081651f7a174c2108b4108ee048453881590cf2147c31b85751ec620747e484ee87c717ac9b68ae887831a548cb42ed85da03341e08759200e187431383e30df2272411d8a1f07060a2c1a086cb07561e243c2874f1f92469c5a585331c6a38141ea8d41032e069472085171dd938d629986f90c6218b430e862723d62ba45a085e91efe095c27981cb089e38c69a285528783033437c82ed143e272433c838305160d041d587890f0e1d3c3ef91a7169617ac1e0846b0bfe18da1f1c0cd0df227241768a1f07060a2c1a0867912ca25840b281671f7a0eac3c487870e9e1f7c23585ff234e2d2c2f583c10c6e1d6439c83e3200e35042858ee51dda05bc0cf8e40878315d42c483c09b6b1aa482a475980fa01dc14f42ed857603341c58759228e0dc42e085c70b96174417691eb0c6236d26fbc0d701510bb61c582bb0eb20dc412585cb0b8e170406686f924b225944b082ed1c62043c01780cd0df22724145895f0c1e1b2c285851b0a46147c0c68df726de38ec6568345068e38e426b80c51e8e2cbc1f68e369c630e2c15d83710b8e170417c82fd0d12494c1188e2f88d618da3acc2ed1c5d0f8e4e4823b0c5a18743138159168242544b289610d960da41f185d316a22ba421085310bee17a43ac936a9c5f03341c586f916820aec6e2cae902b217a40bb82f905fa072c344936c87831aec3488b5085db033437c89c905da0a2c4b2896122e6451c2e385d10492092c5a08165005e11ac1e087391b6b142c22943c188d61be41e0851109fe3b34687c4d7165d0f062268ecf07da13dc59742ed819a1be44e4828b05da148c1c582bb06e217442e585c70b821be44b089651b6a0d2c1a4846f062e1b2c28583c123d6114a1e0cd0f063338f46f581a31b650bb606686f916822724145833902b22ba49b587db0f160ec40d6850b0d96033437c896512c242545a084771b6a0da40b281671f7a0f0418b89c904760a2c19c82ed06310f060ac86f9139208ec313861d0c5a174c8fa842116a214c42fb84ef15d21f5c2f487f6863334046e242ed8df225940b3896102ca))))) (q (q (q (ReplayFast.packedGroup 6 0x171c0ac8ff908ee13bc27585ad09e64ca437b897d0d4a0cfc79389af05160b827fcc2a11fc23aea4b7c28b12dd3f8614589b899030e444be833f072644a441688391fda1e2c1c383ab075a0a2c4dc82b1132928a634a82ab077925fe1d886e58332065c27485b504cd0ac69b581991efd021602e80850dca0ac2373c1c1040d157e2f785790d22157a372c6e5067e44a441a8503144e1a9c3f3897f06a22a7c4c286030ec91b968948835067e140c3f3897f0dca1b9c81a8a5706a226da373c393072225ea372c6e5206a4e0c52b46e58dca1b9c1c8876514ad25fe2f7897e85633fe402e41f5861a0c3c1588047190207d221ac45d018218642d6843493cb039c08349dd806a00e424842698c061a8c134857085c320e43c588351f2e0b824c3c5790d221aea4b3c983233a261a170c3b1033e099a042c05d0cfe176436688390f1602144ee900914522794170867f0bb21b344168fed1efe13cc1a8896693cb19fc2ec86cd10721e2c4168fed13c928a602e8fe101f628a284cc39126f528a633f85d914521b3283bc2c1072246949674fe1a0ee01727e5c579064d277633f85d90d9a20e43c5882d1fda4dac7f08a2901f60b8617089dc945320e43c589cd05c30d047e540fb87224e0a042c085201203ec17083e30cfe176436688390f1620b47f68a211efe0e1c14b8a2892ff15e47e142e18cfe176436688350fce1d3c41686c105c21a9c83b897f070e0a5c9408327047629e42ba857904ae1a2453d81cb0c064d4c2b750778cfe1764366882d1fda3dfc14b8387107240763c58a2983320eba170ca2112ea108c11d82e11452180c351876481f705641c582bb228e46e437482a102b219fc2ec86cd10721e2c1c3829701f60eba804c33f1ff319fc7f7c5d90d9a20e43c58fca92ef1a247a44085859619fc2ec86cd105a3fb441a87e71f2e1d3c23b936b09de13ac2da85ad09e63f844bb8a2106a20e1c14b8fc312fe1614042497787163fbc15089771bf30e449944977871617644bb8387052e095c9408df9039628dc0bb86891ea93f8641c878b067e3f2e1c3927a93cb28844e589e51efd259e33f85d90d9a20e43c5882d1fda20d43f38f7f12ce27961c2834103320eb24b3c967064e15d42bc84f713c93efe1a083aa93cb27848ce89e484870b0c1214fbd82c64dac80e91bc8c230f34341852f0846176c82887a70fee40a4308843286bf09041af47538bc614fa066c1950619017602e80cd15660de43a98b408f531ea48da41578696044409181568ea708fc3a94fb99fda3d6c7b347538ea62ba269bc6791a6d3e660cb83ae9edf48d459d4f278cf24d32767c47522a50fde33c83f69d9b0f347464eb38d261aea758c73d03e538de101832e9bd71aac10183329b93490c17f83c5020212426e3c60d089934de3498f989a031d3c12c47e98bba075c2bf926f0a8219243f44c2d8ef213bc5eec5b1102520462ca93628ecb17cc7cb87e70fde1d947e1475784ca1d5c2af476583d2450a288c1e906720cba1fbc5310d2220421b3c6030d4615c20bfc4d70919027611c87f680bb033404e838d07ee017436382ad06ee48b41a086f90ef23d6c3c183ab215a34dc1a0834f186e0ef434a829714d901761fb8341071a0e0c02e817f02b21be455782970542262c28185f304762f7202ec3f707060d0402e817f8df22abc14b838d07561e1c3ef817f06a20e5428890091dc905fe1a78a2d0eca3ac202ec6f9155e0a5c1c682a11bf23aec758836700ba14440bf91e5062e43b468043f7871a1be450d89e7052e0fdc4ec8c2d02c6282a616c6f914360a5c11f85dd06f2449c3bd8f5b0e9e3e5c3c1825904ae0ebc05081cb185a34de285835099bf03bc0894c2d94360a844b88ebb06461ba40cf8cde904f1b1c3ea87db102640542d98362877b19e49504367872e0d9a04ec0cd013a1be415083e305121be41de8aaf07ee25f21dec6f9077a0a241fb8dc914b50ef61508289145a0cfc3b2881d104e1e2c1d88aa31f9229fc7bf819907791d9634a833f0cf2182c7b186bd0aea15e426b8aab15321a8c2b8850104de1bda04ecc2d013a03343b283e30df234da6d9c19d075934de69b8a3b06f208fc3a98a5a9a6f371c5e0c29707ed1d9630583e30eca2a8a288c6e90a22140476684d715311d96516833f0df22abc14b87650a661a245e0850b1a6e1b2437b852326f232bc930808a995f32bc6e581951edd32be0d181991b652f0614b8679077a142c40e8dff1ec613dc2ba8579178130b604e80cd18591d965578a2d14fe1d945534c2d8df230b46e38297195d371e5728d3b167932be616815907c637246e38c21195d37261fb8a3b1a770de411f87529a6f1a943728a9909ee3b3a616ca7f0df22abc0ac86c915464d7c55385330d1230b451686a706a2460c07e8501263205a2616c15914fe4dac3ea87df0df22abc33c833f0d2a3d8c35e85750af2135c5e0caab233a2a623b2c679079a49d49358e8c87c7140c1a8c60b072a3c9a04ec0cd013a0d4437c8aaf138a09041bc8b3d0ea62b921a8c3e306a2265c1bc823f13761d4e23b816308463de479b435186a20f8a383c1e90ae10d462f982410d8e1be4856876515a630842ed8bc10a061d4c6168d371a76099c90187550e0e333c1a8880d085934de3a98ecf0dce30b40558197075e3dbc3c4852b08a6) (ReplayFast.packedGroup 6 0x1e6602e867f09fa002a359c58924691abe29891888aa317ac31b8f510aa11a8626b8d37195e122a2e6c57715c511963dc867f0d8214bc81483cd10261abc24542b7a26226f212cc8332195021635690a680230a2c7f386e5033246ba005c0030df20174232800b00222a049a8867f13e20e1436888390f160eac145916f13310046005846500ba000c37c867f0bca1b3441c878b00222a945068385010906fe0a49006810b4d3c1d5828b22de26f2008c05d0cfe000c37c85e50d9a20e43c5882d1fda002c00889e9070a06fa008c00b08ca017400186f90cfe1794366882d1fda4dac0ac8387237620e43c58085068200444b941bf86820212008c2b11fcd002e23282b9060a017400186f900222a0456a838b024211dc4cc8387051608ec2f3867f219620d43a782570396096441c878b10661ee447088dd05961b047f383ab0182086c19c834705f60be4344810115ba1244246852f039e1004359870f0e16204c38c800b0e25004602e867f00061be42f286cd10721e2c41987b9106a1d3c828846505720044552838b024226f41c3823b0516095c1d581cb06720bec17c868902022cd481483cd0d6e124a008c05d0cfe000c37c85e50d9a20e43c5882d1fda119418286a10b9a02141a28347117a19fc2f286cd10661ee423b89dd105a3fb49b58f7f10721e2c3ef88350fea414416586c10562057427b83af08d617fc14a88950aea40a45548589155a14c434886b91026137438686ff056e1e6400881bf07be15822e6c67f0bca1b344168fed26d6056441c878b0d960e2c8a38ea3237649642e085c70ba2092c7bf84f3056213dc1d7900313660a2443488670d5a429423585cd08a6113405a83e7230618dc5e2c0790b3122563d39051051218dc2f58aa922ee0f3412891b488cb000c37c84652682017433f86c1070e1b44419882d10721dbc7f6878b075a225456a8a3d13e21a5451482ab0b620c340ca933e912b017400186f9268219fc36888390f160eb44168fed069e22541588a5c912b017433f86d110721e2c1d688330ede000c37c86c1112a283434a8a2905560c3461b819502fa2f1244ac05d0cfe225436845a385162662232c05d00061be433f8465154a2a0451785e5067e1b3441688391fda1e2c1c3808488cb017400186f90c1e19fc15d838b0d421b44419882d10721f7c7f6878b19ba2b5451e88dd11c211dc19f86951ec60eb41d586bd0812031c11084df0e1e1c643d7846506da05640b2846b09de45fc7828ee7084e06740bd808b0b45337602e85e50cfe000c37c86a10da220e43c5882d1fda20cc3ef883520a20e2c15d836d02b24dac52e833f1ec60eac793857505122c7414589bd0c02147c0bd86370bd62cd48bb83cd21ce094466e8b3b268a4a6a7b0cf9b14dd1a861c3805c8b430dec36082af0d4216847b086ce89fb0dec27e4f99937a080c59d4eb18c0a15ba751c2bb21c937ee203870e995f15d41e2854e937313dc54d492186763fba44ac8390f1620b47f6808585620eb2001c6fb00ba021400185030fba22541a8892113711c96392810692430dec120867f0da220b47ad835b0ca20d7c3ee889506a20a8433f86d110661ee44ee88390f1624847f08fe7075606641a2851b0a3e3b749068ed8912b0dec33f86d1053225f23eec37b0e8319fc27ec4fd0da11cbe19d82da89fb06a4416429986f6280a11cc5752469000e11c86a726f608e4042805d0dd20e54150839506f619fc2ec86cf10661dbc4168f5b10721e2c4b780030ab20a641bd85d90d9e20e43c5882d1eb620d43a7823f052e449c7f7932506b60ebc0af83450182029415981ad03321c646578741064a07dc75142998cfe0dec2ec86cf105a06a441a839520a23b341bd85d90d9e20d47cb882d1eb620e43c58c810e9e26d411f8297224e3fbc916825706b60ebc0ac833912da072c154936f0d122252001c67f06f61764367882d035220d47cb8f5b10721e2c64088330ede25bc00189b683533d6c7f6837b1ecd003e02780510ae5000e1bd867f0bb21b3c41a882d0e5e20cc3ef87e70fea17bc2bc8691130e15747db86151a6e1ae41a2834705320e9c22c83fb07b6003c00187dd09fa06a4055844e99030a3c2f9835f1f324772515c1bf1d6224321e5c5ef26f908e602e808504720f2c33f837b0bb21b3c41a90511d9a08e4501837b0bb21b3c4168f5b106a1d3c52a823f052e3fbc916835b04ae0ce44e982a903961a2417d8895831e0bfa1e5c67f06f617643678a0310721e2c4168f5b106a1d3c8288895113208fc14b91271fde4c94916835b075e095c0af8345068e030415980a50e321cdc38781d907963a32501c8390f1620b47ad88330ede25be19f8695055e44dc066c0cd075908e633f837b0bb21b3c7dc882c810b021402e8239140628ac55086a726f619fc86588390f1620b47f68395131225bc8014a03867e2a8433f90cb10721e2c4168fed070e0eb44b7c2b114f908e6042823900b90b8619f8f26847332041c38239225220e43c5882d1fda20cc3ef82e122c225bc23b8dfb06820cfc501897d09ee46ec0ac84ea9bf745843ef8f27075a0ac4564496f94122c6437bc3411e4d0b8689488390f1620cc3ef82a105c20d044b78ebb26ea05f46fd42e19e4e0eac1458505135d08e6894882d1fda20cc3ef82bb22e6451c1c590dd0472)) (q (ReplayFast.packedGroup 6 0x1c1495253cba4ee411c53753c98802101425e53c781ca1c429ded3c527793e8e1bd8fa2a78b19d414c53c388461fda8c2c675125a20747d1cf4b0e0246147d153c189aa24b2399c2110e654e2629993889fbb1b2c7ee512b8bd644aa8e0c6832381158e34b8562a77f19fc86250298d0640a2931c2c324c546662f1919888ab0ce422a50ef8cee43ba9decdc9185a2c4a935d26b21cd4eee09c87109ea31a8c7a853b98a021a943794f7782b2064a379c6ef1eee1bca9a9cf8126a54ede1379136886b031c21a46a18f721f7c35053b58b12154a7f8c6f91fe14ece219939988b214b27f8c5011fe143de7a5907184820d6a7f3c37b21ee1b42616cc2d0cf20a646e480030cf22d0484e929116362ce48ff84d70a623f9a616c6790d2a11dc61650198d524e626e4c33f1b92406434a82af20e20de43bc8f5b0ede1e0c6d9830ca763411c3664dc99b9220fa9d7c37705b146567a58fc923294eb608e8af2a75717fc228512b8bf644aa8fdc81d10361c0479891fa9fbf17fc7ef5195a32a13c29d4d19d159d483e33d920ea74f1b1c11f85dd0fed4abe33b92aea74b1f7c32953a3823a2c6a9d0d2031bee10ac229524b8cee17842a0501f89f2407c2764f4d8fa63d34925539f89f62c6a9cec33f06194e6e80a88470efa1c1423c84f50db216b42784a458ba20a0a085ca4502151cce0dc873303b14dce9b98af8a7330fc4269539781961c2a929c2af24a54e5635486070ae11a8633c86a0a1af3dd427b90d70f8116de2f586890b6d44f675084709f6315e40f88fb09eeb1a5426b84f7227925de15d8976985b0abc3628163104e30b47ba50df89ee42e486f913ca71703dc0974e8d8cf20f34746536fa71613ec3e1936e9f1317c47c447078c061a8c38353938ece0b629c8c5fb094905fe33c817e978b01ec5e2538f8bb21b329c6c0d31e59472e8e58832a71713ec8e141dd83ba1eb2964c75d25914a9e1c484708a9317c42a44f759eea0d8a86cc23f07024dd4807835a9d1b15fc9538e8c9ebf19e486c482183e2157a2d8c5b50b623d7c4104827855e058c413507b8af215727acc68f1fe920064008f5920f54e2629a859319313ac63558eb08d4311d435053878bf61aac25250fb89f643ea950c5f925414e1640987d509d14e0e7ad87e29a8f067c6a3537d907e3d2c916537982c63cdc3be90150e0a20e436785a5267d153e2f5854e83fb07f419751fba3f61b32951cf311eb64a8a9bbc32f03d2441e2bb881ea20b467488292b28ac717d42b144a58d26135c23a87c30fbe12948838d36a6eb0e048c5537393663d8a9b7c8410fc939be1d18e690d6e39ba9b6c0d321d94d6e36d8748a6af135c734535586821a3c8d247c79eb6449a3b9c7730f8d16de61b85b6a6a3104c226534f8d1e489a9a6c5f922d94ca601f803d060149362f3924ca14f3f8c853531987e21aa43029020a5374a6c98353158bf211c2952c83721893af62fd8ebc8ff714c42fb81f10ff5464e23b86c5106620b44098fed0552464c9b54fc79f8e3dfa950cfab253720fc7e484f91efd4a562c4919ca4f711dc937527389ea430a75ec5891d7a153a937c16309f246442755267a50e0f642098632a4b308cc897515f9f92457a2d9c6c30b65494e750924c85330dec14c4fa98bba3ea2924c4f50f75446627a9118a44f17e47d551f9905a3cc41df51f58d5641528ebce691bca065470c477782c613e43bb51af8be2176423851a5870620aa3a5c383234e0a2c3a551a3852e42228cbc163224d191634786c30c89194e3bc91968b6716cc3298813202a465e42092a287ef3f441fb883e8c8b0d041568377232e0ef42d9c5b30c89465e1bb83410ef21e1c42091bd075a06648d85189871604828c1cd4f033e39427eec6011fb945de7888f0b0912366a8b6c5e722d70e1c23851538d1e450e27c87baa26f089c14f5131834a353a815c3bd10653e4e1c58f92988b3114815512b8b1218da88fc2bb07163fe286ecfe32195429e1c391309f07045419c8f82a05740ac496504d86f20d6a3f4c3410fd140ae3ae881a9ff30e4c86e475d8d2a1d727f3c6c7055e1a548fc892c82230ae4088834b05f93d46301856e9e0b0a3c9ad4dc99e9641c26a5c805100620347a5906519031e2c6404d01868240aa66ec16326d532be14585f30c3130de020803f0aad1fa61c187e888fb14cc23e45b7a6ae16da23ec4b3057611f47a485b702ce076c8524a0387263b924d9c575233924b634a916c917b11dc82648959a9639023ccc067005d0a6614c86d082ff11d40bf42ed88ea0bb21e3c5751a6d098e1228ea280bb179c865828b0476340441a400b9eb648b2001c05d00160dec00186f90cfe1b444168f5b0f32098c9168a0c84cf40a41e6929484c7017400186f90f322b54498892d0cfe002c1bd86d1105a3d6c41a905104c618048388a5d0572099c44a8b350d1208fc16585e50cfe0dec368882d1eb620cc3ef87b9106a1d3c3ff835b02be056c3288649056622f42ba86bb0d720ce41a3834509ba37240e5825704b6030c385871f0026041c1e38490917b08fc2f2837b08d6154244ad0290aea15dc7b742678c4217ac91a8b3521b22cea131c67f06f61b4441c878b105a3d6c41a8f9706b226f4120835f14060d6c52e82a90516400c0cb83ab04ce0e7413183390bee07a459d86ab065d) (ReplayFast.packedGroup 6 0x2ba26cd165210d02be0578a8d06f23d3457e44258be23f12174c09d0bc61a3c16586730caa17e411d8703202607a405690550aea16342c58f630d761ae43a98541214e050c1a284010e1902be95d88f70d1e027429786730caa46c4421884120a23e5c3fa876f0f861f7c99b8a4705d226942fc929d161e4ddc58585fb0bc63cfc11d8703202607a405780ad20aa15cc2ba83db07e22bf435d86b90a822bcc212834509b2073c23c811b09554dde04e82e9134a4a74587868f0aee17e429785e31e7e08ec2109013015617fc23586e085d3027432e865502420bcc1c782e926ee2c2a99bc68f013a19cc32a9275067e3d8c58790e70aea2c2c82a919d03d24eb418752bf8be217e44d152bba36220fc3808a9ca4a71a3c7ac91d5255d49261bd9086953f16d454f51f79fa229ea8e7d01907e2445c85981251fb146a679c87052351464e34c9226a2271b7c36e85af23ed3da627586511ed1441632a90fd8df242d282bc6f920ad437637c8ff2a17311dc1e68490a14f1d1439d91ce9f37196c32a933709913e4e4168f310dbd3a4e2f893d49c6f1a6492443239fd60c8a2b7d0fd09550c8e30286890cb6195427f92b307e2138c859856e851b0a3419146d582c60dec36a4d9fa7c64312580c4f721712bb612a86ce95b740a482386ce953b19cc865499f8d36450a392c6d727e90ad634d9252813b1a2404e867315b60ad44cf872514862a1e19f8a79a14e432a392c689013a1c945438a79160e0e4415a899f15b60e2c7c9838705163aec37c82a094f3027434482b5133e2b6c33994008e4b1c9404e868902c62bda392c09d0d122b6c15a899f0e4a0d7e1bd835f201e1b4a392c5e715b50ad604e8689056a1c94583839527d91c9615a868915b602743398725150e0dec2f386d31faa20b45808f311e524c2c1f88aec8e4b1a3c15a868915b6027433982f327f22c0215ac689013a290c57b8689013a2b6c33982b5160e13e488987e4856b1a2404e8adb0ce6447c14c8a86813b29e44168f3110661f7c39282b50d1e2b6c04e8689244e1b742798a93261626aa549c6730cb644122b7c5730ade40840fd859c94f319cc8658ada8e4b2b6c339872521950bce1c7812105d20bca392c725056a1a3c04e86730cba20cc3ef8a79071e4bd253cc68915b6027415a88330fbe29e48a986070caa2a745498b14953b19cc32d92b32782295253cc8330c0e1a3c32a84f30f76129427f8b148e4b0ad4347872509e6459415a868f15b61c9427987bb0d124fdc54e4725813a0ad456d86890ce61c9486592350aea1a3c41987df1a6e450c7f58b148e4b2b6c15a809d0d1229e43928d9f10824c2a6cfc6550c0e2a4e27d84a494f30ad43478adb013a1a24339865b2566467453c84d50aea4afc9df42b5813a0ad4549800322292a4e28182b48e4b2a4c6168a4c85eb181495d42b58d120ad4532809d15b619cc19f8add277e20cc3ef8f631e4e15d48ce8b22856b2b6c33990dd0d122b6c33982b5137e0e1c17a460ba6d63e6c9df42f5a0062cd4368882d1fda0ac456e42b595b619cc865868915b60ad41c793ff15510bce32e86551c6d0ad63448adb00060ad4554838b070e3c2215ac00315b60b2c1bd8f0905d20bcc17a8eef1d26367c1a2834721b20acc15a872503b1027656d93fb27a21a2456d809d15520dec30582410ce64de459a409da7a21a243058b450bee1a442988adb0d8219cc865883507162cd456e85e5084602748c954018d1e4d329fec049008e158a9f9c3a10c2d124e01a803909254f4636b86f0a38f433c9df460b8d124ff430589bf0de3000c32a90b48c174ff430586f10006205a378d3fd27a22b6c2f38689238e5004554460ba7a24ff4344860b238e4fca305d3fd0caa182c00186f0a7a34ff456d86890ce619549e8940327ea4fcaa01cadb0d120e5455485e728032b6c1bd86890ce61b3c9ffc82d03522cd29e8c38f072629945a285310d2a09141c58b3527a22b729fecadb27f71a24339868f22861a3c59893f98bea45b29fbd37515b54b0693883ac8f7f1a442ec85792581157e2ec855f0f7e1b327c1c6730caa1f0c3ef84a71f061af2582c0cf01692b6e3448b050caa2b6c5a593f5800642d256dc6890d1e2c1456d929b166529e653c8c2d146d4fce5328c2d15514fc6581857716114fbe587857f16094fb632a937aa7d7268c88f8a8a955b11e40b184f095571b5c0014a9f849a10da53dca7b15552a567bf8705108a405a544cf7f251a470253dca7b15124efc4168fed153e3dfc27c84f7155a2a549f4c00321394f9e20783f2a107420c8d853e581b60a9a9f1cfb5195d4f8607a93df812a05a29eec4ff23c14cee20d933aa7b735840cd8de8a7b30d0433d86baa7af19047b153d58dbe20c441f43e787ce113a9e7d10d09d91e4e068879307a9396676f8d8b09123b4a628ce591cd212246bf4a2984b227fa085c13d01ce042a3d4d029079a1ea212cc003279e0c141a78c51067e313436083750cf24f545148258a7ab19e419f90cb105a3fb450681891c960ac44f853d3a2222072628c003279e0c141a78c51143d4ece26a8489276531461558375067e1a546288c4d077a1f540c48e4b15d20ac45a053cf80060c141a7833f1dd60e0c50f8305069e0cfc00193cea7a3464c9df53cf870e3baa9c9d39310654f3627b90bea54b))) (q (q (ReplayFast.packedGroup 6 0x40a2179c833277d03ae04e8673015e0bcc3d8846500220b2c0758575233a4f3457a40eb8b0616042ba8477277e43fc41987b913ba03ac8ce891488cb160c2bb858105962b8c4a8894d161a03ae1e684770bbe4efc3058835106641443d387b908ca12f48da90b9091603ac062813d21611ec604e8577015e2cec3d8801105e615d4057809d233a43fc58e47b1815e2bfa378c693149d16d65598c2d14e10bce32a809d015e15fc5a985750aee2d4482a85fb1626000c1798ae90c6618ec2df84e3233a114c59784f309ae1a4c3d844e381a209c489b42f3813a02bc2bf846b16a5004605782f315aa0bcc057801115022ba404e8a6f02c620b47f684e285e70bcc228c0af0de10bce55b86550c06003c1798833105a1f7c22888c309e613dc55a8fc524a61a5451842f3802229cc04e924905e511460088a73013a0bcc2ef86731eb63fb40b190110b6a13c432892ac85e702bc32a82f2802302bc32a801115d20bce9fa8abe802302bc33984511582241c56a8477219620d44168f971fda45d427182f300222662483c451015e2b540ac8451013a3d84271c0af11be238c560865b0caa45fc27984f7159a138c92982f488a302744838451147240d42798a6f105a3fb4549917e9473241c30180af0caa28e4377c50100061bba51cc3910726241c3398f830d26135c30180af013a19cc32a8a6f10661f7c252892d255e13cc51c80031fe53e0e4c88a871465114604e890708a20e4c1c88993146a0cfc94b8ad114de20cc3ef8f271fe22b0a228c9070c06027432a903509e629bc41984a508a1241e55b809d0ce6241c1c98391131e2a1c5184907a06a13cc537882d1fda241c549c159228d241e27584790a0a2ad2228c50115850ba62288fd0815f02bc27c8907015e13cc347809d0ce6196c32a82e9124e24ac27d8b1b24a6440c59c42e9a57617e42f68f83015e13ec339809d0bbe241c279865505d2003c5498feb246a15d41c38adb15850ba695d85f50b5a3e0c339809d220e177c48d891f070e432c9388835159e41443d383cd15b6470421b84330b02160c062825105d2412a549c9a910ae494a483cf9b0d1e241c94e9227107e1c0442087df015e13ec27c8f8309e62a4c58d93bf15853e6e483929d015e13e404e91a31f35241e05784fb09f213cc04e8673120e296c58d84e324b62ce294ec0af09f613e4279809d0ce6196c32a897b13520bd492d89b6920f02bc27984f909f63e0c339868f22da17d42f885ad013a177c94e83cd277e20d48fd90510f4e47048148437086600dc2c08583018a4cdc271890725c6292a99bc91f14ae4b8e82584df12594aee347867322d94a7656184e3159d43fe26b90fea4b715dc88452538cb60c8c23591cea3471a3c913883f0e0229ba7cdc0af09e61a3c04e86730cb6195459c84fb244e15dc7cd8b1aa24b2a8c6e48a5a88e30dec23850ff879a4efc87f9124a2134b8c7b15107a3f2496c84350a7a08e4efa7cdd0a7101d3e0e7c183871f3602747c185df015e1a3c3399087106620b43ef8f31244e267427a899b1f8a3f544d04f9b815e13cc347809d0ce6196c32a908b09c63e6c881c577101e3f44853c3db108213243ef91029f3713e457c44e38c1a1a2432d8655001e4acc1f8919d1fd6138c27285731f3608ac00b93270b3a11bc058844ea11713e427d8aea9f0702bc27c8afc9b8b17fc22648f78fce4fca38ac25b0186095a370c583043649da288cfed221113665368dc9155d11468458f5e85d30d1c1d540af89b2114405791b1107e3f248bf81591d46171c36b92bb0a223dfc8ba91bb08ee13a42d684210b6a19cc42087b913ba1f7c4218f9720a2027423588d9132e0ba48098ae1015615dc37044d988a24aec26c80af11ee20fc7e48f7f14fd14468d880af08a24aec26c809d0ce620fc7e4917f08ee13a42d685a50a5e1a3c3618841102603ac7bf87df10861f9c82882cb15ca15fc92986150c2e150426e80cb08be06ec3d792750e29114695d84d9013a19cc2288aa30a2246c44208f830fbe0bcc59e927514b5144695d84d91546114495d809d0ce646c44208f830fbe144499b9275169914468d888430fce0274288897d0be23712288d2bb013a0e3c28891a31699114695d809d0ce6197432a929d2362210c42087f50fbe429c59c857721ce441c7b1833903d2296c1978451071e26ea853d2bb236221043ef80af0d1e19549c890a6a66f15dc7b1529da576136455144518bf221043ef88430fea3e5c82892bb0d1e027429785e304763cfc2108929124a0ba48098b39015615dc2ae83db0bfe11ac2284f83813a4aec4dd929d167923de34793068fa726cc59c475382b245d21f6c3ed08991446805851110811366347809d06f213641bc8dc90ea63d3452d4753815e0de447b86d706b21d4c1ce87d30f2e027491a857520523d3456947d39f0602bc32d837911ee1f7c339868f013a15dc35c84d50fe617d42ae83db1a6e1b7441f8f4b0caa1f4c27f84c88fa71f4c58d4f8386f21a3c36e883f1e961f4c59c475386f223dc7c187530d1e14443bf8b388a231f7c3f9809d0cba1954883851121cd1d4e3478f83015e23dc3a9868f06f223dc3ef877f214f2c6c7e2c4ff15253e0e1bc88f70fbe17d434786730cba3d347c192f516713e0e2fc89ba91ef21048d8475389ae11d47c140afa576) (ReplayFast.packedGroup 6 0x16ec2e192fb0c6932162ba91a30b8616ec29a8c850c6a4bcc2ba85bb2346170c6428fd38c6a14cc92d4c85a5fa32148d185750b76170c3199185181214f463e84131a6532168d185750b76170c97e86330a6614d45a28fd3190a156c60d831518dd3f4e2998943127e037c11986610cda199c29a8659081a40c46c48fd321554bf629992fb24b541e614490cb070e41e297dc53525e7000c971c57716194af683c9086a5770f941b852b58a6614d45a5857716a1486e330866d0a6a14e4198880b243540ee271903aa55f0df460052ad84a22dca953d3b10a7d4a765cd84891849492e29985350b262d3e9258b4ea34714cc29a859323454a5e6048c3304a22dd2940cc09189e0b4c5d4527184563caa933c5330a6a01ec03c8596a42b000c58951a3969e468c90a525b80062c1a92bc17106e1494e6478bf4a49732642bf92498a6614d49a152158a6614d437d8c991812485463e853d26854856699841300f6020464682a70c2630ca8fcc66d0cb20bfc2998535193230246278ba905a644128e5c6610cda09cc138832e97c34bf45f18be107422f7a8d1cb4f0df6461414b8c32a30b14cc29c90a0a29f313c1d18bf6969f46148a78533169214d489e8b4ea30b14cc29a8592a29f000c588514789ee45428a2c0f525f544f62bb8c98987b12ec2264be7987a308c1d38be6a22318141f88e72a20f106c6a55105942615dc50c42858c020a12881c0db1af940be20c902e904b20944194e279c4e32dc1288e3e8f2316e43c8485d85160a5c42e50f9882e017a872d1cb0d9d42c61bd86d285cf0b9c1a650a78bca19d42bc92b52189426632a865b1fdd1efe33a87bea10315d42a74f9d8d223e72834c6030d46003a82ac06900da139a21dc5ff0b7e10ec319504d881e4bca72dce6b0ab6396a47bd0130cea17642f8868f077e495c47b8842a02717648fc86d28d130a3c3448caea02308ec809500f8d3641b27f7c04d00a2134a7e2c665267109b61368f2c9f8312742508de89f370e947844f8381da453a13cc05104f128e62fb8a388eeb0e0411f85f90ee93da634c939a9ec3179c9534f41816a43b48a246d9832e35421b1c4f508f24e6c8ca8363107e16bc36c481f9fa23f0440f46538ece194a766c40d07e53afe23a86990b653a361008e729aab11dc7a045438a861e5c41990869a9714d42998598956f4efc82391c0953b17642f88a93847e0e043bac7751526190c90a4a939f5618fc3ba4a878bb21b3a527c705108a1f6c80a9112947342040f8906904c9257e11881e0922b17ec29a85eb271a44aa483c01106020bf4117912e9047376c0cd8d4e8ff708ec14587fa900f09445ad47f1811e00ba3f0c23f20991f3632886470c820dec750913d1d7e1b3a3d8c011007e00f417f4713802249a408792131ea91b860088073007e00f4038930e8ae31a8c30185711ea11a2619a83ae8ae34d4c2b84673985a261204ec09d14a111465368c2d155d02766168a9880230044228809c8baf058c7b443c986f646121acd0f90eda1e14066c695055e0cfc0664323870e0eb204ec3c90022195404e90b50df22bea04ec09d06b2177c191837b0da620d43f39281079226740088503013a0d642ef832306f61b4c41987df0ce649d41e4835114810c8e1e4832315090f261e485d706b20c8c00886730caa260428190b506a21be451181bb15150f260b1809d07920d622ebc3590646004404e86730caa175c85a86f915164a0488888048baf02741ac85df0ac3058c1af43c987021ffc807908686b3004432a90fd06b226941918a8d013a1a2458793ef0bae3c141bc8d4a86b319540088323151a140c85a83510df2291c5e08b0e8647004404e8673223e0f241ac856107220c8c8654561a7da00421acc0110caa4dec008856106b24fac1e4867307222a1c4be4561a20a00421e4c0110caa43f404e8b0f0bae1a249f78011223e269433986551e0a201c3ef92752132291a191c57f106a20cc3f387df064e49d44bc40eba1963f8c80140afa7a63d8a008c0af002203ac56041bb867e3fba075c0eb103a1c0437040eb815e00440758af50dc220b47f68b0115fd03ae04e80af00222c4c2ef80eb0ce61b8441a90510fea492c29f83c901d619cc7b18495002202bc04e865b0caa13fc1918b0d0d22439c35c8345068e135427084c90f9a0f6c3a2856103760caa370c0af00222a745894323815e004448188ff09fe3f149298695149106ee2fb855c80230044057832309ae2cbc26f84dd09aa02740dd8b530bae257c4b180eb0ce6196c32a84ff256613245a883db0d2217bc2ae87f10fe61fd43f0880710463b342a086170c2a439c10d80cb1ef90c8e0578011013a06ec5a983230d2a1b82191c0af002202740dd8b5314e20c8c59786930dc10c8e0dd80af00222d4c04e832316a21a44370ce8d15d106ee3d880118d8203ac057809d059619cc32d865514de20d4419882d20a21fd43ef8fed205249dc69b801115aa2b3457184770d22439c35786b90dc206ec26a84ff09920f6c2ae85610b5a17dc18381f309de1cfc0b1815d0e251ec607580af013a197457490290fc63fb43d88b4126d633740ac90e515651ec60578b410b82171c34480af013a03ac574800324ce40a43f18fed079a196432b936b1efe33740d28ab320fe355412283d4897b1a4495e4465a14e)) (q (ReplayFast.packedGroup 6 0x4ef452448699152254c0f88868969314e429992131691325662f866d0cb20c048e98ba7091227fa5a4c6fb1691324e119933c990b355c5cb4b49981614cc64c8c7d181214f49248b4898574a746154c278b9619b495d4c0b8a6a017411b853323b216625faca3d158230b45404adba3324e0c916494d883a1cb24a0c5c30b7618d431c8547102b08dc883472d846a352a1a4c25518a9073e1a08814819f1c04843405d8692485402e81cf193101761a480cf00ba468c2998535046e1664396841d12824bb40c689c31625250611b91070b8616ec90a8638869301740e791a306920ce42998535128208dc88391f1070e302c2e185bb082a18e24a0c5c30b7625041198e2e928347c44a6472d8a6614d411b8bf486930d243968375039e017419c841519311cb60e7894c8693033c0c88348882b14cc29a800312810d2602e81cf234608dc19c85c30cda14cc2dd85350a72196486491070602072c850863900062c1c56d8b0c819f01742998539019e1cb41a481e100ba033c3968349039e14cc29a841523e2201c2cc9107082e309c5598ae906f231665b38c55085e3162613c5330a6a0e1c6008b6704a2307c605d2ed18c1201e5b98c0704aa317a20ac05d019e1cb40e7866d0cb20c04403851b0a6a196420a9217193110562998535082a4c8464c4807978e201a5fac4170b312f1e299853707ad201e1ba805d067214cc29a8807000648544a0cb07161a25048434807819e1cb402e8349039e201c8838c98900f32345ba8c7d100e270e6ae8ba88e5b01740e78bb721920e34396894d870e317a067c05d039e033c03d85330a6a47949908b7300f214cc29c81e1180e09541c58c5e819f45bc067805d0672073c8d185330a6a35f44e1828b129a26fa4e1c5c30a6616ec29a853918622d8411b927112be16642088417083a00cc0608c0b17fa0fd420d8c27184a30ac02382110c7230a41da81410e16000c21790d4929b178c4e489c3070e253256dd26b24ed25363698941a19e439a067c0cf237604840ba816f00ba073c299853517ea2d6c5cb82370b32105c20e841b17d6355c5f68807885e2b0239dcb5b17be09445ed40cf80ba172c33680cf06e205940b387990e7635f45ad8be304a62f7a39dc16502ce1e6402e91a30cda196488189410e76201c7b647998a7214dc0378798819f01748d185cb0cda0e2c4a6816f06e60c5c4a0806f00ce033a4a6c05d0716073c8648bf4819f1984335866d0cce19640c090a9019e25066be92cb0e75201e2998535007e0f94036932081b72f0c5e383a71779017606d894d12822f840e7866d0a66196464782ff100e02840bc805c89531a44254405d86ea0e348dd8adb00ba2d2c83789c880bb3d0c340883500ba41448cc89be95b7284c50f89730cfa0172403c9410cda196406d894d191e0bfc5f083750a6614d41c68c85100e2f7c5fe8b9b05a62f9c5098a19143e0d941c7908715b625cc41a81970bee3e5c8084c8f831e2f82403c3a7100e2f6a5dfc22b040d2b6e5df8bc304a22d624a6c0db039e468c56d894d17ea18b45fb494d929a0e8c625862d189d2b6e4a092f90cc219b432c8adb071a1ec417f8175021e062c85191cb20752b6e56d80db039e14cc29a8c8f192a0a7c03d85991925325611a8c9397aa2fd40cc8c990a163252647d2f90cc219b41b283e5065e01bc89b4adb86ea4be40e785cb0a660e3c8dd917307ca2584443893f11be1a042ef8adb11fd036e4a085350a72324c06d8227040e323c821816f2375410e3368659071a3f4e0c082fe991f468c64980db0a72486c98e8941039e172c336865905f64a643968387129b317c3168c608e5b14cc4a68a1e81b7324c06d894125f2073c8d186610cda0cbc7e9829f0cb2250433691a31926198419781cf25f2486c0a38fd30e5a0bec06d830504ba472c0908c8f010611bc8219079870e0de4559504387ea4b6c62f8c011872303c5c18c59083a00dc10d81b903e602fc62d873d02861bfa396c0db0cda19640c082ff0e5a0e327e9c1ad0b9619b42998073053608d41ce83e506e23a8c0c08cfb1426287c4b9867d01d5324e8d185bb0a4641fa647c961110e0e1c8024c85983a2ffc1288b6492a3086c10f8bfc929b2acc71a92ae9283073c8d185330a7246144af8c8f127b2fd439dc5c30b7618d429586368b070e1c02e41f78a6a14dc25d83f2839f15d48d181f7039e0bde2dd85c31fa50a761f2837283ef32140e785330aea07dc92d8f8c83ef14cc0e78535234615d4642921b168a15f42bd92b509aa052c0fb858320620a741c382f68b0714cc2e185bb0832496c31942f78a6a14cc5a289bf0bee0a2433a8941127a0a7c2f390cb047602dc83c8835068e0d043a78f970e1a095c7d3873b260107de14485350a662d143488675128224f48d1829b137e179c1c390cb00ba08ec2fb8835106603ac3a78f970fbe030412b8fa70d7a3cec980834723d1073e64292b523460c1429a85df0cfa4cdc1448577129a25442c08583230a44141ba86d3106a20e43a7878b05ee0a6c11389c300ba08ec12b92bd075e14f40e786b7068e0304386874503ee304c8218c1685ef14d48d18575190a4c3c99b92f9243646142e185bb25f618cc8fc8c9301be051417b51058cda14cc29a865905f644141a0838518714cde97991a2a61f15dc4a752f38aea) (q (ReplayFast.packedGroup 6 0x5242e585c305121cfc141812d0f32304c1098047006a14cc29a886917d604e420a4869829209942e585c305121cfc141812d0f32304c1098047006a198427f886918ee40dc09e84430e16101463a486989fe170c2e4852718791e6633080cb018e31d45f584450886149c81b473f8e7e02dc06180bd16d2476c5c3473f9826084c63282651826011c01a85330a6a1cfc20ac70b07ea105239fc5cb027a31dc98183971d460d3a395d32120bd14fe0a4936304cb099418b8c648a2b084c10b8c250a7e31ea20ac73f264231ea132c3051826011c39580350cc219b45d883370262039408f81b9184a084c20a8c790a2a09945c3819b17d514561328beb018e1c2c2228c75089221a220ac4950a6a14dc24f84a318ee4f9c63942658a26145463b8c75080a4e5a0dcc233037247445c341b98336069c5f58c790a2e31f2067cc7d019e04fc0a18beb0a5231da067c265082a033c10a9185008e300c97381b921c1105620a830506123e0c5d840cf8a6614d41fa8c7d019e1e645d88c7b20be222e1fe8c73087e110c63c81a7170d21a61fc8c72882b461419f84148f3314cc29a83f50e7e033c63d473f87ea1e641fe859783ee31ca20acba102764b8410a81e9008e300c0dc82d303e61cfc39e8735082a099429f86ff0b0231ea29fc5330a6a4bb463e452b8a5631f21f2c273073318c41504265816e0a54612826517d602ec0608c65170e2da41a6c27323b5099619c853304ca2e1c05f8c75195231ec35b852718ed0996299920316d2031463a8ca90a4e14ac7c640cf846a18b42cb40af874e3092053c0bb018e2dfa034c6171f6a2a1a02ec0031491007e053805d003e01a406780af18c2151c2998a650cda196453888690aea313c843883520a249dc0e58fd32681033e02e801f114a22a41ba80cf14e102be0348c61003e0174538806900ba007c29a8a6b0a66299489e8069249618bc2ba805d0a66007c532867d0bbe461410682891146229c0538c6f189e302460d9087191a086c0dc8835107241443c5853f075e0ffc09f80c90e1a1d140f9825d015e0e62130cb9d074e2e6a034c05d0a66007c5328a7104c215d41328375210e20d482892770396029c336865900d246644ed82ff0302323a034c62d00d10996130805d003e22a42998a65014e19b429c865912be0bec4ed83e520c5098602e8535003e29ac2998a650aee017400f8a7100ba007c2998a6504c20dd4843883520a249dc0e5818f00ba14cc53280a70cda196467d8f3513b502be1c580ae84c3017400f88a51152317c067c37b184e28ba057c1d713b5007e00f805d015e08348c280a70cda19646278c1b26820c2417f8f831775007e057801f05120dd4067826107561e1438080a7230a2ffc299838b14523d0c71a4261803e033c19d888a841b14d429c82270411033e0678003134e000c0578289003e0dd4299826113fe2c4c1068b0684c31bec00f80af230a029c336865905fe1ec400185330c5a098408781750316428c1a6906084c3250c4b288bf0cfa0a62106c33b257902be02e820d04ca09841cd801f015e222e1c58a2885ef1ec444342658aea21a417b86fa815f029c2998539059602bc5a581e504c902be05782cb10d2029c02e93410df6312c17bd2f305ed21a62e185bb0c6a2d3a057c5750d0202ba130c5c30b960a040108c6c841b033c00f820d071614cc4df80a70a7207941328972841b033c4e48533137e19f414c898c80d3499c9a440218a6a14e41158208803f007c62980a718720084034820d200a309a106c05d014e083461c8021110e309a106c66d187214d432c820c80d301741cd4021809a013c5db401f814e14cc1308869003e01a4010888b02262e62434c26107cb0e0c4438379184e27a2130c66d0b96033c130837100ba14d432c80a705f63dac2e18379131a461481e42618cb2029c3368c3a841b0bec17e8f6b1f062eda067c5350a72017412e820d019e0e6460881f116a214d402e853904ba08340678399182214cc0f88b4524a22d22067c26107ca461406781f10a6a14cc5a2866d0b960dc4053838b1432099619d81d717fd033e33685cb07ca0dc41ba8261051214d429c805d04ba08340538533181a0cec1c58a191426287c11d85f704ca033c3aa43e58a6a14e402e825d041a24f412e805d0a6a21a40f8894f07c9098612e80a700ba301c605839f17ce308c96a82611709302e02e825d0b9619b41cf8372980f14d429c805d04ba083449e4bb7975e0c246074b4994f607c44c645b58b6a2c4a053c0a700ba4904699493d873e3042403c2e5176d1e66201840918ed1056601930118250b9e29a853925b1029e05392fd05ce029c5a48c0b00ba170c2dd863526c605344e1834d8a6614d49718b0685cf2d24605805d0b8616ec0aa834d02aa170c2dd82e6869b4d8c31a40a79692302c02e85c30b763264053815505cf4d8c2928636814f017417391d9014d0b9e5a48c0b046630c41738c5f074a24f2173cc0b045230640238233186208bc603820f18f6324420080390a660b9c5d38489160e075c14a825102162dcc0bc8bd485cf08cc618822f180e062c95640a79816017420a814d05ce0d3462f803d0a7214cc0f080a701060e1c4b240a7821e1e640538806882b302c29c853303c2324464c8c7b06722e9c2448c9516260dd420a4953951e) (ReplayFast.packedGroup 6 0x4415c867506f600fc020823f219620cc41687df1eb60d6c32492f50d7623cc2ba857709f9143e772838d08e30ae43d8440da78a23e21e8c3d108e2103227ec55511dd1036206889100e201cc19f83550726005c0938dd1023a4584473447187a211c40be80031f99134e419918a88e30f44001882888ab228419e8880881b1a9c1608121072601c400b807307160d5c198916102510f468b788ff114a0f4412c43df914a23fc61688ba87a3229437093bd057622ea1ddd0cf0d7d09963418d62841b471c69b41f7879a3d1200ec20d010613cc1a8801d264e09940fb84f911fe13e4279835112c219fc1dd91bb09fa22ea1ddd16f02d107de2798351125e13ec4828351125e3fac48e85f50d2e249c33a83bb03ee22ca1ddc24525320dd42f38fd484cb083404184f306a20e3c13288b3125e13ec4828feb123a1a5c2fa8927069b0dec7d5883f0e024712143c01105724ca2132c20d010613e4279835111fe0d441c788bb050e0994443428780220ae499483750e822582132cfbd11bd08362798351009a012c0288f29041a113c7ae85bf04ca24cc471838f117e13dc0b189170d5a134c84c846b077649b44ae890326be250a132c04f009617442e28286841b0144794804b009a13cc3068f5d0e4e426c2df8289041a1ab426983bb09e64264028804b089e13e4235926d1246422448c420d89f613e448441f78bce11c2067c6a72169029e2f092cc80b737244ef4059818202ec02c8b6d16aa016c5ab8445033a2dc202dc0c100b2029c5b6841b16e602ec5aa83e516be110c5b5855b019e012c8a2805a819f00842998535007e24d429e8b5c80b7030402c8b5900b2030405d8b5516da11140cc8b7080b3032402c80a70b2e02dc1a68c6680b3099406785c30b92115c287803b04ca14e40538533214202ec5bd80cf00b201345c4802108362e3c29e805b016e19b432c8b8d08ce07dc5be822705ce020c5c0814508aa2dda0fbc021076a14f48f7879b0e6a1d8498083d1059612247c88b7680b302ec5c4846701762de401083b5014e106c5c7853d00b602dc299853500b22e347c784a107be2c7c487879b0ab61d845be83d1041a089c244921b010605345bb405981762de4010853d014e016405b85330a6a07dc5be91ef0ab61e8449b87451b1248845c041f7809e08346c4921a819f198433580cf087e07dc28c84cc83ef02ec05382650042106c5c785390a6642845bd853d081a07dc5c68b8f00421e64244818d16ed1e66299853508d648a4581426582f609921b1c69b055e0d8a132c0a7011a111413280b703322f2c251c2730169099605380b704c9106e20d84a284cb02d41398c68814f031c0538799019230a4132819d088a30ba132cbad04ca11145e18199185d20ee0608093237e4caa40ac3f91ffd06e606881b882a7054c385471181ce1c42010cbc700411fc629985350afe15e449b4799818e03045b0473f8092011c60a472b95561bea2cbc0c9171514fe6488bb9190514de29a8a0f0aee15fc50a452b8b8614cc2dd85350b261cb431c45158bc60e0441d44cf82624f1a251c5330a6a18bc83e42e786360b9a24ec475092110562ef867d1fa90fd633e85df254d0fae1f583f5093a127c5d943f598fe128c5da4303828e46b2132c04d01ea1452057cad302c629fa010c0211742063c0c68c55015e2da20c2c6610cd6013402884ce819f14d429b8ecc815f095412980ae804300840c28c41043e086c057cc25230a300a010c0af030a310409d80cf176203941328107082a0082132c185188214cc29c82cb04c90086072804518ea0614620813b006a14d429b871d0e461ca47ff83f520be0fe463983f3092a047c18283090042304a067c185188204ec02680cf0e460c0c60182d323e6041c5e780e30a2a2da412a817d18a9145629c853700761fc2181c185188204ec0678723020219b432c830305960bf408380e702fa2f3a067c0af082a033a1f2c22704e23caa067c035015e31d40678185188204ec7ff879f08c6010c5c3804718260a5c2718c24819f0fd420283f90b2e31da057c185188214ac5f580af07ca033c5c343e598fa0f94632434984e60a82067c52b17d6033c0cb8bce860714cc29c81e484cb0b4c0f28c02819f0c0c5b482651806033c1a442658a6614e40f281850cda040432c82fd019f033c1324303819e05b45f540cf830a310429a8539074e31f46328c250c62202c60980cf04ba0a82141c5e1251509960b78bea837309cc8764185830a30941328beb074a06e462a8b6902f2480c5e78197170d09960c28c250372061c5b441b98a6614e41289213180506160c28b6903722fac8c28515180506e629f8b8718ca06e40cb8bb11ae62f3a0c2c53f170e09940bc8bcf030a065c5f542658a7214cc8508c030a7e08cc14182650e3e04042e185cb0cda196462a830105aa37dc0478bcf01ce041c09c813117d62ec48818303050d14fe11991d118c914560c48348882b31d405f80c5170e480c5b4426584ca0a0e173831518c909966098283176204c428a8035008e105438582650a7e2da406180c1184a49645f5453f8076304c1418bb10262145401a8047082a1c2c080866b0cda31940dc8c25018e02f45f58b87009602340b692e4882b2ec41fa8415102a222c63d44158a6614d43954283850614fc612428384ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xec01f80410df23fc47418ef5189a33646ca890b119e0b34349842f1e7a3bec41987df102614642848f3b092e3c9200dc34100e601d437c8ff100364a442cc401b807a36540208ef500e2005c00d80750a1e139c1f98eff091204a477b88e68cbb01cc0388357003a005c00c803f0082218c41e893b0bd6143c2a98557040e25242ba86550cba1dc445083331fe204a241ec341003a218c039807106ae1f3a414c7df0cf60d0475947cf803a00fc14581d720b239c23d0c24d003a219c2ba857706ce216a3cdcec919a2095473d475d803a2172238c01d003201cc80d8367040a0c5423846e1848228e2325c685230116de2bf8ee28b0f00fc0208c370aaa175497544cf85aa0b4c66943d180223d52126c587099e0a2c2db868f244e211c3c5888107a20dd43a0882b049a22822dbd3550b0f007443184cf899e14562ec85f10cea1a3c8b544cf8b0e192c2f284cf003a1454370887310a60e2434793148a2b133c03281d1003a214c4778515115d01960328017002a006c2db46e18d0221ca325c4cf1185161e26788f48a1f17ac28744cf899e00742c3884d0d1e489c41f8701277e223a2c3c587003a19fc347875d05720a1c3d8837506721b84325475d8eba1b841c2879a8ebb0074427864510951b8634792270d8720fc380918a8b0f0b042c382870f620dd419c9129105a3cc434792270d85161e2c3801d10960d041c286c38d1e19fc00e864b90a217949df88330fbe1aec793857510aa46747ea885a8b0f44a44168f31269d143e01f80412769133e34d867f003a267c9a68856890719fc2f290d31efd028e1e680a288ab0ce495e4359a05a1b7a0e6c5f10c2d04ae2f88fc281473d0c8238f4480630114267401d8256028c33a8031003a07344488dc9115e1b844398f430712075c19e82ab2725073600e81cd00610076095807300e201bc03a8455003a1a3c8b2835888ab00c40518455090622349ba8835111e414487f84651ebe224c2ba919d1139120e22a803101461b8443681d7156e223a22ac0a3070e0cfc01880a30256421c41987df0d861a3c297840d0cea1aec87386bd1e4e15d422a88130552120c3d8887b090f467443b448380e201cc1aa445580e200f40208073090a120c1aa8d8c881b3d0c1c4833d055640aa1acc0a30bce19d4367837502420a1c3d040318256028c33a807100de01cc03a90cb105a3cc4018801d23610d4e2f58552806304ac0518675219620e43c588330fbe1dbc1c385e70d1e0974018835306b20cfc7b1892d0e823f541d684090282088414a858703ea1f3c022806286b300fc020889b113e17ac2a992430aea0d6435d435380e601c41aa812b014619d4865882d1e621b5c037860f0be20a5c90586fb054e1b6c75c888d0dc20d62126c33908e1028e05188d683a30e2c1e841cd8cee04ac347807300e201bc03a801d0a1e1b7442087df0d76439c2ba840c8147249c47c848709be137422a807300e201bc03a8353003a20a433c812b08ee108c7bf87d50e0a21147ac89570bd2028c1268255039a2204143838b149e22e20e6c305109204ac361825d006200fc02081d703a2073449d86ff0bd61acc39e8553129207cc2ba85f50c961aba243c07300e201bc03a8353003a20a447c867902561b0c0328017002a006c49384771efe22f43ea870512761ee4422848d1eb2255c2db86b31102252416686ae88ab01cc038806f00ea0d4c00e88f9007a00ec020845509ae244c27f8ca70912339a22ac07300e201bc03a8353003a00ec22a8ce90a1633aa22ac03b0a36141c676435391f219e4095868f0d8601c401e803b008201cc45084fd0dc222041a984550eba33546518b63090e1224964475d91f213f4370845500e601c41a98881114220a409586c3107a1d74217803d10d2363c28f8d9490d319e4243848918891d7633c86c3007a01046c68ef1187e0b54242875d0f0609443a0483d8082146c28c8ef5085e3bea414c8f900e200f401f804100e620f427e86e106a611544148d811cfa12242178e810a3239fa41ec8f900e201bc0398075003a20f4039807100de01d400e803f008221a474a850b1d3121a6434803d007e10bc44585091d3612246c1488b807a00fc74f84891b0921a601f80410a0e146474a842f1d3920f601e803b007e01046508cbf198612242838cc0905301c401d803f00e60d4c22a8cb88f433d0c367879b870221c23ccc04521a11b8615d86e08ec3075c9e54203a3760b047f582030d5620f23a0c33f07551cd62f585568e4f14bc81f46bf8bb21b4a2ebc5e521b517260d281a11b790f7e69481a319fd0f46143925e86b30cfc1a0886c825701c4037807300ea0f4409588ff07be22ec00e835906ea25848c5882d1fda175c497435986b20f4409583df11760a1c4438377110e01c4039835706823baa2cbc13f1b210bde44382b905ed0d66095800311fd04ae1e8812b002e00540b4412b87a20d642cb88af102e22440388017219a04ac473811d255623aa2cbc81700e201d486684e70b9230b42cb45c9911a22c434a84d71156437c4594597911a224c26b8e1902c6225a1acc3d100060d6227ec8a1185a22e2206d23511e50d66457840d072a224415786f911f223d41bd86751f4617641ac440d915e103444884fd0a1f0ce41a0847110e513f645788f906f601c4039850f06ae) (ReplayFast.packedGroup 6 0x4b3c1a8885b150621762ec87c786f6058c36987c71059216e54b89af02c6179c1af485989e6445436b80030df22c3c36b91150006180c9678a8d06a2445436b8003134a058c30186a70eca1dec8934857a0e2190c543484f82020ce417e46e786f6215a22bc2250dcd024604880a883f707ec2c691f4802b4674888822b04020fc43558605001e213c2649019024a052c3d4801508ad215e2ec86d310ab20d441688391f2e3d6c640478f8d8a4f0a24eca450f1d0bce33f849d0f720bca24ec039006a12723b4c76920a23d1221bc437128d214e23b89dc886f00cc01c838711a6179448d84230da63eec21b4015802a40ba428c015184d09e600a8278909f00548e7484d802a3f7a425c01512ed021600a808488fb005423e446f802a11ba15fc015057d212600a8d88907b00548b14815802a3d22409c01523bd202600a90a48fd3005485447cf802a428a3d8c01510111ea600a8fd88f4300547b9402f802a00ba041c01501051e0614589908ee733841288e8e8ee31dcc187475d9f262a1a3a1c5e51b3d10d62ed843485ef012417b47138d8a3552383c66f1f891bbe2d38a9e8d1700a438946898dae1bba32ec6952739195e33c8ece8c5f1a0c85c46118bc21ea22dbc4f72271157e33a855e8b3b17849b3400d826200322c3c0e725dd00f6215803c803b103c00e44a381a2128a101c38f04050cae108832a822300440884567802244b2259c0110965155600892688a1f004493f42fb80220bea180c01106010bf600882fc89fb004434542e38cae196432d865505c5125e00890ee84cf19dc133448780224d92238c69921f5115624a923685eb1aa417a444b855a4eba1e0c5eb1d790d5e33d87e886a719ec1e043358d8a1842198c67724e90c2e5088020802f005420e8235207100360728106800b10bc3a18719014a0014006801685ff00447c542f781922052177c42f00e10aa672a8f19033e354a14ec0150b960a72152c141027e1af2143cf7f251a40a2126c44b088e174a102c01105fd074625b913482a70524982922b024e04b42629260821b005499d40b38066054a04fc3ff0072032409f870a80eb0d040864073802a159c317859480e30304995406f806a00cc64f40658fbe1dbc34a833d241e0c2c2ba870680a73b1c583400b80161d8a020d23525c500fe72a83a71ddd00f612380b3013d00ee1c78601048a0a0200ec4bb00a600ac1f940198cfe434c99f4017807210bc1ff8780802b00740328015007e216200ac0170cfa00740328015109a01cc00c82050076213c3d08fa3103a3d8a00ac01700760074032884f06f600f400a82b90f620ce433a803f10b2421c419882d0fbe3d6c873885b008208fc1ad86490d7615d437c84708083005c01d801d00ca213c1bd801505721ec419c803f10b21d7495e403f802e00ec00e8065109e0dec00a803f0082490c2ea85eb0eba08fc037406580ca0a2c00b83870076005403888b5257a0ce43d882b9067e2232038c23b0516005c1c385e700df1b4c00a882d10723d6c3c5835b07560aa419c87b080cb019401f8041002a004492185eb0516005c1c385e7007622dc2f98587100a1c043694065807e010400a92430bd60a2c00b83870bce019403782990d9e227c41c82b90f1634c43d8406f8cea005a032c03f0082005400885550aea0a2c00b838700dd00f601d8017002a0044126801d007e010443388bb06f60a2c01e893f00ca15544ad857500df17cc2c392c3100a190c87b403d849a00ec45d801706f60054165803d08aa0bda01ec0170076093445d801d10ce4944452403b83a2005200bc015002200f401f9073002e13f447c4017802a0ae43d88339050e0dd400e886300220a2c01d89570be6005c2c38335075500ee126896100371be40674017803a218c147893b003a183c126806f00e601d42ce82a50b6e000c47c4015849a005c00a895b12c20074433801b051e0e148a5882d10723fb43c588df075e23fc158892e802b005400b875c802b005c1778957003a218c0378073054a006c038803d0076005401f8041016a140c1ab88d70682176c75b8e711b0e3ad46638d3505aa10bc0cf868885df006c00e806f00e6005c152824d00e20d5c17783411d72000c47a42ef80360e148a588390f163efa00dc24d110e140c177801b20450bbe126800310e5006e00b887d003a212c1268887003201cc03a86a30d4e081c43d859b1d5e21b200bc01b003a212c00b8871110219d401e803b071a179c075835f035a3dda00bc01b110219d400b824d110e0bbc41987df1ec621b437c881885df006c8658880859b06941af4017803622042ba82cd10f2177c12688870bfa00744258071003201cc2bb835710f61a8c1b38f51040a0f6c24b908706a620cc41686b10d6e1f0c7ad801710e20d7c838865105de121a00bc071002e0cc224bc01b070e22021a9c01b003a212c166887911020a2c95e401b849a0074038806f00e601d41ab801b10ce0d041a98575059a1f3c8184353849a25841c283410d02125c49f850f06a5125e1268341003a1f3c4334353849a25844a786910d76207438086d086630e4496782c101aa0cc2166c03f00820d4a00dc07300e20d5c32e83850036421c41a9051059a15d48cc42cd80360d0401f80410df23c0a00dc03f0082006c1a9801b06820e1434086c1007a)) (q (ReplayFast.packedGroup 6 0x372451d4b5f8cea467a5aec68f24ca1aea5acc6770d751c9e363872696af0e8c88586bc96ab19fc5434b4f8e024efa5a4c37915192d162fa8a938bce2a4a5a1d369074238ca06cc0d901212c7e2df85c50c712c2652e93bd15492c0e2e185bb0a5618ca56bc68f055a4e9479d4a9f82aa401a04dc9230f4a03d404d4a4f818e03046674a45a24a2d0220cc41d083218ea51cc02116e22fc45d28bd3191220ee217883a945f19ec33c89fc9433402c8898a7a942b012c028844e84030804017475f8bfe1d7c2264a11959e0f3459849738a7a1cca36cc6d91c211f4622784bb069109d62ec87d084d709ac13a85d2923b069469148939aa6377c0d08e128b931ea46e343df8b920f7c449819d1239103e4b98be886930d2420793da941f19d47db4005818a00123aec5f10eb927766828d2085eb005417a45978272165a2e4c1590b9110b62ed842c8d170e2c345411f8262047a38fc1390e3d0b9611782e4853b19b414e447d871611f2085c035021502ce06080b2937f1a04872499f8bde429a4bbcbf917b2066464b497398d606645e6403f807e3b424b0ccb104a2387a4aec5d103921ea2205d32308163d720e6cfad1f6607324adc95b0192031c76c495b9c7a032c72f491ba4660e7a489c0c90176356215ec22d057a079a309c6131bea36fc0d18e6c8c27244c0ca81991bd1103e0cf819d1a150d266df8e6d034e34b2054c0a90a36140c88a860f265e0d24040933c86930d2420740a98a3202a213dc27b1e5902a6281851b015248fc89a40a98a36140c88a860f1236146c28e85030102033c9b080a90c26255e0be88be929f030c0628eda922736c40ce8e1c8633244c18c48239046394246fc8df1dc5252632c866d0cd61fa246fcea50ab63b5245dc8df117523be10a8ea8917f22fc47749199caa42ec709426d888e09b245cc8b91232346c0cd8db09233065c0ca8d0a91eb35fc1d38d9485f323d470040a99ee238fa047c08f01510af617e82bd05f10afe15f82fc8103020448c494780f601dc273491b883a166c48cc07d09cd184e48c891b0c26244e489819d032a37fa4a1c235113908261928208927f15fc2bc8ad681f30e1c1bb80f9154d24d649f89351b2e0b4c744493b927635e249fc93505a20b3c6c1493d8af215fc5a1493b9c860b4c71149359cfe363c16a8ee69247009449148eb91d624d249bc7a9089923ae06388ea926b23ac06580c3196524be01a8037006632823d2c0270f49246e48d81950332379a48dcdaf033a386a207c44f081e246a493cb61183e09545fe4923805205a248cc919032a06646f0491d833e33f248dc6090853114c227842907e5246670a819d1b55240e022890291bf031c46f48bb9176237a489cda30332372a485c195033a3842482cdd30332369245dc0cb1175026e04d802e920701240238dc291ff472465548f99c7e34f40cd8dcc91eb38fc0ca8dcc91e7354c72a819b1bbd165e4548596916b03140648cb6916722d4459489d80962272477ce3f1d920e8c75c48eb91d603040648ccc91d732b40628e3891cf239c47580c5017e326a475ccb301723492473c0c1019202ec64e48b99bea34b40d08dbe886310c445c8cef033a33e246fd07520a634e246bc1b3036a020a034c5d90cea01a2469c1a31dc1038605880e0917f0a2445f48cf9baa38240d08d449187385c73181951bc522fe84f83a50742392a3cac1390f2922ee05e8d24836f06dc0f9411f81ca047a45cc19f033635aa3cac13d026236ea38fc133028235a2388c27d1f010f3e5d281991729027e38f809e8127155409340098272024c388872300121e541e746698cd2197c20e8411099122de75382131d7122d610b82231c5122ce71682151c9122c60a58278915f088c6fd4085858202121ddc675070a0d041dd86d28b930f7c2e48195033234221efc8af0b920f7a457cd0d1b42069c6f9479b8436087c73d400587fe00123b9c79b198a1dca455c503265d0d8e0b18fed1eb644cc79b4151802214d4355927c821b058c1b140dd82a2037408647758bce1dd2454c13d0282050c6ba48a7804602d2452c4090282015a2a5c54b1ef517260cb85c8914713d47bf48a199ae10bc77c489f9d22338c1288eca913b0344041489b8a964a221ecc40b26a20f62236c46d08ce020a44bc6830d0e284a2a0c6830a811da63b4864a80a727fc0298a8e912736b40cd8d1684f709ec21e85d291231a3c9ec42bd857a0782447c4d11bbd1fce6f490491e011abe235852c8abb088402b44998d261fcc3ef86af0aba126435c488d8cee1e5c3ef85410d76222e0e5833905f50cf619e86950d79221e7e78b1c91030f3486391c090fb1b149a5442d8be208fc14b83790db61a2490c8803085921ee34d837b055e49e4750882d216121c67bd88711ed521e61188237040921de5408aa90cfa42fa439c9b714ae45bc53d4727855a1c9a438c5890a9d0b9617281de90db032435e86b9054a40ca434c5ad0b524e12433c4f909d5216e15c82fa90b308b417d4689847e17c414b935b2649149642c852509ee2c9c3538b0b0c121a2242cc4f30d4e437427986a720462aac29284f306a22c244d086090dce4b3c53d452589e6216427b9069222a40d4292885a90c7108c96290c48a4b44441f8801508fe080419284cb0f52149488b485b8dae445400186f90c06) (ReplayFast.packedGroup 6 0x14e42c9895f0c720bec2859321082213248f08c1d06320e945f88bbd03462eaa002cb83000a214400f8021078a19b402c82fd230a306c5cc8c5b18b22e7c24489ea80b32e0c0028851003e002402c850b00421984335866d0cce14d432c8b9b230a06fc92a834f183614f426690ab060a316c5cf8c570ada2eba02cc5c30b7618cc01cc021078a270c5c49388803f19b42998539003e0bf40f287ac803f16ec2e180090c6e08bc07c8ad8801319b4299853912be0c048644005801246140be8ba31706008433685330a6a14e404f850b25da036c10282110df2007c1c6829d1016100c01c800504c100e60238c19181a1adc60b400580b22e8c1ff80210072018c38583cf0f661c5c17280050912321c1778bd0800b2e8c1ff8a39000a13ec27042e596de2dcc35b8b648423461433682050cc21bec150917d0719036e29a853300122e0c0be809f25da142c8c28ba300420b9c5fd80db042209865f68c3316b50846634810b83322f2a06dc2330cc219ac33686670cb2478c8e887e8813f46142e1866d0b76036c102809f0c6614da04fd1850a56104404f40dba30a2e8c108400982fa2e0c2e185bb16e2142c1728b97121e0ffc4a48951001219b410287cb0215002606d890f07fe00841e28261173a30ac6148b61085e0022172cb710b8616ec29c82e5175218dc39d86fb0dae000c0108b8919162e9c5b9883b17a92e26299853517112ea629985352642104496f4b978c6e1bec36b85330a6a494c0018b89a4522e225b8cb71100f201c94b4b83832206340bd8b970cda14cc29c90a1060221449018c1b17052e5e0c8818d02f6214433685330a72480c5c180f91836257c11782fc97072f8c5e48197170508461738021078a270c1084ad980420f14299853518b214f462f893f927e2b625c4c5330a6a4fc2002c021190e00145b74211804232345ba821100092dc62e185330b7614d431c85931f190fae1f588e896cf2dc412a8c048a7b0084600853d18bd100e2018223042e3032201cc4b042a3062059c02118be2d9c5e48403016521d660d8c608f5b249c60d8bde8e7f1eb45fb409f8e7e00845fb8c8d18122ea45eb8c4f0436027c8f9473f97120f9439f410b97de2e5c5de8c5510ea042a619cc5500092e7648783ff00420f1406d83a7173a311c621848900112f7e5b3825118011eb661983a518c108be01083c50b7614e411787ac921f01645f680cb17bd23a60108533119223a41e6890e8b97172c33683711f22306c60ecbe3179206545d74c1b870e481a108cc090422306a5ffcbe30282316a07cc66d060214cc1c39205169203e41d28c5492a330744a8821917fd2e26024804317112526299853912bd0ffe01083ff0802321a173c6610cce013c1f282e712912e8e5d192f698ab00841e28c84846308c417d4bdb97b62f8c12a8b5a983b254460e449d8c1a1272629c06d00d6352a622c22b066531062fe8c2e987b44846174447888e17fc22283e10c712e86461840523ad126e24d8a8c916f2e8445b4c2f8c76491c31c4b6396c62ba25fec6ad066509e613c84cc977f1a3c94986bc974b2ff4552413b8d2a04ea29bd389250214da535c5c120d523be2ff87910c711c7e11188ee8ad715ac5df413b8d2229aa09ac13b026904de38f8136826b04d46b348138996014440944b9868230ba257c4b9095d1e5601a80371ae104de3ca8ba5026e35923ccc0e50f3122a672e86b71cc1165e2cb88a9187930fe0228dc0987b391409d813f1af530ee34d90411fb530e600189fe986f08c40ef445188a22c3a47fc8ff193d30c62028056985f0cfc4e742d39b320b4c7454c27867e2742612c68f06820ab4951923a98474004799922693ab27e453d8c2d13a9278e4fa89e3185a274a19ec67b06791bde37b89f0983f000c57f4c15a44e3e547d34c138a6217dc3c74c1186820cfc4e94c0f82b2218a49bc003134d0fbe236893684031aac758922507de0802605c28b0476095a603c0031581300e5258c2d15d52ff66168a5c97f337245204beb867e28825f4d0f1130d2d1e04e8af2927b24f45a34be7851e176c2bc81cc851b090414643d98aea09da1dcc3b907b10fa62c583e897b319d435c43c98cea0f22303cdc913b1126e6e48a4687930abc24d83c88ae7181c0ff8572893716847d1849b0eda1972032c2ab00c90c1e4c3830709312f4e2bc8f62979f0cec7cf4bcd933e29ea5e3c705106e3cf22ebc6810bad2f0e420883f22be1c4a113c2272679127e7888ddb093e3c4a034c57900d115060e5854087d30fa47584bbb8e021ff25dcc245053d2ede05f8f7c976b405441c86be976732ec2178e868b8b16fc2e28632971b2e3475d443b88764eaa5d8cdef034636da5bbcb771ca52eb65bf8df0974b1c7c3ca8d7a9743085410f8ea493ef27dc8654b9b8cda461418044cf994a133c65d4b95a6e23d025c7c5670f4a0afa5c6ce8504a2336a5c5c5910b1e020a0e1c1c321412e1e21e86290c3e0f825c2c5bf0b8a18da5c0c2b905f92dde5bb890b921636a25bfc1a31b712df66fb802520490c8607b8321025d2d0e5a18e4c96f73e6c7684b799e260e947704b77832a37725b6c0c9018e3b5a0cdcd511bba066c72945498d0215223adc6750eb5150e2ef867d0a852dae33f89fe96d3004493e49f78cfe19f434089f694d330b45344b6394fe))) (q (q (ReplayFast.packedGroup 6 0x1eec34d8e9312f909362a48abd22ea05641ff4125822613e408981250fd225f434a929a824b0494211868f161e291c7ac833f108220fc9e7876f1f92056485b91750ca20d3c32e81951c9504960368faf0fca25f2089c53508ee09348b7811315d22b9c4cc867f0bb24e3c2f9828f106a20b47cb87e71fda32bc22c852d09e613fc8bf8acd0dca4d5a089c24d22de14d425284f30a5a11642eb8b5308ba27242ed8caf0d5a0a0c402846708862d2c7e4928f024604949b582b118a2044c0ac818f1095175e30582a1138e066471f44a5849a45bc29a8f7f0fae1f543f385d716a627242ed828f1e0a0f2c2ba8b510d5618148ce84a5165d175e85e8534849b14d41268ae9147a2b9c33f938f105a3fb42a384f309ee14b42eb8acc8a8f28f48bf815922ea0962126c535049a13cc296854714e211742ebc44304b23e0c1c5917521d6159a2a3c24d0a6a179427984230c164efc0ac8199106a184c73487a71f064ecc6bf424d8a6a42f453882590a6a42f45a98f7f0fb61e2c365838b22ea0aec0bb82fd07a20ce487581cb15122d2c14b881107622dec5bc8e5911f20da42a6824c8a6b2c4c5608b110a6a45bc4d392310cea151c3c987428a8f0a3c36c8a0f21822c342ba919d15e914d65888ac1162629242eb84f309ee14b457a8443022a151c1c585348a8f27fc2a38681247220cc0cc876f10c6191c8d545d79492201c4ff8547070a48e4419882d0bae06543b78fed2356191c85b4807884645d40ac84ed0e0a20dc3fe47f189f24f523f4cf7f0e0a21147ac47cfa1162bcc0368af08a6b2c4c5608b1111fa19d48628833105a1f7c7f68b0115ea100c58686a90f9626cc29a47cb80220aec259881508e6303a2aec4770be23a4c51d855d13dd152655f89eb157a152451847c596262b044ff8af50d020e248a347b397f22a12343c2971fc1008634382ab08ee00847e347ad94e64ef4518457fa57e43d2141c67908460f342bf828705061e4e27993988f1f29cc26b8a748e7f30b44e6464f8be6193a39dc5030a591cb681683be8c9f09048c3864f0f1d1c5e1558bc28db30a3c2bc8a0e888f43b41a444438996110c1a44005800a111a360c00526fd12be00284ae8d7f00145c340d9800a0362344c00516d1026e002809a84d700141354683800a4cd213dc00504f509b6002826c812300140484153800a054a126c00504990f8600283e08ce300143c9466d800a2132335c0051fb90f5600283d484ff001413f44b3800a12ca07ec00501f90c4600283108ccf001496944c7800a131a287c0050a1d19860028f528cb300148f5463f800a3cb2256c0050959174e00285d28c73001433845cb8f8a0b822e4cc031521170e57d8bd315f116ee0018a408b57049440945938022076c39a45338a6615f67e88a56882b2bdc20a8af88adf3ee4547456d89ae1efc9c78b3b1066181425287c30d56470c52e455d8d360aac5e18f648a8f4e3c8a58b6a8a7f17042e386328a7b4644276453987ca117229bcb3f09ee2cb229aca49241e27fa299c87b23ed14ae35d855d0d79136e34883450afa1aea22ecb2f09ee2d02201c675271e20cc3ef88350fce17643df855f133e0f2c4c380470426117420144cd8d260cfc08e856f061d13267e583070931106e5f4841a893319d49c788330fbe20d43f385d90d8217bc2bc87bf0abe267c1e589870932136c10a8a2a860f19d49c788330fbe1b042f78579060e157a23ec5f11f261afa21dc675083f17bc2bc92c288371a441d2440da566295a201c14318610ffe27c827487d735fc6b781951ad90f9627c939e879f000c58743a58bde41ea18cc00315e90c2e5d88199033a369a06dcb7701b6242c5d642ef800628c2173c4d715990b9634786ba853b1a3c412426184c20a7448e8df0853b06640cf8d1284c31b64729422f9a1e2c4a108c67f235d06361a08c26830b0ddc612413b8bf23052085c43b089d03e650a85c881b706645bf40d586ee2b5a059c3790d11027e347813a80eb19d4517406d9f5e3fd431f84230c8e4a942744059802211f201cc6c1081900862d58868803f04e403a40098d062202002c00500a20134330866b00123fbc82a83ea801300146298051009a01b428585070a122c0c0c2800911d21fc429f4009830a314c028804d0a6614d44888939128a15dc29f40058012001400f841b0a3e16ec82e85330a6a318464c8387127900260c7801f000a147c20d80090b76417200fc005003e147c290818f0e7d007e002851f0a422504004c5190a3e00e2002c0090b86001428d80210a6616ec29a801f129a18cc64c8c8d16ea0c2c217893e803f0024002851b0a3a1cfc403854680130634002851b0b8616ec0c880090a6614e4850866d060225343198a9f0a6d0026002851b0322147439f40058b8619b42dd80050a4606240c18851007218cc00482fd10e9001600f800502ee063c5c18059013e19b48c282fb0b95027e01083c50cc219b496e814d0466401c9b18bdb021e1f3c1f291d1113a2fec19b841f01aa027c0858b66813f2f6c01083c50a6631645ff853d11a202ca02cc5330a6a4bb4296805927ba453c60e40598e5a01ec29a853325da49540878d7d0f9e09cc637401f800a063c5c181770b96007c02c92dd17c101662dd85c30c6e249c39d83a515b1007e2dd86610b8619ac33685330a6a) (ReplayFast.packedGroup 6 0x9a457d8003019d09a636b80cf0a160d442b68003150a1b9c4ce406583d6044c36b806515f6000c4be8afb15a242742a48b1880cb07ac08986d704d2142c2dd80030cea4e3c41987df0b864f141988f63206a01945428af70aea0e4c4fa80110ae109a60f58113213a19d4134938f10661f7c20183cf04ba45c42e4847505e6140c948852d08b22f342d08306879f140c2968459079d100e56182e114690f3e9c788330fbe1d0c4d482e112f50c1e44c849914ad0bbe339897a84d32904575830725222be20f5c1130dae07ac13482ef079e033a177c26905de1b5c00180cf04d10bbe35386c9157e108c17780cf0a160d442b689a5151a34040b189fd09de11cc34442ef957e176c3eb87db202a033c28583510ada26943278a8c84d31b5c1348ae5161e25f486b8b2b079e4272134c2690dae4fa417743fd87e2445c81b844f0b7e01dc31f42ef84d20bbc51d8acb0b963dd2177c2690dae000c1779171168e13dc7bf87d50f863dd469d8a2c85df0bbc52884f709ae140c79142efa522435c4d88fb1164d09a655f8a4704d22bcc177916117822a32177cabf148e09a4579833f0d2a176c21189a50be60a3c7d88b0b233a15d4782922f100a200c40686411f9241943c5897f09dd09a619f847909ee047485b87d50ede1f0c3ef865d0c86261c58586a30c0613320f5c1130dae1294285851f07fa07ac1a8856d04d2000c29e426986a21b5c00184b30bb212543e388ad0806110c53d41eb822612941fe86d704d219d44be80030d2a1a9455e85e5218a1f1c19f883310722a2c3b787df0f1645841ff8f63125a268c4fd8409070a0aac8368f57235626fc0f581b1006109a608984a50dae000c08984a50dae09a417784358cea06ea134c5d904d21f1c33a81bb144509a608984a50a160ff435284950a3e458433a938f07fe20d4419882d10720d3c25c8f970fce1f7c7f6878b130e10d422d85f3051e3e7c19383b113f215d40cf826888b725e44d0806512d110d62118ef91dfa391c85b84ed08b6065423d81591d8624147c18d9287fb142c36b855d06a215b429a86d7000612cc1fe852509ee156421a456d9bf205f483b455d8dae157429ac0030a69157636b80030ab915861c585668abb1b5c2ae82ef156a19d423c84f7060e4e3c55d88330d46180c3b787c30999157633a938f105a3fb458081bb147d1296089909d094914f655e8a8b134617942b044a5894a033c4be85350a7a2b2417084f71062207229ecc2d21ae14f454b4549a38e0b8229ec5e508461b148ab91151ff6435c4d787fb164914d633a8af1279a2af2252c0cf094912ce53986e7131d129684e84a5096619fc29a938f106620b43e181a90f1e28842db8a748a6b182c85e816309e644542968a7b08b2267a259c4b314e64f1451844b387fa13cc27b911508690ff621185d90daa0ff2252c4a50cfe12cc9c78835105a1fd43f38fed0a064a447fd853509ee28cc4c88821158d14d62ec8f3922fe16b40ac85030a5a184c22c92b71fee1852259c67f0a064a447fd852d08b242f427b8743133e26b2252c4a5156a28c4183929115751296948843508bb13dc860443591ca100c57743fda1822a0a089c6fb0225045e1c59175096605dc0b3880903b60f42089c11308ba2cf45698b4115fa19e408b83fd14b610d44dd916f085a2a8a21ac3bf10861f9c34785db17ce1f4c78243fd877e21043ef833f1ec6261c3e9411796820efc42087df0f861ee442187e70f4e1a3c49489250a722c6c37882ed09ae4d5c0bf8f271a6e0ff408b8f3b086a43cc006445d8df6117223ecac308ca2c5222ec45d022611f45688afb0bca19fc9df8833105a3f5c3ef8f31166e4c2c58c84ff233a3f3c1f8852d0aea08ac265846d02463d8c4be447d8a2a11760898c1f022611745528aff15aa2cfc37389bd161211f42968459133e2cec7cc92350aea0834443447d95fe13fc279867f0ada2c7222ec11315fe2b549df88350fce2cfc8048a5d22de26f47e58b3b0d5618143b244438c0a445c95983f11d1a11fc3d441138df6044a1ffc38b0f95078e34a91aa8227044c0f183ff08ba108c221847708fa49bc557447d89f21fa21ffc24d07fe11dc27c926f1d2629f21ffc3ff1579119e21184f92351117653f927b157d110e546816309f214f221dca8d148e058c80f43ff94e6058c1ff424d8bca13e45af41e3822609340f18b1315d20c5e69d8ab283c7078c573885d1501078e23385e5084619fc182845d062e004415c90bd0c1613cc27b815902c614b4309897715361164263843b0e86078a18bc5e50846110c2f2842313d20e148a590bd0c1620d441c84f302b206643d3878b0c2639a41d78e55062e3e449d988f488cf2b042f28124849b044c1268ae9158228f4540867f055e058c7f3424d822616d408985e50736049412690bc88bb2ac4221c16306f60062126c60b03323952092c7c7151d044e089812522de09342218abf15ca265c23b84f90be20a3c8c68843107e3e5c7e488670dca0a8471f444389f2110c55e89950bf24f52221c4f905070e1c23e424da2de093427c8283161e271434792a0850717c454a85db0be2108c2bf87cf134a405c14788430fce186422c9066849b45bc27c90bd257e3ebc80b41258226049427c824d14762afc57287e508ee157441f91751f920564433424d849a)) (q (ReplayFast.packedGroup 6 0x4561e785d90cea04949c78835106620b43f387b91fda3d6c249811506f63d9c56a8b1d126213241068239167504564dc8aa4813739b41ec93172342387445381971ac10016199834d09e6001404d8387022904de78f886d1cd1045628484f3238a20b479891b1238a20cc3ef87b9022a04dc1c58f1105de42f417342ef95ea430456041378f8a42f437b8acc822b19d457f8b1d137a2b5432b84d70b0610bc78f409b873a026c78b837b0cea09b43c7868f22d1026e1ce91c5105a3cc48d88f1704da04dc7dc85e515a900161a683fd066645bc2ff84f3022a00141c388231e22318c6a78e51238a065c4168e0f1e62026c8d885d5026d001627980050bce2d7c1bd826c800b13cc7888c63238a001441685d51e6246c409bc26d0f8e2bfc26b8b1c822b14248b784f306ea063c0be8191071a04dc45c91c5022a20cc41687c31e623d6c8d885e704da1f1c3f08aff163a1944324915484db2a3c55290bd150104de27984491e52471441a882d10721d3c7988f5b0f1628642248f290162004430785e7026e0bbc1f5828904e234c414482b90bfe13cc102832f0396197c12b826d047e17ac552887715350fae83f803f0b7a054a177c2b9002217fc13983290c7641fc43c85bd185e01fc3414137923204dc1f588c3174209cc13e8035116a0be448182ee869b1abc199c3fd0a0e14641a6916f058202044a385ff085212642738155053e2c7c31d85ff1b8a30f461781c70d560cca1a6c5190a0e0ff41a6839d128e17fc24c93330876248c876844f0f2215ac82e434d888e180424c834d09ce0b14161814f0f52114c90193df0325111e0be845b07190d363008081128e11ec22c8499109237ac1a691d1088d126620e85c520991166300808108b1116e15c847b08b60f7a23dc14b1726139c6e2841d0b89116e300808101b609cc22cc63b083230bc9ac8dea888f09c4999443b873a036c13088a7234110a64a38b932342229c227440d8bfe114a1fec03907fa02a404093610a0e44d4206897d067e0fb2206c507222a02044a38519226a3fa41e8840d1ff60f62206c39704e60f7c0be8403870e27721fec0390a0e02049b091350c260d241f6817702fa02545c793411822454c25c43ed9e02392c0ce8dd487b3111c30943d1883231021e7c3cf0a6d04960928afe879f13e427d8b18877b3c6472a819d1bbd0d4e0be83de869b17fc2144331933227c48d38adc849b296c6168aa283ff00448f641178bd62e2c319403980ca00e437c846b0e7500e60329095007207fc5a08b1315d229c4211824d0b6a1b2c1c5917502b205dc0b285e926d60f443ea81cb0f8616747ba8b4b165e17ac08b81db0d522d443fd89c9048a19b2126c03903fe2c4c12c8a7083ff00e40ff8afd157e291c211869b087613e4126917502b24f3a126c03903fe2bf427c8abf0846291c34d89fd067646c49e788410ede46ac0ca8383210507fe01c81ff14b628ec27c911c83ff00e4126833109f211dc0ff917502b245ec275433189f211dc34d911b0fca1c5c4f7424d807201945698a4526de2c6c1988011071645d40bb81650ace0f4487481cb049a142c2659345069a3f441f88b38869b19e4421884120a21f7c8e08f6321022cca126c34d049a46c21a6c67915a6210c42090510fbe47047b183d916650cc601c936f163629143658ad300ca0d3c50582ab0662142c28f834d0bfe0d4c59c86a92566445c1f883fd08fe15cc3d443538bfe19e419f85f522120ba461d8575166604540ce85eb1a06390432c8636869b0aac19f869b212a46c4624884107060ef2198c2ab067e1a6c84a8c4d1c960e0c1de8eeb108205f48d881991c110c1e3d483ed005d07fe23b869b22361f6453f4039807219d40ff830711fa254c560890114920cfc2f286cd106a20cc41688390f4e1d9c3b787df1fda1e2c4968f6327920cc45808319023227fc1ff86a9070e2c341d684db0362229208cc33f070a0aac16d81e302323b0a198c039060e19d45248ac10bca1b3441987df106a1e9c0ff892d279220b47f68953212a2c041a6838b22ea05640bb838710c60cc46cd434d949219d43ef892d0ece0cfc1a789ff189a0e1415582db06a60cc623d8ec2860f00e40ff80650006179c33a86cd105a3fb41838bf5049a151a183d0bd049b13cc35741ff807219d40328ad515fe29745d28695183e096419f917507164efc0bb883307a21f7c0e586bb156e15d413b8b34807300e4089c4f900bf179c5af403980ca044c33a868f23f6179c7eb86cd22ce20b4798934f00be00e49b9908a80bf13cc4bd857d09f611ac52581ff081900e634786750bce1b344168f311f5617b42d4916709e63f5c8fd824d08d63d8c1708575007200448ba838b02ee159c1e892410396017c2a78871060e2adc9d48402860f2c549ca8b3080730c1c8ce8039140d0c1e01c8a00849b19d42f386cd105a3cc49a7868f22ce3f5c8fd89b709f63d8c2ba919d1351044e032811322a609343d642ef8522412a089c67502261a3c179859f0bf22d7c36682ef105a11ac79884f309f614cc2e492b303ff3f3c1f880f988fe07fc07c42f39f560d3441f8b4f14ed09a64c989b5014625b20f5cafb154230b452c4113948221ec5424065822607ac0328afd1556033c57e909d14b64e8c58d84d7067e379495b8efe80cb07ac08986d700ca) (q (ReplayFast.packedGroup 6 0x488c195426d80220c4442d422b89e613fc4848faf119108265dd883e83f313cc27f8933122e430447141d18a162852095c6db100604aa0dbc18302ee0f7a0c7c5fb1ce502c672a8e1303323c6200acd1d120a06740ca8e06801f1aa43028fcf233a003c115841d09ca00542368083210a113406885bf2489005600a919d083a3f3c11586a90c0a003c272919b08da020c226844f21f216fc05882f51f02196c2ab4015a33a3f3c11586a90c0a003c859801508fe13941f74175a33a3f3c115826d024611b422141698542271c00641498b120d9a09fc3ab1fc63cf209cc6270ba504ce14589ae825f08fc1c08bb506b504b628d80388253063c17d4107978e2c0207ac1a31bad038e70181a31b9d02d67258e0903323c0204ac21f0446185a03fcdd9032a393a03ec0f514cd01de30793e4807f17146e2402d9ae622fa012ca0109f62832006c0251b9a003471f85210a3a05c40c3818303123b6c76f8e0119a2362c764894f027a3b4401687230e361dcc978932b016a42ba016c9e50b0e0b5475c92f11cf5009601281711c02143446940259c7e003603b803f035a009417c800d01de05d4013d15b0ee500360d6802505f223e40168dcd033a3b842228edb004e0b8c02281331b1601f47ff8723001a05f41c18ec880fb00946e68d8b01ca01dc668803f035a23e40ce8ee105f2111476d802705c63b44099817d012a3b8c03f807d23cd01fe04a8ee31b160394668807f020e01f6391807d0ee602d621787471da5025610e8217012a39ea03fcec91b160b5473d807f1dc6085c04acea501170c54388407f9d92362c16a8e7b05964d7444d8e5880fb1e7c22f4077804a06b40bd82f8807f00940d6895705f100b601a80331b1605cc668402787f2112476a4025804a3b840cc8e011da203d40458094804b04e401284bf098a009c700804d035a30d42848065007218ec0be81230d124cb445f4027804a130c76a84c5097e038c61a81971a7a3b440458eb9005a009c6c58f830d123e42013c1971a7a04cc0138168805b3ae410788b704461e6c0e0820904fa0c9477185652041009e01a82f70e460d044f24025804a3b6c22280e302520524096402581c604a40a4812f02720094013802d025a03240a491e11b1600d403b807d026606b405a84491e5201fc104803e80ff3b540248f2904ba3b7c202807d00fe0c1475288b70e1a3d1c3a2860f03f2166c46f40259da204e476f84050192038c09481491d7247846c5803500ee01f40978305009a04cc1928ea5116e011c3868fff0e8a1c8c012812d9a7a065c7008095835a255a012cd8b026604b401280951c0247cc4f28e7b0596077a096c0b5005e09740db40e38272013409981ad0056008c07180ed01ea362c7008035032e34f476882e3088a112476d8ed5009213fc824813f025a0c9445b80650c1e3d1a09fcd8b1dbe01fc03b80b504fa22dc98d83d31cb104e60998c35029604e409f8ed11d724c7c98484b703a24c14700802901da0ca41928689032e362c45b8d3d006a11142248edb1daa0bdc39191f31cf602040ef42e3819205a62228eda827f3b4409c8ee10332380407a8ee1033e34f40cc8e01012a06b445f836502d104e676890491ae612dc70081991dc104ce61a8141027e04cc09c8edf1d7237346c58f8301da478418f831305c612c431c40c1818202e469443eb9452276a1ecc57704c90e765d98e8886ff27d40ec8a4086bf1a7c1af436381ae4aa21afc5f703e21d5a186c30d0d6a129a1a6d09d015200e2199c37b10aa2a1a179c2a5068e0eb2177c4fb1e4e47548d842e78bce1b44880825684db01348494201871608e20c7c18f0409073e1bd8b5480d317bc03440ff911e3f32075ceb100a20802066c91b06dd01c656580eb14ea0dec2f380cd01d629d40e78acd00e21b4c419882d10721dbc7ad878b12de28cc287835108e613cc1b18ac2819b09b456485d901d629d44f6837f039e2b3428180ff231e20cc416883913221dbc7ad878b06a228cc06691bc84db03ac53a89ed06fe1a040e78acd0df2179c11f80cf249e28ca075c1cf159a0b9c56486f9103228cc075833f04da0e4c53c899084db073c56682e715921be440c8a33067e09b4777838b069d0b9e07581cf159a140c30492cf037628ca0e7c1cf14ea0dec0e78a751e9a2b0a0e7c387039d0906204852a839f1a3c33a81cf0bce45b47ea85f9158e080c4c841cf94661a6c0e741d98d02432c34d8833105a20e43b78f310f1646ac3f2819d1ead073e55a9143158503ae33f8ab480e329d44c88acb00e22b142ef837b04821b4c4168f5b1e6e2b0a038c99114ea1e0403881cf13d901c656586750a7629d41bd824105961ff42f3858301d620d4416883906be01c43a78f5b0f161c6412b907107561cdc10d82b303b10a0e7a5870110ad09b61368387159509b636b8f0900062ad211cc8390f1620d43a7825711160eaa092c47909ee0d8a08ac67b06822efa04dc38721960a5c7f2400587fa033c1fe800500ca141c28c8947022a026c8b78e6d024a0a0c73684d50cea1a3c11c817d16ae3c4a11cc68f0cea13543098f1917260c945af91fb1e523c7475685e517b2156c56f412584da0dec78991c502fa20cc4168e1d0f863ee40ca8aff05da2c7208ac94709aa045421483d8822b45bc1e78115211613e42f8868f05e5) (ReplayFast.packedGroup 6 0x19e419489831316432c41987df05c2033c4ba432993160d341948989092a23dc2ba857912cd0d364c0898d0d4a1c92199c6751fad0ca67f8898d0d1e26048a1898484eb183c13a4327862a216a18fd17f09da108c07d41bda4c606f2166c12f04f50a3e15c801123c21a0c18f82fc851b096452e427b8d5a1a2213ac297065508261c183410e5903ee55f80ff01f627ac1c2827b20262b0207dc0ff04f62b0407d8a73041228c41c58121131e0a3c00d84f90be2405c42087c3108e1e2c13a8ab50d3211e414188430fce0c9c2ec8caf080e2304462828d036216147be428d81fe09ec56080fb14e60824518838b0242263c00d85f1202e211c3c59002850706bc81383b084eb09ec56080fb14e60824518838b01fe006c27c82bb00221ab40a1815904e909ee13d8283146109ee353937b157e19d407f8391072a09ea141c209157d09ee4c7833314e5082621a80fe8377183c0a4c12d213904ae069827a81ff06ec5398abd02921be4095898f01fe2aec14583790dc2033c51841bb82922af437c80ff157604ac4c785f7103228c40f88fa7051a1d520a4c0ff0256263c5608abb0bee1a5c1ad8abe82572afc0a489eb02562ad40dd8a3122f22eec3b641bb829227ac340838501fe2aec0958ab50d3a06ec56085f5003613d42f3863c83772af4353839520ad05260dd8149223e2b020a4c0ff02922aea0ddca7305062afc0958ab5157a1be440b83c9146104ae55e812b14e603ec104412b81fe2aec095911f1582052655f86750bea1a448b6412b82562b047f88abc825727ac0dd80ff1576125434b88c1118a03ec33d834114e63f440908841108e0dd43ef878b27b20bcc1d683ab0af606c429540ff957a04ac0a48ac101f629cc07f898f0406052456089eb037728c40ec8abe81ff0524560868f01fe27ac91388410fbe26cc9ec41499fe203fe0dd8ac113d60b340a48ab906821d2c4c7820301fe2b6c53941498b1217ac0a48f5125ae38c2166cab513d628c48bc876d051b1c043fe8abe83772ad41b38abe82572af455f81bb14e604ac141c0fb158104ae7f8812a8377004409586a907822ae40dd82099fe22b020ddc2bb0036177c34784f907161b744d9849682572ad400d812b158213dc104882e82571a8c87e41198be204aa07fc5750aee48d455d40fb957e1ddc00dc0ff15fe046457d8afd01f62a14373801b1339046608c8aff01ff2bf42f381bb06ea03ec54286750eea1b3c4ce882d1e6203fa08cc11915f906ee57e80fb150a06ec1418a4102322bfc3ba8a93133a17d457c8feb07010a0e07d93c5150906ee57d85d901f62a141bd8297153a2bfc00d899d054206ec0068ebb0eaa1ba414682cd1d89006e07d8a8500362f045758a410a020d420ddc37b050503fe07d87b323623f4457c8feb211503ee57e85e701f6267411d80ff05160e1c3fe88390f161d0452082c104720eac1a089f481ff03ec4ce80ff15fe17e41ba838b15fa27d414593110652290207fc38b15fa27d407f81199fe2006c57540ff81f6267457d8bcf14820e4400d850515d503ee07f80fb15f903fe1ba838b15fa27d434085e701fe080c57c8fd515fe006c8b08aea81ff2bf41c589f514821a0400d87fd10661d9c3b787df1ec60cf42048681023103ee0908a41067e03ec4fa837f069e0e145018afe81f70484520869500362bac15d911f15fe0d3457b85df0ffa0e1c41984151366223200dc01b06ce2bfa00dc0ff003603ea07fc1bb0cea290419f83c9150a03fc53c899c81ff290408e849507261be407f41bb95f606ec07dcafb01f60d9447b83a515fd03ee24a80fb07022bfa07dc99d0cea2bec19980fb150906ee33a81bb14810f2e15683770ca6112a1d2c81707c61bea1b2c5750af248d457c4329870a1a041c0836515ee179c7a18fd5105a2be47ad922d150a0ca494a8203257d0e06575836784124c2a1b2c53b210e10544168f3126162bac0bac3f109fe003c0ba84ca869b290434d85e7070e0d341adc67522d90d362f885f515f62be494a908b0eb5003e27f800e86570a8400643298cf61a3c7b0400f87e2003a061ca4f1c7a030c65a43138b8e1704069863e825b148c28d80648097012c096431180960d32183c04b07fd0be60258306822f012c08b40658096019201cc04b00710016025800481bb012c06e42f780962e2a17ac04b12b90afe02582be85c7012c46b40178096005a039c04b00e50a9e025866c810b012c04240598096016212fc04b08dd08ae0258848837b012c41e414380962052097c04b101103f602587b0812b012c3d4402f809600ba041c04b010501ae07e848080cf19d42ec86cd10661f7c41a87e70fea14c42f785790abe1efc34883cb130e019c04a86150286108448687f70e7a097c0de81f280cf17bc2bc83a525721852027c2af025d01360ce8d22809701ac033804f0a42012c02683de83a31814739410b96f239b2033c06700d71424027406782e2013c025804d0a3e0d22028c6992231013e0e8810b009e019c03582a70455013e0338051009e012c03582a7001a0a2c24e885e84570a5c00641f98476304a085c10b00960144279844e8217042c50a822b0a0607e2115ca150a062592085c1d1142a012c028810b0aea46c441f8fc905c608ac4638faf11d908ae42087df1a6e08aa171c8db12563dfc47d427da602))))) (q (q (q (ReplayFast.packedGroup 6 0x146c8628fd7007220b458b801b1e62489c4d486b3246a15d423e41378df204b2045c5030262022c286850700ca142c2798ae916822c4c7bf87d50fbe13fc1178b2f117a2d2c1e3827682631434285813081171434285808b026313fc002408b8262006c28685070a1613cc27f8b1b0d321b7442087df011634dc79385751cdd022e34c86dd0116135c420817d1cd21f0c70c819505d904c634784ff0a1a142c0028131026e4a6c5794137826213cc23c8133a21a42da098c4ff0a1a142c2838065000a183c28484f300e203ec23c88d511b2144433c84d7103604da095c38d1836001a08fc0cf072d04269fe894a81eb17fc31f40258dae0092079c297026503c61bd911281cf19ec90840e58cee3e7206ec0cf0621032e2e783128097148c02540c9969600245a040498cde199413c8706805b3c1c07a8e0a8057090c1664027895e1132003c0071bb6009c0728e51019200aa013c0491e22037478683fb004e366c06580071bb604c401a80e51ca2065470788231e1206e4006802d0f320c1401c40e5838a143400381d51bb5037606580270092075c0248f11000e376c0138d9b01ca04c46318ec302121014200840907f603cc38e8f0f1e163c5478685450e52110408f830501e23aac1848f091dd604ac06e88228197001c024849f0196143472840cb835a012478880071bb61284786849f0892208a045c0491e22001c6ed84a11e1a009c0eb40498a3a39440038ddb033a141c789402d8426087c10c8eab1dd6022c74740278306001c6ed8e51005a001c72880ef02e6208c78481b9001a0e9c0138eea805b0654707402b833a3c4a003c02b1ca2001c789918303323c2470781b9005900ae0c18d9b0a3a3c442908f0f080a001c789802b092a05c470780e71d8645dc0c38ce1018a01243d78463034a3c246a7829704ea09cc76440498a423c3c28e8f11080a4d147868049027a00d40a3878d0e421c3c9a389e503a60f4c1659254805714841818e0f000e3c4c8988f09258e008c8e6851d1e223c3c20291e11b3604f401a9049064a128c0158eab001a011c0658297209500ae7758215043e088c10d8eab1d923c540158e8e83af4d148bb40078a1a001a00fd1e103ee3e0a003c4ff041e0844786844904223c3410e8f1103ae394427f80c9000e478400f421d84223c3498f8e0f1ca2065c2248d4e84233944108931f1c1e087477581972612353c784802309460e9c006421d89fe083a108c4ff23c23c441fd8e51009213fc064801f041f412478441d39dd6086c0e9401f9e22366c00f8eeb1e120c8417e834109ae0014502401f9ca200d477583a71d9205041078fff0e46007a107ceeb042a086c7558e8f03824c7478441d383a63a3a0fbc27b1f21075e202843f1e1d07560d18f1283a73bac10a82231d56152c78a40c9819202ec78784451a9d07160b88e0e81e70fec2008f0d076e3c2a015c1c101e600ac7758b911e1103ce17f822d18c603b407780f3063a09c4137889280570ce4011802b057e4b5a018c221018e00c2078c3b70882151407881c50872174a082c4d5007102961388738810f002458340558ab60c3a029c387042101061c293d9219e3cf2005d1bb024205641ba8018801301540e986850a760104029800911c2237454085e303ae0ab41be823f0b02029484b87150442021c082800b05b902961be82ad03ae11dc342874d0ece1c9c35882d8810f08fc1be81d70bc61c3c38c80870e12096a043c0a506fa021c2138350801314ec020805308ee01540e983cd03ae028c004907915660ab435b87688083010457481d30706075c02a85750d0a14ec7a1883510661d3c3b38331242228f491a85cc808301542ba81d30d0a075458981d707123d0c41a88330e9e1d9c8d39211134e010452441d583a61a1405181d703ee0e0c2ce87ed02b21d443b591a7242227248dd8a70820713dc556405583a60d5c02a40a789fe003c959405583a601543b08b1280ab01540e9868515d2177c05383850d9e0d0441989bf0fbe19249ec40a783a62ba42ef83bb09120fd202ac1d320521fac3de861108ee1a141b087971066099421180a7080a031401980551e86258c82540558d8a14bc23b8423079a1784308828703a61a1405390290fc61fac13284050f7a3fb49b580870c5e040c0ea820f09e60314019853b03ce118c3d580550ff217b41dc83430562087202ac20f03ce015411e86fd05620ecc1eb8343043b388473e92cb1d2d074e29d89f1111222144ff8423079a225c23b821d0c2240a413280a7018a1f8c3f584d5080a3fb43de936b0c5e0d844f287230f3e3ffc10781d303ce118c107860f052601949f28e79250e39da10ec9f1043a20d41ad421d93fe17841e6842320a21e9c8e08433043a101c37789ff079a17843d391b5084610cc0629051238214ec44b888511120cd48258a1f06c21ee44198aec86c311dc1e6862f027a122a1adca6f143d0d4623b823f055a3de41b0402589f20092191c3e30dae0c8c00183230df2288c546843515150d36286850700710c8e1918817069a0d4451690d715190d461a6845d06450d361918817144e2a8c2a4801a86470c8c8668a988647433419193bf15050c8e40b90cd144a0cfc33a883310721f7c3c5892d09aa00e40d68322865326144c0832913060d344c68e3713150d364c086d70006) (ReplayFast.packedGroup 6 0x275c437886b13b21b1c2818609041a019c4ea430385fe278418184f713c50c0e4e582ff13c2047416e82ed0f82279c16e883113c50bfe02d82e1059d0b7602d82cf05ba0b8635281370a021bca16ec9fd139e277c1e489f280b70b7402d89ce85bb0b844f3868f05b90b86347860705bb450c4f142cf93d2276c61689fe841b04dc94840f9a77e20cc3ef87b9041a43fc32b82e10aea0f142a7806c814f029c7e783f109fe03e212aca6914f5093e5c682551996093c65e425584aa094c73a42a18d3646aa072c0e50bea1b6c40d40f3854203ca166c00914250b0e1bc8006857f3d3c36e413f8bf204fa060cb4326d203041d38eba854b0a0c37f42938c1e04b213ec8af247909ae4de8f6f16110496362812484474c84622859883d71a9c0f5421f85421a1c006420985620ea20fcc003026e2a3a0a0c4fb09f2014a09fc3790d1e3eac41f8f4b224e210c7cb828b23ba065c611413d852e0822084d02d0db903fe07f850b001903fe13c826b021204f407f851b001903fe006860f0a4600e409f92150a723b7407f868f09ae446c03840ff81fe2bcc211827d21ea45bc2fc89a4827f183c09f80ff0cea43144168f310cea4f3418c908b236104fe09f807108ce0c6209fc67f1c6e4f34603413d821209e4135801b001a146c60f813f027a13ec998413f8a724cc458d4109801a09e4235849504d6183c291851b007205d4084813f09f2301c90a8675218a20d490a8c070bca148c28d803900061f1c5868a8f22de07e449b413f8a46146c01c86ad02ea17fc2358c1f00361a3c09f8ad3167219e42fa8fd105d2210c4208b330fea1f7c2f586370aea1aec407881f097a0ce405e83db03d219bc0ab8059089e0cbc90082f6827f04fc71c81991bfa05f41c38ec0827f19d4347801b0c1e04fc71d8b6d0bce1b3441a88330fea1ee43ef8bd90d7a101c111814109260a948254141a7fa247a09fc60f027e22ec90188ea827f101418284630f461a3c8fd84df028217949df8fd7105a10dc48f8f3100c6489c1a2887306f604fa0a0c8cb119a0a4c56741099c7a3b644ad8edd080a050423187af0f461f242708679000646c4347884310821fd43dc87df0212087c492892916720a4e26d806282131a3c33c91432536214c084846109b62b8213ed1b10d1e20fc7e4831f015e058c13dd29b151909e6096800c84df1b2c137839f05820dc42e085c70ba218fc229426f86de2e542e385d108a509ae09b800c84cb1a4c23c8bdd020508f626c8b52833b3744720819d1dd908c619f8bbe80fb01f4981803881e703cc006422f9fa205d459b42299152390a113c323065108961c38b48824b0abc23c85b1020611e441340c382c60dec27b8125105a1b4c2d385a51e5d030619c837507462d0a05ec341141501ce1c5816b00e502de0488d111c0e067c6f640918122347c0cc8d428123065c0d28e46811b000c07d40738576241a00ec01d044a256c060822f25d10076039801d1c56030c69480bd044e38f2039c0c1046238f405e808d1a5100760618d29017a38f400e83991cd900760618d29017a38f40608bf3003a18a4986826b1ca50076306823d003a09740618d29017a38f40608091082601ca048c0c31a5202f471e80c1047a007412e809100e7395c66480c100e639ac712822912e502460618bf3018208f400e825d016e102c29d80910a9a38941148732847b030c69480bd1c7a2fcc060860d047a18a406c423d818634a405e8c931c7900762ac80731cb610e412e80c31a5202f471e80c11cd62fcc11e82470cce324c72385771992099418283091b7a007435b8e6484cb3894114827c847b15a406040c3811a030611e80c3196a030411782a0847b030c65a80c51cbe08c63188e6c80e701cc71e80c3017a480c694408d811a15a2114ce251c8e0b3c847818b1c9d01ce039895b044a08a4117c2731ca508a672f80c5196a256c11a8fa512b618b473642259226397c05f8d288443183c032406d80da0884532406d80da29841128ff1149908965318a5509ee430451b406d80da2994281806d044a000c521422594c619d40368a65222a107c52f406d80da298a110c68f14aa13e453187bb148501b652a84f900da28da10fc5e722cd08761b9817906d5003e27f81751f9e0fc40079319089e132c92e80388437186c31085d2842717a479f407b842601ec15d846b14d60dc431d8b1f00221b2c0bb82fd26b212b42578dc480f701ec15d81fd0022084c0bb83711772251c7f8808506d9085615d81fd01a247445dc8f86838708ec1af407b85760c0403d8371048a0d8c0c9407b85760c0417e81fd08d6004410a8f87253e1d6414f81c300f644841aa8457010a4ccc0a3421585760bf46b981b901160d22109c46b028d034e365843d01a619ac07a41c98d9609ec15d83711f0e0c9c0e48167025d084611b8230841f08a411282fa83fb08cc42c40df81be4aa20fdc405209507de16181fc834737540d18e0881c7038c774414d829a337a0eac49b0b6905ce0048adc828f022c2964029804600a435685aa80a714e40a38053000a05cc58b81d503af0fa40fd82e280a714e458e83cf0d1e2c74029801a83ab2c745258dc9152214e40a381d9004a074e1c581c5870e001a0a3c1470df505ce29c8b1d0cea01c42f28fd6828f14e409ec675163a1a3c03885e50a46)) (q (ReplayFast.packedGroup 6 0x1cac0034065825a0194054806b0716048404c406b955e01ac5a98b3d1e9a0dd4161406ba13a01aa054c06b213a01ac0328a1b01522cf45a991b1107e3d2c9418aaf01320e3c27f8f1882170ddc3bf406583be29b403584ff047a02a419f8f01270249041a7917500e60e2c032822b021502a659e80a909f22d4a054c14900d702a4557815d02b22cac59e806b143646f43bc877d0e0a0ab4363867b04c901ae054815d02c22d4c3d281f714da1a9c364801100d6143a0b0c15d02b202a45578b2b167a3da489340a9967a2cac27b815d02b207dc53680a916a61a640e8930682bb07dc536815d019e2d4a0aecb2b09f62cf40ae8b2b02c2074641f8fc922b24b420b0d1b3165505761038b2b08f21a640fb8a6d12aa25640b1816102ba2abc8dd89c5215a17e436e87031086211c0f48f970f1640440d080ad09563ff41ed83fb03a22d340f683dd03de1bf4152420796561a643e188410db907de18281f703be2d4a0fbcb2b26de2c3a0efc06908a105b67268d471e0d05ae002853882a7287c30389e6829b1a6452840d781ae2772004cb1d00122c8a06bcd0305a210c2047c2bb05f501ee0bd808f02e2035c03d93e101160ef2047c1711caa0e8c777808f002231c447981530551035e0b88e5507463bbc04782eb25fd023e06b816b011d035e72a83a31dde0534047cc1b00f707dc1ba82c700f6023c77783a31caa05b40fb902525fd023e1ba81f700f60b1c11981df25fe035c047407b8512159c94f900d220601ea0fbc00d03ee094c6724205859604aa0fbc37516f6061c72a41f191423bca0f0c38706f228b207ed25520fe11ac07e8a9f028d073e0c48004838708ec11c41c18716001a067c137019d06ee0c0807322e9069e504818d140d068e23483e680ff085c03f419d828a047e09b811e831b11ac007417f82fe213c79340dd826e03720c5c24d003503ce11b912e815304b48ae406980d21a3435286a30d4e03cc09b81450726062c01c84d5015206344be8005138a2d3459e811d03e20cfc3b885b6831b051435386a5026e1bb40c58039226a0e4c3518181000a0d3c98980151a0606e49b690ed00f20f420c5c18b08d605c40da818b028a0e4c09b8665031a29ac151853e831705c40a286a70d4a47341c986ed0dd604dc07986650d92062c10f84f71c3a06846b086c10b8206360c48370831737a427b821e83030e2c03d4145826e22aa079c1450d4e1a940798181031a0e2c09b81c50d4e1a8c3528a51164e26c414581c30aea15dc13b8b2083031a9c35186a501e606045288b27136204dc14581f1001a1d6410593631d4d060633a868d0ffa20cc3ef86bb0aea20e43c583870bfa1a8c3528a79075626b414490e7026e18d42f589aa828b1a9c352866507263fe48dc838b02de0d3c0c686a50d4e134477786e3033903ce09680f2814f29dc53f809502262a02007c0a7001d044633f80fa812b04dc85a86a717d602540888a7d015204dc53f867500e21a8c3538a7b1442106c06e8503239a3f0422a4111826e025403885fd00d219543538a2117d6047408886ed0fe613dc53b41118d921bd477781531bbd039e5dd881c812b06ec7f88a7c80d304dc85a4061983e039c552806114ba0abc5a090d90035018603480e703460a2414589bd0c02018431a826b0bd62cd42bb814480c302545068b4101ce2a941bd80070ffa20cc3ef867503460a2c4de8289057201a42ba8145166a1acc59d86910d721aec26a8339074e044403082050316060471341119682039c552837b000e01a404a8a0d00221cd4178801b022231420a2cb41028a2b520d1c01b01ce2a9411f8b410bce025450682b906f6462c41a88390e9e1e2c12b81cb1a6204a2034cb4101ce2a941bd8095141a2cfc00d867f039e20cc3ef81a7053208fc14b8a5d05ce0ae40e58069167604a47f583391e4e2c72034cb4101ce2a9459f837b052e01a2073cb41070e0254506838b01cd0516232801a81cf307c0034095828a20b47ad8095245a2a9204acb41070a05144198767106a1d3c0738a5d05560cec3258b35012a068a073c14510661d9c41a874f01ce26f48d38b35012a069e60f821e81cf04841c58a0d028a20d43a7812104062cec1c58a0d034e2d041ba80e70ece134c00d41a7968212a459a40e782420e2c506809501cd068e5a08b3f0d02248452e40e796820e1459f8297025a01a413a8b3b0406068a04acb41070a17ac1a087fd10721e2c07381a3012a0ada0d1c2cb051a006a04ac5eb0cd646ec12181650129039e5a087fd10661f7c1a085e7070a1a0416581cb25ae039c16c8a5d0c924f642ba8c0b137a1804335905b087a307c31941459e862d0209cc2ab0e5d04465a08189038903b60d18f00813342b4195404d834e013203fc043176d00ae185807f1c19007e06d8261081e0834088819301da05148f08f85016204b400f8f910cde070401581f7065e216c097820f03c217ac13f402b8c020c6c175802b0132091c09c82808383478400f84c10a3e07042dc85bf08990706076812d1f22007c33781451f0a03d406881c105d6093a0e0c0d100f20cbc42d81c1040e24540f04111a4060982015c11100560a3a106c26101b63e0c07cd2030325019e09b909c80b7019c17f82dd060630b44e889d900b60b3c09b90b50caa03e439f40678606016c16782dd185a) (q (ReplayFast.packedGroup 6 0x46c4421883f1f2e3f247a5800113de004415c80fb08ee03ac1c591890286265c0ac901109e202ac21084ff020103ae8cb80a680032b4c27c91b1108e1e2c422873110821f7c42187f50d1e043424a80cd14760d04085867b27b2045405384090706469484182f306b2265c0d882890522080c14291bb00762b84055815903d206ac0008562819b033403880eb021b17c42fa818d15c103ae56984f9060a1b5c7b2884116c60334038876f15a61a6c07589ef055641b40f48fcf15c214c438980fa81d70c1436b917501f60c140398679020a08c2066c30509f603347b288410ede45e44f786d715a60434053917502b22002066c4fb0dae16b4569810d014e1f941828841107e1dbc7e4917925a21d4c4f740c18706058204bc1670496033203cc0ed03ba306c904819302ce059439c90ed26da01e412382570526025c1cf81a901d60a9410981e70379025e076819321da479439c8c1b03ba025c06041a981da0774055838704da42440d489c126aa285a0d4cfd110863e5c1c39011035109b61c38e0484af03b40c990ed23ca1ce460d81dd012e22fa123c0ed032643b48f287391836077404b83690181064e07692e91836077404b9209019a064c2e085c70ba2022c1f0863f1f2203fc8f283a10029025e96a8b05012e0332076c0ed1836048402d834f03ba091c0b2803900960d347d083ec83cb079461b81f703b1091e090836d059207fe01c834d1f420052076cc1b0242016c1a781dd02e20db41648a670a460d3407641dd80d2306a080c1eb05f5011e0238c3e817b0bbc26b86930cf211d408086b90aea07844218841107e41443dc8fc904ce122c4518b33078a02f40fb82f703ba154a0f0c495033b14e48d8410185de0ce426b867908ea125440e881b1f923d2c3db8f311146123405e81010ac22e0455183750a72444a0b1c2bb03fe09b41b541378f3a045a093c39f0e72013206ec4f914b5026e03481370136001c093881703c1026e04d8069033a03bc0348137102e02545168a5b14a2058c27b850301ba05bc70e409b81de19d404d81ad01b9026e04d80ee843f087c3c841b7a3c206da092c213178a18fa079c4f702c611e434982af024a04748ca876d0f820c32077c06901de060c07980ef03660a6c09b850d062205c40c482570cca241c9b191cd048d03ce077829b026e1434188852102e2062412b866503a2241c8e680f3048f306c02d80e2815f058c19180ae847b091c11e808281df140c14d813704ae00e489a82a7058603bc9ef8348858704dc12b8039054e0a6c89a814507be053c1cb82730586139a153c29b026e095c01c9135222a051415383df072e09cc0408302854f0a6c09b8257007244d41538665222a05140be808126c20bf402d8d0303720c0e0f583028337029c55383cd15190136026819a86430e1c5a3431d815213dc0a442578d4e095a18dc27301a209be034826e81a7087c06940cb8b8e1744065844c809b0134683819f1b7107f60fe807686330e1c3ae427585a23bb20e2c08d000d069614981c4834304ac13a916f052e00340f690e3025601a413a837500b63bbc1d5827322461e1c3c287831a8a38243b787011e6206940d087fd1eb2287c0f18a708627109436f40fd8bca1b3a02dc0fd00d20d0402d40fd98224d0425c91532625019607e8064831b063403242798c1e09e20d1c1a300c906060c08064862343f403241bb8376019204cc60f0131063e0c780648437086c03240d381a601920ebc1d700c903d607a8064861f14fc03241698c1e05a2185d38700c900fe01f8064822f045c032430988f60192181c3d100c90bfe6e2806485f71034032415d82ba019217bc59300c90bc6477806485d729ac03242e78b8a019216ec2f700c90b6635f8064859f2e1403242c7963e0192161c41900c90ade3af8064807700ec0324285850a019215ac54f00c90aa68428064854f437403242a5a2560192151c2a700c90a6e7f88064851f36d4032428d8cd60192140c6b300c909fe2a8806484ef183c408425f84be0192135c27700c909a683f806484cb416c03242579fe60192129c58900c9093e2c88064849b163c03242478b1a019211ec58b00c908e63168064846f18ac032422f8c520192115c62700c9087e3128064842f188c03242138c420192107c61f00c9083630e80648417180403242078bfe01920fbc5eb00c907b6307859483d711ac03241df853601920ecc63700c9074631d806483530e0c4b84161870e282a0aec5ff0931052609b831880bb04dc02e4141826e30e2096c137126d049e034819c818704dc90a40a98dae050204ac137219901ae21185f90dbe20fc7e484e90c9a191c1094049824e0122033c2691375019604a8067162201a40338095162201ac0328a8b026e02a49dc8af12276030a054c067012a033c588409580d613e4054406b8036019e04a806b00ce0f3c054c05f00c902560348095026e07ac85a409580ca019c33f83870fba01a454b84f722a20252035c067165a01941e78b3f0cfe0e1c8a88ae680cf01ac0338b3f000601941c38007015225f45738065070e462c41681a9156220e43c58fed05623d5c1c58a1c8153019c0358b3f00ce01ac0328387231620b40d48ab1000645bc0b4406b80ca0e1c8a9806b0d8608ba035c06522a60e1c33f897d056a07645508a090716) (ReplayFast.packedGroup 6 0x21f203fc00b00fe1b2c06481f7048a46ec1218165054501fe00580c301d61ab406481f700b202cc1a0819d017a072c8b785e901de01fc60587490e9e3fb43c482088193030c07580bd09fa032415c8001023234ec067808500f5046600580bd08ee030c0758003000204640f5818d028e033426a83d8818712540448495017a058400580c303d6081c0a381b3036a045c08c90c30001053634d814c810347fc23b8af2808b011402181aa80ff020403f40978102025a0cec08104d9064e040819c830302040f041278102049a0b5c08102d5054e0408152801302040044061810201820bfc081037505ce04082cc82df02040ea40538102014a064c0810191021e040808682d302041f54167810215ba0b0c0810a71027e040809e82bb020483c414b810209620a2c08122e904f6040836c823f020484a411981022d2a08ac081149104460408b28821b02041cf410b81020e6a081c08114a503ee0408b1281e7020453840ef81022722075c081165d033e0408ab2819b02045a840bd81022d02059c081143d02be0408aa8814f020457a409b81022c3204cc18906a502567eb8a7a8103002c07740518a36022c00580ef03d60204184800502d6022400d8af3162637a4736819500a1020604085270a52144c171800b02b9024e040800b03d6024c294851302ba0b8a049c08b0126146c1de4093801607ac4a38081029622c4273841d011600fe28d803e8113002c07789470102135428e851b0002024c0448061062e002c077916f00fe0a7c07f4093801603bc03685b514e2060412c406d801603bc33c868f00da1af440d8f31033901b6005805b067e004452d8a5124e6228c03687d503ee1a82044c0010d1e022494d8b1a8113002c07780bc80ff0a2c4e4407b8312495a03bc20724064e8417840719e3633b42178f2080d3274c0ba8a06809f296c9d182a1141500ce4f38f4d1415006616b864305bd00365998f4d154d002e03482970066006400582930132003402781ed06ea04849b183bf108e1e2c03b822080d300cc00c82930132013c1ba80ed00d200cc14980990032013c1ba8121226a006415d8297001a08540fe834d069101a614b806900e213541ba803300321b2c1498099001a04840f6827700f6004415d8093042a12b40fe834880f7002c2f8931300ea2efa038c06907060dd414b800b0be201c403d831280ef06b403b83b1045a023c989407b8aea467401980190af2285c15d822103fa09e2038c5dd052e00cc00584f900e2073434d869701ba05d459c4071801613e40198575233a15e459c406980320a4c027c1c100fd00ce00c83870526074c03f40198016006401984f90002044c3f48a8c8067145455140198be20a5c2ee8a9302321b6c059842d06f208fc3c1880300663d3494283af07563ea44948089035e06c413e400b803201a404d8305028a0e5c12e80010016013c113401980e20a5c04a800100f601c41c385d900c2108c3e386d3151e20e4241901d003101ee1c581a480e302bc05380951626000c038838b057645d4003816500f6121c14b800d042a07f427f8348815f0254589800300e246240b440a7800214e45978095162601c41c582bb00c23dfc3ea87b90fbe05fa04ac095052604aa04ac095070e0a4c03f409580d22c4c034800304da01fa038c00b0b6a002c04a85f3139217bc5a88feb00e10256005800100e202345a08ab3162633743eb842302ea2d4429893a6811b002c2da407180162cbc55980011682108c08187db202a465a005c00b000201c4113809b011a26c407989ba811b033c0c5800b015e00040388227019e026c15780f3011a1f6c80a832106b9023600080f319ba2bca038c0cf04ba0e5c0a2400b812a047c2824001801600045748069014e2b4c04d830505c203cc038400b8002033405383870016042c000808d070e01fe0d08006801701fc0008ad501d604341c391c50bce03ec005410d819a029c1c3800102170e2c0e2400b90721e2c06680a700fe00044f8800b1eae2b7451e84a904062b8a07dc07f0002179c07581ad021605cc005c07f0002082c06680a7048a1b2c0fb85d3084203ec12c800b1479042e06680a7000202340c040eb819a029c03f8387000226642f385a3238a08ec41c878b07560cfc1a08a3d13e20b0410040cd80fe000433a8387047e1b444168f5b1e6e2b5203fc11100d2029c14c809a800301fc02f800080ff01fc00084fb09f201c42f3818d06662b3a03fc0fb000217c433f807f0fe213ec03880010bb20e1c7eb8f89159e05d451a407f800219fc18c4001800201c427d807f236220fc0758ad280ff000403884fb021627bc1c1807f0d320d04084407f821601fc0668a3b0582236446a8289052a0a2c1488997048a0484101838f237600ec10e816f15c207a496b8961035e207c0f5914d113d042e0008071019a28ec8c489972326210c7cb88410bf201fc27d8fa701f61f7c3e186f11a6e0c2c2ad8ae080ff033451d800100e213ec34c88d50be23d644218841108e3e5c3f387c30f160a5c09e89ef231247fc4cb828306263ea43f79011080e01fa000c10b022a27bc0008ad3021a033451d84ff09f2405c41f8f4b2506029c1c782931e3104560668a3b0216462456984f9021a1b7c41f80eb9e9603aa085c00105260262000cad3021a033451d86ad09f2)))) (q (q (ReplayFast.packedGroup 6 0x2104422810921061d9c3ef873105120a440098f3b003204848dd838f00760a140ac817925ae034c022920d113d006603f834126aa26c417789a4802700d401b801880230044551800100fe1a3c13d4011801a306c03f800d006601fc1bb82ad0d1e19ec0c280d50c8a0d0495185b307961d8c3c1881b05b60eac44880e9018e086420493bb1e9a24a2007c00d001e062c008800b00fe054c00987e510821dbc80781e90fbe0aac19e920f0aea05bc26b809d07ee0a3c12a401380fe28b49be91b0802313e403f400f801a016c03f800f09f203740b08a0b018200447ed82ab108e30ec3c58db2801f003c03f800d00b6047c04b8841108e1d9c3b787df0f1600c45058a5b0182013c4dd868f0cf6224479d82ab201e0eb41d582db0aea10240f48013090a4e548a48b388063025c41f8fc90002108c7bf805b00fe025c42088470f1620fc7e487df0f861dbc347803110fe220c4ec897100aa00f48a086410c8613c40ca865c807b015402d805307560a4402b865d0c863d8c204803c80af06c40d7811d032a015c278840927ad015602d83ad00a70dd4076403d9ec60eac03982f30522015c08e8479095601540fa403180fe1a3c3ef838311223cec1d683ab0812291c009c67b0ede1d9c0f180310271003e03f800d00b60d3c12e810d001e282c34784f910563bb41ba80790a2e13fc89f8894801f4d5403f400d801e00f4006805316710036005800f007a003400986cb00fe1a3c00d805900ba46240a88165137604ec0f4818f031a46da02cc00b001e00f400d807f14b64dbc0c68b1a80a7012c007807f1fa2211c3c588410fbe1f0c4218f970bea00f400680130d1e006c4928305231226ec145813b202207bc056805316360f9423a82831a6e487c37840538016003c03f8fd110863e5c01e85f5001a004c8c489bb202202ac00d86ad09fe087c0008059005f0ba45994013803601fc0c58aa3224e04fc3bd901513764144423802f1fa22ce2006c00f00fe00f400d815900a6017455183050cf21a3c49489250596308411f813f1376003426e84d709be2c6c0af815b00223eac36d921d108620fc3f187b510361fd47a587e10ca20acc0178b3909b601cc7ff870b0dfe1c8c009873d13ca07cc2b183b5092100be0058281246a2ccc2ba85e30a8200ba008c00b012201fa006c00b007a003c03f801b02b2014c02e8aa3027e26ec6108011059601ac00680918bea063459c400d80162a8c11f807f0cf21a3c49489251f561b6c90e8bbf107e1ed440d8345068e3d2c35c87e10aea194491a8b3901ca15ec00682b5078a123c4f287231ffe01ce0d88295075d01ae007803d00360564029805d18422a8c005867900fe2c6c75f82b308ea1a3c49283e50326057c1778841068a1f0c3ef830b05da1bc42388d3716720afc2bd83dd052a046a02ec00b0cf201fc347801123763a8c4dd8085244e04ec58d83e510820c2c26b87c30fbe2ce435c855b0de1014e0a2818a807b003c01e807f09f21a3c88d8000807b003c03f803d151a08947a6403d801e01fc27c91b1107e3f2403f84f900020c7c035815904c62692007c03d001e014c1c3809080a7179c02e82b900a60e1c3fe80730516070a039c05d231204b202ec00f00a600f433a87fd106620b43ef8f5b232e07e415d813d00ba01cc082403d8226003e00586750166014c0258121070e1b444168f5b106a1d3c2f3820b00c21a3c02f916d1fae13cc05485af03d6003c04a87ff003605640cc92c10672216c2aa81cb04b6028401e82f903b62cc450885428167018400585e70d1e19d47eb934d00be26dc0c680a880bb24b402e405381660dd41c58053012319d4368882d012207e2059c11300a502467ad919680a701841c583750cea0244368882d1e623d6c9858a9100a603c2048c00b06ea19d4368882d1e6201841c58f5b03d6179c007809501e2002c00d81eb001e0dd433a86d1105a3cc4030868f244e20e43c58f5b10661ee441a9051249a08fc3e68b450ffe26dc52b819925820ebc14480911662099c000409180160dd433a86d1106a1d3c0f582070bce004413f8575049e093404882e309aa055c0c880e105b90246030868f01ce1ae2047c6910221023633a829d1e7900be017804b011e15d404883390696148c0c88001011a002c03f8fd1047208dc2ba868f23fa489c1e68b0b134a038411e4097a36201fa046c67700fe02344204091857204a2017c04b057219dc42d8339011e01fc2ba80910a76012c15c8097005e46241808663021e00440bb8ea3028646dc06581b6812f012c047857510b60ce4000807f0a761a3c8fe8b5903360f3440d801b044a3ee2048c4f30d1e2d748d8859f092d023e059808f0cfa15d400190cb10661f7c7b18114811f02cc2ef80110aea0ae4048838b14de20cc4468693029202140e4402fa3120e2c04b82b90422023c34586cb02c605442e88249264200bc2088417078502462ba815d210e20cc3ef809116b2439c349814902ea026e001809a816715d40598465000102ce089801a81230ae419c8128811b1f7c172407f81f601fc04680f30006052c005817e80ff03ec05e807f019e34ec000407f8002002c06180eb0d9603240fb80030d5a02f423b84230bd20164059834100fe03bc11d820709fe0634135826900ca0334126824f07aa14c42fb82e30122) (ReplayFast.packedGroup 6 0x54004814100be0e1c0008f3d105a3cc41828fd1002f001401284f900d10056009800b0366003a008c1b300160034007c1eb028d00260d98039000a1354272800902d2016c34780750d7a207438087fd011227f2004c4e5029e05542b0810b01250016005800f000a005c00481d1002603fc1658022801f002c00280170012074428582cf00220b2c7c88015001e45bc1c6810127c203e200bc0170016003c0c481710a420014291830f2466081200bc011002e0b2c00f8f91003a009c014904f004100a6002808b005202dc0158d2b0d6e349a015c029011602dc002802b1abe1adc6ad402b8332346435b8d14805305f4014802b1a3e0b44678402b82fa00ac016402999ea00a469f402d82fa003c1658d3f19e6306c16a916f1a5e037c1c38013028d00ae01483a319e900a600282d11a921adc6a6402785963e440458017004e09840be816d19ee0b446a040278116008436593e1081d008600582cb1f22003c16c8147045608341ea916f27c20e3407c401d8022005c1658f91011602ac00e826102fa05b40108d7705a23902010c19f04ea367200ec08b059600743659209071a2f940cf8c5c803b003c008832500020b2c7c8801f002e0074010819f032e009c0048146804f004c34085e5218a20b47f69045233e0182010c00b0086165c00282cb11660024733802116fa01bc03187a308c608a2010c00b00861e54825893a803b002c05582cb1f22022c00b800f017e02ec05c801d0042048c0138b7d045a097c4734027801624ec47f822f041e036200fc01100a2002c25d8005096e146401f4017859606fa008c00b003e005c008800f0596401c8f281b3004e0c546be8265071a306c04589dc804f022c026401f802e004411991d1001e0b2c271801f071a306c045802d02e24f7c78382c5066e1ab4010c16b063a02a4030401f81a235f48b7800e802f002c0f58017000a007c00a808b07bd007e0058017000a074400a808b02fa100c009401780220b2c00491e524aa005c876800b001e001491a81d1011645bc28d82b70f4a4f7c01483f2802f002c002800903a20b2c10381d9002607dc00b802101fd005e002800f059646ec1c68c1b002a022c01540118016004400780050596000400b80ff0116007c0be817702f600240e8801300f2081c15b81d9268a07dc01381210041009e00580090596248c0f284cf04a20e7200fc00b000a004400b801501fe003c165808b01b6007c1c6838f001207440098023840e07640fb80218042044c00180868043006c1458066803f01e401540178016003c00282cb0116008400f85210a3a148c0c481870306005c49a892f00f2138c07184cf026a0b4c38f8047018a07ea00fc00b01a2007c06d904f04e60b6407a838d006208ac0288146803f002c068802b003e413c13982d904de306a010c1b9014a0cb2008c0110a42148c005800505ce022c08040178596002c0d981b5045a020c09b908c802b002c290852303a10046045809907be05dc06b400f80160024165805b069e001402581d1061e003c777800b02e206240da81b30116042c086831b00f6077c46782c900924e2a007c00b000a0024165804b061e0744045805b069e003c09581ff016e005401180f709460dca007c00b0596012c004800503a2022c02d834f02fa05dc03e80d7024e03b40dc8ee48013002c0f54005800200142ba80090d0243144148832801300142ba807f0d324f648ea8180800b0014004807f0002003c0a68a51163601fc57981610041003e005818d09fe0b2c00280090002003c0f582070aea0d3c02d90f900ea004403b81f0802301fc27c80dd22122ce2004c001000a15d41c3800b0596016c2f286d3011a20cc3ef8041241e027c0c68102800b002c0f582cb000a08e411a800909fe00440a3841d09ca22742278b93069100460058239042e019427f823503d6081c0d981b505c6005c08b87a10cd2068c01488f103120bfc25a867104e20af417a40098aea004400585750596000401e80090082094c047401180fe064c8ea8890800b002c0f585750022001401382a5000200ec0094027801613f4165928900260b0436582070aea009c215803309fe0634330847f025e0bd412181c7024a0aa2019c2cb0cea000486288330fbe22440044027801613f410980130d960a3410d8085000200240548036800b002c16081eb040e15d413482eb058e00040fb8005004e13fc0c684fd00661132013c1610089001600582c103d6001403d8146800b002c0fb82c103d6081c002851303ae113427e803300a10016365800b03d6081c098800509fa009a008c2cb002204aa022caf316420a1c58d40338016104435681f70b7a131c1114011801615d41658c1b006606340084033802605240548341006500460088001007700ec01ec6750002431441987df112100ee04d8691008100de4fb882d1e624634985899b12d6028c4d54035831205f405840338cea0b945ae881d0b3e4ac2018d3b7021a35f41608bfc8033002c3478013001a1ff44168f310bce19d498391b11fae069c0544013801a004c505800100fe1a3c94d89fc80270d0433d807f0d1e00041c193550026125400c89bb10c2219427c9307253604248418841018e06bc3ef889104823cea00cc01122de003a009c00b00fe00441c183410d1e003c006819307ca)) (q (ReplayFast.packedGroup 3 0x19d40a08fd70226069a008c0050022003400c81688023002c0078387000e00440bf805b069e022c0c4817d01690046085808b0069003e000800b00fe004c001820703d613fc0c680090772003c27c807700e1003e03f801b005e2ce2004c00b09fe07ac103800903ee09ac08b8269049a250c0da87d1028d000e005800300c2006c34780a90dba21043ef800f00262c6c26b8d37000201b42ba830b16720ba41358b32801f000c030868f01521b7441f87012252006a001c00300fe1a3c000808102c204ca001c387001e044c00181cf000d003e00083870226041c0534009801213940284009801606cc00780050022) (q (ReplayFast.packedGroup 2 0x443c0cc92c104ce002c0c680091661004e005818d14f5004600880050006003c000800d0d5a01841c3867501fa20e43c5882d1f723fb441987b9106a4144183816708ee0ac41d6800904ce02ba002c0050006003c000800d00220c142f2867500260184004817280273f5c00b8b5e801b002c00285e5001a) (ReplayFast.packedGroup 1 0xc00783870002179400680050022044c00386d3003619d41c58835106620b47eb90510f723cc48d880130f9a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32619 : (runProg 6 (evenMask 217) (s32619,get4 s32619 0) p32619).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1.H4 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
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
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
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
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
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
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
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
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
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
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [1] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4483 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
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
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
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
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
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
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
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
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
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
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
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
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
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
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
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
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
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
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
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
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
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
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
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
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h22 h31 h32 h60 h64 h78 h86 h96 h103 h106 h110 h112 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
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
  have u39 := (R u103 Z1977 103)
  have u46 := (R u110 Z2348 110)
  have u109 := (R u112 (R u110 (R u78 Z2378 78) 110) 112)
  have u102 := (R u112 (R u110 (R u78 Z2389 78) 110) 112)
  have u126 := (R u112 (R u110 (R u78 Z2390 78) 110) 112)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s32619 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3823,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z958,(R Z5382 u109 109),Z958,Z958⟩,⟨(R u4 Z1833 4),Z6362,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2836 117),(R Z7342 u64 64),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u68 Z173 68),(R Z4306 u126 126),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1177,(R Z5531 u102 102),Z1177,Z1177⟩,⟨(R (R Z2131 u106 106) u109 109),Z6642,(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,⟨(R u57 Z2953 57),Z7517,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z440,(R Z4587 u106 106),Z440,Z440⟩,⟨Z1339,(R Z5774 u106 106),Z1339,Z1339⟩,⟨(R u112 Z2433 112),Z6905,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3331,(R Z7731 u64 64),Z3331,Z3331⟩⟩,⟨⟨(R u78 Z690 78),(R Z5225 u106 106),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u22 Z1509 22),Z6058,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u60 Z2680 60),Z7084,(R u60 Z2680 60),(R u60 Z2680 60)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3861,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u4 Z989 4),(R Z5419 u102 102),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1871,Z6456,Z1871,Z1871⟩,⟨Z2896,Z7403,Z2896,Z2896⟩⟩,⟨⟨Z228,(R Z4362 u126 126),Z228,Z228⟩,⟨(R (R Z1230 u86 86) u96 96),(R Z5562 u109 109),(R (R Z1230 u86 86) u96 96),(R (R Z1230 u86 86) u96 96)⟩,⟨Z2198,Z6734,Z2198,Z2198⟩,⟨(R u57 Z3015 57),Z7568,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z522,(R Z4635 u109 109),Z522,Z522⟩,⟨Z1379,(R Z5805 u126 126),Z1379,Z1379⟩,⟨(R u112 (R u110 Z2495 110) 112),Z6936,(R u112 (R u110 Z2495 110) 112),(R u112 (R u110 Z2495 110) 112)⟩,⟨Z3415,(R Z7841 u64 64),Z3415,Z3415⟩⟩,⟨⟨(R u15 Z716 15),(R Z5272 u106 106),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u32 Z1617 32),Z6138,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u53 Z2722 53),Z7173,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3649⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3883,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1038 53),(R (R Z5465 u106 106) u109 109),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u103 Z2009 103),Z6502,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u57 Z2917 57),(R Z7435 u31 31),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4473 u102 102) u106 106),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u121 Z1274 121),(R (R Z5671 u102 102) u106 106),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2230,Z6801,Z2230,Z2230⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7646,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u4 Z564 4),Z4691,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u60 (R u32 Z1407 32) 60),(R (R Z5837 u109 109) u126 126),(R u60 (R u32 Z1407 32) 60),(R u60 (R u32 Z1407 32) 60)⟩,⟨Z2582,(R Z6983 u31 31),Z2582,Z2582⟩,Z3501⟩,⟨⟨(R u65 Z840 65),(R Z5305 u126 126),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1703 65),Z6245,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u117 Z2741 117),Z7217,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3718⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4245 u126 126),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1135,Z5495,Z1135,Z1135⟩,⟨(R Z2053 u39 39),(R Z6566 u64 64),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u121 Z2936 121),Z7477,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z384,(R Z4511 u102 102),Z384,Z384⟩,⟨Z1316,(R (R Z5700 u102 102) u126 126),Z1316,Z1316⟩,⟨(R Z2264 u48 48),(R Z6847 u64 64),(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨(R Z3237 u31 31),(R Z7686 u64 64),(R Z3237 u31 31),(R Z3237 u31 31)⟩⟩,⟨⟨(R u15 Z614 15),(R Z4730 u126 126),(R u15 Z614 15),(R u15 Z614 15)⟩,⟨Z1472,Z5982,Z1472,Z1472⟩,⟨Z2637,(R Z7035 u64 64),Z2637,Z2637⟩,Z3560⟩,⟨⟨(R Z913 u86 86),Z5331,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R Z1788 u39 39),Z6306,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u53 Z2759 53),Z7280,(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3829,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z967,(R Z5393 u109 109),Z967,Z967⟩,⟨(R u4 Z1838 4),(R Z6398 u64 64),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 (R u103 Z2846 103) 117),(R Z7352 u64 64),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R u1 Z182 1),Z4311,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1182,(R Z5546 u106 106),Z1182,Z1182⟩,⟨Z2151,Z6662,Z2151,Z2151⟩,⟨(R u121 Z2981 121),Z7525,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4592 u109 109),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1349,(R Z5779 u106 106),Z1349,Z1349⟩,⟨(R u112 (R u110 Z2482 110) 112),Z6914,(R u112 (R u110 Z2482 110) 112),(R u112 (R u110 Z2482 110) 112)⟩,⟨Z3341,(R (R Z7740 u31 31) u64 64),Z3341,Z3341⟩⟩,⟨⟨(R u110 (R u78 Z694 78) 110),Z5231,(R u110 (R u78 Z694 78) 110),(R u110 (R u78 Z694 78) 110)⟩,⟨(R u22 Z1518 22),Z6074,(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨Z2693,Z7108,Z2693,Z2693⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3866,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1004 68),Z5426,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 (R u103 Z1909 103) 117),Z6470,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨Z2901,Z7412,Z2901,Z2901⟩⟩,⟨⟨(R (R Z277 u86 86) u102 102),Z4368,(R (R Z277 u86 86) u102 102),(R (R Z277 u86 86) u102 102)⟩,⟨Z1235,Z5576,Z1235,Z1235⟩,⟨Z2213,Z6754,Z2213,Z2213⟩,⟨(R u121 Z3039 121),Z7595,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R Z541 u79 79),(R (R Z4643 u109 109) u126 126),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1386,Z5810,Z1386,Z1386⟩,⟨(R u112 Z2499 112),Z6943,(R u112 Z2499 112),(R u112 Z2499 112)⟩,Z3422⟩,⟨⟨(R (R u15 Z730 15) u31 31),(R Z5277 u109 109),(R (R u15 Z730 15) u31 31),(R (R u15 Z730 15) u31 31)⟩,⟨(R u32 (R Z1627 u31 31) 32),(R Z6166 u64 64),(R u32 (R Z1627 u31 31) 32),(R u32 (R Z1627 u31 31) 32)⟩,⟨(R u53 Z2726 53),(R Z7179 u31 31),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3677⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z3967 u126 126),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1067 117),(R Z5472 u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u103 Z2021 103),Z6521,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u57 Z2922 57),Z7442,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4480 u102 102),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u121 Z1280 121),(R Z5676 u102 102),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2236,Z6819,Z2236,Z2236⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7651 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4702 u126 126),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1422,Z5859,Z1422,Z1422⟩,⟨Z2601,Z6996,Z2601,Z2601⟩,Z3527⟩,⟨⟨Z859,(R Z5312 u126 126),Z859,Z859⟩,⟨Z1724,Z6254,Z1724,Z1724⟩,⟨(R u117 Z2747 117),(R Z7229 u31 31),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3727⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4252,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R Z1154 u31 31),(R Z5501 u126 126),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨(R u103 Z2062 103),(R Z6590 u31 31),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u121 Z2940 121),(R Z7482 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4556 u106 106),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1327,(R (R Z5707 u102 102) u126 126),Z1327,Z1327⟩,⟨(R Z2316 u46 46),Z6875,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3247,Z7694,Z3247,Z3247⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R Z5198 u106 106),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨Z1487,Z5998,Z1487,Z1487⟩,⟨Z2648,Z7048,Z2648,Z2648⟩,Z3568⟩,⟨⟨Z917,Z5339,Z917,Z917⟩,⟨(R u103 Z1797 103),(R Z6316 u31 31),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u53 (R u22 Z2763 22) 53),(R Z7291 u64 64),(R u53 (R u22 Z2763 22) 53),(R u53 (R u22 Z2763 22) 53)⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3835,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u4 Z973 4),Z5404,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1854 68),(R Z6414 u31 31),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2865,(R Z7367 u31 31),Z2865,Z2865⟩⟩,⟨⟨(R u65 Z207 65),(R Z4330 u106 106),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u32 (R u22 Z1193 22) 32),(R Z5551 u109 109),(R u32 (R u22 Z1193 22) 32),(R u32 (R u22 Z1193 22) 32)⟩,⟨(R Z2161 u46 46),Z6682,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u60 (R u57 Z3001 57) 60),(R Z7533 u31 31),(R u60 (R u57 Z3001 57) 60),(R u60 (R u57 Z3001 57) 60)⟩⟩,⟨⟨(R u78 Z478 78),Z4608,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1368,(R Z5785 u106 106),Z1368,Z1368⟩,⟨(R u112 Z2486 112),Z6921,(R u112 Z2486 112),(R u112 Z2486 112)⟩,⟨Z3355,(R Z7762 u64 64),Z3355,Z3355⟩⟩,⟨⟨(R u110 (R u78 Z698 78) 110),(R Z5249 u102 102),(R u110 (R u78 Z698 78) 110),(R u110 (R u78 Z698 78) 110)⟩,⟨Z1592,(R Z6098 u64 64),Z1592,Z1592⟩,⟨Z2705,Z7123,Z2705,Z2705⟩,Z3633⟩⟩,⟨⟨⟨Z35,Z3875,Z35,Z35⟩,⟨(R u68 Z1012 68),(R (R Z5444 u102 102) u106 106),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1940,Z6486,Z1940,Z1940⟩,⟨Z2905,Z7424,Z2905,Z2905⟩⟩,⟨⟨(R u103 Z317 103),Z4386,(R u103 Z317 103),(R u103 Z317 103)⟩,⟨(R u57 Z1250 57),Z5583,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2219,(R Z6784 u31 31),Z2219,Z2219⟩,⟨(R u60 Z3061 60),Z7633,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4647 u109 109),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1390,(R Z5823 u109 109),Z1390,Z1390⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6958 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3465⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R Z5283 u126 126),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R (R u32 (R Z1631 u31 31) 32) u64 64),Z6202,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R u32 (R Z1631 u31 31) 32) u64 64)⟩,⟨(R u53 Z2731 53),(R Z7187 u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3692⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4206 u102 102),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u22 Z1088 22),(R Z5479 u126 126),(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨(R u103 Z2026 103),(R Z6531 u64 64),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u57 Z2928 57),(R Z7452 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4491 u102 102),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1300,(R (R Z5683 u102 102) u109 109),Z1300,Z1300⟩,⟨Z2240,(R Z6828 u64 64),Z2240,Z2240⟩,⟨(R (R Z3181 u46 46) u64 64),(R (R Z7659 u31 31) u64 64),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z589 68),Z4707,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R Z1443 u96 96) u124 124),(R Z5868 u126 126),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨Z2608,(R Z7006 u31 31),Z2608,Z2608⟩,Z3534⟩,⟨⟨(R u22 Z875 22),Z5318,(R u22 Z875 22),(R u22 Z875 22)⟩,⟨Z1736,Z6274,Z1736,Z1736⟩,⟨(R u117 Z2751 117),(R Z7239 u31 31),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3733⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4258,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1161,(R Z5508 u126 126),Z1161,Z1161⟩,⟨(R u112 Z2076 112),(R (R Z6600 u31 31) u64 64),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u121 Z2945 121),Z7501,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4567 u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1331,(R Z5757 u106 106),Z1331,Z1331⟩,⟨Z2321,Z6886,Z2321,Z2321⟩,⟨Z3259,Z7707,Z3259,Z3259⟩⟩,⟨⟨(R u110 (R u78 Z682 78) 110),(R Z5206 u126 126),(R u110 (R u78 Z682 78) 110),(R u110 (R u78 Z682 78) 110)⟩,⟨Z1498,Z6018,Z1498,Z1498⟩,⟨Z2661,Z7068,Z2661,Z2661⟩,Z3577⟩,⟨⟨Z935,(R Z5362 u102 102),Z935,Z935⟩,⟨(R u103 Z1808 103),Z6338,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u53 Z2808 53),(R Z7298 u31 31),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3854,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z982 4),Z5411,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1862 68),Z6442,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R Z2883 u64 64),(R Z7391 u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4339 u109 109),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u32 Z1202 32),(R Z5557 u126 126),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2191,(R Z6710 u64 64),Z2191,Z2191⟩,⟨(R u57 Z3011 57),(R Z7545 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u15 Z505 15),(R Z4628 u109 109),(R u15 Z505 15),(R u15 Z505 15)⟩,⟨Z1374,(R Z5792 u109 109),Z1374,Z1374⟩,⟨(R u112 (R u110 Z2491 110) 112),Z6930,(R u112 (R u110 Z2491 110) 112),(R u112 (R u110 Z2491 110) 112)⟩,⟨Z3375,(R (R Z7795 u31 31) u64 64),Z3375,Z3375⟩⟩,⟨⟨(R u15 Z709 15),(R Z5257 u102 102),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R Z1601 u96 96),Z6114,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R Z2716 u124 124),Z7132,(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3642⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3879,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1023,(R Z5450 u102 102),Z1023,Z1023⟩,⟨(R u103 Z2004 103),Z6494,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2909,Z7428,Z2909,Z2909⟩⟩,⟨⟨(R u4 Z335 4),(R Z4414 u126 126),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 Z1265 121),(R (R Z5666 u102 102) u106 106),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2223,Z6795,Z2223,Z2223⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z7642 u64 64),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R u4 Z557 4),Z4680,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1394,(R (R Z5830 u109 109) u126 126),Z1394,Z1394⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6976,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3493⟩,⟨⟨(R u1 Z814 1),(R Z5288 u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1692 65),Z6226,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u117 Z2737 117),(R Z7193 u31 31),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3710⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4230,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u22 Z1100 22),(R Z5484 u109 109),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z2030,Z6546,Z2030,Z2030⟩,⟨(R u121 Z2932 121),(R Z7467 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4507 u102 102) u126 126),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1310,(R Z5694 u102 102),Z1310,Z1310⟩,⟨(R u60 Z2250 60),(R Z6838 u64 64),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R Z3232 u64 64),Z7675,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z599,(R Z4715 u126 126),Z599,Z599⟩,⟨Z1447,Z5966,Z1447,Z1447⟩,⟨Z2613,Z7024,Z2613,Z2613⟩,Z3540⟩,⟨⟨Z888,(R Z5325 u126 126),Z888,Z888⟩,⟨(R (R Z1764 u102 102) u106 106),(R Z6292 u64 64),(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨(R u53 Z2755 53),Z7254,(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3739⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4290,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1167,(R Z5526 u102 102),Z1167,Z1167⟩,⟨(R u57 Z2095 57),Z6618,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u60 (R u57 Z2949 57) 60),Z7510,(R u60 (R u57 Z2949 57) 60),(R u60 (R u57 Z2949 57) 60)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4582 u106 106) u126 126),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1335,(R (R Z5763 u106 106) u109 109),Z1335,Z1335⟩,⟨(R u15 Z2417 15),Z6898,(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨(R u112 Z3298 112),Z7720,(R u112 Z3298 112),(R u112 Z3298 112)⟩⟩,⟨⟨(R u78 Z686 78),(R Z5212 u106 106),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u32 (R u22 Z1502 22) 32),Z6034,(R u32 (R u22 Z1502 22) 32),(R u32 (R u22 Z1502 22) 32)⟩,⟨(R u60 Z2671 60),Z7076,(R u60 Z2671 60),(R u60 Z2671 60)⟩,Z3593⟩,⟨⟨Z942,(R Z5377 u106 106),Z942,Z942⟩,⟨(R u4 Z1825 4),(R Z6348 u64 64),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2821 53),Z7333,(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3826,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z961,Z5386,Z961,Z961⟩,⟨(R u4 Z1834 4),Z6370,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2843 117),Z7343,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z174 68),(R Z4307 u126 126),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1178,(R Z5542 u106 106),Z1178,Z1178⟩,⟨Z2138,Z6646,Z2138,Z2138⟩,⟨(R u57 Z2954 57),(R Z7521 u64 64),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z450,(R Z4588 u106 106),Z450,Z450⟩,⟨Z1340,(R Z5775 u106 106),Z1340,Z1340⟩,⟨(R u112 (R u103 Z2435 103) 112),Z6906,(R u112 (R u103 Z2435 103) 112),(R u112 (R u103 Z2435 103) 112)⟩,⟨Z3335,(R Z7732 u64 64),Z3335,Z3335⟩⟩,⟨⟨(R u110 (R u78 Z691 78) 110),Z5226,(R u110 (R u78 Z691 78) 110),(R u110 (R u78 Z691 78) 110)⟩,⟨(R u32 (R u22 Z1511 22) 32),Z6062,(R u32 (R u22 Z1511 22) 32),(R u32 (R u22 Z1511 22) 32)⟩,⟨(R u60 Z2681 60),Z7089,(R u60 Z2681 60),(R u60 Z2681 60)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3862,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z990 4),(R Z5421 u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u53 Z1879 53),(R Z6458 u31 31),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2898,Z7405,Z2898,Z2898⟩⟩,⟨⟨(R u22 Z244 22),Z4365,(R u22 Z244 22),(R u22 Z244 22)⟩,⟨(R (R Z1232 u86 86) u96 96),(R (R Z5564 u109 109) u126 126),(R (R Z1232 u86 86) u96 96),(R (R Z1232 u86 86) u96 96)⟩,⟨Z2207,Z6737,Z2207,Z2207⟩,⟨(R u121 Z3036 121),Z7575,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z529,(R Z4636 u109 109),Z529,Z529⟩,⟨Z1381,Z5806,Z1381,Z1381⟩,⟨(R u112 (R u110 Z2496 110) 112),(R Z6937 u31 31),(R u112 (R u110 Z2496 110) 112),(R u112 (R u110 Z2496 110) 112)⟩,⟨Z3417,(R Z7847 u64 64),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z718 15),(R Z5273 u106 106),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u32 Z1618 32),Z6150,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R u53 Z2723 53),Z7176,(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3651⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3884,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1062 117),(R Z5467 u106 106),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u103 Z2010 103),Z6510,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u57 Z2918 57),Z7438,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4474 u102 102) u106 106),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u121 Z1276 121),(R (R Z5672 u102 102) u109 109),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2233,Z6803,Z2233,Z2233⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7647,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4692,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u60 Z1409 60),(R Z5855 u126 126),(R u60 Z1409 60),(R u60 Z1409 60)⟩,⟨Z2585,Z6989,Z2585,Z2585⟩,Z3503⟩,⟨⟨(R u65 Z843 65),Z5306,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1706,Z6246,Z1706,Z1706⟩,⟨(R u117 Z2742 117),Z7220,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3719⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4246 u126 126),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R Z1150 u31 31),(R Z5497 u126 126),(R Z1150 u31 31),(R Z1150 u31 31)⟩,⟨(R (R Z2055 u39 39) u48 48),(R Z6568 u64 64),(R (R Z2055 u39 39) u48 48),(R (R Z2055 u39 39) u48 48)⟩,⟨(R u121 Z2937 121),(R Z7478 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z387,(R Z4512 u102 102),Z387,Z387⟩,⟨Z1317,(R Z5701 u102 102),Z1317,Z1317⟩,⟨(R u112 Z2273 112),(R Z6850 u31 31),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3243,(R Z7687 u64 64),Z3243,Z3243⟩⟩,⟨⟨(R u15 Z615 15),(R Z4731 u126 126),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R Z1473 u31 31),Z5985,(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨Z2639,(R Z7036 u64 64),Z2639,Z2639⟩,Z3563⟩,⟨⟨Z914,(R Z5332 u109 109),Z914,Z914⟩,⟨Z1789,Z6310,Z1789,Z1789⟩,⟨(R u53 (R u22 Z2760 22) 53),(R Z7282 u64 64),(R u53 (R u22 Z2760 22) 53),(R u53 (R u22 Z2760 22) 53)⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3830,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z968,(R (R Z5395 u109 109) u126 126),Z968,Z968⟩,⟨(R u68 Z1848 68),Z6402,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2847 117),(R Z7353 u31 31),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u1 Z186 1),Z4312,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u32 (R u22 Z1184 22) 32),(R Z5547 u106 106),(R u32 (R u22 Z1184 22) 32),(R u32 (R u22 Z1184 22) 32)⟩,⟨(R Z2157 u46 46),Z6666,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),Z7526,(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z464,Z4598,Z464,Z464⟩,⟨(R Z1363 u31 31),(R (R Z5781 u106 106) u126 126),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R u112 (R u110 Z2483 110) 112),(R Z6916 u64 64),(R u112 (R u110 Z2483 110) 112),(R u112 (R u110 Z2483 110) 112)⟩,⟨Z3351,(R Z7747 u64 64),Z3351,Z3351⟩⟩,⟨⟨(R u78 Z695 78),(R Z5233 u126 126),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u78 Z1532 78),Z6078,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2698,(R Z7117 u64 64),Z2698,Z2698⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3868,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1006 68),Z5427,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 (R u103 Z1913 103) 117),Z6474,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨Z2902,Z7420,Z2902,Z2902⟩⟩,⟨⟨Z281,(R Z4374 u102 102),Z281,Z281⟩,⟨(R u57 Z1239 57),(R Z5579 u126 126),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2215,Z6779,Z2215,Z2215⟩,⟨(R u121 Z3040 121),(R Z7596 u64 64),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨Z543,(R (R Z4644 u109 109) u126 126),Z543,Z543⟩,⟨Z1387,(R Z5812 u126 126),Z1387,Z1387⟩,⟨(R u112 Z2500 112),Z6944,(R u112 Z2500 112),(R u112 Z2500 112)⟩,Z3424⟩,⟨⟨(R (R u15 Z731 15) u31 31),Z5279,(R (R u15 Z731 15) u31 31),(R (R u15 Z731 15) u31 31)⟩,⟨(R (R u32 (R Z1628 u31 31) 32) u64 64),Z6174,(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R u32 (R Z1628 u31 31) 32) u64 64)⟩,⟨(R u53 Z2727 53),Z7182,(R u53 Z2727 53),(R u53 Z2727 53)⟩,Z3689⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4190,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1069 117),(R Z5473 u109 109),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u103 Z2023 103),Z6526,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u57 Z2925 57),(R Z7443 u64 64),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4481 u102 102) u109 109),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1288,(R (R Z5678 u102 102) u126 126),Z1288,Z1288⟩,⟨Z2237,(R Z6820 u31 31),Z2237,Z2237⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7654 u31 31),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4703 u126 126),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1423,(R Z5862 u126 126),Z1423,Z1423⟩,⟨Z2602,Z6998,Z2602,Z2602⟩,Z3528⟩,⟨⟨Z864,Z5313,Z864,Z864⟩,⟨Z1726,(R Z6258 u31 31),Z1726,Z1726⟩,⟨(R u117 Z2748 117),Z7235,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3729⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4253,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1157,Z5502,Z1157,Z1157⟩,⟨(R u112 (R u103 Z2064 103) 112),(R Z6592 u31 31),(R u112 (R u103 Z2064 103) 112),(R u112 (R u103 Z2064 103) 112)⟩,⟨(R u121 Z2942 121),Z7486,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4558 u106 106) u109 109),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1328,(R (R Z5753 u106 106) u109 109),Z1328,Z1328⟩,⟨(R Z2318 u46 46),(R Z6877 u64 64),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3255,(R Z7696 u64 64),Z3255,Z3255⟩⟩,⟨⟨(R u78 Z679 78),Z5199,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1495,Z6002,Z1495,Z1495⟩,⟨Z2649,Z7050,Z2649,Z2649⟩,Z3570⟩,⟨⟨Z922,(R (R Z5353 u102 102) u106 106),Z922,Z922⟩,⟨Z1799,Z6318,Z1799,Z1799⟩,⟨(R u117 Z2780 117),Z7295,(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3837,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z976 4),Z5407,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1857 68),Z6418,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2878,(R (R Z7369 u31 31) u64 64),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z208 65),Z4334,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u22 Z1195 22),Z5553,(R u22 Z1195 22),(R u22 Z1195 22)⟩,⟨(R Z2162 u46 46),(R Z6686 u64 64),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u60 (R u57 Z3002 57) 60),(R (R Z7538 u31 31) u64 64),(R u60 (R u57 Z3002 57) 60),(R u60 (R u57 Z3002 57) 60)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4614 u126 126),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1370,(R (R Z5788 u106 106) u126 126),Z1370,Z1370⟩,⟨(R u112 Z2487 112),(R Z6923 u31 31),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3357,(R Z7767 u64 64),Z3357,Z3357⟩⟩,⟨⟨(R u78 Z699 78),(R (R Z5250 u102 102) u109 109),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1594,(R Z6100 u64 64),Z1594,Z1594⟩,⟨(R Z2713 u124 124),Z7125,(R Z2713 u124 124),(R Z2713 u124 124)⟩,Z3635⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3876,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1013 68),(R Z5445 u102 102),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z1945 u46 46),(R Z6490 u64 64),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2906,(R Z7425 u31 31),Z2906,Z2906⟩⟩,⟨⟨(R u103 Z323 103),(R Z4390 u109 109),(R u103 Z323 103),(R u103 Z323 103)⟩,⟨(R u57 Z1253 57),(R Z5586 u126 126),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2220,Z6787,Z2220,Z2220⟩,⟨(R u60 Z3062 60),(R Z7634 u31 31),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4648 u109 109),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1391,(R (R Z5826 u109 109) u126 126),Z1391,Z1391⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6970 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3488⟩,⟨⟨(R u112 (R u78 Z797 78) 112),Z5284,(R u112 (R u78 Z797 78) 112),(R u112 (R u78 Z797 78) 112)⟩,⟨Z1659,Z6206,Z1659,Z1659⟩,⟨(R u53 Z2732 53),Z7190,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3696⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4214 u106 106),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u22 Z1090 22),Z5480,(R u22 Z1090 22),(R u22 Z1090 22)⟩,⟨(R u103 Z2027 103),(R Z6534 u31 31),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u57 Z2929 57),(R Z7458 u31 31),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4493 u102 102),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1302,(R (R (R Z5685 u102 102) u109 109) u126 126),Z1302,Z1302⟩,⟨Z2241,Z6829,Z2241,Z2241⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z7666 u64 64),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z590 68),Z4708,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1444 u124 124),(R Z5871 u126 126),(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨Z2609,(R (R Z7008 u31 31) u64 64),Z2609,Z2609⟩,Z3536⟩,⟨⟨(R u22 Z877 22),(R Z5319 u109 109),(R u22 Z877 22),(R u22 Z877 22)⟩,⟨(R (R Z1760 u102 102) u106 106),Z6282,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u117 Z2752 117),Z7245,(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3735⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4274 u106 106),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1163,(R (R Z5522 u102 102) u106 106),Z1163,Z1163⟩,⟨Z2083,Z6602,Z2083,Z2083⟩,⟨Z2946,Z7502,Z2946,Z2946⟩⟩,⟨⟨(R u65 Z422 65),(R Z4570 u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1332,(R (R Z5759 u106 106) u126 126),Z1332,Z1332⟩,⟨Z2401,Z6890,Z2401,Z2401⟩,⟨Z3260,Z7709,Z3260,Z3260⟩⟩,⟨⟨(R u78 Z683 78),Z5207,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1499,Z6022,Z1499,Z1499⟩,⟨Z2665,Z7070,Z2665,Z2665⟩,Z3579⟩,⟨⟨Z938,(R Z5373 u106 106),Z938,Z938⟩,⟨Z1815,Z6340,Z1815,Z1815⟩,⟨(R u53 Z2810 53),Z7304,(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3858,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u4 Z984 4),(R Z5413 u126 126),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1863 68),(R Z6446 u64 64),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2890,Z7395,Z2890,Z2890⟩⟩,⟨⟨(R u65 Z218 65),Z4346,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1215,Z5558,Z1215,Z1215⟩,⟨Z2193,Z6716,Z2193,Z2193⟩,⟨(R u57 Z3012 57),Z7552,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u15 Z506 15),(R Z4629 u109 109),(R u15 Z506 15),(R u15 Z506 15)⟩,⟨Z1375,(R (R Z5794 u109 109) u126 126),Z1375,Z1375⟩,⟨(R u112 (R u110 Z2492 110) 112),(R Z6931 u64 64),(R u112 (R u110 Z2492 110) 112),(R u112 (R u110 Z2492 110) 112)⟩,⟨Z3376,(R Z7816 u64 64),Z3376,Z3376⟩⟩,⟨⟨(R u15 Z710 15),(R Z5268 u106 106),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R (R Z1602 u79 79) u96 96),Z6122,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨(R Z2717 u124 124),(R Z7136 u64 64),(R Z2717 u124 124),(R Z2717 u124 124)⟩,Z3644⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3880,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 (R u22 Z1027 22) 53),(R (R Z5452 u102 102) u126 126),(R u53 (R u22 Z1027 22) 53),(R u53 (R u22 Z1027 22) 53)⟩,⟨(R u103 Z2005 103),(R Z6497 u31 31),(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨Z2910,Z7429,Z2910,Z2910⟩⟩,⟨⟨(R u4 Z339 4),Z4418,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u121 Z1268 121),(R (R Z5667 u102 102) u106 106),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2224,Z6796,Z2224,Z2224⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7643 u31 31),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4686 u126 126),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u32 Z1395 32),(R Z5831 u109 109),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2560,Z6979,Z2560,Z2560⟩,Z3495⟩,⟨⟨(R u1 Z819 1),(R (R Z5290 u109 109) u126 126),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u65 Z1694 65),(R Z6230 u64 64),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u117 Z2738 117),Z7197,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3712⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4234,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u22 Z1101 22),(R (R Z5486 u109 109) u126 126),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z2042,Z6550,Z2042,Z2042⟩,⟨(R u121 Z2933 121),Z7471,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4508 u102 102) u126 126),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1311,(R (R Z5696 u102 102) u126 126),Z1311,Z1311⟩,⟨(R u60 Z2252 60),(R Z6839 u31 31),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R (R Z3233 u31 31) u64 64),(R Z7677 u64 64),(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩,⟨⟨(R u15 Z611 15),Z4718,(R u15 Z611 15),(R u15 Z611 15)⟩,⟨(R Z1469 u31 31),Z5970,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨Z2623,Z7028,Z2623,Z2623⟩,Z3543⟩,⟨⟨Z899,Z5326,Z899,Z899⟩,⟨Z1765,Z6294,Z1765,Z1765⟩,⟨(R u53 Z2756 53),(R Z7256 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3741⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4294,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1169,(R Z5527 u102 102),Z1169,Z1169⟩,⟨(R u57 Z2102 57),Z6622,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u60 (R u57 Z2950 57) 60),(R Z7511 u64 64),(R u60 (R u57 Z2950 57) 60),(R u60 (R u57 Z2950 57) 60)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4584 u106 106) u126 126),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1336,(R (R Z5764 u106 106) u109 109),Z1336,Z1336⟩,⟨(R u15 Z2420 15),(R Z6900 u64 64),(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨(R (R (R Z3312 u96 96) u124 124) u126 126),(R Z7722 u64 64),(R (R (R Z3312 u96 96) u124 124) u126 126),(R (R (R Z3312 u96 96) u124 124) u126 126)⟩⟩,⟨⟨(R u110 (R u78 Z687 78) 110),(R Z5214 u109 109),(R u110 (R u78 Z687 78) 110),(R u110 (R u78 Z687 78) 110)⟩,⟨(R u32 Z1504 32),Z6046,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u60 Z2674 60),Z7077,(R u60 Z2674 60),(R u60 Z2674 60)⟩,Z3594⟩,⟨⟨Z952,(R Z5378 u106 106),Z952,Z952⟩,⟨(R u4 Z1827 4),Z6350,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2833 117),(R Z7334 u31 31),(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3827,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z964,(R Z5388 u126 126),Z964,Z964⟩,⟨(R u4 Z1836 4),Z6390,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 (R u103 Z2844 103) 117),(R Z7344 u31 31),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u1 Z176 1),Z4309,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1179,(R (R Z5543 u106 106) u109 109),Z1179,Z1179⟩,⟨Z2140,(R Z6650 u64 64),Z2140,Z2140⟩,⟨(R u57 Z2955 57),(R Z7522 u31 31),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z456,(R Z4590 u109 109),Z456,Z456⟩,⟨Z1341,(R (R Z5777 u106 106) u126 126),Z1341,Z1341⟩,⟨(R u103 Z2444 103),Z6907,(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨Z3337,(R Z7735 u31 31),Z3337,Z3337⟩⟩,⟨⟨(R u78 Z692 78),(R Z5227 u109 109),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u32 Z1513 32),(R Z6066 u31 31),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u60 Z2684 60),Z7092,(R u60 Z2684 60),(R u60 Z2684 60)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3863,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z999 68),Z5422,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u53 Z1888 53),Z6462,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2899,Z7408,Z2899,Z2899⟩⟩,⟨⟨(R Z250 u14 14),Z4366,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R Z1233 u96 96),(R Z5565 u109 109),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2210,Z6738,Z2210,Z2210⟩,⟨(R u121 Z3037 121),(R Z7577 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z535,(R (R Z4641 u109 109) u126 126),Z535,Z535⟩,⟨Z1384,Z5807,Z1384,Z1384⟩,⟨(R u112 Z2497 112),Z6940,(R u112 Z2497 112),(R u112 Z2497 112)⟩,⟨Z3418,(R Z7852 u64 64),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z720 15),(R (R Z5275 u106 106) u126 126),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u32 Z1620 32),Z6158,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u53 Z2724 53),Z7177,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3671⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3885,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1064 117),(R Z5469 u106 106),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u103 Z2012 103),Z6513,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u57 Z2920 57),Z7439,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4475 u102 102) u106 106),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u121 Z1277 121),(R Z5674 u102 102),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2234,(R Z6805 u64 64),Z2234,Z2234⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7649,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4696,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u60 (R u32 Z1412 32) 60),Z5856,(R u60 (R u32 Z1412 32) 60),(R u60 (R u32 Z1412 32) 60)⟩,⟨Z2598,(R Z6991 u64 64),Z2598,Z2598⟩,Z3505⟩,⟨⟨(R u65 Z849 65),(R Z5308 u126 126),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1712,Z6249,Z1712,Z1712⟩,⟨(R u117 Z2744 117),Z7227,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3722⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4247 u126 126),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R Z1151 u31 31),Z5498,(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨(R Z2056 u48 48),(R Z6570 u31 31),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u121 Z2938 121),Z7480,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4553 u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1325,(R (R Z5703 u102 102) u126 126),Z1325,Z1325⟩,⟨(R u112 Z2275 112),(R (R Z6855 u31 31) u64 64),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3244,(R Z7688 u31 31),Z3244,Z3244⟩⟩,⟨⟨(R u78 Z631 78),(R Z4732 u126 126),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1476,Z5986,Z1476,Z1476⟩,⟨Z2646,Z7038,Z2646,Z2646⟩,Z3564⟩,⟨⟨(R Z915 u86 86),Z5335,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R Z1790 u39 39),Z6312,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R u53 Z2761 53),(R Z7286 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3832,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z969,(R Z5396 u109 109),Z969,Z969⟩,⟨(R u68 Z1851 68),Z6406,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 (R u103 Z2848 103) 117),Z7359,(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R u65 Z202 65),Z4314,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u22 Z1186 22),(R (R Z5549 u106 106) u126 126),(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨(R Z2159 u46 46),(R Z6670 u64 64),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z2999,Z7528,Z2999,Z2999⟩⟩,⟨⟨(R Z466 u14 14),Z4599,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R Z1364 u31 31),(R Z5782 u106 106),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R u112 (R u110 Z2484 110) 112),Z6917,(R u112 (R u110 Z2484 110) 112),(R u112 (R u110 Z2484 110) 112)⟩,⟨Z3352,(R Z7753 u64 64),Z3352,Z3352⟩⟩,⟨⟨(R u110 (R u78 Z696 78) 110),Z5234,(R u110 (R u78 Z696 78) 110),(R u110 (R u78 Z696 78) 110)⟩,⟨(R (R (R Z1548 u86 86) u96 96) u126 126),Z6082,(R (R (R Z1548 u86 86) u96 96) u126 126),(R (R (R Z1548 u86 86) u96 96) u126 126)⟩,⟨Z2699,Z7120,Z2699,Z2699⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3873,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1008 68),(R Z5429 u126 126),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1928,Z6481,Z1928,Z1928⟩,⟨Z2903,Z7421,Z2903,Z2903⟩⟩,⟨⟨(R u15 Z289 15),(R Z4381 u106 106),(R u15 Z289 15),(R u15 Z289 15)⟩,⟨(R u57 Z1242 57),Z5580,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2216,Z6781,Z2216,Z2216⟩,⟨(R u121 Z3041 121),(R Z7631 u64 64),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R Z544 u79 79),(R Z4645 u109 109),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1388,Z5813,Z1388,Z1388⟩,⟨(R u112 Z2505 112),(R Z6945 u64 64),(R u112 Z2505 112),(R u112 Z2505 112)⟩,Z3427⟩,⟨⟨Z758,Z5280,Z758,Z758⟩,⟨(R (R u32 (R Z1629 u31 31) 32) u64 64),Z6186,(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R u32 (R Z1629 u31 31) 32) u64 64)⟩,⟨(R u53 Z2728 53),Z7185,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3690⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4194,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u22 Z1082 22),Z5475,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R u103 Z2024 103),(R Z6529 u64 64),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u57 Z2926 57),(R Z7444 u31 31),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4483 u102 102) u109 109),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1296,(R Z5679 u102 102),Z1296,Z1296⟩,⟨Z2238,Z6823,Z2238,Z2238⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7655 u31 31),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z586 68),Z4705,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1441 u96 96),(R Z5864 u126 126),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2605,Z6999,Z2605,Z2605⟩,Z3530⟩,⟨⟨(R u22 Z869 22),(R Z5315 u102 102),(R u22 Z869 22),(R u22 Z869 22)⟩,⟨Z1729,(R Z6260 u31 31),Z1729,Z1729⟩,⟨(R u117 Z2749 117),(R Z7237 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3730⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4254,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1158,(R Z5504 u126 126),Z1158,Z1158⟩,⟨(R u112 (R u103 Z2065 103) 112),(R Z6594 u31 31),(R u112 (R u103 Z2065 103) 112),(R u112 (R u103 Z2065 103) 112)⟩,⟨(R u121 Z2943 121),(R Z7487 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4560 u106 106) u109 109),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1329,(R Z5755 u106 106),Z1329,Z1329⟩,⟨(R Z2319 u46 46),(R Z6882 u64 64),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3256,(R Z7702 u31 31),Z3256,Z3256⟩⟩,⟨⟨(R u78 Z680 78),(R Z5200 u109 109),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1496,Z6006,Z1496,Z1496⟩,⟨Z2659,(R Z7052 u64 64),Z2659,Z2659⟩,Z3574⟩,⟨⟨Z924,(R Z5354 u102 102),Z924,Z924⟩,⟨(R u103 Z1802 103),Z6326,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2806,Z7296,Z2806,Z2806⟩,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3840,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z978 4),Z5408,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1859 68),Z6422,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R Z2880 u64 64),Z7385,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4337 u109 109),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u32 (R u22 Z1196 22) 32),Z5554,(R u32 (R u22 Z1196 22) 32),(R u32 (R u22 Z1196 22) 32)⟩,⟨Z2189,Z6702,Z2189,Z2189⟩,⟨(R u60 (R u57 Z3003 57) 60),Z7543,(R u60 (R u57 Z3003 57) 60),(R u60 (R u57 Z3003 57) 60)⟩⟩,⟨⟨Z493,Z4619,Z493,Z493⟩,⟨Z1372,(R Z5790 u109 109),Z1372,Z1372⟩,⟨(R u112 Z2489 112),Z6927,(R u112 Z2489 112),(R u112 Z2489 112)⟩,⟨Z3359,(R Z7768 u64 64),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z706 15),(R Z5254 u102 102),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1597,Z6106,Z1597,Z1597⟩,⟨(R Z2714 u124 124),(R Z7127 u64 64),(R Z2714 u124 124),(R Z2714 u124 124)⟩,Z3637⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3877,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1015 68),(R (R Z5446 u102 102) u109 109),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z1948 u46 46),(R Z6492 u64 64),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2907,Z7426,Z2907,Z2907⟩⟩,⟨⟨(R Z328 u79 79),Z4398,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u57 Z1254 57),(R (R Z5663 u102 102) u106 106),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2221,Z6790,Z2221,Z2221⟩,⟨(R u60 Z3068 60),Z7635,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u4 Z554 4),Z4674,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1392,(R Z5827 u109 109),Z1392,Z1392⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6971,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3489⟩,⟨⟨(R u112 (R u78 Z799 78) 112),(R Z5286 u109 109),(R u112 (R u78 Z799 78) 112),(R u112 (R u78 Z799 78) 112)⟩,⟨(R u1 Z1663 1),Z6214,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2735 53),Z7191,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3707⟩⟩,⟨⟨⟨(R u4 Z146 4),Z4218,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u22 Z1093 22),(R Z5482 u109 109),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨(R u103 Z2028 103),Z6538,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u121 Z2930 121),(R (R Z7460 u31 31) u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4505 u102 102) u126 126),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1305,(R (R Z5686 u102 102) u109 109),Z1305,Z1305⟩,⟨Z2242,Z6831,Z2242,Z2242⟩,⟨(R Z3183 u46 46),(R Z7672 u64 64),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4713 u126 126),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R Z1445 u96 96) u124 124),Z5954,(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨Z2610,(R Z7015 u64 64),Z2610,Z2610⟩,Z3538⟩,⟨⟨Z879,Z5322,Z879,Z879⟩,⟨(R Z1762 u106 106),Z6286,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2753,(R Z7247 u64 64),Z2753,Z2753⟩,Z3737⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4275 u106 106),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1164,(R Z5523 u102 102),Z1164,Z1164⟩,⟨(R u57 Z2086 57),Z6606,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u60 (R u57 Z2947 57) 60),(R Z7503 u31 31),(R u60 (R u57 Z2947 57) 60),(R u60 (R u57 Z2947 57) 60)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4574 u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1333,(R Z5760 u106 106),Z1333,Z1333⟩,⟨Z2413,Z6891,Z2413,Z2413⟩,⟨Z3261,(R Z7711 u64 64),Z3261,Z3261⟩⟩,⟨⟨(R u78 Z684 78),Z5208,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1500,(R Z6026 u64 64),Z1500,Z1500⟩,⟨Z2666,Z7071,Z2666,Z2666⟩,Z3589⟩,⟨⟨Z940,(R (R Z5374 u106 106) u109 109),Z940,Z940⟩,⟨Z1818,Z6342,Z1818,Z1818⟩,⟨(R u53 Z2817 53),(R Z7306 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3859,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z986 4),Z5414,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1864 68),Z6450,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2894,(R Z7396 u64 64),Z2894,Z2894⟩⟩,⟨⟨(R u65 Z219 65),Z4350,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1218,(R Z5560 u109 109),Z1218,Z1218⟩,⟨Z2194,Z6725,Z2194,Z2194⟩,⟨(R u57 Z3013 57),Z7554,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u15 Z512 15),(R Z4630 u109 109),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1376,(R Z5795 u109 109),Z1376,Z1376⟩,⟨(R u112 (R u110 Z2493 110) 112),Z6934,(R u112 (R u110 Z2493 110) 112),(R u112 (R u110 Z2493 110) 112)⟩,⟨Z3412,(R Z7831 u64 64),Z3412,Z3412⟩⟩,⟨⟨(R u15 Z712 15),(R (R Z5269 u106 106) u109 109),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R (R Z1603 u79 79) u96 96),Z6126,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R Z2718 u124 124),(R Z7142 u31 31),(R Z2718 u124 124),(R Z2718 u124 124)⟩,Z3645⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3881,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 (R u22 Z1030 22) 53),(R Z5453 u102 102),(R u53 (R u22 Z1030 22) 53),(R u53 (R u22 Z1030 22) 53)⟩,⟨(R u103 Z2007 103),(R Z6498 u31 31),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2911,Z7431,Z2911,Z2911⟩⟩,⟨⟨(R u4 Z340 4),Z4419,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u121 Z1270 121),(R (R Z5668 u102 102) u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2225,(R Z6797 u31 31),Z2225,Z2225⟩,⟨(R (R u60 Z3075 60) u64 64),Z7644,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u4 Z561 4),Z4689,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u60 Z1398 60),(R (R Z5833 u109 109) u126 126),(R u60 Z1398 60),(R u60 Z1398 60)⟩,⟨Z2576,(R Z6981 u64 64),Z2576,Z2576⟩,Z3498⟩,⟨⟨(R u1 Z823 1),(R Z5291 u109 109),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1698 65),Z6234,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u117 Z2739 117),Z7199,(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3713⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4238,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1129,(R Z5487 u109 109),Z1129,Z1129⟩,⟨Z2046,Z6560,Z2046,Z2046⟩,⟨(R u121 Z2934 121),Z7474,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4509 u102 102),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1313,(R Z5697 u102 102),Z1313,Z1313⟩,⟨(R u60 Z2256 60),Z6840,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R (R Z3234 u31 31) u64 64),Z7679,(R (R Z3234 u31 31) u64 64),(R (R Z3234 u31 31) u64 64)⟩⟩,⟨⟨(R u15 Z612 15),Z4720,(R u15 Z612 15),(R u15 Z612 15)⟩,⟨(R Z1470 u31 31),Z5974,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2634,(R Z7030 u64 64),Z2634,Z2634⟩,Z3555⟩,⟨⟨Z905,(R Z5328 u102 102),Z905,Z905⟩,⟨Z1779,Z6301,Z1779,Z1779⟩,⟨(R u53 (R u22 Z2757 22) 53),(R Z7262 u31 31),(R u53 (R u22 Z2757 22) 53),(R u53 (R u22 Z2757 22) 53)⟩,Z3754⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4298,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1172,(R Z5528 u102 102),Z1172,Z1172⟩,⟨(R u121 Z2123 121),(R Z6626 u64 64),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2951 57),Z7514,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4585 u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1337,(R (R (R Z5766 u106 106) u109 109) u126 126),Z1337,Z1337⟩,⟨(R (R Z2422 u39 39) u48 48),Z6901,(R (R Z2422 u39 39) u48 48),(R (R Z2422 u39 39) u48 48)⟩,⟨Z3317,Z7724,Z3317,Z3317⟩⟩,⟨⟨(R u110 (R u78 Z688 78) 110),Z5218,(R u110 (R u78 Z688 78) 110),(R u110 (R u78 Z688 78) 110)⟩,⟨(R u22 Z1505 22),Z6050,(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R u60 Z2675 60),Z7079,(R u60 Z2675 60),(R u60 Z2675 60)⟩,Z3595⟩,⟨⟨Z954,(R (R Z5380 u106 106) u126 126),Z954,Z954⟩,⟨(R u4 Z1828 4),Z6354,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2834 117),Z7337,(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3828,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z966,(R Z5392 u109 109),Z966,Z966⟩,⟨(R u4 Z1837 4),Z6394,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2845 117),Z7350,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u1 Z180 1),Z4310,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1181,(R Z5545 u106 106),Z1181,Z1181⟩,⟨Z2145,Z6654,Z2145,Z2145⟩,⟨(R u57 Z2956 57),Z7523,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4591 u109 109),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1343,(R Z5778 u106 106),Z1343,Z1343⟩,⟨(R u112 (R u110 Z2481 110) 112),(R Z6908 u31 31),(R u112 (R u110 Z2481 110) 112),(R u112 (R u110 Z2481 110) 112)⟩,⟨Z3339,(R Z7738 u31 31),Z3339,Z3339⟩⟩,⟨⟨(R u110 (R u78 Z693 78) 110),Z5230,(R u110 (R u78 Z693 78) 110),(R u110 (R u78 Z693 78) 110)⟩,⟨(R u32 (R u22 Z1515 22) 32),Z6070,(R u32 (R u22 Z1515 22) 32),(R u32 (R u22 Z1515 22) 32)⟩,⟨Z2689,Z7107,Z2689,Z2689⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3864,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1002 68),(R Z5423 u109 109),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u53 Z1891 53),Z6466,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2900,(R Z7410 u64 64),Z2900,Z2900⟩⟩,⟨⟨(R u78 Z256 78),Z4367,(R u78 Z256 78),(R u78 Z256 78)⟩,⟨(R (R Z1234 u86 86) u96 96),(R Z5575 u126 126),(R (R Z1234 u86 86) u96 96),(R (R Z1234 u86 86) u96 96)⟩,⟨Z2212,Z6745,Z2212,Z2212⟩,⟨(R u121 Z3038 121),(R Z7587 u64 64),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R Z540 u79 79),(R (R Z4642 u109 109) u126 126),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1385,(R Z5809 u126 126),Z1385,Z1385⟩,⟨(R u112 Z2498 112),Z6941,(R u112 Z2498 112),(R u112 Z2498 112)⟩,Z3420⟩,⟨⟨(R u15 Z723 15),(R Z5276 u106 106),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u32 Z1623 32),Z6162,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u53 Z2725 53),Z7178,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3675⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3886,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1065 117),(R (R Z5471 u106 106) u126 126),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u103 Z2018 103),Z6514,(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u57 Z2921 57),Z7441,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4476 u102 102) u106 106),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u121 Z1279 121),(R Z5675 u102 102),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2235,Z6818,Z2235,Z2235⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7650,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4701 u126 126),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u60 (R u32 Z1413 32) 60),(R Z5858 u126 126),(R u60 (R u32 Z1413 32) 60),(R u60 (R u32 Z1413 32) 60)⟩,⟨Z2600,(R Z6992 u31 31),Z2600,Z2600⟩,Z3506⟩,⟨⟨(R u65 Z851 65),Z5309,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1717,Z6250,Z1717,Z1717⟩,⟨(R u117 Z2745 117),Z7228,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3724⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4250,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R Z1153 u31 31),Z5499,(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R u112 (R u103 Z2061 103) 112),(R Z6578 u31 31),(R u112 (R u103 Z2061 103) 112),(R u112 (R u103 Z2061 103) 112)⟩,⟨(R u121 Z2939 121),Z7481,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4554 u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1326,(R Z5704 u102 102),Z1326,Z1326⟩,⟨(R (R Z2292 u106 106) u124 124),Z6860,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3246,Z7691,Z3246,Z3246⟩⟩,⟨⟨(R u78 Z633 78),Z5194,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1485,Z5990,Z1485,Z1485⟩,⟨Z2647,Z7043,Z2647,Z2647⟩,Z3566⟩,⟨⟨(R Z916 u86 86),(R Z5338 u126 126),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R u103 Z1796 103),(R Z6314 u31 31),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u53 (R u22 Z2762 22) 53),Z7290,(R u53 (R u22 Z2762 22) 53),(R u53 (R u22 Z2762 22) 53)⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3833,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z970,Z5403,Z970,Z970⟩,⟨(R u68 Z1853 68),Z6410,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2859,(R Z7361 u64 64),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z206 65),(R Z4322 u102 102),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u32 Z1191 32),(R Z5550 u106 106),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2160,Z6678,Z2160,Z2160⟩,⟨(R u60 (R u57 Z3000 57) 60),(R Z7530 u64 64),(R u60 (R u57 Z3000 57) 60),(R u60 (R u57 Z3000 57) 60)⟩⟩,⟨⟨(R u78 Z472 78),Z4600,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R Z1366 u31 31),(R (R Z5784 u106 106) u126 126),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R u112 Z2485 112),Z6920,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3353,(R Z7758 u64 64),Z3353,Z3353⟩⟩,⟨⟨(R u110 (R u78 Z697 78) 110),(R (R Z5248 u102 102) u106 106),(R u110 (R u78 Z697 78) 110),(R u110 (R u78 Z697 78) 110)⟩,⟨Z1590,Z6094,Z1590,Z1590⟩,⟨Z2704,Z7122,Z2704,Z2704⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3874,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1010 68),Z5430,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1937,Z6482,Z1937,Z1937⟩,⟨Z2904,Z7423,Z2904,Z2904⟩⟩,⟨⟨(R u15 Z295 15),(R Z4382 u106 106),(R u15 Z295 15),(R u15 Z295 15)⟩,⟨(R u57 Z1248 57),(R Z5582 u126 126),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2217,Z6782,Z2217,Z2217⟩,⟨(R u60 Z3060 60),(R Z7632 u64 64),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R Z545 u79 79),(R Z4646 u109 109),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1389,(R Z5816 u126 126),Z1389,Z1389⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6948,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3460⟩,⟨⟨(R u32 (R u15 Z764 15) 32),Z5281,(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R (R u32 (R Z1630 u31 31) 32) u64 64),Z6194,(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R u32 (R Z1630 u31 31) 32) u64 64)⟩,⟨(R u53 Z2729 53),Z7186,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3691⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4198,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u22 Z1087 22),Z5477,(R u22 Z1087 22),(R u22 Z1087 22)⟩,⟨(R u103 Z2025 103),(R Z6530 u64 64),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u57 Z2927 57),Z7450,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4490 u102 102),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1299,(R (R Z5682 u102 102) u109 109),Z1299,Z1299⟩,⟨Z2239,Z6826,Z2239,Z2239⟩,⟨(R Z3180 u64 64),(R Z7657 u31 31),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u68 Z587 68),Z4706,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R Z1442 u96 96) u124 124),Z5865,(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨Z2607,(R Z7000 u64 64),Z2607,Z2607⟩,Z3531⟩,⟨⟨(R u22 Z871 22),(R Z5317 u106 106),(R u22 Z871 22),(R u22 Z871 22)⟩,⟨Z1734,Z6262,Z1734,Z1734⟩,⟨(R u117 Z2750 117),Z7238,(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3732⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4255,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1160,Z5505,Z1160,Z1160⟩,⟨(R u112 Z2073 112),(R (R Z6598 u31 31) u64 64),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u121 Z2944 121),(R Z7488 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4566 u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1330,(R Z5756 u106 106),Z1330,Z1330⟩,⟨(R Z2320 u46 46),Z6884,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3258,(R (R Z7704 u31 31) u64 64),Z3258,Z3258⟩⟩,⟨⟨(R u78 Z681 78),Z5204,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1497,Z6010,Z1497,Z1497⟩,⟨Z2660,(R Z7067 u64 64),Z2660,Z2660⟩,Z3575⟩,⟨⟨Z930,(R (R Z5361 u102 102) u126 126),Z930,Z930⟩,⟨(R u103 Z1803 103),Z6330,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R u53 Z2807 53),Z7297,(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3841,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z980 4),(R Z5410 u126 126),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1860 68),Z6430,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R Z2881 u64 64),(R Z7387 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4338 u109 109),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u32 (R u22 Z1197 22) 32),Z5555,(R u32 (R u22 Z1197 22) 32),(R u32 (R u22 Z1197 22) 32)⟩,⟨Z2190,(R Z6708 u64 64),Z2190,Z2190⟩,⟨(R u57 Z3010 57),Z7544,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u15 Z500 15),Z4620,(R u15 Z500 15),(R u15 Z500 15)⟩,⟨Z1373,(R Z5791 u109 109),Z1373,Z1373⟩,⟨(R u112 Z2490 112),Z6929,(R u112 Z2490 112),(R u112 Z2490 112)⟩,⟨Z3373,(R (R Z7790 u31 31) u64 64),Z3373,Z3373⟩⟩,⟨⟨(R u15 Z707 15),(R (R Z5256 u102 102) u126 126),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R (R Z1600 u79 79) u96 96),Z6110,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨Z2715,Z7131,Z2715,Z2715⟩,Z3641⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3878,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1016 68),(R Z5448 u102 102),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z1949 u46 46),Z6493,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2908,Z7427,Z2908,Z2908⟩⟩,⟨⟨Z334,Z4406,Z334,Z334⟩,⟨Z1256,(R (R (R Z5664 u102 102) u106 106) u109 109),Z1256,Z1256⟩,⟨Z2222,(R Z6792 u64 64),Z2222,Z2222⟩,⟨(R u60 Z3072 60),Z7640,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u4 Z555 4),Z4676,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1393,(R Z5828 u109 109),Z1393,Z1393⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6972,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3491⟩,⟨⟨Z811,(R Z5287 u109 109),Z811,Z811⟩,⟨(R u65 Z1689 65),Z6222,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2736 53),Z7192,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3708⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z4222 u109 109),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u22 Z1098 22),(R Z5483 u109 109),(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨(R u103 Z2029 103),Z6542,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u121 Z2931 121),Z7465,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4506 u102 102) u126 126),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1309,(R Z5693 u102 102),Z1309,Z1309⟩,⟨(R u60 Z2245 60),Z6836,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3211,Z7673,Z3211,Z3211⟩⟩,⟨⟨Z595,(R Z4714 u126 126),Z595,Z595⟩,⟨(R (R Z1446 u96 96) u124 124),Z5962,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2611,(R Z7021 u64 64),Z2611,Z2611⟩,Z3539⟩,⟨⟨(R u22 Z882 22),Z5323,(R u22 Z882 22),(R u22 Z882 22)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z6290 u64 64),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u53 Z2754 53),(R Z7248 u31 31),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3738⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4278,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1165,(R (R Z5524 u102 102) u109 109),Z1165,Z1165⟩,⟨(R u57 Z2089 57),Z6610,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u60 (R u57 Z2948 57) 60),Z7504,(R u60 (R u57 Z2948 57) 60),(R u60 (R u57 Z2948 57) 60)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4581 u106 106) u126 126),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1334,(R (R Z5762 u106 106) u109 109),Z1334,Z1334⟩,⟨(R u15 Z2414 15),(R Z6892 u31 31),(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3263,(R Z7717 u64 64),Z3263,Z3263⟩⟩,⟨⟨(R u110 (R u78 Z685 78) 110),(R Z5210 u102 102),(R u110 (R u78 Z685 78) 110),(R u110 (R u78 Z685 78) 110)⟩,⟨(R u32 Z1501 32),Z6030,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u60 Z2668 60),(R Z7073 u31 31),(R u60 Z2668 60),(R u60 Z2668 60)⟩,Z3591⟩,⟨⟨Z941,(R Z5376 u106 106),Z941,Z941⟩,⟨(R u4 Z1822 4),(R Z6346 u64 64),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2819 53),Z7332,(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3860,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z987 4),(R Z5417 u126 126),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1865,Z6454,Z1865,Z1865⟩,⟨Z2895,(R Z7402 u31 31),Z2895,Z2895⟩⟩,⟨⟨Z225,Z4354,Z225,Z225⟩,⟨(R (R Z1229 u86 86) u96 96),(R Z5561 u109 109),(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨Z2196,Z6733,Z2196,Z2196⟩,⟨(R u57 Z3014 57),Z7558,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z517,(R Z4631 u109 109),Z517,Z517⟩,⟨Z1377,Z5802,Z1377,Z1377⟩,⟨(R u112 (R u110 Z2494 110) 112),Z6935,(R u112 (R u110 Z2494 110) 112),(R u112 (R u110 Z2494 110) 112)⟩,⟨Z3413,(R Z7836 u64 64),Z3413,Z3413⟩⟩,⟨⟨(R u15 Z714 15),(R Z5271 u106 106),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R (R Z1604 u79 79) u96 96),Z6130,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R u53 Z2721 53),(R (R Z7144 u31 31) u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3647⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3882,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 (R u22 Z1032 22) 53),(R Z5464 u106 106),(R u53 (R u22 Z1032 22) 53),(R u53 (R u22 Z1032 22) 53)⟩,⟨(R u103 Z2008 103),Z6501,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u57 Z2914 57),(R Z7433 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z341 4),Z4420,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u121 Z1271 121),(R (R (R Z5670 u102 102) u106 106) u126 126),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2228,Z6798,Z2228,Z2228⟩,⟨(R (R u60 Z3078 60) u64 64),Z7645,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R u4 Z563 4),Z4690,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u60 (R u32 Z1401 32) 60),(R Z5834 u109 109),(R u60 (R u32 Z1401 32) 60),(R u60 (R u32 Z1401 32) 60)⟩,⟨Z2581,Z6982,Z2581,Z2581⟩,Z3500⟩,⟨⟨(R u1 Z825 1),Z5302,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1700 65),Z6238,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u117 Z2740 117),(R Z7201 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3716⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4240,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1130,Z5494,Z1130,Z1130⟩,⟨(R (R Z2052 u39 39) u48 48),Z6562,(R (R Z2052 u39 39) u48 48),(R (R Z2052 u39 39) u48 48)⟩,⟨(R u121 Z2935 121),Z7476,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4510 u102 102),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1314,(R Z5698 u102 102),Z1314,Z1314⟩,⟨(R u60 Z2258 60),Z6845,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R (R Z3235 u31 31) u64 64),(R Z7681 u64 64),(R (R Z3235 u31 31) u64 64),(R (R Z3235 u31 31) u64 64)⟩⟩,⟨⟨(R u15 Z613 15),(R Z4729 u126 126),(R u15 Z613 15),(R u15 Z613 15)⟩,⟨(R Z1471 u31 31),Z5978,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2635,Z7034,Z2635,Z2635⟩,Z3557⟩,⟨⟨(R Z911 u86 86),(R Z5330 u106 106),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R Z1787 u39 39),Z6302,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u53 Z2758 53),(R (R Z7264 u31 31) u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3756⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4305 u126 126),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1174,(R (R Z5530 u102 102) u126 126),Z1174,Z1174⟩,⟨(R u121 Z2125 121),Z6634,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2952 57),Z7516,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z436,(R Z4586 u106 106),Z436,Z436⟩,⟨Z1338,(R (R Z5767 u106 106) u109 109),Z1338,Z1338⟩,⟨(R u112 (R u103 Z2432 103) 112),Z6902,(R u112 (R u103 Z2432 103) 112),(R u112 (R u103 Z2432 103) 112)⟩,⟨Z3319,(R Z7726 u64 64),Z3319,Z3319⟩⟩,⟨⟨(R u78 Z689 78),(R Z5223 u102 102),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1507,Z6054,Z1507,Z1507⟩,⟨(R u60 Z2677 60),(R Z7081 u64 64),(R u60 Z2677 60),(R u60 Z2677 60)⟩,Z3596⟩,⟨⟨Z956,(R Z5381 u106 106),Z956,Z956⟩,⟨(R u4 Z1831 4),Z6358,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 (R u103 Z2835 103) 117),Z7340,(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩,Z3809⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32619 ok32619)
