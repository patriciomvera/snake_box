import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s35132 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3227941) (lf 8191201135623248773156) (lf 90117)) (node (lf 34636696870935) (lf 119857371365406) (lf 34636696870935) (lf 34636696870935)) (node (lf 16980091053) (lf 1130491477332590612) (lf 16980091053) (lf 16980091053)) (node (lf 52232909938719) (lf 6789068429939049660430) (lf 52232909938719) (lf 52232909938719))) (node (node (lf 1646725) (lf 3490133) (lf 8191291220809935880252) (lf 1646725)) (node (lf 125905692598437) (lf 139650057355316) (lf 125905692598437) (lf 125905692598437)) (node (lf 5973286981) (lf 1022424878290599968) (lf 5973286981) (lf 5973286981)) (node (lf 1062977070778040516) (lf 6789077440436839301140) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 10805715085) (lf 963857187447488519) (lf 10805715085) (lf 10805715085)) (node (lf 95119232770189) (lf 14227767372) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912791167120) (lf 1130512370469748792) (lf 114912791167120) (lf 114912791167120)) (node (lf 7449927759) (lf 8191093041535610290198) (lf 7449927759) (lf 7449927759))) (node (node (lf 12416393365) (lf 15301640197) (lf 12416393365) (lf 12416393365)) (node (lf 101716973740181) (lf 9371927891819419615318) (lf 101716973740181) (lf 101716973740181)) (node (lf 999917878962077846) (lf 1022439175700070488) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 1139548160517701820) (lf 8191246166121964421146) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 1204359) (lf 3309873) (lf 8191210143922015158310) (lf 1204359)) (node (lf 88521357582479) (lf 9298140884738121613342) (lf 88521357582479) (lf 88521357582479)) (node (lf 13356277955) (lf 1022439171136667668) (lf 13356277955) (lf 13356277955)) (node (lf 140202699579551) (lf 8117243010447808053262) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 10403029131) (lf 3514795) (lf 8560280146579838173246) (lf 10403029131)) (node (lf 15503515811) (lf 12482723894) (lf 15503515811) (lf 15503515811)) (node (lf 5302231115) (lf 846766896543399972) (lf 5302231115) (lf 5302231115)) (node (lf 13282128667113555558440) (lf 6936714443421567451156) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 10403111059) (lf 1144008872278605868) (lf 10403111059) (lf 10403111059)) (node (lf 11879669927) (lf 126458065109076) (lf 11879669927) (lf 11879669927)) (node (lf 8043744303020015894674) (lf 936852083230507068) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 974899) (lf 7969840199041750106134) (lf 974899) (lf 974899))) (node (node (lf 14698143899) (lf 117656804573260) (lf 14698143899) (lf 14698143899)) (node (lf 31339772698647) (lf 1022398488668962828) (lf 31339772698647) (lf 31339772698647)) (node (lf 50033349713947) (lf 6936651388628737638412) (lf 50033349713947) (lf 50033349713947)) (node (lf 3326211) (lf 8191102054232423186464) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1351813) (lf 3440955) (lf 8117450194722365145136) (lf 1351813)) (node (lf 7010483411371519295630) (lf 117659287601196) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 97926681115943860034904068) (lf 972859989528608790) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 6376005665) (lf 6936696425724523053070) (lf 6376005665) (lf 6376005665))) (node (node (lf 11611021453) (lf 3506539) (lf 11611021453) (lf 11611021453)) (node (lf 15637749927) (lf 1144030862041055286) (lf 15637749927) (lf 15637749927)) (node (lf 100344827939109294114947140) (lf 1130506871703568422) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 893003) (lf 8191237155624174780436) (lf 893003) (lf 893003))) (node (node (lf 14295441557) (lf 442375) (lf 14295441557) (lf 14295441557)) (node (lf 167129056083984) (lf 139654889193596) (lf 167129056083984) (lf 167129056083984)) (node (lf 121510599237829) (lf 1130517868430622782) (lf 121510599237829) (lf 121510599237829)) (node (lf 7852564533) (lf 8117504223624242528278) (lf 7852564533) (lf 7852564533))) (node (node (lf 14832328853) (lf 1135023663390621780) (lf 14832328853) (lf 14832328853)) (node (lf 1531963) (lf 1130522263121756172) (lf 1531963) (lf 1531963)) (node (lf 9224371956933029609626) (lf 8191075021639542636556) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3162383) (lf 8191201133424225517600) (lf 3162383) (lf 3162383)))) (node (node (node (lf 598021) (lf 3227975) (lf 8117504242315940200504) (lf 598021)) (node (lf 11476967587) (lf 9371927868729675431980) (lf 11476967587) (lf 11476967587)) (node (lf 98531217821735768159698950) (lf 1022438072027676698) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 811075) (lf 6936804512115580141582) (lf 811075) (lf 811075))) (node (node (lf 7600770206283894702214) (lf 3506557) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12550758563) (lf 126456320278586) (lf 12550758563) (lf 12550758563)) (node (lf 114912858267791) (lf 1022421580829409328) (lf 114912858267791) (lf 114912858267791)) (node (lf 1663147) (lf 8191048005539336503318) (lf 1663147) (lf 1663147))) (node (node (lf 1253401) (lf 13825064965) (lf 1253401) (lf 1253401)) (node (lf 12148170899) (lf 9371909873022863589454) (lf 12148170899) (lf 12148170899)) (node (lf 52232641372183) (lf 1022435875957178438) (lf 52232641372183) (lf 52232641372183)) (node (lf 1040507) (lf 8191075029336124031002) (lf 1040507) (lf 1040507))) (node (node (lf 990895282853200020) (lf 1135033558995271782) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 9224227824150619963546) (lf 1022418280012775438) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16980353243) (lf 7010609501709550452748) (lf 16980353243) (lf 16980353243)) (node (lf 3293463) (lf 8117540257918819696672) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 286727) (lf 3211559) (lf 8191246171619522560036) (lf 286727)) (node (lf 52231030431771) (lf 139648580960286) (lf 52231030431771) (lf 52231030431771)) (node (lf 69823216705591) (lf 1022418280415428628) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825364418639) (lf 8191020979543525720078) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 1384601) (lf 3473751) (lf 8191345264005464424508) (lf 1384601)) (node (lf 8412490009117514285188) (lf 9371873829932193398836) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 7047159881) (lf 1022431475360464928) (lf 7047159881) (lf 7047159881)) (node (lf 1892455) (lf 7969669061156398088212) (lf 1892455) (lf 1892455))) (node (node (lf 14027071633) (lf 1134993975837704199) (lf 14027071633) (lf 14027071633)) (node (lf 103915728511117) (lf 15435874380) (lf 103915728511117) (lf 103915728511117)) (node (lf 6107619411) (lf 1130524465097834552) (lf 6107619411) (lf 6107619411)) (node (lf 15906513073) (lf 8191102048734865047574) (lf 15906513073) (lf 15906513073))) (node (node (lf 14564139161) (lf 15436128358) (lf 14564139161) (lf 14564139161)) (node (lf 103916265447589) (lf 9298194958719975735382) (lf 103916265447589) (lf 103916265447589)) (node (lf 5973401625) (lf 1130525567025397852) (lf 5973401625) (lf 5973401625)) (node (lf 69826975227999) (lf 8191327230915257237530) (lf 69826975227999) (lf 69826975227999)))) (node (node (node (lf 1335435) (lf 3473717) (lf 8191291208715307974694) (lf 1335435)) (node (lf 122606352326799) (lf 98967589650476) (lf 122606352326799) (lf 122606352326799)) (node (lf 14161600707) (lf 1130491477466808342) (lf 14161600707) (lf 14161600707)) (node (lf 1144036915530088606) (lf 6493947546356924235790) (lf 1144036915530088606) (lf 1144036915530088606))) (node (node (lf 11476787339) (lf 3506533) (lf 8191291225207982391364) (lf 11476787339)) (node (lf 3288670247) (lf 622646) (lf 3288670247) (lf 3288670247)) (node (lf 6107553867) (lf 1022424878559035428) (lf 6107553867) (lf 6107553867)) (node (lf 15638257893) (lf 6936768486617095995412) (lf 15638257893) (lf 15638257893))) (node (node (lf 14161240211) (lf 12080021511) (lf 14161240211) (lf 14161240211)) (node (lf 11879637135) (lf 125358687682646) (lf 11879637135) (lf 11879637135)) (node (lf 51133264076821) (lf 1022435875286089788) (lf 51133264076821) (lf 51133264076821)) (node (lf 111830139851395718072385586) (lf 7231979443291280621590) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14698111115) (lf 138547525812300) (lf 14698111115) (lf 14698111115)) (node (lf 93696104703966975552176150) (lf 1130491476795719692) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 104576584816600607743361050) (lf 8117243009348296425484) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3178761) (lf 7674638256163890004000) (lf 3178761) (lf 3178761)))) (node (node (node (lf 188423) (lf 3244349) (lf 8117504237917893689392) (lf 188423)) (node (lf 8191210140077751713934) (lf 138550008840236) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1026930679425286276) (lf 1022439171270885398) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 6241853473) (lf 7674566188674247294990) (lf 6241853473) (lf 6241853473))) (node (node (lf 81605370651179753903570950) (lf 3391859) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 12416589993) (lf 1144034160575987766) (lf 12416589993) (lf 12416589993)) (node (lf 100344827939109294114897932) (lf 1130512369261789222) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 811083) (lf 8191327227616722354196) (lf 811083) (lf 811083))) (node (node (lf 47830836387863) (lf 125353386082358) (lf 47830836387863) (lf 47830836387863)) (node (lf 1450153) (lf 1135023662652096588) (lf 1450153) (lf 1450153)) (node (lf 990910679573217476) (lf 1130525565012131902) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 8523800631) (lf 8191345243114743496726) (lf 8523800631) (lf 8523800631))) (node (node (lf 10805747853) (lf 1144031962157006934) (lf 10805747853) (lf 10805747853)) (node (lf 94905178124558541550665754) (lf 1130525561656688652) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6241869909) (lf 8191093036038052151308) (lf 6241869909) (lf 6241869909)) (node (lf 3293455) (lf 8117423164328507850784) (lf 3293455) (lf 3293455)))) (node (node (node (lf 335897) (lf 3375437) (lf 7231979464182001549372) (lf 335897)) (node (lf 12013887651) (lf 1135006070465806388) (lf 12013887651) (lf 12013887651)) (node (lf 127008023109831) (lf 1130493677161185312) (lf 127008023109831) (lf 127008023109831)) (node (lf 1859779) (lf 8117414147233648443406) (lf 1859779) (lf 1859779))) (node (node (lf 3288473615) (lf 3473791) (lf 3288473615) (lf 3288473615)) (node (lf 24741897609229) (lf 1135009369000869946) (lf 24741897609229) (lf 24741897609229)) (node (lf 122609439662223) (lf 1022435874480783408) (lf 122609439662223) (lf 122609439662223)) (node (lf 7315693645) (lf 6789122477532624715798) (lf 7315693645) (lf 7315693645))) (node (node (lf 5972893719) (lf 14227767301) (lf 5972893719) (lf 5972893719)) (node (lf 1482805) (lf 9371972923417646891086) (lf 1482805) (lf 1482805)) (node (lf 122610110882003) (lf 1022439174492110918) (lf 122610110882003) (lf 122610110882003)) (node (lf 2089211) (lf 8191102050933888303130) (lf 2089211) (lf 2089211))) (node (node (lf 1302559) (lf 94568603549726) (lf 1302559) (lf 1302559)) (node (lf 33539064504365) (lf 1130506870092955662) (lf 33539064504365) (lf 33539064504365)) (node (lf 6376087639) (lf 8191201122429109239820) (lf 6376087639) (lf 6376087639)) (node (lf 3244315) (lf 8560289137286418513952) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 548875) (lf 3326247) (lf 8117540260117842952228) (lf 548875)) (node (lf 52231030431759) (lf 7896134291938117009438) (lf 52231030431759) (lf 52231030431759)) (node (lf 12819325087) (lf 1130507970007253012) (lf 12819325087) (lf 12819325087)) (node (lf 122610245099727) (lf 6493929531958414721038) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 1138699) (lf 3359067) (lf 8191237178713918963774) (lf 1138699)) (node (lf 1368103) (lf 9371900851529957670964) (lf 1368103) (lf 1368103)) (node (lf 15638012103) (lf 1022438072430329888) (lf 15638012103) (lf 15638012103)) (node (lf 128108608413863) (lf 7674539170375017906196) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1812111379) (lf 810742499852582956) (lf 1812111379) (lf 1812111379)) (node (lf 130304812884133) (lf 117661569302606) (lf 130304812884133) (lf 130304812884133)) (node (lf 14698586323) (lf 855787289937690684) (lf 14698586323) (lf 14698586323)) (node (lf 129757943038128) (lf 8191147084731138834454) (lf 129757943038128) (lf 129757943038128))) (node (node (lf 50031738707979) (lf 16912449543) (lf 50031738707979) (lf 50031738707979)) (node (lf 846777897163571364) (lf 9298185953719744233562) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 14564384921) (lf 6493893502061884063756) (lf 14564384921) (lf 14564384921)) (node (lf 17114808510) (lf 6493992592248802672672) (lf 17114808510) (lf 17114808510)))) (node (node (node (lf 1597603) (lf 3522871) (lf 6936804530807277813808) (lf 1597603)) (node (lf 122606218076311) (lf 9371756731943835041836) (lf 122606218076311) (lf 122606218076311)) (node (lf 55530505150531) (lf 846759199962005526) (lf 55530505150531) (lf 55530505150531)) (node (lf 6376104025) (lf 7231817309306648477710) (lf 6376104025) (lf 6376104025))) (node (node (lf 7453250302387237781643) (lf 3178857) (lf 8191327255104513048646) (lf 7453250302387237781643)) (node (lf 3825541157) (lf 14630469686) (lf 3825541157) (lf 3825541157)) (node (lf 14698504387) (lf 1022435873675477028) (lf 14698504387) (lf 14698504387)) (node (lf 1908965) (lf 7231970434992514236436) (lf 1908965) (lf 1908965))) (node (node (lf 10182981044251920580612) (lf 954862086109429812) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12819161231) (lf 126458467762266) (lf 12819161231) (lf 12819161231)) (node (lf 102762974726248130400632900) (lf 999902478013808700) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1859795) (lf 8191210135125922136086) (lf 1859795) (lf 1859795))) (node (node (lf 120409073901723) (lf 963883579015348302) (lf 120409073901723) (lf 120409073901723)) (node (lf 31339772813337) (lf 1022418279878557708) (lf 31339772813337) (lf 31339772813337)) (node (lf 122610379350171) (lf 6051252709085342334988) (lf 122610379350171) (lf 122610379350171)) (node (lf 3293449) (lf 7305739403486046912544) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1237127) (lf 3178821) (lf 8117414170323392626744) (lf 1237127)) (node (lf 1297054836638023696) (lf 1135001672419475500) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 1630279) (lf 1022407285701640218) (lf 1630279) (lf 1630279)) (node (lf 729169) (lf 6493992582353198022670) (lf 729169) (lf 729169))) (node (node (lf 9731956875) (lf 3252619) (lf 9731956875) (lf 9731956875)) (node (lf 3959791659) (lf 1144040757645852726) (lf 3959791659) (lf 3959791659)) (node (lf 52232238784527) (lf 1022438072832983078) (lf 52232238784527) (lf 52232238784527)) (node (lf 1941731) (lf 6493947550754970746902) (lf 1941731) (lf 1941731))) (node (node (lf 84023517546404981246148614) (lf 12482723847) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1466419) (lf 1144034160575987788) (lf 1466419) (lf 1466419)) (node (lf 990910679573102740) (lf 1022435875822960708) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 15638143161) (lf 6493974574551758274586) (lf 15638143161) (lf 15638143161))) (node (node (lf 14832377997) (lf 1135026961925505114) (lf 14832377997) (lf 14832377997)) (node (lf 105016045559987) (lf 1130485979371716622) (lf 105016045559987) (lf 105016045559987)) (node (lf 68725718605909) (lf 7969786150348663422988) (lf 68725718605909) (lf 68725718605909)) (node (lf 3227925) (lf 8117450185926272122912) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1106053) (lf 3408207) (lf 7969876248729490063420) (lf 1106053)) (node (lf 55528894308389) (lf 9297996781644673400884) (lf 55528894308389) (lf 55528894308389)) (node (lf 8486466157489772093574) (lf 1130500274231050272) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 59930430971941) (lf 8191210130727875624974) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 5435957261) (lf 774706006386376734) (lf 5435957261) (lf 5435957261)) (node (lf 33538124849165) (lf 8412697184591615311930) (lf 33538124849165) (lf 33538124849165)) (node (lf 999913480378695822) (lf 1022439173015715888) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 7315497005) (lf 7305631311597431685142) (lf 7315497005) (lf 7315497005))) (node (node (lf 3825475609) (lf 14362001413) (lf 3825475609) (lf 3825475609)) (node (lf 31339638464533) (lf 9298122900026426048596) (lf 31339638464533) (lf 31339638464533)) (node (lf 122610110881943) (lf 1130522267685158992) (lf 122610110881943) (lf 122610110881943)) (node (lf 8389566525) (lf 7674692296060883664922) (lf 8389566525) (lf 8389566525))) (node (node (lf 52229017165851) (lf 1026907583170396190) (lf 52229017165851) (lf 52229017165851)) (node (lf 1423205656064065580) (lf 1022435872199081998) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 6376054863) (lf 8117450174931155845132) (lf 6376054863) (lf 6376054863)) (node (lf 3522847) (lf 8191147092427720228900) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1138821) (lf 3178801) (lf 8117396146029278461990) (lf 1138821)) (node (lf 88521357615255) (lf 8043744273325080887326) (lf 88521357615255) (lf 88521357615255)) (node (lf 139650796044446) (lf 1130517865612050452) (lf 139650796044446) (lf 139650796044446)) (node (lf 122610245034143) (lf 7231799294908138962958) (lf 122610245034143) (lf 122610245034143))) (node (node (lf 1812062219) (lf 3490139) (lf 8191291221909447508030) (lf 1812062219)) (node (lf 88859811120682653817520134) (lf 9371927873127721943092) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14564335817) (lf 1044959918857977888) (lf 14564335817) (lf 14564335817)) (node (lf 1908841) (lf 7231844334202947633172) (lf 1908841) (lf 1908841))) (node (node (lf 10134659219) (lf 11543830572) (lf 10134659219) (lf 10134659219)) (node (lf 8707655931444491223180) (lf 139651802185806) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14430134467) (lf 1022424880169648188) (lf 14430134467) (lf 14430134467)) (node (lf 958547) (lf 7010609507207108591638) (lf 958547) (lf 958547))) (node (node (lf 10404369013426501148682) (lf 17046683655) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 846777897163456660) (lf 9372081021903331885156) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 1794139) (lf 6936642381429482881036) (lf 1794139) (lf 1794139)) (node (lf 3195139) (lf 8191093047033168429088) (lf 3195139) (lf 3195139)))) (node (node (node (lf 303109) (lf 3277113) (lf 8117414165925346115632) (lf 303109)) (node (lf 105014031999119) (lf 9371783753541599313964) (lf 105014031999119) (lf 105014031999119)) (node (lf 55531042086981) (lf 1022425977131155478) (lf 55531042086981) (lf 55531042086981)) (node (lf 6376071249) (lf 8191048001141289992206) (lf 6376071249) (lf 6376071249))) (node (node (lf 9887797105876965343236) (lf 3342697) (lf 8191327260602071187536) (lf 9887797105876965343236)) (node (lf 7046897705) (lf 126450682921014) (lf 7046897705) (lf 7046897705)) (node (lf 51132727140421) (lf 1044959919126413348) (lf 51132727140421) (lf 51132727140421)) (node (lf 15638241449) (lf 8117414150532183326740) (lf 15638241449) (lf 15638241449))) (node (node (lf 10268876947) (lf 1144013270325116980) (lf 10268876947) (lf 10268876947)) (node (lf 104465417158798) (lf 138553766936676) (lf 104465417158798) (lf 104465417158798)) (node (lf 119311307530389) (lf 1130531062436134972) (lf 119311307530389) (lf 119311307530389)) (node (lf 8389566565) (lf 8191237156723686408214) (lf 8389566565) (lf 8389566565))) (node (node (lf 12684894363) (lf 1144027564110495822) (lf 12684894363) (lf 12684894363)) (node (lf 1405154423310975000) (lf 1022424876948422668) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 122610245066907) (lf 7305631306099873546252) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244301) (lf 8191183119025716002848) (lf 3244301) (lf 3244301)))) (node (node (node (lf 204807) (lf 3293509) (lf 8117450199120411656248) (lf 204807)) (node (lf 1335331) (lf 8043744281021662281772) (lf 1335331) (lf 1335331)) (node (lf 98530627489893313900199942) (lf 1022420479841370138) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 12986931216839938277408) (lf 6936768483318561112078) (lf 12986931216839938277408) (lf 12986931216839938277408))) (node (node (lf 10671480971) (lf 3375485) (lf 10671480971) (lf 10671480971)) (node (lf 11611234443) (lf 116560715481146) (lf 11611234443) (lf 11611234443)) (node (lf 114912858300615) (lf 1044959919260631078) (lf 114912858300615) (lf 114912858300615)) (node (lf 1859787) (lf 7231817313704694988822) (lf 1859787) (lf 1859787))) (node (node (lf 7895918115861830975622) (lf 622597) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3691405347) (lf 1144052852273938508) (lf 3691405347) (lf 3691405347)) (node (lf 65427317923927) (lf 1022439174357893188) (lf 65427317923927) (lf 65427317923927)) (node (lf 15571026104) (lf 7231844337501482516506) (lf 15571026104) (lf 15571026104))) (node (node (lf 14832607381) (lf 1144039658134208517) (lf 14832607381) (lf 14832607381)) (node (lf 105015911276699) (lf 1022407284896333838) (lf 105015911276699) (lf 105015911276699)) (node (lf 8389369933) (lf 7231952416195958210572) (lf 8389369933) (lf 8389369933)) (node (lf 3162391) (lf 8191246169420499304480) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1646727) (lf 3244369) (lf 7674737350748855124028) (lf 1646727)) (node (lf 88255274414891845003001860) (lf 119858847760436) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5436416071) (lf 1022420480244023328) (lf 5436416071) (lf 5436416071)) (node (lf 107598678076771388835266596) (lf 8117540248023215046670) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 9731956877) (lf 10604306462) (lf 9731956877) (lf 9731956877)) (node (lf 97318390292645) (lf 9298185936127558189114) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436448785) (lf 1022420481854636088) (lf 5436448785) (lf 5436448785)) (node (lf 16980484325) (lf 8191075027137100775446) (lf 16980484325) (lf 16980484325))) (node (node (lf 10805780631) (lf 14630469637) (lf 10805780631) (lf 10805780631)) (node (lf 93091568025198314593337364) (lf 9371972926716181774420) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 122609976533143) (lf 1130525566220091472) (lf 122609976533143) (lf 122609976533143)) (node (lf 139105000063196) (lf 7674701303260138422298) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 34636831121423) (lf 10603823134) (lf 34636831121423) (lf 34636831121423)) (node (lf 12685107373) (lf 1130525561790906382) (lf 12685107373) (lf 12685107373)) (node (lf 6375989279) (lf 8191327223218675843084) (lf 6375989279) (lf 6375989279)) (node (lf 3277089) (lf 7305757420083579682852) (lf 3277089) (lf 3277089)))))) (node (node (node (node (node (lf 286725) (lf 3260709) (lf 8117423166527531106340) (lf 286725)) (node (lf 52228882915351) (lf 125354929586206) (lf 52228882915351) (lf 52228882915351)) (node (lf 1135011022429913260) (lf 1022407285298987028) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 69825364451407) (lf 7231790287708884205582) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 1253521) (lf 3359063) (lf 8560226102284798001212) (lf 1253521)) (node (lf 125906229469349) (lf 981883680853688372) (lf 125906229469349) (lf 125906229469349)) (node (lf 7047028805) (lf 1130511269347491872) (lf 7047028805) (lf 7047028805)) (node (lf 1062977070778040484) (lf 6936651393026784149524) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 11879456909) (lf 981871586225405959) (lf 11879456909) (lf 11879456909)) (node (lf 103915728511141) (lf 14362001484) (lf 103915728511141) (lf 103915728511141)) (node (lf 1728595) (lf 1022431476971077688) (lf 1728595) (lf 1728595)) (node (lf 8523735119) (lf 6936723451720333836310) (lf 8523735119) (lf 8523735119))) (node (node (lf 14563877013) (lf 15301910628) (lf 14563877013) (lf 14563877013)) (node (lf 103915996995749) (lf 8486529212276024311894) (lf 103915996995749) (lf 103915996995749)) (node (lf 999917328870719638) (lf 1130525566756962392) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2089087) (lf 7969930273233320935450) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1335431) (lf 3326257) (lf 8117450189224807006246) (lf 1335431)) (node (lf 105014166282391) (lf 9371927861033094037534) (lf 105014166282391) (lf 105014166282391)) (node (lf 13624713411) (lf 1044959918052671508) (lf 13624713411) (lf 13624713411)) (node (lf 140202699514015) (lf 8191029986742780477454) (lf 140202699514015) (lf 140202699514015))) (node (node (lf 11476770955) (lf 3375461) (lf 8117459212916736180292) (lf 11476770955)) (node (lf 1035920284480454790) (lf 102259682132022) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5167996995) (lf 1022420480512458788) (lf 5167996995) (lf 5167996995)) (node (lf 1621353597059530792) (lf 7231862348601457147924) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 12013723795) (lf 1144008872412823596) (lf 12013723795) (lf 12013723795)) (node (lf 12819243179) (lf 138552693194836) (lf 12819243179) (lf 12819243179)) (node (lf 1744981) (lf 1022431477239513148) (lf 1744981) (lf 1744981)) (node (lf 811091) (lf 8117414151631694954518) (lf 811091) (lf 811091))) (node (node (lf 12550627475) (lf 119855827861580) (lf 12550627475) (lf 12550627475)) (node (lf 30239992635415) (lf 1022399588180606988) (lf 30239992635415) (lf 30239992635415)) (node (lf 104576584825608357357961290) (lf 7010438364923710062604) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3416479) (lf 6789194540624220913696) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1613957) (lf 3473723) (lf 8191237171017337569328) (lf 1613957)) (node (lf 8191075032088930599054) (lf 119858310889516) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 117111478853827) (lf 1022435872735952918) (lf 117111478853827) (lf 117111478853827)) (node (lf 778273) (lf 7010483402019495477262) (lf 778273) (lf 778273))) (node (node (lf 774698310208405636) (lf 3285391) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11879653541) (lf 1135024762163740726) (lf 11879653541) (lf 11879653541)) (node (lf 100344237589254090412032012) (lf 1022421580158320678) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 892971) (lf 8191246162823429537812) (lf 892971) (lf 892971))) (node (node (lf 14295670933) (lf 1105974) (lf 14295670933) (lf 14295670933)) (node (lf 1369121227708629008) (lf 1144027563506122828) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 121510599237781) (lf 1022435875420307518) (lf 121510599237781) (lf 121510599237781)) (node (lf 7852433461) (lf 8191291199919214952470) (lf 7852433461) (lf 7852433461))) (node (node (lf 12684845197) (lf 1144030862645379156) (lf 12684845197) (lf 12684845197)) (node (lf 34638710399003) (lf 1022438071088152588) (lf 34638710399003) (lf 34638710399003)) (node (lf 9224362949183415074970) (lf 6936714439023520940044) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3211535) (lf 7231979448788838760480) (lf 3211535) (lf 3211535)))) (node (node (node (lf 204817) (lf 3260743) (lf 8191291218610912624696) (lf 204817)) (node (lf 12013838499) (lf 9298194935630231552044) (lf 12013838499) (lf 12013838499)) (node (lf 127007486189767) (lf 1022439171539320858) (lf 127007486189767) (lf 127007486189767)) (node (lf 811043) (lf 8191183109130111352846) (lf 811043) (lf 811043))) (node (node (lf 1187857) (lf 3383707) (lf 1187857) (lf 1187857)) (node (lf 12550758539) (lf 138550948364346) (lf 12550758539) (lf 12550758539)) (node (lf 122609573945487) (lf 1022424879364341808) (lf 122609573945487) (lf 122609573945487)) (node (lf 1126029664382959786) (lf 8559982887014198624278) (lf 1126029664382959786) (lf 1126029664382959786))) (node (node (lf 1677910037) (lf 13825515598) (lf 1677910037) (lf 1677910037)) (node (lf 12550824099) (lf 9298140911126400680014) (lf 12550824099) (lf 12550824099)) (node (lf 103367511432038939215151174) (lf 1130522267014070342) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1007707) (lf 8560009910810986151962) (lf 1007707) (lf 1007707))) (node (node (lf 990895282853200012) (lf 1144040758250029158) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 9224218816401005428890) (lf 1130504671069667342) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 16980353237) (lf 7231970430594467725324) (lf 16980353237) (lf 16980353237)) (node (lf 3326231) (lf 8191327234213792120864) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 548871) (lf 3227943) (lf 7969930278730879074340) (lf 548871)) (node (lf 34636696838159) (lf 927828389892030494) (lf 34636696838159) (lf 34636696838159)) (node (lf 69823216705567) (lf 846758100450377748) (lf 69823216705567) (lf 69823216705567)) (node (lf 52232641437727) (lf 5682272792713718054926) (lf 52232641437727) (lf 52232641437727))) (node (node (lf 1646745) (lf 3490135) (lf 8560280145480326545468) (lf 1646745)) (node (lf 8412526037914533249156) (lf 8043735278220454035508) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13490512069) (lf 1130517866417356832) (lf 13490512069) (lf 13490512069)) (node (lf 57731273252903) (lf 8117243013746342936596) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 14027202705) (lf 1134993976576671774) (lf 14027202705) (lf 14027202705)) (node (lf 130304812916909) (lf 16912449612) (lf 130304812916909) (lf 130304812916909)) (node (lf 6107586627) (lf 1022439173552586808) (lf 6107586627) (lf 6107586627)) (node (lf 15638077617) (lf 6789194535126662774806) (lf 15638077617) (lf 15638077617))) (node (node (lf 7969822190145161576596) (lf 15436144742) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 103916265447573) (lf 9371981935014948159574) (lf 103916265447573) (lf 103916265447573)) (node (lf 12691760790363645214744) (lf 1044959923018727518) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 69826975227967) (lf 8191345245313766752282) (lf 69826975227967) (lf 69826975227967)))) (node (node (node (lf 1597579) (lf 3359031) (lf 8117540261217354580006) (lf 1597579)) (node (lf 122608365609119) (lf 810742496027377708) (lf 122608365609119) (lf 122608365609119)) (node (lf 8338874188302428700867) (lf 1022407285433204758) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1144036915530023070) (lf 6789095451536813932558) (lf 1144036915530023070) (lf 1144036915530023070))) (node (node (lf 13624270987) (lf 3359079) (lf 8191345268403510935620) (lf 13624270987)) (node (lf 3825541159) (lf 13825065014) (lf 3825541159) (lf 3825541159)) (node (lf 13893198019) (lf 1022425978070679588) (lf 13893198019) (lf 13893198019)) (node (lf 1908967) (lf 8191147083631627206676) (lf 1908967) (lf 1908967))) (node (node (lf 7748434236364146507923) (lf 12080701492) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819243151) (lf 138552827412566) (lf 12819243151) (lf 12819243151)) (node (lf 48933972254741) (lf 1130522266342981692) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056419) (lf 7674701301061115166742) (lf 2056419) (lf 2056419))) (node (node (lf 14698373275) (lf 139647037456460) (lf 14698373275) (lf 14698373275)) (node (lf 93696104730988573316399126) (lf 1022407284762116108) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 104576584825607806998102042) (lf 8191029985643268849676) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3211529) (lf 7969786161343779700768) (lf 3211529) (lf 3211529)))) (node (node (node (lf 319495) (lf 3309887) (lf 8191291214212866113584) (lf 319495)) (node (lf 1318945) (lf 139649520484396) (lf 1318945) (lf 1318945)) (node (lf 8412670170696942895236) (lf 1130525562327777302) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 761937) (lf 7969714093854136991758) (lf 761937) (lf 761937))) (node (node (lf 9961593089371192508422) (lf 3424627) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 15637815465) (lf 1035953265466703926) (lf 15637815465) (lf 15637815465)) (node (lf 1695823) (lf 1022431475763118118) (lf 1695823) (lf 1695823)) (node (lf 811051) (lf 8191345242015231868948) (lf 811051) (lf 811051))) (node (node (lf 47832447049751) (lf 138547525812278) (lf 47832447049751) (lf 47832447049751)) (node (lf 1450129) (lf 1144030862041055308) (lf 1450129) (lf 1450129)) (node (lf 990910679573217428) (lf 1044959920871243838) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 7986798679) (lf 8560280124589605617686) (lf 7986798679) (lf 7986798679))) (node (node (lf 12684894357) (lf 1026940570734198874) (lf 12684894357) (lf 12684894357)) (node (lf 94905178124558541550600218) (lf 1044959917515800588) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6241869901) (lf 6936768482219049484300) (lf 6241869901) (lf 6241869901)) (node (lf 3326223) (lf 8191210140623480274976) (lf 3326223) (lf 3326223)))) (node (node (node (lf 598041) (lf 3457357) (lf 7674701321951836094524) (lf 598041)) (node (lf 8338730055520019054755) (lf 1144013269854765108) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7896134315035445444742) (lf 1022408385615937568) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1859747) (lf 8191201123528620867598) (lf 1859747) (lf 1859747))) (node (node (lf 5435957263) (lf 3506559) (lf 5435957263) (lf 5435957263)) (node (lf 33538393350181) (lf 1144016568389828666) (lf 33538393350181) (lf 33538393350181)) (node (lf 999913480378728646) (lf 1130522265537675312) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 7315693613) (lf 6936696430122569564182) (lf 7315693613) (lf 7315693613))) (node (node (lf 2214797333) (lf 14228168788) (lf 2214797333) (lf 2214797333)) (node (lf 33538661834789) (lf 9372081009808703979598) (lf 33538661834789) (lf 33538661834789)) (node (lf 119311441748167) (lf 1130525565549002822) (lf 119311441748167) (lf 119311441748167)) (node (lf 2056411) (lf 8191147086930162090010) (lf 2056411) (lf 2056411))) (node (node (lf 18144022454295) (lf 6862999530218191224862) (lf 18144022454295) (lf 18144022454295)) (node (lf 68723570860085) (lf 1022424877082640398) (lf 68723570860085) (lf 68723570860085)) (node (lf 6376087631) (lf 8560136003903971360780) (lf 6376087631) (lf 6376087631)) (node (lf 3277083) (lf 6789149506826970382372) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 286739) (lf 3375405) (lf 8191327236412815376420) (lf 286739)) (node (lf 86441664369572614550798358) (lf 8043708244528061857822) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 17114325179) (lf 1022424877485293588) (lf 17114325179) (lf 17114325179)) (node (lf 140202699612375) (lf 6789077437138304417806) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 1006739467) (lf 3391835) (lf 8191246185913173721150) (lf 1006739467)) (node (lf 56627600613411) (lf 8043744285419708792884) (lf 56627600613411) (lf 56627600613411)) (node (lf 14027399365) (lf 1130524463487221792) (lf 14027399365) (lf 14027399365)) (node (lf 127558852821190) (lf 8117261028144852451348) (lf 127558852821190) (lf 127558852821190))) (node (node (lf 5570207763) (lf 810742494416699399) (lf 5570207763) (lf 5570207763)) (node (lf 130303739076749) (lf 119860592590926) (lf 130303739076749) (lf 130303739076749)) (node (lf 14295916739) (lf 1022421581634715708) (lf 14295916739) (lf 14295916739)) (node (lf 15839396016) (lf 6936804516513626652694) (lf 15839396016) (lf 15839396016))) (node (node (lf 10404224882845061103626) (lf 16912539772) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 846777897163571348) (lf 9371972930014716657754) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 14564368585) (lf 6936615359831718608908) (lf 14564368585) (lf 14564368585)) (node (lf 140204511576254) (lf 6789140497428692369440) (lf 140204511576254) (lf 140204511576254)))) (node (node (node (lf 7158066364012550996100) (lf 3178809) (lf 8191183127821809025072) (lf 7158066364012550996100)) (node (lf 105014032031887) (lf 11543167020) (lf 105014032031887) (lf 105014032031887)) (node (lf 46734412161093) (lf 1022420479572934678) (lf 46734412161093) (lf 46734412161093)) (node (lf 6376104017) (lf 7305604285601620901902) (lf 6376104017) (lf 6376104017))) (node (node (lf 1155085) (lf 3211625) (lf 8191345269503022563398) (lf 1155085)) (node (lf 7046766629) (lf 15301640246) (lf 7046766629) (lf 7046766629)) (node (lf 14698504331) (lf 1022438072698765348) (lf 14698504331) (lf 14698504331)) (node (lf 15638241481) (lf 7305757411287486660628) (lf 15638241481) (lf 15638241481))) (node (node (lf 83418980840614172431630340) (lf 1026919680147488820) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 104465417191590) (lf 138553095848026) (lf 104465417191590) (lf 104465417191590)) (node (lf 102762974726246480931749908) (lf 1022439173821022268) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1859763) (lf 7674728322658879438870) (lf 1859763) (lf 1859763))) (node (node (lf 8043618172539877081226) (lf 981897977524863054) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 11511025036863824265240) (lf 846753702403866636) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 121510733439131) (lf 6493974566855176880140) (lf 121510733439131) (lf 121510733439131)) (node (lf 3326217) (lf 7674674284960909033504) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1368199) (lf 3195205) (lf 8117423177522647384120) (lf 1368199)) (node (lf 10805829785) (lf 7896161321232462676012) (lf 10805829785) (lf 10805829785)) (node (lf 47834058006599) (lf 1022408385213284378) (lf 47834058006599) (lf 47834058006599)) (node (lf 5973352481) (lf 6936714440123032567822) (lf 5973352481) (lf 5973352481))) (node (node (lf 10671497359) (lf 3449251) (lf 10671497359) (lf 10671497359)) (node (lf 1417387) (lf 1144052852273938486) (lf 1417387) (lf 1417387)) (node (lf 52232104501263) (lf 1130524463889874982) (lf 52232104501263) (lf 52232104501263)) (node (lf 2056429) (lf 6789095455934860443670) (lf 2056429) (lf 2056429))) (node (node (lf 118208171548823) (lf 12483354682) (lf 118208171548823) (lf 118208171548823)) (node (lf 3691421747) (lf 1035953265466703948) (lf 3691421747) (lf 3691421747)) (node (lf 1761367) (lf 1130522266879852612) (lf 1761367) (lf 1761367)) (node (lf 1900760) (lf 6789122479731647971354) (lf 1900760) (lf 1900760))) (node (node (lf 14832607393) (lf 1035953267547095140) (lf 14832607393) (lf 14832607393)) (node (lf 105016045559979) (lf 1022401787338113038) (lf 105016045559979) (lf 105016045559979)) (node (lf 68725718605901) (lf 8117360102938608271372) (lf 68725718605901) (lf 68725718605901)) (node (lf 3277077) (lf 8191237162221244547104) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1187975) (lf 3440975) (lf 8117450201319434911804) (lf 1187975)) (node (lf 55528894341157) (lf 12080218164) (lf 55528894341157) (lf 55528894341157)) (node (lf 8486466157489704943750) (lf 1022418281220735008) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 57731139018789) (lf 7969876223440722624526) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 3288604689) (lf 86865042718727) (lf 3288604689) (lf 3288604689)) (node (lf 90673421238059478307651620) (lf 9298140900131284402234) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 999912930287337614) (lf 1130525564072607792) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1941733) (lf 7674566193072293806102) (lf 1941733) (lf 1941733))) (node (node (lf 5972959257) (lf 14362386518) (lf 5972959257) (lf 5972959257)) (node (lf 33538661720085) (lf 8412697198885266473044) (lf 33538661720085) (lf 33538661720085)) (node (lf 119311441649815) (lf 1022438075651555408) (lf 119311441649815) (lf 119311441649815)) (node (lf 8389369917) (lf 8117414153830718210074) (lf 8389369917) (lf 8389369917))) (node (node (lf 18144022421519) (lf 102265185058846) (lf 18144022421519) (lf 18144022421519)) (node (lf 103916399665325) (lf 1022438071222370318) (lf 103916399665325) (lf 103916399665325)) (node (lf 8523604055) (lf 8191237151226128269324) (lf 8523604055) (lf 8523604055)) (node (lf 3178785) (lf 6936804524210208047140) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 1204357) (lf 3211569) (lf 8191201136722760400934) (lf 1204357)) (node (lf 88521357615247) (lf 8412679154799943008286) (lf 88521357615247) (lf 88521357615247)) (node (lf 1597507) (lf 1022435872601735188) (lf 1597507) (lf 1597507)) (node (lf 140202699612319) (lf 7305586271203111387150) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 2885902347) (lf 3539291) (lf 8117540274411494113342) (lf 2885902347)) (node (lf 10847144912192706764806) (lf 8486529193584326639668) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 15638077641) (lf 1022408385884373028) (lf 15638077641) (lf 15638077641)) (node (lf 57731273498697) (lf 7969714097152671875092) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 10403094675) (lf 954857684640038919) (lf 10403094675) (lf 10403094675)) (node (lf 8707709976289488486540) (lf 117661971955796) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14430134419) (lf 891816086956720188) (lf 14430134419) (lf 14430134419)) (node (lf 958515) (lf 7231970436092025864214) (lf 958515) (lf 958515))) (node (node (lf 10671579283) (lf 17046757502) (lf 10671579283) (lf 10671579283)) (node (lf 34638441930791) (lf 9372081023002843512934) (lf 34638441930791) (lf 34638441930791)) (node (lf 52233044189211) (lf 8191020978444014092300) (lf 52233044189211) (lf 52233044189211)) (node (lf 3227907) (lf 6494001599448057430048) (lf 3227907) (lf 3227907)))) (node (node (node (lf 565253) (lf 3309881) (lf 8191201142220318539824) (lf 565253)) (node (lf 122606218043535) (lf 11543347244) (lf 122606218043535) (lf 122606218043535)) (node (lf 97926090784102505085681668) (lf 1130512368188047382) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 778329) (lf 6125039686479826386958) (lf 778329) (lf 778329))) (node (node (lf 81000834017446539126980612) (lf 3359083) (lf 8191345275000580702288) (lf 81000834017446539126980612)) (node (lf 11342766245) (lf 139646433067062) (lf 11342766245) (lf 11342766245)) (node (lf 44535388872717) (lf 1022418281623388198) (lf 44535388872717) (lf 44535388872717)) (node (lf 1908937) (lf 8191201126827155750932) (lf 1908937) (lf 1908937))) (node (node (lf 12147925139) (lf 1144013269854748679) (lf 12147925139) (lf 12147925139)) (node (lf 104465014505614) (lf 139653278580836) (lf 104465014505614) (lf 104465014505614)) (node (lf 121510330785989) (lf 1022424880303865918) (lf 121510330785989) (lf 121510330785989)) (node (lf 8389566549) (lf 8117459187627968741398) (lf 8389566549) (lf 8389566549))) (node (node (lf 14832378011) (lf 963886877550231636) (lf 14832378011) (lf 14832378011)) (node (lf 12416622761) (lf 1022425976460066828) (lf 12416622761) (lf 12416622761)) (node (lf 122610245001371) (lf 7674566187574735667212) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260685) (lf 7674692299359418548256) (lf 3260685) (lf 3260685)))) (node (node (node (lf 335879) (lf 3342661) (lf 8191237175415384080440) (lf 335879)) (node (lf 2617548835) (lf 9298122878036193493036) (lf 2617548835) (lf 2617548835)) (node (lf 98531217785703672605851654) (lf 1022424877887946778) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1859683) (lf 7969786151448175050766) (lf 1859683) (lf 1859683))) (node (node (lf 113810124955787) (lf 3416479) (lf 113810124955787) (lf 113810124955787)) (node (lf 1400995) (lf 117660227125306) (lf 1400995) (lf 1400995)) (node (lf 122609573945547) (lf 1022418282294476848) (lf 122609573945547) (lf 122609573945547)) (node (lf 1859755) (lf 7305604289999667413014) (lf 1859755) (lf 1859755))) (node (node (lf 963853893275631750) (lf 1089612) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 3691405331) (lf 8043744299713359953998) (lf 3691405331) (lf 3691405331)) (node (lf 52232775720983) (lf 1044959921273897028) (lf 52232775720983) (lf 52232775720983)) (node (lf 15571026104) (lf 7674566195271317061658) (lf 15571026104) (lf 15571026104))) (node (node (lf 14832607373) (lf 1144039658604183652) (lf 14832607373) (lf 14832607373)) (node (lf 105015911211163) (lf 1022408384407977998) (lf 105015911211163) (lf 105015911211163)) (node (lf 68725718556749) (lf 7674674273965792755724) (lf 68725718556749) (lf 68725718556749)) (node (lf 3211543) (lf 7969930276531855818784) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1187973) (lf 3375445) (lf 8117459208518689669180) (lf 1187973)) (node (lf 99517145063587) (lf 125356405981236) (lf 99517145063587) (lf 99517145063587)) (node (lf 5973286983) (lf 1130506871300915232) (lf 5973286983) (lf 5973286983)) (node (lf 130307766132933) (lf 8191327224318187470862) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 10805715087) (lf 86870478913566) (lf 10805715087) (lf 10805715087)) (node (lf 103915728511147) (lf 9371972912422530613306) (lf 103915728511147) (lf 103915728511147)) (node (lf 12396576851988690042896) (lf 1130506872911527992) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 15906676909) (lf 8560009908611962896406) (lf 15906676909) (lf 15906676909))) (node (node (lf 12416393367) (lf 14630821978) (lf 12416393367) (lf 12416393367)) (node (lf 93091568025196665124454420) (lf 9372081013107238862932) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 999917878962176198) (lf 1044959922079203408) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 139105000063164) (lf 8191210137324945391642) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 52229017165839) (lf 113260301500446) (lf 52229017165839) (lf 52229017165839)) (node (lf 16980091067) (lf 1044959917650018318) (lf 16980091067) (lf 16980091067)) (node (lf 8523603999) (lf 8191345237617185357836) (lf 8523603999) (lf 8523603999)) (node (lf 3359011) (lf 7674692301558441803812) (lf 3359011) (lf 3359011)))))) (node (node (node (node (node (lf 90119) (lf 3309861) (lf 8191210142822503530532) (lf 90119)) (node (lf 34636696870927) (lf 126454441230366) (lf 34636696870927) (lf 34636696870927)) (node (lf 1564735) (lf 1022408384810631188) (lf 1564735) (lf 1564735)) (node (lf 52232909873183) (lf 7674512145478718750734) (lf 52232909873183) (lf 52232909873183))) (node (node (lf 1384593) (lf 3408215) (lf 8117540273311982485564) (lf 1384593)) (node (lf 125906229502117) (lf 1135006070465986612) (lf 125906229502117) (lf 125906229502117)) (node (lf 5973352521) (lf 1022425977802244128) (lf 5973352521) (lf 5973352521)) (node (lf 1044961022799544484) (lf 7231799298206673846292) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 14026940557) (lf 981871589245796382) (lf 14026940557) (lf 14026940557)) (node (lf 97318390243469) (lf 14630469708) (lf 97318390243469) (lf 97318390243469)) (node (lf 5839167571) (lf 1130517868027969592) (lf 5839167571) (lf 5839167571)) (node (lf 15906709713) (lf 7305658333195195957270) (lf 15906709713) (lf 15906709713))) (node (node (lf 12416458905) (lf 15301927012) (lf 12416458905) (lf 12416458905)) (node (lf 103915996995733) (lf 9298185951520720978006) (lf 103915996995733) (lf 103915996995733)) (node (lf 1777753) (lf 1044959922616074328) (lf 1777753) (lf 1777753)) (node (lf 8523735103) (lf 8191291202118238208026) (lf 8523735103) (lf 8523735103)))) (node (node (node (lf 1597575) (lf 3375413) (lf 8191237165519779430438) (lf 1597575)) (node (lf 122606352326807) (lf 8486529181489698734110) (lf 122606352326807) (lf 122606352326807)) (node (lf 14161584323) (lf 1022401787874983958) (lf 14161584323) (lf 14161584323)) (node (lf 1144036915530088654) (lf 5903651735997144842254) (lf 1144036915530088654) (lf 1144036915530088654))) (node (node (lf 13624254603) (lf 3424613) (lf 8191246189211708604484) (lf 13624254603)) (node (lf 1384489) (lf 927843783054671926) (lf 1384489) (lf 1384489)) (node (lf 6107537483) (lf 1022421580024102948) (lf 6107537483) (lf 6107537483)) (node (lf 1621353596925313064) (lf 8117306064141126238228) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 14161207443) (lf 12080021509) (lf 14161207443) (lf 14161207443)) (node (lf 11879669903) (lf 139652204838996) (lf 11879669903) (lf 11879669903)) (node (lf 51132995624981) (lf 1130517868296405052) (lf 51132995624981) (lf 51132995624981)) (node (lf 811059) (lf 8191201127926667378710) (lf 811059) (lf 811059))) (node (node (lf 14698111123) (lf 125353386082380) (lf 14698111123) (lf 14698111123)) (node (lf 34638307581975) (lf 1022401787203895308) (lf 34638307581975) (lf 34638307581975)) (node (lf 104576584825608357357961242) (lf 7231799293808627335180) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3514795) (lf 6936768493214165762080) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1105927) (lf 3506491) (lf 8191246178216592326704) (lf 1105927)) (node (lf 8191210140627843104918) (lf 125355869110316) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 125908377215173) (lf 1022438071759241238) (lf 125908377215173) (lf 125908377215173)) (node (lf 6241853521) (lf 7231844330904412749838) (lf 6241853521) (lf 6241853521))) (node (node (lf 1171471) (lf 3482023) (lf 1171471) (lf 1171471)) (node (lf 12416524453) (lf 1144031961552699446) (lf 12416524453) (lf 12416524453)) (node (lf 100344827939109294114947084) (lf 1022424878693253158) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 909387) (lf 8117504222524730900500) (lf 909387) (lf 909387))) (node (node (lf 7822230218758660702340) (lf 9060319286) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11879686289) (lf 963886874261880908) (lf 11879686289) (lf 11879686289)) (node (lf 119311307415701) (lf 1022438074443595838) (lf 119311307415701) (lf 119311307415701)) (node (lf 8523800679) (lf 8117540252421261557782) (lf 8523800679) (lf 8523800679))) (node (node (lf 14832328845) (lf 1026938371845161046) (lf 14832328845) (lf 14832328845)) (node (lf 34638576115739) (lf 1130524462145044492) (lf 34638576115739) (lf 34638576115739)) (node (lf 9224371956382669815962) (lf 7231862344203410636812) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3244303) (lf 7674701306558673305632) (lf 3244303) (lf 3244303)))) (node (node (node (lf 335889) (lf 3293511) (lf 8191327247407931654200) (lf 335889)) (node (lf 11476983971) (lf 9372080991117006307372) (lf 11476983971) (lf 11476983971)) (node (lf 118211393151171) (lf 1044959918455324698) (lf 118211393151171) (lf 118211393151171)) (node (lf 1876195) (lf 7010609502809062080526) (lf 1876195) (lf 1876195))) (node (node (lf 1140973581) (lf 3408255) (lf 1140973581) (lf 1140973581)) (node (lf 1417261) (lf 139650460008506) (lf 1417261) (lf 1417261)) (node (lf 113813078204559) (lf 1022425978875985968) (lf 113813078204559) (lf 113813078204559)) (node (lf 1941613) (lf 6125039690877872898070) (lf 1941613) (lf 1941613))) (node (node (lf 2214797335) (lf 13825064967) (lf 2214797335) (lf 2214797335)) (node (lf 12550824083) (lf 9371927887421373104206) (lf 12550824083) (lf 12550824083)) (node (lf 103367511432038939215151126) (lf 1022438074980466758) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1007675) (lf 6936714446720102334490) (lf 1007675) (lf 1007675))) (node (node (lf 990895282450497676) (lf 1144052852273938439) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 9224227823600260169882) (lf 846754801915494414) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 138553297944788) (lf 7674692288364302270476) (lf 138553297944788) (lf 138553297944788)) (node (lf 3162395) (lf 8191345248612301635616) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 155659) (lf 3260711) (lf 8117504231320823922724) (lf 155659)) (node (lf 52228882882575) (lf 1026907583170576414) (lf 52228882882575) (lf 52228882882575)) (node (lf 69823216672799) (lf 1022420479438716948) (lf 69823216672799) (lf 69823216672799)) (node (lf 69825364418591) (lf 5903633721598635327502) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 1646761) (lf 3539287) (lf 8560289152679581302844) (lf 1646761)) (node (lf 8412526040113556504708) (lf 8412670159695316156468) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14027399367) (lf 1022435873407041568) (lf 14027399367) (lf 14027399367)) (node (lf 108203214782563847118798918) (lf 8191029990041315360788) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1204243) (lf 1144001175697211422) (lf 1204243) (lf 1204243)) (node (lf 130304007577741) (lf 17046683724) (lf 130304007577741) (lf 130304007577741)) (node (lf 6107586579) (lf 1130525564609478712) (lf 6107586579) (lf 6107586579)) (node (lf 15839592656) (lf 6936768487716607623190) (lf 15839592656) (lf 15839592656))) (node (node (lf 1269787) (lf 16912449541) (lf 1269787) (lf 1269787)) (node (lf 101716973625493) (lf 9372081014206750490710) (lf 101716973625493) (lf 101716973625493)) (node (lf 14564384981) (lf 5903597691702104670220) (lf 14564384981) (lf 14564384981)) (node (lf 115457101795695841518534718) (lf 8560289133987883630618) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1335443) (lf 3408183) (lf 8191327237512327004198) (lf 1335443)) (node (lf 87421577519247) (lf 7822230229749414133804) (lf 87421577519247) (lf 87421577519247)) (node (lf 1613893) (lf 1022408384944848918) (lf 1613893) (lf 1613893)) (node (lf 1144036915261587614) (lf 6936669404126758780942) (lf 1144036915261587614) (lf 1144036915261587614))) (node (node (lf 11476885643) (lf 3424615) (lf 8560280149878373056580) (lf 11476885643)) (node (lf 7046766631) (lf 14227767350) (lf 7046766631) (lf 7046766631)) (node (lf 14698537163) (lf 1022431475628900388) (lf 14698537163) (lf 14698537163)) (node (lf 15638257865) (lf 8117396136133673811988) (lf 15638257865) (lf 15638257865))) (node (node (lf 1220629) (lf 98965106819124) (lf 1220629) (lf 1220629)) (node (lf 11476983951) (lf 139652339056726) (lf 11476983951) (lf 11476983951)) (node (lf 51132995510293) (lf 990895278759051324) (lf 51132995510293) (lf 51132995510293)) (node (lf 2056403) (lf 7969849206241004863510) (lf 2056403) (lf 2056403))) (node (node (lf 102815008776339) (lf 954876379760590926) (lf 102815008776339) (lf 102815008776339)) (node (lf 1515577) (lf 1022408384273760268) (lf 1515577) (lf 1515577)) (node (lf 122610379350227) (lf 5903651734897633214476) (lf 122610379350227) (lf 122610379350227)) (node (lf 3227913) (lf 8117360113933724549152) (lf 3227913) (lf 3227913)))) (node (node (node (lf 581639) (lf 3350935) (lf 8191327243009885143088) (lf 581639)) (node (lf 2214846489) (lf 954857684640301100) (lf 2214846489) (lf 2214846489)) (node (lf 1026937276495052932) (lf 1044959918186889238) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 6241787937) (lf 8117288046444081840142) (lf 6241787937) (lf 6241787937))) (node (node (lf 9961593097067841052678) (lf 3473779) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 15637881001) (lf 1144039658134208566) (lf 15637881001) (lf 15637881001)) (node (lf 52232238784583) (lf 1130517866820010022) (lf 52232238784583) (lf 52232238784583)) (node (lf 614443) (lf 5903651740395191353366) (lf 614443) (lf 614443))) (node (node (lf 84022336846697872777953286) (lf 139647037456438) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11879686313) (lf 1144031961552699468) (lf 11879686313) (lf 11879686313)) (node (lf 972894631594852500) (lf 1022425980218163268) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 7986798647) (lf 8560289131788860375062) (lf 7986798647) (lf 7986798647))) (node (node (lf 14832378005) (lf 1026940570868416602) (lf 14832378005) (lf 14832378005)) (node (lf 94905178115550791936065562) (lf 1022398488803180558) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 8389369947) (lf 7231916387398939181068) (lf 8389369947) (lf 8389369947)) (node (lf 3178773) (lf 7674728328156437577760) (lf 3178773) (lf 3178773)))) (node (node (node (lf 598057) (lf 3490125) (lf 8191210156016643063868) (lf 598057)) (node (lf 1351717) (lf 102266661453876) (lf 1351717) (lf 1351717)) (node (lf 8486430125394151096454) (lf 1130494776672829472) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1876069) (lf 7969849201842958352398) (lf 1876069) (lf 1876069))) (node (node (lf 2214731789) (lf 3539327) (lf 2214731789) (lf 2214731789)) (node (lf 26941055082509) (lf 8412670162993851039802) (lf 26941055082509) (lf 26941055082509)) (node (lf 936862535504150670) (lf 1022438073504071728) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 8389501005) (lf 7010483406417541988374) (lf 8389501005) (lf 8389501005))) (node (node (lf 3825410069) (lf 14227767303) (lf 3825410069) (lf 3825410069)) (node (lf 33538930286629) (lf 8043744303011894837332) (lf 33538930286629) (lf 33538930286629)) (node (lf 119311441748119) (lf 1044959921408114758) (lf 119311441748119) (lf 119311441748119)) (node (lf 2056379) (lf 8191183115727181119514) (lf 2056379) (lf 2056379))) (node (node (lf 18144022454287) (lf 98966650126366) (lf 18144022454287) (lf 18144022454287)) (node (lf 68723570860077) (lf 1022425976594284558) (lf 68723570860077) (lf 68723570860077)) (node (lf 8523604059) (lf 8117423153333391573004) (lf 8523604059) (lf 8523604059)) (node (lf 3293467) (lf 6936723459416915230756) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 548899) (lf 3440941) (lf 8191345250811324891172) (lf 548899)) (node (lf 86441664369572614550765582) (lf 8486430102297896402974) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 140200551866527) (lf 1022425976996937748) (lf 140200551866527) (lf 140200551866527)) (node (lf 122610245099679) (lf 6936651389728249266190) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 1812045835) (lf 3440987) (lf 7969930293024530235454) (lf 1812045835)) (node (lf 10846928731713944436742) (lf 9371909858729212428340) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 14564270277) (lf 1022439171941974048) (lf 14564270277) (lf 14564270277)) (node (lf 127558852821158) (lf 6493974571253223391252) (lf 127558852821158) (lf 127558852821158))) (node (node (lf 1812127763) (lf 810742499986800684) (lf 1812127763) (lf 1812127763)) (node (lf 6936768500368374268044) (lf 125358150811726) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14295916691) (lf 1130507972691607612) (lf 14295916691) (lf 14295916691)) (node (lf 15570960560) (lf 8117396137233185439766) (lf 15570960560) (lf 15570960560))) (node (node (lf 10404368998033136959498) (lf 17046683653) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 828761849185206420) (lf 9372081016405773746266) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 14564368537) (lf 7674485122781442850828) (lf 14564368537) (lf 14564368537)) (node (lf 1040509) (lf 7969732118148251156512) (lf 1040509) (lf 1040509)))) (node (node (node (lf 106501) (lf 3211577) (lf 7305757426680649449520) (lf 106501)) (node (lf 122606218076303) (lf 102266124582956) (lf 122606218076303) (lf 122606218076303)) (node (lf 55530505183301) (lf 1130506870629826582) (lf 55530505183301) (lf 55530505183301)) (node (lf 778333) (lf 7674539167076483022862) (lf 778333) (lf 778333))) (node (node (lf 42334217707533) (lf 3228009) (lf 8560289158177139441734) (lf 42334217707533)) (node (lf 3825606697) (lf 16912449590) (lf 3825606697) (lf 3825606697)) (node (lf 981897982089117834) (lf 1130524463755657252) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 15638241449) (lf 7674692292762348781588) (lf 15638241449) (lf 15638241449))) (node (node (lf 10182981059645083369476) (lf 1035926877187244039) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 96768433111182) (lf 139652607492186) (lf 96768433111182) (lf 96768433111182)) (node (lf 121510599237843) (lf 1044938474623098940) (lf 121510599237843) (lf 121510599237843)) (node (lf 1728691) (lf 7969876227838769135638) (lf 1728691) (lf 1728691))) (node (node (lf 10805797013) (lf 1035941173053407310) (lf 10805797013) (lf 10805797013)) (node (lf 11511025036863824265240) (lf 1022420478901846028) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 121510733373595) (lf 7010483400919983849484) (lf 121510733373595) (lf 121510733373595)) (node (lf 3178765) (lf 7969822190140798730272) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1630343) (lf 3227973) (lf 8191210153817619808312) (lf 1630343)) (node (lf 10805829777) (lf 8043735273822407524396) (lf 10805829777) (lf 10805829777)) (node (lf 56630687899719) (lf 1022413882771505178) (lf 56630687899719) (lf 56630687899719)) (node (lf 729121) (lf 8191093037137563779086) (lf 729121) (lf 729121))) (node (node (lf 113810124972175) (lf 3187075) (lf 113810124972175) (lf 113810124972175)) (node (lf 11611234467) (lf 12482871354) (lf 11611234467) (lf 11611234467)) (node (lf 100949364644900102929465414) (lf 999890383385903142) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1941707) (lf 6936669408524805292054) (lf 1941707) (lf 1941707))) (node (node (lf 118208171532435) (lf 1135009369739460666) (lf 118208171532435) (lf 118208171532435)) (node (lf 3959857203) (lf 1144039658134208588) (lf 3959857203) (lf 3959857203)) (node (lf 52232775721043) (lf 1022438074846249028) (lf 52232775721043) (lf 52232775721043)) (node (lf 1900728) (lf 6936696432321592819738) (lf 1900728) (lf 1900728))) (node (node (lf 12684796045) (lf 1035953267681312868) (lf 12684796045) (lf 12684796045)) (node (lf 105016045559963) (lf 1022405085873045518) (lf 105016045559963) (lf 105016045559963)) (node (lf 6241820749) (lf 8191147079233580695564) (lf 6241820749) (lf 6241820749)) (node (lf 3293461) (lf 7969885240535582031904) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1253511) (lf 3457359) (lf 8191237177614407335996) (lf 1253511)) (node (lf 88253503491431971867082756) (lf 116560312827956) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1646665) (lf 1130504672277626912) (lf 1646665) (lf 1646665)) (node (lf 107598678076773038304280644) (lf 8117450176030667472910) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 5436088337) (lf 10604290078) (lf 5436088337) (lf 5436088337)) (node (lf 90673421238059478307651596) (lf 9371927876426256826426) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1712209) (lf 1044959919931719728) (lf 1712209) (lf 1712209)) (node (lf 2072813) (lf 7969714098252183502870) (lf 2072813) (lf 2072813))) (node (node (lf 5973155865) (lf 14362001415) (lf 5973155865) (lf 5973155865)) (node (lf 93089501971846011145191444) (lf 9298140914424935563348) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 122609976631495) (lf 1130524466708447312) (lf 122609976631495) (lf 122609976631495)) (node (lf 114852565098911132447113276) (lf 8191201130125690634266) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 34636831121431) (lf 8043618172535514284062) (lf 34636831121431) (lf 34636831121431)) (node (lf 12685107381) (lf 1130524462279262222) (lf 12685107381) (lf 12685107381)) (node (lf 6376054815) (lf 8191246158425383026700) (lf 6376054815) (lf 6376054815)) (node (lf 3211553) (lf 8117396144929766834212) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 1335429) (lf 3244337) (lf 8560136018197622521894) (lf 1335429)) (node (lf 105014166282395) (lf 9371909846634584522782) (lf 105014166282395) (lf 105014166282395)) (node (lf 4765294659) (lf 1022438071625023508) (lf 4765294659) (lf 4765294659)) (node (lf 140202699579599) (lf 7674521152677973508110) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 5033385995) (lf 3318163) (lf 8191327250706466537534) (lf 5033385995)) (node (lf 11342766243) (lf 9371972909123995729972) (lf 11342766243) (lf 11342766243)) (node (lf 15638143177) (lf 1022413883442593828) (lf 15638143177) (lf 15638143177)) (node (lf 57731273498665) (lf 8117288049742616723476) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 12013707411) (lf 1026915279751708679) (lf 12013707411) (lf 12013707411)) (node (lf 8707709974640019669132) (lf 119860995244116) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14698569923) (lf 1022425979681292348) (lf 14698569923) (lf 14698569923)) (node (lf 974947) (lf 7305757412386998288406) (lf 974947) (lf 974947))) (node (node (lf 10671579275) (lf 113258757996620) (lf 10671579275) (lf 10671579275)) (node (lf 34638441930775) (lf 138001326563388) (lf 34638441930775) (lf 34638441930775)) (node (lf 52232909905995) (lf 5682272791614206427148) (lf 52232909905995) (lf 52232909905995)) (node (lf 3260675) (lf 7969741125347505913888) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1155205) (lf 3359035) (lf 8191210149419573297200) (lf 1155205)) (node (lf 122608365592727) (lf 113261241024556) (lf 122608365592727) (lf 122608365592727)) (node (lf 97926681079912863791333380) (lf 1022431474689376278) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6376071201) (lf 6493974567954688507918) (lf 6376071201) (lf 6376071201))) (node (node (lf 9887797121270329483268) (lf 3391851) (lf 8191345279398627213400) (lf 9887797121270329483268)) (node (lf 11879653543) (lf 1035944469373550646) (lf 11879653543) (lf 11879653543)) (node (lf 51132727140365) (lf 846767996055027750) (lf 51132727140365) (lf 51132727140365)) (node (lf 1908905) (lf 8191210134026410508308) (lf 1908905) (lf 1908905))) (node (node (lf 14295408787) (lf 1144013270459334708) (lf 14295408787) (lf 14295408787)) (node (lf 1450033) (lf 138553901154406) (lf 1450033) (lf 1450033)) (node (lf 121510330785941) (lf 1022425979815510078) (lf 121510330785941) (lf 121510330785941)) (node (lf 8389566517) (lf 8191246163922941165590) (lf 8389566517) (lf 8389566517))) (node (node (lf 10403094669) (lf 981901276059746388) (lf 10403094669) (lf 10403094669)) (node (lf 12416622745) (lf 1022431474018287628) (lf 12416622745) (lf 12416622745)) (node (lf 9224371956933029675210) (lf 7969714092754625363980) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3293453) (lf 7969840204539308245024) (lf 3293453) (lf 3293453)))) (node (node (node (lf 598023) (lf 3162439) (lf 8191246182614638837816) (lf 598023)) (node (lf 87650737709102135901454371) (lf 9371909854331165917228) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 98531217821732469624815622) (lf 1022425977399590938) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 827491) (lf 8117360104038119899150) (lf 827491) (lf 827491))) (node (node (lf 13892706443) (lf 3441021) (lf 13892706443) (lf 13892706443)) (node (lf 1532075) (lf 119859250413626) (lf 1532075) (lf 1532075)) (node (lf 114912858300559) (lf 846773493613166640) (lf 114912858300559) (lf 114912858300559)) (node (lf 2056395) (lf 7674539171474529533974) (lf 2056395) (lf 2056395))) (node (node (lf 963857191877664902) (lf 622599) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 12550840499) (lf 8412679181188222074958) (lf 12550840499) (lf 12550840499)) (node (lf 48934106488855) (lf 1022431477910601798) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056315) (lf 7969714100451206758426) (lf 2056315) (lf 2056315))) (node (node (lf 846764701211852940) (lf 1144039658134208519) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 9224227824150620029098) (lf 1130494775464869902) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 139103053766869) (lf 8117396131735627300876) (lf 139103053766869) (lf 139103053766869)) (node (lf 3227927) (lf 8117504229121800667168) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1253509) (lf 3424597) (lf 7969930291925018607676) (lf 1253509)) (node (lf 125905424130211) (lf 126455917625396) (lf 125905424130211) (lf 125905424130211)) (node (lf 7047028807) (lf 1022421579755667488) (lf 7047028807) (lf 7047028807)) (node (lf 128108474179749) (lf 8191345238716696985614) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 11879456911) (lf 927828393717252126) (lf 11879456911) (lf 11879456911)) (node (lf 97318390292621) (lf 9372080998813587701818) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027448521) (lf 1022421581366280248) (lf 14027448521) (lf 14027448521)) (node (lf 16980484269) (lf 6936714444521079078934) (lf 16980484269) (lf 16980484269))) (node (node (lf 14563877015) (lf 14630469639) (lf 14563877015) (lf 14563877015)) (node (lf 103916265447603) (lf 8412697199984778100822) (lf 103916265447603) (lf 103916265447603)) (node (lf 999917878962176150) (lf 1022438076188426328) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 139104999932092) (lf 7969876230037792391194) (lf 139104999932092) (lf 139104999932092))) (node (node (lf 52231030448159) (lf 116558836432926) (lf 52231030448159) (lf 52231030448159)) (node (lf 12685058221) (lf 1022399588717477908) (lf 12685058221) (lf 12685058221)) (node (lf 52232909938767) (lf 5534689832924518449166) (lf 52232909938767) (lf 52232909938767)) (node (lf 3178789) (lf 7969840206738331500580) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 155655) (lf 3162407) (lf 8117450188125295378468) (lf 155655)) (node (lf 52228882915343) (lf 138549069316126) (lf 52228882915343) (lf 52228882915343)) (node (lf 34638576148511) (lf 1022413882368851988) (lf 34638576148511) (lf 34638576148511)) (node (lf 69825364451359) (lf 8117234003248553295886) (lf 69825364451359) (lf 69825364451359))) (node (node (lf 1646737) (lf 3424599) (lf 8191327249606954909756) (lf 1646737)) (node (lf 6641602578041397330052) (lf 1144013269854945332) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 7047094345) (lf 1130512368859136032) (lf 7047094345) (lf 7047094345)) (node (lf 1062975421309026468) (lf 7674521155976508391444) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 11879587985) (lf 1026907585519583262) (lf 11879587985) (lf 11879587985)) (node (lf 130304007577765) (lf 15301640268) (lf 130304007577765) (lf 130304007577765)) (node (lf 6107603027) (lf 1022438074040942648) (lf 6107603027) (lf 6107603027)) (node (lf 15906709681) (lf 8117315072439892623382) (lf 15906709681) (lf 15906709681))) (node (node (lf 14563942553) (lf 15435874309) (lf 14563942553) (lf 14563942553)) (node (lf 99517816152213) (lf 9371972927815693402198) (lf 99517816152213) (lf 99517816152213)) (node (lf 5973401685) (lf 1022439175968505948) (lf 5973401685) (lf 5973401685)) (node (lf 8523604031) (lf 8117540254620284813338) (lf 8523604031) (lf 8523604031)))) (node (node (node (lf 1204363) (lf 3424565) (lf 8191246172719034187814) (lf 1204363)) (node (lf 105014166282383) (lf 9298185920734395400222) (lf 105014166282383) (lf 105014166282383)) (node (lf 13624729795) (lf 1022405086409916438) (lf 13624729795) (lf 13624729795)) (node (lf 1004422578034032798) (lf 6125012664882062114830) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 10403045515) (lf 3457381) (lf 8117504248913009967172) (lf 10403045515)) (node (lf 2751782949) (lf 963872580610506806) (lf 2751782949) (lf 2751782949)) (node (lf 5167996939) (lf 1130507971080994852) (lf 5167996939) (lf 5167996939)) (node (lf 15638257893) (lf 8191102047635353419796) (lf 15638257893) (lf 15638257893))) (node (node (lf 12013756563) (lf 12080685108) (lf 12013756563) (lf 12013756563)) (node (lf 12819243175) (lf 119861129461846) (lf 12819243175) (lf 12819243175)) (node (lf 51133264076869) (lf 972880880249536572) (lf 51133264076869) (lf 51133264076869)) (node (lf 679987) (lf 8560136009401529499670) (lf 679987) (lf 679987))) (node (node (lf 12550627467) (lf 126452897726540) (lf 12550627467) (lf 12550627467)) (node (lf 93696104730989123407855638) (lf 1022405085738827788) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 104576584825608357357895706) (lf 7674521151578461880332) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3383707) (lf 7305703374689027883040) (lf 3383707) (lf 3383707)))) (node (node (node (lf 122887) (lf 3522875) (lf 7969930285327948841008) (lf 122887)) (node (lf 8191210140627843104910) (lf 126455380754476) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 954873085387358340) (lf 1130524462816133142) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 761945) (lf 7305631307199385174030) (lf 761945) (lf 761945))) (node (node (lf 9961376916589078724614) (lf 3359091) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 15637749925) (lf 1035947767908483126) (lf 15637749925) (lf 15637749925)) (node (lf 100344827939107644646129676) (lf 1022425978204897318) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 909355) (lf 8191291198819703324692) (lf 909355) (lf 909355))) (node (node (lf 1237015) (lf 113258757996598) (lf 1237015) (lf 1237015)) (node (lf 1450157) (lf 981901273039798348) (lf 1450157) (lf 1450157)) (node (lf 121510330671253) (lf 1022439173955239998) (lf 121510330671253) (lf 121510330671253)) (node (lf 8523800663) (lf 8191327228716233981974) (lf 8523800663) (lf 8523800663))) (node (node (lf 14832607387) (lf 1135024762902249558) (lf 14832607387) (lf 14832607387)) (node (lf 94905178124558541550665770) (lf 1022439170599796748) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1810525) (lf 7969732107153134878732) (lf 1810525) (lf 1810525)) (node (lf 3260687) (lf 7969849211738563002400) (lf 3260687) (lf 3260687)))) (node (node (node (lf 598033) (lf 3342663) (lf 8191345261806441168952) (lf 598033)) (node (lf 12013854883) (lf 954862082686631988) (lf 12013854883) (lf 12013854883)) (node (lf 127007486173379) (lf 1022407286104293408) (lf 127007486173379) (lf 127007486173379)) (node (lf 1892579) (lf 7674692289463813898254) (lf 1892579) (lf 1892579))) (node (node (lf 2214731791) (lf 3441023) (lf 2214731791) (lf 2214731791)) (node (lf 33538124898341) (lf 981886979388571706) (lf 33538124898341) (lf 33538124898341)) (node (lf 122609439694991) (lf 1022431476434206768) (lf 122609439694991) (lf 122609439694991)) (node (lf 8389501029) (lf 6493974572352735019030) (lf 8389501029) (lf 8389501029))) (node (node (lf 3825410071) (lf 13825531982) (lf 3825410071) (lf 3825410071)) (node (lf 837768498751226002) (lf 8486529207877977800782) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 103367511432038389123694614) (lf 1130524466037358662) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2072827) (lf 8117306067439661121562) (lf 2072827) (lf 2072827))) (node (node (lf 990895282853150860) (lf 1144052852877934716) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 1548349) (lf 1022420479036063758) (lf 1548349) (lf 1548349)) (node (lf 1826911) (lf 7969840193544191967244) (lf 1826911) (lf 1826911)) (node (lf 3195163) (lf 8560280130087163756576) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 286731) (lf 3309863) (lf 8191291207615796346916) (lf 286731)) (node (lf 52231030431767) (lf 1144001175227039774) (lf 52231030431767) (lf 52231030431767)) (node (lf 1432179320012849182) (lf 1022421578950361108) (lf 1432179320012849182) (lf 1432179320012849182)) (node (lf 69825364353055) (lf 6124994650483552600078) (lf 69825364353055) (lf 69825364353055))) (node (node (lf 7379454317793767374980) (lf 3211609) (lf 8117450202418946539582) (lf 7379454317793767374980)) (node (lf 8412526040113757855876) (lf 9298113875234985246772) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 14564270279) (lf 1130522264463933472) (lf 14564270279) (lf 14564270279)) (node (lf 108203214782563297027211302) (lf 7231817312605183361044) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 1543675923) (lf 1144001175831429150) (lf 1543675923) (lf 1543675923)) (node (lf 103915460010125) (lf 116562057658446) (lf 103915460010125) (lf 103915460010125)) (node (lf 14430150867) (lf 1044959920468590648) (lf 14430150867) (lf 14430150867)) (node (lf 15839592624) (lf 8117360108436166410262) (lf 15839592624) (lf 15839592624))) (node (node (lf 50031738740763) (lf 16912523388) (lf 50031738740763) (lf 50031738740763)) (node (lf 103915996881045) (lf 8486529214475047567450) (lf 103915996881045) (lf 103915996881045)) (node (lf 14564384969) (lf 6051171644292049518604) (lf 14564384969) (lf 14564384969)) (node (lf 17114808542) (lf 6125057710773940551712) (lf 17114808542) (lf 17114808542)))) (node (node (node (lf 1597587) (lf 3424567) (lf 8191345251910836518950) (lf 1597587)) (node (lf 105014032031895) (lf 8043591158634331406380) (lf 105014032031895) (lf 105014032031895)) (node (lf 46734143692867) (lf 1022413882503069718) (lf 46734143692867) (lf 46734143692867)) (node (lf 9371950412022486253726) (lf 7010456380421731205134) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 13624369291) (lf 3457383) (lf 8117540278809540624454) (lf 13624369291)) (node (lf 3288670245) (lf 14362001462) (lf 3288670245) (lf 3288670245)) (node (lf 13893197963) (lf 1130517866685792292) (lf 13893197963) (lf 13893197963)) (node (lf 15638257833) (lf 7010609506107596963860) (lf 15638257833) (lf 15638257833))) (node (node (lf 10182836929063844724740) (lf 927840488345157684) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12819193999) (lf 125358956118106) (lf 12819193999) (lf 12819193999)) (node (lf 64327135043605) (lf 1022438074309378108) (lf 64327135043605) (lf 64327135043605)) (node (lf 2056371) (lf 8117423158830949711894) (lf 2056371) (lf 2056371))) (node (node (lf 102815008776331) (lf 963883578881130574) (lf 102815008776331) (lf 102815008776331)) (node (lf 31339772813353) (lf 1022413881831981068) (lf 31339772813353) (lf 31339772813353)) (node (lf 122610379350219) (lf 7010456379322219577356) (lf 122610379350219) (lf 122610379350219)) (node (lf 3260681) (lf 8191147090228696973344) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1171591) (lf 3547567) (lf 8191345257408394657840) (lf 1171591)) (node (lf 2214846481) (lf 981879282807177260) (lf 2214846481) (lf 2214846481)) (node (lf 1026937276696404100) (lf 1022405086678351898) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 761889) (lf 8191075022739054264334) (lf 761889) (lf 761889))) (node (node (lf 9961593097067773902854) (lf 3506547) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1400875) (lf 1135033558256894006) (lf 1400875) (lf 1400875)) (node (lf 44535523106831) (lf 1022435873809694758) (lf 44535523106831) (lf 44535523106831)) (node (lf 109412288176133264657432618) (lf 6125012669280108625942) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 84023517438318590189256710) (lf 12483338298) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11879686289) (lf 1135026961187029068) (lf 11879686289) (lf 11879686289)) (node (lf 990909030104334484) (lf 1022431477776384068) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 7986667575) (lf 6125039693076896153626) (lf 7986667575) (lf 7986667575))) (node (node (lf 12684894349) (lf 1035947770123173978) (lf 12684894349) (lf 12684894349)) (node (lf 94905178124557991190806554) (lf 1022399588314824718) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 51133398294605) (lf 7674638245168773726220) (lf 51133398294605) (lf 51133398294605)) (node (lf 3195157) (lf 7969876233336327274528) (lf 3195157) (lf 3195157)))) (node (node (node (lf 79791760605869320014184452) (lf 3359055) (lf 7674728343549600366652) (lf 79791760605869320014184452)) (node (lf 29140078338083) (lf 7822257255745224917044) (lf 29140078338083) (lf 29140078338083)) (node (lf 8486466154191170060422) (lf 1022413883174158368) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 59930430971973) (lf 8117423154432903200782) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 3288473613) (lf 1105925) (lf 3288473613) (lf 3288473613)) (node (lf 33538393350157) (lf 9298113878533520130106) (lf 33538393350157) (lf 33538393350157)) (node (lf 999913480378728590) (lf 1130524464560963632) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 8389500973) (lf 7231844335302459260950) (lf 8389500973) (lf 8389500973))) (node (node (lf 5972893717) (lf 14228185172) (lf 5972893717) (lf 5972893717)) (node (lf 33538930286613) (lf 8412679184486756958292) (lf 33538930286613) (lf 33538930286613)) (node (lf 122610110881991) (lf 1022435876628267088) (lf 122610110881991) (lf 122610110881991)) (node (lf 8389566557) (lf 7010609509406131847194) (lf 8389566557) (lf 8389566557))) (node (node (lf 34636831121435) (lf 10603642910) (lf 34636831121435) (lf 34636831121435)) (node (lf 68723570810925) (lf 1022431474152505358) (lf 68723570810925) (lf 68723570810925)) (node (lf 6376087583) (lf 8191210129628363997196) (lf 6376087583) (lf 6376087583)) (node (lf 3408159) (lf 7969786163542802956324) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457325) (lf 8191147093527231856678) (lf 77978150488493595035746308)) (node (lf 86441664369572064459407374) (lf 9371873817837565493278) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 17114325151) (lf 1022431474555158548) (lf 17114325151) (lf 17114325151)) (node (lf 140202699612367) (lf 7010438366023221690382) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 2885787659) (lf 3473755) (lf 8117504245614475083838) (lf 2885787659)) (node (lf 10847144904496058220550) (lf 9298140896832749518900) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 15638012101) (lf 1130525562998865952) (lf 15638012101) (lf 15638012101)) (node (lf 127008761233574) (lf 6789122476433113088020) (lf 127008761233574) (lf 127008761233574))) (node (node (lf 5570256915) (lf 11543814188) (lf 5570256915) (lf 5570256915)) (node (lf 8707709976289488486564) (lf 138552290541646) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14698602707) (lf 882808887701962812) (lf 14698602707) (lf 14698602707)) (node (lf 974965) (lf 8191183113528157863958) (lf 974965) (lf 974965))) (node (node (lf 10404369013426501148690) (lf 17046741118) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 846776247694688404) (lf 9298194966416557129828) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 977398781112287384) (lf 5903624713299868942348) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3162371) (lf 8117306070738196004896) (lf 3162371) (lf 3162371)))) (node (node (node (lf 172037) (lf 3227961) (lf 7969840213335401267248) (lf 172037)) (node (lf 122608365592731) (lf 7822257251347178405932) (lf 122608365592731) (lf 122608365592731)) (node (lf 55531042054213) (lf 1022424877619511318) (lf 55531042054213) (lf 55531042054213)) (node (lf 6376103969) (lf 8117261024846317568014) (lf 6376103969) (lf 6376103969))) (node (node (lf 9887652990688889487364) (lf 3309929) (lf 8117540284307098763344) (lf 9887652990688889487364)) (node (lf 7046832169) (lf 17046683702) (lf 7046832169) (lf 7046832169)) (node (lf 42336231399437) (lf 1022439172210409508) (lf 42336231399437) (lf 42336231399437)) (node (lf 15638241481) (lf 7969840197942238478356) (lf 15638241481) (lf 15638241481))) (node (node (lf 10182981059645284720644) (lf 1135006071204577332) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 104465417191566) (lf 126459138850916) (lf 104465417191566) (lf 104465417191566)) (node (lf 119311307530437) (lf 1044959920737026108) (lf 119311307530437) (lf 119311307530437)) (node (lf 137454121795762) (lf 8117450180428713984022) (lf 137454121795762) (lf 137454121795762))) (node (node (lf 10805797005) (lf 1135020364855738446) (lf 10805797005) (lf 10805797005)) (node (lf 1405154423445192728) (lf 1022421578413490188) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 122610245066955) (lf 7231844329804901122060) (lf 122610245066955) (lf 122610245066955)) (node (lf 3195149) (lf 8117396142730743578656) (lf 3195149) (lf 3195149)))) (node (node (node (lf 139271) (lf 3260741) (lf 7674728341350577111096) (lf 139271)) (node (lf 88521290481808) (lf 9298113870836938735660) (lf 88521290481808) (lf 88521290481808)) (node (lf 56630687948871) (lf 846761398985261082) (lf 56630687948871) (lf 56630687948871)) (node (lf 663585) (lf 6789194530728616263694) (lf 663585) (lf 663585))) (node (node (lf 13892722831) (lf 3219847) (lf 13892722831) (lf 13892722831)) (node (lf 12550774955) (lf 113262180548666) (lf 12550774955) (lf 12550774955)) (node (lf 100949364644900102929465358) (lf 1022439172344627238) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1941675) (lf 7010456384819777716246) (lf 1941675) (lf 1941675))) (node (node (lf 711652314142883974) (lf 1144016568994218042) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 3959873587) (lf 1144040757645852748) (lf 3959873587) (lf 3959873587)) (node (lf 52232775721031) (lf 1130524465903140932) (lf 52232775721031) (lf 52232775721031)) (node (lf 1769656) (lf 7010483408616565243930) (lf 1769656) (lf 1769656))) (node (node (lf 14832279693) (lf 1135032459483644004) (lf 14832279693) (lf 14832279693)) (node (lf 103916399648939) (lf 1130491476929937422) (lf 103916399648939) (lf 103916399648939)) (node (lf 8389369941) (lf 6936804511016068513804) (lf 8389369941) (lf 8389369941)) (node (lf 3326229) (lf 8117459193125526880288) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1384583) (lf 3490127) (lf 8560172059089269456956) (lf 1384583)) (node (lf 88255274378863047984037892) (lf 117659824472116) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4899528773) (lf 846764697520144416) (lf 4899528773) (lf 4899528773)) (node (lf 107598678076773038304280612) (lf 8191246159524894654478) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 5436219409) (lf 10603446279) (lf 5436219409) (lf 5436219409)) (node (lf 90673421238057828838834188) (lf 8486529196882861523002) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5436465229) (lf 846777891659677752) (lf 5436465229) (lf 5436465229)) (node (lf 1941677) (lf 8117288050842128351254) (lf 1941677) (lf 1941677))) (node (node (lf 10268893333) (lf 14362402902) (lf 10268893333) (lf 10268893333)) (node (lf 93091568025198314593337380) (lf 9298185950421209350228) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 118211661586583) (lf 1022439175163199568) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104127525053) (lf 7231979445490303877146) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 52229017165847) (lf 9371783745845017919518) (lf 52229017165847) (lf 52229017165847)) (node (lf 139100906021045) (lf 1022439170734014478) (lf 139100906021045) (lf 139100906021045)) (node (lf 8523604047) (lf 8191291194421656813580) (lf 8523604047) (lf 8523604047)) (node (lf 3244321) (lf 7231970443788607258660) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 1138823) (lf 3260721) (lf 8117423167627042734118) (lf 1138823)) (node (lf 122606352326811) (lf 8412697169198452523038) (lf 122606352326811) (lf 122606352326811)) (node (lf 5570650179) (lf 1130524462681915412) (lf 5570650179) (lf 5570650179)) (node (lf 122609976598687) (lf 7969669057857863204878) (lf 122609976598687) (lf 122609976598687))) (node (node (lf 9597722763) (lf 3473761) (lf 8191345265104976052286) (lf 9597722763)) (node (lf 15503532199) (lf 9372080995515052818484) (lf 15503532199) (lf 15503532199)) (node (lf 1663051) (lf 1022418281489170468) (lf 1663051) (lf 1663051)) (node (lf 13282128667113555558440) (lf 8191075026037589147668) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 14161191059) (lf 1135001673158066220) (lf 14161191059) (lf 14161191059)) (node (lf 8707709976289488437388) (lf 125358553464916) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14698569875) (lf 1130512370738184252) (lf 14698569875) (lf 14698569875)) (node (lf 974931) (lf 7674692293861860409366) (lf 974931) (lf 974931))) (node (node (lf 12550660251) (lf 116557292929100) (lf 12550660251) (lf 12550660251)) (node (lf 65425170178103) (lf 1022395190134030348) (lf 65425170178103) (lf 65425170178103)) (node (lf 52232909840411) (lf 5903633720499123699724) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293443) (lf 8117315077937450762272) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1220741) (lf 3391803) (lf 7674728336952530599984) (lf 1220741)) (node (lf 122608365592719) (lf 116559775957036) (lf 122608365592719) (lf 122608365592719)) (node (lf 97926681115941660810297348) (lf 1130517865746268182) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 778321) (lf 6789122473134578204686) (lf 778321) (lf 778321))) (node (node (lf 11610988683) (lf 3457387) (lf 8560289170271767347292) (lf 11610988683)) (node (lf 12416524455) (lf 1135023662652096566) (lf 12416524455) (lf 12416524455)) (node (lf 51132458639373) (lf 1022420480646676518) (lf 51132458639373) (lf 51132458639373)) (node (lf 893027) (lf 8117450179329202356244) (lf 893027) (lf 893027))) (node (node (lf 12147957909) (lf 1089590) (lf 12147957909) (lf 12147957909)) (node (lf 1369121227708629008) (lf 139653412798566) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 117112149942421) (lf 1022431477373730878) (lf 117112149942421) (lf 117112149942421)) (node (lf 7852564565) (lf 7969930271034297679894) (lf 7852564565) (lf 7852564565))) (node (node (lf 12684845205) (lf 1026937272333533268) (lf 12684845205) (lf 12684845205)) (node (lf 101716906541208) (lf 1022435872064864268) (lf 101716906541208) (lf 101716906541208)) (node (lf 9224371956933029675162) (lf 8117288045344570212364) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3326221) (lf 8117414157129253093408) (lf 3326221) (lf 3326221)))) (node (node (node (lf 204805) (lf 3211591) (lf 7969930289725995352120) (lf 204805)) (node (lf 11208532131) (lf 9298140892434703007788) (lf 11208532131) (lf 11208532131)) (node (lf 98531217821735768226848774) (lf 1022431474957811738) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 843875) (lf 8191147080333092323342) (lf 843875) (lf 843875))) (node (node (lf 13892837519) (lf 3473789) (lf 13892837519) (lf 13892837519)) (node (lf 1400971) (lf 125356808634426) (lf 1400971) (lf 1400971)) (node (lf 122609573945543) (lf 1022420481317765168) (lf 122609573945543) (lf 122609573945543)) (node (lf 2056363) (lf 8117261029244364079126) (lf 2056363) (lf 2056363))) (node (node (lf 963857191810515078) (lf 1105996) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12148170915) (lf 9298122896727891165262) (lf 12148170915) (lf 12148170915)) (node (lf 47834326425623) (lf 1130517868967493702) (lf 47834326425623) (lf 47834326425623)) (node (lf 1024123) (lf 8117288053041151606810) (lf 1024123) (lf 1024123))) (node (node (lf 990879889287708812) (lf 1144039658738401380) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 9224227824150620029082) (lf 1022413881966198798) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14832853205) (lf 8191183108030599725068) (lf 14832853205) (lf 14832853205)) (node (lf 3277079) (lf 8191291205416773091360) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1384581) (lf 3473749) (lf 8117504244514963456060) (lf 1384581)) (node (lf 125906229436579) (lf 138550545711156) (lf 125906229436579) (lf 125906229436579)) (node (lf 5436416069) (lf 1130507970812559392) (lf 5436416069) (lf 5436416069)) (node (lf 130307497435301) (lf 5903633724897170210836) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 14026940559) (lf 954849991481524254) (lf 14026940559) (lf 14026940559)) (node (lf 103915460059301) (lf 13825065036) (lf 103915460059301) (lf 103915460059301)) (node (lf 14027448465) (lf 1022424879901212728) (lf 14027448465) (lf 14027448465)) (node (lf 8523735143) (lf 8117306065240637866006) (lf 8523735143) (lf 8523735143))) (node (node (lf 10805780629) (lf 14630838362) (lf 10805780629) (lf 10805780629)) (node (lf 101716973740197) (lf 9298140915524447191126) (lf 101716973740197) (lf 101716973740197)) (node (lf 972895731106496662) (lf 1130524467245318232) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 1139548160517701820) (lf 8117450182627737239578) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 17044242358287) (lf 117658348077086) (lf 17044242358287) (lf 17044242358287)) (node (lf 16980091061) (lf 1022405086275698708) (lf 16980091061) (lf 16980091061)) (node (lf 69825364451415) (lf 5903624714399380570126) (lf 69825364451415) (lf 69825364451415)) (node (lf 3195173) (lf 8117414159328276348964) (lf 3195173) (lf 3195173)))))))
set_option maxRecDepth 524288 in
private def p35132 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3f42774c7f8bce27445bf808f0c1203f42778b629833167438586bd23a61dac36e876d18fe2bcc4e88c190bce17dc2f98b6316fe13bc2c891a981fa023a63fc59d0d561db42f686dd0eba34e432e86990e1646a45718c198b3a1c2c8e986bd23ae30648e28c7e9833474c69c866d0b3a1c2c35e91d723b60c9c35e91d70ea21c2c355876b0ed21cbc3b691c518fe47743148625238213a411e846f006210848ec816103060d1c14483950806306432b8caf98ea2f5c6148c6d1802320c155804701d60e8401b847f2259306639783931a4a341461f8ccd195e30641b983a114d147762c891d8a3b735e432b8c96a3b30d2c04751d7830e471e083808ea38b102455a51c18ed61da436e84eb09da03f404785912367037c3144c7f9a82195c63f51a98bda013c02a895513c213b437f8745129626dc20484a90f1a23a447288c511b622bc4499181138e16348d989c08b3b34e48e9870f0e1a1d548e282c9021616744c78993011d16763b4859d117f1e544cb459d8e721b9c0858755238a1974395910d0d2a0b24047876b0ed21d743b6899b12a625fc4c586ff0e8a0d1c8dc8919080a0b441f6894306ae44f44218841108e2314469884f117e232c47686cf0e5216743c64d39a3a61cac3b691a9238e4704358870f0e1a1a043aa86830592042c021808f221a015434a899312a6262c69c83ed07d62464142892a9a7334e4660868b1a3d475635e870ea3a71aec38691d189321d4a8e7c04f06694736084808ea39746fc59c51c981820c6a8e3d1c50d6247028e2c75303121d528e1c72f0dba1db403980fd069e13b4201846f072a00c41444b7d80921f6c0a749cd8bda2df24e5c9cd1396023a5aec5ff0c062d728d4d1a923832ce43b491bf8f2a2cea8dec83f105921e63d688d110f146ee1a7808ea3731b7c886808f236f013c19d480191a220024edc9db13be023a8d4c72b0eda1ac48d4870f0d060c0c20151b581fe023a8d9c5070b92168a8d8d157231146be4749191230146b60c4808e91331d1c2ff85090b4a2264450884511d60f2c363878ca357180c5af51a98e561ac43aa83890d05469e16883ed079546961a383368f031d9c2f18780a34710a42108548a2b31da48ac51a18ec60d5c0c790dd0b4a467e423884f113546763b487908bbb1dac2ee519b8ece178c3bc4887820e095a3d1c8d3110d1c8e3d18722a333228443b519783120b248cac10b011d464e4278846a3232314457513d8eca102489e518f8eca0d5c20383c6a31b11a4349518ba18623628c4c5090bd2168a8c3c765031e17bc2d3486f91c621ba8c2c0fd01c1460e36c87310b85460622b868ca2ff1bd43bd48bd892e023a391c893117a1c8a8aac76d218a0f8c864836306ca45528bec7f30fcb23543f2517b8ff21ebe3d7806ea18b1db437082e105c643128bcc7f722ef234441b4871917a236c438483b913a20ea8bac5090ac945ce45f86cea2e31bdc8b7c4ad0dc5454e3b6873506c60d948a985c4a2db1db42df873507c945ae16e86e2a2d3037c277515da2ba221a8b3c76d08261e4a448c8e3112144ae037912b07714596090815ea2c7161c2b251618a261454019515f8eda10543c9515d91a6239a8adc4af095600ca347c65f0d1d4566209879091770b0415d86828e47168c39186ce8f4f1e9c45d86ce8f4b1e9444c515791b6224a8aac4b322a712c40195143a286239a8a8c6690cd600ca8a7c5170c2a1712435c8c510d5453628385cf0b45452e33286f90d0545263b6819f07c9451e06f82dd08220cda8a2c0c509d9450e46988aca28322bc4628888a27f1b3c44b88c5117d44f61ab83c6a27714142b145dd8bba1de289cc5a3098a44de44888e310d144d642e88b0a2672244898c8e311b144be08c8144a25b0edc037912b90721ebe46187aea2531084236512780820aec12f828aa24b1f3c46b87f48333145c2df4197833200340cb512381da094208ec11f023a1cda890c005000e064a88fc35d07b944762b48736a23700fc0c0808ea2331a442489108a22f097c144511589b61402889c2bd05760c5a888c76d05ae1b8a887c189093a44327c7c2a9055e3e3a884c0532211443602982bf011d442e46b881aa2130a8c018846ea20f0154248808ea20b0e5c1df5103836a06e41cb510187120efa87fc1c9039e0e5a3ffc8d70ffd0076029801ca1f70aec87d50fd830a095a87dc05304be0a8a00ec2a3003a023a42ec8d510b943e63af90f70b4e0f24448871b0f4e23643ba50f78ebe20f442287a70f4a236444c85a50b4e1c643608774a1eb1d9c37c877aa1e71d843a4840d0f1943c624d808ea1df43bc3ba88d90f4e20f446383c70d961ca2877c6bf0d861ca41e390ed9196234c42050eb8106165a874c86d0d9e1e9446050d38a2e1dac86985c5096211b2861c8e310791e8e3d188e4a0d7430c2e25069a0d2378425d906aa1ab19743a086eb21a9439e1ae8396a1cb09141958242a1c71d9c37e84010ef5438633286808efb1d9c3be50df892a1d4a86ec18f079d084e0a58212a1b71dac28b8611095a16f286cc76b0a2e184425685c4a1af239441fc8db107d43561398678a1a712b428b85c4a1a31d8c28385d10b45433e3b1818f079543360a18392a1971e9447550c98b861cd41f150c78baa14c2862c5c32187147428f8032a18317c4250845709a9) (ReplayFast.packedGroup 6 0x475c2b78c96929b1d443db8bd0919334e42ce8723086e1b7c38986bd23a623244a687570f6e2ea45e48bd18ca2323a3ecc8d50fb12f263ab865717531edc518cd710caa322a4a6c6bd23ae25342c8858d011e03f451884cf0cae2f5a518c76b1916193c2f28d74929b132c3b58769129a18946538d78929b475c265876b0ed2133432b8625192d232669c859d0e4610dc36f87130d7a474c6af88c923ae195c64348c9886e357c3288d628f6f06148e346df8e261ce437386ab0d3219743b4875d0e5a1b74028804f00aa13b436f83e70f6e1d442bf8967129a1c044bb84571abe358c3a591811156238c45188d90cea1dd421685c70972149c2a4899e906f236c46487288f6f1b74027805509da01443b488370f6e30fc5e88c3b099e259a3dbc6dd009e015427689670f6e014c0278a31074233342678bdc946334142678be28f6f01540298d010742332236fc6dd009e0154276805300a21b7c3db8d2519f62fa46608d1f186a0e844a3c4cf128d1ede3db876d12a51b7e3b687510dbe254c3dbc3ed068e246236fc72d00a201542bf86dd009e13b46928d2b17d2347c61a84cf0aba26c221bcd390e46167435586bd23a61b7c38584370f6e28c468a8ba897830fac1f6891497531d5c336872d22361534224803105462ea2536ca6d146a0fac5144a6d87da0fbc5364ba98ed21b7c3b6833506661064564c0df0a0128c621b870b0d7a28c436f8d150eae19b4047911b030a113c6008c8f190614ac3b48a398f2a2c92518c4370eae1c2c39c86e70d561af432e8a308f9f235c3e74a318ed61da43ae86df0eda345404783bd0c9e1e5459f8ab7164a2a0459a8ae50e9a0d5c1f585070e521dd489888c68f6f474c69c859d0e4610dc38586bd0d321dac0718105021203fc3db85e5159228c23dbc7b70c9e191c64747b78f6e28c66bf865519251ede3db8bc10caa2ea23dbc66d0e5a1b7c01a8a3118e22f5c0498a39085a15340ec8143063631ec14782ef18d202dc15787b722160d0a51ccc71006a1ce4373866d0cba1d7436f8c830cea1124452803111a623743ba83e705de0c6c05b82890f6e31a446b82af10360d0a518c7390dce19b432e875d0dbe28e433a88a511a623743ba83e7063619541f3872f1aa611242a3803105120e5c5184a398e5a1b7c216854d03b2050c18d8a318ed21db432a879519d634ac1778a3107d628e25e2c06f016e2b068ee87aa886f1c2c355876b0ea210dc0718105021203fc27f8ac10b1a17945e28bc91592190c6494bc58ed61da431581e9178a15bc5648d66978b2b240268cef1a122fd45e282b50126307a5e4cd89159317345644ac181c601cc3b587690c4a11c46538bc91a1a33cc6b58c9717f2024c15a804d1582312c0f98c1f8682031c410889d0f912b0615a80e3010601cc1a08821113a1f2406381e902b910de3a8870b0d561af436f84370b2a3454047494d8f2a278a41bc795129910de3b585e50cda113c8f0808f02c2061c0be8183086e2b246778d091926307c56080f3106d2b263b587690bb21e545a84ac18ed61da46698795159110de3b485cd0f2a355c6238cef1a12324c60f803b00920ad4079883719a62b0421b912c906f0ad41a0881d11a220dc1dc837121f632d2669ccd3188e0e8468451e18dbe34528edc10f029d329e3b48ca723b317a42f585ed16c1329e3b5876918332d3c5bacb810be22d925a7c5f30bee2d6a457c06f0f5a234440e83408e47167435586bd1a72474c36f88af0e261c8c3ab8d1516ea023c2ca8b4e96eb1d5c3b5876909fe2d3c2c6862508e2306459e4b4f8cda1dac2278b7496932d3c2e485cb16912dd62f28ca6969f2d3c2ea8b74994f1dac65351cf82fa055a8e2c341076e46e68bb881ca20311bc2794d15809e014c19a47238e461da43b68c7f98222d02569c7450e9a2b4a417c8d3105d1c8e2ce8751115e1aac35e8d3923a6345439191b900ea0ef40c2818102f631fc151803100521db4201866d0ed61cb406184490a9a17940f347239a2a22bc389859d0d5634e43b587690eba1db427f8b4116662b8c5248b3d162e2c2c37f874505a21bac2f684a90b961c8c3c64d158b3a1d4445787130d561af469c91d30dbe34548dc81050636440418c51b98dbe023c88691cea35f1d048d5c8d311961ca268ac66d0ed61cb436f8075030205ec63f82a304be00c418b831903b611242a78ca7a3b62cca3e0c8d50f8131fe3b4872d0dbe1db419a8333083208fc06f857d08e231fc6c18c4b1ad615745954c7f8ed61da463f8b9516d617f45c64c7f98fe46ac5bf4c7f8bfe18245b14c198ed61da45a08b33162e2cac30191d8915f167435586bd0d3234e48e9870b18321d5c8f08c7f077a06040bd83470eda3044336828f115e2cf2608d1c515c522be3b6840318220cac32e875d0e5a1b748a191af115e2caa608cca7182234541b98a7ea2871d1437f857f228615f28d7c7450dfe13bc27691438bce11443c691430d1922be3a286ff0be61e3447488c5115e460458b4c7f8d7a1aac3ab91e10e161a6432e876b0eba1cb436e834b2372023c8838405065601444f0857f09da1bfc3a28c7f235e271a60ccc1923c31da45a051df8e96158c8a0868ca35f1e348d789b6a3bb235c3db51db96462c2c21c85cf1aad476622b8d6a98ff179c63f85ff0c06271c5af808f2383)) (q (ReplayFast.packedGroup 6 0x972037c7b300dd1eae3d8806e8f531eac03747a18f5201ba00bc7a1002d1e763ce80168f3f1e7c00b479b8f36005a3ccc799002d453e21c86e90e7e131c059831d04da19e2423c847109e236e476878c9127181c205818f07921c9c3b083cb0d9a1c84363878d11ca236c44985aa878f1d941e343cf8eca0f3a1e4c76507910f363b283cc8eeb1d7c3ba478d8ec21e322d3c7630b4d16ae3b185aa8b471d8c2d145a58ec616922d4c7630b5119de32e86768cf3197433c442780aa109a6abc0551aad354e0278d529a0b1bdc6824ccd8cd233328a2c051239d44c60279184886f1d9c21b512f85a64692894c76722fd22ee33288baa23f00fc897511980aa44a288bc05122c9442e3b5914e83331dac0cc51018eda447a876c2bb222d439e16091188547014c151446f80aa11ba239c05508e511b602a846c88d70154235447180aa11c23c7c7690f1d1e4e3b487928513010414445c18ed617022dfc76b0b7d0f963b683e48b8b1dac2e245bd8ed616f22e1c76b0b8509ae335826a885719a421546978cce1a5a0acc05102b1056e028815a82bf01440af415d80a20572070c04f01c1030e01e80c2828b00fc0a2415780a2055a341c6650d051a1633286848d2b199c34a46938cce1a4a143c041050d0a3e020828e85170104145428d80820a32224c0430891111e0218446889b010c226444b8086112a227c043089d0f763b683dc87bf1db41ef43e18eda0f821f1c76d07c51a1e33286868eff1d9c3bf477b8ece1dea3bcc7670ef1358e0278d6295e71d7c5794d258ebe3492647c041191d1b7e37986dea19f1dac8c150cb87da432a438c8710d9d432e0c790f7219d1e5e3cb8016a0fb01bc09787cf0f553fb6237866908521cda722c737025635d26c4c6db05c60b8439b8d7f8a32146c0194d799af23eec3288fbc9af3195c32a907c9aeb1b6c36c80b122a135c601780270969359e0f381e10142030a43bd0cb10ed358e07f84dd1aa5357e16980ff020a0cd487d83189aaf1364213c42708d9354e05580e095e71d8c3b28af29a8319943418755058a330269cc6b10ea534ae375827305e528862fd85ed144134963b187611729347e33386ab231933ae67580550b01343625084f709ad34262ca87569a0b0d3c5fc4b898e8a1d1c5c44b5f8bee17cc5af4d01a17e405433990aa8d03437c3404cfb8b1a1d5a679cfd10ce63e5a677c02b095e4402675c5810afa10a42364cd38a1e15325b1c5f70bda2d8a06dc4af01b602c2666c48f092a10aa664c17d02f61d5a660c7530eaa06241df4cb58a221cda657cb3d08ae2caa653cf991d3e0dc47dc4c8f80ee008c1454c8b9ce2426426790929907391477781ff1eb131c67af8ef703fe393260fc5930ea52fe627f871293131aec27e870c919705b489648bf8cba228c412867706ee20f634c83ad0ea91e4639c86e70cba1d7c451882511b219e41bd852d0ee901c63338c70803b263c21b801d124e24fc60f894f00e21e4445f407186ae2fe448b83ed05a2010c36f89830e721b9c3af8405078e20f442088e311a6236446587750b8e010c36f89830e7219743af803f00e226243a687290a06153c2eb896a80e3199c641401d97f2263c02186df086e0da44c1891707de09cc6478403117e0104651807d00f6006c038807f01021e44641893f077e105c00e81571915323e6369159132d322e7f98efd07423fb2643c829102f231440b4c838d561a541938c6898f712a48684c75807e01048734c718d561a52636c795131d0bee17d86e298d31aac3874875918a21d2623c03f007a006c00c81e703ba30fe2d881b2987715ac39b4c2986ce1cda60fc03f00820d741fa839698030ddc453c8a7118a20a25fcc03d00820d1c169831897eb2294469881497d33f143288fc697bb43b43944bd186d20efa5e4c32b1a752b061538cd891932b0403748ad864a0cac1f2475d8c421e3a36fc6650dbd1c8e45688d310e51b7e35886808dbb16342bd459d918a229a21bc437131e1da445f4437886e474c2ce86bd0e2634e439186df17ae1d7464588c90d5619b436e8bd10eae2f24047834f19161da43b6864b0f2a18fc6498b1915ca292c64b83ed0c3e31ec0ec91c2979331d4397816102fa060c2ca8c29068e2f241ca8289222e00c4636844b074232bc06f8aaa97a31d445e84bc98eda29b42018c7a8dbb1d74464859d0d7a10dc69c87230dbe474c3898bd70db92ea64f9840d15411b76645876b0ed21b743ca863f0ca22c6464b8c8f0c522f242b791448ebb232469c859d0e4610dc36f87130d7a19748e9876b0ed21b745d48bdd0cae1d740f487950c862c646bc86290b2215bc04780fd09d91d763b4875d17c71e54504475d8b0a1aac34c876b0ed21d7436e87950c9e190c59f8b35163235e430f8b2d0e9614245f184ed08a2477c2b186c5236222125f1c769047e08ec6a08c3f073a2ada5d4c4370cae2ea23d6c8d10f5a01ba43cc87900dd2f763a886571a0928c645288d311b925360bd808e9193132c8e9859d0d7a10dc3898d390e461b7c5eb86ab119211c44a68c8b146215bc3218d7894632f5c5184ba98caa35c24a6d1d30b3a1af439184370e2634e436f88c909961aac2388657175225325ebd1d70f6e1d5a5d4c72d0bce13445e487570afa1edc0bd8ba89793475c2c88ba9a3522f5a4a6c94d0eae) (q (ReplayFast.packedGroup 6 0xa5297dd2f302614be628885df034216fa97bc49108e14bd620b8792a5e721343eb52f188fa1eb2977c6d50dc20c5a976c16f021e15740a852eb8a6e1cda974c163021e083409892e301914b9e33d8448a5371fec14b40f981f24a6a972c207252a04c4971c7d10f894b860938736a5bf043c09852dd84c60a2a96dc06b00ce01b413a88050faa1ef496cc12f001a02da96bc57302b54b563dc80b6a5a7044409852d189be15e423552cf91824b363ed92cb8f9e04c2964c59b25654b1e353846ca58b01ac0368279258204da961c7fb0ff94b0640287d4a57f0e8412d8298a563024c95852bda3ba1f0a95dc0c30df61b8c1808682a5732c342ec8b40a56f04bc943814ea56b024c06552b181924ac43e152b3822a06540a787dd0fd14ac68ee80b8a55f025405b81950fca1ed2956c09f01f20382955c4ad0c321712954c2c305154a9e0a18393072e4a961628288a54708ac950c10721f94a7e0f98165252a04543e287dd029d22f602188bca53b29fc52483e915c54a6e04f80c2a533037c20c5297822a053294ac09901913a8e01b803b00723a8a949c2a905354a463d588530d494a3e0958032a193122c864528d84b609d25c3c305051127364e68b86a5170a8c19a528982f20572943c7cf0fb54a160ff8e4286f3209c1bc528386a648ea940c86f10d149fe16e925aa48b1cec92251db8e76476a92fc6e924bd49f63dd87d2a4f7129426352798242056293bc2dd249949d616b83f907b949ce0a583a6a4e31944260526f8b0a484a234c4690d2549b613987410ced49ae36683ce8e431c843c6526985a60c6a933c2d3066d49960c783cca4c709cc1bb52618a0e169292fc4390cf149761fa835d10f1496e1fa910087bf0fd41ef525986ba36248805257894a461a92ad15b0dc5494e8bb83b8a4a336241f1524f8d92168a91ec73d0dde48f2926c3e5038e0f72925c09f006549261a9873d2475491e38190f2a48b1bb43ba52438dda477a920c14b08ae159a91fc17702ad0a161428682a47b0fbc3ba523b8cbe1d348d543df86ba0f7a91cc1430a99463e16883ed231d45ee8bd8250a46f1eb43e2488b9116159291ac6a90d29458e0a5874f0a0a458a8bac14b0e9e45d2919d0f7079148c60be815ca45f050c2a5522d8a1e152a8dcd1b9068548ae1ae8392a3e70fe48f9431186221b8a914c17902ad489e1ea8418a44b0b5c1ee522386ba1cda43cc2dd07c513ee43c84faa4430b8490fc2e322c148760c2808ea43711a427552198e6e485e2128446a42b1d0c8d5515da2ba1592909c6990ea548463548692a41f1e942d2520d8a221522905c1ab22a948261318286a40f06ac2e15205884211aa901c6e90b0e1cfc28285d5240310e429884c110d621fa445c88b0e511ade35686928d031adc34051ff8bc21df28fec2dd067547ee3d28728a3f310e48a651f7824247d60bd8156a3e70b5c1f151f187ea0f8a8f7c2c9077d47b63d591eb901e0a528f4c33706720b6c15151e78ac61e8c44a51e5855a1eb28f1c2dd07b9211e20588471125478613988bea1a71ba4869514d8b9e453445551dfa2661dd28edc6ef0ee9431e21c85870a0a1cfc86351d38df243828e7c7990f85471e0539130a387029c07051b18df2466a8d4c5cb094a22da8d3c5110b7946962e59182a34319d48c6c5312313220445448c589ee23128c2c5090ba6460e25285a2a3030ad4896517f85860a3a8b9c50722cb12a42d1514d8a6221f444a51438242055a89cc4a50b4d43be3d588210685437628b85bca1a710e433a50cb8dce1dd2439c8730f46158a864c42108dd430634c8754a0d71e5c3d048ab894a22aa45fc741117d357e3b0914299df1d8c89c4cb58ebe43ba471c2d121950d161a28d5e91af007c67748d5880e468244cc7651131234e3b5906a8d03199434048d18e964602467c05521a523363b690c8918f1d9486e48c58e024302461c76b196922b63b688ac918301248ed475d8ed21d723dbc2c90f6d22e63b291a6916f1d8c8c448b582f60efa455c76322990f2e3b283ca8ceb197433a412f806e04ba346c65f0d1909de01c827684f300e413c4275807209d221ec03b087910ee01d843a887f00ec21f40bb806a02ea05bc035016d02e601a80b8817b00d405e4151809205420a7c049029d0536024814c826700dc09940c7808e031a065c0470195032602380c8819f011c06740cd808e033214bc04b052d0a660258298852b012c14a4137806e04da220c03b08810a6e025829a826b00dc09a4131806e04c222dc04d08b51176026845c88b3013422c4461809a118222fc04d08bd1ec647187b084bb238c12e48a191c622aa441c8e3110520ae471882a8f3b230c3ce48579186215a406c8c31019200e46188028f77230c3dd481f9186207a3e3c8c30f8d218e46188628f3723443cd486191a222d242ac8d110a9202e468880a8fbb23443ee47d191a21f42427c8d110c120c642788308fe3213c3f8488b9142222a440c8a1110121b6450886c914b23148b9482791a6209a43ec8d310f9216e46988a4909b213442d489d909a22e2433c84d10cd214e44e88b6909722744254821913a2082407c89d101d201644e88048f33235c3cc480791ae214a3f3c8d70fcd1e5e46a87968ff723544034729919e1ca23d9c8cd0e511ec646387288d9f2304367425d8ff6) (ReplayFast.packedGroup 6 0xee2a54c371077150be24b8446863f1274a174315862a1b5c18f52e182524b82a53c093294b019c8ee87cf017210cc09854a3892e5102a50d30308b950be0c3942ea93f1174a15843ea93b1a4415152cb892211ba447c1892925162e2c592cb111d526e097912504a15266210848b088d525e0c380fb292b08a412b5493892a165aa48c0f1097602e2a47c22502b9523625e948b812a02e2a44c61d0f25521e23c8458a90b0b3404754838bbe520628885c2a8ff061c07d8256a8fb061c12b53f982ce0ae40a683b710761f82966c163259a4fe2a3dc2bf077d51e636a84f2a4f3086493c5477843e095aa3ac1e904ad51ce35886f30e1d51c624c946f89c651b607f8500a2f309448bc83b6a8d7123c23554698ac21162a33c2c7220d519608c815a921f14442df490d921e243404752f1809a4bc2a31c35d2239518600d8021011d517e1318366a8bb006400f808ea88b08c4a2252d9a3ba4b62a2dc4bf0171516602481eb22f5515e24c81090a0151562118448a8a7126426f856f08d551461bf828aa89f05141c08736a89b07dc9df544b820a510401584232893030c1809308a88f05ac96940a58146029437154458ae250c2a21c49902fa15c42cb54418cfa1122a1fc4d103f603229bcc2bb26f150f63fb8250a877133c064543983fe031aa1bc085011a030c0158446a86b07fc94a530b806e4c2aa19c41d0d16116a05dc093097602ea9d7c6f7275d50c60be9278a85f00f4080808ea85b11dc20e8459087650ae403885ea85318743c74b49884a11325a3d4291692175c2ec8b46a85317345a454278c3216f2a12c4e50dc50c9619286e2a84715740a75421820a0294061541f82220dc4097541d8106022c28053f785564fdaa0dc4910d22109aa0cc25b23d545160909144a1d7021c8755417854e096c13c5415859a0b14341541389d2470aa08c50f0b1a1532a07c163021e080c96750f1821643c2a06c4930a8e111aa05c099018d50260539150a53f039c94f54018db65002a03cae5156e50162038a0897532ea4204840b13dd30269f18c9f19f20dcc604540381ce2fbaa00c31d25520c6a9ffcbff02de3232889d11305454ff61b7816d025d4fee0b193f9821e05329fbc39b07654fd60959150a7c34f746ad847f1af52b069f08ac119714a361b9928ca7e705cc0b58c1aa7e31f4c09853ef808200f418e53ed81da4fae04a80b6a553199433592a8a7d303dc0748beea7cf08a419d53e586e62a32533c3a114cd4f8e9f18c0d06da300a9f1c36f06e2328a9f0c2b3055a326a9efc03b007232a29eec4870906353a9ecd3d90f514f6e07680f517794b663e792d8a7b31f3c09b53d7806e00ec60953d5871a4e4a9e9c04b008e2f6a9d4c48f27514f469e88d6f0c7a35da9e8c6530c8236029e7c7df029d4f3660a855d17f94f2e452884307994f2653a8a7b087229ca9e3c7c1018d4e4e332866b27254f168618824a787138423653c18ce632029dfc165029d4ef639886670cd215fc2be84df08d94eee2968a8c81ab035427753ada75a194c3268d7ca75b35cc3248d6ea74f4e9c9d653b98d9a16a29dbc6650cd60b1c14551a18dd210e48d053b5990214ac64653b389c64ab29d8cbff0caa306a9d7c34f0e254eb6644865119194eae42987aaa753199c334856f08dd4e9e32a86571add4e962498448a7470d34166870ea7430e84613538d807e4e329cfccb918460dc4687539d993e19cc67f539b85460cca9ccd12706654e5e0828500a72b1aec3865393858a0a2a9c8c3470e1d4e3e16683bea71b046c0509150a717226c8c983c8a71306a40d28032a70f1b5c19b538584ce0d9a96bc17d25ad4e0e210844aa70312b4277537f8aee1cda9bec7cf025d4dee15f82a2a23f05dc88f537984be0a1a1eec36305c20f729bbc687058e43829bacde920020bb481d53738e121b8a9b8c051009e09229b6c1b122a64db29b7d36b07c54db60d8936b07c9454e39a9152a6d71b8417082e311a54da621c9344a6cf0b141475365805a0a2a9b1c6ab0e194d863e387eaa6bf1bd41fb877aa48746142e9924291a3197c468535d82f205629adc7350b5a16e486283e4a6b3052c77c535782f605728a9c5c50966454a9aac5170af54d4e2dc9154a6a306c4955534f81de4d3619f80b723ba206a9a5c4c109ea1c329a4c8a50f654d1e2ce8896a68b19d4260934390da22a286fc44f092e437a9a0c2c7051d4cfe24b844ea67b144c3a9933b892e112238cc6a90eb11c5e0a383a68acb1c6c38b8719105e1e8c1d3856526730eb42c28756a66f0b441e3521f8e6a4c7490f83e2a66b12c42244213881a084a999c1872663042412b522f8a22177c91742858df60a1292cc76d24b1295e992914494ab4cc452a85cd14ad4cc62e485d714bd4cbe35e801d011d4cb63558470a6570dc413a532982f64c9e0ad9325824a048c39b532388b21f2e43387caa64300b41109228a63f05f42b98158a63b0d8c17083e2a63704bc1d9931990761f52979c477083a04c4979843aa62f1a2c14b53158df61a0a989c4e10a014c46345829708be219c408530f8ff60a52986c03501e21e82985d2cb0f514c2638286e2a60f0e340a25305892e4b9a981c8670fc54c0609683710a5615341ca8a8c9e7b01340248f3ca5ff4a6c3fe47bf887621343df51d18936474297ec14d0026)))) (q (q (ReplayFast.packedGroup 6 0x46b2793c4490056030a78ec2c3050d3c6e24684df08e13c4e2ae811502a1155e11691c2899b155c26684589e0702340438305170e00a40614da1a1c20a2261ac25b04ed203607f84e3046a470a3ddc71108671b54277442f8cfa0a2a057c03b10aa1eb4005843a80c310bc0578f1b09023c840308ed508ee3c7421981bb1dd64aec2b785b10c4e189411b919c886702bc78d847f1e3e10bc23a8f230a020424972442f815e3c6c23b8f1d08fe3c7c26f8f25085e190c775442f815e3c6c23f8f1f08ee3c7426f8f2500c23b5431a81bb1e45106e25f92b080c302bc78d84811e4211dc78e84831e4e11fc78f847500c23a0c12c8f25083607343dd441b9dd611d40578f1b08fe3c7c2418f2708ee3c742408f212576096626f856f265901860308111015e3c6c23f8f1f00d6019c084810501fe3bac6d08e1503da529c065c7f504a101860578f1b08fe3c7c23a80610f9a1f0428080af1e3611dc78e847f1e3e019c270948d01323852030c0af1e3611dc78e84831e4e11fc78f8475186a30cc20d8efd00c236843828501014a1364a244061815e3c6c2418f2701963bac20d8efd058e0444035812f06d2511c217843308fe3c7c033806100ba01b404a948b294a1ee440d879b04b21c2c1438f0d06870b941a140cb815e3c6c23b8f1d08fe3c7c23a80cb26263852065c0af1e361204790818708ee3c7402a847f1e3e019c23a80990196023c0208efd08361f343e0948d0a01106e0578f1b09023c842418f2700d6507c3a88f12819704440578f1b08ee3c742418f2700d60b1c16682c11dfa3c4c781837104b652f404c806100ba20343e3879d0836032a962cd6329d920d60f6940a815f4b1429180af1e3a11ec79085370a8a3a0c41a8efd08fa3c9c035806d0ea23c4c1b8940da95604da972c64f1dd54b1e40f87f8906b02bc78e847d1e4e11e478f8475186a30cca25867d1b4211ec790847d1e4e0b1c035806700da30d461987510e6e3c4c13192dd05120da417292d9106a0ee2962c0af1e3a11f479384750d62113a95dc6431e4902be23a8421015e148c22347bb8c6a3c8a057c47525761eec23a80af08424b9c61a8c33258a0b6c371467b820a030a057c475084219ec97380af1daa0154021806b00ce30d4619940d1b420294a4c844900664b1c086813d0996137c2708e831e4a4b9470a548d8996137c2708f2529e23852a06c0af1daa025433d842100d6019ca4c948d0996137c2708f251c2a081c06487c50fa24b4c741940d0a8a3c8c3188f20a1e30b2c878548d884211d422486a722314b1633d847528aa1a9c6ab40af884201540218475186a30cc0578e8302364b1479084891e4e4b9ca4c853f291a108423a867b1e42122479392e7186a30cc014873704d21b8c26c9205096a16ec2be54ef8a7e1cda962c4210a8a111a057c0af257611d43ddc421298a1122057c7bb025a02bc2108055008611d461a8c33258a4b9c37180ad0b6b0b6c01940af8cf6108423a84d9015e526490294ef096a143c2da854aa58b30d461992e08f7719ec95d842108ea028408280c3089207140db86fb1e463bac34192c709be18dc792467b986a3c7c2428f21084211d42438f271866526497587bb024e151474184490cf619b429192bb1dfa015402192c5291b00cca0cc0af015a1b8a3ddcf1f090a3c84a4c85411e461514741852300d6019c76a811102621f4c3dd9419291a3682a0cd2bb1dfa3c7c2428f21090e3c9ca4c8523186a108423a8c33089219b42a28e83258a19ec02a80432832029401952c584b21d4496283711e2550660358e831daa044409887d310063bf4016802729e60214165941925de030aa79c751293a3c4c7818371282d506676a8e8300d601b461a8c3305820b347818f1304b60dc409987cd0faa1f043fd941907363c640658e1529db0cbc37140cb80ce01b423a8099052e032c34484cb08d9539e1af8032a577108423a92bb29da3c7aa20c2df01614aee210847528824aeca7354eb8cfe112295dc4212576368402184752932112429185450cfe3a0ca7594eea9e3081c06454efa93215142a084750a0204240f354eb80aa01ac0338c351866132c27084d90dc63854130809329d61f343e080caa577108423a8c35186653bc78f81050892510433f850109b2029495d54ef884211d4a76c48728823c9aa75d2d302623b5408680ad006553a608281e6a9cf3c842448f26a9cb042c28054e3884250328e6c6ed094a174c26051bd82f247321d5c357075646f41e352238eda488aa70c4172339537e8f9911129bb069c0d19150a9b7128426054d98cd2199c398857b29af123423654d5a9aa287450b85fd14455356a6a8b610c0a2e02a6ac60b0c022d92a69c6f90efd53462e085c30a2e18b2476c2130fe223b487954cfa2a2108439b83630065533633486650895532e07d91c2a993145c30985bca59b043c96654c7843a08ac2e0546988fe10742669468a5bf058c96f54c58de61a0a5b7c67316dd530e3d687c5018d4c4607084cb262152fe04994be9b9703946e554c185821d52a5fc0e5017147ae8f587e086030c043715487899a521aa5ec7d3025d52ee12d8294a973008400d81830932023aa5bc48f011d50ee04c943aa96b0814a1d53b384764ecaa59c4e904524ab2a58c86700dd52be27180ff01c152b609794aba632) (ReplayFast.packedGroup 6 0x4b1c128526b8bbe243a2d5d26b0b555756224854eaba712542a755d181f2548c25784eeab9f10b42a755cda23215faae5c5df1171572616983470665571e2f691a4a567154c95952ff84b64bfc13c55c581be0cd2ae1c6f52335570638186030f1956fe38186090f1956d61698334860f1b5438742f985f20c1c37155338cba10e4a99552f8cce54c21e7c357079d4ee601095b48b530d5c3b1818f2a5e16a49dc55bd8246057aaddc6f70e1d56e624d9396a317462c1e3518f87da463c8c5d18b0ee956de4138376ab6b01d40a2437986f22372ad9c08501a647a2927c8dd11b246ac448924eab634c940af55af86720b048f455ad834255faacac6f32b2956ae24d85008e2f0eb438b53b9a7720f3aad4c2dd07f6067c1f055a78eca0b44a8fc4a12a3d56962f090daaa5f101c1ab818f2a5d568e37586ceab432fd469548a784e649b4453837aa78b0d541688273079a4f141bd559f88164cda8ffc3fb23fd56761ff877ea6931d849a4559b8dea565a9a4c65f0dfe4d22accd0c31145565e1ff877aab2b1a9c387488d87da22348ed5593a1b606ec86c44d789ea135a870c6f321c1564637b8318ab1f06a425985c4ab1b1bdc18d468f8dfe1a3aac5d0c324c9562607d80e0ab0f06ac8f948b9834222e2ac2d33f089e124c38855838c364bd2abfc4ad2afd560637a8778aaff18642e048b98c2a0662446d18b117120c6418888c84ff1a1c13f557d87061cdaabdc5bd038e1712abcc041007e0e5aa76c17729d955de06f8338a6971ba421c84a50dea1e3c2f388ab112e167443590d30d324d2aabac7a5115545ce30191728d971d9441f86ca8b6b433c2da85c2aae712442c0550f8cbe12a4a8755718c2e1e3aab7c6130f1d55b630d915e8d971b2c41b556b8d4e1c422dac51d0a3e16d43715569a33e4982ab3c35d07ea478aab2ce6f1e5e07cc7e455638926113aaacc4392ab1558631187929caf07cc72b51e38826478aaafc5c92abd50be24a844ea1d343a4a6d4b7d8f32058c5be468780860104343427f84fe50baa78c41329e1557e2f59172aabb17bc8fcc50723f12bc621c8af0a9ff0b4c93394ff255a556e12f8318aab3237443e8530aaaf06ac92e555583560fd40f1555380aa35fc9bf812aaaa3176c2e88b50aa9f1b6439b4cb586ae1cec65a554d86ba36248f84725a5ca1cda365c6cb0e4a0f1aaa5c4ad0b8132d62828cb48ab315648d55549807a00fc0ef55478ba24982a80c5d12a0147c61ae91f0aa8b10e4a6d52738e9e49caaa1c41107c155060ff8e7c996b1d3c65a553f80a6015434b553d8dc20c62a9dc60522e554ae283952aaa7300ec01a84c8aa6f00dc01d8532985300bc0188c288b6b0b7c2da5189a31219e2a9ac52b1fc154ce29888810e5154c628b8736aa1f1c043d3527b8b9e49ea6edc6cd079537666ed84b91bb12106958950e8b5321042d486c9235554be3b28895113646ac8c986cb079d54b624a8446aa1f173ca87552b895216a2a94d2ad03c553eea7d81b2a85f1a1ca178682aa4f00bc0d94f0fa5c206ca6eed0610976377272ecfad1cba07cc78755258942131aa91c103018554867d78f5104063b9aa8fc6f1114954767208eeb041a3f02211c4230969546e7268ef7041a3f92a8cd5191e4a07ec70a551983ee07cc7354e639cc63ee4774820d1c7d398e7318f1703f6384aa8bcf531f72080c7744dff9cfe3a7c1068dfeaa2b07ec708551385ba0f82a88d36b22a60f8aa87c5072a1d453e2ce886b229d543e25285a8aa1b1ec4451444d88461132a85c1e70206359aa84ce691f7e07cc791427f84fe00caa7ed37729fa111aa83c423088d541620894f08d0b1aa490894990d09540e0c18144aa03141c2d4516da2da1b842e054ff866644c419d48bb91760a8aa7ed377011a125c1438682a9f700ac29054f98ec6141c41b54f7a6d6454c1f253778d0e4ddc14354f585ba10441f254f38dee1c4aa78c2dd22014dbe0d8936ea9db04640ac46778dce1ce433b54eba9ce4e242df85c10a3e12cc01954e78a3a12c42de54bd907e0f3aa5ac6f705ae0c5a9e5c7652795529e16994598dee1b8a888c6f7095a444299bc35507d24cdaa27c16528b14cbe35d932ea4a31db49284d5f8cbe357aa25c4992895501e0b594a68b1705bc2c5533d8302513a5d4cba9280d14de29b933ca95712342cb531b82da4c6aa52c667265136263b68d889fdb01547f64cef894a33ba20dc0e50835518e3b69462a93b03aca5a5439813250e2476c60d11d9084e3068212a6a716b49a9548d89261402423c607108d4536283914ca3f31cfc8fc531386ae4c4a789c1691e25133623d84cca37b01448de541f82da507aa1dc0eb287550fe075943ea867120ca19542382d2508a05dc0eb01754a36153928ca7471bdc9d1545182d604c298bc2ad262d4cae158932a84bb198c12e442f858e10ba973c49b25cd512624994eaa84f0b14a28541385825272a00c4ad284d4f1e3689400a70708d4a09530783024c1a468c70111a14b4624692d0a56b039495a4b8785862e1a923c60f248d23060b188c0903303a41a093c71031481624593829aaf122c90246d3891a355a21bc6d3086d44662459118a1db0104876532d81be0cea989c2d108120f1a731c1f303ee398a972c36129cd49a61a39268a5770954129808ea563467c1e651ad8592)) (q (ReplayFast.packedGroup 6 0x1b6c399866b0cd24e341f18ae507da292c09d80bf00655b765da8d190976348ab1bc6e72c6d5b6e32a8ce8adb303fc38956d7974e31bc1768c6692430c74491892129b95b566108d0b06e232da5e9cc2517a607cc62756d38e621b6c39986d10cd619a418c81d5017e070c94754df9502265c36c87330da257dc1f78ae529be292ab68d4dd07c55b3e042808904ad5a9e0bc96a6ad9b361c3218c90ad9710b42a64c0f994a33f41b88c0ead931b4438956c78cae348a264c4a9099146ee332866b00820b0c8dd8288ad8b199c334857308dd5b0e64d867319895b062e396af168d5afe2eb85d916955af6a6e83e4a99b1514a6653c1a782319ab5dc1c9036a35d2b5cc5cb17292d462e685d916a15abe33586692d5d5ade1aa83eb06ed5ad6603852b19c55ace36881cf03a21dfab58c2731495593e33386692c9d5abe9c490cead5b06ec1f154cd892a5332b55c5e916692e4e2f48b928607199433583032d530b0c14456a78446095ab52c3550e820b441398d2b190e0ddaa04c12128115a8e1b783711ffd5a86b5086570caa42dab50cfe10ca23f72abcc6d70e1d4966abc9258ad3f03b4b4ec16b04a12bfe25284a915fd46d624c91b4ad37123404756999f2e3eb41768dbead2f1e5459956958f2a2c8a1bcc3790ee95a4e2c68752ad2317bc2d3568f918a1c8c468568d8d761af4047568b8a2e59fab44c4ad09e55a1e36a84db0e195a16247849909d55a0e8b496692bd15a06355869289af1bdc1a3912f0e26031426b54678082519a6dec48f25ae15cc017846a9b7336e46cf92d71b7904ce099801304f159fe02880550b0559f68e780c8acf7179c3c7552f80aa145c3b587372a5e19a48a8808108d959e631c8fc492d725ac4b7808eacef15c40ad567587420a6291fc119247d52de02a94b6ace7108427655f38baa57cab38c73f0baa54cab37c22f228959b612691c5856a471289ed0731d7214ac84248cb91ca20fc473882711d2205c2ce86eb05a20d541f4874104e649b489e82f306ee59341bd867909060adc4654ddb9bb643e2ad4c4112b5159ae0f68e70ac4b14442ef96248bbb1bd42ee5669891a11ba392c76b0db212cc392554f8ed6553c2e252158e8a1e32360c5b90f1d09fe28e851f0a221b5413f46058a0e4852264c6050b4d130e26486c10985599e46f96658b3a49b2b31c6e90e72174c3ba55a38cba1d9416895a28d9f197437484a10d9d59861638288acbf0d8c17083e4acbb028401955318ed654c2b2dc041007e0e52b2cc19f23e12dd68ec8b7484ff12cc13f56578c824252838ceb70a5a41c2b2ace4b04163bd23e8c7d10f36016409750e98cba43a2b29c2af067e207440087ad001209d2393c18f24ca1c9c2d248718cba1ba44388d0ca6d70f6c9b5565187da292ab27c49108d9592e37490d30baa592a934c6f724d1539638694e50e1d532e10d94ca96cb17e45b2564d85ee03bc179446588ca13aab25d3432bd559262f79270ac8f1814b2242e98d9a0ba2b22cc7b0ba2477a874c4390dd2175487456438e921e32b20c5c924c158fe282963e8a67141c21c85cf0a6558fe2c385308e431d8438184a1114a210c4748721078d43a627b90e8aa0b0fd4a8253ab894a173c28386e908721d8432e9629115647e444b88950b3a21ac452887d21a6131c26086ff0a660acc24380f102de4eaa5eec76106ae2f7489e563d8a0a161c445c76506ae052c3a7888aac7718048c2563986ae48eab1bc5db21a628c43ba56358222526e0b5949aac6712b42e256318e0e1b8a347c04d00961a3ab17c4650b0558b6358871485d30ba4263562b89ee128490152719156225c43584a508721ba493891f8a7574eac351562991564d1c92f5627891e11bab12c4ad0c2e16f2b11c549039a15328cbc6f30d6251cc69c86810e1a465c3aa51c98dee4722a0cc58d0c4d3c3ea0c8f0e82b3009c0ac56218242029c0d9548589365212b0fc4ad2bd1188e311878eac3b13dc2f884cb0a46161c2ea90bd2176586e875924eac331444b0bc1a1255545be16d916eac2b0d4c3a18836ac27061c047848f093213c297ec50f0b1a15f28d9c4eb236613b23eec7dd10164bf2b08c093018d583e2c9811d0289583632a909cac170fe4aa156098ec646a428491faac0f1e743f58192aa870b740cf9542ab6f48f41f782732b6e2372b02c1ab21b1580e1fa81432455459628485fd22c958062fe9242abff449409b55fd821e4c2aafdc4a5114957e68a593790d2957de1f58a80abeb21ac8e652ff854e4bfaa87c7632a1d45ae3b6916aa2df1dac8b7549d81325272a1cc0e9287155ae379956aab7f1d1cadf525f8e7e497a347c7450d1d434e39f90d2a4db1bac936542784c6509a980c3ad2601533e02a94cea6230ab49884c018dd649b41398c00abe71ba4af555f18156108aaf7c5db196957b61528296a49f126428046bf8a0e174492787750d7e1b048d5889521a116a628385d10b51463e377918e8df3175c58546878df21a1aaf5c4392bcd57a606f84f2a1d3128487455e789ee536aaf2c5d516b121c625088709cdb3f1c0f98e6cabc74c940ab45a9880e16a2af0c1a104854ade08792b6abbf17b458e55dd8bda2c4aaedc5e11171576621084488b5720fc8ab85aaa7cf08ac9f353918dee4e42aebc2ef269d547e381951e949f17342ec8a4ea58f) (q (ReplayFast.packedGroup 6 0x35645f58c5b101a353c07a87af08ea4a3a963d6e705ca02da947c45524673fb46a651b785560e8414a5149833a4542889c79321831e1c1194d13965e09cc5214d0f82e203cc963833e9a13291434d90ee981f039c0798bde96eb00fcb5d48a7adf6303a1d8c8a703d607b45e74233846610141d8865b156e1b6c39989971412101cb5e8ae48cb71b6c64f43b18cb608cc20286db16ea0ec464fc04f00a60cea5bac6db0cce43ec95483328763327c32d94df156e08cc36d86650da2199c3358d0f07362dd46518cbf22260ec25bac65b150234241198405193e2dd436d86d108060d1c199831912420754b84939e9a1f327c3328b3b0cb6537c6848233080a2dd467c8403068e1b6c33286670cd619a419982a31242023468784492739342611984050db61ccc8a4465b8466101436d86670cb643ec19983472dcd196e32d8b750e660e54b2d8ab70466101436d83330676013ca6088ad0276454406c940515c9327e119840516ea1b6c39986650cd6438c64f965b13361d54490966106660cec1ca80fd18e5327e33590e30cca0a341198ab716ea0ec43aa8699193e32e41cd8921193531ce3aa875703065a32119c233156d0ebe368871302124cba119c2331a260ebc4cd8c731a26266c11983af0a4a0c0c5ba87330da21d543ab96d9068e4cbc860840298e71b4400e81af0a4a5b645ba87550d760b2c38587570db21cc4399872b0cce19a45eb932f199234240c185912d824b2ca6e88ad1c8a13b40ed862d2d991496333866b057a0a8a0d7c1af00a6149249cd3a118e5149636d8411236e06ba119c6db0466196c19a4233875e4a3c3998b750a4a24e454082332e1248cc20c86db1a2a5baa947c525075e0fd454041af8e6606ba49cd65b127108ce5ba873304660e52607c9210ea9229e61381ff17a9196e490970e84671b6c68a87310e66199c335866921f60e3c19a83330832036411c8233251d14966898b412e1e303c1d78699246624841b493b70d321cf43af835307ce2dd432d86650cce1d5c572841107f22cfc59d8a4b07621d34373926d1802229c64d88bf10b60e843d888dd18561dd40be815d0a4a5b4e2c68b24a98300fc3358669014e046c01952338db60ccc4908d4a99b3063c2f785cd2465303e1e083690db6345468983af16ea1b4433384032e16530459f899719b20c64b6981d5273e303c490841904720cd266cc6db0cca199c335866921f64edc145833506663364046929908320e8423682392e215c2e34c96b18da21c3aa60c6db1a2a2dd43688cfd1a1e10649db892106320cd401e82392da5462e168918aa7c7430c45f4d13875e0ffc68950c183060e52689c3af07f6438c5ba866515022b9459d8a4b21825662490c6670cd61e0616082a2875f5c343c083af1a250ec654096b116750ebe5ba8cf912421ccc1d88c33075e596c1c9923f023207a4111823922a231e45f3809102e2494e07396df018d0ebe1d78a80903305b492943b196ea33e4333866b074232fca6082a2875f2dd467c89210cce19ac1d783b127c632fc1518331064e43ec0448be719be328c604970b1866206462c938d176a5c56176971381264d3a40cc09903fe2062b85c1192e154f8e5ba8cf907620da4332866b074230ccb89970b011205dc14593e2ae270da45ba8cf90cca19ac08c93e3276e0a2c69b808d0d163474b628758ae17055c0f4822f044608e462c8c7917ce039ca0596df8f821fcc128492180a2014cb85478196ea199436896df2e26008403a8c8f127a30240a2878113ce0fbc1f5892112ad5c4eb6f94df21c6265c5408a4b07d25b4457254dfa9be2d02b6fcb750e661994335839107265c3cb3090e316825b7c9345711985a31343458c38ae1f2dd43aa53a1a74231aab86c667167d5c2e61983a1197d5c265ba90c0ae0f022c04683beae031ccc36883ff2e025672b81d7031ab9326664c8c84ae0b199433493a4ae0735ec3458ccaae0307341cb4c9998d61a2c64c56ff846e0ceab7ec48309123542b7dc6670cd64deab7cc6670cd211bc308846cadef11b46a656f59a9a19cc65556f197722efc2958ba0835f06bca7a4b7596ea1b4438782c91982565cb7a899b2de15bd65ba8752ade32dd4368870f0e1a4744085801d23594ed69da8bfeaddb1dec0e98778a7834f0464c41af835a06bab75c13b01b245420d7c1af22a1248636d87330da20f8c0de8920ac6f1cfcb1b56b5ad6a33a2b68c6db0e665b42b6cc6db0da20d2cb6c833496eb1d44333866b059a0a8c36d8b7506660cec07e96eb21fa1c2c9d356eb8db60cec19987310e664cb4b27870b274e4f9c10d954f0af65bb25bac7510cce19ac16682a30e621b6c39986bb2dd61c2c19a80ff2dde5bc4ae2823f047208cc6758b74ade31aec3a896eb059a1b6c333866b05461c2c19a80ff2de64ef420c8d150da25bc41ea877b003a5372b79c17b28c247d2b78c6bb059a1b6cb75870b1a2a199c33582a3066a03fc88d87512dde1cc4399935702565bc406e899722a15bc639887330c5a2dd6aa78b75192a360632a8d80addf089c87e56eb8ea20b3436893a72d92061408396eb077d5bb65ba8d770ca23602b6dd6db18dd5baeacb899b265d5ba6667865518d556669369599266d5b9e332866b2d515b966568bab097632a2b71cbb9097a353ab70cc6f05d631e2b6fc99b007e) (ReplayFast.packedGroup 6 0x2ee450aca151a320bc49464a1597720a543ff96fb198a25148ee81b903a6316c6aa96e3291511560e780f908aa34624a2cd4f0cca19ac07b80eb01e203d46718beb177232040e78b8701f23464654845585ca4a3214ad6fb198a4cbc61b8163128a00dc02587db08a61ea4071812d052a2ee450a84551a9d285639986650cd603dc07a8ce319020b245c381cf030a441222ac29517721f6c9978453186e3314404885f08aa1264246849b1aa235346ad855d262e1a2c00a845c88ab00f4662932f186e058c4a2803700961f6c22987a9021e04b439887330e56199c22a8d51277a3fb46a692ed28460e9469d91c119c603cc0748c8117d6013c04f81b727e91156662932f186e058c4a2803700961f6c22987a911661ccc39586670ea2356c22a85531fda353434586a288ab06240878163118205440f483a51a7647049d78ce288a730dc333866908ea0cfc1da87511ab611f46a6846d08de137c27085531ab22fac10688c0876b11d4399872b0cce114c6a84295998a4cbc61b8163128a012c01b87330e56199c1da8295011606240c28d51190203b43d4833f08a711ec9de9232876b1f0c07187a9067e03fc0848beb190207ccb08433fa742353a14accc5265e30dc0b18945021e012c01b86db052a338c19983b517d603bc3d484750fb61ccc3958667067e053c2a992371fda35646a6823f08f211542298d4f09c6285219fc0ef10364b2c6ac820303ee316c64081b91a320bbc19f43b581de1f0cb08820d2596356214ad32f186e1f0c14a8beb01ca44acb084295979233149978c3702c6251402588090fb600dc1d2829527f6096c100820f1952316c6ac804117ae20341da87a8a65f4e0c69d93d719c64cbc5dc939f2d794cbe3e193831a764f5c67193df08ea02049ee82c902f60efc0288cc50096202401b86650cd62e1c654825b054e0a5cb468d5b0d163534247848d1aa2353c0b7932f0f514e7e3e193831a764f5c67193df08ea05ec662804b006e0394b0881e902ba163c6a8816f273d4f7e9ee82c902f60144b79808f03d2088c11c803d19022fac5dc96c12c214f763338669010e03f4085810317d6353c5dc92b50996133cb7b53d782f64e0c69d86db067a0cd411c93d7198a0aa440d8340a7af038c9d7c0f304ae32029d0c48527c21d446a85383a7061b6c2028332a73b088412b5383880a4e0c8ce8232a7071e1c6ac82c902f6331402588b3006e0efc9c18d4f265e4e746a8816f090a4e7e4a287a8a73b4ea43a88d4d1ab64f8434582ad0d454e0e0bd82c90e164744085875328c259da997c7330cca19ac07a80f119022ee45c390fe928b0aa41568ce31ab61c2c4a252cb83d24b2c12b8beb03e63202965c1e904ae320407981eb0f52316c4068d4f27064f5a91bc5530cce19a42ad85611aa2589c6a651c1ad7a44ae0f481f325423202789c2c90cce19ac1514c7380960ab43d449459a9e1d444a24bd78cd61994162828917ae356c38593af1a9e519c9eb4bd7adfa4f7423e810b296e3532419c10710660e841cd8c372d4e34ea419c3ad10661d524a3c1870eb120ce1658833011601f403a8bd690671b64419870b009e01546a78beb09da251c6a649458ca23542419c1070da25bb499743b581e2353a001c2ab00961994335912b007e470491b8c73273e3204083817f25964e744a283b5186e20cc41c87d90ff60a54001825b0f5e32a41618b87177203945f5804f298246d40478c5b1aa212347898d4ca73f44ac91b8c7323820aac02586650cd60edc41988390ff60a54001825b0f5e32a40768b8717714e76895817700a248dc639803f0556041c9658945076a43c44198d5b0ff60a5414d825b0d1632a46a682c32d3531ce01f83ad02e2059c6408c37020e014463951ed809632a49ef825b23d948de8e0912b007e0aac02586d90db6199433583a1073630dc69d8051023248fc8a8939d03d208e411780b119022fac62d8b8702e25b04a0593df246d25166a783ad0e661994335894506d24e7c07a80f119022ee45c381cf072147061d68755075a44ac9d08c37074201ac03386d90eae1c2c0c18d4f128a11e41b48d4d273e593c9d491c0a74311d401f805102ee5aec6ad90f129be1d5a895c3ad280a4e841d08c37225611d4b5d8d5b0eae1c2ca6fd6c51a9e4f5e23c8d4ca2570eb4a0293a1073634eca6f8c812d82304c654837102da4f5c155804b22555b0607396bd86562faab5dc4752dfa11f4b2dd6c51a99537e1d694052742304c654837102da0aac9ce810d29595016399830307264aa29d0cc1302da0aac654825b06e20a543fd88330769251615592a91952096c14a87fb10664e8464092cb128a304c0b683b4928b4aa465493a119024b2c155825b052a1fec4198945247e50124a2d2a927423204a6f811904422512a6fd2a919524e8464092cb0556096c14a87fb1066501661b816707654e860b88ca904b60aac14a87fb10660eda83ec10f20f94b2e1b492a919520dc496549459a9e07240e68b751772355425e8944a73f353c155804b076a20cc41c87fb052a000c12d87af19524f8423c80410586441c6a6539d87420e6c61b8d3b02f2088c0ab52cb86da304c0e58d18a51f073c68c51b7a36e0e8415583b6a36f0e84155804b0e661cac333883310721f643fd91b70536000c0098151029a154c0fb81f303d6))))) (q (q (q (ReplayFast.packedGroup 6 0x20cc19f428b8006353c401828b068703dc075894519c62fac19fc32919890a2e0018d4f026a02f467f816d006e1ebc0268d4d0516123c2488758851700dc0018d4f026a02f467f816d0f5e011c5f5804d1a9a199c334846d2d8a13a46a886391ab104d623a848508f2596c6a840038006316c08880bd19fe0a2c1b4813502da52b2145c00318b6044405e8cff02da0a2c09787d5107604d405e8cff02da0ee214ac09501de02da145c00318b602f467f813502da04b401b87310e661cac33286670cd619a41b8836f19523464020940505164edc647828d224e0c3c671808d1ab60b946628bb901de012c9f587b90f5a4bc4b5d8d4d27863912001c0bd19fe000c640829506de06e468c42958006320405e812d0e621ccc3358669052a2ee41a18ca9072a0cfc68c93c705e2245448881bb271235542a78a2f145a173c51543438006320414a80bd025a1b6c33286d10cd650141a1828d03720c6a1a1c0bd0e6604b41c9833f800620d214ac003036e3202001c0bd19fe05b4096800301e603b40738ce317722faca02803d0386013c40694091812356461b923703ee4ada001c0bd19fe04d40b686650cd6000c1b4837106de32a468c8041191e0a34893830f05ca33145dc8295016e02448a88121236e30da14ac7bd10420cfa09ac2b9056a114a001c0bd19fe05b41a18251026a34ec1da87b91092207414a83b3064e000c66243b3817a04b43998395195233fc0b6873119c60ecc22a8bb9038a070c6aa854f1a320bac1f885d71459115601b82ed016e4b64489800f25b61ea21d9c6db0da20c640e18316852b02f409686650cd650146718295017a04b4a028cff02da00dc39986650cd60e4c22a83b3263620e4003800d021e1ebc0e18c372d762ee46ad80b705ca598222ac0410db6199c87d8cc5074230dc028940906690ed605e881919fd0d0e05e8cff02da04b43fb87f922ee207c10d8ca9280a338c15a833f06d20ee219fc0bd19fe04b4a028ce3056a1994335829586860a3210dc7f722ee05b415894a8826b07f40fc8d59101a2faa05ec21b19c60ed464080f302d604d419f84f5052a477401b86db0cca1b4468485c7038a071c5e48bb90636115452280bd016e4b643a084a70dd24d12684c64f1aa92f2667182b701e62f2436d86650da2199c0e281c717720c6c22a8d09148d2f5e2658458942b0c6420143b58436338c09a833f052a477409686d90e621b440dc81b7037634645dc8d550a9e1dfc17780ef016e024c5f5880d0b7a2d1a10dc135052a1f3c332866b04362ee401e80a1170e070c6548d1906e606dc640816b025e0434087915100a230da10dc135052a477450a821b17d6024c05b82e52dce32a41788d19106a285414a91dd04362fac04980b705ca0cfcb738ca90e16356c15983b517921f3c01b86db02d604bc0878c372d761eb43e296111e262f5c19d421b876a04d414a87cf009e029c10d8c8102d604bc086810f22a230dc8e0c07d045a055a50ac13501da03946408beb0437061410d8886906b06e464043b586d2285419f4135a38220d4640829523ba316c1da8bb923ee338c0c28111067e1f3c36c812f026a05bc0b185231aa230dca21849928ae5b1427980df110d470614a91dd18b60ed45dc91f72382338a8fbc0ef08aa4faa8e0c83519020da40c291ee906b316c1da8bb902220cfc14a87cf23ba05ac9f6812f08aa0da48e043b598b604445e4833f052a1f3c8fb8c8102d604bc1b4939319520ed441a82af0566114e671870b1ab50ed619f86670cd211d403383b50ea2356cb5d847d186e114c6a687df08da1f1c26584e1286a2faa1dac105007a3544b7e83b508f6356c0bd8d4d059a441a5e4c04b179147de8fb8ce3254a4a3c08882950f9e04bc1b48373272632a2952c185067e041401e82950ffe05bc0b18d51186e126488691bd198a0b1465481cf1a320bac94651f7867e00f408882950f9e0b248fb812f02de058c6a88c37093246f28fbc66b0cca2e1c6548373251d20d619f8c5b02220a543e78c8102d604bc1b488352383338c50ac2c90e16330241acc8102d6316c01b80f30f5a1f1450a883517d52f26b7d8cc4942b00dc640816b01e6316c01e833f025a1cc4399866b0cd2013c04f803302564ecc6ac81f122f50cfe19f96c888ab199433582e505da4a94654433f852a1ffcb7d8cc5128a477422a8beb17922ee4049833f190202dc17296e7142a32a219fc45517d62f245dc8093052a1ffcb7d8cc5128a012c19f8d4f23ba00dc0b592c7195252fc15387ad0f8a47040fc8bd71a75470627b80c897af07a48e081ed186e47dc62d4bc988aa2fac14a87ff2df633144a2804b067e00dc332866b170e32a41538bc90386316c04c81cf190205ac0f694c2979319ac3328b8719520b24b7d8cc5052a1ffc3e7812d0e6634641cb8373251a0b94a9180a118b604440978163116a30da22ac2950ffe5bec66289450f9e013c5e48ca908aa32040b58bd7007a027c8a8810d24663464965c373025d48ce18480f897af00dcb7d8cc5052a1ffc4a28bc919520a9c19f804b08aa32040b587ad0fee2f5c5dc51edadc644ae0e38d5497af32a4153832b1a7647b48ce8233081a448a5e4c04f05920a548ee86650cd601049c98289170e0da41728bb925b24fac0b18c5b281230da22ac2950ffe5bec6628ca908aa) (ReplayFast.packedGroup 6 0xa5c0478d4b091a1a2c69e440f9096203c66d840f194a52ec6614cdb997e52ec651440f8786103a607c65b0652018c0328cb319a2318412d81eb065635141d28aeda3d605321d9c14700c6019c00184cb09c613841d98d65029e107451bc7df10c6116232dc0f301ea1cc43998c0f19c6339c027809f007a45446a681470cb633b40e281d70255196e0798c0f01ea339c32d84e30c6e33c232dc0f301ea339c0018a370a4e33a42968c070306338c607804f01c63534576803d013e454408686db255a18dc678823f19c20cccb4696fb19ea196c66d4a3799c6303c02785c7007a027c8a88003085a1cc451b813d0a9d28de0798ce3181e03d46738d4d146e2bb60f481f7255a138c6784a379a9a051c027803d013e454439886db0e6627f431b8cf1101a08fc62a812b07ca338419986db0cca1b440ea813b19be449c1e18c9d062e29bc5768273146d353661793b30c8633c2632cc6517f620346c54d3b81da511c93e948a9a330cac69f4cc5adf63312684c111261533fe16688bc867f014419f4ce381e603b45d74c4382e605946214cc5809a012c66348a7914e3592654c0f52805320663e8c67065231ac12d810d17fe1cc43998c2702560e940e1930f18f21f349654c5b9922191c6464945859a446a1c7c38f276d23c606d91508007000c4a2800311e21d4a61bc2ed269d304e8d6875497d70aa4aeb4bc982c64ada5dcc10f07424c6a5bac9e104ad28be5dd84d3178d28b62c6854a93c3066c8a449458cca19a424a8448843305e4090821902ad244e0b195fc9223042410281ff176e5a9c5d148f18cca19a499d48a79afa1574622483587da1dd2419c77318f1196e1ce93f88767361c6b2856118890d0e0bc927884eb01440908452819748fc2bf4013a57a02da001c003182609d46a88013039a195464040138006304c065811902ee004c13a8819007e1cc46aa85492d5e0eca065cc3704ea35440658d550006304c00988190cb61cc42a484550685206639887bd80a201542bf42758f7a320400982750ae230dc0658d088f7b004c13a8571186e032c6aa800318261b6439881b50b86163422ac6d10f790ece36881452b3a2d1a009c3b30006304c0c180128767000c60983b329da30dc0658d551aa2115486781b50687192464040138006304c1d994ed186e032c01f88192d5e433c03c81bf037a06d42cb8d19177232040a1801306864f1c478481984ea4ea46a688a7198a000c60983b329da30dc0658d550db21b6c36886670c4e20cc40c804f09da1de441a868b1ab621263858d14906b273c2e689e090671b443bc8b469033000c609813d0006304c1d994ed186e032c6aa82750c9e3204a4b8b7488ab000c60983b329da30dc0658d550e621b442a4845519021ef60e5877f168d11560018c13076653b461b80cb08aa3542065c00318260704065465b8006304c01f866b0cd25abc9c480cb839a316c640834301950ece0018c1307660ed60bb9464876730dc1da83b318b511563248d54876b09d40018c13007e046c0ce82370cb645421d9c3b304ea000c609803f0db61ccc368818d076a07340e481cb045208ac6aa8d1907c61dfc69d8b47078604f44a98d7487e3013c92543b5990207a468480cb82ca000c60981d903ae34645dc80ed00264fb48ee80ca876707a40018c130b32068462d90cf022a07640e681d71a3232045dc80ed00264aba1a1c003182607ac0f98c5b026a2faa19fc11922a10c3e11d857e85171b443bc42759ab209d46aa800318261b44187828b0efd0c3e36c8275067e2ee46ac8d55061e316c2cd87310b7a000c60986650cd62d1c0a18343051a32a431b8c81039634641788a4f14bd0d0e13a80031826050c6aa833f1ab24f1c145c1cb05150cfe6ac82751aaa000c60981c905150c3e0018c1304ea35546ac81b5051718dc64042759ab2000c60981cd0c86320209ac04f298102f633386692cd1004e17282f105de32a4b738ce28007000c05e8cff025a0ad41588ce3280a32a2001c0031a9e02f467f816d002630dc087827517720a2c09787d3026a200c1a1428b817a33fc332866b06d20dc41b78ca91a320c3c1464275802630dc08780490006353c05e8cff02da04b401b86650cd603c409a812f06d20dc46549405276e0a3467193e1076904d608780491a9e02f467f816d006e199c33487cd0fa61f643d7847527c211e46a6846f0aa605441d089211989004e0018d4f017a33fc0b6803700a204d414587d3067e0ecc5f580470f5247743ff83f119520dc4a0f812f18b60434009827508a62ee4a5f82f12dc644ac68c44538cd619a401e965c87e3000c6a7833f006e04d405e8cff02da0ecc5f580470f52477414587d300a204b4399866b0cd201041f88369072604bc08681110066316c0508bb923da52fa1f8c0bd025a5014671804719fe05b401b86650cd60a341dac2e521dd0ece0018d4f067e0a2c3e9813500a202f467f816d006e199433583b319c60ed465480412812316c088812f06d20dbc89393b7051a34646628d5b05ca0c3c6398bb923ba0a521dac28b0fa60ecc67180031a9e0cfc09a8051017a33fc0b6803706e2507c0978c5b000e004ca0487a9007a1ffc5dc82ed04e90ece02880bd19fe05b4096940519520dc4a0f812f18b604348e09408867f02f467f80f701d603d46718beb1902)) (q (ReplayFast.packedGroup 6 0x20345d08bc703ee1584a5088c0827303b404f865b27b61c2c5e580e7173e0ca45d6819317761a2c0c8804f281204e20c8c0030cca199c020819113a504e604f80ed0cb6039c5cf8329175a4f6c3858bcb03262eec34586db0e66199c5d28139176a0f8c57083c306562eda0c8c673175504e604f80ed0cb6039c5cf8329175a4f6c3858bcb03262eec34580030cca199c1818bab0ce62cda04fc65b01ea018c07180030db61ccc332866b007a2e1c0c88ca9246632b4027809f0652348c8a88ccb021a09d43398d7b04b610ec62f83e302720cfc1958441072e305c69f87d506e60f0c0f7883b13d64fdc11d8d030ea24f4221dc66b0cca2e1c656938d182e10ec946413981ea064432d80030cd619945c38cad04ea19cc6bd82cb1952013c01e809f22a2038c3988733025604e40eb808f093a4eb212dc0f5032219ac32d8665170e32b465483291996096c027803d013e4544086923300c61ff440187d3088230f42298d188883348c01e884a84eb03d4335865b0cca2e1c0c88cad19520ca4665825b009e00f404f9151021a48cc691806304ea34fc22087fd10061f4c2298c3d10970cfc9658c1688a701941d2930e8883096c03280e304ee10ee17280c284eb196c0c8832b195106460c8865b04971c2c3a9419181ce064413a8bed0006196c3858bfb0cd619945c38bd90ce600f407186670932092c5e7852517b61a2c4ea91ad17c20e84565424b8932092c00180e7032209d45f6841d0cb61c2c5fd866b0cca2e1c5ec8673007a019c071866700a205f404782bd17b61a2c5b3840f10b210fc29194430f1e21945fb82330c121172207c06700ca214c350424b8006039c0c8827517da107432d870b17f619ac3328b8717b219cc01e806701c61b6426584f3049601442078499288605f4291808f087e0af44288bdb10ba50ca207c03d032219ac32d8665170e039c5ec8275049601442658bed00061c2c5fd867300ce038c21687310e662fc427e840f17b60af4b7d808f17c205dc9808bcc881f000c20e86732866217c3ff8807282e10fc1b485230a56447c5e6424b8996039c5f680030cb61c2c5fd867304961cc43328667179e103c03c849917e215fc2ae8b830d16093c5ed8a1b064e2784120440f81ce2f3c001865b0e162fec33986650cce103c5f893bd0aba2e0c345852517b5103e0738bcf000619cc32d806501c61994333852517b650cc345886513aa203c8d692bf17c10ece0318067081d09d6001865b0e16039c0c88bfb0cd619945c38bd90ce6038c02a80bd091a287c26f827501ce06442468a1f09be2fdcb62863d17e109d65fb803d04961cc43328bcf0afa07dc8d68be10a4a2f6c1d089f10486066c22941918322064e2708a1e83231b4432d8191038607143bf8003085a013c9c687310a9e1b6440685bd04ea063401e809f22a20434194870b0cd619945c380e700c6199c2c18193099610ec1d9844117fa30846018c05182a19cc345856117050ece6228d8703ee0eca220c06300ce000c332852d02621f343e9885d10ae212c5b98b770ba61102425c003085a5bd4a1996c28877313465c8c65184634dc6b681f70ac20a6e1b992b68327196c027803d013e45440cd91308323013c01e809f22a2196c194870b0cd619945c380570e66064c14d9131065622b421d8a1f03224ecc42592f5196e43046524191821a000c36c87310e66199c612812b185630b461c971103ae096c20e931715c2170c0c88808943f199c33494d69097000c21d8673013e0a6c32d9131009e00f48a883290e621ccc3328667067e4ecc0aa954f25ea02f4119884b184230145128c149097027c89892f504661ccc398954f000619cc0f4804f007a454408683290cca199c4258373143e34cc65f8d1d144b2d743458b8e943f027c07183090185212e03180650cca04bc3e687d30fca200ca0b827918a6335c0078b5d032910ee32d809f05360cac89881930e1631346a593b325ea43046c5429b8326013c01e809f22a2043432d870b0cd619945c384cb09c6138421d829b06561e4c8608d4a853719ac32d8665170e1c2c04f804f007a454408681930996138c270843b109607c414d484b8652000c6298c5118ba50cc12d8865101e4c5a14dc66b0cb619945c3870b013e013c01e9151021a064c26584e309c210ec39987312a9e0ca40328003085a1b6c333832b0f260f9406f823310965b0c33996f528663294345886515c2203c204829a909719942f68a1e8323000c01d86650cce096c339879903222e3a21dc7330e62553c32d832900ae000c01d86db0cca199c66b8cb718c631246b48d8b04b610ec20e86730d1650cc5128b8f10be08e43cc83e503222bda21dc1ef0656351a0c9c19303d207ac0fb92ad09c6318a207ca37029d065e20e8458832719ac32d8665170e027c027803d22a204343988733028e04ac0eb8c0f0652019419581970fc2064c4078c5318a2212ca5d4197821a196c194804f00c6038c9df814d0aa602f40cb83a5074234f467e9423059206048da8d42832f04346618cc7073a508c65d8ccf059252e20c9c65b0656027c0ea804f007a454408683290cd619945c3806700ca000c3f087db101e1f9c403840f1096330c65f83c3032e064c2e585c9002210ea425c66b0cca2e1c01e806501c60e941d08ca519fa096c164870b0302) (q (ReplayFast.packedGroup 6 0x4ac0db832b190102d604f80b518de32345ff80e901ee043c5ea8c8903263214067c55d019d02d600e86d90e621ccc0e881b72d66170c0958135016a04e45f8855d04e904e62a980eb01d2339c67480bd0aba339205ac13904ea03ac0748ce7032202d213acbdf17da09d49f441398e6211442bf80b501d22f3408780cf17e104d601e866b0cd20fc2067c067000614ac2c540b58e62000c216854d2d6a33b45b885cd16d9007604f8063000610b439886db0da2033c077801d0272064405e830319ca31bc6178ce90aba588c09a81cd03a6301cb5a831b021e4bcc05a8a52826b000c09a8cec860704e400e824a83231cc40c8857e8273007406780ef01ca03c404f80e319122fbc67387570652332c6b78c3d0e620614b7782571a7e08a41d28d770afa156c557401d819e03c404f80e30db20074644818702720c0c9d4916904ad0c0e09c80cf01ca03c400e8bef013e32240c380ef19ce1b642758229110d04e600e80cf01e203bc67380e517de0ca4665804f013e32240c38c3d01c61cc439986670272020424e848f1af65c0c18196ef04ae2dd469f82292a9e0e946bb85830f1e47645634303819e03c40778ce701ca2fbc1948ccb187a000c21686650cce340c1d08acb157219cc21c96e5157a4aa40a1940482730ca4665804f030e30f400186650cce19a42368139235a023c68182c305960e846568d7b2e0619cc56541399aba30f439886db003203849f392f51aee160c11985610bee26ba00ec13928ae000c00e80cf01de03945ef819319ca10746178139030e126403387310996138c2c18cf10b2e15842918459285a217c25f87cf19da4b7c2a18c06803b04e424c80cf01ca038c385801d00aa02f40c98bcf0eaa154c0c3806301c60b2488d8257179a07a45e892b6803b0c0c19f85250e16126400e8bfb17da1a2c5ed430386060cfe385875486071c2c24c81870cce00745fd898b0006199433391ad2376274c3398bd8803b061c16486d1009e46b48dd83bf2e02007209cc499019e03bc072809f01c6000c21686650cce2f54637804f03261c2c1948c990eaa46b402093c113a504d625f85271689033e09a8bbb013e2e9c09c80cf275208a45cf80eb177a09d605e8191891a4ef2067c13903d204d45dd8ba3013e2e9c39886670cd209d42a9857d0322123c5d0846d1182132c3ef87c7067e2e7c181821d174a0264067430386062f1a19fcbc7013e2e9c1138303a2262eda13acbc70e661cac33380bd1fda2ef42478639177d064604f8ba70e621ccc0c881b52a9e073422a8bc28323199c09a8bbb0cd21cc42be848f08da027c5d3813900aa00fc36d81b5027a23c209cc135177601545d1809f174e018c001842d0db21cc43338669027200fc0e681b51786170c5d284550a9204f49d4848f22a22f1c23780910b36080c9594139826a2eec333866902722f1c0c880bd04ea11ca0c8c731000610b409a8bbb02722f1c9d4854d2de22e840c88ba284eb13a45de80eb173d06462a9810f013e2e9c03187330da24b7c3e687d9029e06445d281bb03722f0c3bf8b47034a06a486d952e832308040ff8bb7173e064c5de80f706562eba09cc13517762e8c04f8ba700ce038c39885e7027251f42be41399742043c001842d0e661cac3338fed091e5bc45df855b0b1504d65d180030e62114420e81351742043c09c85e70ac2160c0c8827506062e7c10684d307650c0e2b08003083a027c5d3806300ce038c8e184cb076611641078867176e1f8c1988151175a0e8487e8bb084eb06442b085e7000610743988733174a553c10183b30bd628620c8c5610bce000c20e8451013e2e9c0f483b3145e2e7c11387930bee08ca09cc135013e2e9c5e38139173e08a40c88bbd01ee2ebc1948bad04ea2e845d18003085a1cc43998185030e50145d896f10a9a2eac1ca837114cd09d604f8ba701c6095a0c8cbc7013e2e9c09c8b9f026a019c2718ba31742043c001842d28ae5bc45df855d0b1504e609a8ba1000610745d1809f174e019c071842d0e6203ac0748bbd175e1c2c5e5813904ea06442a78bc3067e19cc5d596e70606438c12b8b470342079219fc0030a5a10fc42687d725bd09d6385825b830a251a0c8c09f174e03ac5de80e9175e2e8403181bb03a62e945da8911256e0da41b992a9175504e60758bbd01d22ebc3858bcb013e2e9c5d0810f000610740318067085a1cc42a9855d0abe2efc0c384990b2e148c2a785c703762e94488809925be4bcc3e687d30fca215c0ca843f0cde33ba09acba300ce01940718003026a15842ae8bc7177e04e45cf80eb01d22ef45d784990e1614945e58bad0d1614042659433226a1a8a09cc09f174e05fc0719494826b04d45de809f174e07343258bc2826b027c5d38003083a2e8c0318067026a2e7c0748baf0e162f2c0da8ba5022a24440a787df10c611743458525175904d604f8ba7000610742288ba301c61cc43998135174a045409c83b3099606445e385832a9e0734001842d0e622f0ca2b859b177e15242938b6c8323013c01f87310452073428096af093215fc313413982fe51d204fc06701c6000c07680e70cb6027c9ed8b9f0e160ca45e58bad03262eec20e868b02722e8c0c88ba5022a07ac12d845d26064efa12dc193177615842ae8bc7177e138c92741918006064c5dd841d026a) (ReplayFast.packedGroup 6 0x1826304860f14310bce1f482d106aa09cc3a086eb11be237446c859d102e209c86190d505e65934b5b837b079a120c15a816d1a1125ce0bd95e292c705a40a7495b85be0374058494f8032023c8d682cb0ea9253600c810b21e2304a342d23526f21a124a3c6f30d621a0a49fc01900a2253249cc0eb099e0332498c39d27f5249e84b8ded0976423a48ec73b0ba2477ca8049179bde12ec8484913a66e09cc9f149118e82498a47ad26f0a6123c6af991372abd1a1e37a870e8abf173c9a543f78dd6157a1d9c4a9227e557a03fc4bd207d00f61a9803c80f7174439d86ed23be22aa021c4390bb623c2020c6ab1981006603f83b312b6010400c893e808301fc1f39128803301044a782d100f601fc34389830e7e197400c87610e924c4c5ee88430a0a141ca8f897312f656944b1404180f601fc34389830872010402183f7124e09cc1fd8ff691e348f451890d481031cfc9d5407b80f6570c03fcc6d003101f639c924280f701f403d807f010225aa456c04912252236355875287670ecc48b452f8e922f7201fc1110b1500662978019132d00f632e91ae80370bbc7f84019a9c223d401f8043111a07a403e807b007a006c00c825703be45640d985110a9d22360f4803f007a006c00c85df111a22b41f381dd22b206ca456c5c70bbe22b48ac897b11e2063c4a748f18bde256c37684a5233a253c20290f8915b178c4c7488d80fa01eca3a4727a30e1b343934857840e07fc77c484b9c9e080c706483b897652fa419c7350a991ff67ab92851dd914be03e807b00fe02044cb852f12d51f7e2fa93588a5f14bc8ac894e8fab071c86c452f878201f4a7087d5010255bc2cb852e8fab538403e807b003600648ac878f233a06cc2f3840504ae311caa483e70b8e23d44bd893f129e141c1ab818f0b4b4e2c2d246fd9fa254d474e452f80fa006c0ad894f127e25cc29788f48cdf33cc7f343f787ee31d2297c14b007e010c2fa858718823a2479a852f2c79196e2e488d48afb1bbc8c540138126039400996108abf19743d388131a5514960d0910a88ab1cfc8d0445388da160a220d26d07d2568221dc5db11190fc621c90d48767100416986fd27dd0c0e029804f0dc20cea14dd3650289064e0258f09053643ec78080471c460ca478881930daa001402b805b18963124a5380f91b560bb49a6429b80963c240238e2306523c440c986d51e7a312c62486911e9a529c37990ed01f23c046d582ed123a19cc79c8275891657620d6c341103a21843514193808e388c0258f091e7a312c624832d06525094371941b0e1d04e60d6836529e904d6960941e819f0814a0540b58dd24da200ec09f000610b439887330cca19ac00e80b5184e07440e481b7039e31145fe854f025630cc2968135179e03a40678c2f189a2e1c61590ff0ce64f92067c0b501d603a461e870b185d02f667680e917e502d600e809f00061b6c39986d1016a07240de81d703aa313c648877f18f20f8c06780bd191203ac25c8bd510662ba41e1832b18f902f604f801d016a07243358665019e2e1c0de8c4f03aa31e436881d70efe3244001842d0e164f0409c8bd50762026405e8773189e0ec43328667144e2e5c1208327193102f604f8063017a287c26f85532592325209cc66b0cca2e1c001842d03921c2c9e08733037a1b6c0ea83e318f21b440eb877f0cce0ca409a8193193204ec5708a9b07d62e5a067c01d016a06f404f81c903aa1cc436c81d70b8631bc0748bd5026a04f409d80cf27aa4edc3aa40cf8da21dfc64886db062e319cb708a54816b007401e809f00c6019c001842d0e6202d40db81c3038a2ffc648854f021e14b409887cd10ba033c63780e901ee2f54644804f032620344f08c85192a4ab420e856117ad033e04f8c7917fe0074001842d0e6619943358b870272319c1cb827517a902d605a801d013e018c001842d0e621ccc332866b025604d40678bff17aa313c08780eb01d20ec46448c6f09322e1c385852518ce4f04635829b03b631e41b9812f2582505a14dc0e3003a00f4292809f17fe000c21687310cca32442a7852d137e4b348d68938819f1cc4399812b016a00740318003085a1b64332866b030e07440e796b30a9e170c06780eb01d20fc424c85970aa60c0c5c383b3183a31846978cb303fe0a6a1d9c003085a1cc42a78b468607000c62a8ced180e04540ff852d259d033e39886d903a2170c001842d0a9e5acc09a8b4717e502d600e803d000610b436c87310db61ccc332866b0cd2153405a8b8702720c0c09583b303a2073cb5990ff0b860f8c0678bf1179a2fcc5f38bd90a560dcc4988a6f15162a3c01983ed0ba602fc52640cf8e66007405a813906060ecc0e7873103a219ac3328b8721fe5acc001842d0a9a03ac1f8870b019e361460d8cb11a5235f4339837327750fc639886d90b862d1c6b940cf8cd600743328b870e62000c216854d032202f438580cf183a300c9e68c230a4e2dba067c003085a199429580cf1ada347465596f527c9033e08780ce8767027c0318003191a2ffc5ea8c4f0a56043c07583b1026232243e68191017a1f64a118c84860719ac3328b870e62000c216854d013e1ccc0db81c3191a2ffc6338bd518f20e5c295827586e603ac5468c890e164f0209cc66b003a19945c3809f00c601943988733026a)))) (q (q (ReplayFast.packedGroup 6 0x1384a3648eb92c254fc03886ab2d0225643bb88eb0bda2ad43a495c1162e27ac4b48327132925a638a94731616137c59c827512d126564b0953f00e21aacb4089590eee23ac55a87492b822c5c4f5846708c62c2c4a384490b962ce484790030ce642824b4c5cb1a0125864ac85ed11d623bc59e4959ab021dde4b089690eee26344b089590bda23ac47785e3164126363558c6926c654fc3aa875312e312640c4894c92d344a44b0c95912c225a44b889818f2a1aac55f9693158525c64b085c70bda23ac3a385090f1a1b144b8496992c2171c2f688eb0e921e34ae086c512d214244b8c8b7112a1e8c2b1d6810d5611443a985850ac525a63ca8b2b1a3e2c5a4b0c5ed11d623bc3ca8b3c92b3148c2cc85e52252148c2f688eb11de21142cc895912c217943bb840107fe131c53e9337148d131e3558c69098e33024b0c7950a4617b447588ef15c22b8c20083ff15aa1a145cf8ade92b31664291892587f61792477c6ff242919e613a8b49285e15ea0cec5d109522474a9586c32561035627f80d4814b029406140db833a036a263c2cb057a1a521bac7632bf5032e4b0897101962654263898d11de44a437a87670076000c4ac89690a1e163467d83750e6e34e41be8829130224942ce86e90cf125a64ac8979006a00ec01b89692b2e076c0ec81d3124a365c3a186550c8645321bac3e70076000c01c80370a1e33ec39b83ad06fa0d441ba892491df131c4c685e11329131e4ac88ef098e31944c0499592c225c44ca897912b256044c684c7197626044b4858d1a7126564b0897119721e54ab789948197171c661898d0b9a175c4bc89690a2e436c2c68a2d2b96152488c80ca9987171cac0496199c225844ac85c70bb232e6ac0898c92c3260401c8959098e2634ac086f512c2497c8cd896892c325644518891235217844bc44c78dd232e4454879510da26542638cc312f255c44b04ce58d621c32671d5e725022312670c8ef18c9131e37684c6997300e401d86e71971336e358828499af0b141df46818d02485a665c60d0296457466545a98e9a16a2667c11d2a0531ee3af850723f631ea411c89d1045332e30690f2898f00d401d84a50ba6131a33cc03900761d0433c4cc7a6864352643c37b190e0bda661c0350076549265dc73b0ba2141ca9b887f10d600d401d86ed24f532e639c8678919305ec11195e2852b03bc15488c90529006600c91b4835f00640d74cb180325372655c0192da132a600c96ae994b0064b46472580321c92640c019257531f600c94b698eb0064a7b4c6d8032482a635c01926d5319600c919698bf0064b094c5d8032495262ac01926d9314e00c95108b6b00642da4c518032554a626c0192a99312e00c950a98930064a754c4780324dba620c019237930f600c92e4987300648d64c338032533a617c019271130b600c90f0985700649ad4c2580324882611c019243d306e00c9152982b00649a94c1380324942607c0191afd301e00c8d88980b00646b34c0380323912600c0191ae92ffe00c91d68f6f00643db4bfd803243125fdc01922a92fde00c915a97e300648b04bef80324542469c01911a52fb600c910c97cf00648874be18032441a019c0190065023e00c808e80ff2f8403f90490976410203fc4bf00fd2f866e98dcf097237325efc4bb1b512f6e5ed8107021203ec03980850e2a1c4c35586d717be440c1af928a97bf1c4c36b89eb06692f6e10e8bdb21fa1d525edc01917b65a341de8bdd830e1d5a5edc21d17b301d412b4bd785de0bac6c74bcf8e62573c0014bcd8e72432a5e5c0190e5e0d941b182d724a91cb6398872d2b612efe00c849923292eee04694370502113a3e8c0370fa12ede2fa963c8d7f1d7c35f455f8e7e157a302c7630c092ec61ae9258975b1ba4aa24bab8e76591a174c6c305d12e962e496489747154cb0e4ba18e7a56da5cfc5c924e12e3e39d96448b531cec2d44983a99a260a220c2d108812e1e1f496a497071cf4b5b48358dde20d25bbc0fb2ddd14ce39f85328c0318048ba4abd87d22af229bc537169104be0b1812e96eb04449fe498f81fe263a0cbc477032d256e257895a96e71864b0f4b718c2e5a225b7c0e52c21064e024819296db184cb454b678302060c3ad4b5d8e7e54ca5a2c02929fd2bde23e931095971d149a44ac78e82300255ec7412789096624d825895735c14a254a9b8032127416591d6825f043c09740a3aa4650840519372802308340b1810f0ac200449e74a8f940e27cc1f689e895172a2c50485f916312a2e2fd85f713f523360d588cc94df3e1c73c81ff1e89299e0f68e20944f143c51349bd937a17342e489c0937b26f42eb89d0945b143c5164a558daa13b2529c6d7066929364cd8a378f2a56044c94a3180aa013c0288e0d099e3bc2517cdbf1fba12ec7e84a2780aa01442c6857e944b369425e8f32943f07e40fa8e228c8b19147ef4a1b8c9e192c7ef49f191564d1c86949eb803243ec3559391232e43b24f0c5712461274e1778294937f17dc2f58a2290c70064a4247c783d6053a22cc16d0436448a008c7c710c603240088458935f107423b843e932f0b141c69365260d263e27080e0930715140c184950b2e047499e8519088d1c8e36993728dbb143c36e468d8d1a1c8c26a497b80321d4c3ab82cd2439183e06f841123f9) (ReplayFast.packedGroup 6 0x5b40b581631dd1441e23f843e9ab7013c6ad510381c63654027808e9e13394478481f903ea382a6e7c3bb0eb136ce6d980ed01ea373a6d9cdb301e23ea2878cbf709e536466c88e3d01ca36ca6cacd9521e243ce07880eb1b1943c66dd80e51c91365607680f501ce365272fc1f303ee397a740c17102ca3a02877ce3d1dce08347d74d9181da039c6c850d795c22b5c4688ada9c033a0474b81f31c01432e15a8a94a18b0154245808ea18307cc76e50a19afe43ec1cb50978776023a84ac2ed1701424607480ef1b1911ae6ab846b085310a42a7508f85de004a746c1fb03e63a32064d6df019141260b595ff2d3d40fe04c92e8a01f04840ad4ff1845e445a7f3c57902bd3f360bc80fb27392a560b6940c95272a4c54a48ad809200dc45687a10a461f642cb855311813f06460928725bd3e1e291949896cb1e545034a178bde2d924dfc9bf142d3e0e267943b0f96065a7aac64b0c7e3b2a7a8c3870e6d3cf618295229e730abc7fa47bf81261efa799c6e30b763c3a789c17d18f9117e2ae94232606117a775c50519971d1c66549958a0e2652720ce411eaa07fc7754f099dae3d5c0f98e2e9ca3394410281ef04023832728c7fd03da07ac70b48579096215c0f581f11c45004626980109097394442b884a9ca33894766820d1ec12a8e5518e591b220bc47284bdda1fa2f7412b4ef1a9025062744d58103a644a26e6c4d31b9939e62158c3c9a9f17246a74e458b96495a714c73f29f137b628491e722c9379e0c2810910c5377e16986650df61b8a6e9cbcd237d17462e895472266476a00cc04f0031373607280109b9309841434dc58e6a15226d7c6d909d936ae267949d0f96116a099c16d06e204ca6d4c1052919369633e94270e6e143c2124d9b821e51322c5c55d021e162a6c7c1870b2d362e28884ad0b7b177c2de485783da215a6c4ce291ea207cc7684bf584e634ac5fa925e9b0b14143a79240906f115c41b8885227535fe13382a29af73f2432a909a9aeb051c63881eb03e638da6b7cfcd097e36ea530d0d7262529763128c192131296652e85ed0be6296252eca610bd229726b4c241048a037c3124d679f06195c7ae4d5f9eee3de425d8dae9ab703f40474d598caa195c8054d559aaa35646ad83711d8e12f47654d5ba0ce12f48314d59a01e12f480a4d559b36377c1b88dc8908f1d144234c8b8f06132c2fb862b1915354620486c49a9f17bc0c7956924c9353602982c1011d1f7e13987de9a97098c146491386aa0fa44894cc7abe610e466343cf85a20f3a6a2c04f00aa13ca54cd41104ea1b72549c5ed0be62a4a54aca990bd22a526a1c73f0e862a7200dd37500360bac1788dd48037006c6e44d3f8cae195485c4bd785e22e063398a44954f0bb46f34aa397ae394c1768d929447037c9c34a1d954e2a94b478aa2943328642fd85f50bde2e0250cca19144617a450e4a198be617b450c4d3d8b1e34ceab98752993f1b5c64f4d25807600e401a8dc49a47348c84086431f75348e31f86571f81347637591e09a331aa4afc4d098bee1c8267ec6430c763f1a49ac9350d1e24ea5b0c5f90bea2d82679ccf3142e17c450e4cf38bf617dc2f98a109833476460c4cf18a8250ba5f4cbe90caa195c84a4ce98bee17b42fd8a1299cf3b840f98e3899c302340448596998712c4259803298470d7c1444b8b8bc25602392c4b10e492b4639b8549085a000a534c083077d295628384a50872497cb1487df115218e443684c08fbf10e48c6925e802b1a2c35188b110ba1fec22d801505311dde27f834b01ae14ee52a871286eb0dd45868ad10fbe29a43bb83750bbe178c692853b0a062adc59a8ae506ae17a48d488950f46158c36f8b3f237e1ce491d4ad186ea178c5a04ac59992056a3efc3750bc62d041ba899b14d20dd428787350bbe171c6128b35161a46a444a87a50f46238456287df1412067cb2c91f3150248f452547df966a2adc0f486290e5a1f7a562c1d30376308a538c6df16751f7e3ef86550c0129a61ba850f16591dde1ba85350a1e1ddc562874d111a2e2a4c0c2470492094c0ad477786ea14d43a9874b0e9e1aac56843758f2a177c2f185350a76143c2818cc3161626043a98b3319ce1aac8d2865d0dd22cf444b87a50dfe1ddc1ba840518220b3c92d49818bc6140c28785df0e6a330c5858981152e469453487a50eee1014204927714e1260629185e30a1e26046708ce893031d245c48747130133a62f1853b19cf1b7c59c4ce18bc6140c28785350bbe1cd46618b0b0cba1d045958b330ea64694b048699112e1e941aa859d0eee2b8c936840524ea2922661c5f30bda2dfa65dd5d30a9532e665c8b1d0ba62c0265cc5d10bb62c123e8c2eb06da28a2225c389050d109624b84250895047e11e923e801752042e1811f028900260058009000e00143e892d498eb0f8c98e873306ca31723dfd49109761efa576c11503fe065255fc1ab18e929f63328736932b23ac2f6920e8fbb23ac2f69574801f00dc0b580f30f41003615487dd0f8a031c006800f15d925a60c18545292525862b8822529d91e36115888689a304542ad87c6819b134406646c9848a4a6412143a78e92163467d850f2d260eb434c83a7028e357a362c74911d61e942f687610b92141c2d186c50d921e34b0a88e491d71e544754959891a)) (q (ReplayFast.packedGroup 6 0x6741ff84012b02576c5408a4b0b8e2cd43a18b0d0d72141c3ef8b3a833b2d042c68b25033a145c30a957b0faa2c341838b1928e61a64b2591be833b16345928b4115ca16442c78b350bca0674573c5070e76175c3b283e707fa292c8ed88dd11b22244aaf8b191a3e2adcb1c8b3e833b2cd421b8b2507ce100c66786f70e1e2b9454083551682266c35e8ca519023d34682819c941b01ec586419d963206340ce4a0b80f6282c50686e7171d1ae621b86f3235a505435c4acb8dce291246dcaf115cd0bce46f82f32cc91c862838aca8e3b1c0c37882d1266e1c848c9871d11b5244e37589128fab1f5486d51ad928e1b7c8d69218a43f167486a48cb919623ba6a9cd53064935d66ba81dea43b52fc95e8b6e9c93013c72452158bbe330a907c187110d482e2c8858f129d482686c85e4a3fb145cabd51fb8c7e3f728fbc3230dc547b62c8894c942f546c50b8f4903e639f28f5c2071c85479e0288155047230028a6c155229936ae23c8daaa3c3107423b845ca29b55f4a2f4edb88321ff2719cb05161a2c0456a8e1b831e2652673c85d08b9215e42b8e3303e63b6a42bc1ed03d6386a425c8571096339c0fb914ca24f43b41fe91268b4b063c2d247d58faa17928efc7f52d3d1f1e08a87c6a3b332a45a351d78ed2295a8e0cf8503de42625e5c733179546bea8c951c932b17244ca4857831a215a5b0c5fb16c100260768008931b1bd44c640cd81d60332268c17309a127ae02989ea8f8f05943e346098c06182250dc635143543ce15392be9e2f08b4b104daf9b5e3c5a877c0f521e542a62498446986b0a9c61a444b858a112a628c02d18a1253624c894ca0ef00e4b2950578116583a346c7010d191c9e2f7872686f31cf41bc45b58ed616d2619c76d18653c2e6a38c6303de325272bce571e15285e0fb81fb1c41114e3158452937f26fc6748a16937f33a44df4f93853a0cca1c2c737070a333a35cc6b90ea9091e1208571048d3c5e36c84ee9e0f3c1c2f585f716693c1eaee8b1895db0264576439d873a0e6c783401188fa00426f9c6290c5a12b4a404db79b6e42ec6fd84bb21552e4e7c98f9105623e8a4e6c9cd0be62e4a6b7c17102ca3c5a517cd6f145d37666ec84bd097e415a6dbcdb71be612e46fb4db7897a12fc8544d6f9b6e35ba771c19f035618a2756c39d1dc536c617582ef1b613a961ec841886db3ae4756836d1d49330e661948085030a0498a500d98460a3a762d00d1d893d7e7af91af03e207dc76f4f5f9ebe3bdc1018fe49df729b494e476f98e2192c53346758ede1dcc877867491af03e446b80c297af2f5c77d4deba0ee12ec6f550ef9146430c1e445a58a0e169272fc1890b2d387672f90ee9b2338746c84e5f9cbe5454788430b861654826dbc4bd097236da860c73707b23c3a848cc3d072d19fe6e4867f0dc541864f689e91d220fbc503501d8b7253ea806d061226e4032748c9fd1402281c5c789fa9c6b12743aa46bf8e761afa5e9c7330e62300a1d8c3b117a53876079909098e331c470e81ed2181387671a81eb1c393a1e155901c823b1d5408e933c9c0b381474381ff1d21297e4d485cb13a1294652885cb14bd0d9e9c2836704d20cd2541ca8316153dc678f8e6703fe3dc28dec103129d46de2738324a2c34ab40ef4ee793fa281c03d8a009c630e2c3aa4e19856a45ea641cc831c6207b40f58e189c7b1cdc3aa837d19813846875947c9b13362471e81ed03d6384271ece3d03fe3b9a724c0fd129d35d608180a498e33bcc72481ff1eb5299e8b08d7514ce31c28dac6af011d46be7c581eb1e9146b61c19208a34b1cec8c751a19dee082c726519b8bae172459951979f8a3bcc1008f5aa32b35fc19a400d82ce0032050c0a1018539e665485bb1cf146362d885e4a31743ec6bf839498470e4c611839897df1ccc3988bee9ec70b544694efb9df63fa41018f628df3462c37c8b00a31717542ec8b22a30f01e403a8596801b0e840064e79835216e473c8736a2f307948bac18728ed459624a9506a2c335d476f515d82fa403a768c0cb22f50c2e76881f703d63daa17dc30b05f5456e1658d5a9b5f4ea46d75155857a35fa740c6d10db60c72186c51129ce575217ec2fd061a1b8a6ddce811b750c46247847085ff0bfc1885153a8c251740d940a9805202a49cd4a838b962cca189ca850b9a2a0a180c3130601443636a953ca0333fec841867320dd3e360b5917a9eef00cc5f8842a9e9b077c0f080c1080532be6578b169e975a7489294468613077c18481e09dc705c48bc4db3857e35fa67acdb319e939fe0f58f769b77443473f81671d2d36ce0798db299eb36cc07b80ef1b753276015952697af2f5c0f581f11e992f5e77181f71f192ebe0018315175e337c67a8bd719393bfe79b8f4b0ce63bfa784c39d074a40623fecf090ff94546614846c819302640644bef82562fba614c669185144ce02491329c6338c40f98ed8a29b07ec705514989de3c1627884ab08dd39460248f048ffb1ff47288e2504163b32768ced103e23c4289fc1eb03ea07dc7bd513b9e2e07c47694e8182d63a027c9c2af056a3e4a6a5cd4b051a19ac39b513785620dc454a5135856a0dbc54a4f05809a012c78251338096011c707512b80a60af404751238c82194c8264d3f8c8634fa889c03727b1443e049943ea21b) (q (ReplayFast.packedGroup 6 0x1bbc83043d786ca0f5c62e44c987e606742c689250b22163c1a4834b149a023a1f9c19d07e613243b486f52ade50a48ce85910b1e0d241a591f7011e517401284b489930fcc8ce819d0b221e3c3ae84052ade1da42c783e7223a0d441a4834b011e254c4c988f919b225fa1f9c3f308020fccac085e10b460fccac084c9033a163c37a858d07ce0ffc0ed84c70d7250bc8bf8d2511b61f7e3ef8b1c91b716142c685d10cb2290c500897d16622cbc53c85fb1197102c46546598bda196420587dd1c6519664fc91f91405174656c8add0bda34322d1c3f3099206742c8858f0b1a161437a833d164a1ae42e889f715ea2bacaae8afa8993132420083f289930fccaed819d07e613242d186592b02074c2c8858f1c921bd42c683ff038e076c26386b9285e091c8bf8d25080a28fc4b68a7516422c7caef88ca8cb3163456c45a3833a16442c785a300a219622d1c19d07e656040e985910b1e39240e383ff0b1a1ae437a84c70992171c121861f0b4513261f984010b1a2c940ce83f309921bd419e85910b1a163c2e8c3490696023c49182d1011e248c011802507ce0ffc49e94fd13562fd44ed44c98b22163c4a9865887e706742c8858f07e613242d28568899313241f98795080617443b585172afa251c2c683e718222b8c5248b3905a2197437587d51616342458b45d18b1a1e545918ae31666281c5c78e1a87e713240ce85910b1a163c2e883f32da5174659283e71412266c59a8b4115ca17bc2b4818f0ba2292a44fc3490696023a343c08f0b4b1e544c944c98b1e16440ce84c90b4a163c2c8879513261962264c6152d1615a426445a58b1a2c940ce85910b1e169232cc34b129d16964cd8b3516822b9457384030ad30d341a7808e8993145c44f8402833b13248ac819c899306743b4858d07ce1964a148569233a1e3c3ae95812ade101488e85c706a22b644fe8b1d161e063c1e4919f099115a60ce956f033a1964a1487690b2216348ce878f0eba1bd4343947323ae179c2b4911d21821a641a888db0b4a2c4c597964b16091696ac085c70f1e179c8ce840507ce1694a398a030abe27e246dc6870d7a1bd4389801928e63a242c2942f1a1a27d446d8c828cb306743b4858d07ce19645388a0b233a1e3c20285690e6e0d445918ad913fa336458e4a71aade0672505c19d0f1e15c42b485e7233a1014a3994290cb21da42c8858d07ce466c538873b162a282c37286f70eea3a4446c88912186447439383510afa290a505d19b080a51cc38787130d7a1cdc999801921820d445058a010bca299a505ccd914152c5656e89f315ae2b7c3738baa94e3466c5038b3315c616941ab8ab4913f1c948fe46598eba06760ce8b8b0cb11e16b4a8b248cb319642b596d28cb306745c58785033a145c2c6858f0faa1964423c795244629fc5858b1707f2292466386b9167119663ca876115c62c5c585870328e62ce4b2590e90d320b449c88a488bf32d645b58a650baa17e427b86f10cb2227c43595f329b6211c5cc478587e6067226bc6d50e250fce2c683e71682175c39d87d5161a2c6437684f70eea237c4358bad0f0a579a0cec19d0b1a135c1f98f4d09ae0fec2c6819d09ae0fccb4b858d033a135c1f989958bda16143ca8b0b23f251cc59c43f3964a0f9c1fd83f2908f10b436f4785885a29c226bc19d0b1a1e1426b856b107e1bd463483e70fbf27f456c8b210dfe211a26bc19d0f0a1f7c26b883f8dea31a45008add166217ec20588ef11ca20fc1ff840114f24cdc52144d7833a1e143ef85910b1a163c2f683e70b0a135c58a84010d7234340c7840b1329343656a91f915bd2c5637a89fb11f22c5226bc5ed0dea132c254955f112e226c3d2919311d6135c44994e528e61a6468644d7880a21d438186f518d227cc502865f09ae27a4ad389f88fbf5a5c3ca8b8f0fbd3b9e77389f8971f281c506c40b15c51e162c68b250b2216342c78a0d0dea1e144cd8b8e8f0b1bd46348ae5167e51cc3c28b3a941b06741f383f394122d0459a85ef141906760ce876d07e6145c30a81b11a835a2c60d873687e706746a083f31e9b0fec2b5c58d2d290fce0ce83fb033a35041f991470f2a2c5a1f9cd41033a15ac2c68b470dee0fcc6348f4c8ad735042fb858d168e17940ce914d00e25a04355856f0ad6526491186df26f234048e54f4d9e9a5a5a8a6d19b2d2e0fd47a6d173112a1e5455a8b3d14fe1d2432f83530c0935062c68b25033a0fec0ce83f907ea2d045258a81161a010ca398b3a9a3b1ac46a04d0d95aa592c56f4bf98e06557c25487a511d6102451995a315652e3e58c8b1597f232943874785964a2c34380964b0f0a1a649c84785961a1d945928a4b0d720b448748b3a833b16342c783e7033a2e3c37a83ff08025604aed8c690b8e071c0e986b90f0a168c5878b1d15b229d451f8b2116022c7c1aa82d11a3a1bc4a8745a38ec2168c56e8a4316622c145978b1305a21bfc87447858b22187c5fc870f0e261af4652801900a2090a2d1c5ed0a0e2bfc2d188970f4a21d447584050f0a091c0628f4d173e343458a4f4d95aa28ecad18b06971f06742c68b8f15e32bc4b4a4b8f8b1a163c3b585170c2a22e40d0968b2af6076c8b287250dbe100c886912700e2233c2c1914d0e6d2bc63ca8b3318221f7e3ee8b0a833b16342c78585164a) (ReplayFast.packedGroup 6 0x38e2658ccb1227e3b840fe8ed69a4b194431d8fde9a1b080c1048eec9a1319447794ce98c763d8266dc6511eb50c1679e830500523c7266cccd903de07ac7954cd99ef207d476e4cb183de07ac79840c983da032264ac1ed03d63852576caed26c250d263ac76b095a3d8ca2c45f78bee2cb42f88b1898c7040c17e80a4980727b450383eb13e52fe67468e0897eb39c479881f31f9523fea2a88fe979712442784bc7978e44f222cc459234255925e3d0710a4e14a47584b6585724bc2553cb651f56392c7da8ef5001a3e72175c2eb1ffa2a9c81b4bbd9ec2080477c4bad89fa13fc88d4b8f9caa3c040f98f9896db4de46e4932c94a305941284a4f84ea55ac8644905949e294247fc27509e522b647f89048c6f18dc4564b678a22152a177cdc906690bae1758dd105e23fba175c2ef05d6371a5b2cb6501e6039c72d4b659f5603a47254b1583ea07e470f46378c6e18f43188fc88c6f426c31b8fc695f75afcaf28b7a95e304140504a8d8e761ce439e8a8c84f709ec1c84acb8dde2b2a568c2a106690a7616d829c8eff4cec9d287108efb1df4368877f15e21cc4399872b15a22d1c6488af58caa35f2578cca90ef9293632e876506aa543486a46458c8a2932573c5f32d5527de51f8a45087228ea456cfcb213a192484f477d8efa22b22dfc5c30b7e12b431649f5947e0fb456c49db93b65a82326c64d13e922b64fb8c6d1159282e1de909693ef27dc48289f7141627d2526cae7149a18f432090b695cf3f847f286391fb9282e4fb96a1115a282c77d8ae70c5a06840f181e1020a04fc575cca50ea52b9e27e84ff180a04fc0478a838d7a373a4fbc8ad18da2a0a322c9f70c892a0e47f8a0b115a3bec91786f894e30adc94849f593ea18ec3218fe08bef17dc2f98b10941722b41a382d324d24e44a798a0b2b71293685d8653217928ae2888df30b7d276e325864f0c8e3f6a326c63513b5191632686451fc5282e3b5917093ef18c431b86331fb51936324864d217122b62e888ad0eda28acb5089f50c5218944fb84fd09fe3b8c60281e31416030c36b86f30e0a009cb2c83e31e4e2d9c6e281449457179c50c8c19033e078c0f083b5048603e437b8bcb23e5032607380c89417041405249f78eda0b5c37b8bcb18ea08dc91249f5a17a19547f249db8c8e193c7f14995a35225ae3d288ea915b22b45998b41165625ac8d48b0a92d71e9460888ea924b1cfc52248ff8c8e193c7de48ad915a1e5457248ad915a23fc482d0850caa3efa47fc3ed0f2a2cd459695f714961dc466d8ab716760d5c3a7865d11f7582458648ad8b9a1e5459a48479c9e082c77c483f81fe493a3efc64323f51e161b882ed14551ae600184bf09722ef232cc2b51e7117e67a495411f15174654185cd0bb22c122d1d5af0e1d15ae7698e2b03e63d4a264c49d09321c4222cc45903ea07cc73744599e5e07e471043f381e603b46ea4385893a126438a429d853a0cd2145c003090611dc6b6424780062f1c64a8c2118c635dc25d8d3a833b06741c2824705162db42f0856a85170e140ce828b033a1cc4123967f0bce013c02886650b1a16140e981c707620fcc47d890511fe47e448343f38b1a06743328247070a0fec4a990e30e6259fc2c785910eba187c11980730d71091e0ce8385048e17846544247870a0674145819d0e621ccc39586d103b2071c0ed82470b22163ca14878f29ca15c435e84531805091e0ec81d3070a071c0ed8247033a1cc487186650e560ffc6a583fb0e661b442c8858d0b1e161411985d107e639248f68c030e1a36bc2b884190ea233a465b8bc71842342c64a8f0b08b10fce11986650cce0f9c2c2883f0cb21f7a123c1db038e074c0ec819d0da216442c782471c92475422942478e621ccc395824723ce300a1c2c58f033a1b642c8838507e655bc8fe85710c2213242b5ca4d1951132639887330e561b440ec81d3038e076ca7286bd08a60ec447c8c0288a7392400c8712870b17e40ce8731070a0fe4332872b07ea352c00185910b1a163c264845300a2013c029805500e626f49dc801d28fa32cc6688bf3192231146b28c1d054e05940f984771159114e1c285f9099206741fc83f50b1e16342c883e71962114c3c794290bce15c44238e49241e0ec42d14453870a067465885f909920fd439886670cd216442c6858f0ad6392490791ed237a36bc0ef911f08a515ae0ce82330ad62654b4b45f9833a06bc1c2c785033a17e43c78571070a013c00f802100e606cca3e87d4870b13242fc878f0ae21e140ce85910b1a163c1f38847241e47b41c288db9ae6195c64848478bce1b443878713075e51bc5a38bf31dce31140f98c908fab0ec447c47858eba17e235cc07712d625fc5fc89668bf30674119858d15e113262c685e487e718548fe43d3809e015427843858b1a2d1a0cec19d07f60fca0cec3f30992145c3b6819d0b1a0fe40d587d511b6483c492861307a6534436a83851ae90f4e264858d07e61f5449285af0356236c30987850ae20fe428b819d0b1e276c1e9804f01fa482a1e9c6b9241e488c3b685850ffa0f4c9b98c710cae211c2fc91bf14962c645408cc71619276e1f984c90356236c492861312db2d94504492587e606ac28b876d1a81236e28b876d0c2a3502264c3f30eda13248ce878f07a244722d1ca0713d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x246e3958597230e05f45e9444b8e660e5400186652792180cb6a407d81621d440c483e70db2199414a8499033a397c2f185df2d622534085924f1a8a179c4c98977130a257c03e897e852b02c4125c75103231b4438640b18eae064405881c1032202c49d381d727aa076474086db0e660f8c0c086d10ea61dec38596fb18de5b6c12596e919360a54225813b1df50a56025800300760144027805518860ec46b0917b189e2e9c6d882948897218c07f8c008497000c01d8d2918b23f545da8ca319be32fc24082ed00960a52058c19101621b4448d824b274e1d4c38586650162071436d86d10cd6071c63c831b2cc2112a4ddc0030cca2ed465190951a6d092e05886d10496246e0e3877a849719943a993a70e1602c40e286db0da219ac0e3831b2cc2092c225ce551f7a06ac2f240b18162064662d864f15e902c636880b10ef602c487193a71f923954001866b03b6112c3a993b10e1631bcb6d8191191a313c64c96d718ce1204088891b055e4c2a0c8c0b1274e1d4c16691d107f6076c2f086d90e562f543c789bb09fe351449f819117a61b2450c92991752351a4ddd4d913752f5605893a70ea61c2c8e890e30cd6112c1ff81db28de2f549d387530e165b6c63782cd23a23f2439584ff09be24fc6b08bd30762014c001803b19364f4c8bd4bd594d23eaa058ce55016207742f293a7020a1ccc398954f0b321b6c1f193a70ea6474416695ab28de24fc2659617076200746018c4f17aa2bb46134c038496300c47c8a0a8497195469440b1a74e092c0584c6f813e31bc0778ba693771e3c60c8d80916b189c20a862481631d4c9d391d107fa0b34b6d93b103b63f2472a86d90e621b6c39985e52a9e5be4a378cc51ac202c46c888b503222fbc7ee89a1191a32142ae8c26916b000c01d80512df622d46008c9b137604343d4836926f93f768e887330e62553cb7c8d6128de3f243338bef0762014c64d8ed09fb715e40ae48b587ea22d26d0c003085a1b4433582c51b41285611e935693771b6c3689393142926860018665134226ec21c89c49ac335840014fd598f205cc6944fbd8e660e5c36d86d1062e3bea621cc431f790ff6332866b276e0ff4b304fc9a7e64ffa64cc003085a4ed23b9c003085a19943338c9118f232649e08773172d3ef66468169184d326e15782a919353ede17690769f571b4438795ab0e25168e9c385a289cf139c27183250e252aae55584f715513e7e3799305274a1c5242bcc83090211dc42b8fd49f3b20e4774c81f068138fe3b683db0dc5384e37993769acf1b8c26d87128ad715ac6b38e3f03fe3ba26b3c1ed03d6384a66dccdb1acd0b66014801f004e0b6462e4ed5891a4e5a716ced503e638b26b0c477090235827cdd14b23a60a1c01884469f230dc483b46758dce19d26efc2b5055e3fca699cddf26f125ee2c080551a6625ea7c7c2cd1e153e16b4986ab0a1e50442c695cc9ef71dec7bcc19d0ead3d8e36b87129ea710cc3894f4d89ae56ac18344918aea1242743c2b91d0d3c562bf82750a913c26132955a873b3c241ce8f149e73143c2bf4b81a11a400483a801b17013cae15782b505523faa153cf8f1f360a9c7c8457b8066303cb17430f861e15ea785c153077d3c167268f9f1dee3edc0068fac9e033be47d78fb91f4200347274ee78c723eaa741c2ed04ed39c601b803b1d8138562c8858f011d339602480471c291ab635691b4892312448a84c6ba822446436e4c559d6e0dc47fe4a69810a29a22acc16f1d0515562aa855885ef09cc37582f6988f189473841b18c3212b49a88c551a8a1cc463586e2835f06c40d74473862211ca5cdcb1908ae2cfa5a7c6f319c92c4628485071635180e5a786030bfe2c425c4d38f0ea500f63a7803c88e7468c2394ad38362306c6234ad185b62b4235bcad317122e6a231c4630d6d1abe14f86af0d293b8e50587569dbb1d1c3a58b3e9d9b10245584e1f8d62251c70f875a835f06bc09c841122d6597c7664ed38f021d4a766c4b309620c0c0194c5583624dc462a468d88ae1a32763c23f2b69288e06f8a230b453ac61a394f296bb0d5c5ae4e3d8eaa0eec71e4e9185c20d8c1354dc39b8612ec7fb4c258e6a3092006c0e9001939de36a870c9ce330648444deb9bd6420a658d68709d910a6b1390c908512ef65de8cb11f95396e6868f57041e3b325f5c09317d5005615680149cab1cc4b658002984b30941f24e338282050c1df42e385c602c2615cc2b0b8504a6094901c9b3300dc01a8d989c5709d414090c49c3f0b141434df78e665b9c1cb4bd980e62f6266cccd9232d27d64fa8b229be727a450383ef13d934fe69f8df297972f2c6b682011c45274e8258f85210237dc76389d320c5336e32a8cda9bbf377c16993989c370ad49a74d3f9a7e34926f9cd3f1fc618fc7ed46b5858e4032359c6b50d66023a6eac005000e0652279c4f30d563fb26e8c493242d373e249950696eb2dd47c44dc79ac61c241924d7d9fc607bc84e4ce98caa33a25e5c2051ad92dd68268df91d92421c83289d396ea49f44e947bb9afa2f2c3dd4d7d89de1eec3558f049aef042487e42efa6f20bba6bac04d008e39da5deccb1177935b67388f7b03fe3cc24cfc99f1382267c2ea89a89a83125c6a6499f8bae17644cf4b15962a595269dcd3b03de59aa69dcf7b03f2) (ReplayFast.packedGroup 6 0x1b443bc8d2f178632cc5e082f1123d000e03e8045046606d4867809f00e602a400180790a02132c368877900a2007402a804f032e26f44278c61188a2fcc3e2943484671b6404f800300fa01cc03c80a9008a02f42808d45016245e205ec0a9008a02c403e86d10ef2027c027805100f219940e481b7179e433c6c789bd0aa634bc6308c4517e630740ff8bc906d20dcc6478cb2800702c403e86d10ef2027c0228233049606d486780bd0a46000c52f85cd0d72268a001c09f00aa091c03e804f000635945f98d73178610743df40bd80fa433c054809f00aa013c0288079008a000c6c789bd0179092e03e80a9013e01cc03c80450e622f3c0f28d8f22ea59fa119c07d000602a404f8055009e014403c8045039206dc5e790cf168e363c05ecc611aca31145f98d730aa607fc7c140b18152067403e809f00f202c4022407d813e1b6c03e80bd10921d520c8c3ed0af902f603e80a90ea25ac402292a10152027c02986d90db6515c9f38d4480fb1b4403e877b00fa02a436d8733008a06ec1f18233013e254c0e881cd000610b405e8393280a4f1c604892d126e24541f696dc817b092c054c09f008a000c21687310da2588c05487791032015402889a1133e229a054c09f0ea602a438586db1a2902a636d80450376074c368877b0e62000c2169623013e1d5c02986d90e264a842f293e70b89027e022809f0152061c4a68191008a02f405481870da21dec1d787548323011404f81090da20614431819109321edc3874191808a061404f810910c61d4a04fc09f008a5b2454d8190846701140e681d1051619ac36d86d1063619943998393051a08cc3bd8efa85171b6c368831b0e6619943a88da10ef62ebc1cb8efb137508ce3998393278e000c2168cdf181a328c5da96dd0f0a33e205ec0450152061c0ce80bd0932165c03e81cb179d02f60c880a9033a011424e807d0163072c5e78d8e81531d4c022809f1bce1d5a04fc7572d920114083818515d501f60e98045808a027c03e87330da21dec3aa870b017a02a41c980b10286267c46d40b180fa011439980a9072602f402780510da21dec05886d90a8607048c385e50762442c47c40a9813e01143aa870b017a02c401082332a06150c0544233813e4aa402287550e1602c405e804f1b5e01f43328c09126624bc496809f008a1d54385800309ee10e46818c17226e32b205ec09f008a1d5438580b1093a01f4368877b051602f414a81830ad232ac11942958da21dec5e7838e85171ccc1c98391030646ea05ec09f008a1d54385807d0da21dec058866b0cd202f42ca818302fa179418c8cab185e2fbc05f82339df65b1c63c40bd813e01143aa80b1093a227a022c09f00fa02c4001803b0da206243a882c90ef608cc9ea83fd052a126408596fb129a31f449f8ac1008a0a2c3b9801d082a05943d0885d017a050c0cbd24f0996000c8c38553133e065c6b244158c9e31121fec23300fa1b44058877b013e150c0e082950932042c72f8317a412493a119c09f00fa02f46fb80b10ea24e4205ec09f016206248f7409f8da21c3c119807d0da21dec058875107fa02f42c6809f0ba20c5c0a193b6862f04b436d87330da20e4418b8414813f027c05844158db21b6c33290cf195223340c68953130a24ac55e8918817b02c4b6482330306199c35e801900fa1b443bd875107fa000c37c8c9119da341c05e8bf30c8605c415a80471b0e4ea4a218d65188a11dc0f98ed0813f324404f8cec87fb000c36d87330cca1b44335854303820f8c0eb831b2cc20e4477d8ca319be2ed417689f684671b44119870e863319ac33485e5185e0772119c07d0da21dec0588003085a1b6c39986650ea20e4c9db8c09062e4f24539892b14fe29ec5e794110bbe32ac536873914ee29e463c8643248501f618c807d0162060c119870b0eaa38c48f74247800611dc23f8d5c80fb01f45e78319016206743688779230e0ff43aa8189129a32a45a3824687fb01f45e780b1033a461c368877906321c2c1c7cca9168e236a18cc6d10e1e10541c7807d0da21de41fe86db03aa0c6422589050c9e5b5a225c07d037e433a20ac0b1033a01f45e791870da21de48ec83fd80fa33b4058819d19221b44387809f8006199c33496271aca11dc026809f00761d44683817123020ad48bd892103d2334491883a11889091e03e88da846701f4054c8db0c9e192c644407d83b201f4123833f0162091c0ce849900fa1b6c39986d10eaa02a43c781c707fa076c1ca831928e2246c2f181db038e46743958403082a48c43ea8bd2815301f43aa80b1048e067435e81db038e126433382332b860fec8c38597123620fc0be8bef253202a2119c07d0eaa02c4123819d04661af41fe84990db21ccc39586d112b6148c2ca85df08a61a1c279860308951a1e119862509fe1a1a4adc1db038e126436c8731123651c4abd85e4848f01f412387548897342c65b91371841091e03e844b038e091a225c6d1280a1c4a123c0b1093a01f4b64819d03b6091cae185e10b2e461c48d817d06562fbc06c895b233a18a42258232848f076c05896c9033a1274123878f233a2bd42ca85df1c9236bc5d3d4e10c4d2bd6195891a848f076c058819d2d9201f424e8af50a4616542ef8e491b5e189460c824695eb1ccc1ca86db12360d1c201832b07c9)) (q (ReplayFast.packedGroup 6 0x26c4667897e92cf1e3400fc36b0996264c37a8713086e007c01295810bc212d44ad436b86d6259a278c0552d0226d447788e522ae26ccae19581133a26b21b5c4f1009e01541fe86990d6213b425689e306d6264c3c6c79513350dae02780550a7613b425683fd0d621a641e984372d0201d430e86230f1a28c44af897f06d6161461f88f912ee461444a87a30c02250a61fc9c7121646a4495c8950f4618044a5436b93b6264c4c5898512ee197c3a58739230a490cb04889707ce0d442ce86b90cee14f4136836b072e24aa518c07500f217942cb89da93c7570c62c44f180aa013c2f384f111fb179c3c788fd137226ce3ca89b691fb179c3c788fd137126762f0899d115626ca200d5970046009487a840129f91ef628787bc8043008400f8c3e936301445188ef28d2f0154029869713c523f62f685f30bf626cc4d895db11f934de11e84149a5f545c89d81f703d63db2694c6411dcd2f4e61e86b893ef40ec81b863d1f4909ee0148c3d141609ea060cbd31df61bdc1f389f724d20d1c06095ab0e1d27de77d876b095a206216cc6f70ed60b644fb4d1d895a068430c88d29a2b06141df4d0f8efa06d45b3490f8bbe186c4874d0d85a60d1c93492ad066d183630681e09a17150c0a08d0797121d5a681c31125ee1d4a67cc6f31a39305e37b8c1699db0d1424d911499cf141c2529200879f063c722919f079d2f065e092fc99bf467c7224cd1882a33ea4d1c10104ad047e916811f0a1e3c521c3c67d070e268c3ea84248adb04642b6815a999f07a40a584192ade25da5e8c10f17a2526a5ecc22b17b133160ce90ea997f0e349bc4cb79cee13aa659c04b23c932c69919294995b4c0c3e34cab8a721ae2654c3a102ca4a5a651c19d19c115b62b687729937126c6a64c9989be355a648c49328d9323e05286f31e4d32366b1881901f132263299064990b190431e905e98f7022c4434c798a52027a2edc5db248931d6455889510fa58a41b9853298df370c7fd4c679bd640643398dc298c71e1c83a4c618dda3176546877498b7299c22c83db22a531664c2897f12de27c44af4c5183564852627c19d0eb1053608a83a5029907e60fc9252988b17944ed4c439886195c7dc8ef907423e82621cf4320c60e848144c3b8c1234fa615c6552059309e32b8ef4984316bc3c74c1d8bbe469a60bd3910d7a1aac1a382d30ed22064a70919d0f1e1c4c49084db066a0a8c018802909690a0e14189468d531aa4908856f0ea51a9e353869526f25312606c5170e4a442a604caa9225256041ff83fb2b8617845398ad5160235445824c0387f643d25b6cb6d26f20b0cabb4c019ac6229a393c5cd0e4d2fe61fd912897e7143c35c4bef85a20d541f48d4e921f06844874bbd95ba0fb45214a11aca22b92305cf630669182624e8e772d090c6e3818eea840b2ef4102831a8bff535430594d50c1217fc3038a1097ab256c3894bd39d623bea232cbf708ca00ca5e7cecd15b929f675888191ac644ba021cb05148629e40218b2e8e3b0fa438e46818d0229f25e5c3f5245524760c7873b06aa0fac3ba891d11b21b34ac54bc3882a1d5a5e0ccc911a12ed660787be94c32984477427d8d62251c70f875b04fa5c1c7cd4baf82962ad25adc2b523720eda305c6090c152bd607f91c2958357d444b44e7831e43e2001c00309cd2af60018e3e85b3000c16c4a7780064c22536c0032c61297e0018d6694af000c61d4a5580064ca2526c0031c79284e0018c6293ef000c63a49bb8006371a4d1c0031ea1268600195b0933f000c8b742fd80060bf24b9c00328b10f5e00183d692b7000c8fb42fb80060bea49bc003236d19fe001867e823b000c08e493380064c9a180c00306010bfe00182fe925f000c799492d800655f2490c0032589247e0018da49193000c46440a58006029248dc003199d1c8e00187228147000c05142f980060be248ac0032a61236e001905691a3000caf148cd80063c3a461c00318b9229e001916a9093000c62848198006529a3efc00322211f5600194ee8f7f000c91147858006518a192c00306491dee00192e08ee7000c99e473780064dca399c00326fd1cc600193248e57000c52b46e380064baa36dc00311851b66001911c8da3000c37146b980061cda343c42d239902c6058914111a119ae5919173162d107620e845c8cd31b5c386466782be0574013808301c1199601580310962234a31ac4ad09d51836a7687fc8c172d6c3068a128c073d647ad84bb1b59162e6cf8ef309763bba2beced909763672279cbf91bfd117e00180fd1aa5114e2068ab486372ef418d8e5b227e3b5a225c2c1231508160fe8e5a83e307c4102820903fa0844712420583e234ec7b082051c9d07c622581f123d63d5a0f8c1f103f638ba225cd3b1f951056001897287fb32c427843b1831a2f2a1d7cc2b22d90e3e3a08a4c8467172411941b18eda06c218dc1f11a190c6631a87de85e317d48b142958ed639e2145c1f51d59092e36a94e4848f1cec63d42338e7e29520cbc2b51a1d04ce23d845e817b17f46f640b18c163612054c2b10265027e23d858a802b11f400a407d99ce1e82022c52b1e95000e03e809f008a1b443bc8233036a433c001801d94be17342ec89a2800702f405882330006050c9e38665013e323c36d8733008a06d41f1895300fa) (q (ReplayFast.packedGroup 6 0x27ca4e3c58715b1271644f89c10e2a1d544e1c4ff1295270647c84ff01ae1ddc873860a937b259c045894c8d531aa42878cfb0b1a34dc08f89b98afe09d4a0889b78286342a248c50f19f65a4c2c68bf31a6e15fc248911907025042346c9b72c4a26e434c868c93731d543a9818923de29a492787148d1b1e3c2f3956f2c4a1aac3468ae0936f55bcb1285110bbe1da40a1922f197611ac2ca8725233a520cb40889f17b62b844db878f0d32179c34649b78bbe050c2888cbb0eaa1c5452694e912951a3650e874d15ae2b6c25084f70d1920de282865f0e9620da4dac73f231214c22d3d2610b4e129458049b3973e18ec02949b182f2221a4d6d41d266101d603a8fb51f6618e47dc49ab8bc256b24d4cc091619269e0d08976934b0fd4469499dad021aac44687550ade338487583bd18f9266e7b1895f2af10fce1f98faf01de37024c9c17d1231007600e8bd284f7007413d42d9803a0b624c5c01d1a39261600e8d0e92ff00746284977803a3032232c01d08c925c600e8bb48ccb0074332496f803a25c24b3c01d1dc5257e00e8de68d5b00743564957803a38522bdc01d0af5255600e8ad292a7007461246b3803a1aca1d7c01d075d253e00e8bac929b0074575494b803a282a3bec01d0ef90f5e00e83d6913f007444f4569803a15a24a4c01d1985251600e9090852b007414a4943803a3dda49ec01d21e124ae00e8abe9247007467f4919803a2efa486c01d1535242e00e894e920f00744a64863803a218a47ec01d128923e600e8ca48e4b007439248d5803a320213fc01d04fd234e00e8c6c9187007463248bd803a317a436c01d11851ef600e8c528b6b00742da47b7803a31323c6c01d18911e1e00e8c3c8ef3007461c431f803a0c7a34bc01d185d1a2e00e8c2c8b4b00745d8453d803a306a278c01d1829136e00e88bc898700746094447803a303a200c01d180d0ffe00e8bfe87f700743db43d3803a2ff21d1c01d17f50dae00e8bf6867300745f84303803a234a059c01d223500ce00e8032811f00740474079a246411a03bd123209501d66428c8920c501ce039909d0ca64262039c63d2cad015602a86551a1101566138f3e807b0074284875f13f246146328895140600f44f740519f5e34a47d4404f84163b82011c1f71c85007e76781f31c4d007600f95c3003a007c028894300461024027896e8047007c028802312de254c02783fb080a544a028ca370039013e00e85e112be1f744bf40259c7607fc7a74023803a1694010d581038e44a200fc5a5003b009400e899b0b0a18ec323804f1a72007c2cc80230f1e136c02886230ed21d4c53b805512be261439c802080ab0b3c28495c322b20f4a028c7bd12ed008e3c787bd174d0076012801f00e601e401180512b861404b12801c80a3008c01295c313ce17644d54023804a008c4cd804f803e01cc03c85012c4a25fa011c023004a007c03980792b86266c0288739144e14040278623187d008e012801f09ea008c02889ab13be1294ae189e7144e1b7c4e4842d158222da028c01f00e601e44af84a50a0250a431195c300a2271c485892b116d014603980790a02188ca1484f50f1e136c02a805113890156379833880a3129445b8897112a21ac3d191cd085a1b7c48386011291008e011895e809f570c4d44023804a266c039801f00f21404ae1878f09b6179c8ce80552d02188c21b8a270cda197403a802300ee30fc01080510eaa262c4bb804f0e965824921897306a20f9c95383be80a301cc00f80790a02136c8ce80552d02289c53b804f8b3201d4039804f00a201dc03c8bd9131623e44bb8c5b0e96582429a83510d710086039801f00f214043c784db0bce467402a96810c4610dc51386e90cba166427a8075009e014403b87530e0a29dc5ec898b11f225dc62d85090e965824921802119de0d441f380b30d7214f40ee40538dd2339a012c01f00e6015402780790606009428086df2b020ffca148b710f1e179c02989c113ae27445cf89a880a725bc36f80552d02014c4e789a7173e2752029c73b2b0226f48c380552d021b7c1b5840100ea01cc029805100ee01e44e589a5138a161c3a5960920563d141d18948880356044de91870dbe015402984c3080242bc22390a28987408c81584478872161c58144018d1631621ffc01f2b021b7c27a805500a6013c4e189e713562bec34b89df0872428c73a90230d1642b486996370e1622a4820886d17d6130a012c02500f2111a19cc769233a256ca39430393360ce418143d39216255446a894a80432af40104339803e01d403980790a0244a4a1483ff230e341a181c055009e0c0c5b885e48607007c03980790a01007e00f919d0ef2007c19c804f00aa0c0c4dc43398f2a1de400f8055009e0ce41e989b706070c0c27643d380aa013cae186f5233a100427883fd07a613b434c85e7095a278a278c9b911fa13c23bcc01f0f1a0ce44c9919d0dea01d40398055009e014403b807922521de42f081d3038e09043fe8c8b12190ce64c98c9f0e1a1a64027805306720cf418188a71d62570cacb84010f0e46744ab893d124611044ef47878d321e1cae184010ef2178462c478d803e46743c644e78ba6139a1b5c65d0cbe275200fc9670f1e0dac00f8bd9169e261439c84131d62105c4a98919128623e48c7864f0b9a) (ReplayFast.packedGroup 6 0x315c09a9289245248fc2a98027021a048c6058037057a33dc4918bed1a6a32f4244804b07362f94074809920d50e6e331898f15ee346a15ecc0b0cbe197415e8d35058e326c65084cd19790af60138553173a198432f84890ada22c442e845d1092346a09ac21918ae0a940bc80fd19ba198c32f8223044234445f280e9019e1f144058861052e32f415f8d4119ee15b469a40fd8cc6197c07e8493021605d467b813518ee05e4620868b22560a941618d35197a328415e8d270ada22c445987fb0ffe0a6413c839b18163444111923e857b31041618ca1057a0ed46c78c0b0a4644da09ac0fd02ea33dc24283b518161954693899322ba0a941618c57026a3282242c0fd057a195469342bd82fa264c34582a5058634d42458ca082eb0b2433640fd857a31dc69080fd0ca6349a07ec2bd18ee03f467b8d21173a05f424a81751a6a0b2c8ad84db17ca040c5d989330cc2154c2b885731a62346c88787cb290d05d60be80f500be198c33082b9090e121465082c3011e356c0818be51766011c01a930d012605d43cb810d02b5121615c803902ea45741da8c57181604d609a8278857b03f467b865f0cba12146938495121a0ffc15e8d351d0e0b0c65e8ca109160ed460584cd86e24bfa245c0390cbe19740b58175081e2192242c10702f203f467b8d210cc6197c242912b011e32f415282cb1a6a15b494d88b0890b12140bc86610cbe125c2458d351a3615b4458885d08ba13342a9948f1a6103f66908b9d0cc2197c0bd82c901fa24fc86284951a3614cc63b82191192315c68884151b5608845f245338ce2349a07ecd21020e03f463b8be50cf214cc693467982f62e74330865f0c8234c44f094450ae208f462b815b1a2236ac0178d1b294a589a338c6531a4119b6249810b127d173e240856684f3198c32e837104f1167e3248c768adb197c32e82b909121a822b3c6610cba14ac21f45339a42041c269c65318ed130624c8596857b0af41ff41758ae6346c026805f02d611f4a58417381ea03cc6908cdd057a24620b7c6571a4105ae330865f0aa615cc68d847d08b9059615482ad19ba243469a416182fa198432e843f220e120c6908d350173042447c406b8c8234c202fc05f18ee0594618816b181604640b88cf702e6349c0358161173a198432f865d076a15b496b85530a46151468d949f1a2d017e02f82191862058c0da8c0a80bf018c035866118ae017c67b817502da059c6938c0b1862258491f83b51a6207a411085530ae62f9468d806989a632c202fcc570172302c0b18c3102de349c088805f00b201a40b086630cc214cc45887fb0f2e02645f284c10a6232f2299c7511a6a01ac034813b8cbe197435040b980c6017c02c8161173a198c33081cd039234b45d98095017204ec6188169022a349c3cb87b528b6260c68b413b83922ecc91f81e904422f948f78cd719ba328417680128173018c0348381027614cc40087b9017114ce331865d06d20e3429940b9973a07340e48d2d1766025405c945b097a345c69087d51ba21dca2aac1c9176514de0da8c568a6709e465045318cc6197c14b44c181f60afc9908be718fa1a4c9bd44a99402173450343eb9ada0ece1d982070406385a1d9ce2f041a3b5a1cfc3470dee1e3c6348eb119da4e42169c05316f109c63df8418846714a496f40b78a3e00ca05ac34705a6564204bc7630765014e59280530e822c342e78507087202d42b3809711ea0fe416b85cf094a21fc37b914e812f2b942b380b500a61d042cc82330ce20e7c46c80971696438c5ac955107d61dd204bc39f11b221ec43480b5046619cc02982710ce200e41aa856705ca1d0433684a50dce2c9428385cf24f614cc29b8531098203c41b9848909521ea48ee93eb016e025c42044a9a1c627921cfcb2500a602d41198567073e1d042e7868c873f438c1aa87410cba2d2c28390c30ce619c4336859916b255441f5891d0eea283c46e887d0a620e7c36684a9079a2d0c2cf963f16962d64aa88b4d0c3e19e42f290aa873f0d543b185070b3255441f5877511ba224434c90d10aaa2d343b18abb25062d5c23485eb168508ce586839f0d8608ca1e3c79d27e10e7e1cf850716490e7e02983550e8219743b183c7073e1ec21e3c56700a6228c1e3925f16491b9e2e983eb18c10f1e5a583c721c62d621e3c35507d61e421cfc05306aa159c3a085992186220c5a590e316b20fac3739551078e1dd455d88dd073e209c5c148838dd208ce1198b248acf159c58647f184e61aa637482328d1b26cc31f8b9e8acf2c943748053149609cc11940b5964a02d45864565acce48f205ac50700a61d0425285cf13e2115431c80b48a6f141c2e784390a6605bc2984053952214dc543866d1a86173c8fc863f00a514de31d8a91173e2a1a28ac51506ca1ae2262c4150afd124610a8ae88863145cac7801c86b71aac3c0860a86b3152c29b8550842b0854461878f0bce46743b48adb15be55bca148add173e2b643548490842b230c4e4878f0d1a132c30b8aa10f1e179c8ce8adf15ba1ba432e814b0e9e10143b184a50a1246a42e58897112a226c43587a30aca46ac3f886010ace0d6c1ac86510caa0134a9c84c5098208542188093239e4ad2346c9c90d1a2b7c863962b10f62a9444182f08d1b154c3c794e10c4e1a3456c49c9a9c2)))) (q (q (ReplayFast.packedGroup 6 0x302c0c188071232348407b8be51ab6127469a8c73026903de0358d27029a302c0c188550f72214442e803b02c2346c07b810310762eca0b0c6610cbe05aa0a6c03b109a01a463b811900d6349c42887d910ba0004618804900be198c330865f021e1e5c0b0806f029a048c5f28cdd01262ecc081816519ee25bc3bc8d21091e346c0b5c4cf08b505960008c31055624c465e83271a2105860348c77109a1f5c42c8805000230c403280f301da03d466e8bb31a4225bc0978cf706d209e41828ca0829b000461881190092017c037812319ba05341958d10829b000461893fb074a04d61948cbc82470ad415b8cf70ea234d208cc0011862012402f81f303ea2f94688832b19ba03cc03782a9066232f2035c06918ee21343eb8001186201ac605810f0a56514207ec55d23c1031e07681bd176501ae01d8851109a01a463b806b18ae01a463b81c101771924696406b8fb20004618804900be198c33087c703d6045426885530aba1e5c6988d1b013202545f28bb309d24ab411f8d11029a32f419490e719ba34d407982b700dd01a6428803b00d602ec693852b00d2302a05dc859101e033442a87b9109a214401d80011862012402f86630cc2031c69080fd01c6041c07d810100de33745f28bb302ca0ad415780bb012632f467b8ca105ca1e5c65f810f181503f60638d21030e216440780cd10a2217401d8001186203dc68d94691a62005ca3e40f7909a21640008c310092017c32f865d091e31f4152806f01d603dc5f28cdd22b6103c69a40c7830e216440780cd00d6148c428885d10a60004618865f0cba042424c808f1b1e0a942a986a123c234d468d895f1a9a031a066c0011862197c240847f090611dc6938d211a6a346c0c381091936257c063d46700fb32f467b90f3194101ae42687d7000230c403592df181501ae428803b00d3000461880490cc619840e481b51766315c04a81150f2d005e0008c310092198c330821f0452315c5f2811509090006035807d1a62005c60581190002346c96b8d270c62011e0e68d2c800301ac00b8c0b247e08845f283b50aa607a403e8d310432315c0008d170cc211dc03480e50aa9005e035821918ae05e40008d170076198c3308111018e07a41108be5008e02643cb879910a21f0c2e78d2702c2148c00b8d8f0982123c690943b1a35005e0008d170cc200ec035821918ae0444063822117ca011c33180990f2e21442e78d27002e219c32f85530ae6478468d40c780d6086462b81110002345c02f865f2512154c063885f23c2346c2b98d270a564bec2e740c780d6086462b81110002345c01d86630cc2201c2e78d270ae6058468d852d009a34b43cc809503a22eca03ec06b02f2000468b865f044a3f6c91f928913c2346c60585531a4e11ec20e942b0acd01ae0008d170076198c3308c7700d607a40638c0b00fa34c411d823117ca315c02380e7013204443cc87c32815031e03581e918ee000468b865f076a154c03e8d310ae208ec11885791a4e2f9462b8d1b0902039c20e884f0f8a502a03ec64318ed01ae63b923f1816000468b865f00d6349c240863d0a56159c6988851109a21743eb944728a2315c08691171fce154c20e8d1a80d72784007400180023484035807d18ee194c3208d2713c234c203ec06b251248a40918b9d0a361ae2035c06b1a4e0004690807d1a620894269407d8002348403586391a4d01ae03e806b18ad01f60f480011a421984a22812122ba08b469892d70aa62f9468d94870f9624e2035c07d18ee000469080c7013201aa063c07d18ee000469080c700d72f9411d806a818f0004690805f0c8207e4698823d1a2101f60f480011a42198c330865f0432088c112822118ae34446988be51b56011c04c8d1b019a4b5c3e1810d02321e6401b8c0a800303f466e8b9d09260004693807d18ee310410c82a518ae1cac0f4822117ca03a404c80c70f8a213c400880b0a6232f415f82bb058233dc6508d3504f205ac1da8c0a80fb00046938b9d0e5603f466e80f30002349c0be849303d201f41da900f0b2e302c62b85231e9501f60008d270ae2003e3218d308003124c07e8cdd00be04d463b800f02ee000491f8c0b057a05ec67b8297056a03cc026847b00fa1ebc2a987d30b0e057c086945080fb198432f847b00f90af691f808f228604140ee4177806e00d46058bb302ee0996082808e8003000469a848901fa337415b813518ee122c14b4001826a31dc07e8cdd173a0af40008cbd04ca346c1c3848b056a0abc67b8ca102f6247c4994387973a00dc01c839b181632840188387085d122e02681e901e6017c330865f0f5e1e843fc885d08ba154c1da969d18150e6e01c94a31941099621092e704c900061548000857b04d41cd8c7684cb504c34882650da61b42007c0fd19ba04d463b808501120a9400782bd1a6a326c65e8001073711ec14bcd1b08424b4414b42bd83d20a94079805f0912000465e82bf19ee15b4430943c800307a4079805f00022f9411d82978c7a34c2000c04b0cc6197c14b87fb10161e843e28001018d003e1528089010a04d463b849301fa337433186612286055c0ae923f18ae009c08681230aa6302c15e803719ee248c5f68d35197a1224025839b001e2f94242c0990f2d04d624980fd19ba017c331866102f2310410c8109054a) (ReplayFast.packedGroup 6 0x19c69a847d2932346a033c0b300d2060c0238d17002e124c331865d00ce1f2405d808f018e0b1c4048ca10ffe3a0a033c00f00ce02cc0238d1700d2005c24980011862203c063810918ee01ac05c87f314a102ee00b810918ee01ac07f8b6f17c902e600b80471a2e124c0598069101e031c07f8be5021231dc03587c116dd003e0598069006a011c68b801709260004618804900be198432f80bb10ba1fec03e8cdd01de1eac42980cd1a6a031c0848c77001e346c05c845c819b02cc09d407d80d2060c0238d17002e124c0008c310cbe25bc085891922560b0c03e40bb816601a401a80011862012402f865f0cba22c43d080ed01de31dc66e890d0d4234d2059c0471a2e01a42a28183002e0a9448c8cdd056a0adc1578cf71a6a328433e899680d3005c0238d17000230c4693803901662ecc05d8d2d29c6346c23d8069039a219c63b87e30f8e0532059c0b30072011c68b8001186252640e481bd1a3631dc62b847b195a01a205dc649017631da059c0471a2e151c696859f01662ecc05dc537007200d40238d17002e124c0008c310092198c3308115012a1e643ed8963040607fc698946f17c902ce0238d170a8e34b432481c918ed00e62a98038814b04142108d572892136418080a48073005c0238d17000203346184035802e011c68b8037007200d46058ca11766072463b80c91a4e02cc2a380ba819b156c2ae8d311932346a059c0471a2e005c01b8c0b0072328401a8bb30192041432f898709262eec22780b30e3103260828493030615145dd808e8173154c4b44017802e05bc63b4017808e345c0648d27092a34840008c310092017c3318661030e033462b8115002e2ecc01a80f1012a1e643cb87cd01722f9407d808f054a03cc3d48c0b08f24b4c7c38d1a81730004618811503fe02e2079c6610cc6000461880cd18ae045400b8bb3006a012404a87991012348407880471a2e0324693849500be021415287a9018e121c69a4017802e072460540178192349c0e88d2d000230c40668c57022a3484024805f0cc6198401b80f70a4604c41e387cd01322f94079801728fd04660008c310092017c3318115006e19841e3809917ca04c43e6885d0122197c7e0940f03d234c4ac494b301fb132c2308d1a81ef011c68b80c91a4e07446968495019a4594a17921729a6170c5a340f38c6634c2066c1bb1a42192c69640c98ca2348205cc0eb008e345c0008c310092017c33186610f3201bc3ed84cb099e053c68d85531aad01be33186612cf901a6330865f0aba1172023c6610cba01a40238d270902173c21e8c0b0246011c693865d0cc201a4240843f0a4e34b42e78c0b000230c432f81c118ae04540e68c7700d602e40378d1a8173508c98180fc80df01bc03480471a4e173c60586610cba120421f85271a5a073463b806b000230c40e08c57022a00ec024866312b23b545f28bb301321e643e18b6e80df01a40238d270b9e302c330865d090210fc2938d2d039a31dc03580011862070462b81150cbe132c0998d1b12b2137c5f28d310ab64a7a023c0690cc219740238c0b00de348424c80b918ee061c08480c9087e148c29685971a5a44a40dd8316819301bc6908499017231dc0c38109011e0a940238c0b090611dc0668d351a3620244af94670ffe33dc13c8ca0817301bc69080b900d700040358c30817301bc690803b000230c4024805f0cba02e467b896f19ba1d440798d35090629c205cc047181601a40008c310cc2197405c8d2d0a5a10fc4d792cd1f82120c68d83a10aa634d48738cbc817303245d980ed00de34840008c31008e302c087803b017211dc68d895917ca501c8ef40c9808e302c0378d21093200ec02f81c5272e315c26580f7017211dc68d895901922f9205cc0011862012402f8e190172337415c870b1a6903de5ce80f301ce33745f2870909ba284a05cc001186201247c6406f808e302c03486610cba11fc883843d0a5a12ec6968bb303a2195c63b404780d200ec330865d017234d4241843d008e31dc07b8cf702460004618804900be197c32e896f19ba0adc079806f113a1a7a07bc04718ee198432e8069017234d4241843d087e060c01d80011862197c15c816119ba046469084990216246489582c3197a328487986a1113a2042023c65d0cc201a405c8d35090610f40e48bb3097e011a05cc18300d200ec330865d01ee10f421f81351a421a2c66e875119ee058405c8c7682c30ad40008c3101e61754a278d2d029b070462b41358cba198403480f7023210f2091cd21023312ec25c8bb303ae34b207bc1830cc61974036847f08ee348468d868b19ba003c63b80cd02122024a3387ff194209dc176855480d707ac0f981f718ae2f944068d30801f0964007406980760004618885910a2201c40787c10fea01a463b806b08ea01b4033848108fe120c23b8d271a4234d468d80f71816031c07f810517ca2ecc0f98b6e81ef000461880490cc61984087969d0f2e07a40f98091131e2f92063c0011862198c32f818311fa353467b9675197901ae0348c7710a21f64426803b000230c40358d2702320534605818301ee03cc07a8173018e33746908cbd18ae25bc6548cf681ef00ec426806b1a4e0004618804900be01bc07b812319b903de0008c310092017c426803b00de0a940358d27029a)) (q (ReplayFast.packedGroup 6 0x50c3db85968603252c1c942f9809200dc83e42d591f21c520c8c6ed19c500f601e82d50f2a570c503403d94120be40c88a0105aa0c0450384a911861e3c3ab8753111a280c2f382cd0d32281432e873913f2129418289ff248622dc01e874b07ce225c4f696090b3a050c1a8867704da0e5a182c78f1c660242180d5c305a90be616a95c30322280416a8a070f2a164c2c68595141227fc461878f0bd2280c313873905f213fc47c803d0eaa252c4f642f98322280416a858d13fe17a42ca859306020be490789f9140e064450082d524860f9c6f98a8f0f7e14d429c8c4a85f30b542c689ff140e0644500871513f21d4417c9242860315a4a7942f985aa37ccb018a8e83230c0417c82d50a220c5c4f988c3233a280c202819129021c944f6839f122627a20c8c9f9060a16ec17c82d50bba281c4618a030e721b6c1a8919d080a0c5c4f9876b0bb2064440c89e8862f0be48ce830105aa144490382d5060a0c042dd83a307a21b6a182c78f05f10c062ef82d485f30b542ee896c85ab0b5450382f906022804ab88be2860327f418089ff0b0e27e42f491f91186280a180c2f905aa281c3ca942914110be64fc89fd13f60be44618a0311e258ac500956f13fd0be64b682d591860b5450190e313d227e44fe83f104e6331c45486a913f6220450090c70bc2436c4ff42d5ab3627b2163c505118a115c2c38872857b19cc35242098766083c10882091c150a661729378852f08441078e20850b38dc1068ede84f7427c1068e6e84f35a8c7fa837320a109de0c28cd684c33d2481783a120cd09662d983750bc908fe15a82ab202d08ce655950283ef37fc7468dfd03ee13ca0fccb512d722d620f9c7690da101ce0398fc72cf23f2a0bdc05316a905de75c90851e4641ec5e3809e82e71bdc18e416f8cba197c5a9416b9f8639fc79441659cda3cb20b0c5692b7505462048a60829f0b441f685ef031e43dc39383cd0f4a1c6c4708834829b251cb16826105f23c7209dcd3d129504d6202891282671754af5412f825e03a46e5412f9cb203bc6c941238a3a10aa08cc6ed094a139a08ac1eb0ca2392a087c76b086103f620383ce81ef0f0463f40f38e5e0f5a078c76d0a29033618a8b80819319fc14740c78eda234205dcc230d621d5205cc0b90c9e192c7dd40b99f7e195c83f40b38b26165404740a583ba46340f34099888a1acc870407d873a01f2048c61d0ed233447c2407da03e0e7479783a120a501be3c3839480db077c1c581e280d704c4892969c80d31dec0d9406783fe487202fc9570b06246c28c827b088d011e192870e8073123c2b78d8e801b3c0432a902d1cf63d1c826800d20c900d6090822d23e9005e16183fe801f12646c74001802e003c60580671a4e00e4036806b18ee011c696852900022ecc0db811918ad00060338d27001e302c0238d2d0a52005c036806b18ee04240378039000230c408780350092017c33186610cbe08cc1e387cd0122024c42e8be5131e03f40704047802e011c68b849300da01ac63b81090a02132c0338d2700720004618800f1816043c01a80490cc6198432f81d1176601a468d846110be1e6404a81bb18ad01a600b84df00d234c2037c1e900db198433180011862003c605810f006a01240338d270072258c3ed87990122011c68b8017173a197c03684cb0266346c26f84e109b234c45f2806901322ecc62b867b293207142a5897305aa0ce2036c6610cc60004618800f1816043c01a80490f32011c68b8017092636a45d9809328da2f92033c01700da019c41f8be480db005c0338be501fe01f468d80011862003c60580471a2e124c33186610cbe132c2718d310ac211844328867101e1f8c4608d9b041e31dc68881870662023caf68cbc80cf01f468d806717660004618800f1816043c01a8017008e345c02486630cc2197c07280930f3e1e64407885f014a132c03784610166116c035814b1a6a01b463b8299030e04246a08cbc814b198433180011862003c605810f006a01240338bb301261e643e18b6f002e01aca2b8c7680fb019c5d980011862003c605810f006a005c0238d170092198c330842128a634c4034946b0aa601f45f28093041a2df203ec0471a2e10840338bb3002e514c6988c9100d30004618800f1816043c01a80170092132c2708be501ca024c106806e80cf0004618800f1816043c0238d17002e124c02f8b9d020a01a4291807d0aa636a42658c8f017e1bdc09880670f9a34d442e80b31a3609d405286828167198432f847d08b501f60348523002e04140238d17000230c40078c0b021e124c02f8b9d0cc2197c6d484cb191e02fc0988fc100ce1f34035885d18ee11840c38e2b1a3501a600b80471a2e42a401580670926113c33d86fb1b9e2e74180868280cf005c0238d170cf60b94082800f181600046188b9d1572328403388030fa604bc1b88cf70312218a033c00f1816198c32e8c35265632f45f38cf6801f011c68b80170926198c32e806903061514059800f1766041406490a9089e023c650802f286e540c172828504ee4b0c063400f808e345c03485450306005c24980011862017c32e800f00ce33744b7810b0d16246489582c300fa33dc69a8cbd19422024407847d07421ffc3f08d1b282e52ac1b48553028a04340a84067801e011c68b80690a8a) (q (ReplayFast.packedGroup 6 0x290451e926b174628fa010d5c30196033c0f481112bb62c1401086f112f20fa41aa90e306d2263413e809d1662344c0314021abb6032c1e0803706d23c1c744802102261b22088c0cf02222e2c59341118196033c1aa876506d21d1c2f995810bc226a458e85050b0e59c413e809c819f570c067406380c622fa067c1110b32032c1aa898d04ba1d0414982d1022e1bac7838aff019e2c043908b08819f0e3c0678b0e8527438c51d8a3f0bda2e7a12ec36904fa2c1c2f6809c822f1d0432e80cb05a244a41f380211d1204441e0803706d21b240898b11135214bc1c78aac822744a437a819d1ef63e3c3a9411186d2560413e85e30761032e06595a915c9032e1b4811104fa032a088c1170bda0444089413184e658a456a4113a1c604c201bd0e3006e044c098cbf91469044e1d983c7006e044c08bcbf917162b72089c5e701960446139811117f2570c56c4111ac522fe456a40cbab522b7a01bc3c70bce438c01b8a4514765604ae185e1147e2e7c521403786aa0ef41e385e7006e2c1c04ed581131a570c2f08b37163e2cbc32f87450c0a2254455403787d20b441aa83b3077a07a43a086eb04e600dc34487450196018c4518813104a49b417b8d2b2c9a24441bd869b0d3a0c5c0b6881d06ba1eb4659840900920eaa031c7450dfe09cc37587410cba0fa416883550ec2228486187a70f621a3c98983cd083e045c2d0809d032a1fa43f691770f36208412e82930222205442d882724da24441bd869b02da018c896411185ee0c5c695403787660ef401b898d161100de13987410cba0fa416883550ec200dc15b84090f16044441487b312220dec089816d06ba205442d926d24be0ae40989319076d0d7613986eb1a5659348e2411184e61bac2ce8817022249b215bc2730dd60fa41689599266e210c2ce881702234354695964d086a0adc0d640378dd619741f482d10ec200dc99b88430b3a205c1ae88a4806f1bac32e83e905a20d543b081e908120f5c86187a7079a129c25284a307d604440ca87e922ee00dc2208ac7056a0f8a01bc35507d20b4486183cd03d204440ca87e922ee09cc01b8b8705720f8e0b683b6806f07a408881950fd2202c3f58037056e4a4c1f1825d00ae1e721f5c2730dd61d041bd8c87105212dc90f43e383d204440ca87ed10420d021ebc2730dd61d0440988251a565934488837b02da4712067c2730dd61d0432e83e905a20d543b087030d9e21c427b95a709421c748cc882907ee4f2c3d384d512220dec07480cf114600dc0b687c516ca49b21e3c36904fb438cac091290d621b7c2f1827d033a338424a8f9a877b0ef48d883bd078e0f3e6018ae4878f2c941e38b35077a0ecc871836906aa0f3c58c861f165a34643a18b3f1dba197c47d43cfa1c62c9428387630e860da4aaf88950d0a2cfc9418ab6878f1d0c1de83b30bce438c1b491ff2bb626ac5728b2d16321d941aa8587106e346459f43bd87660da459d95c3164a0ec459a95db13562cb458c962b16190ece01e87670dea2fe47449581225200842f086290c5606740018bc31db50ec60298b3a874b063c3038893233e169a1d1cdd91bba41621cfc39f0dfa3f3c2948e9887433ac407c439f8dfa149c2968e9a873b02cc2a5439b828648e41ba8550840f126c084808e840754a4306404f87620fac0278e3880cb080c1038e2080c7018c03283b686b30d6401e439386fa1ae2150c2a100650dce0df8372872342f432890ba80ef01dc7d7411b82361dca1c7c65d0872129437482d10a0e1d941f88273071e228cb1487890f4d0e3639f868c86bb435425b82f6823f3d342e240918f1e46742c68d390c4202444db811e86b347047ef42f982c60be20dec05f071a3d8c880835d07c61c5426b935f0eda58b435e86bb29e60d643a886b90ef648ac1c890cd03060704b3781bd2cc243b40cf81ab220600c401e8b470a421e1452b878f09d63c1c833904f1fca0984b36435986ba017c1c68f6307c658b49af876d0d720e4c0a1835923c609621c9c05f071a0d747b183e303564d7c622438d871a050c1ae887929e2067c1c68393035607049af805f14322d1c3148395a176195c7f24393827e0e4c2c7889e871b0d748f1835d071a21e21c9c34b13790e361ae8397034e0e3479e81e6871b0d749af876d04b21ae21c3cbaf16550dce0e0877c862f03bc1a0405f80be0ef409f922a80bf017c5418316863b2b9c59385ed16590c5e02f835d0eda0c5c20084c3122a1ae428c876d034e1d4c53b88f909fe12d218bc05f062e042c4a64317862e1e3c894805f06ba1db418e933110f21df40d585e506ea1ae218ec31d062e1e3c894805f06ba25541b994b5072e251c4a78c19070e1df4b2c814321fe1b5c5a3801b148a257cac28d0086e70c741c6837311f255e4b2c4373821204140cf81dc863b0c5c3c7805f24560c7408483730ef90e1e0a185e486e7070492e431d80be23e43ad431786ba1db418e808f09fa0c5a18ec35d0eda13fc18bc30509e21ae2182c625116a467202fc35d00be0e4c1cb818912de0b1400c87512af20c064f5833480bf44a40c1830109320d743b68143247e241cab382dd2aae4ccc8f881bd034e0704260878514ae25c402f80ff09fe0cd44df8b4704be37ec73e8a170036004a180c49906ba067c1828301020a09540ee43058306) (ReplayFast.packedGroup 6 0xf840b9822901be170460c8db7051905ce33481732d020ff414684d9124e0a6c25a80f7087d0a6e3ca82f7071e41ea146c48b0f2a2c3211dc59302fe04f40da947d028a08ec4c0889f15920b5211dc17f028a164ca3e8229121623e4abc8336841b234c0604145839625a4a3e822b044e07340e4820d121a08ec0a28143001e338445e821d044e08acb5380671cee531a132c4cf15d9019e26a8c191f1637ec7a48e7d1b6e019a0a2c20d069251f4106823b0456089c132817f039a22f40598411028a13dc016878d09aa311a132c90d02fe07244b48569069a09940b986df0b260a6a132c4990cd108eea3e822b0f1d0836a3e822b0f1e51f40e6820d03920874113822b2d4e08ec45e8ce102860a342088264851b1af4add426592d21b7c26581e909ee04bc13289cd14b22a4c139829d051a3ffc77e8f651ca6166c57642659bd2422483a841b1cd508ee0bf945705a9083610e822b298e49ac36a84c91b1d053e2e6814e82d338d46c741478972378a082c31529e64e8cadd849b04c9008e106802281df25a41b9409f8306246201fc655007e154c3a9815513b6193424d861f0e1634e404f85750a02126c355846d006200bc0a381e9010603fc07787811e0903be64981e90ee64e3c74e83691791027e24d803f02d2051c2a981e90eae15fc7eb851b084a11ec7e8803b013e020c07f81051c9a36fc049938f06d236fc7d6804917923a749838f972d320abc077409f91fa3a741cf809e82ab1aec35e88d4825b266c19b403f807e054c0968b890ab2193401f815302aa04b467d81450eb61564118823d047623e435585a30206077a096c55b111a00fc096855900ee35ec11e864c8ab75a842acc55904aa26f22acc03f02a614dc12a855585aa23e48f7875a8a6f1d5c4af8752825b47444b3403f9e8a00fc32a8ef6807f3d140968a2d1d1634e429b9205007e120479b45378aa607a43ab85810afe3cec3a9821f0452257c2128edf1c423d047c18f36825b05fc12a894c807f154c0968a2d1e8a34e49028f370a5618ec7a4821f007e3b7a29ac4fd13850e2e197833101b209ac05b406d834201b205bc76b016e007208dc76b2aaa046c1c583930b72077a299c439252114c62db8724870f1d7c924402180420e1a12cc02104b1029601080a48923008424840c180420302293c0210d6d114e01084528a4300845064519804219aa07bc02101ed1456010890489ef008477d44f380421742278c021195d07e601081f889cf00848c644db8042466a189c0210625136601086f889ab00845a344d380424ae2268c021144113360108af2898700845b144b780422d7a25ac021182112a60108908894f008459c44a380422e62250c0211491122e0108b0a891300844c8448780422b3a242c021156911860108ac288bb00845bf445b80422dea22bc0211679111e0108ae2888b008458b444180422caa21fc02115f910f60108b40886b00845b5443180422d62217c02114c910860108b9488070084201441f80422a7a20ec021152d103e0108a7e880f00842f2440180422a121ffc02114b50fde0108a6287d700845c843e980422e121f1c02115f10f5e0108b9687a7008459143cf80422bba1e6ca692e0e14021d7c9c715b503be0778bc486cb0f4cb2f83af07ca12c425983650065058e1e68f2102c63ada1e6c1690ab10f1e11590fc877b03fc00c894c876f13f427743b382fe0724443958c802b42fc00a90b286db008459942798042466c1d541e38e9e02f2094c27906d9046e0f181e70252046a1d5c02113e90e3e0108a11168108d611a96fe85d3227c14e42b7a2c2212a13ec0210bf617d45c64087965a2abc2048ada80f30e3c70640778106021c202889f2b65008603b90e3004201e2040c96b2abd01e6acd8a2880ef01dc01095c32b3629d203bc0770dea565c5c5802114f101deacd802100f201dc13e85072b8e225443e8897232221ac2f687830b961cfc21c86a92a6e0ba4040898d126901e603b8021056e157c13e40778042566c539405180a201dc31e8078874b4564586405380a62a721c7ce4b0aba391a13ec27d14f50dee2f8874b058d0d761be875686ab06ac5d442f797362cb215bc0211501003600686430c762a9a149ccfd2c1a3f2a12ecf9d077104d60be8932826312b42da411781f62f72089c62b137e427a088cbcf1669033e67d9693059a38ca065c8d32b0e06ac2d7853c813b0684a4140978cbe1c0404b4021ab86008487183c7013a032c06781112ae2467409a8a4282230f1c06580cf21c656042f08a43160a2c746638b12819f2e2c59740cb813a0f1c01090e30196291458f8bef006d032e04e802121c61e3c8ce85e7080a244c51d8b9f147d02761e3802121c6032c04e8a45147628fcb3d8b9e81970084065915915b9032e8ff8062813b008404e915915a902761e3802122b22b7c3f88ad880c7085456a4037a9c200f2010cb8b00c60f1c01b8021007a02744be8979165e17ec5fc898d15ba232c598409d804200f401b860700c60f1c5fc95812252171c2f183e7074a2b640988ade80c70f1c01b90e3148a2e2c52195810bc60a4a01bc021007a438c1b48a4b17162cd4ae18b2507622fbc1e74021806e033c0108b350bc2576c4d581a1161a2cb458c926b17462c92010c0cf006e438c0108a430bc2576c4d581a11476))))) (q (q (q (ReplayFast.packedGroup 6 0x1ec0d7960b0eda541439a95432cbe03cc6a582d309e60a42169c4c31832033c18c4291a02a09ce20784a104e6129a137c30f2d023b4c19d41f9880e07e45628d6883f33de4b49817b9f0a33249c7409b8802172c20e4095aa0a067c208965f05ba04e43b6886d228e1c1c1a48cc080f71e54029d60b2a8654140cf94f50822597c0798acb035e04e403d85e722be2cd40bd8b2d012a292c04d8a9d03f2014a04dd60b00f6067ca7a85e722be06bc59a84112cbe54141a8954301e604e40bd8b2d012a292c04d88dd104e0b4c1f389110bd62da20bdc5e70aa617f44c080df163101ee03d88d90137582caa19505033e53d4208965f01e606bc1f3915916a2374a04ac2dd02721db4436914701be187c384843280f706bc0cf94f50822597c16e81390eda224403d956110da451c30780950e0e45542348b2c80f722440d7807b29c2025659a9185161901ee0d795432c1654140cf94f50822597c07983e705ba0f0403d9159165a0b4c04a8a3314d605ec5664095965a2b2c5258b350a4620ac448835107ce07a40fc8a9d13ba27645aa873d0ba644e43ba918306f2237c46e871f0a1a142c7e08817104e0ea41bb829104de0cccb03833d012a026c17a41f9966a0f9c0fc8a871512174cb3188df10d60674af3842d106607646e242d3875a3de20fccb3502f60eb46278b0d0d32174c2b2417b86a207e45d0407b882201ec58e919d05a501eea708b3500f605ea0d7d5432c1654140cf94f50822597c079873507ce04e4ab68365255625fc0d785c70dca0e5462e88df10d61e545868b25167657ac58c4395833e1044b2f813912fe53d439a92ab2a86582ca8280f3088a0f4c20784a10916331c2534319894610bc20f8431086a331c22d40f388220b7470986a70de622ec0d788a701e657c419d4277926e117a136c70d09265392132c319072908fe27e8c3a843b054c12241cf8dae3e4a0b4ca190c6a03620a3c169028d061e25c823a8277019c3aa4109a0663aac788903b202e08fc1b78bb881b32d846794067830e019c06c8109093225bc5f6899b0665036606c81870ea20416443871481b31d4406c858f07f61c5206cc7510e2a041c3bc859309b20414146818700ce1d4438a81070ef204ec13286f7092a43842c9810501b21e541c791bf179a237443e8b2d218e2c9206cc105087a061c03387510e2a041c3bc813b04ca1bdc24a90e1059231f4b4085931cee19a421b800b043a09b413b84b501b2073c0e9892681b30b24083877921420e5c19d873501b2333400e427784da13dc201827703a2101c83484a718ce318c2d693e7055b36cc35c4277a11641cc33984a684cb49fc8f7421d8592087414784f708063ffc0e88c6e843b0b2425a8265080e08745b984b684cb249c7819002843b074c0e890a127ce245c84c413b8ea21c5408393950ef103ae83f907b1ee63c8c73480eb04c904168ce8067820a061c25283c72d4e095c10e806704ee04ec792863f1e3e1264007808f129649ac3c78cf927460b144e683b3152609cc77e4277830e1294b5383c71a7a0fec5f6899b093904ee0338187094a095c10e83c70ea204145bb800b097a04ec24c896f08da003c0478bed19f209dc291926b27461a54156903b1cd63aec7ba92df25c650e2156cc19139a0ecc54984cb04e6235c7508f651ca604bc81f413b897a1d4438a84a5078e1de4247832708ea2ddc73b83b7030e095c0058067020a47bc1b4813b1cd642048468ebb203603ac15682f882773064a6381d10c7e399c6f290791b9a3ad2033c187094a06743a8806709322fb434a813b0a01019e25283c70f1e074c0e7819d030e095c10e96a70ea22ddc38a8e770ef20edca6384950b26019a25cca25097e12e46d3413b96ee061c09d84cf04564a8c9988714899f22f422ec10908b904ee0058b77010a0b2465183c70e1e074c2149478820b04145bb8187094a0f1c12b9505097a04ec3a8894b011a126424a88bd0b26438475883ab051a0e3c3ca84a7088258ac222413b894a5a9c1e3813b020912f625283c7030e4bd412b44a5820e04243a88714820b29a40c391ef030e0f9c25284f719ae0412252c18704ae0f9caa1449d86662ddc19a446d937a1d5424c894a88d733d44068d9088bb041c07d8f52884b1b8419a43738bbe152c2df81bf130907b60da8372804b0b6c16f80b6803f07b401281eb003d07b67728ecf03da383a20dce41192a38b213dc27b1e5d0f867a4909f03ea3f921caca1b07290ece52c862300fd0d3e2ef8a2a8627176418942ff869e4722067c0cf14590af60d58406850b120c15e415982b20382055c02901560bfc14340658bf20194142439f8116020c2c88966869b1ab43aa43378bda17cc22e43158a0e17bc32d429d99be231a14dc4a52d2107261fa81bc828b5a042c6859308d651ac0a18c2880ff1e3c60c400b828a042407d81c904aa10dca768143039606d42a181010a8a14e408380e3010a05fc26b87151ec658b400587510d720ecc96e829b00fe0e8c279803d04760a7455181ff1ee61f447b3429d82ce29040a58b5a85371c5435584d7051a1e3c77884ed2c4e00c4151860a84773d045ef8f36839343ac0a24169897a12fc8374145a8fa53840a2823b02d105ce60c8db6828b08ec6c7848f093a07344b481c9001e06d4a3e81cb028a1b7c73b8669132e) (ReplayFast.packedGroup 6 0x100c21b819b03ce0d9c12c86b88467085c01e8753045b13fc27e818912de2fb4abc95c4842f14d410b421da1b6135210bc1e91aee1e3c21b8419042e212c752821d057a088626c8a16843b212c36d86b904b213cc50b421b9bf219546e04219a02619547cc421783d21e3c20c8331086e26eca3982dd09ba25cc9b38e9101ba32340fc84e11aee085c181821301e21d4c4a1898319e2077a10bc437191a07e46bb92271d4a1d4c35c877b04b208cc0f3405f87aa017a107c20f2211084e20384d51ebd08467488338841f119c1504205840a091401e420d86ea101a0b8c6b111fd059e0b8816702da3be491f8e9e841709ec14b8e7d04163d220fec7152b762bc20fcc7051241076601181fd042238320d7c5ef084106b629182f281571bdc05588a6833f1bdc1a38a5e83231dac53e415781321bcc359808f0d060b0c3884139895a520a096c51106e504961f385df0419048e03387528243057c91f8c6a81df063c04440ed836a03ba070c5f1058d032e2ec819081370c4c04d4023841e008a062c5cb053502be04682e881570fe4065409981160262054c4b1024500160028d74811343dc1e586c31bb501d60768bd08087010c1b640738b620a52035d69319f62fcc6358381271d01760d5834e80b7177c0674059a55a106a02bd06d038e06e40ce863680a33bdc3238ef4809b103410988ed0fde1b1ca5e404b8b7a06ca024d1af1cc60dbc0fb4045830631f201ac7cf0ffe02a2013c027006a467421e4035804e46745d4927f233a2adc21b8a7d14962a041a988c31676134c2b2883d1741009e01e879508a500261fd812c800f19445ba400580920cc401a80090b0a001c0228329255a064c002805b009a48fc33380272126352482a903d1bde3af42bb95d7009641b480282bb125a34cc0558d632b1201ca013c045032648fc02483310012001c013922902ae022c04480830aae03843c9806b00a251b4329835880a3012401a8007008a0ca49568193009a3f6464b81af0aee24b40554027808a064c91f8049066200d40048585000e0ca49568005005e009c090812501c2562407f835900a2194c03a84371b8206bc70d801d053100d60048049000e01140c9803523ea009c19880e12b1203fc1ac86531a49012e02b805900ba0bb47c8400980120124003804506524ab40c9800500b601340258dbd209a37e40578c37202502be0c98007009a016c0028049008a4ab41948009009636f48268df926f20b949a7404ba08a37d49a782e505da4de480440098092001c0228329255a064c026923f066200246b5872b216100261b48193000a015c02d8dbd209a3b246fc95d7210e02bc025836107060df491481af20260bb400440afa22e4a247c48fe31afa58d2025c5731b061cca022c045009607a402b805900b6094477487f880d7067c4a8894108122662022c049032608e4194804b045a07a40038057009a411481e8f6b00d636f482683b51aae3aac02290428097064c110804d1fb201241948faf047208b402b805d00b6012c0458089043a44248738689035a3fa2025c1930442001c0268fd900920ca4069805700ba016c7d7804b053e0b0415d91191fd23e647e9834110460a12025cfaf17c243147f48fd30682207443086a3050a1a2487d8f988093012c0269027000e03146ab90250326012411c902104423e841168f6903d2335409c92f500ae016402e805b091225944ba892903b209444cc8747078a0f0c39e87f30fee1f946ea9601048e02ba09cc0c50096064c02482211f4208b47b48369009607a40c980572c6a0ed475340c58096064c0248239204208847d0822d1ed201ae3ae8941133210240ec4049809601247d0804d204e064c0358c2a8093001c0c981f92b11001e025804d000e409c27080490096195c814406b8ae648c2024c04b000e03147d040078662037c10b804d0432424c09c80491f02001ca448ba8800f01340c9923f1d86001c02b805925123f640f781d909522404481806b11e60f0c1e2874f0d7d08660c9821926ae439c918875a843313942708193243615cc10c802d28264dec3ad421989c2064c2b99489042e48a45d48072842f459c24487951331076602b805903de07620fcc02724510766890917d04a1067e1989512818b3f340c940498272064c062818d045a067c202804912fa23dc24482170fde455c4ae85d32271067e0cf8193045a04e409082191e2e076498f81f9038e19120fcc0a7024208b41ee8465222d07660c9813902423c5c025804d204e00d40ec836b07ba097c80481bf009a41747618bcb06e224a20ecc4eb033f064c116813904323c5c3b6800700ae016c025804d09c213748138fd906520cb48b3923f066200d492d8ec321264174699900904360dc4b4e893b081a4c6a09cc19f1256076409c90d9032608b40cf948912a223dc205899883b304e40c99593033e013484984e10ae601ca09cc19301be04e20d7c05700b201746e08faf194e3edc7cc419f832608e409c81930096013486c966f04320cc48168fa1204e138432990288273445c396963281e70ec459a409592361d5a03dc19f02721044aa19505035e025403d81d303b246740fc407b8822067ca7a8095035e1cd4b2f95052a860b743b6807b060a06747bc826f0ea62234b838db3084e29b4199407b8822067ca7a919d012a)) (q (ReplayFast.packedGroup 6 0x10aa02cc1ab007700ec039875680a32b541f18439079d00ee8ac878f0c26186c9ab803d0c2e01cc02585990ed246744618051133a26f429883bb0ea6437c681834b10321a64054802514ee00ec5bb81010c1602ec2d68059039602c403c8b030b0e13645374079842a01e42ea80ad14de0fb42c38a4081630eac580807981d6051c7b84059a1420f9c02c8b01030e2ab40a5820280b301e402c864b0a5a381203cc079016214a479b8f7f03fe39d2058cf351ce607fc7be40799c063a140ff8e8e80b329bc2958e8b1c0e07fc749403b80e61e3c309861b0c2e467402887530a621da402588c321be267468180a9004a29dc4de8059007600941d0833101a2077405b8787071209aa02cc38101621ae2028d357079a29a475890fd0aaa060402c403b819601c4461919d0f1e186c01e861300e6012c0b79133003e014461080551e3600f402a95631906215c01d817f022a36241548079049e09344574079855201e407488af0b12052477a41158ed21c244ad405580aa31c466d81ff022905be3c786170c36184c039815d02de50744ed416f8f1e184c30d815d02be01cc016919d142a185c610875b233a1da4a0e835b0e0e2f52065c78f0c36184c0398769019610543ad815f0d7a1aac01682a281971e3c30d803d00e601442d680730ed21d5c35c888d1b6502ee3b4899d055a1d5a058c5ad13b5008e0118250815b121422b844101621112039c04b2ade55c4ac190eb0ed2493c0398715015a1b048e186b90c16099c1ad40ad809655bc8759571249e01cc38a869905aa060c1c28e5f0f1e560c8ce80e313c23ac420988c3007a10142f3947d19c216143b480590176112c1f3860b255a077c2e385ad0d720d44056820302de2c041e98b2101962c3a0b7c50504d22b540b78b0715521cfc44542698a0a085422a8ab32bde129a101cb1b16062ca4b1b8440815b02b40bfc17f163502b60568b0116425a3c58740ad84060bc405688890e7621d40924203956610e455440ad8a0a0bc43a78889110a464436590d680b300f4060840300b20772039c04b2ade467487584132b0651f43c78769064601cc38388f914da24bc0c184b30b5e04f2039c04b2ade1e3c46195712b0643aca3e803d285e493c8ce80e308263ac44f0832b015a0c443b487551cbe5c1c35c8a4d06a201cc1d6919d080a230c6388c8308360eac555817f05e220c4939417f960610e459440e38d5601c41938714815b1b042d6876e8097230c025405194ce193c533864700a2392c0ff8f5c80971e3c05680e302fe16ec0258769103104962208457088a2314245404b809602b407185df02fe06a410181e70cf6049405c4203809602b4071817f0356100a0fec1fd0806312a0fec2fb05fa079a0e1c403180905fe2ef851129061b5425984b1027a1dfc2a7413d83be0c24a9140e38f1e186c30980ad0a22177c5b3947f241e4ccc2a780e3026f06e40de40e3a9061b54258933518f61dfa057c03d03ce4ab48d740ad81c602b434b804b035614443b48c28815b012c07181370356050409e8769015a1b6c1348367015e29b466040ad81c606fc02581250bbe02b4487962515ea02e209bc5bb0f1d038e487803d027a177cb1280ad00961da4a41926b12921b5430994ed024a04dc071841b03aa1b6c1e88263016a100a09bc03d06ca080c3fe840304ee2d12071c6d504ee07ea056c17f036a243ca4188872662135a025c5110e4a520c0a1804b0a22153c2d8878e8097144439294830a221c943b486b904ea038c1af83690a46012c36886f7015a29b453b96610f1e46742d88ff1028648bc3a883990372070c6dd846b0d7a5a041518e51026e0a7c32b82a71d2a07f47d3429f9ca236ec7958657053e3a5c7d881fd88f2444a09bcdbb026e0a7c7d941378c9e3b12071c61326aa1504a6440ad835214448ce878f0b621da435c836106be00cc221814317b61d544a58a4d069607f40f3404b8ed2144435c836106be1b5c05680330886012cab894e4809702b436b85110ed21ae41af83610e4a1efc1b485232b06206401e804b2cc2177c0a1922f288a1d441cc81b903861af48ce80b30b2a2f544ad80e3077a36ec09b829f04ba193c72e425d856a097214fcb9307722a5441c8d971d2a207c18b41379b76380409b87d3103e0a7c5c983411f450a7e72b864f0cb20d0214dc0df0491013e027803c822f23e43aa404f840a045c0274299a1925154275429784ea13aa14ad0fd0ead0a4610295bd07c9082620c820483f7358c26b41d9880613dc836402383b2008a0b2cb1502c9008e0118e1703f63bb2027c209009d0a1601e8a190c5209461288bf484f7255ca18426f8c5213542038a1683e71bdc6008eb0837b1c5421b877b0d561af4b16875109ae3d8c1c2947d1b1e002c18f81bb08520bfc27680bb0d6a06f43c781f30c4e06ac36d938514a506f6291862d01b20c3400d8515209e419c84491351d9506ce31691c3014e0cc475890eb244e06cc0de83d9051e1b8c13589428367029c60e81b282cf059c6b78fb884bf10140f4802684b307a406c862d048e094650f8846848f07a431680d917e908ce0d08406842f08342a6419b842e00f42088217007a188c94c82330e16257c364819b2b6a10dc4f5881925de070c886419b842e00f4311823312be1b2427f84fd11fa1c2c94c8af10a6a) (q (ReplayFast.packedGroup 6 0xc1400a80650136355cb4080b705ba00f43b680af1096069c2118d3f00be29dc1e6875a816f0484063802f1ae2022c05b88a6815f005402483050136324469f409b80ca0124182878f002a17fc04d854d136e152204dc78f007a1db41ba877d07ce0f5404d80af109614fc06b81f90ea5035e06e803681374d5c3ab406580920c143c7803d002a1db404d895301ae2bd4032409b860a1e3c0848d572d0200f404d8023040a053c16e91c7010a0ccc15181ed026e152a04dc03d0cce026a06bc049002a0c143c780d680cb268412c4049802a4564314806500920426084895306ea07b42a84109829a1532024c065002a01248ac8629021205040a6d23f03da08120a0c76d0a9605040e4814c82830a440d38140829b1b840a68296828304dc14881a306d630cc275413785c20d8c9264109802a01248ac862901af0dd432240658092456431480d700c903762a881d51b6d035e06b834b0f75019609480150092456431480652c061d6435586b10d764d0447c91490532050406e833104221532032c04922b218a400a81c9169e22342aa97070532050410b85508093456401e80150c520194024870b0eb64d5c0cd8022809301943148523007a00540848137109638740cd83d503da398c02490cb03ed04de3b689a0821318a401e82850137445c0f84065802a30043828752802b019400a919d00f600f408485950b2648c43148a19009e068c0d3809b050a227c09b8c01003225646b19473039e13cc4a18cf107c104de06b82d4821301ec708807b002a0424a18803d233a18a450c82bd09aa0f82084c07b002a48c48ce86290409005603d8014816726541b6409ba666221ca3f87ba802b03c4032813709fe13f404d803d025202cc00a859709aa060c0be8f5f07aa301200ac0b300ca04dc3c78a1909fe026c26581290b2a056491888f912b2066c19884f3205e098400a40b380ca04dc3c78a1909fe13f404d803d0252101c29185950a8602cc2a0923111f2227c73882a50d5e066c0c988d702ce0fcc0ac833112b2058c1ea8109115e05bc2418477216905be83a905b226a3b020b1c19317ae0c2c457847d090642920acd231007a058c425413780ca04a45a780f10f1e182401b8a19026e05646db84070b2a012c0b7415981f257447a9413784ea5a0414c409b813603c68ac86288137019422e947c80cb04a403d803d02b21654918830500fe04dc0bb817f110e268c033933328fe002c38a962d09ae580c355934125ee0b8c078809b00ca074c2a0931d128505fe094807b02b20c1403f813702ee48c42c9803d10960cac956946d06161c541f9875102ce34bc1988c43238905de3c7876d03460f6c0b1832b2996470c57a833103f61c54b16808500e24bdc0d9416387b60f5491885930b2a00f40b181c9235e227c70e833513d651ec5c787d11cc505be44f871482c7221c99981bc826f0564182807b2462165401e804f02c6008c4439333026d058e03d9231060a1e3c027807f007a532c57a825f14ba195c7e5415980f600f40b1919d0c5e43ac708814f286205f40ac81f082c701ec918807b1c22072487583050252058c0d183d52a06101c6024163842600f20a7c20523860a120a4cdb7006d02be01e80af07aa0ada04dc0370b8e355404d412980f604a20a3c6810dbd04be492923a80c713dc2cc812f0f1e4674a7085e7080a00f40778062828b0d244ab412f95ca26645408a4b167603cc0d6923c825b5864096412b888246a41b641158882161c1e9403789160a3401b8115161a04ac56a8035160a053c60b8a3a825704541d24129868e0fe43b6881925de0b5c0f983008233177c288876b0d5605143a941158f2a122a07ecec72b9103ae249854c81d3034c12140d1870a165a00fc03d109616bca2090ef08fe00d427a858512ae18b426584ed08a2123c1079133003e0aac27d87ad09761f1432b8dad1b7250d46c640cb87a20cbc19880dd025609ac01940bb8ed629541c482450716090a05bc6f3089102c601e84d1035d02b61579712811303d417c4079889a2d242e1406187ea169202cc6ab2d02137c38a403b80b200ec31180590f1e179cab88061007a063c8ce840500e61734044407387da305c51940598c4650a48ce878f0bce00f420295710ed22c0c039805908c101ce01e919d080a04641f68c17148101661ab80fd053a01641ff40618076121202cc2cf033d012e4e086bb113d00ee2848623007a063c3c785e7233a10141ab85ab105a221493993390c0100d68ce80790f1e186c01a803b0b7601cc3b492a112b61c1c3ad403580f200ec3c781b90c260d0c02581b500b216c430b861b00e600d46bb84d9233a230c5ed8715267e030435592f702ed00d603c803b0f1e06dc0dc861b009601642d886170c2601cc056919d006a2f6c0604035880a532c1a196cf036a063401e8bdb025e33946cc82ef00c200d462a82eb145100d601a83ae80c339848188dd71fe6377cb8a403582c61d6c34c86ab25ee00d481a8ea9207231e478640359bbe22bc8e2834104ba0184240847b06ae206c09480211ff23acc33a8529006902b603c803b037206dc934407980b21e3c01d85bb0b72185c309804b0ed206a405688c300f2206420140ad8076012c039878f0c2616e42d88059035216ec30b8769118601e406088ac80f3267400e8d0321be) (ReplayFast.packedGroup 6 0x1e94b2083d2808700d460b402b80561e3c30e803a805700d465c88c30f1e46742f3840500761d7401e9159182e2b2c0158043163a2b7452191a51561010e0778ad717562b62015c03519724674202803b0eba00f401588c322b2305c3c7899d0bce1da45de83ab0ee2010c47180730b52291a021c50715961d7c56b8adf15422b8451a953b0cba1d3404b88970f4a1ca4173859d06a219dc36c92128057230c5469159006a32e401d875d007a230c01a8783182e018c0158a43231e2ac201cc1c917b61eda015c03515b9007e01e8023286207c2001c01f28e650bc01b8385246200ec0158ce10b2e060c01c8419035602acaab80f9051e077c0ee85c707ce000c27485ad0152032a001c5852c66140c06380bb000500e601d8015083100ae01d801f28e650bc01b9231007200ac0d58418805748c401e8c83018e000c21c91be803f0cac0218b4f285e00ec918803d003a3384875803901c612b49c084ed008a123c2378dbb005600bc01880510dee5aa4a918ea3014a489c638856b027a007c6414051886e2f52021c03b086e48c438489bb007212b44ad403984de00f2008c0390c060044100858a8073336401c804303de15f2021c16b0976368a01cc1f503d6357a008cfc31b6a12ec7e2400f8006003c25686192d0a165c6c7817d01be5782007c01128e6004400786f70992363c172800309aa101c01b81e900760074a1780df24ce101401c843920b241040cb8fd08073128c3ee83ea801f0044001840719c2037c01c80430dbe58b4a96949912d2003c01780312d0224f40ef823723d1010e25084d5080e00dca178043094e10e46f8904105da401a021c28921da0b6cae240398022000c203801521d6338401d80c3014200a416f95c505465a0423180451e26363c0e1899d0d91004600190eb19c200ec00883470072030c4c98f13095e46ca01cd0eb00760d1c06180a1005612bc01c832700e2589c8d98437014500e606f8249048200e400791b28023000c26a8407003a010c00886df128e12548b2952d293225a400b802b2bd204f411b89eb00d9004600184070086135400e801100a20c84036c07d090901460088003068e010c00e833f00064cb487680db285e037c26a8407006e00548758ce1007600741d18927047601440368a2f1b2a0a2c1b684a705621aa2036c21f1179014606f801d04920904005803903ca46cc20184ab00dd010e06f90eb19c205f44c98f1311f20ff2008cce100060c8c06d80431326000c193807119c20c8c202942f01be13542038037002a00ec021800f013e1c2c0f3813d086e0f9c0c682370e46004421c80510945004673a8ebf1e6e3f4485690a32156039c0084051806e10e402883e911320faa021c32700e20c8c06f84070086165c6c79149030608d409e404381be1aec24783fc800700dc708803d19c200ec00e80430de61b7c4a3849522ca54b44b4859702fa01b4001840709aa18a464e8f5e8007007467080430de6251c36f916512d201b424a859702fa00ec01e827d1c221dac5d484190106000c3fe84e70baa1162041c03d00423cc2036c76d002a1f7c5e58dc90da1010e01d803d04fa1614a1784a708721ba403680430fbe555c26c844104e614144da406d888e00f439f865d08822edc2424043880e135431490aa803b1d440c484c10e2a47bc3a8806d0312130444786df21d6397c38a803b018e101c1648c7d01520224047843700ce00740418042803b16cc0d4801c8177031c37691bf0e76556462e40898e2a19a40c482c918fa10dc2e381d703b63c0c05d8089017e25148f740899e0600dc0c482c918fa5a04047803b01f202246d9833b080a03743ca8b2d156e2b941c78cb481130624882406d831203444b787511cee022401b8437111e00ec0708e5f091e023c03680f102d236da078c06d00ce046c46d81fc80db019c03681a111b6077a070c88f12de1d4473b80890312165c01d896f006e123c8d9862502e502260478088817739dc334897301f20ff2047c18900ce02ea044c96f00ce1d4408182c90312023c24a8c7d0b0a040c1648437011e0efc52a939106d2099401d80c70dbe3c0cb40803708ea040c73b80f9014213b49ca86250dca170c28180891c6202e41c7879501bb037422b4089818e07841f38088818f28e41e94089806e031c0448ae10eca0384293848716ba0f5a070d1bf2c6e10e43378eff136a3afc85380f505660be2044c0dd237e58dc21c866f1dfe1a7475f8089214d0376293844501af038422040c78baa00da05dc1c923dd020e1df8a5507260df42d680bb0411010e72f803b086e019c3a881dd11b604740e485ad14aa4394104403ba33a010c3c78035082e189c01d89bd0ea6020c025403b806a456460b878f0c4e00dc10a803b01ae230c0638b1d01ba176c46e887d164e431c59740dd806a0db206bcbbd06d9031e2ca85931389010e3c788c3006a1da40638623006e456410a8c170076100c27b80d701ba010c58e40dd8b2a164c44f804b19821c54abc8755057e138c19a40d781ae5b3c68a875681af00f46bc84e313421d4c20d87051199031e3c78035082e189a05bc6ab00e2010415f8754815f1aacb409363091a5392003c00713a5026e0e996ac80cb005414a805f81e2012426a878f1432005402f8655080e3f9202fc78f1432101c85e40498092)))) (q (q (ReplayFast.packedGroup 6 0x2ada038c02b0c490196015862880c300ac315405f80562b9202bc02b165901460158b18809f00ac21f4045805610f2021c02b150100c60158a4a803700ac59d40139cf61954727400d800a002c00c8d3f005a1aec9cb87050d561af4a398007283a56ac069800d068a004c4f5966105b60cd2009c02b086e004c1cd840712665782009c21b080613dc10c801b13ee02b4735400d81a651cc69f84372ac64e94a2a8547005e00c440c8289043607a40ad82a301d2071c00d80131c46393c7048075001900b63a980198056002c0038005086e00b40278c19002a015c2ca83750b26150401b86df003201c435580b7026a01144f59391149a03a41a58043038a1014066801b00560e3c520899514850066015800500ae150436f859306ea1654016804f002a30640058007086e0c4444f801900a21c549c8924f272e20fc20184f7010a0bbc066405191f21ae4069813506ce049c0744019805616541ba8593113e00642a08543086e1d5447c86b90896034c1af8361066a109416f8942803310dc3a880510e2a55e435c83bb0032465202bc02d080e0012027c02d000a1634203402d8016001c21b81a125f200b4292858f033a25dc12587bd01821d446918095272e0772016c02b000e4be4b0d81a1003a1d5400590eb11f205f4af082050662001434c86652a5a1b7c01b85850b8e439408f85030bee00ac62180c708aa2aca011c7950969007e20380eb0a01002e005800780560014030802303a606ec0278057000e041c01680650831001e00280230376007c030804f000e5b3c38a8f630d5601a404d8d7f0c15001e015801f004600140e981cd03760744030804f00ae26fca3f832b16ee001a02bc02b0f7a1062011c061003e00f40028d3f00be015c011804f1256471c0e381c123861c547b1962d1a46021417f87511846030202bc02b000a017c2ef8061007a015c03f884a80af00ac002805f006e177c00f8d3f0b0a00f42e38437255a0cac26b962d00d2555c15e853d123607742e28915018e0f9c28180bb00ad01a6015841880bf00ac0308005080e4bf402f8419007a10dc011804f014e01a2030c43700c205e44684061803e34fc21b872a803f007c0308499266606749cb8081247e45140ee408180c21264a368005003e06742c69333007a212c01191af0056101c15e851704e20302030c01f00c200a669e802880c3507421b88d0808333244a64029911a33aa00fc9ad00560104002941d0052007c01e80611096096403fc2bd0831018607f894c808300ac014803d000a177c4d6805f0832008c57a804e805350740ae401fa6661264a36801f000a586c01593330bbe01fa002c00500521934132849928da0104918806080ff017c20c4061805600f450b884b0c9a007c20c81ab09e501060148265000a193424c946d007a16340ce8221247e4e5c0f34029800a00a46bb93330ead00a60158041000a5b3c014871509ae58b486e89bf0072163418f90df02910106002843700821cc49ae40418056001406c8041135a00e4015803d002a51fc20c84f304150106015800501b200a44d6871509ae1aec8d38d8f00730e443258647217100b608389b1241e25ea014c02b000a2a2c00280390f1a00a401691310082057c030802b007a017403f84191752091a020c02b03320d5402040618056031c01e815f00ae175c3ca8f49165a052c55b405780561104222843d090a045418d40418056539c0cc810f0356030420c805680730014020802b019e1354063803d01021e5401c81131752018404440398056106401c8089918603ca040c02b06da111421e8453010101fe950920f0ead010602084f3005610dc00289a1007a02247a48d5708e6008436f80710d5646fc4f58d00808300ac063804108a2135403f8795165a2cd458c8ab70b0e078a03fc02b022a11041b68445087a1d1c05e40418056031c26d8088800b0014132800b84a6095447c808e800b001400586bb183d002e00292f903d24e5c280808504aa19342c6807f09e619342c68fe51bf6002c044804108e10226015968121660bdc3ca84f08017148c1b4814320923b2a002c02b03d2022426a800523a24e5c2808255021603fc3268cc51e0e37ec8278e7d211e4222002c26504a6095416a88f9000a1d6c1fd89bd2e0d0016132825304aa23e416a8089028a00ac132806709aa00dc03f8597001642ec85f9067018e11d424784951eaa39c427c82b902da001429990aa811f048c3aa4089834222e42e086d501124e5413284d71cee0b2c46a4089ac3614dc3264083896604f4183407d80fa00dc01585d9247a236444888df10d6167437781e90f2a2c644cc95e7085a1b7c59d813324da031c179869915ca5a4c02e8b2d2c762cd203ec07303d201f40158419068e343489795c9255a02d4893959521f501f6094807380561e54525406f8ed61bcc13f86d080db163491740638b1a334c69c8a9904ea08f42bf405194d21c54116924e8087010c2ca8593113e0114ad980d3270e31a2022c94b022d010e44689bd069656ca01dc1a10c320b6201ac6f71a0a262447c8160805700ac048803a8057010ca70802b090a456401a803d00560db4015849106ae1e3c2f388c3006a13340c7804504f213dc1d59261133a141c18a889505a204bc1fb4045831e0d5c8ce84050f1e179c01583c9108a) (ReplayFast.packedGroup 6 0xd621b8bc0805f0134010840f00020db4011803b016200f401b84f300aa16340ce8035005e0f4c203908918ea129a02ac36d008a110400a852113290136000836d004602c4032804d0b1a230c1e984a723f200da026c023000200ec010804d010a13fc68284a1118609cc147900b1ab2192c7ca9011020e04040e982ea809b008c026805d086e1052026c02300020194026836d007602c401e84371186129c03084df09d2276c0b2805509ce02545f940619e7200dc5cf83d280bb008c000806506da00f44618cfb094e0f4c5d28036809b008c14a40358b2200d2011c02300ba00640108001008a0db420784850bda1b141a983d31a3e115c477804d11cd008e011844080bb0064010800100360db401280cf19f65a4c4db817a804b031c02288eb0b921e9428c4023806e000402280b3003301ec00c4021804207240228023008a00041b685ed0042072422388eb0f4a009400d84450e06557c242964307a61d241ab88e7028633ec41787171f090096022800106da17b401081c9088e009468f839f08ae00d446184850cbe1d1447784a1094e0d5c0a888e711ca38a41d5804d905e0e9a012c36d008a23ac3d2812b006d0086010802504b64cc4082403b80c20012012c02104aa094c09d894c80430554000836d008a00f4b67803b080a23ac3d28021040e257c01b813f1796391422340218042009409f8185179601a201dc03d00020db4022804d11d61e9401d83df088e391401b404d808a49fc290403b831a031401b402584ae221c22e80fb0a7601942ba80a08043001400d8061073e095447c401d8ea600743aa4013ac2e147439a8619034255fc256852500761dac0479381004a5a0c39b806f15a20cd44c590ed00d65102007c75b0b265392003c05b000a020404e86d50342177c007922f00ce001a007d707079a004ca7240078bbe050c9178751010500060008045081e001c1e98021095a01342208115001e14144468457090a1bfc665803d0c3203544de404d8a2e581448a959321b218444d380a100320d7c1b08293035245142bd4021800e0f4c01b8001081e01140028445133a1c0c22b865f0e8a035c28b9557134e02842428447007a491c47495a703221282003c001081e011403685df0882269400c8007088a046409288772b7d001e000840f0bbe26942238511090a0d5c00c806d088248bc0229401027200f49188069031a0084026864f1e5d00060008007088e0da40608071008a177c06784410be612140a880b708ad000601b807105ca0da4003840301820004223804507a6017428b802f094e0fc466388a3088a430cb0b959f007901761e9874305a2011422085050a5e1212003c485035601c41728369006e017425386f30dbe1ac401784c7000e04e41364007808a115c37f844107a6001c08a8eeb036200f202ec071006e017445188a910de220404383d3218e331c22096050889021e0d5805b0272520c36a808680bb01c493683f10d320f4cb49807b00b9021e057812480e301c4250803b000a00ec37b8eb1068e4e4407e849b272e31a4784878080e31dac25080ab00d229f2035c1db03ae0e5a027c54d01221542025c64d13b6019438285b90261011e21b89470dbe1ac45a793910eb6373c29a80c8805f10dc35889470de65a4c0a3875504c60dfca0a8286805334144de401f8b1a006c2ca8034803701c4002400d8b8e0872004c0090376094c12a88f9044e088c1158005001a39dc2774009880e032c00d96230012007ca2b840704aa032c00d96230b26019c129834d04a6227c511401f84a6095447c80051cee45a200dc25304aa23e40048407003600a400f88d5092632dc002401f811a101c2a0801f089200bc004801b0376094c0ad829b0009007e203825304aa23e406581cd0502251c1418b6d003e055a014c8f904ea43248628e2b05061a9a00dc1cd04aa094c47c858d28221b7454c94c50eb20b14862400984aa094c203800911f25a4a004c4070a4600dc112822900f607340dd81d303a201c42659269001200a401687950185002603d801904a609540e9807b0bce08a4203807103a249a401b80ad010e46143d288e10046012c06187552cc6002404c801a805b01140598440805339947578de11e323dbc072943525c64b7a00cc4b50136013a009c751059a1aec00289db11aa0202006c00d09fe094c47c813a801b094c27f88f90536066c3ad400b8a860734102819b0ead001e1e9844508ae027c06b4005886e0014003800b003234fc006802902a6474444f8501005a021406986ab23d201ac1178407119e4d52006c00700f6025c00580191a7e10dc0068709068e1c2c02380a30436002c00c80130eb634fc00381e9000a024c5b787c3283a09b41e687e7014e101c11985992bc2056c086819519d23e22023c019001634fc21b800d0e161d6c38480470656127c1498037283a09b436f91ef014e34fc27a8087018e008c901801a805700ac05d40c78056031a066c02b025902c601580b0819700ac106405d80560172061c02b071d02fe01585be817b00ac59a40b5805603b2043c02b010d02b60158110815300ac0f640a780560e6a052c02b063902860158270813f00ac293409b805603da04bc02b0bed02560158ea4812300ac1ba408f80564a62044c02b237d0206015862c80ff00ac59f40758056)) (q (ReplayFast.packedGroup 5 0x1e54063800d0fbe5814aab803100ae010c2c3850507de00ac37988a6801b000400480030bbe031c39d8795001a00f400584ad0ed6017c40c8031231e01d2006c009095a01ecb0b81a10c32149428e851f01be5a0c4c08013016d000e00490db0002002c00680030022362c28881a1007a06a40d5920d2462153c0da81bf02860304a8494af017100460048003034206ac0c684ad0ed6206401b80010f2a031c02f80310876101401340038012436c09c813100061c1400e4003801255fc86d80bf0e6a00f4098954b0272003401b84ad0ed6005438386bb00b226847f684ed0eee0e845ee80110006012a00ac00921b604e400e400d8012003409c81310de601e2006c00921b602d40d0800d06920d2c00a80170de61c1c13a8cb70b720e74227942f0116095c4ed4017895a1dac4cf83252ce61a5a00ac00d06960d2400481a1007a06ac256876b0002002c27e87091376256c00a844f128e011c13d801708b1003600481a50352003400c8f9f133e00ca00cc4fd001206840d594e728de0054a39844e802b13fc01e800921b6000400580cd246251f40348458801b002486d80b50e2a1c4c52784970de63e7c3bb844f0a261af41ce400b8bb200da004c4f3001610dc0068005003600ec2c68bf3019e33ec2879693111a00244db82cd00c61aec7c28f0b008208c41ae807703ba4e5c5f4400d806e002c00680010f2a015c03a874f017a142405291a9112a1e943d188e10ac601fc00c801f0b2a164c00a80c3179a022444f947280330034000879500ae46a444a87a300ea225c4358509070e010c0a180190c0200f43d288e1009e00a421691cd09ea2d3c029808901862f3200cc5850ca21a1c027400d886e16340678cfb0a1e230c4db804f153209d430f84c4801700043ca80c7017a230c044838d006d000e00180808003008c000802f0042003408a8001008a008c0178021001a0cdc2c2800b0c9a14dc01c400b8042008c2c2802f0002002469f8005047e003400c82930016013c012823911fe05c4a3981750eb5009627f819b0eb6062c47c400b876a02a4005400d800a161469c800d019e26dc54c400d8b0a0034203803e8043008c2c28001005a006c017801900420094067850f19f600244db83cd00c62fa2016c02f006e000400c861f005900960178019000200941b6402f886e008c2c2802f118600d4067850f178626e201ac001007600bc4618037001a0db4253838d07a500be01181150002019401d80230b0a00bc024845d052900be022803d004200040588453086e01a453e81d8804700040228023007a02c41b6804d005e00dc27990bd080e00d422084531329) (q (ReplayFast.packedGroup 2 0x240018005000e020402d80c70e76175c28b803d0f2a555c050805f00ea463c0c88072800f001c06380010f2a000c00280090c2a015c028803706f658ac03f80890de602ba003c0010f2a000c00280090c2a015c0d080512906001c01b86d5001e02bc34c968f00fd000e00480030bbe00dc000800b095a) (ReplayFast.packedGroup 0 0x100061e54003803d000a01f402140058002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35132 : (runProg 6 (evenMask 217) (s35132,get4 s35132 0) p35132).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3922 := (m.poolC true [31] [1, 2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 38] [2] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6012 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6060 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6064 := (m.poolC false [6, 29] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 45] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 45] [60] 0 1 (by decide))
  have Z6437 := (m.poolC false [18, 46] [48] 0 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 45] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 45] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h32 h48 h64 h78 h87 h91 h96 h102 h112 h120 h122 h123 h124
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u23 := (R u87 Z1129 87)
  have u53 := Z2719
  have u117 := Z2720
  have u119 := (R u120 (R u117 (R u87 Z2836 87) 117) 120)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s35132 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3491,Z7528,(R u1 Z4 1)⟩,⟨Z717,(R (R Z4983 u32 32) u96 96),Z717,Z717⟩,⟨(R u78 Z1546 78),Z6112,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2414,Z6890,Z2414,Z2414⟩⟩,⟨⟨(R u68 Z167 68),Z3713,Z7756,(R u68 Z167 68)⟩,⟨Z903,(R (R Z5351 u32 32) u96 96),Z903,Z903⟩,⟨(R u4 Z1833 4),Z6318,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R Z2607 u122 122),Z7042,(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨(R u68 Z371 68),Z4087,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1108,(R (R (R Z5588 u32 32) u96 96) u102 102),Z1108,Z1108⟩,⟨(R (R Z2078 u102 102) u112 112),Z6508,(R (R Z2078 u102 102) u112 112),(R (R Z2078 u102 102) u112 112)⟩,⟨(R u53 Z2818 53),Z7212,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4445 u32 32) u96 96),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1317,Z5795,Z1317,Z1317⟩,⟨(R Z2240 u123 123),Z6678,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨(R Z3209 u122 122),Z7380,(R Z3209 u122 122),(R Z3209 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3550,Z7602,(R u65 Z25 65)⟩,⟨Z736,Z5034,Z736,Z736⟩,⟨(R u65 Z1689 65),Z6158,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2446,Z6913,Z2446,Z2446⟩⟩,⟨⟨(R u65 Z206 65),Z3763,Z7792,(R u65 Z206 65)⟩,⟨(R u87 Z956 87),(R (R (R Z5418 u32 32) u91 91) u96 96),(R u87 Z956 87),(R u87 Z956 87)⟩,⟨(R u53 Z1874 53),Z6361,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R Z2690 u60 60),Z7085,(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨(R u65 Z424 65),Z4186,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u87 Z1156 87),(R (R Z5612 u32 32) u96 96),(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨Z2131,Z6545,Z2131,Z2131⟩,⟨(R u57 Z2922 57),Z7252,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u78 Z629 78),(R Z4480 u102 102),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1349,Z5958,Z1349,Z1349⟩,⟨Z2313,Z6754,Z2313,Z2313⟩,⟨Z3327,Z7420,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3593,Z7663,(R u68 (R u65 Z64 65) 68)⟩,⟨Z752,(R (R Z5118 u32 32) u96 96),Z752,Z752⟩,⟨Z1738,Z6213,Z1738,Z1738⟩,⟨(R u48 Z2463 48),Z6936,(R u48 Z2463 48),(R u48 Z2463 48)⟩⟩,⟨⟨(R u78 Z268 78),Z3808,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R u68 Z1006 68),(R Z5472 u91 91),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1945,Z6412,Z1945,Z1945⟩,⟨(R u53 Z2724 53),Z7149,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u78 Z479 78),(R (R (R Z4319 u32 32) u91 91) u96 96),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R (R (R Z1207 u23 23) u32 32) u56 56),(R (R Z5652 u32 32) u96 96),(R (R (R Z1207 u23 23) u32 32) u56 56),(R (R (R Z1207 u23 23) u32 32) u56 56)⟩,⟨Z2173,Z6580,Z2173,Z2173⟩,⟨(R u57 Z2955 57),Z7279,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u78 Z685 78),Z4584,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1447,Z6012,Z1447,Z1447⟩,⟨Z2345,Z6790,Z2345,Z2345⟩,⟨Z3382,Z7450,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3645,Z7719,(R u4 Z151 4)⟩,⟨(R u65 Z843 65),Z5171,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1791,Z6278,Z1791,Z1791⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6982,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨Z329,Z3878,Z329,Z329⟩,⟨(R u117 Z1067 117),(R (R Z5516 u32 32) u96 96),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2010,Z6458,Z2010,Z2010⟩,⟨(R u117 Z2751 117),Z7185,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z546,(R (R Z4425 u32 32) u96 96),Z546,Z546⟩,⟨(R u121 Z1271 121),Z5724,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2207,Z6634,Z2207,Z2207⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7304,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u78 Z701 78),Z4704,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨Z1497,Z6058,Z1497,Z1497⟩,⟨(R u78 Z2384 78),Z6839,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3428,Z7479,Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3500,Z7549,(R u1 Z10 1)⟩,⟨Z721,(R (R Z4990 u32 32) u96 96),Z721,Z721⟩,⟨Z1566,Z6126,Z1566,Z1566⟩,⟨Z2418,Z6898,Z2418,Z2418⟩⟩,⟨⟨(R u68 Z171 68),Z3721,Z7763,(R u68 Z171 68)⟩,⟨Z913,Z5372,Z913,Z913⟩,⟨(R u4 Z1838 4),Z6326,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2613,Z7048,Z2613,Z2613⟩⟩,⟨⟨(R u68 Z378 68),Z4115,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1116,(R (R (R Z5593 u32 32) u96 96) u102 102),Z1116,Z1116⟩,⟨(R u57 Z2095 57),Z6520,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u120 Z2901 120),Z7224,(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4450 u32 32) u96 96),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1325,Z5809,Z1325,Z1325⟩,⟨(R u48 Z2249 48),Z6692,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3228,Z7389,Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3568,Z7620,(R u65 Z29 65)⟩,⟨Z740,(R (R Z5075 u32 32) u96 96),Z740,Z740⟩,⟨(R u65 Z1700 65),Z6176,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2450 u112 112),Z6920,(R Z2450 u112 112),(R Z2450 u112 112)⟩⟩,⟨⟨(R u65 Z213 65),Z3782,Z7805,(R u65 Z213 65)⟩,⟨(R u4 Z976 4),(R (R (R (R Z5431 u32 32) u91 91) u96 96) u102 102),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u53 Z1885 53),Z6370,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u124 Z2694 124),Z7108,(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4263 u32 32) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u87 Z1161 87),(R (R Z5619 u32 32) u96 96),(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨Z2149,Z6550,Z2149,Z2149⟩,⟨(R u57 Z2929 57),Z7257,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u78 Z634 78),(R Z4508 u102 102),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1365,Z5972,Z1365,Z1365⟩,⟨Z2320,Z6760,Z2320,Z2320⟩,⟨Z3351,Z7428,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3601,Z7674,(R u4 (R u1 Z90 1) 4)⟩,⟨Z757,(R (R Z5125 u32 32) u96 96),Z757,Z757⟩,⟨(R Z1761 u102 102),Z6222,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u48 Z2467 48),Z6940,(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨Z303,Z3835,Z303,Z303⟩,⟨(R u68 Z1013 68),(R Z5487 u91 91),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1950,Z6424,Z1950,Z1950⟩,⟨(R u53 Z2731 53),Z7164,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z500,(R Z4348 u91 91),Z500,Z500⟩,⟨(R u120 (R u87 Z1215 87) 120),(R Z5670 u102 102),(R u120 (R u87 Z1215 87) 120),(R u120 (R u87 Z1215 87) 120)⟩,⟨(R Z2183 u122 122),Z6592,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u57 Z3012 57),Z7287,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u78 Z689 78),Z4620,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1470,Z6020,Z1470,Z1470⟩,⟨(R u48 Z2349 48),Z6803,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3388,Z7457,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3671,Z7733,(R u4 Z155 4)⟩,⟨(R u65 Z854 65),(R Z5325 u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1808,Z6296,Z1808,Z1808⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6997,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u4 Z340 4),Z3884,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1082,(R Z5530 u102 102),Z1082,Z1082⟩,⟨Z2021,Z6474,Z2021,Z2021⟩,⟨(R u53 Z2759 53),Z7191,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4429 u32 32) u96 96),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1288,Z5742,Z1288,Z1288⟩,⟨Z2216,Z6642,Z2216,Z2216⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7329,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z705,(R (R Z4908 u32 32) u96 96),Z705,Z705⟩,⟨Z1505,Z6064,Z1505,Z1505⟩,⟨(R u48 Z2402 48),Z6845,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3445,Z7486,Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3506,Z7557,(R u1 Z14 1)⟩,⟨Z725,Z5003,Z725,Z725⟩,⟨(R u87 Z1593 87),Z6136,(R u87 Z1593 87),(R u87 Z1593 87)⟩,⟨Z2438,Z6905,Z2438,Z2438⟩⟩,⟨⟨Z175,Z3733,Z7773,Z175⟩,⟨Z917,Z5381,Z917,Z917⟩,⟨(R u68 Z1854 68),Z6334,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2649,Z7062,Z2649,Z2649⟩⟩,⟨⟨(R u1 Z392 1),Z4126,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1120,(R (R Z5599 u32 32) u96 96),Z1120,Z1120⟩,⟨(R u121 Z2115 121),Z6533,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u120 (R Z2908 u119 119) 120),Z7235,(R u120 (R Z2908 u119 119) 120),(R u120 (R Z2908 u119 119) 120)⟩⟩,⟨⟨Z619,(R (R Z4463 u32 32) u96 96),Z619,Z619⟩,⟨(R Z1336 u122 122),Z5826,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u124 Z2278 124),Z6719,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R (R (R Z3259 u119 119) u123 123) u128 128),Z7399,(R (R (R Z3259 u119 119) u123 123) u128 128),(R (R (R Z3259 u119 119) u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3579,Z7633,(R u65 Z33 65)⟩,⟨Z744,Z5087,Z744,Z744⟩,⟨Z1718,Z6193,Z1718,Z1718⟩,⟨(R u48 Z2455 48),Z6924,(R u48 Z2455 48),(R u48 Z2455 48)⟩⟩,⟨⟨Z225,Z3793,Z7824,Z225⟩,⟨(R u4 Z984 4),(R (R (R Z5435 u32 32) u91 91) u96 96),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1914 117),Z6382,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u124 (R u120 Z2703 120) 124),Z7129,(R u124 (R u120 Z2703 120) 124),(R u124 (R u120 Z2703 120) 124)⟩⟩,⟨⟨(R Z462 u14 14),Z4276,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u87 Z1172 87),(R (R Z5627 u32 32) u96 96),(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z2157,Z6557,Z2157,Z2157⟩,⟨(R u121 Z2942 121),Z7262,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z641,Z4520,Z641,Z641⟩,⟨Z1397,Z5986,Z1397,Z1397⟩,⟨Z2325,Z6779,Z2325,Z2325⟩,⟨Z3357,Z7437,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3632,Z7693,(R u68 (R u65 Z116 65) 68)⟩,⟨(R (R Z779 u14 14) u32 32),(R Z5136 u102 102),(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨Z1765,Z6238,Z1765,Z1765⟩,⟨(R u64 (R u48 Z2471 48) 64),Z6947,(R u64 (R u48 Z2471 48) 64),(R u64 (R u48 Z2471 48) 64)⟩⟩,⟨⟨(R u87 Z310 87),Z3854,(R u87 Z310 87),(R u87 Z310 87)⟩,⟨(R u53 Z1032 53),(R Z5502 u91 91),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1986,Z6434,Z1986,Z1986⟩,⟨(R u117 Z2738 117),Z7176,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z517,(R (R Z4371 u32 32) u96 96),Z517,Z517⟩,⟨Z1235,(R Z5686 u102 102),Z1235,Z1235⟩,⟨(R Z2188 u122 122),Z6610,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u124 Z3098 124),Z7295,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u78 Z693 78),Z4644,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1474,Z6036,Z1474,Z1474⟩,⟨Z2354,Z6824,Z2354,Z2354⟩,⟨Z3415,Z7464,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3682,Z7743,(R u68 Z159 68)⟩,⟨Z879,Z5338,Z879,Z879⟩,⟨Z1816,Z6304,Z1816,Z1816⟩,⟨Z2573,Z7006,Z2573,Z2573⟩⟩,⟨⟨(R u4 Z347 4),Z4052,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1093,Z5560,Z1093,Z1093⟩,⟨(R Z2028 u119 119),Z6482,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R u53 Z2763 53),Z7195,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4433 u32 32) u96 96),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1302,Z5759,Z1302,Z1302⟩,⟨Z2222,Z6656,Z2222,Z2222⟩,⟨(R u64 Z3171 64),Z7356,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨Z709,(R Z4960 u91 91),Z709,Z709⟩,⟨(R (R Z1526 u14 14) u32 32),Z6082,(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨(R u48 Z2406 48),Z6859,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3467,Z7509,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3545,Z7584,(R u65 Z20 65)⟩,⟨Z732,Z5021,Z732,Z732⟩,⟨(R (R Z1602 u91 91) u96 96),Z6148,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2442,Z6909,Z2442,Z2442⟩⟩,⟨⟨(R u1 Z186 1),Z3739,Z7784,(R u1 Z186 1)⟩,⟨Z941,Z5396,Z941,Z941⟩,⟨(R u68 Z1862 68),Z6342,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2666,Z7074,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4140 u32 32) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1125,(R (R Z5607 u32 32) u96 96),Z1125,Z1125⟩,⟨(R u121 Z2123 121),Z6538,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2917 57),Z7248,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z623 u14 14),(R (R Z4467 u32 32) u96 96),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨(R Z1340 u122 122),Z5862,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2295,Z6738,Z2295,Z2295⟩,⟨Z3319,Z7408,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3585,Z7648,(R u4 (R u1 Z38 1) 4)⟩,⟨Z748,Z5114,Z748,Z748⟩,⟨Z1729,Z6206,Z1729,Z1729⟩,⟨(R u48 Z2459 48),Z6929,(R u48 Z2459 48),(R u48 Z2459 48)⟩⟩,⟨⟨(R Z250 u14 14),Z3800,Z7834,(R Z250 u14 14)⟩,⟨(R u4 Z990 4),(R (R Z5449 u91 91) u102 102),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1935,Z6394,Z1935,Z1935⟩,⟨(R u124 Z2707 124),Z7133,(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨(R u78 Z467 78),Z4310,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R (R u87 Z1180 87) u119 119),(R (R Z5641 u32 32) u96 96),(R (R u87 Z1180 87) u119 119),(R (R u87 Z1180 87) u119 119)⟩,⟨Z2166,Z6564,Z2166,Z2166⟩,⟨(R u57 Z2951 57),Z7269,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u78 Z681 78),Z4552,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R (R Z1420 u32 32) u60 60),Z5998,(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨Z2334,Z6786,Z2334,Z2334⟩,⟨Z3375,Z7441,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3639,Z7708,(R u4 Z145 4)⟩,⟨Z811,Z5157,Z811,Z811⟩,⟨Z1787,Z6254,Z1787,Z1787⟩,⟨(R u48 Z2476 48),Z6972,(R u48 Z2476 48),(R u48 Z2476 48)⟩⟩,⟨⟨(R u87 Z321 87),Z3873,(R u87 Z321 87),(R u87 Z321 87)⟩,⟨(R u117 Z1059 117),(R (R Z5511 u32 32) u96 96),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2004,Z6442,Z2004,Z2004⟩,⟨(R u117 Z2747 117),Z7180,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z541,(R (R (R Z4421 u32 32) u96 96) u102 102),Z541,Z541⟩,⟨(R u57 Z1250 57),(R Z5707 u102 102),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2195,Z6618,Z2195,Z2195⟩,⟨(R u124 (R (R Z3102 u122 122) u123 123) 124),Z7299,(R u124 (R (R Z3102 u122 122) u123 123) 124),(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩⟩,⟨⟨(R u78 Z697 78),Z4689,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨Z1485,Z6046,Z1485,Z1485⟩,⟨(R u48 Z2362 48),Z6831,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3422,Z7471,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3691,Z7748,(R u68 Z163 68)⟩,⟨Z888,(R (R Z5344 u32 32) u96 96),Z888,Z888⟩,⟨(R u4 Z1825 4),Z6310,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2585,Z7027,Z2585,Z2585⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4072 u32 32) u96 96),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1103,Z5575,Z1103,Z1103⟩,⟨(R u48 Z2045 48),Z6494,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u117 Z2784 117),Z7199,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4437 u32 32) u96 96),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1311,Z5778,Z1311,Z1311⟩,⟨Z2233,Z6664,Z2233,Z2233⟩,⟨(R (R Z3205 u122 122) u128 128),Z7364,(R (R Z3205 u122 122) u128 128),(R (R Z3205 u122 122) u128 128)⟩⟩,⟨⟨Z713,(R (R (R Z4979 u32 32) u96 96) u102 102),Z713,Z713⟩,⟨(R u78 Z1534 78),Z6092,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R u48 Z2410 48),Z6875,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3472,Z7524,Z3472,Z3472⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3493,Z7535,(R u1 Z6 1)⟩,⟨Z718,(R (R Z4985 u32 32) u96 96),Z718,Z718⟩,⟨(R Z1548 u96 96),Z6114,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2415,Z6893,Z2415,Z2415⟩⟩,⟨⟨(R u68 Z168 68),Z3716,Z7757,(R u68 Z168 68)⟩,⟨Z905,(R Z5355 u102 102),Z905,Z905⟩,⟨(R u4 Z1834 4),Z6320,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R Z2608 u122 122),Z7043,(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨(R u68 Z372 68),Z4091,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1113,(R (R (R Z5589 u32 32) u96 96) u102 102),Z1113,Z1113⟩,⟨Z2083,Z6510,Z2083,Z2083⟩,⟨(R u53 Z2820 53),Z7217,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4446 u32 32) u96 96),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1319,Z5802,Z1319,Z1319⟩,⟨(R Z2241 u123 123),Z6680,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3211,Z7383,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3551,Z7608,(R u65 Z26 65)⟩,⟨Z737,Z5035,Z737,Z737⟩,⟨(R u65 Z1692 65),Z6162,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2447,Z6914,Z2447,Z2447⟩⟩,⟨⟨(R u65 Z207 65),Z3775,Z7799,(R u65 Z207 65)⟩,⟨(R Z967 u91 91),(R (R Z5419 u91 91) u102 102),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u53 Z1877 53),Z6362,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R (R Z2691 u56 56) u60 60),Z7087,(R (R Z2691 u56 56) u60 60),(R (R Z2691 u56 56) u60 60)⟩⟩,⟨⟨(R u65 Z427 65),Z4188,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u87 Z1157 87),(R (R Z5615 u32 32) u96 96),(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨Z2136,Z6546,Z2136,Z2136⟩,⟨(R u57 Z2926 57),Z7253,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u78 Z631 78),(R Z4484 u102 102),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1355,Z5962,Z1355,Z1355⟩,⟨Z2316,Z6755,Z2316,Z2316⟩,⟨Z3331,Z7423,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3594,Z7664,(R u68 (R u65 Z65 65) 68)⟩,⟨Z753,(R (R Z5119 u32 32) u96 96),Z753,Z753⟩,⟨Z1740,Z6214,Z1740,Z1740⟩,⟨(R u64 (R u48 Z2464 48) 64),Z6937,(R u64 (R u48 Z2464 48) 64),(R u64 (R u48 Z2464 48) 64)⟩⟩,⟨⟨(R Z277 u102 102),Z3823,(R Z277 u102 102),(R Z277 u102 102)⟩,⟨(R u68 Z1008 68),(R Z5479 u91 91),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1946,Z6414,Z1946,Z1946⟩,⟨(R u53 Z2725 53),Z7155,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u78 Z485 78),(R (R (R Z4320 u32 32) u91 91) u96 96),(R u78 Z485 78),(R u78 Z485 78)⟩,⟨(R (R Z1208 u32 32) u56 56),(R Z5662 u102 102),(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨Z2175,Z6582,Z2175,Z2175⟩,⟨(R u57 Z2956 57),Z7280,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u78 Z686 78),Z4588,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1450,Z6014,Z1450,Z1450⟩,⟨Z2346,Z6796,Z2346,Z2346⟩,⟨Z3384,Z7453,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3647,Z7720,(R u4 Z152 4)⟩,⟨(R u65 Z845 65),Z5185,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1797,Z6282,Z1797,Z1797⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6989,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨Z334,Z3881,Z334,Z334⟩,⟨(R u117 Z1069 117),(R (R Z5519 u32 32) u96 96),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2012,Z6462,Z2012,Z2012⟩,⟨(R (R u117 Z2752 117) u119 119),Z7186,(R (R u117 Z2752 117) u119 119),(R (R u117 Z2752 117) u119 119)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4426 u32 32) u96 96),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u121 Z1279 121),Z5730,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2210,Z6636,Z2210,Z2210⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7305,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u78 Z702 78),Z4708,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1498,Z6060,Z1498,Z1498⟩,⟨(R u78 Z2393 78),Z6840,(R u78 Z2393 78),(R u78 Z2393 78)⟩,⟨Z3430,Z7480,Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3501,Z7552,(R u1 Z11 1)⟩,⟨Z722,(R Z4991 u102 102),Z722,Z722⟩,⟨Z1569,Z6129,Z1569,Z1569⟩,⟨Z2419,Z6901,Z2419,Z2419⟩⟩,⟨⟨(R u68 Z172 68),Z3722,Z7764,(R u68 Z172 68)⟩,⟨Z914,Z5374,Z914,Z914⟩,⟨(R u68 Z1848 68),Z6328,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2623,Z7049,Z2623,Z2623⟩⟩,⟨⟨(R u68 Z379 68),Z4116,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1117,(R (R (R Z5596 u32 32) u96 96) u102 102),Z1117,Z1117⟩,⟨(R u57 Z2100 57),Z6522,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u120 Z2904 120),Z7227,(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨Z595,(R (R Z4452 u32 32) u96 96),Z595,Z595⟩,⟨Z1326,Z5810,Z1326,Z1326⟩,⟨(R Z2266 u60 60),Z6702,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3229,Z7392,Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3572,Z7623,(R u65 Z30 65)⟩,⟨Z741,(R Z5076 u102 102),Z741,Z741⟩,⟨Z1706,Z6178,Z1706,Z1706⟩,⟨(R Z2451 u112 112),Z6921,(R Z2451 u112 112),(R Z2451 u112 112)⟩⟩,⟨⟨(R u65 Z214 65),Z3784,Z7812,(R u65 Z214 65)⟩,⟨(R u4 Z978 4),(R (R (R Z5432 u32 32) u91 91) u96 96),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 Z1909 117),Z6374,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u124 (R u120 Z2697 120) 124),Z7115,(R u124 (R u120 Z2697 120) 124),(R u124 (R u120 Z2697 120) 124)⟩⟩,⟨⟨Z436,(R (R Z4264 u32 32) u96 96),Z436,Z436⟩,⟨(R u87 Z1163 87),(R (R Z5623 u32 32) u96 96),(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z2151,Z6552,Z2151,Z2151⟩,⟨(R u121 Z2939 121),Z7259,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u78 Z635 78),(R Z4512 u102 102),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1367,Z5974,Z1367,Z1367⟩,⟨Z2321,Z6761,Z2321,Z2321⟩,⟨Z3352,Z7429,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3611,Z7675,(R u4 (R u1 Z91 1) 4)⟩,⟨Z758,(R (R Z5126 u32 32) u96 96),Z758,Z758⟩,⟨Z1762,Z6224,Z1762,Z1762⟩,⟨(R u64 (R u48 Z2468 48) 64),Z6941,(R u64 (R u48 Z2468 48) 64),(R u64 (R u48 Z2468 48) 64)⟩⟩,⟨⟨(R Z304 u23 23),Z3837,(R Z304 u23 23),(R Z304 u23 23)⟩,⟨(R u68 Z1015 68),(R Z5494 u91 91),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1977,Z6426,Z1977,Z1977⟩,⟨(R u53 Z2732 53),Z7167,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z512,(R Z4364 u91 91),Z512,Z512⟩,⟨(R u120 (R u87 Z1218 87) 120),(R Z5671 u102 102),(R u120 (R u87 Z1218 87) 120),(R u120 (R u87 Z1218 87) 120)⟩,⟨(R Z2185 u122 122),Z6594,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u57 Z3013 57),Z7288,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u78 Z690 78),Z4626,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1471,Z6022,Z1471,Z1471⟩,⟨(R u48 Z2350 48),Z6819,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3390,Z7458,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3675,Z7735,(R u4 Z156 4)⟩,⟨Z859,(R Z5326 u91 91),Z859,Z859⟩,⟨Z1813,Z6298,Z1813,Z1813⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6998,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u4 Z341 4),Z3885,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1087,(R Z5531 u102 102),Z1087,Z1087⟩,⟨(R Z2024 u119 119),Z6476,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R u53 Z2760 53),Z7192,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4430 u32 32) u96 96),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1293,Z5752,Z1293,Z1293⟩,⟨Z2217,Z6644,Z2217,Z2217⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7340,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z706,Z4938,Z706,Z706⟩,⟨Z1507,Z6070,Z1507,Z1507⟩,⟨(R u48 Z2403 48),Z6846,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3446,Z7490,Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3527,Z7558,(R u1 Z15 1)⟩,⟨Z728,Z5004,Z728,Z728⟩,⟨(R u87 Z1594 87),Z6138,(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨Z2439,Z6906,Z2439,Z2439⟩⟩,⟨⟨(R u1 Z176 1),Z3735,Z7779,(R u1 Z176 1)⟩,⟨Z921,Z5382,Z921,Z921⟩,⟨(R u68 Z1857 68),Z6336,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R (R Z2660 u119 119) u123 123),Z7064,(R (R Z2660 u119 119) u123 123),(R (R Z2660 u119 119) u123 123)⟩⟩,⟨⟨(R u1 Z396 1),Z4127,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1121,(R (R Z5600 u32 32) u96 96),Z1121,Z1121⟩,⟨(R u121 Z2117 121),Z6534,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R u120 (R Z2909 u119 119) 120) u128 128),Z7238,(R (R u120 (R Z2909 u119 119) 120) u128 128),(R (R u120 (R Z2909 u119 119) 120) u128 128)⟩⟩,⟨⟨(R Z620 u14 14),(R (R Z4464 u32 32) u96 96),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R Z1337 u122 122),Z5827,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R u124 Z2282 124),Z6721,(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨(R (R Z3263 u119 119) u123 123),Z7400,(R (R Z3263 u119 119) u123 123),(R (R Z3263 u119 119) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3581,Z7640,(R u65 Z34 65)⟩,⟨Z745,(R (R (R Z5089 u32 32) u91 91) u96 96),Z745,Z745⟩,⟨Z1723,Z6194,Z1723,Z1723⟩,⟨(R u48 Z2456 48),Z6925,(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨Z228,Z3794,Z7827,Z228⟩,⟨(R u4 Z986 4),(R (R (R Z5437 u32 32) u91 91) u96 96),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1917 117),Z6386,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u120 Z2704 120),Z7130,(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨Z464,Z4292,Z464,Z464⟩,⟨(R (R u87 Z1177 87) u119 119),(R (R Z5630 u32 32) u96 96),(R (R u87 Z1177 87) u119 119),(R (R u87 Z1177 87) u119 119)⟩,⟨Z2161,Z6558,Z2161,Z2161⟩,⟨(R u121 Z2943 121),Z7266,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z651,Z4524,Z651,Z651⟩,⟨(R Z1415 u32 32),Z5989,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2328,Z6781,Z2328,Z2328⟩,⟨Z3359,Z7438,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3633,Z7701,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u78 Z785 78),Z5148,(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1770,Z6242,Z1770,Z1770⟩,⟨(R u48 Z2472 48),Z6949,(R u48 Z2472 48),(R u48 Z2472 48)⟩⟩,⟨⟨(R u87 Z315 87),Z3861,(R u87 Z315 87),(R u87 Z315 87)⟩,⟨(R u117 (R u87 Z1053 87) 117),(R Z5508 u91 91),(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨Z1995,Z6436,Z1995,Z1995⟩,⟨(R u117 Z2739 117),Z7177,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z526,(R (R Z4372 u32 32) u96 96),Z526,Z526⟩,⟨(R u57 Z1239 57),(R Z5693 u102 102),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2189,Z6612,Z2189,Z2189⟩,⟨(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128),Z7296,(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128),(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128)⟩⟩,⟨⟨(R u78 Z694 78),Z4674,(R u78 Z694 78),(R u78 Z694 78)⟩,⟨Z1475,Z6038,Z1475,Z1475⟩,⟨Z2356,Z6825,Z2356,Z2356⟩,⟨Z3417,Z7465,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3683,Z7744,(R u68 Z160 68)⟩,⟨Z882,(R (R (R Z5340 u32 32) u96 96) u102 102),Z882,Z882⟩,⟨Z1817,Z6306,Z1817,Z1817⟩,⟨Z2576,Z7011,Z2576,Z2576⟩⟩,⟨⟨(R u4 Z351 4),(R Z4063 u91 91),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1098,Z5564,Z1098,Z1098⟩,⟨(R Z2029 u119 119),Z6484,(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨(R u120 (R u117 Z2780 117) 120),Z7196,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4434 u32 32) u96 96),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1305,Z5762,Z1305,Z1305⟩,⟨Z2224,Z6658,Z2224,Z2224⟩,⟨(R u64 Z3174 64),Z7358,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨Z710,(R (R Z4966 u32 32) u96 96),Z710,Z710⟩,⟨Z1531,Z6086,Z1531,Z1531⟩,⟨(R u48 Z2407 48),Z6860,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3469,Z7512,Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3546,Z7594,(R u65 Z21 65)⟩,⟨Z733,Z5023,Z733,Z733⟩,⟨Z1659,Z6150,Z1659,Z1659⟩,⟨Z2443,Z6910,Z2443,Z2443⟩⟩,⟨⟨(R u1 Z192 1),Z3741,Z7787,(R u1 Z192 1)⟩,⟨(R Z942 u23 23),Z5403,(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R u68 Z1863 68),Z6350,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2669,Z7077,Z2669,Z2669⟩⟩,⟨⟨(R u65 Z418 65),Z4151,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1126,(R (R Z5608 u32 32) u96 96),Z1126,Z1126⟩,⟨(R u121 Z2125 121),Z6541,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2918 57),Z7249,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u78 Z626 78),(R (R Z4468 u32 32) u96 96),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1346,Z5868,Z1346,Z1346⟩,⟨Z2299,Z6745,Z2299,Z2299⟩,⟨Z3321,Z7411,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3586,Z7649,(R u4 (R u1 Z39 1) 4)⟩,⟨Z749,(R (R (R Z5115 u32 32) u96 96) u102 102),Z749,Z749⟩,⟨Z1734,Z6208,Z1734,Z1734⟩,⟨(R u64 (R u48 Z2460 48) 64),Z6933,(R u64 (R u48 Z2460 48) 64),(R u64 (R u48 Z2460 48) 64)⟩⟩,⟨⟨Z251,Z3801,Z7837,Z251⟩,⟨(R u68 Z999 68),(R (R Z5453 u91 91) u102 102),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1937,Z6406,Z1937,Z1937⟩,⟨(R u124 (R u120 Z2709 120) 124),Z7134,(R u124 (R u120 Z2709 120) 124),(R u124 (R u120 Z2709 120) 124)⟩⟩,⟨⟨(R u78 Z472 78),Z4311,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R (R u87 Z1181 87) u119 119),(R (R Z5642 u32 32) u96 96),(R (R u87 Z1181 87) u119 119),(R (R u87 Z1181 87) u119 119)⟩,⟨Z2167,Z6570,Z2167,Z2167⟩,⟨(R u57 Z2952 57),Z7274,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u78 Z682 78),Z4556,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u124 Z1435 124),Z6002,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2336,Z6787,Z2336,Z2336⟩,⟨Z3376,Z7447,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3641,Z7709,(R u4 Z146 4)⟩,⟨(R u1 Z814 1),Z5163,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1788,Z6262,Z1788,Z1788⟩,⟨Z2507,Z6977,Z2507,Z2507⟩⟩,⟨⟨Z322,Z3875,Z322,Z322⟩,⟨(R u117 (R u87 Z1062 87) 117),(R (R Z5512 u32 32) u96 96),(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨Z2005,Z6450,Z2005,Z2005⟩,⟨(R u117 Z2748 117),Z7181,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R Z543 u91 91),(R (R (R Z4422 u32 32) u96 96) u102 102),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u57 Z1251 57),Z5717,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2196,Z6622,Z2196,Z2196⟩,⟨(R (R u124 (R Z3103 u123 123) 124) u128 128),Z7301,(R (R u124 (R Z3103 u123 123) 124) u128 128),(R (R u124 (R Z3103 u123 123) 124) u128 128)⟩⟩,⟨⟨(R u78 Z698 78),Z4690,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1487,Z6050,Z1487,Z1487⟩,⟨Z2365,Z6833,Z2365,Z2365⟩,⟨Z3424,Z7474,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3707,Z7750,(R u68 Z164 68)⟩,⟨Z892,(R (R Z5346 u32 32) u96 96),Z892,Z892⟩,⟨(R u4 Z1827 4),Z6312,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2598,Z7028,Z2598,Z2598⟩⟩,⟨⟨(R u68 Z365 68),(R Z4076 u102 102),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1104,Z5576,Z1104,Z1104⟩,⟨(R Z2053 u56 56),Z6496,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u117 Z2786 117),Z7200,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4438 u32 32) u96 96),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1313,Z5788,Z1313,Z1313⟩,⟨(R Z2236 u123 123),Z6666,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨(R (R Z3206 u122 122) u128 128),Z7367,(R (R Z3206 u122 122) u128 128),(R (R Z3206 u122 122) u128 128)⟩⟩,⟨⟨Z714,(R (R Z4980 u32 32) u96 96),Z714,Z714⟩,⟨(R u78 Z1536 78),Z6094,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u48 Z2411 48),Z6878,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3477,Z7525,Z3477,Z3477⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3495,Z7536,(R u1 Z8 1)⟩,⟨Z719,(R (R Z4986 u32 32) u96 96),Z719,Z719⟩,⟨Z1553,Z6118,Z1553,Z1553⟩,⟨Z2416,Z6895,Z2416,Z2416⟩⟩,⟨⟨(R u68 Z169 68),Z3718,Z7759,(R u68 Z169 68)⟩,⟨Z908,(R Z5361 u102 102),Z908,Z908⟩,⟨(R u4 Z1836 4),Z6322,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R Z2610 u122 122),Z7045,(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨(R u68 Z373 68),Z4092,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1114,(R (R (R Z5590 u32 32) u96 96) u102 102),Z1114,Z1114⟩,⟨(R u57 Z2086 57),Z6512,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u120 Z2897 120),Z7220,(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4448 u32 32) u96 96),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1320,Z5805,Z1320,Z1320⟩,⟨Z2242,Z6682,Z2242,Z2242⟩,⟨(R u64 Z3220 64),Z7385,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3563,Z7609,(R u65 Z27 65)⟩,⟨Z738,Z5042,Z738,Z738⟩,⟨(R u65 Z1694 65),Z6170,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2448 u112 112),Z6917,(R Z2448 u112 112),(R Z2448 u112 112)⟩⟩,⟨⟨(R u65 Z208 65),Z3778,Z7800,(R u65 Z208 65)⟩,⟨Z970,(R Z5420 u91 91),Z970,Z970⟩,⟨(R u53 Z1879 53),Z6366,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R (R Z2692 u56 56) u60 60),Z7091,(R (R Z2692 u56 56) u60 60),(R (R Z2692 u56 56) u60 60)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4261 u32 32) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u87 Z1158 87),(R (R Z5616 u32 32) u96 96),(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨Z2143,Z6548,Z2143,Z2143⟩,⟨(R u57 Z2927 57),Z7254,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u78 Z632 78),(R Z4492 u102 102),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1358,Z5966,Z1358,Z1358⟩,⟨Z2318,Z6756,Z2318,Z2318⟩,⟨Z3337,Z7424,Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z88,Z3595,Z7670,Z88⟩,⟨Z754,(R (R Z5121 u32 32) u96 96),Z754,Z754⟩,⟨Z1752,Z6218,Z1752,Z1752⟩,⟨(R u48 Z2465 48),Z6938,(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨Z281,Z3830,Z281,Z281⟩,⟨(R u68 Z1010 68),(R Z5480 u91 91),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1948,Z6418,Z1948,Z1948⟩,⟨(R u53 Z2728 53),Z7159,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z490,(R (R Z4324 u91 91) u102 102),Z490,Z490⟩,⟨(R u87 Z1211 87),(R Z5663 u102 102),(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨Z2177,Z6586,Z2177,Z2177⟩,⟨(R u57 Z3010 57),Z7283,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u78 Z687 78),Z4600,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1459,Z6016,Z1459,Z1459⟩,⟨Z2347,Z6798,Z2347,Z2347⟩,⟨Z3385,Z7455,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3649,Z7724,(R u4 Z153 4)⟩,⟨(R u65 Z849 65),Z5192,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1802,Z6286,Z1802,Z1802⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6992,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u4 Z335 4),Z3882,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1076,(R (R Z5520 u32 32) u96 96),Z1076,Z1076⟩,⟨Z2016,Z6466,Z2016,Z2016⟩,⟨Z2753,Z7189,Z2753,Z2753⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4427 u32 32) u96 96),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u121 Z1280 121),Z5731,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2212,Z6638,Z2212,Z2212⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7310,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u78 Z703 78),Z4731,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1499,Z6061,Z1499,Z1499⟩,⟨(R (R Z2395 u102 102) u112 112),Z6842,(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨Z3441,Z7483,Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3503,Z7553,(R u1 Z12 1)⟩,⟨Z723,(R Z4996 u102 102),Z723,Z723⟩,⟨Z1572,Z6130,Z1572,Z1572⟩,⟨Z2420,Z6902,Z2420,Z2420⟩⟩,⟨⟨(R u68 Z173 68),Z3724,Z7766,(R u68 Z173 68)⟩,⟨Z915,Z5376,Z915,Z915⟩,⟨(R u68 Z1851 68),Z6330,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2634,Z7050,Z2634,Z2634⟩⟩,⟨⟨Z387,Z4118,Z387,Z387⟩,⟨Z1118,(R (R (R Z5597 u32 32) u96 96) u102 102),Z1118,Z1118⟩,⟨(R u57 Z2102 57),Z6524,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R u120 (R Z2906 u119 119) 120) u128 128),Z7228,(R (R u120 (R Z2906 u119 119) 120) u128 128),(R (R u120 (R Z2906 u119 119) 120) u128 128)⟩⟩,⟨⟨Z599,(R (R Z4461 u32 32) u96 96),Z599,Z599⟩,⟨Z1328,Z5816,Z1328,Z1328⟩,⟨(R u124 Z2271 124),Z6716,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3237,Z7395,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3574,Z7624,(R u65 Z31 65)⟩,⟨Z742,Z5078,Z742,Z742⟩,⟨Z1712,Z6182,Z1712,Z1712⟩,⟨(R Z2452 u112 112),Z6922,(R Z2452 u112 112),(R Z2452 u112 112)⟩⟩,⟨⟨(R u65 Z218 65),Z3787,Z7813,(R u65 Z218 65)⟩,⟨(R u4 Z980 4),(R (R (R Z5433 u32 32) u91 91) u96 96),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1911 117),Z6378,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u124 Z2700 124),Z7124,(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨Z440,(R Z4268 u102 102),Z440,Z440⟩,⟨(R u87 Z1167 87),(R (R Z5624 u32 32) u96 96),(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨Z2154,Z6553,Z2154,Z2154⟩,⟨(R u121 Z2940 121),Z7260,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z637,Z4516,Z637,Z637⟩,⟨Z1394,Z5978,Z1394,Z1394⟩,⟨Z2322,Z6764,Z2322,Z2322⟩,⟨Z3353,Z7430,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3613,Z7679,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u48 Z765 48),(R Z5128 u102 102),(R u48 Z765 48),(R u48 Z765 48)⟩,⟨(R Z1763 u102 102),Z6226,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u48 Z2469 48),Z6942,(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨(R Z306 u23 23),Z3839,(R Z306 u23 23),(R Z306 u23 23)⟩,⟨(R u68 Z1016 68),(R Z5498 u91 91),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1982,Z6428,Z1982,Z1982⟩,⟨(R u53 Z2735 53),Z7173,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z514,(R Z4368 u91 91),Z514,Z514⟩,⟨(R u120 Z1221 120),(R Z5679 u102 102),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨(R Z2186 u122 122),Z6602,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u57 Z3014 57),Z7290,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u78 Z691 78),Z4628,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1472,Z6030,Z1472,Z1472⟩,⟨(R u48 Z2351 48),Z6821,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3412,Z7462,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3677,Z7738,(R u4 Z157 4)⟩,⟨Z864,(R (R Z5327 u32 32) u96 96),Z864,Z864⟩,⟨Z1814,Z6300,Z1814,Z1814⟩,⟨Z2560,Z7004,Z2560,Z2560⟩⟩,⟨⟨(R u4 Z345 4),Z3886,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1088,Z5545,Z1088,Z1088⟩,⟨(R Z2026 u119 119),Z6478,(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨(R u53 Z2761 53),Z7193,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4431 u32 32) u96 96),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1299,Z5753,Z1299,Z1299⟩,⟨Z2219,Z6646,Z2219,Z2219⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7350,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z707,(R (R Z4939 u32 32) u96 96),Z707,Z707⟩,⟨Z1509,Z6074,Z1509,Z1509⟩,⟨(R u48 Z2404 48),Z6852,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3447,Z7491,Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3530,Z7561,(R u1 Z17 1)⟩,⟨Z730,Z5007,Z730,Z730⟩,⟨Z1595,Z6142,Z1595,Z1595⟩,⟨Z2440,Z6907,Z2440,Z2440⟩⟩,⟨⟨(R u1 Z180 1),Z3737,Z7782,(R u1 Z180 1)⟩,⟨(R Z938 u23 23),Z5389,(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R u68 Z1859 68),Z6338,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R (R Z2661 u119 119) u123 123),Z7070,(R (R Z2661 u119 119) u123 123),(R (R Z2661 u119 119) u123 123)⟩⟩,⟨⟨(R u1 Z398 1),Z4128,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1123,(R (R Z5602 u32 32) u96 96),Z1123,Z1123⟩,⟨(R u121 Z2119 121),Z6536,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R u120 (R Z2910 u119 119) 120) u128 128),Z7244,(R (R u120 (R Z2910 u119 119) 120) u128 128),(R (R u120 (R Z2910 u119 119) 120) u128 128)⟩⟩,⟨⟨(R Z621 u14 14),(R (R Z4465 u32 32) u96 96),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R Z1338 u122 122),Z5837,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u124 Z2284 124),Z6725,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨(R u64 (R u48 Z3267 48) 64),Z7406,(R u64 (R u48 Z3267 48) 64),(R u64 (R u48 Z3267 48) 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3582,Z7645,(R u4 (R u1 Z36 1) 4)⟩,⟨Z746,(R (R Z5102 u32 32) u96 96),Z746,Z746⟩,⟨Z1724,Z6196,Z1724,Z1724⟩,⟨(R u64 (R u48 Z2457 48) 64),Z6926,(R u64 (R u48 Z2457 48) 64),(R u64 (R u48 Z2457 48) 64)⟩⟩,⟨⟨Z244,Z3795,Z7830,Z244⟩,⟨(R u4 Z987 4),(R (R (R Z5441 u32 32) u91 91) u96 96),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z1919 u102 102),Z6388,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u120 Z2705 120),Z7131,(R u120 Z2705 120),(R u120 Z2705 120)⟩⟩,⟨⟨(R Z465 u14 14),Z4295,(R Z465 u14 14),(R Z465 u14 14)⟩,⟨(R (R u87 Z1178 87) u119 119),(R (R Z5631 u32 32) u96 96),(R (R u87 Z1178 87) u119 119),(R (R u87 Z1178 87) u119 119)⟩,⟨Z2163,Z6561,Z2163,Z2163⟩,⟨(R u121 Z2944 121),Z7267,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u78 Z679 78),Z4536,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R Z1418 u60 60),Z5990,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2330,Z6784,Z2330,Z2330⟩,⟨Z3372,Z7439,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3635,Z7702,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u78 Z786 78),Z5149,(R u78 Z786 78),(R u78 Z786 78)⟩,⟨Z1773,Z6246,Z1773,Z1773⟩,⟨(R u64 (R u48 Z2473 48) 64),Z6956,(R u64 (R u48 Z2473 48) 64),(R u64 (R u48 Z2473 48) 64)⟩⟩,⟨⟨Z316,Z3866,Z316,Z316⟩,⟨(R u117 Z1056 117),(R (R (R Z5509 u32 32) u96 96) u102 102),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1998,Z6437,Z1998,Z1998⟩,⟨(R u117 Z2740 117),Z7178,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z532,Z4416,Z532,Z532⟩,⟨(R u57 Z1242 57),(R Z5697 u102 102),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2190,Z6614,Z2190,Z2190⟩,⟨(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128),Z7297,(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128),(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128)⟩⟩,⟨⟨(R u78 Z695 78),Z4676,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1476,Z6042,Z1476,Z1476⟩,⟨(R u48 Z2359 48),Z6826,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3418,Z7469,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3684,Z7745,(R u68 Z161 68)⟩,⟨Z885,(R (R Z5342 u32 32) u96 96),Z885,Z885⟩,⟨Z1818,Z6308,Z1818,Z1818⟩,⟨Z2581,Z7012,Z2581,Z2581⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4070 u32 32) u96 96),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1100,Z5565,Z1100,Z1100⟩,⟨Z2030,Z6486,Z2030,Z2030⟩,⟨(R u120 (R u117 Z2781 117) 120),Z7197,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4435 u32 32) u96 96),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1309,Z5766,Z1309,Z1309⟩,⟨Z2226,Z6660,Z2226,Z2226⟩,⟨Z3183,Z7359,Z3183,Z3183⟩⟩,⟨⟨Z711,Z4971,Z711,Z711⟩,⟨(R u78 Z1532 78),Z6088,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u48 Z2408 48),Z6866,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3470,Z7518,Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3547,Z7595,(R u65 Z22 65)⟩,⟨Z734,Z5028,Z734,Z734⟩,⟨(R u1 Z1663 1),Z6154,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2444,Z6911,Z2444,Z2444⟩⟩,⟨⟨(R u1 Z193 1),Z3756,Z7788,(R u1 Z193 1)⟩,⟨(R u87 Z944 87),Z5407,(R u87 Z944 87),(R u87 Z944 87)⟩,⟨(R u68 Z1864 68),Z6354,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2670,Z7078,Z2670,Z2670⟩⟩,⟨⟨(R u65 Z421 65),Z4167,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1127,(R (R Z5609 u32 32) u96 96),Z1127,Z1127⟩,⟨(R u121 Z2126 121),Z6542,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2920 57),Z7250,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u78 Z627 78),(R Z4472 u102 102),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1347,Z5914,Z1347,Z1347⟩,⟨Z2306,Z6748,Z2306,Z2306⟩,⟨Z3323,Z7418,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3589,Z7657,(R u68 (R u65 Z62 65) 68)⟩,⟨Z750,(R (R Z5116 u32 32) u96 96),Z750,Z750⟩,⟨Z1735,Z6210,Z1735,Z1735⟩,⟨(R u48 Z2461 48),Z6934,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨(R Z254 u14 14),Z3803,Z7843,(R Z254 u14 14)⟩,⟨(R u68 Z1002 68),(R Z5468 u91 91),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1939,Z6409,Z1939,Z1939⟩,⟨(R u124 (R u120 Z2710 120) 124),Z7142,(R u124 (R u120 Z2710 120) 124),(R u124 (R u120 Z2710 120) 124)⟩⟩,⟨⟨(R u78 Z473 78),Z4312,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1182,(R (R Z5645 u32 32) u96 96),Z1182,Z1182⟩,⟨Z2169,Z6574,Z2169,Z2169⟩,⟨(R u57 Z2953 57),Z7275,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u78 Z683 78),Z4560,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u124 Z1436 124),Z6006,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2342,Z6788,Z2342,Z2342⟩,⟨Z3378,Z7448,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3642,Z7715,(R u4 Z147 4)⟩,⟨Z833,Z5164,Z833,Z833⟩,⟨Z1789,Z6266,Z1789,Z1789⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6978,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u87 Z323 87),Z3876,(R u87 Z323 87),(R u87 Z323 87)⟩,⟨(R u117 (R u87 Z1064 87) 117),(R (R Z5513 u32 32) u96 96),(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨Z2007,Z6453,Z2007,Z2007⟩,⟨(R u117 Z2749 117),Z7182,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R Z544 u91 91),(R (R (R Z4423 u32 32) u96 96) u102 102),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R u121 Z1268 121),Z5719,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2198,Z6630,Z2198,Z2198⟩,⟨Z3105,Z7302,Z3105,Z3105⟩⟩,⟨⟨(R u78 Z699 78),Z4691,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1495,Z6052,Z1495,Z1495⟩,⟨Z2380,Z6835,Z2380,Z2380⟩,⟨Z3425,Z7475,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3710,Z7754,(R u68 Z165 68)⟩,⟨Z894,(R (R Z5347 u32 32) u96 96),Z894,Z894⟩,⟨(R u4 Z1828 4),Z6314,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2602,Z7031,Z2602,Z2602⟩⟩,⟨⟨(R u68 Z366 68),Z4080,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1105,Z5586,Z1105,Z1105⟩,⟨(R u120 Z2062 120),Z6498,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u117 Z2788 117),Z7205,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4439 u32 32) u96 96),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1315,Z5790,Z1315,Z1315⟩,⟨(R Z2238 u123 123),Z6674,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨(R (R Z3207 u122 122) u128 128),Z7372,(R (R Z3207 u122 122) u128 128),(R (R Z3207 u122 122) u128 128)⟩⟩,⟨⟨Z715,(R (R Z4981 u32 32) u96 96),Z715,Z715⟩,⟨(R u78 Z1543 78),Z6102,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2412,Z6884,Z2412,Z2412⟩,⟨Z3488,Z7526,Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3498,Z7542,(R u1 Z9 1)⟩,⟨Z720,(R (R Z4989 u32 32) u96 96),Z720,Z720⟩,⟨Z1565,Z6122,Z1565,Z1565⟩,⟨Z2417,Z6897,Z2417,Z2417⟩⟩,⟨⟨(R u68 Z170 68),Z3719,Z7760,(R u68 Z170 68)⟩,⟨Z911,(R Z5362 u102 102),Z911,Z911⟩,⟨(R u4 Z1837 4),Z6324,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R Z2611 u122 122),Z7047,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u68 Z377 68),Z4100,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1115,(R (R (R Z5592 u32 32) u96 96) u102 102),Z1115,Z1115⟩,⟨(R u57 Z2089 57),Z6518,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u120 Z2898 120),Z7223,(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4449 u32 32) u96 96),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1322,Z5806,Z1322,Z1322⟩,⟨(R u48 Z2243 48),Z6690,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u64 Z3221 64),Z7388,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3566,Z7615,(R u65 Z28 65)⟩,⟨Z739,Z5045,Z739,Z739⟩,⟨(R u65 Z1698 65),Z6174,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2449 u112 112),Z6919,(R Z2449 u112 112),(R Z2449 u112 112)⟩⟩,⟨⟨(R u65 Z212 65),Z3780,Z7804,(R u65 Z212 65)⟩,⟨(R u4 Z973 4),(R Z5422 u91 91),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u53 Z1881 53),Z6368,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u120 Z2693 120),Z7104,(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4262 u32 32) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u87 Z1160 87),(R (R Z5617 u32 32) u96 96),(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨Z2147,Z6549,Z2147,Z2147⟩,⟨(R u57 Z2928 57),Z7255,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u78 Z633 78),(R Z4496 u102 102),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1364,Z5970,Z1364,Z1364⟩,⟨Z2319,Z6758,Z2319,Z2319⟩,⟨Z3341,Z7427,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3596,Z7673,(R u4 (R u1 Z89 1) 4)⟩,⟨Z755,(R (R Z5122 u32 32) u96 96),Z755,Z755⟩,⟨(R Z1760 u102 102),Z6220,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u64 (R u48 Z2466 48) 64),Z6939,(R u64 (R u48 Z2466 48) 64),(R u64 (R u48 Z2466 48) 64)⟩⟩,⟨⟨(R Z302 u23 23),Z3833,(R Z302 u23 23),(R Z302 u23 23)⟩,⟨(R u68 Z1012 68),(R Z5483 u91 91),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1949,Z6422,Z1949,Z1949⟩,⟨(R u53 Z2729 53),Z7160,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z493,(R Z4328 u91 91),Z493,Z493⟩,⟨(R u120 (R u87 Z1212 87) 120),(R Z5664 u102 102),(R u120 (R u87 Z1212 87) 120),(R u120 (R u87 Z1212 87) 120)⟩,⟨Z2180,Z6590,Z2180,Z2180⟩,⟨(R u57 Z3011 57),Z7284,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u78 Z688 78),Z4616,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨Z1469,Z6018,Z1469,Z1469⟩,⟨Z2348,Z6801,Z2348,Z2348⟩,⟨Z3386,Z7456,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3651,Z7727,(R u4 Z154 4)⟩,⟨(R u65 Z851 65),(R Z5317 u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1803,Z6294,Z1803,Z1803⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6995,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u4 Z339 4),Z3883,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1081,(R Z5524 u102 102),Z1081,Z1081⟩,⟨Z2018,Z6470,Z2018,Z2018⟩,⟨(R u53 Z2758 53),Z7190,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4428 u32 32) u96 96),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1282 u91 91),Z5738,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2215,Z6640,Z2215,Z2215⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7316,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u78 Z704 78),Z4732,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1500,Z6062,Z1500,Z1500⟩,⟨Z2401,Z6843,Z2401,Z2401⟩,⟨Z3443,Z7484,Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3505,Z7554,(R u1 Z13 1)⟩,⟨Z724,(R Z5001 u102 102),Z724,Z724⟩,⟨(R (R Z1574 u23 23) u32 32),Z6134,(R (R Z1574 u23 23) u32 32),(R (R Z1574 u23 23) u32 32)⟩,⟨Z2421,Z6904,Z2421,Z2421⟩⟩,⟨⟨(R u68 Z174 68),Z3726,Z7772,(R u68 Z174 68)⟩,⟨Z916,Z5380,Z916,Z916⟩,⟨(R u68 Z1853 68),Z6332,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2639,Z7060,Z2639,Z2639⟩⟩,⟨⟨(R u1 Z389 1),Z4120,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1119,(R (R Z5598 u32 32) u96 96),Z1119,Z1119⟩,⟨(R u121 Z2112 121),Z6526,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R u120 (R Z2907 u119 119) 120) u128 128),Z7234,(R (R u120 (R Z2907 u119 119) 120) u128 128),(R (R u120 (R Z2907 u119 119) 120) u128 128)⟩⟩,⟨⟨Z615,(R (R Z4462 u32 32) u96 96),Z615,Z615⟩,⟨Z1331,Z5823,Z1331,Z1331⟩,⟨(R u124 Z2276 124),Z6717,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R (R (R Z3258 u119 119) u123 123) u128 128),Z7398,(R (R (R Z3258 u119 119) u123 123) u128 128),(R (R (R Z3258 u119 119) u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3575,Z7627,(R u65 Z32 65)⟩,⟨Z743,Z5080,Z743,Z743⟩,⟨Z1714,Z6186,Z1714,Z1714⟩,⟨Z2453,Z6923,Z2453,Z2453⟩⟩,⟨⟨(R u65 Z219 65),Z3789,Z7823,(R u65 Z219 65)⟩,⟨(R u4 Z982 4),(R (R (R Z5434 u32 32) u91 91) u96 96),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1913 117),Z6380,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u124 Z2701 124),Z7128,(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨(R Z461 u14 14),Z4272,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u87 Z1169 87),(R (R Z5626 u32 32) u96 96),(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨Z2156,Z6554,Z2156,Z2156⟩,⟨(R u121 Z2941 121),Z7261,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z639,Z4518,Z639,Z639⟩,⟨Z1396,Z5982,Z1396,Z1396⟩,⟨Z2323,Z6770,Z2323,Z2323⟩,⟨Z3355,Z7431,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3620,Z7682,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u48 Z767 48),(R Z5130 u102 102),(R u48 Z767 48),(R u48 Z767 48)⟩,⟨(R Z1764 u102 102),Z6234,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u64 (R u48 Z2470 48) 64),Z6943,(R u64 (R u48 Z2470 48) 64),(R u64 (R u48 Z2470 48) 64)⟩⟩,⟨⟨(R Z307 u23 23),Z3840,(R Z307 u23 23),(R Z307 u23 23)⟩,⟨Z1023,(R Z5501 u91 91),Z1023,Z1023⟩,⟨Z1984,Z6430,Z1984,Z1984⟩,⟨(R u53 Z2736 53),Z7175,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z515,(R (R Z4370 u32 32) u96 96),Z515,Z515⟩,⟨(R u120 Z1224 120),(R Z5685 u102 102),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R Z2187 u122 122),Z6606,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u57 Z3015 57),Z7294,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u78 Z692 78),Z4632,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1473,Z6034,Z1473,Z1473⟩,⟨Z2353,Z6823,Z2353,Z2353⟩,⟨Z3413,Z7463,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3680,Z7742,(R u4 Z158 4)⟩,⟨Z869,Z5330,Z869,Z869⟩,⟨Z1815,Z6302,Z1815,Z1815⟩,⟨Z2572,Z7005,Z2572,Z2572⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z3922 u32 32) u96 96),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1090,Z5549,Z1090,Z1090⟩,⟨(R Z2027 u119 119),Z6480,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨(R u53 Z2762 53),Z7194,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4432 u32 32) u96 96),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1300,Z5755,Z1300,Z1300⟩,⟨Z2220,Z6654,Z2220,Z2220⟩,⟨(R u64 Z3170 64),Z7353,(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩,⟨⟨Z708,(R (R (R Z4953 u32 32) u91 91) u96 96),Z708,Z708⟩,⟨Z1518,Z6078,Z1518,Z1518⟩,⟨(R u48 Z2405 48),Z6853,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3462,Z7507,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3531,Z7575,(R u1 Z18 1)⟩,⟨Z731,Z5011,Z731,Z731⟩,⟨(R u87 Z1599 87),Z6146,(R u87 Z1599 87),(R u87 Z1599 87)⟩,⟨Z2441,Z6908,Z2441,Z2441⟩⟩,⟨⟨(R u1 Z181 1),Z3738,Z7783,(R u1 Z181 1)⟩,⟨(R Z940 u23 23),Z5395,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u68 Z1860 68),Z6340,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R (R Z2665 u119 119) u123 123),Z7071,(R (R Z2665 u119 119) u123 123),(R (R Z2665 u119 119) u123 123)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4138 u32 32) u96 96),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1124,(R (R Z5606 u32 32) u96 96),Z1124,Z1124⟩,⟨(R u121 Z2121 121),Z6537,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2914 57),Z7245,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z622 u14 14),(R (R Z4466 u32 32) u96 96),(R Z622 u14 14),(R Z622 u14 14)⟩,⟨(R Z1339 u122 122),Z5855,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R Z2290 u112 112),Z6733,(R Z2290 u112 112),(R Z2290 u112 112)⟩,⟨Z3317,Z7407,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3583,Z7647,(R u4 (R u1 Z37 1) 4)⟩,⟨Z747,Z5105,Z747,Z747⟩,⟨Z1726,Z6202,Z1726,Z1726⟩,⟨(R u48 Z2458 48),Z6928,(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨(R Z249 u14 14),Z3799,Z7833,(R Z249 u14 14)⟩,⟨(R u4 Z989 4),(R (R (R Z5442 u32 32) u91 91) u96 96),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1931,Z6390,Z1931,Z1931⟩,⟨(R u124 Z2706 124),Z7132,(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨(R Z466 u14 14),Z4308,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R (R u87 Z1179 87) u119 119),(R (R Z5638 u32 32) u96 96),(R (R u87 Z1179 87) u119 119),(R (R u87 Z1179 87) u119 119)⟩,⟨Z2164,Z6562,Z2164,Z2164⟩,⟨(R (R (R u121 Z2945 121) u122 122) u123 123),Z7268,(R (R (R u121 Z2945 121) u122 122) u123 123),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩⟩,⟨⟨(R u78 Z680 78),Z4548,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R (R Z1419 u32 32) u60 60),Z5994,(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨Z2332,Z6785,Z2332,Z2332⟩,⟨Z3373,Z7440,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3637,Z7706,(R u4 Z144 4)⟩,⟨(R (R Z809 u96 96) u112 112),Z5155,(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1782,Z6253,Z1782,Z1782⟩,⟨(R u64 (R u48 Z2474 48) 64),Z6971,(R u64 (R u48 Z2474 48) 64),(R u64 (R u48 Z2474 48) 64)⟩⟩,⟨⟨(R u87 Z317 87),Z3868,(R u87 Z317 87),(R u87 Z317 87)⟩,⟨(R u117 Z1058 117),(R (R Z5510 u32 32) u96 96),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2001,Z6438,Z2001,Z2001⟩,⟨(R u117 Z2741 117),Z7179,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z540 u91 91),Z4420,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u57 Z1248 57),(R Z5701 u102 102),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2194,Z6616,Z2194,Z2194⟩,⟨(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128),Z7298,(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128),(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128)⟩⟩,⟨⟨(R u78 Z696 78),Z4688,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1478,Z6044,Z1478,Z1478⟩,⟨(R u48 Z2360 48),Z6829,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3420,Z7470,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3686,Z7746,(R u68 Z162 68)⟩,⟨Z887,(R (R Z5343 u32 32) u96 96),Z887,Z887⟩,⟨(R u4 Z1822 4),Z6309,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2582,Z7019,Z2582,Z2582⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4071 u32 32) u96 96),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1101,Z5572,Z1101,Z1101⟩,⟨(R u48 Z2032 48),Z6493,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u120 (R u117 Z2783 117) 120),Z7198,(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4436 u32 32) u96 96),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1310,Z5777,Z1310,Z1310⟩,⟨Z2230,Z6662,Z2230,Z2230⟩,⟨Z3204,Z7362,Z3204,Z3204⟩⟩,⟨⟨Z712,Z4978,Z712,Z712⟩,⟨Z1533,Z6090,Z1533,Z1533⟩,⟨(R u48 Z2409 48),Z6871,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3471,Z7523,Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3548,Z7601,(R u65 Z24 65)⟩,⟨Z735,Z5030,Z735,Z735⟩,⟨(R u1 Z1677 1),Z6156,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2445,Z6912,Z2445,Z2445⟩⟩,⟨⟨(R u65 Z202 65),Z3761,Z7791,(R u65 Z202 65)⟩,⟨(R u87 Z950 87),Z5417,(R u87 Z950 87),(R u87 Z950 87)⟩,⟨Z1871,Z6358,Z1871,Z1871⟩,⟨(R Z2689 u56 56),Z7079,(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R u65 Z422 65),Z4184,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1128,(R (R Z5611 u32 32) u96 96),Z1128,Z1128⟩,⟨(R u121 Z2128 121),Z6544,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2921 57),Z7251,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u78 Z628 78),(R Z4476 u102 102),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1348,Z5954,Z1348,Z1348⟩,⟨Z2310,Z6749,Z2310,Z2310⟩,⟨Z3325,Z7419,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3591,Z7661,(R u68 (R u65 Z63 65) 68)⟩,⟨Z751,(R (R Z5117 u32 32) u96 96),Z751,Z751⟩,⟨Z1736,Z6212,Z1736,Z1736⟩,⟨(R u64 (R u48 Z2462 48) 64),Z6935,(R u64 (R u48 Z2462 48) 64),(R u64 (R u48 Z2462 48) 64)⟩⟩,⟨⟨(R u78 Z262 78),Z3806,Z7849,(R u78 Z262 78)⟩,⟨(R u68 Z1004 68),(R Z5471 u91 91),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1942,Z6410,Z1942,Z1942⟩,⟨(R u53 Z2722 53),Z7148,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u78 Z478 78),(R (R (R Z4318 u32 32) u91 91) u96 96),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R (R Z1203 u23 23) u32 32),(R (R Z5646 u32 32) u96 96),(R (R Z1203 u23 23) u32 32),(R (R Z1203 u23 23) u32 32)⟩,⟨Z2171,Z6578,Z2171,Z2171⟩,⟨(R u57 Z2954 57),Z7278,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u78 Z684 78),Z4568,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R (R Z1441 u91 91) u96 96),Z6010,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2344,Z6789,Z2344,Z2344⟩,⟨Z3380,Z7449,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3644,Z7718,(R u4 Z149 4)⟩,⟨(R u65 Z840 65),Z5170,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1790,Z6270,Z1790,Z1790⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6979,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u87 Z327 87),Z3877,(R u87 Z327 87),(R u87 Z327 87)⟩,⟨(R u117 (R u87 Z1065 87) 117),(R (R Z5515 u32 32) u96 96),(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨Z2008,Z6454,Z2008,Z2008⟩,⟨(R u117 Z2750 117),Z7184,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R Z545 u91 91),(R (R (R Z4424 u32 32) u96 96) u102 102),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R u121 Z1270 121),Z5723,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2204,Z6632,Z2204,Z2204⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7303,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u78 Z700 78),Z4692,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1496,Z6054,Z1496,Z1496⟩,⟨(R u78 Z2381 78),Z6836,(R u78 Z2381 78),(R u78 Z2381 78)⟩,⟨Z3427,Z7476,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3712,Z7755,(R u68 Z166 68)⟩,⟨Z899,(R (R Z5350 u32 32) u96 96),Z899,Z899⟩,⟨(R u4 Z1831 4),Z6316,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2605,Z7038,Z2605,Z2605⟩⟩,⟨⟨(R u68 Z367 68),Z4084,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1107,(R (R (R Z5587 u32 32) u96 96) u102 102),Z1107,Z1107⟩,⟨(R u120 Z2066 120),Z6502,(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u53 Z2817 53),Z7211,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4440 u32 32) u96 96),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1316,Z5794,Z1316,Z1316⟩,⟨(R Z2239 u123 123),Z6676,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R Z3208 u128 128),Z7373,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z716,(R (R Z4982 u32 32) u96 96),Z716,Z716⟩,⟨(R u78 Z1545 78),Z6110,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2413,Z6886,Z2413,Z2413⟩,⟨Z3489,Z7527,Z3489,Z3489⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35132 ok35132)
