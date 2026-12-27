import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s19709 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 139646903238740) (lf 548869) (lf 548869)) (node (lf 1417261) (lf 1022424877887946778) (lf 1417261) (lf 1417261)) (node (lf 9076798001593970114710) (lf 1044931877553012784) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16510681304)) (node (node (lf 81000834017446539126980612) (lf 9298122878036193493036) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 34638307581975) (lf 5534689832924518449166) (lf 34638307581975) (lf 34638307581975)) (lf 1843297) (lf 3424565)) (node (node (lf 3825410071) (lf 9297996782744185028662) (lf 3825410071) (lf 3825410071)) (node (lf 97926681115941660810297348) (lf 8191075026037589147668) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 15638241481) (lf 3473779)) (node (node (lf 6375530511) (lf 1135033558256894036) (lf 6375530511) (lf 6375530511)) (node (lf 1062962225558880396) (lf 6125039693076896153626) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 132506789224625) (lf 1080962875541815348))) (node (node (node (lf 1089541) (lf 1135026961791287386) (lf 1089541) (lf 1089541)) (node (lf 1062944631225090188) (lf 138001460478012) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 122610245066907) (lf 16980590836)) (node (node (lf 5436088337) (lf 1008906378532012078) (lf 5436088337) (lf 5436088337)) (node (lf 94905178124558541550665754) (lf 6125012664882062114830) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 123709958062288) (lf 3522875)) (node (node (lf 483355) (lf 9298239977124063477814) (lf 483355) (lf 483355)) (node (lf 4899528773) (lf 936830091722686484) (lf 4899528773) (lf 4899528773)) (lf 1941675) (lf 94567060062252)) (node (node (lf 8338730055520019054755) (lf 9298167939321234718810) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1712209) (lf 7969849208440028119066) (lf 1712209) (lf 1712209)) (lf 2007251) (lf 1080963973643681799))) (node (node (node (lf 598033) (lf 1135032459349426276) (lf 598033) (lf 598033)) (node (lf 132503030833297) (lf 8191020978444014092300) (lf 132503030833297) (lf 132503030833297)) (lf 1024091) (lf 3416479)) (node (node (lf 10403094675) (lf 1135030259721961518) (lf 10403094675) (lf 10403094675)) (node (lf 8389107771) (lf 7010555459613533536270) (lf 8389107771) (lf 8389107771)) (lf 130307766132901) (lf 3342681)) (node (node (lf 221205) (lf 9371954898024021098554) (lf 221205) (lf 221205)) (node (lf 15638012101) (lf 8191327227616722354196) (lf 15638012101) (lf 15638012101)) (lf 8389501005) (lf 1135001673023848492)) (node (node (lf 56628003282983) (lf 9298240002412830916708) (lf 56628003282983) (lf 56628003282983)) (node (lf 6107603027) (lf 7969930276531855818784) (lf 6107603027) (lf 6107603027)) (lf 7852564565) (lf 1035930177802911802))) (node (node (node (lf 1646761) (lf 1144008871808188460) (lf 1646761) (lf 1646761)) (node (lf 33538930286629) (lf 8191093036038052151308) (lf 33538930286629) (lf 33538930286629)) (lf 6510338135) (lf 3293463)) (node (node (lf 98966248267908) (lf 8265105214304626065460) (lf 98966248267908) (lf 98966248267908)) (node (lf 12819325111) (lf 7010438369321756573716) (lf 12819325111) (lf 12819325111)) (lf 128108608413863) (lf 3211625)) (node (node (lf 2214813711) (lf 9298167931624653324364) (lf 2214813711) (lf 2214813711)) (node (lf 14698504331) (lf 738672806287671318) (lf 14698504331) (lf 14698504331)) (lf 7449927727) (lf 125353386082350)) (node (node (lf 15637749927) (lf 137998641889300) (lf 15637749927) (lf 15637749927)) (node (lf 52232641372183) (lf 792724797640802342) (lf 52232641372183) (lf 52232641372183)) (lf 2089207) (lf 1135019265209892940)))) (node (node (node (node (lf 1335429) (lf 1008923973335646294) (lf 1335429) (lf 1335429)) (node (lf 33538124849165) (lf 137999447195680) (lf 33538124849165) (lf 33538124849165)) (node (lf 12691792317210438565912) (lf 114354578489400) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 1040507)) (node (node (lf 918828891648401540) (lf 9371954890327439704108) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 135801968320663) (lf 7010429358823966933006) (lf 135801968320663) (lf 135801968320663)) (lf 794713) (lf 3522871)) (node (node (lf 5972893717) (lf 981884780365381686) (lf 5972893717) (lf 5972893717)) (node (lf 1026932878649892996) (lf 738671706776043540) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 8855486620552901755048) (lf 3187075)) (node (node (lf 10551960982613844475918) (lf 8265123247394833252438) (lf 10551960982613844475918) (lf 10551960982613844475918)) (node (lf 14027382927) (lf 8191075029336124031002) (lf 14027382927) (lf 14027382927)) (lf 1085498367919390896) (lf 837769595174993974))) (node (node (node (lf 565253) (lf 1026943869403299936) (lf 565253) (lf 565253)) (node (lf 26941189316623) (lf 1130525566220091472) (lf 26941189316623) (lf 26941189316623)) (lf 1126021967331803290) (lf 140204310257855)) (node (node (lf 11879456911) (lf 918836583665713198) (lf 11879456911) (lf 11879456911)) (node (lf 105015911276699) (lf 7674539167076483022862) (lf 105015911276699) (lf 105015911276699)) (lf 123709555343520) (lf 3195205)) (node (node (lf 120409073868939) (lf 8486421110491804434490) (lf 120409073868939) (lf 120409073868939)) (node (lf 5436416069) (lf 882786895388966932) (lf 5436416069) (lf 5436416069)) (lf 1958059) (lf 837764097616855084)) (node (node (lf 88255274414894044227608580) (lf 9298194960918998990938) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 15101206733) (lf 738678303577374752) (lf 15101206733) (lf 15101206733)) (lf 2023635) (lf 1144014369836744758))) (node (node (node (lf 1253511) (lf 1080990363332509798) (lf 1253511) (lf 1253511)) (node (lf 1466419) (lf 7010438364923710062604) (lf 1466419) (lf 1466419)) (lf 8389402701) (lf 3211529)) (node (node (lf 12013723795) (lf 1144052852273938478) (lf 12013723795) (lf 12013723795)) (node (lf 8389107757) (lf 936826793187835918) (lf 8389107757) (lf 8389107757)) (lf 9003074085041039229124) (lf 3539291)) (node (node (lf 2214764557) (lf 9372026955618059157562) (lf 2214764557) (lf 2214764557)) (node (lf 1663051) (lf 693636810013884438) (lf 1663051) (lf 1663051)) (lf 16980517101) (lf 100064484048942)) (node (node (lf 819747502366670982) (lf 9372081028500401651824) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 14430134419) (lf 7231871364596804927524) (lf 14430134419) (lf 14430134419)) (lf 2007269) (lf 1135009369739460666))) (node (node (node (lf 10403029131) (lf 8855247897879028072492) (lf 10403029131) (lf 10403029131)) (node (lf 93091568025198314593337380) (lf 792710504258076684) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 8523604059) (lf 3490079)) (node (node (lf 5838921751) (lf 9298140896832749518900) (lf 5838921751) (lf 5838921751)) (node (lf 12819243169) (lf 6125012668180596998164) (lf 12819243169) (lf 12819243169)) (lf 9076843046387410583718) (lf 3391851)) (node (node (lf 4228128791) (lf 1135024762163740756) (lf 4228128791) (lf 4228128791)) (node (lf 5167996941) (lf 7674593214670058078230) (lf 5167996941) (lf 5167996941)) (lf 1974511) (lf 138547525812270)) (node (node (lf 1400875) (lf 1130512368053829652) (lf 1400875) (lf 1400875)) (node (lf 119311441748119) (lf 936839987327336486) (lf 119311441748119) (lf 119311441748119)) (lf 17114783975) (lf 117656804573268)))) (node (node (node (node (lf 1597575) (lf 1135024762902249558) (lf 1597575) (lf 1597575)) (node (lf 97318390292621) (lf 137999715631140) (lf 97318390292621) (lf 97318390292621)) (node (lf 15101272279) (lf 936853181466918968) (lf 15101272279) (lf 15101272279)) (lf 2089211)) (node (node (lf 1187857) (lf 9372080991117006307372) (lf 1187857) (lf 1187857)) (node (lf 1107986125593821334) (lf 5903633721598635327502) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 6510288977) (lf 3277113)) (node (node (lf 10268893333) (lf 8855401025763917086774) (lf 10268893333) (lf 10268893333)) (node (lf 12027664485213765386246) (lf 7969732111551181389844) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 811083) (lf 3383707)) (node (node (lf 794657) (lf 8855446079352376918102) (lf 794657) (lf 794657)) (node (lf 14966907023) (lf 7010555466210603302938) (lf 14966907023) (lf 14966907023)) (lf 958547) (lf 981884783251111990))) (node (node (node (lf 1613957) (lf 1080987064931844192) (lf 1613957) (lf 1613957)) (node (lf 91277957943850287122137102) (lf 5903597691702104670220) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 6510305357) (lf 1148555360443547838)) (node (node (lf 14026940557) (lf 1135009369000722478) (lf 14026940557) (lf 14026940557)) (node (lf 1126004372998013082) (lf 7010483402019495477262) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 1892579) (lf 3244369)) (node (node (lf 119859250946186) (lf 1135009369000935482) (lf 119859250946186) (lf 119859250946186)) (node (lf 7047094345) (lf 999880487445430292) (lf 7047094345) (lf 7047094345)) (lf 1663147) (lf 963864887183458348)) (node (node (lf 125905692598437) (lf 9298185957018279116896) (lf 125905692598437) (lf 125905692598437)) (node (lf 16175079633) (lf 792721499374354464) (lf 16175079633) (lf 16175079633)) (lf 1859795) (lf 102263507550266))) (node (node (node (lf 1253509) (lf 1144040758250029158) (lf 1253509) (lf 1253509)) (node (lf 12282405043) (lf 7010456379322219577356) (lf 12282405043) (lf 12282405043)) (lf 696397) (lf 3326217)) (node (node (lf 7748434236364146507923) (lf 8043618184630142189620) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 69823216705591) (lf 8560226076996030562318) (lf 69823216705591) (lf 69823216705591)) (lf 9003074083391570215076) (lf 3391845)) (node (node (lf 270349) (lf 1008918473160163404) (lf 270349) (lf 270349)) (node (lf 6107521035) (lf 6125039690877872898070) (lf 6107521035) (lf 6107521035)) (lf 15906676941) (lf 112159112134702)) (node (node (lf 1384489) (lf 1022405085738827788) (lf 1384489) (lf 1384489)) (node (lf 46734814781461) (lf 855774093315080228) (lf 46734814781461) (lf 46734814781461)) (lf 16443547829) (lf 112159246417996))) (node (node (node (lf 11476787339) (lf 8855256905078282829868) (lf 11476787339) (lf 11476787339)) (node (lf 134152566751396) (lf 8560081960708442816524) (lf 134152566751396) (lf 134152566751396)) (lf 140202833862875) (lf 3375405)) (node (node (lf 118209782145171) (lf 9298167918430513791028) (lf 118209782145171) (lf 118209782145171)) (node (lf 12752126112) (lf 7674539170375017906196) (lf 12752126112) (lf 12752126112)) (lf 13282128667113555558440) (lf 3285391)) (node (node (lf 6375858209) (lf 1144034160575987796) (lf 6375858209) (lf 6375858209)) (node (lf 112713566560397) (lf 936831191234314262) (lf 112713566560397) (lf 112713566560397)) (lf 1974385) (lf 819754097288069172)) (node (node (lf 3959808043) (lf 1022407285433204758) (lf 3959808043) (lf 3959808043)) (node (lf 135804250415255) (lf 7674701309857208188966) (lf 135804250415255) (lf 135804250415255)) (lf 16577781943) (lf 123154362794068)))) (node (node (node (node (lf 1335443) (lf 1026940570734198874) (lf 1335443) (lf 1335443)) (node (lf 792728653582860428) (lf 124806381404208) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 15101272265) (lf 999903577189630012) (lf 15101272265) (lf 15101272265)) (lf 1024117)) (node (node (lf 5435957263) (lf 1080962874132037678) (lf 5435957263) (lf 5435957263)) (node (lf 1405154423445192728) (lf 7674521152677973508110) (lf 1405154423445192728) (lf 1405154423445192728)) (lf 123710025179345) (lf 3391803)) (node (node (lf 14563877013) (lf 9298167919530025418806) (lf 14563877013) (lf 14563877013)) (node (lf 15503777987) (lf 7674638249566820237332) (lf 15503777987) (lf 15503777987)) (lf 1958125) (lf 3506559)) (node (node (lf 123156108083344) (lf 9298194958719975735382) (lf 123156108083344) (lf 123156108083344)) (node (lf 1071971074081079438) (lf 999883785980280858) (lf 1071971074081079438) (lf 1071971074081079438)) (lf 111830139851395718072385586) (lf 1026920779659116598))) (node (node (node (lf 1171591) (lf 1144037459715145824) (lf 1171591) (lf 1171591)) (node (lf 62125695688749) (lf 5682263784414951669772) (lf 62125695688749) (lf 62125695688749)) (lf 8389353557) (lf 8523849825)) (node (node (lf 1204243) (lf 131948912214062) (lf 1204243) (lf 1204243)) (node (lf 4094124085) (lf 6125057700878335901710) (lf 4094124085) (lf 4094124085)) (lf 57731139018789) (lf 3178841)) (node (node (lf 4093911067) (lf 9298140900131284402234) (lf 4093911067) (lf 4093911067)) (node (lf 14564270279) (lf 8191210134026410508308) (lf 14564270279) (lf 14564270279)) (lf 7584194637) (lf 1026915281966759980)) (node (node (lf 8412490009117514285188) (lf 9371981940512506298464) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 132506252353681) (lf 999887084515196960) (lf 132506252353681) (lf 132506252353681)) (lf 2007157) (lf 1008908580038639674))) (node (node (node (lf 1384593) (lf 1144046255808168048) (lf 1384593) (lf 1384593)) (node (lf 12550856883) (lf 8191075021639542636556) (lf 12550856883) (lf 12550856883)) (lf 53332690034775) (lf 3277077)) (node (node (lf 810731505810817156) (lf 9371783757939645825076) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 4228309039) (lf 6051207677487115059220) (lf 4228309039) (lf 4228309039)) (lf 108203214782563847118798886) (lf 3408231)) (node (node (lf 499733) (lf 1144026463994544204) (lf 499733) (lf 499733)) (node (lf 1663171) (lf 7969714098252183502870) (lf 1663171) (lf 1663171)) (lf 15906480301) (lf 119855827861550)) (node (node (lf 7046832169) (lf 1130507969604599822) (lf 7046832169) (lf 7046832169)) (node (lf 5704818709) (lf 936838887815741476) (lf 5704818709) (lf 5704818709)) (lf 8523800631) (lf 1008918475643289676))) (node (node (node (lf 7453250302387237781643) (lf 9297996777246626889772) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1499191) (lf 999876089398919180) (lf 1499191) (lf 1499191)) (lf 140202699612375) (lf 3408175)) (node (node (lf 963870386017198214) (lf 9298194940028278063156) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 13624729795) (lf 720657307998093332) (lf 13624729795) (lf 13624729795)) (lf 132506789404841) (lf 3539313)) (node (node (lf 4228079631) (lf 1135030259721961556) (lf 4228079631) (lf 4228079631)) (node (lf 1062963875027697860) (lf 7674701301061115166742) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 7583965233) (lf 98964972666932)) (node (node (lf 11611234443) (lf 999881587292880918) (lf 11611234443) (lf 11611234443)) (node (lf 8191327264458147414166) (lf 891809487940714544) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 135256306680024) (lf 131950321729620))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 139647037456468) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 33538393350181) (lf 1130493677161185312) (lf 33538393350181) (lf 33538393350181)) (node (lf 1777753) (lf 8560289146082511536176) (lf 1777753) (lf 1777753)) (lf 16376463576)) (node (node (lf 774698310208405636) (lf 9298140892434703007788) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 93696104730988573316399126) (lf 5682263785514463297550) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 794719) (lf 3473717)) (node (node (lf 5972893719) (lf 9371783759039157452854) (lf 5972893719) (lf 5972893719)) (node (lf 97926681115943860034904068) (lf 8560009907512451268628) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 15638241449) (lf 3506547)) (node (node (lf 6375858191) (lf 1135039055815114836) (lf 6375858191) (lf 6375858191)) (node (lf 1062963875027648652) (lf 720660606801412122) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 1085498367919587536) (lf 1135006071070359604))) (node (node (node (lf 106501) (lf 1135026961925505114) (lf 106501) (lf 106501)) (node (lf 1062946280693858444) (lf 124807723647036) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 122610245001371) (lf 16980590828)) (node (node (lf 5436219409) (lf 1080963973643681838) (lf 5436219409) (lf 5436219409)) (node (lf 94905178124558541550600218) (lf 6493947546356924235790) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 123709958062240) (lf 3350935)) (node (node (lf 745499) (lf 9372026953419035902006) (lf 745499) (lf 745499)) (node (lf 5436416071) (lf 972858889278521364) (lf 5436416071) (lf 5436416071)) (lf 1958115) (lf 810742499852582956)) (node (node (lf 1351717) (lf 9371954915616207143002) (lf 1351717) (lf 1351717)) (node (lf 12396644407632368042000) (lf 8191210137324945391642) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 2007219) (lf 1080963975187660854))) (node (node (node (lf 79791760605869320014184452) (lf 1135032459483644004) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 16174686377) (lf 5903633720499123699724) (lf 16174686377) (lf 16174686377)) (lf 6510256205) (lf 3514795)) (node (node (lf 12013707411) (lf 1144037459110920238) (lf 12013707411) (lf 12013707411)) (node (lf 4094074925) (lf 78069352562702) (lf 4094074925) (lf 4094074925)) (lf 134705812644037) (lf 3391835)) (node (node (lf 4093861901) (lf 9298185936127558189114) (lf 4093861901) (lf 4093861901)) (node (lf 14564335817) (lf 5903651740395191353366) (lf 14564335817) (lf 14564335817)) (lf 8389500973) (lf 1135001673158066220)) (node (node (lf 56628003266595) (lf 9298240003512342544486) (lf 56628003266595) (lf 56628003266595)) (node (lf 6107619411) (lf 8191327234213792120864) (lf 6107619411) (lf 6107619411)) (lf 7852564533) (lf 1080966174076698682))) (node (node (node (lf 7379454317793767374980) (lf 6862999537914772619308) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 33538930286613) (lf 747674507984289804) (lf 33538930286613) (lf 33538930286613)) (lf 8523620447) (lf 3326231)) (node (node (lf 1237015) (lf 9298122882434240004148) (lf 1237015) (lf 1237015)) (node (lf 17114325179) (lf 7231799298206673846292) (lf 17114325179) (lf 17114325179)) (lf 9076870068535266394310) (lf 3309929)) (node (node (lf 4228128795) (lf 9298239989218691383372) (lf 4228128795) (lf 4228128795)) (node (lf 1679437) (lf 7010501420816051503126) (lf 1679437) (lf 1679437)) (lf 8523735087) (lf 126452763508782)) (node (node (lf 11879653541) (lf 1130507970007253012) (lf 11879653541) (lf 11879653541)) (node (lf 103367511432038939215151174) (lf 792724797909237798) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 2023655) (lf 1135019265344110668)))) (node (node (node (node (lf 1138823) (lf 1035945570965700694) (lf 1138823) (lf 1138823)) (node (lf 90673421238059478307651620) (lf 1022424878290599968) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12691760790363645214744) (lf 118753161871416) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 1007707)) (node (node (lf 1171471) (lf 9298185928430976794668) (lf 1171471) (lf 1171471)) (node (lf 855784546461073558) (lf 7674512145478718750734) (lf 855784546461073558) (lf 855784546461073558)) (lf 6510288929) (lf 3178809)) (node (node (lf 3825475609) (lf 1008906378532257846) (lf 3825475609) (lf 3825475609)) (node (lf 1630279) (lf 7010501419716539875348) (lf 1630279) (lf 1630279)) (lf 893027) (lf 3219847)) (node (node (lf 10551960982613441822734) (lf 8855419057754612645974) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 16040845521) (lf 8191093043734633545754) (lf 16040845521) (lf 16040845521)) (lf 1085498367650955440) (lf 837769595309211702))) (node (node (node (lf 1155205) (lf 1035951068523839584) (lf 1155205) (lf 1155205)) (node (lf 34637904994319) (lf 1044959922079203408) (lf 34637904994319) (lf 34637904994319)) (lf 1126020317460381850) (lf 140203773386943)) (node (node (lf 14026940559) (lf 102260219002926) (lf 14026940559) (lf 14026940559)) (node (lf 105015911211163) (lf 8191048001141289992206) (lf 105015911211163) (lf 105015911211163)) (lf 827491) (lf 3260741)) (node (node (lf 102264984453258) (lf 1008908577555513402) (lf 102264984453258) (lf 102264984453258)) (node (lf 5973286981) (lf 891794094777925652) (lf 5973286981) (lf 5973286981)) (lf 1859787) (lf 837764097751072812)) (node (node (lf 95119098552483) (lf 9298239996915272777818) (lf 95119098552483) (lf 95119098552483)) (node (lf 16174948557) (lf 738678303845810208) (lf 16174948557) (lf 16174948557)) (lf 2023603) (lf 1144014369970962486))) (node (node (node (lf 1384583) (lf 1135033558861054054) (lf 1384583) (lf 1384583)) (node (lf 3691421747) (lf 5903651734897633214476) (lf 3691421747) (lf 3691421747)) (lf 794701) (lf 3227913)) (node (node (lf 14161207443) (lf 8264961099116549947444) (lf 14161207443) (lf 14161207443)) (node (lf 1564735) (lf 999877188910546958) (lf 1564735) (lf 1564735)) (lf 9003074085041039229092) (lf 3318163)) (node (node (lf 4093911061) (lf 9372080998813587701818) (lf 4093911061) (lf 4093911061)) (node (lf 5167996995) (lf 7010456384819777716246) (lf 5167996995) (lf 5167996995)) (lf 16175177933) (lf 100064618266670)) (node (node (lf 1035920284480454790) (lf 666609717308719116) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14698569923) (lf 792723698397610020) (lf 14698569923) (lf 14698569923)) (lf 2007221) (lf 1144016568860000314))) (node (node (node (lf 11476770955) (lf 9297969755648862617644) (lf 11476770955) (lf 11476770955)) (node (lf 93091568025196665124454420) (lf 7231916387398939181068) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 8523604055) (lf 3522847)) (node (node (lf 84023517546404981246148614) (lf 8412724202890844700724) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1556656) (lf 6493947549655459119124) (lf 1556656) (lf 1556656)) (lf 9076870067985174806694) (lf 3441003)) (node (node (lf 6375612439) (lf 1008926169741606996) (lf 6375612439) (lf 6375612439)) (node (lf 44535388872717) (lf 792716001816215574) (lf 44535388872717) (lf 44535388872717)) (lf 17114718439) (lf 139646903238702)) (node (node (lf 3154485291) (lf 1130517865612050452) (lf 3154485291) (lf 3154485291)) (node (lf 122610110881991) (lf 855775192826740774) (lf 122610110881991) (lf 122610110881991)) (lf 17114783959) (lf 119855693643860)))) (node (node (node (node (lf 1204363) (lf 1144031962157006934) (lf 1204363) (lf 1204363)) (node (lf 95119232770189) (lf 1130517866685792292) (lf 95119232770189) (lf 95119232770189)) (node (lf 123709622509721) (lf 999913472794427448) (lf 123709622509721) (lf 123709622509721)) (lf 2056411)) (node (node (lf 1140973581) (lf 819754091852234798) (lf 1140973581) (lf 1140973581)) (node (lf 1107989974220062870) (lf 6493929531958414721038) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 53332287299617) (lf 3309881)) (node (node (lf 10805780631) (lf 8855419040162426601526) (lf 10805780631) (lf 10805780631)) (node (lf 98531217821732469624815622) (lf 747678905762365460) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 811051) (lf 3408255)) (node (node (lf 6509830169) (lf 9298167937122211463254) (lf 6509830169) (lf 6509830169)) (node (lf 16040845455) (lf 8191147086930162090010) (lf 16040845455) (lf 16040845455)) (lf 958515) (lf 1008906381015384118))) (node (node (node (lf 122887) (lf 1135030260326170720) (lf 122887) (lf 122887)) (node (lf 91277957943849737030778894) (lf 6124958620587021942796) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 8389402715) (lf 1148555359906676926)) (node (node (lf 11879587985) (lf 1144016568389681198) (lf 11879587985) (lf 11879587985)) (node (lf 1126002723126591642) (lf 7674566188674247294990) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 1859779) (lf 3424599)) (node (node (lf 981886983751221386) (lf 8855401027962940342330) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 7047159881) (lf 1044916484390223892) (lf 7047159881) (lf 7047159881)) (lf 9224444023323630321834) (lf 1008900883457245228)) (node (node (lf 125906229469349) (lf 9371972933313251541088) (lf 125906229469349) (lf 125906229469349)) (node (lf 15101206673) (lf 87964957212704) (lf 15101206673) (lf 15101206673)) (lf 1859763) (lf 102263641767994))) (node (node (node (lf 1384581) (lf 1135039056419192944) (lf 1384581) (lf 1384581)) (node (lf 12550840499) (lf 8191048000041778364428) (lf 12550840499) (lf 12550840499)) (lf 1024085) (lf 3244301)) (node (node (lf 1220629) (lf 8264979113515059462196) (lf 1220629) (lf 1220629)) (node (lf 4228341807) (lf 8191327224318187470862) (lf 4228341807) (lf 4228341807)) (lf 1892455) (lf 3424613)) (node (node (lf 499745) (lf 1035940071327039564) (lf 499745) (lf 499745)) (node (lf 1679563) (lf 720658407778156566) (lf 1679563) (lf 1679563)) (lf 15906676909) (lf 8926167086)) (node (node (lf 2751782949) (lf 792710506875322380) (lf 2751782949) (lf 2751782949)) (node (lf 5973385285) (lf 936838887815708708) (lf 5973385285) (lf 5973385285)) (lf 2023543) (lf 963882479503720524))) (node (node (node (lf 13624270987) (lf 9297978762848117375020) (lf 13624270987) (lf 13624270987)) (node (lf 134152566751380) (lf 855760899175546892) (lf 134152566751380) (lf 134152566751380)) (lf 15101321431) (lf 3440941)) (node (node (lf 819738705199775878) (lf 9371954894725486215220) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1441952) (lf 8191048004439824875540) (lf 1441952) (lf 1441952)) (lf 132506789404901) (lf 3375473)) (node (node (lf 1812127759) (lf 1026943867054456916) (lf 1812127759) (lf 1812127759)) (node (lf 114912724033677) (lf 855766396733718550) (lf 114912724033677) (lf 114912724033677)) (lf 7584161873) (lf 837768495663366196)) (node (node (lf 3154468875) (lf 1130493676490096662) (lf 3154468875) (lf 3154468875)) (node (lf 122609976631447) (lf 96761050234928) (lf 122609976631447) (lf 122609976631447)) (lf 16577650871) (lf 125353251864660)))) (node (node (node (node (lf 1597587) (lf 1026940570868416602) (lf 1597587) (lf 1597587)) (node (lf 1062946280693907620) (lf 138000520937520) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 15101272217) (lf 1044939574134423612) (lf 15101272217) (lf 15101272217)) (lf 1024061)) (node (node (lf 3288473613) (lf 1135006070465789998) (lf 3288473613) (lf 3288473613)) (node (lf 1405154423310975000) (lf 7969669057857863204878) (lf 1405154423310975000) (lf 1405154423310975000)) (lf 123710025179297) (lf 3440955)) (node (node (lf 14563942553) (lf 9371954895824997842998) (lf 14563942553) (lf 14563942553)) (node (lf 15503909063) (lf 8560081965106489327636) (lf 15503909063) (lf 15503909063)) (lf 1941731) (lf 3539327)) (node (node (lf 2617548835) (lf 9298239994716249522262) (lf 2617548835) (lf 2617548835)) (node (lf 1071978771065159822) (lf 855768595756974106) (lf 1071978771065159822) (lf 1071978771065159822)) (lf 2023669) (lf 1035927978779656246))) (node (node (node (lf 1237127) (lf 1035953267547095140) (lf 1237127) (lf 1237127)) (node (lf 11879686313) (lf 5903624713299868942348) (lf 11879686313) (lf 11879686313)) (lf 745557) (lf 8523751521)) (node (node (lf 1543675923) (lf 138546787287086) (lf 1543675923) (lf 1543675923)) (node (lf 68723570860085) (lf 738668408241160206) (lf 68723570860085) (lf 68723570860085)) (lf 107598678076773038304280644) (lf 3211609)) (node (node (lf 270363) (lf 9371927876426256826426) (lf 270363) (lf 270363)) (node (lf 15638012103) (lf 8191237155624174780436) (lf 15638012103) (lf 15638012103)) (lf 8389501029) (lf 1035922481221517356)) (node (node (lf 8412526037914533249156) (lf 9298240000213807661152) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8855446076609772716176) (lf 1044923081459990560) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 8389566565) (lf 1008908580172857402))) (node (node (node (lf 1646737) (lf 1144052852743716988) (lf 1646737) (lf 1646737)) (node (lf 12550824099) (lf 6125057699778824273932) (lf 12550824099) (lf 12550824099)) (lf 69825498701915) (lf 3162391)) (node (node (lf 83572884127876) (lf 9298077846437966217268) (lf 83572884127876) (lf 83572884127876)) (node (lf 69823216672815) (lf 6124994653782087483412) (lf 69823216672815) (lf 69823216672815)) (lf 131407277777063) (lf 3424615)) (node (node (lf 499725) (lf 8265123241897275113548) (lf 499725) (lf 499725)) (node (lf 1794251) (lf 8191075027137100775446) (lf 1794251) (lf 1794251)) (lf 8523751535) (lf 123154228576302)) (node (node (lf 7046897705) (lf 1022424877082640398) (lf 7046897705) (lf 7046897705)) (node (lf 1761367) (lf 972867685371576356) (lf 1761367) (lf 1761367)) (lf 7986798679) (lf 1008918475777507404))) (node (node (node (lf 1155085) (lf 9371783753541599313964) (lf 1155085) (lf 1155085)) (node (lf 34638441930791) (lf 8191210129628363997196) (lf 34638441930791) (lf 34638441930791)) (lf 17114587355) (lf 3440943)) (node (node (lf 963870385950048390) (lf 9298239976024551850036) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1613893) (lf 720657308266528788) (lf 1613893) (lf 1613893)) (lf 15638257865) (lf 3359091)) (node (node (lf 6375563279) (lf 1144037459110920276) (lf 6375563279) (lf 6375563279)) (node (lf 936861435992506508) (lf 8191210135125922136086) (lf 936861435992506508) (lf 936861435992506508)) (lf 111225344864161882050265136) (lf 1008905281503756340)) (node (node (lf 12550758563) (lf 1022405086678351898) (lf 12550758563) (lf 12550758563)) (node (lf 9076798002144061571222) (lf 936845484885508144) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 16510779624) (lf 131950455947348))))) (node (node (node (node (node (lf 1138821) (lf 981902375571374166) (lf 1138821) (lf 1138821)) (node (lf 26941055082509) (lf 137999447162912) (lf 26941055082509) (lf 26941055082509)) (node (lf 53332287348821) (lf 104457765879864) (lf 53332287348821) (lf 53332287348821)) (lf 2056315)) (node (node (lf 918813498284261508) (lf 8855446056262632734764) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 135802505322663) (lf 5903624714399380570126) (lf 135802505322663) (lf 135802505322663)) (lf 6510338137) (lf 3408183)) (node (node (lf 2214797333) (lf 918834385179476022) (lf 2214797333) (lf 2214797333)) (node (lf 918844288368394372) (lf 6125057704176870785044) (lf 918844288368394372) (lf 918844288368394372)) (lf 16175145161) (lf 3252619)) (node (node (lf 10551960982613844508694) (lf 1144046255204073556) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 14966989003) (lf 7010483408616565243930) (lf 14966989003) (lf 14966989003)) (lf 1085498367919587504) (lf 1135006071204577332))) (node (node (node (lf 172037) (lf 1144034161180262490) (lf 172037) (lf 172037)) (node (lf 26941189349415) (lf 138002668585020) (lf 26941189349415) (lf 26941189349415)) (lf 1126021967331868874) (lf 2089087)) (node (node (lf 9731956877) (lf 1135007169977434158) (lf 9731956877) (lf 9731956877)) (node (lf 94905178115550791936065562) (lf 693632411967373326) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 123709957996704) (lf 3547567)) (node (node (lf 6107389979) (lf 9372080996614564446262) (lf 6107389979) (lf 6107389979)) (node (lf 5973286983) (lf 1044916484390191124) (lf 5973286983) (lf 5973286983)) (lf 2056431) (lf 819749699107340332)) (node (node (lf 55528894341157) (lf 9298185953719744233562) (lf 55528894341157) (lf 55528894341157)) (node (lf 12396716473473078722576) (lf 8191291202118238208026) (lf 12396716473473078722576) (lf 12396716473473078722576)) (lf 2056439) (lf 1135007170581987382))) (node (node (node (lf 1106053) (lf 1144039658604183652) (lf 1106053) (lf 1106053)) (node (lf 16174686353) (lf 6124994649384040972300) (lf 16174686353) (lf 16174686353)) (lf 8389402709) (lf 3383707)) (node (node (lf 14161191059) (lf 1135039055815114798) (lf 14161191059) (lf 14161191059)) (node (lf 68723570810925) (lf 936826793187803150) (lf 68723570810925) (lf 68723570810925)) (lf 134705812644005) (lf 3440987)) (node (node (lf 221197) (lf 9298194943326812946490) (lf 221197) (lf 221197)) (node (lf 15638077641) (lf 6125012669280108625942) (lf 15638077641) (lf 15638077641)) (lf 7315497005) (lf 1144008872278605868)) (node (node (lf 56628540203047) (lf 9372026979807314968678) (lf 56628540203047) (lf 56628540203047)) (node (lf 14698602707) (lf 747687702123823140) (lf 14698602707) (lf 14698602707)) (lf 7852433461) (lf 1080966174210916410))) (node (node (node (lf 1006739467) (lf 7896017206044386557996) (lf 1006739467) (lf 1006739467)) (node (lf 31339638464533) (lf 7010510422517748121612) (lf 31339638464533) (lf 31339638464533)) (lf 69825364451415) (lf 3391773)) (node (node (lf 5838675991) (lf 9371909858729212428340) (lf 5838675991) (lf 5838675991)) (node (lf 17114325175) (lf 8191029990041315360788) (lf 17114325175) (lf 17114325175)) (lf 9076870068535266394278) (lf 3342697)) (node (node (lf 6375612443) (lf 1008923970718318676) (lf 6375612443) (lf 6375612443)) (node (lf 44535388921925) (lf 747680005542428694) (lf 44535388921925) (lf 44535388921925)) (lf 16175194343) (lf 131950321729582)) (node (node (lf 15637749925) (lf 1022424877485293588) (lf 15637749925) (lf 15637749925)) (node (lf 103367511432038939215151126) (lf 91263492096038) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 2023639) (lf 1144026464464650316)))) (node (node (node (node (lf 1204359) (lf 1080981567373705302) (lf 1204359) (lf 1204359)) (node (lf 90673421238059478307651596) (lf 1130525562998865952) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12691792317210438467608) (lf 122052099407928) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 1007675)) (node (node (lf 3154255887) (lf 9298194935630231552044) (lf 3154255887) (lf 3154255887)) (node (lf 1107989974220161190) (lf 8191020979543525720078) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 794705) (lf 3211577)) (node (node (lf 5972959257) (lf 1080963973643927606) (lf 5972959257) (lf 5972959257)) (node (lf 56630687899719) (lf 7231862348601457147924) (lf 56630687899719) (lf 56630687899719)) (lf 893003) (lf 3416479)) (node (node (lf 1318945) (lf 9298140915524447191126) (lf 1318945) (lf 1318945)) (node (lf 14966988943) (lf 7010510430214329516058) (lf 14966988943) (lf 14966988943)) (lf 1085497268139327664) (lf 918834388467810358))) (node (node (node (lf 1220741) (lf 1035951068658057312) (lf 1220741) (lf 1220741)) (node (lf 91277957943850287122169894) (lf 1130531063778312272) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 9224371956382669815962) (lf 1148555360443678942)) (node (node (lf 10805715085) (lf 1008908577555300398) (lf 10805715085) (lf 10805715085)) (node (lf 1126004372998078634) (lf 6125039686479826386958) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 843875) (lf 3342661)) (node (node (lf 119857170497674) (lf 1035930175722389562) (lf 119857170497674) (lf 119857170497674)) (node (lf 7047028805) (lf 936830091722719252) (lf 7047028805) (lf 7047028805)) (lf 1859755) (lf 918828890909671468)) (node (node (lf 99517413499043) (lf 9372026973210245202010) (lf 99517413499043) (lf 99517413499043)) (node (lf 14027432081) (lf 747685502832132128) (lf 14027432081) (lf 14027432081)) (lf 2056403) (lf 918836587491065914))) (node (node (node (lf 1646727) (lf 1135033558995271782) (lf 1646727) (lf 1646727)) (node (lf 3959857203) (lf 6125012663782550487052) (lf 3959857203) (lf 3959857203)) (lf 1024097) (lf 3260681)) (node (node (lf 12013756563) (lf 9297978767246163886132) (lf 12013756563) (lf 12013756563)) (node (lf 34638576148527) (lf 8191210130727875624974) (lf 34638576148527) (lf 34638576148527)) (lf 8707908163813707907236) (lf 3514795)) (node (node (lf 270357) (lf 963882476215369804) (lf 270357) (lf 270357)) (node (lf 6107537483) (lf 7674539171474529533974) (lf 6107537483) (lf 6107537483)) (lf 16175177901) (lf 102263507337262)) (node (node (lf 8486322021408760414342) (lf 1022398488668962828) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14698569875) (lf 8191147092427720228900) (lf 14698569875) (lf 14698569875)) (lf 16980549861) (lf 1144016568994218042))) (node (node (node (lf 13624254603) (lf 9371756731943835041836) (lf 13624254603) (lf 13624254603)) (node (lf 134702322458773) (lf 7674638245168773726220) (lf 134702322458773) (lf 134702322458773)) (lf 123710025195735) (lf 3195173)) (node (node (lf 118207768879251) (lf 8486511179185817124916) (lf 118207768879251) (lf 118207768879251)) (node (lf 1556640) (lf 693635710502256660) (lf 1556640) (lf 1556640)) (lf 1908841) (lf 3457387)) (node (node (lf 4228128783) (lf 1080983764853276756) (lf 4228128783) (lf 4228128783)) (node (lf 5167947789) (lf 7010555464011580047382) (lf 5167947789) (lf 5167947789)) (lf 1958119) (lf 139647037456430)) (node (node (lf 3959791659) (lf 1130525562193559572) (lf 3959791659) (lf 3959791659)) (node (lf 135804250415303) (lf 882796790993616934) (lf 135804250415303) (lf 135804250415303)) (lf 17114783927) (lf 119855827861588)))) (node (node (node (node (lf 1335435) (lf 1008926172224684122) (lf 1335435) (lf 1335435)) (node (lf 97318390243469) (lf 1130525563267301412) (lf 97318390243469) (lf 97318390243469)) (node (lf 14564384969) (lf 936853181466918972) (lf 14564384969) (lf 14564384969)) (lf 2056379)) (node (node (lf 2214731791) (lf 837768490630152238) (lf 2214731791) (lf 2214731791)) (node (lf 9076653868811560468630) (lf 675618013457858574) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 6510288929) (lf 3326265)) (node (node (lf 14563877015) (lf 9298140897932261146678) (lf 14563877015) (lf 14563877015)) (node (lf 12027736550504451858438) (lf 7010510426915794632724) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 614443) (lf 3441023)) (node (node (lf 15100813465) (lf 9371954913417183887446) (lf 15100813465) (lf 15100813465)) (node (lf 1071978771065159878) (lf 84666422329370) (lf 1071978771065159878) (lf 1071978771065159878)) (lf 974899) (lf 1008906381149601846))) (node (node (node (lf 188423) (lf 1135030260460388448) (lf 188423) (lf 188423)) (node (lf 1450033) (lf 639588116927201292) (lf 1450033) (lf 1450033)) (lf 794715) (lf 9408965512754617893054)) (node (node (lf 14027071633) (lf 112155823800366) (lf 14027071633) (lf 14027071633)) (node (lf 9224227823600260169882) (lf 7969714093854136991758) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 1859747) (lf 3473751)) (node (node (lf 2214813717) (lf 9298122885732774887482) (lf 2214813717) (lf 2214813717)) (node (lf 13490512069) (lf 7674701299961603538964) (lf 13490512069) (lf 13490512069)) (lf 1941613) (lf 1008900880973791239)) (node (node (lf 125906229502117) (lf 8855473106447699329120) (lf 125906229502117) (lf 125906229502117)) (node (lf 16174948497) (lf 972865486348288032) (lf 16174948497) (lf 16174948497)) (lf 1728691) (lf 963872583899070522))) (node (node (node (lf 1646725) (lf 1135039056553410672) (lf 1646725) (lf 1646725)) (node (lf 12148170915) (lf 6125039685380314759180) (lf 12148170915) (lf 12148170915)) (lf 1024077) (lf 3178773)) (node (node (lf 5704687637) (lf 8855274923874838855732) (lf 5704687637) (lf 5704687637)) (node (lf 69823216705583) (lf 5682272796012252938260) (lf 69823216705583) (lf 69823216705583)) (lf 57731273252903) (lf 3457381)) (node (node (lf 4093812749) (lf 1080976068271833164) (lf 4093812749) (lf 4093812749)) (node (lf 13758980291) (lf 7010483406417541988374) (lf 13758980291) (lf 13758980291)) (lf 16980484301) (lf 117656670355502)) (node (node (lf 3825541159) (lf 124803965485068) (lf 3825541159) (lf 3825541159)) (node (lf 5973385237) (lf 855774093315112996) (lf 5973385237) (lf 5973385237)) (lf 8523800679) (lf 981896877879017548))) (node (node (node (lf 11476885643) (lf 8264979109117012951084) (lf 11476885643) (lf 11476885643)) (node (lf 1098977826827436180) (lf 882782497342455820) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 17114603743) (lf 3457325)) (node (node (lf 963853893275631750) (lf 9298185932829023305780) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 4765294659) (lf 6051252713483388846100) (lf 4765294659) (lf 4765294659)) (lf 15638257893) (lf 3408241)) (node (node (lf 4228079639) (lf 1035951066443415636) (lf 4228079639) (lf 4228079639)) (node (lf 130306155323533) (lf 936831191234347030) (lf 130306155323533) (lf 130306155323533)) (lf 7584161841) (lf 837768495797583924)) (node (node (lf 11611234467) (lf 1022424877619511318) (lf 11611234467) (lf 11611234467)) (node (lf 122609976533143) (lf 855780690384879664) (lf 122609976533143) (lf 122609976533143)) (lf 16577798361) (lf 125353386082388)))) (node (node (node (node (lf 1597603) (lf 1035947770123173978) (lf 1597603) (lf 1597603)) (node (lf 8707655931444491223180) (lf 1130507971886301232) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1008925627905540248) (lf 1044949469739221052) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 139105000128748)) (node (node (lf 5435957261) (lf 1144013269854748718) (lf 5435957261) (lf 5435957261)) (node (lf 1531963) (lf 8191029986742780477454) (lf 1531963) (lf 1531963)) (lf 123710025113761) (lf 3473723)) (node (node (lf 972865490711134356) (lf 8855464076158700388406) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 8486466154191170060422) (lf 81367887446036) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 2056429) (lf 100064484048903)) (node (node (lf 11208532131) (lf 9372026971011221946454) (lf 11208532131) (lf 11208532131)) (node (lf 1071978771065127054) (lf 936833390257602586) (lf 1071978771065127054) (lf 1071978771065127054)) (lf 2056437) (lf 1080963973643681797))) (node (node (node (lf 1368199) (lf 1035953267681312868) (lf 1368199) (lf 1368199)) (node (lf 11879686289) (lf 6493920523659648335884) (lf 11879686289) (lf 11879686289)) (lf 8389353549) (lf 8389533793)) (node (node (lf 3422740499) (lf 1135026961187029038) (lf 3422740499) (lf 3422740499)) (node (lf 4094124077) (lf 7010501416418004992014) (lf 4094124077) (lf 4094124077)) (lf 107598678076773038304280612) (lf 3277145)) (node (node (lf 1812111373) (lf 8855446063959214129210) (lf 1812111373) (lf 1812111373)) (node (lf 14027399365) (lf 8191246162823429537812) (lf 14027399365) (lf 14027399365)) (lf 7315693645) (lf 1035922481355735084)) (node (node (lf 8412526040113757855876) (lf 9372026976508780085344) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1728595) (lf 8191210140623480274976) (lf 1728595) (lf 1728595)) (lf 8389566549) (lf 1026922978548154426))) (node (node (node (lf 1384601) (lf 1144052852877934716) (lf 1384601) (lf 1384601)) (node (lf 12550824083) (lf 6493992581253686394892) (lf 12550824083) (lf 12550824083)) (lf 6510338139) (lf 3211543)) (node (node (lf 810731505810817156) (lf 1008905279020630068) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 8523341879) (lf 675621311724306452) (lf 8523341879) (lf 8523341879)) (lf 135805324288199) (lf 3457383)) (node (node (lf 10478020867438598586380) (lf 9298140910026889052236) (lf 10478020867438598586380) (lf 10478020867438598586380)) (node (lf 1663115) (lf 6125057705276382412822) (lf 1663115) (lf 1663115)) (lf 7584210991) (lf 123154362794030)) (node (node (lf 11342766245) (lf 1022405086275698708) (lf 11342766245) (lf 11342766245)) (node (lf 52232775720983) (lf 999889283538452516) (lf 52232775720983) (lf 52232775720983)) (lf 7986798647) (lf 1026932874152804428))) (node (node (node (lf 5167521805) (lf 1008900880974118956) (lf 5167521805) (lf 5167521805)) (node (lf 34638441930775) (lf 8191291194421656813580) (lf 34638441930775) (lf 34638441930775)) (lf 17114587351) (lf 3457327)) (node (node (lf 1253401) (lf 9372026952319524274228) (lf 1253401) (lf 1253401)) (node (lf 55531042086981) (lf 7674566191972782178324) (lf 55531042086981) (lf 55531042086981)) (lf 15638257833) (lf 3391859)) (node (node (lf 6375858203) (lf 1135032458745249876) (lf 6375858203) (lf 6375858203)) (node (lf 8707800064226900869260) (lf 7969930271034297679894) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 132507192074417) (lf 1026919680013271092)) (node (node (lf 12550758539) (lf 124804905009178) (lf 12550758539) (lf 12550758539)) (node (lf 9076770979996205891734) (lf 972874282441343024) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 16510779608) (lf 138547391594580))))) (node (node (node (node (node (lf 1204357) (lf 1008923973201428566) (lf 1204357) (lf 1204357)) (node (lf 33538393350157) (lf 124805307662368) (lf 33538393350157) (lf 33538393350157)) (node (lf 103971162662587912732344344) (lf 107756703416376) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 1024123)) (node (node (lf 918828891447050372) (lf 9298167914032467279916) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 135802505322647) (lf 666610814203101198) (lf 135802505322647) (lf 135802505322647)) (lf 6510288977) (lf 3424567)) (node (node (lf 3825410069) (lf 8855355989767643299894) (lf 3825410069) (lf 3825410069)) (node (lf 1026930679425286276) (lf 6493992585651732906004) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 16175145129) (lf 3449251)) (node (node (lf 10551960982613844508686) (lf 1144052852273938516) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 14966988999) (lf 7674566195271317061658) (lf 14966988999) (lf 14966988999)) (lf 8892402629997261095088) (lf 1144013270325116980))) (node (node (node (lf 303109) (lf 1026943869269082208) (lf 303109) (lf 303109)) (node (lf 34637904994343) (lf 1130525565414785092) (lf 34637904994343) (lf 34637904994343)) (lf 1126021967331868826) (lf 115457101795695841518534718)) (node (node (lf 10805715087) (lf 1144014369366392878) (lf 10805715087) (lf 10805715087)) (node (lf 94905178124557991190806554) (lf 7010456380421731205134) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 1013431976446263456) (lf 3178821)) (node (node (lf 120409073868947) (lf 918836584202731578) (lf 120409073868947) (lf 120409073868947)) (node (lf 7047028807) (lf 855765297222090772) (lf 7047028807) (lf 7047028807)) (lf 1958091) (lf 819749699241558060)) (node (node (lf 88253503491431971867082756) (lf 9371972930014716657754) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14027432137) (lf 6125057710773940551712) (lf 14027432137) (lf 14027432137)) (lf 2023651) (lf 1135007170716205110))) (node (node (node (lf 1187975) (lf 1144039658738401380) (lf 1187975) (lf 1187975)) (node (lf 1080961228892078224) (lf 675616913946230796) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 794709) (lf 3178761)) (node (node (lf 10403111059) (lf 1144046255204073518) (lf 10403111059) (lf 10403111059)) (node (lf 8389107765) (lf 855761998687207438) (lf 8389107765) (lf 8389107765)) (lf 128108474179749) (lf 3490139)) (node (node (lf 499739) (lf 9298239979323086733370) (lf 499739) (lf 499739)) (node (lf 15638143177) (lf 6493947550754970746902) (lf 15638143177) (lf 15638143177)) (lf 16175177957) (lf 98964972404782)) (node (node (lf 127005875298467) (lf 9372081023002843512934) (lf 127005875298467) (lf 127005875298467)) (node (lf 14430134467) (lf 7010510435711887654948) (lf 14430134467) (lf 14430134467)) (lf 2072821) (lf 1135009369605242938))) (node (node (node (lf 9597722763) (lf 8264952087519248678956) (lf 9597722763) (lf 9597722763)) (node (lf 33538661720085) (lf 8191102043237306908684) (lf 33538661720085) (lf 33538661720085)) (lf 6376087639) (lf 3408159)) (node (node (lf 5838659603) (lf 8265123228703135580212) (lf 5838659603) (lf 5838659603)) (node (lf 139650796044470) (lf 5903651739295679725588) (lf 139650796044470) (lf 139650796044470)) (lf 8781695141208057757862) (lf 3359083)) (node (node (lf 2214780943) (lf 1080981565829988436) (lf 2214780943) (lf 2214780943)) (node (lf 5167996997) (lf 7010510428015306260502) (lf 5167996997) (lf 5167996997)) (lf 17114734831) (lf 138547391594542)) (node (node (lf 15637815465) (lf 1130511268542185492) (lf 15637815465) (lf 15637815465)) (node (lf 103367511432038389123694614) (lf 855775192826708006) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 2023607) (lf 1144026464598868044)))) (node (node (node (node (lf 1335431) (lf 1135024762768031830) (lf 1335431) (lf 1335431)) (node (lf 90673421238057828838834188) (lf 747687706351681572) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12691792317210304249880) (lf 127550328635448) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 2072827)) (node (node (lf 79174434898054) (lf 9298239971626505338924) (lf 79174434898054) (lf 79174434898054)) (node (lf 1107989974220161174) (lf 5682272792713718054926) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 794657) (lf 3227961)) (node (node (lf 5973155865) (lf 1135007169977679926) (lf 5973155865) (lf 5973155865)) (node (lf 56630687883331) (lf 7674584206371291693076) (lf 56630687883331) (lf 56630687883331)) (lf 909355) (lf 3359103)) (node (node (lf 270353) (lf 9371927891819419615318) (lf 270353) (lf 270353)) (node (lf 14966939847) (lf 792718200839471130) (lf 14966939847) (lf 14966939847)) (lf 974965) (lf 963870384741597238))) (node (node (node (lf 1351813) (lf 1080987064797626464) (lf 1351813) (lf 1351813)) (node (lf 91277957943850287122169870) (lf 5682236762817187397644) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 6510305365) (lf 1148555360443678910)) (node (node (lf 11879456909) (lf 1080966172666970158) (lf 11879456909) (lf 11879456909)) (node (lf 1126004372998078618) (lf 720654009731645454) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 1876195) (lf 3162439)) (node (node (lf 119859250946194) (lf 1080966172667183162) (lf 119859250946194) (lf 119859250946194)) (node (lf 5973352521) (lf 972858889278554132) (lf 5973352521) (lf 5973352521)) (lf 2056395) (lf 94566926155820)) (node (node (lf 99517413531813) (lf 9372081016405773746266) (lf 99517413531813) (lf 99517413531813)) (node (lf 15101206729) (lf 792721499105919008) (lf 15101206729) (lf 15101206729)) (lf 2056371) (lf 918836587625283642))) (node (node (node (lf 1187973) (lf 1144040758115811430) (lf 1187973) (lf 1187973)) (node (lf 3959873587) (lf 693631312455745548) (lf 3959873587) (lf 3959873587)) (lf 8389304397) (lf 3293449)) (node (node (lf 14161240211) (lf 9371765743541136310324) (lf 14161240211) (lf 14161240211)) (node (lf 4228341815) (lf 7969930266636251168782) (lf 4228341815) (lf 4228341815)) (lf 9003056068993060733092) (lf 3375461)) (node (node (lf 4093911053) (lf 981896874993287244) (lf 4093911053) (lf 4093911053)) (node (lf 5167996939) (lf 8191048005539336503318) (lf 5167996939) (lf 5167996939)) (lf 16980484325) (lf 102263641554990)) (node (node (lf 1035927981128999046) (lf 1022401787203895308) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 981902380672499858) (lf 90163980468260) (lf 981902380672499858) (lf 981902380672499858)) (lf 16980549813) (lf 112159112200268))) (node (node (node (lf 10403045515) (lf 819749695819005996) (lf 10403045515) (lf 10403045515)) (node (lf 99517749035156) (lf 8191147079233580695564) (lf 99517749035156) (lf 99517749035156)) (lf 15101321435) (lf 3260709)) (node (node (lf 118209782161559) (lf 8855446060660679245876) (lf 118209782161559) (lf 118209782161559)) (node (lf 12752126112) (lf 7010456383720266088468) (lf 12752126112) (lf 12752126112)) (lf 62129454243941) (lf 3539307)) (node (node (lf 6375612431) (lf 1135026961187029076) (lf 6375612431) (lf 6375612431)) (node (lf 114912724082829) (lf 82467399073814) (lf 114912724082829) (lf 114912724082829)) (lf 2089199) (lf 819754097153851444)) (node (node (lf 3154468899) (lf 1130491477466808342) (lf 3154468899) (lf 3154468899)) (node (lf 119311441649815) (lf 7231979452087373643814) (lf 119311441649815) (lf 119311441649815)) (lf 16577781975) (lf 123154228576340)))) (node (node (node (node (lf 1597579) (lf 1008926172358901850) (lf 1597579) (lf 1597579)) (node (lf 130304007577741) (lf 1130507971215212582) (lf 130304007577741) (lf 130304007577741)) (node (lf 14564384921) (lf 972881979022753852) (lf 14564384921) (lf 14564384921)) (lf 2072701)) (node (node (lf 3288473615) (lf 1008905279020367918) (lf 3288473615) (lf 3288473615)) (node (lf 31339772813353) (lf 7010438366023221690382) (lf 31339772813353) (lf 31339772813353)) (lf 6510223393) (lf 3359035)) (node (node (lf 10805780629) (lf 8855446061760190873654) (lf 10805780629) (lf 10805780629)) (node (lf 14430036163) (lf 792714902304587796) (lf 14430036163) (lf 14430036163)) (lf 109412288176133264657432618) (lf 3473791)) (node (node (lf 15100813457) (lf 9298185951520720978006) (lf 15100813457) (lf 15100813457)) (node (lf 999913480043151502) (lf 855768595756941338) (lf 999913480043151502) (lf 999913480043151502)) (lf 679987) (lf 1026920779524898870))) (node (node (node (lf 581639) (lf 1144037459580928096) (lf 581639) (lf 581639)) (node (lf 26941189365777) (lf 7010402336126691033100) (lf 26941189365777) (lf 26941189365777)) (lf 6107603021) (lf 8523849841)) (node (node (lf 14027202705) (lf 123151745450030) (lf 14027202705) (lf 14027202705)) (node (lf 33539064504365) (lf 8191075022739054264334) (lf 33539064504365) (lf 33539064504365)) (lf 1876069) (lf 3490135)) (node (node (lf 2214813709) (lf 8855419042361449857082) (lf 2214813709) (lf 2214813709)) (node (lf 14027399367) (lf 7969849205141493235732) (lf 14027399367) (lf 14027399367)) (lf 7584194661) (lf 1008900883591462956)) (node (node (lf 6641602578041397330052) (lf 9298194964217533874272) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 132506252353741) (lf 936836688792485920) (lf 132506252353741) (lf 132506252353741)) (lf 9224480056518695862450) (lf 981886982408585274))) (node (node (node (lf 1253521) (lf 1144046255673950320) (lf 1253521) (lf 1253521)) (node (lf 12148170899) (lf 720652910220017676) (lf 12148170899) (lf 12148170899)) (lf 1826911) (lf 3195157)) (node (node (lf 83418980840614172431630340) (lf 9297996781644673400884) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 8523341883) (lf 5903633724897170210836) (lf 8523341883) (lf 8523341883)) (lf 108203214782563847118798918) (lf 3539301)) (node (node (lf 172045) (lf 1135019264605585484) (lf 172045) (lf 172045)) (node (lf 14698520779) (lf 7674566193072293806102) (lf 14698520779) (lf 14698520779)) (lf 16980484269) (lf 119855693643822)) (node (node (lf 3825541157) (lf 1022407284896333838) (lf 3825541157) (lf 3825541157)) (node (lf 48933972254741) (lf 882795691481989156) (lf 48933972254741) (lf 48933972254741)) (lf 8523800663) (lf 981896878013235276))) (node (node (node (lf 13624369291) (lf 8412553061706957799468) (lf 13624369291) (lf 13624369291)) (node (lf 134152566636692) (lf 936825693676208140) (lf 134152566636692) (lf 134152566636692)) (lf 14967070935) (lf 3522861)) (node (node (lf 7896026202252887867526) (lf 9371972909123995729972) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 13356277955) (lf 6493974571253223391252) (lf 13356277955) (lf 13356277955)) (lf 16175145191) (lf 3482023)) (node (node (lf 6375563287) (lf 1080987063388209236) (lf 6375563287) (lf 6375563287)) (node (lf 130305886822541) (lf 999881586957058070) (lf 130305886822541) (lf 130305886822541)) (lf 62129454063665) (lf 918833288956182580)) (node (node (lf 12550774955) (lf 1130517865746268182) (lf 12550774955) (lf 12550774955)) (node (lf 9076798002144061571270) (lf 882802288551755824) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 16443580633) (lf 126452763508820)))) (node (node (node (node (lf 7158066364012550996100) (lf 1080983766262743130) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1062946280693907596) (lf 16844816440) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 104576584825607806998102042) (lf 8560289163674697580624) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 139105000128748)) (node (node (lf 3288604689) (lf 837769590141796398) (lf 3288604689) (lf 3288604689)) (node (lf 94905178124558541550665770) (lf 5903651735997144842254) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 123709622460577) (lf 3506491)) (node (node (lf 1269787) (lf 8855473083357955145782) (lf 1269787) (lf 1269787)) (node (lf 1646665) (lf 855765297222058004) (lf 1646665) (lf 1646665)) (lf 1941707) (lf 94566925844524)) (node (node (lf 11476983971) (lf 9372081014206750490710) (lf 11476983971) (lf 11476983971)) (node (lf 1071978770662473870) (lf 999883785980313626) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 2007267) (lf 1080963975053443126))) (node (node (node (lf 1630343) (lf 1080989263820882020) (lf 1630343) (lf 1630343)) (node (lf 16174686381) (lf 666609714691473420) (lf 16174686381) (lf 16174686381)) (lf 745549) (lf 3162371)) (node (node (lf 10134659219) (lf 1080987063388209198) (lf 10134659219) (lf 10134659219)) (node (lf 68723570860077) (lf 792711603769704462) (lf 68723570860077) (lf 68723570860077)) (lf 107598678076771388835266596) (lf 3293529)) (node (node (lf 4093861909) (lf 9298167921729048674362) (lf 4093861909) (lf 4093861909)) (node (lf 14564270277) (lf 8560226080294565445652) (lf 14564270277) (lf 14564270277)) (lf 7315693613) (lf 1080958477495304236)) (node (node (lf 1368103) (lf 9372081019704308629600) (lf 1368103) (lf 1368103)) (node (lf 5839167571) (lf 8191246169420499304480) (lf 5839167571) (lf 5839167571)) (lf 8389566517) (lf 1026922978682372154))) (node (node (node (lf 1646745) (lf 810742494416715820) (lf 1646745) (lf 1646745)) (node (lf 1482805) (lf 738667308729532428) (lf 1482805) (lf 1482805)) (lf 69825498701911) (lf 3277079)) (node (node (lf 98966046916740) (lf 1135006070466052148) (lf 98966046916740) (lf 98966046916740)) (node (lf 8523341871) (lf 675621311992741908) (lf 8523341871) (lf 8523341871)) (lf 135805324288167) (lf 3539303)) (node (node (lf 2214813719) (lf 9371927886321861476428) (lf 2214813719) (lf 2214813719)) (node (lf 14698504387) (lf 738672806019235862) (lf 14698504387) (lf 14698504387)) (lf 8523735143) (lf 125353251864622)) (node (node (lf 11879653543) (lf 1130491477332590612) (lf 11879653543) (lf 11879653543)) (node (lf 48934106488855) (lf 1044925280483246116) (lf 48934106488855) (lf 48934106488855)) (lf 7986667575) (lf 1080976069681348684))) (node (node (node (lf 5167751181) (lf 1135001672419541036) (lf 5167751181) (lf 5167751181)) (node (lf 31339772698647) (lf 8560226075896518934540) (lf 31339772698647) (lf 31339772698647)) (lf 1144037465621479638) (lf 3375413)) (node (node (lf 1677910037) (lf 9372080995515052818484) (lf 1677910037) (lf 1677910037)) (node (lf 97926090784102505085681668) (lf 7969714097152671875092) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 16175145189) (lf 3424627)) (node (node (lf 4228046863) (lf 1080990361923141716) (lf 4228046863) (lf 4228046863)) (node (lf 1062963875027697804) (lf 8191327228716233981974) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 132507057856689) (lf 1035926879268028468)) (node (node (lf 837764100167843978) (lf 137999044542490) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 9076798002144061472918) (lf 999895880608219184) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 135256306680024) (lf 138547525812308))))))
set_option maxRecDepth 524288 in
private def p19709 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x105c23f831d073d0ee620d83b900c5116e255803b007a208c42e884d05220ec42af85d50ed21e9c41a81c508b6282426c49d98b4a16742fe8295143a0bc408d80b500c600e401e89d9142e08a43b4429585960a54657806302360bc2657c2cb016a0bc214ac2cb0c2216bc2d28615007600f442e87c9052a0b443d34a298e0e1a1a512c5c314231c1c37f859888b316942ce84590bf92826657862693c317542af839b0732115c1858627195e135a35acce10d39116644585070b02282440d861110ba23ac51289bf08b2184c1228a1100c50f8e2ed83e30d6a135a22cc6110c2626bc297852513c211644cf83950736105c0548c62944b206c3088a0910ba106c6754a099116160440d8a09083633ac43bc52f0a4a21da504c88b0b02141c40d86130a5e149451289a11046282422b845f131a0e6c20b80a900c5289644584f7103628944db8a29082e04544c984650baa157c30a893f046a18142d785a5047e221c46081ed05aa322c0df81c505222462514c83519d528964458581103614bc292887719d6222c22d85250a5e160443b881b0a0e23ac4f086130c22284620b847e9413206c44585810a0e23ac4f086130c2211fc20b8cea93c328a424b8a0c91d7046c059806290ef00e401f839890870afc15d87228feb16942ce87f509fe17ea40dc5a50a4a16742828583068617e240cc0b500c51fd643b859d0b4a17ec282881b0fea21044218cea8feb184c40c84390fe9206e43b859d0b4a17ec28385050a4a162440d8841108623ac03148f78b1223ae05a82f290ef222c27f8876911716942ce85fa90ef14946798589111616942ce85fd0836046c08c823f0c2216bc2ce827311d6014402e8615037a278415d82c510ed23ae47b863911d527862d7859d04e6287c50489e1144a284424b826511d5222e2928cf30b12014402e85af0b4a18542ce89430bfa046413988f5047e222c0de82b71422287c13289e099eb16041794cf38b4a16742fd85fd0b02269e08d82f2903716742d285fb0a0a141c309861110360ee467989a7086626ca679c63919e5206e30888470c720ec440d4cf3904e20a41da80629037209c41480629033206c40c8cea8feb1fd43f98cea8d0b1a64342464d8086193435e4cf18c961c143584847908a211c0314cef8156018a098c6130c2a04be097813099db10441fd412f802604ba675c2450486018a31ac101021e0f920fcc6130ade0d6c31a85a9084907d666e842b0a660f341e581f903ea007a674c6110bd215ac3174cdb8bbe336a673c7070d65339605b806299c71a943504ce18dee1b7264dc51719361a7266fc31b09c5337629585b10855336e07482828c3f152430f4cd98c2a096417082b499af0eac1cc4cd586a60de2612c61518460acc612825b04ba32d2626c6150c42188c2d18c4c99a719340214c238c2a14c40fd81fd1845334635f86938d961a4a667c3c307c919163228670999b152c2c143ff8c2a159c1ff4ccb8dda145a664c5670c59331e2a6835b1981331631085a1084932ce30a85b504b60974659842c997f32fc3594c518c2a04a41b08c510c2a07f409482b29987016c02f81988c67031c07d4405880a0f921ffc2e30c650fe61ff85a907f133062b48532997f1c1c38a435986ba0d6400f4cbd896215b418d85ef09d531a61a98c68997707840ee84ca997312c425a81ca8d8f191437385168c87190c3634cb78e1a1b0a65ac36119670d7c00f46418c821b0a658c01b025932be6528714995b12cc25a801e98d315646344cab81160e62654c4af0aa631a2653c67b194b1c1c36d4ca383e208b2650c1eb047208b264fc5290a32086a64ec5290a4a0ab2615cc2b0a2d1ad636e86f70d69322e3138c8b0459326e37b86ec993307c412782a6992f04540794c95877e0f8a649c23505d532463048627191608c2647c6f70cf9323630481f105aa08cc3138c8b8cfa1bdc38b4c89807a0722643c86910da18dc43546918532010c348864d8de2193213bc02f03ba06740dd426f84de168c13b4c85807a077c0e440c3818a030c2db4c8384a60ab2640c0f30be603d263fc251051d31f601685cb01c131ee2d585b507ed31e60ce81b9036e31de2e8827298eb06740dc4c738b9609ca638c03d03ea072a637c5510a961422636c38f18d60c741c382f706f131ae19a833706f131a630a81f70a65319e2b683530a65036606080d898cb04ac09682ab084614ca631c03f0676018a5d7c083010a156410d40838056020a336c70b0cd92eb65d78bad18c300f40ef81ce8d5f1c243574c5f8c1e153c2e6861e98bb18242ec82dd0c4d316e1a2806298b31bfc383869a98af02fc06f4c398c2611bc61c4c558c120b5c6228c350c4d314e02b841c8c8319043894c518b6a10b2610cc2108590c5e18b801e989f18540fb82b0986715146194c2f8956170c29f8c2e989b14841564c4b8be616da624c61306ae10aa623c5550c4527164e28639138731044e14c458c120b5c09082bd03da0a8a621c2c3034a03545844c418c1e171c3104c3f824a0a9a61ec0e9030930ee30983c508ee30e61ad8424986f184c1e2847706b610b261ac7130d331c3434c4c3380fe083a618c24d053d30be0d284be985b0d6c1e2842c98571c343744c2985ee0cd42e48306984f1c443874c25885616d41594c23885630861e583cd003d) (ReplayFast.packedGroup 6 0x6945e287550ec6158c37d85e50f22202a37dc5bb0a7612ac30387f713ae1c4437d870f0b32189c1de845708d61e3a3fbc5bb0956181c2d087f707b21c4437d870f0b32189c1df84570f1f118c4058ced10551d5612585d9059600bc2af81c50f1e17943aa879181d22d823c7c5bb0a7612ac303879113ae1c4437d870f0b32189c1de845708d61e3a4ebc4ab0d9e12f427685fa8f2316ec25586070b421d4c1ec87110df61c3c2cc8627077e115c3c7c4630eaa33b43ad43d98b7614ec25586cf0cfe12fc1ec826a8b4b1cbc2d2844f13ce1cb2373c02f0056280c1718a0d000e014402280f3000a013c04786070f2e1dbc3a487250f3614ec2dd8563058a07ac0d285d50ad20b2c01789ef0dce1c444f889d70e1e060431346e789560b2c4f787110dce1c3c28b86270692115c23584690a661e3c3c882ab18592836022805300120724017876b0f0e21143d48745109e0b14504c1a5140b07145e2445f8962117a501c23f03ee08724fbc5e704b20b84325828f1972072c27b85650b06180427183ef076210724f9c5e10c0927be25586cf0ce212f410589ed89da08d42c249eb979e2d8413f8bc48ceb1bdc33a49e98b4617ea4f3c02b00620edc1c149df8ad20ec41ce48ed889a1e4a473c1f11861117e27b85e308bd23861c08750911708d4116481b8ad20ec42c447eb89ee15942c247358a7612ac2df86070ed61f2c0f8824d053e1a5c38886cf0cfe1bf625f826b07b2200236ac6d5049a1ee236ac7b90eb607c414f46838cae295c09e8b828caf04d40a48a4e87c714ec25585bf0c0e00ac01887cb07c61dac0f8824d053e0d2434b87110d9e12ec1b383810fc90f8e3e5876b03e2093414f8561193509d6016802f04e90f46074880e84931fac1f184f7109613b401880fd108212ac0168045001200bc02987670396158439a82490f4a17740e28a0f17922c1426c86d90e1a1bf413784f710961e942ee803101fa210425587830b86092c2cc83d10ff909261248783054b172c32b42498bce1d9c029804507c613dc00481cb0e6a13b401880fd108212ac2e1888b051a168c12482590bfa1f1c30681f110361d0429f82b7097a1b3c36986d50e221c1c37b86970ce61a0c152820f027a09aa40dc051009e00ac017881a91171d9c027802b000a011401782e905c21f1c111808f0e820adc5e28bcb04522aea43bc60d03e20b3414f481b847e087429485890feb127c0cc47eb87c613dc425802d00560114004802f00a61d9c0e587350fea0f8c27b884b005a00ac01787eb006203f442083e309da0bcc2e184ab046a08fc3a0853f03d612f436987070ce6082c15b82ed05c21f1a3fac7830b96195c3f5c7a5038a2c1452d8149174d1cd6016802f0e6a09bc3c14735806203f4420802b005e06943a08733847e088a382c4d90d6a0a7a374cc8f0d391a3e62c8598894f11cc2534657805a00bc12882748c970b8414643e387c6172c3c187fd006203f4420802d005e03543258b0d05fa1f842b483ab0b05192e3c181a50e8208fc2e946058ace18ba2e9c02b005e1614294821c89930b84147445f8aca13921f1c3e310b617842fd43e38ad216142c183b1106617ec2e985e30bca179c425880f0f4a157c22f83e30e2e1bdc33e855f046a08fc3b3874105b607140f5822c87c7182431382db0ecd0ee62f385fa81fb12bc2e484ff0991007600e80fd0756184c30883b907c6208421b87fc87c7184c22783e28b5f1bdc36a43b98fca1f8431c83b10fb103f600e802b0062222c27b84ed0fea184c30886050a5e149430a858906fa03f41dc83e28b4b1d1431c873288cb1e1c31c877a87c71f3c21e87ea8773184c22784390fa903f611a84ab1042216c3e3884b0fc217542af823f0a7a0d343a0876703da0b5428b86eb0dd21c1c38686db0cf2192c117830b1955007644585070fea206c2d285250b3a00741dc858910ee27b41f1823f19d603f42fe8a05022a04644f789df0b5e009405d84651405192e2af84d68c371c143258042874b0e94678804287c71fd4445801d077221dc292858909ee141c276881b0b4a16742b8823f19d603f42fe8403082e045420d81190b5e0f8c30d8a1e8b5f12dc2d7859d04e606f21f1c5af0b3a09d41f189f713d6284c05d802508cb09940eb829b0d1a1c2c32b845301ad0f8e3098611092e02841f189f302d611fc50a43e3896e12ac30986110d1e0c8c194873504ca238447988e711da0f0c2af846507c51cd64f389e905ee0c1a347c1d7004e0e9435887050d1e192c14d8043034a1cd24f6c8eb0bf9196e384865a93b3106c031495f8e1a1bf42cc43b9877200724adc70b0cad21d615d887490f721b415d887a87730ec41dc445b90a218e441643b987560ed430983b908b325ac227895a8773184c30884490c72257a1dac433087a10e44a84309934e018a00ec88b09ee141c27687f51036149422c801d0b110a5614a830912c210dc4bc4309885e10c44ab429593422574221896e803b16942ce85fd0b5e18143088613052a116c1dc84b7003a02ac03184170236046418484830c2618444df89a108ca264a184c3ab071a0c2450689ed144e123c1ec8978803b16942ce85fd13b216bc30286110c260a5422d85a50b3a17f400e86110b5e18541da8063022a0a44173401d8c2618442978525039600741dc83b500c6)) (q (ReplayFast.packedGroup 6 0x90612082488dab17542eb89988d2f03bc148468781de1192340c5e507f6180e2d085fc8c0318042cd86028cff12a4339c41913b109ae1358957087625722e9c1150bf916962b483530735119620b83f887c7179c14643d9829a054452042f180160034096426b88a210fc4b742698ad20eac2c442498ad223da010c02d005e09bc010421d8e4a1c7c1668728839312b42b085dd0d0d011639d87250e3e1ca425685610bba07140f8870480430074124802113e6119400e802113e6092401880fd008a1d544224045803a09243738269004201140d289f303921d343b582d70fed07260d282490a8600744f9826903d607241ec824d05aa0874649820a843b12ac2df86730e0e1b4c34086fc8393069412482690fed01164f986e70c0e00c407e80450ebe1ef439c8845047e174c16a85630fd613b4473883b0d3a12b42ea86f70dba13640e287910f2d01162df89f30dce181c0158045001200bc02984ab0a7609ac13c824b0392117c178871f0e9a1dac3b1823f0ba60874168855f09da07a4294829f0b121a5c34e86390e221bdc3ad86cf0dda0edc25d851706ce1d42178c6e705e20b3416d87ca85e30114029800904f2072422f86e7005600bc33f426b93e600ac017805304d61c7c3a4876b047e08742f387eb0a5231c41788589051a168c2fe849f0c721d6a135c6e704d60b4c4f983d985be1f2a135c53b095616fc4f986e70c0e00ac017803107c616942b1823f0ba6087427681e90a6209ac47386970d3a1c4437b86cf0dda12ec28b836707021e443c6426b8dce1e443c440218492007437382690c0e00c407e80450012014c165802104f2072422f826b0e8e1df43b9877f095607c412786d5053d09ae02280530012007412486e704d2008413c81c908be0b2c303803101fa09ac1ec875f0f7a20ec0f588e7095a1b560e285dd0ac21a7437b867d0dba15a411689ed09b10f66124801d0dce09a4010826b04960b2c30381a50daa0f643a646d5803a09243738269004209ac0d280090a8616fc022805304f20724165860703d61b5447386970e2215a44f746d5834a117c1248269005e28143e0426b808a014c00482790392117c16586e70c0e00c407e826b0ebe1ef439c883b11ce08fc25681c50bba158434e85d30dee13b436e84d884d700ac017803104d61c7c11f821d0a621154470426b808a014c00482790392117c16586e7005600bc135867f87c6169411f85d3043a13b429485890762158c2ec84ab0c0e19fc473869d0c721bdc41586dd0d0f071426c467f8c721ee2135c04500a6002413c81c908be1b9c2f08cc908ea092c165860704d6239c34d87070d0e19fc39d81c519b611f4398467f805600bc018823f043a14c41c0844d08aa1f62135c44d0f7109a6015802f0e66210c3b982c50e51008637386fb00421dbc17284648043150c1658607006203f401085bf0daa1e243cb871d0e9207c412688e70956069434b87110d9e19c433f84bd097e082c134826b03b20cb411b81070d211b56165803101fa0b9439187550596181c0d286d50e9a09341ecc1ed053e1a5c38883d90ea51b5616586d503d6069425585bf0a86181c4f38735049a239c34b87110d9e19c41ec84bf041e0db43e747358f5a113c3d846d5834a00c407e82cb05ca1c8c31c86070f721b5412686970e220f643f746458c8a1a5a391c845034a1cd237dc6e7005600bc3c786fb0e4608fc10e85290b1218e43bd83b708aa1dda37dc62505961b9c303803101fa00ac01785bf0b4a08fc2e9821d09da07a43c887890f2e1d2447384ab0a76158c34b869d0e221bdc36786ed0976145c1b386fa8f231b9c015802f00a608fc10e87eb0a6231c400380050256179c02880450f520a4407a87910fab16841f485fc8f5316d43c8c02b00620e04215844108aa1f523c7c78f0f0e0b943b7478f85960f8c17284550df71bec47643e3806203f44228745047e174c3f584ed07c6213a373c6e704eb172c12982748dcf0114029800900aa01444fb81c908be00bc0158a03006203f437389f30f1e1e443d482c50e8e1e1c3bf82db038a2f1c1048a648f5300b4017871f0e8a1c8c39d82db038a2f1c1338b148f2301140298009039200ac01780310f221ea42ec880b0e8e1df43bf856303d60b6c25581c517de2f1c53284b9040a1364653822c9017011402980090392202c3af883b05b6209e0e28bea9017069416e87f7805e2f523d4c02f0ed61e1c422884f034a071416c8bc68f2300b4015871f0e8a1cec16d81c514ca055c58a478f805e00ac501804500a600240e4804f000a1e5c3b787a90e921c9429d81a50ac607ac162878f0416023c16f8bc704522af23c7c1a50b7614ec25586070ce619dc38386a50da61bbc25f85170c720d9c3c986fb93ce1e32373c04500a6002402a805113ee072422f802f0056280c303803101fa013c003800505960b8c04780f3141a1b9c2ec86fb0f1e0b143a3877f0ac607ac0e2879116ba2ae452d8181040e322a3c8c1eb0ac6080c1048c8b148a0604519478f858e1c8a37dc03101fa01540298009008a01444fb802f0056280c0e4845f05c6283437d87558fe618e4227882713ce1f7237dc03101fa01540298009008a01444fb802f0056280c0e4845f05c6283400380f30b4a1bec232c77908ca113c4f387768df71764165802f0496) (q (ReplayFast.packedGroup 6 0x184c61046f1805e31e2377c02b175d1bb63098cc48dd7158c64646e5807e31b2371c60d187d089630482248493182412446978bca1a5a36ec5a90fa9195e0a586568db7183447346d38a9a1cca325c2590c951b462ae8ca08d9b0b3464c42a38c1a0a8a25dc4ab0975135e25684d6834f009c0d342ff80520bfa180c02906010206011808081d700d407540d7804a035a181c029060506a601381a8862700dc1894311806e0c4218ac0370629136625684d88ccb1c3433246ab8e1a1b42352c6f10d5519be378866e8d131a9434446778d4a19da335c6a50cd51ade36686b68cd31b3433446cb8dee332a356c7070da51a8e35186ac8d871a8c37246c18d461b02359c6cb0dc51aa638586a880071c2400145998e061662350c7010b31145e37785168ca31bac28b40438ca2010a327c64f0085192632480428c8f191c021468b8d421a9438d86268b2f11a416b81250542165c30482a30a2a165428786270e261c34361841e853f183414f42a78c1a0a9a150c60d0541189e3048626883f182c20f44bd895612f225fc4ab097d09062a682408cfb00ec64b46358c2227ca302c6110c0916961d585a484d3152c134401d8c1e007230fc60f0c3d18ce3088cc883f311ec0fc463180763202317c1dd191118b62578cba8c4700ec31946218c1e311a30ec615190513ae0ee8c7481b300b406c41cb807a072a0e6c03d03990c7601f831c89d3184431844e78c2218ba272c6110c59073e01e81ce837300bc0dc44298c2610a2213c613084d0ad630a82b4885b184c21644258c261092215c6130855138e3078620810f00ac0434085805602120d0c4b50341037e01680de81b700b406d44d1896213aa267c02d18ad03d601d80f481ef00ec07b40fb807603ea07cc03b01f1023e01c808e811300ac04440dd805a0372079c03b01e5038601680e0899712bc26544cd895e133a1d2c4b109d10c9e25884e6860f12c427243058962138a0dbc02f036d06f601781bc837700bc0dd42b380620c12158c031060d0ab630a82ac855f185415742318c2a0ac20f9c615056507a625784cc83b312bc268418b8c1e188a07ec60f0c3902f62a380fc813f184c66e409b806230a204bc9210136025c28c86fe812f147c28c891f1222228c3038923044a1c6436686690e2e1bdc36e82df0ac218e448b82f3031a025c23585db095a135c18589e1072a022c23781870246244a04dc921017a149c48f89110bb6228c2b084ad0c0e1e7c07c856f12460b7c2358639044a245c38787170e2a1c6438886f70e0e1b34367867d0dba1bb43598669012e135c391830b061a07040ec82f3032e018c28181e5123a07a429d85bb0976145c17d809b045e022c1cb846f12260de4345409b91461e843ce822901360f7c0c4809f021a0e94051c69116e1026e48b85270a4a1e843ce809b01ca333c1f2818b12260ef408f846f0859026e18585270146026c1c98ac5159e1a4424d809f1565026e60983970d22023c04d806714f9076648b87a10f3a180431a8403045224341df83e501ca028c5688393183d025e48f88a30c0e089438a87070d661c5c37b867d0c7211ac16f85db09da18042018747064e1354187890d077e0f9407280e7012e07440ec81db039e2f8204bc30b122e247c2b087a10f3a025c118808b011a059c1cb869109362eb204bc9170f421e7405180970edd02f649080bd123e24442ed88a30ac212b430381f309b21b6c3838715044a1bfc491473588a62432112c2df08d609220f9c1f3044a1bfe30885e10c5a18fe23a863e844b248c31c873483e7228c48f8561095a181c488879f00c608940f9892305be11ac12486390e2e245c37b867d0dda18d428181e5123a14ec0f4822f0a2e022c1a489e083d307a40f5821b10e118d60f78c02846711ec31a42258f3e018c48f88a3038224442ed8561095a181c1128227045208cc281891d0a7616ec0f9892308d6092431c870f0e2e245c38886f70d9e1b7437684bb09ae145c17d830b069227841ca808f08de019c489837d0d170d3448341f38c22178431681f30c7f11ec48b86358866244a119c91f1222176c30388a30f421e7430087730e9a248c23582490e8e18e438a87070d6624341df8635014628ac516807115a107ce30884750c5a0be42d38070817b24843aa84ed114602f448f89110bb615843a6892305be11ac64886390116245c17c81ef88de1d8c48640bd89da228c48f81d90ee607642768601080624442ed8561095a181c3d0879d0e9a248c16f846b04921d1c38b8715064e0c3c37b87070cfa1acc37f890d0b7a0efc2cc83e50c6a02f404bc6910532025c34582330e1207bc0f980038c7e000a3b9c6010806247c48885db0c0e228c3d0879d0e9a248c16f846b04921d1c31c8715122e1c1c359890d0ede0efc05180e507c91dbe609846f0ec710e448940a381460e923aac4ed1146244448f892109aa18043a689230e8f0b7c3a3474d8c0218442f0862d08ea10723a3c4030bb6181c23582490e2a1c1c3598c9512191cd639a8916874b0c8c1d24071811e01c403985328e6b065c17942f9873a0e6c17c831c878f0f1c1e4801e8e632f8c5f9827f16d51c8e2af84d88e3b167c2d385f88e0b172427f85f8841714fc0d2820a8dfb118c23489a08df717942b484b109ee337a373c03f07f109262b085d50c4d) (ReplayFast.packedGroup 6 0x279e02d819893c309740f949d983e6275e2d185ab0bf9269e08980f892bf15b40e384d092bb15b4299491f80d204b248ec2df1227158c313491182e62ac21e7c0cf079e005c096490d8bce1ea2483c0c701e923de12c85b68aaf155c07e46ff8ac61bfa476c56d0bde0c6c18245c3834a170c25e45158a2a0a9a473c63912ed238615d86da91470944639487185c20bb2434c5570315213e2f682e5105715bc273480b8b9e03f23fbc2d303e21b8a3f7c25104e117460e28cda836b17440da47eb88221f02381c56d0e050c662e483188fb3178427447d58bc613423cec55f0f3a1c5462e46438b92190a3e5c5e30f511f062f287a88f6317242fe47ad8bc21ea62e585fc8f47044407947a184a607ca3cec4ad0bba28423c8c253055d1e3e16789488f1307f4118477f849e336a186c30d07c9101607485df077e10123b9c531043d1dbe07485df199d0a8612782a08ec7045407c475585b20b3c457474d8e9a23ec15c89468e9b0b1c16088d48e8f016402e81988e6b166c2d18c9d09cd1cce39982c70586223a399c8fb059221a2391c05707751c4609082a08e1f2dfc0b38ad28e1b044c07947098aa60762380c1f705591bb612985b6846707dc30e40e780d6020a001c0030b4208cc37680e712250e961ab842480070e9400185e30bfa000c3cf87a304661c0448687090e16113c483470b87521292384c5e3032e19cc27e85fa8633178c18c470386360e52380c917000608cc381830f8bd215ac272423384660c3c48b846f12261bb637685c712411ade2e28a10887b32fc1f24233800608cc1d2c4e312410c6627a83a4846708cc2378913063210f44834599880617f218cc5e30bfa178c1d4864303861e8c3cf841b09360d4c2f1856d0bf60bcc27e8063015202bc1cc837b06320ac2119c9170c7208cc49143a5860a0e9428c862d0b31190e2f184f50bf51666644819d09950c3e2e3890d088a2482186c6b70b31070e20c84fb0bf107060f08c888007000c0e081c3075e106425041c18386023449189170382000c02f805b0c7224842e3830d01fa241c2ab8871033202240c8807f14b107be17f86a30085070e48f830f1246115c380846f08e6244c48881ef1242171c32181c28e030c3c4918701122d1c1e62089208d17182416b824d0c4e257c389430f88ea0c3a31fc06f011d165e16b868b0b2d028e29e80a28007000c31f87070836065425141b5836a09c2383c63f0006017420d86010a1211bc4898c5f12421bb621c890c8c87190c38c86ec8c7f245c31f808d0e07248c380c6391242171c07e8555120e110c48646ed844a228a31fc9170006015c02e830f124618e449085c701fa153c2ab8509048e269c300430f922e11ec489842f121906262f2805d082e18040c485fc8387048c1e1841f069a0c3a001c00308ae14d4491846b08d22444489835b038514d622b808c8383115c23184611246070448844d786b61bb2073c35b0849000e001891f1146158425684d71242171c31f85eb1246182416f82490e2e1c4c2d783a901fa241c28f85350aae21c40f58c2b069a244c237890d084a16a4073463f89ae24842e3800301fa15541dd80b5016e0bca26bc00309ae0ea4483844f121917ae2f085438ade11d427244d7922e18e449185e10ade08cc272435183ce1422187c907061b155407e42f9847a08ec03141c18bd60d2a001c003038208de2f5847d0695070600189230382115c23484631226245c1ad83c5085a179420883fb043b031c07941c18382000a0e1c3c508490706451892305be247c12487170b5e179448680e70e6a24820c9c1e70313172428440e78b8e03f42fd85350a9e1554276891d120e1704051c2fd0975000e0018921046e028a072c0b30331028e0018921123e228c49180f90b8e028c28c80fc812f07c415340039222000c22b846b124602362f0834a8007025c0018519011a17843a6834b03ce31bc0c9408d8006025c48f89111146248c16f82490e2e323c670808d1146248c16f851f0a32176c2b084d7061606241cc40038006178431f834a8007025c451892300060236276860105be247c1248717191e24442b087a30c72087448b830b031207bc17c40039146248c04b82df123e092438b8ce11222158425685db09ae0c3c186830b09b207040e1871519ce323c30387a30f3e18e448b818905f211bc489800300c608f438088710692150c0f586ca8007323c30382350f3a1e840f3823b0c0221c4201854303d6333c365822f01ca039c1a8808d00051c06303823d015e21c42a181eb0d960d341bf890685f30be41cbc527072d062611a87a30f3e022c054822f00c607ac11d8870812f1e8c04b823703110d3e17b831c846f171c2f08236869715bc272423781fa14642aa84e50327241c23d8475122610c448b41898e06228c491891f0f46025c07c80a38b8e0b7c488846b04921c5c3048561095a03f428f85350aaa155c483887103d61b2c1a7834b069a244c05184ed0bf618042d4842508de1072051c1eb05be11ac12487190cd21c5c6708c8f0bb61584256879d0f42136426b870103860704185830d01160e54117846f046e245c3838189092e064c051470781ca039c001c0030c8d1c0e3d180970a32062a10ec6370e8d011610e80448e0318244f041f58c2607d237fc609191501c601c80708def)))) (q (q (ReplayFast.packedGroup 6 0x44c1da403780b60c7c19d8345068e0d045fc8bfb17fa2fdc08481d1006e2daa0e8c34717fa0d045fb833b17f20bd41a28bfb063e0f7c0e886af196500de01281cd0026031c5c7813d14d229940428abf06c600da021cb1700862dac109c0c702822e3a01bc099006d02560838bf28127332c5b54081993629a2021c09517f20cec0408bf700860cac1948bfd17f60e1c5ff8cf100cb046c05a8c94808702545fc808117ee0cec58b80ff006a00940e6800d0032010c04980570122186c329881917620ed405a80a714d22fec55f8065040206dc0dc825718ed024e0038c63023620645d84043812a2fe40408bf706762c5c00c8bfd051212dc18481b70086130425b83d7067603fc01a8025039a004c00d8a1914360c8418186a90d7619240498213010a2ae41ed840a812729a404e809305090c8601a81cd00260d8c0428a6906d62fec1c3838917fe2afc24283dd0126101a021c3d701fe00d401281cd001a024402186a30606337402b83b5016a29a41b58bfa86130a24262825704e50a2600c8cf303750a165fd8389157d02ee1ef80ff00320bd41eb82850176097c0dd84b70602076c353428587be19540edc6af062102560ed809504f2038c00c826d99121cc20edc32101022fda04acb1701fe00d401281cd03b62ff41a38bf304da0f845ff8691001a001c048806302362ec4050809517f60e3455f426d868e00d40e680b9001a001c075865f19a602441844081803602020edc0190036332450e865d12b603fc35280bb096e097c0dd41d181fe00d40e68013068a0d045fd8bf700460e7453441cd97e6076c60081d7179607545f1828916d6074400c8a19143633e4060826d171e137c0e6828502ea2fd267ccbf303aa2f8c0e8801919f2072a67dc173157d1a961eb82f5143a1a941804cf997e6075c5e581db180200640e88cf309ea06ea67bc11b076933ce12b8c7299e305ac5d84cdd99be2ec240cc81919b933b66448be2903332ec40c4cdf829232745344cdd82d62ffa66ac341056133260408bf6998b0cec18e4c5b82e62ffc40cc391157d0a265f98819198a286450d81d503ae076c5f18bcb18020a24664481998b62fca19ec00d000e0cf440c4cd186c6333e056808498b7075c5e581db1802286450d81d1003207545f181cd09be29f42e58c5a9997031c09a8b8e9993316c53e4cc5817e03246394cbf815a020a65dc16702c22dac0638b8e99730cfc20e4cb386460c42657c51f073d32ae53e80f49943075414c4c9d82ce326e5328abe814b019c052808486e70dcc0424c99817e03d264bc0690ddd28e60608a38992b001c00680629927001400580629923030c06d4c7d81ba31f406141ef8bca178c18e4037806e0bd40f74c8d8ada0c1a645c06b00da14ca506c40f19a20a6a040c34114190196032836b0101253e08a890688b3029404143b5805602b40314295876a0a5422c84450892253a1dac3b5052909ae1358453088211544a7439d863e016c353839d06c6021262dc4c504ed0fce1f980cb01e9314e063867c9473046406d49d580b6314a32bc0b718b504e632b8a39027228fa4e7c9d5029e04e44e74c83843608840578084990314b425784b513ee021402c80af0376086a4fbc52d044227dc10f4c7984ce066a4fec067011d27564fe813713a927de25784b513ed31d619f82b098df044405f80da98db002c0238084988f0ce46234c67822e038262cc0c101bd1a96352865e98af12bc25a81e50375312e25784b30561311e25884b307d60c7261ec02d187930fe0a68151139930c661885fe987b03040348cac986312bc258864d80be017428444078c9a101a616c2f7056130ae1ad839a985302bc04141fb84b607ec1564c23823203625d7c5e1175d308653c8bdd040a2ffa60fc0af016e0df2609c54b07560e64532837e9807029c31f43618b6a0d820fec53103f607f437b4bef8aca13dc2c1480b8a92202a5f0c5e7051d1636675858b8b1a14642c54bcf8a960edc2c1461f8b8e187a5e4c11301e92f1e2da842118460ad25d7c2e309cd0d86216836119652eb618d85ef07ed23de2f388f68aa7154c10f4ba78962319a47bc61511ed19c60e5828c874b11b41d2459989e615942c145918d8e19c22c7c1e503790f962c785910b72339c2cc83e496ff09442db4b5d83da0a7a582c55510152b4e2dc80fc95a30ea466a4acf85ba30f2562c5ab04e127161298270936b19a40c244bb89de12ea36fc9c513691a260e481c50dbe1a2414147f5816a1fd250bca1705650d3e2fb85f50b6d03b600c801301da0d3a55ec0c309b92ae6633831c94fb032c06485b694cb019c052808e87df04541f740bb87ae02ec06b4a5b8a32149c1be47d58faa14221c1c3830a3e0dea516c25b03f607ca26ec11701b5008e011809d0c8d0fb626e83ed063928ae290853106fd0e761eb82f505fd0e5e1cb839c944f1464293837e943f17b4274436f8a3e14c410d429386de0dd4299428b852616ac1454a1d821202ec1ef80ea8d4333843504a178752107250ac0cd0b6d09b60f28019018609b4509c4c503750fbe1f780f4941f030406d4a0d898e0ac2502c0690109280e17b81a709ea0ac2261c4c3056127de0f181ba92bb0d644ae49f3878a0fea1a7c3c707f5069e19a834e8337066c0d349f18c2a096462549ef823203824f6c11b083a) (ReplayFast.packedGroup 6 0x112c4ab835701020ba406989870c7609a44c140d385960b94171890f126222ec3068121049e1b3434d8a2908f6109418783c5130217444b440bb802e006c1e5812b085502762d1828e810302ec4c3803512de112c4ab8357013a109423b808101a3152c2b483ab18260de417b8c6b063a166461640bb806a07e44b740b9815a02860348082813b00d44b783c513da02740fc8986813b0f2c1e6844b12ae0d5c3ff87fd013a2f1c214812903f6007a04ec3c512d2118430985b10b52168455e893102420b5c04e8489174102761e6812b00d2108453d8157167100d621a8034813325ac22989a0812b11542298950812718dc4bb40918ab2020c1c140818c76260a032c5a90b4217e2020c1a5179500d6220843b12f1008e66986bd081900060008b6b017e0522000c08100460004030801b00ca2ff401a81ef17f20f845ff82f309361d1a01ac00100ca2ff402c80131432286c01a85f700fa024c5c7403580460f6c00080610036300404c809103ba2f2c04e802307b6300404c80010036018404881dd006a01040508b8f17960c742698bf300b207340098a19143613c4370866d012a030c58b8265035204f4100808314d102865e5800100c2006c18e84d317e6073450c8a1b018201f458b809b04ca2fdc25c84f10d861a5414d403580360004030802307b630040328bfd00ba00d4198832d17f6285c5fb40358002006c030802307b6026404881dd1796009c18e84d3180200d40e6864f0d6613c404ec4b709720ac45fb409980460f6c0328bfd17f20f8404c8bfe812b000402e80e301290266000806100ba107424d82f2812b16842d185cb01c20342048cc8d063901f60678a1480cb008c01a81cd07be0f745fc8bff01320e441c38abf17f60cbc0328b8f01822c5c012861b0d62030458b8001197601f45d8406580460f745ff83df17f20e4467d402397e602545fe8103004601945d880e30002073405c809101d602743988747171e07740f0848101822f2c6008b1706660f541328a0c8123198404886630d821a4c04a8bfd020601945d88bff039a121414d840904be0f546338b168123008c0328bb10002017402c8090813b05cc0bb8abf071a2ffa04ac0651762008c24f87470001008e5fd8023010304045f9402380462c5c0608095171d008e0408095171e033c0668022812b000402c8013012705cc049402381a600940328bb1006a038c00081cd00360344011861b0d6201f610c8059140a1d1c1b1848107450196000805902be2e3c65d81d0806f0a4c0424001806e030405f8b8f16d600040af8bb080530ce40314023863e0cc41918c0117f2286450d8329065e2fdc0148bfc800300dc08b800100463252014c4c307da16da011c0c1171e02fc5b580a719f500060008bfd00b600dc08b80bf16d603045c78199093605dc5ff4001806e02fc5b580c1171e00045fc817718b5000601b80bf16d6040c18f806517f602e400c83df00522fdc1a08c0100fa000409a80bf16d6040c18f802280fb00dc0328bfb00522fdc1a08c01017e2dac1ef8103063e025435c8487081900a605f8b6b07be0c7c17a81db005202fc5b58103004700d40e6802280cb00dc08b80bf16d600d40e6800d000e019405a833d17fa018c5fb8103063e0d1419b802918022fe41ef82f5012a1a9c32383d300f9025601b80bf16d602e400c86af0cb602ec189407d80260bfc1b1808500fa29a2049c08f157d00de0a48036812312740cc403796d600d401b8c0101262ff41998095162e00940e680b90032084c5fc83df029a2ec40508bf7013a024432381358d5e196c18a80bb81d6135413c8cec8143024c5fe83df006e30041998095162e0f5c17a80bb179612e418086a90d76102a04ecb17002602745fd83730431027601b8c0101262ff404a8b17013a017c09a409d866607341ea8035004a028404e8bb081430284111409d806a0094040840709020662040c09d0101088e2498406826b00dc600809317fa0ccc04a8b170172003400c83d502ae29a41da840b0d72196c0758279191204d2109cb6b006a00dc600809317fa0ccc04a8b17004a073400982130c361ac41118bff070e0e445fd8abf19762ec40ab848714d233441d1422382d605dc0c08bb1171e300c55f4213812202645ff817703022e3c0e8c63f157d02661c3839117f6026455f4093962e07445d8809319be2c5a0e8c095006e300458b8025039a00340038019023601945fd833102922dac01a81d117fe126c10980630122193c3498bf3053209e413642138236279a0e8c1d117f205245b58035006e30040328bfb0662046c04a8b17004a07341f08213067e2fdc17a83110d5e008e3238023010302640404213801a001c03180a703022afa0e8c14916d6046c00680070672018c0538abf03a206045ff41d18672046c1f5849b083905261098b1680cb0d0c0324095812a2c5a09ac1130e61035e132829a8087004c0474037962e00dc0218219001a035c1ea8bfc81af0d1c67b4043976204d40a48b8f14d2031c64e8b6a806f2c5c01b81d116d6337458b8043006e07445b580d70433055c53440ff8432148411140d781fe2f2c0e680b90026003400c83b5015a020c08d86ef04022ff45f9826501ae195432c865b0cde066c5f18c8918e209e42708a1d17f1074600680c7171e04d409e8bb114d2)) (q (ReplayFast.packedGroup 6 0x8fc1794665895a1a840e4455399c20722088c1f70aa503de08880f68cc70b0c0f5823904190dd62a5835306e9196632c80fc8cc315a4062437788f60d6c1bb834a8b0b15342c2465f85b2230a32ec057048d196e0e2875c8cb3168421241ed857a07b232bc019025519561d58ccc8c3b29f407d4513865a1ad40e441cf83c2073a288c117033107762f8819d833a0772168c2d1052111660348cce839b0b840e643758ad20eac033832906f10a360d282c3161109ce128828c84b3049430687f70a261a6c288841e843f14a410f41cd846609641ba861d0b3617c40fd82af08b2148413981cd18de0a2a329c54d043d0dd60d4825918fe0a3463783748c9f02cc0ef82468c0b17b41728604810f021c242806d0855192e235898880cf0eac033813283bb07740e540c5818a09a2324c129024e32b21a5c47b0695161e27985868267152c1d581328c8f0eac1a9837c80fb01d403e463382aa292a182c56b060918be018802f03b118b6053807080cf019c1cc43cb84aa0f2a30dc35b0851180e20885e513e517e62d0842a8b9f178c18245bb8b4616ac2ff44d1807a00fc26845b5838a1b422ccc0c301bd165e1ad846f085116462e587ee86eb0dd41374413882604722abc2b1070514ee00980da8a23144450844d9845a329c26c45138c1a1b143648a1119c6144c15344f18a3e14c4110433587060cd40a444eb805e00ac07f413386a60dfa03ec07d0265083603f85450419137e5ac8181156913565578b5303022ee2117c4d5045e2dda26ac16b02ce2b2a265cad71602060454244c994b228c40c08a42898f07dc3d0436183fa0d840f943778b5210b21b8c37106ee14ca262cc8b0109130e6418069044113062f1830685ef005c65842b38996133419a82f70aa20aca25ec11901b912ee05880a0896f045407a407780ee01a41bf449384e631bc63f448798f619f420042b583fa0d8415a448580d2021a22cc25308b20304139445984a627140dc805d01b609ca225c23f0a9a1622206c59b15890a86127812507861a3c150440b8a7616ec25e43cb8b6a095c65a842c86bf0f2c1af842488131a6415344078ad211bc1cd43f387d628b21f6c5e109cd0e961e283a487d7005400c812c87c3062c27185190b36139a1eec23903d6164410643d780fe0b0c52f43d3849a0ae438843cd849a0adc5ae43b9896225721dac6090f390e8e02b8a0e83df11ac0f7439d8a3632021c8c46b159d03b602880ec87131774344437b88d2165a0c4c05f03110dd60ee86f083db093c0f640bb86be02ea0e9c1d318f1070e2f181c286e711bc385429983ca0a621b5c1e514250cf60888c988337074c0cd433b8a3627da19bc5470b310cce2f8895e8663179c325432d8c1a1b32033c06708b10cae08b8a0e86530cd46164323867e312a00ec51d00390c860ce862e85a300bc27541ed83da0b4414f431f8bc218ca18ac5cf0aad0c4e12881b4862313fc2e483b8861317c4268430383c606da180c0b101110bfe2e484ca85eb147c1cd4299898e06ea0d7c0db01c2004c64a81af01050a3e05780a0851302a431f4285816a0662136c11b0331092608d87f4845f05bc54a42238bca100210cc1e70cad01d603b80750a6507e605b81e70b02091a0edc0b50775073631681ca82bb291c0ab8ade826b15a41a9854b0a65040e37b8127003d038e12782830d0a0a7a068c6150dd903162a585a5013702a403840818b4216a42fe407b87f2179436e83f680f3157411740658102019401a896b12f201e44bd809506ae01ec04d842480f70d5c23b807a81370d5c1e2807b81a2024a03cc09508f60d5c21285a9069501960408035026a114c4d08079084a16a41e2899300ca11ac1a589be80cb020409a810308a600d44d080c500f210942d085b500f60f14071899319862d0457283d307be2cec59e8a0300c901ee22980d504e623c203cc081006a114c4d0847b08ae020401a8453134211444b08135031a26fc0e6811308ee264c06889bb0ab6076c03c83cb017610ac08f81ef0202246203cc18d010204d422980351342115c4df810308a225840e68477132603444dd855b03b6015c0628cc30e8e026c1c6838b00f21ec41584079831a114c0ed85d708a2258441a883300f207e41c0807b010607d408f87a911e203540f7891904321c4c332815d057206a449f4219923a23020f7c1ef159d07e6229845112c215644438c55127e07e4109c25318e507e6229845112c215644438551136223c40de80d5034a2c441e98b0c83b7179c0ed891903df19ac38d8c5c80f307bc1c085210ab201e4443812918aa24fa0f7c61306ea01a404f8c8a8137073423b80571986026c0f7809106f20e0c0338519073107be66189bf039a015c23b809b1326115c0c682b10aa217241bf8a65073215b44db88c105be092438c86690bfa076e2d485e70856246408f8ace813707bc0a481db0122026c50185fe83b701a4301842a83a313dc300409181220de20e6c83519861d1c0cc83b5014e02d40a48a27073106a612c82e10e01038e08980e301ea0f34212414986f60dfc2a88c2c826b00d4229845113420d5c4b0410393da00d422989a1078a11dc2124081888e0202080c259099103ae29b84ba81c7044c1f9890708550206226808081a7166c2d58272818b045c06d8a0f018a10aa040c03512de) (q (ReplayFast.packedGroup 6 0x8e41ee82750f06141402043dd805a00ac00380050f8e0af458b8a69027a04ac5c7436586ce27dc1b284eb0e810d961b387830a72156c304802b005e00c411c85050cc601fc33b8a5d13a629ac1ee86f9034a0d942bd884109da133228bc54113ee145a2a0c571009e014c43482468a2f145c27586210e5e11443964517847213cc01580310c42145c2a081a50ef2277c3bb4541805a00ac3be87f30fba035403f8a3c8a2f00b4015802f14ba2c1c03f8a070f9d0da613085c686cf18dc22a8a0a841f0b142a084ab034a083c617836706da24cc28b420f858a150436786d70d8e19dc1b4820e84b7159412d4a0b88a6185c3fc80210a961f3a203c04f000a023c20341e98a8e07a2421c02d005e09bc42141e9805e00c40f4483b806202f422f883a93e3092c4f84a0781aa1dda501c0d50f0113362e484cc83b317240ec4a01805a00bc3bb8c430e5915462e585fa83b300bc018855103b11c2601780310e1127ee4fd86370c7220ba4fdc8330c76214a4fbc02d005e09ba4fac1bf08bd27ce0188841017a214a39dc73f08be1cea4f8c4ab14490f5e0d283d6840f081c5e649e782f605cc5ad49e5956e05dc54849e19752099c5d94911970a24445aa47098b921c224efc2fd00fe29aa09bca3f15f604dc57649dd82162c8a2e6c43f08aa2082279c5cd09e519964f785cb1921171e1328b328133177433240358b8e00d404c495b93f6051c5034351868a0d42191c32312b5276e31b891893a3044c0cc4989893e17f21a8c4af096216041a843418ae21422191c32306810c1601d80c706091c764ee815713a10d0662583410e39256e4c489e512b6030450081471445256e4c489e518de27d426e895b14152716056819892b726244f2815f02ce28044ad89da8a7714ec041495b8072256a4c4c15914450c1625a84b300560c124afc05d0371066e104819a92bb18f448d495b805a12d4259806f0182007a4a8c87b11fe0b0446c487b858e0ae44a5462f90f6252c31788fe914f28e42fe4851914e0b3c45947ab8f5625ec22989be8f57113422389868edb1eac42881c50ed9251649288cf0576240a499c677041d24b605788f79926020a43dc87b058a0afc46c41cb83c2072a3f7c5a70b3e17f23e6c05b00b214223e2c1e303711ede1a38508861315b418d83088f5f0d0c67745c7889a00d4223896e85eb146417a450585861e0a26bc5050a0e018a18bc4d7062e00fc01c85c701fa146465746b187520e5a26bc7c909ae1f1418b8637011a1f3226bc4d70f760c5c2e7c039007e277a26bc317008e00fc01c804d09020e5c26b83bb063e1f342e786390f91173e18b8481008e013401c803f072e135c30f83ba89af00fc01c847d0b4a135c3e6453586b61fba23ec56f06a60e7a18bc47d062e0134024841c88fb14d43e2831708fa1eea29ac4f50f5e0c5c024804d083a1ecc23b84370f6d13d62b4803f00720d4c66b447d88fa18ec3e644d78c761f12243c56b0bd2134218bc46f0f6e1ecc21c84370f9218843d7425b89ee173a094c53509ea121c094825b062e11ac4cd431788ae135a15ac2fd14e9096e22b84d7139104a618b89c910ae21641e284570b8e0ad42f2885710b20f143098457186e049c0948cad04b616da18bc3c50c261ac461b81270252118c22b882f106226ec65685c70bca23dc18b85b6890f30ec4964317890e00fc12dc25b062e121a496c535125a11ac2298966925b114c4c2464981d22b7a243c5ab090d0ad617089f10c920ad2494c3a9070521de2ac8ad089eb14d44a484f508d624ca27ac6b10a6a2524231893c8567172427a82b290370b5c48e8c35012d1e8e05f87a2805300fc014481985c61fde23a87d8845b1584116477f859e1dfa3c4c08f0c7e1e223fac16115991fbe2b7839e8f63035417e8b2881c703a407147a18baa189a374c1c7061117e62fc84e28d6f0f0435b46c983e21b22352c5d708d6189a116c2cd0d4a0714374822c8f3b07940dc47318b96271238dcadf02ce2a1a138c5cb04e11c46561816716dd1bde06f8c5913c10c1e12981b4860b01a400f42b38bd215ac18282b3060d1bc61728a1e8ddb0b9463f444b846e259220fc3c3024a107a035c3570a96112c2c4837d00d630a2370c53106f11b766478ca28547158c0f882d50c4e1c4c34c812105451b361ad84068d930b4c151433388020c6c381833301e20d62362c399013609a2186c60d049e03a42ef830c8d8715fc29946c180be017428486008d6b1ad44a2845312591ad60c5892d0aaa1ad235ec5e106950ce61ca831d86720c7235dc23f0ca51ae62f385fc8d6b1144494453f89da14fa359c1df033e3222358c3c518711abe07c80f30bca29f2323c11701b1180e1a983ab06f1101e1d8840681db012407645878a8e161a2e1c46d0c0517062a5864681471704051453f8a7e170a1ecc3d91602055c52c43058bd20c121aac3b706fe0e0c513835519aa2f3a354c1e504dd18be15b889085670c84159454f83c60bca153c24f059e057c15344f38a9e18ba0f4c4f303d119163228c328d4f093c16787108d4b093c43b429f83e20a7a28ac699196e1452351c5690731161e2b285868a2b145420f46a186b611bc216469588e61282348c46b131919562b486548d1f0ae444d454d8a9a206a200c5ef06361002344cc8505e519be1db858a8cd7) (ReplayFast.packedGroup 6 0x18d21f2c5e10bf90f76034812a87af11ac074843d07a1030e06184bc87a311ac62e43cd8582088a002c0050f5d0f2e00284d6805300140144333800a0cca1e3c0050b190d860028360878700141e54103800a040a0fec00503f908660028218877300141dc437d800a0f1a17cc00505f10db6002867e86d7001433941f5800a07d21b4c00519d50d9e0028c2486b300141ac4365800a318a00fc005003d018e002806286c716c42d485ad0b4218721a1c00506863392035c52900d509662e5825886ab182c35b434d85b21742033c56900cd0d262d6803085ff119c3b742fd8bda1bb215ac47b0a6903462e580d0854b172c1b542a182321802146c60d05410966128849280eb01d463242398a960d52033c35300cd0896002834703ce23aa107c215051d06ce16086a6835f07bc00140a3807200fc1cb81af0366083c23f835b073215a405188310c72062c42a422382421b22051c1b3041e00fc01c839708fe0d6c1cc856d035e08e4111875d105a028c075c6371069028e40482250e2e16bc0518c5f1051028e27780eb05f60de43ed80a30fe108e601f8039035e088c56988350b7a1fc2111c63b0365083e01f8039035e30ec10788170fe210e40c58834841f30ec1078223086610bc3ff42238fda111441141b3836615a442c8839040a083e01c803f035e062a102c63d10b906ce41c8039007e0e641a9835b0fce10c441241af8a32147c1cc41a5807e00ec1e28222818b30a42c340598caa09a41d5854b06a615a425984b10646331417d83990b82307c4fe4055800a195413481e7075615a41a985a5072a03140548c630b3e16c42d384170ba60fea029c5e50839014606d801b00b201840d981af0aad013e1808085042e322a020cb3915120604570403182321992017c00500c6079c2fd402d800a08642fd402b8a8e13fc17f40218a3214a4110400593ee0012004c2bb11c207a434e85750aa5001e298837c800b0014003802110ae310442d802b001218f441b402b800a1dac11a823909d61d12004c005004200ac018800912521f92004c0050042310442d8009005600c401684eb0e8a0b145fb836d14d100b61b18005000e0084620885b00120144027805300aa091c384884700820b1c016802f0062301c5eb8265165100860108c410ece06942f5863d0eb500860d28021046a3104015802f0472081407f8740840b17842f5834b0c7a110440a41a5800e17ac41785e11882081442940218012001c0108045034a1d9417282e30f3e1f0c15d81e9109217a42a1882f040b10cc1a5881e834b01141658009004216fc2b785e10bd6069431e823709ca0d2c4038457102a0f0c17282e30f261ee412585df04b106962f585e10eb60d2c2198756808b178441540218ade0fb4620876700120b2c17282e30f4a1f1c12585e1011a07c41a5823708ae208440783c30dc6177c074825907ca1a6a004c0070f0231043c180050f0e18f42f5877a800f310400280210a96001c3c387830eee0c7c23a84490ef5001e62080210a96146401880bd005600bc36980050012001c022885b0e822ebc15b87c6808b001442182c50e522ebc3a24009805600bc36980050c0a1d1442283d70fc9001e62080210a9600c405e802b005e1b4c00480531912117c00387a50e921c943cb878d0f36181c0f58561041d001e02980091912117c01880bd005600bc3698c41000e1d9c3a088411412212a003c24b00a60024644845f1882008428c8031017a00ac01786d30ae2001430380070e8a1c7c39d8739175e07140228bc509722fb2003c0530012322462080210a3200c405e800500a2013c015802f00aa001c423883b0ebe2ebc0e287bd14c62f1410281e8800f00bc029800919120694028800701e627aa13ac2c5045b06944f541ed8bda0b9427341e983e208b20ecc369181e099c5924041800a1f9417e8800800b00141b381d90ffa07a402087fd0fc2110c4194041800a0d9c0ec87e1069a20841a48041080e214a0f4c367000a0104429802b005e07a4369874083d30d9c00281d90fc20a3417e853d0082214c0f487670ac618240f586cb0ca21a743568c2f0f060a9413a87a503da1f1a146c367008200144f941e9895612b442081e9109507661b380050082214c01580310b81001602080050c3e21a439f400589e600ac018800503b220fc2e087dc83b30014015803103b21fe42e087ce83b30014016802f03b21f7c582878114060a320ecc201005600c440585c1140100162a281d903d608042b184f30c1e1824016802b000a002403f8365053a0b540ff82b5107e1fcc2a4880b0efa0f3406a869d139a272c365834919810ad615e807f005600c41ee83d110160ad43fc43dd857a069432283cc87a30af403f802b00620ad43bc436580fe0d941e883dd0c3e1e021eec02b005e0f5a1e8c4f3005a00ac3f9877d01aa0b0c51f4365901609d43e141d98c3e1d92020c36700821d9c310875308a21d42020c51706ce15c4020804f00a6091c384884103b21f844fb878313f60144016800700620d943e381a90f4a1ff41ee82fd01aa03cc57185c307a10f762e687e086cb0d9c027857100a601041238709108207643f089f70f060d9c016803105721ec43fe41d9809e014c12389fb005600bc018855909e20ea41be404186ce0d943f081d9108200ac01780ff0e82))))) (q (q (q (ReplayFast.packedGroup 6 0x24fa215c97b085319dc4bb40c5818a120a1d3c2150379013e05b804e818b031423f430181620e9c180404f809e08441d3c0e7052507d616a8096818b0e9c062835b0bf103160fa83a706ce03143d5844d088e1b1c2ad893110fe135c4b441f5874e031406884890c260d6c21584290b4216a464884390ab20e2c0fa46a78e9a18ec31e86a6874f0e9c24446ad8d5a1ada1d3c3a7018a0bcc2728374874f0bb41d384888b4b05640a985a48d8f11342238982874f184c363855909060bcc1c58075016e08ec1d380c70182047464a46c7818a10e41ba82f28d8b02c450246b78f1e000a356c2dd00051a3e2e58b7e86eb086430040c58d1e1222033c54b0ad20dd40338c8b018a1b92353c87b11fd034e06987a88d1f33d430046878592218a32bc2d705be22c21cec68f11610cee1ce80690675123e62c84850b990b4612885910bce0b42244c48d091e12245e044838906195a341c613198d195e244848f178508ae2b483ab0d89089e32b822704562a8232bcaa704522e322dfc039007e0e5a2abc51f0a4e16222a0c5bf11b90d56126835489e3239c4c2435d986a0d72273c0150cad129e4a382d51189124e41888590c722152054c0390151117e0bd8ab085b70b3c16d849282eb15040ba4217842e129c22f816b09e11356056826c859b031c48f4009859a0022117c22f09a904160828556842f047c27340d7820e035a102c217040919fe08b89c4869316a41a4417595822a4c0ba8aa28cef18ec31b89788ce719cc31d89da8ce72574492464b85be0b5c24945258706230431b88c2873f1494297839e870718ec31e88c8840b14ac291839a81230d4c04840eb81d6081441c40d18706192c068814715cd0e0e32580d115f50c6618c8382837b078c0de4665851e17320dec143037914f60a0853c8cc700540cf86ee880f313c073823087070d4c513840707051986090812312711976060891e8c6724fc15c88f0811b18cc04643d987b219740b7816b029a2a0232ec4c902ae132a32acac902ce2dd2328c5730af23002319c4750c65192e0ac80d102822e0a322cc41006918ce620847b006914f60ab8159149d13f627e863302c214f2319caa902be2a6230ec2b7111918360b98af08c172afc5c7817316d51526620826a8a8b2dd45648173173900be057802e8a6b15242ba85348a2f15142ba8516815302a401744fd96ae2acc0b98b86827713f403140d1829a054c09d8aec81870344061460386be0bda003c521000d17b60a985ec8bd3051c0ad8a4a8703146c295837886df146c29583808287050c63941b98bd22eea0a1c1b904dd03de05f80f682730dbc1cd4137827204dc0a1863315cd17c615c82c7120117b60a8813b149d13ae4e7895a842f311c27542118422085c29945d18ba2054c0a68b328bd32ec42bb8bb68ba32eec0ac8b028a33147c3b9421f8a32087a2e6c5d10b9a05640ad8a3a8ba3054c0a68151147d173652b815715f5171e2ac837e8b832dbc602828117c916362c68af515f2098457d42678b82099c596826517b11706133826304c22c3a0ecc1d917bd099e5e98b2104ce30220bfc17f18222de413f8bf082ff05fc5b8827b16d105fe13e828117d105a60b4817e8b6f148437044f182de2a3a0bfc91109e22a7c0bf8b428b4b2bf457b85771605163e2c38b5f04ce2dba2c6c9e104c609945d5458784c609945b045658aba1b722a0c541172205fc5a3454182f205cc5b644f389e615022abc10913b903ae31d80ea88bb00e422e44f389e605840af8a8089e72b5c0b98a8482d313c4279816d02d22a3a2a9c1e304dd1526538857314d9151e2f385508a8b2c6c2b98b18851b177c146454195062b9c0b38ad48a7b059c5a6453982de059c57243f587ea03ea29ac57914fd145e2bc8b3e87af152c30141d784c6099c5e8407d8a66108c03e40d783ae035a0a7c5d707ad04e609b814f027114165578b8302e62d4a0a1c13f028628ea09bc683026d13ce5a58b8502ce2a9a278c4f102f2058c0ba8a9089e324440b0815f152d139e25384e702be059454e44a7894e139c4f244a7953e2d0c0c08b88821b1044253400580720012084c109021a043c57c44ef8a4a14bc1cc44eb8a56148c1cc44e782c2279a272c05d0cb90f4e1e98c350d49135e2eb846b18a913365cc8af304ca2e2a22ec0a900c5081e22e8207132a119c4d144bd897a29040a08a52897b05140ab8af286330d4c2b6839886170c2c18c44b9807a07840314099849602621d9c58f0c010ebe1d983af00c5082628f8519007200fc1cf420788d2192a101cc21040e080c1048a6e840f081c53040618bc6142202dc05b00c2091a22ec46308c211744c744b385ba0b7c44942d385b20b4c16f8902892722cc16e889e88bf2d3c0b38aaa80b30b7c44a405580aa0164330425597aa30141328b26837309540dc4449832e065422483cb0832127c1e34449832e06541e5860088872cc41328bdc887b178c2fd443980be1c8a218c59104e209546444037991600da217c4af0b9216da1bec11919710d7616a891286670bac0f182708613310446241c78abe1e82078c345077502ae2f8856d09a20c2418d88ed038e0784078837d06ba1c0c1cf834501561a1c03140f191da0c240f081c7063617c42b684d106660fdc20080f1022a0d64002839e880f069c1cc43ed85c6) (ReplayFast.packedGroup 6 0x22ca2d3c5cb0bca1ea42fd84170795167e09081231275162661583970ada0c720b2c08f0d61057e0b28b9f16ee057c5dc43d38b120f4a151c8b90582175c23582a28b3328e4109458988d211ac4c545338f4631ca04cc3bf01310f262b68703175a0c6c37483c906b107e60fc82f283fb07f466c418983120872017c02f0cc500de01780368a5b00bc316452b805e16f2061c02f018501b6017806c885700bc215422b805e08aa108c02f0421148e017868e8a4300bc655407d805e01f21a4c02f069100c601780308a3700bc35744eb805e31a226fc02f0b3104d60178134898700bc64544b1805e3242257c02f14f9117e0178abc869f00bc1a74293805e0a4a038c02f00e101d60178074880b00bc299438188a625c204dc02f0ad21484298809a85a70b4c428409b81360e6219dc33b07010f4e4d6846713390e064cf8467135d0d461288290810f021c265433b88d21a420c1c18309be05bc0b58a9a83071c3c5e1417d8c4a192a0b8c2dd05be22920b2c33b02ca05ac5a4416186a205840be817103062a7a0b0c35102c22e240bc8ab686a30d441c0845f17090e060b2816f154d0d460b08bbc85b709e416d432388c21012028c05d00a10a36167828c840b1994068418b85ae0f4a052c769109a07a43d3409f8c6e195a017c0a50fde00bc08d82850fde00bc08d80a501ca148c28d8589005e1fbc05285a7095e12c42cf87470f6e17ea017c02f0b4e167c17983510bf500be2d3859f0bf6027c017868309d500be3f78119068e169c29185b3095e146c258859f0316155c017858904e207943db418b93de1fba04fc5e90b6631cc62b80a506460bec296851b03160e0404f84c30909029629585b1014a109419182fb0a36062c568826a814b19c4052868709d5029619182fb0fde12641c080a504091a1e2f486838b4e167c45346718b4e167c24d85fc8777013402383ba87bb031c1ee4557801a012406d44f9998a13e41b2438d8aae1a8a04dc569071a026c2c446638afa1b0a328c7550005027e04f80348c9302cc12345ed843e03fc28c8ca9037517a661f871c8b831c445d9453d9692059c552405992a201641ce40f5822603d216acac716e605cc5cd41458a7a28fc0a28aec80b30b5432b82c700b116160c885048aeb03041ee44e18be60a4207cc123024224da07ac0f501f200640648670898b194460e857517f5124e5cb8b1f027e30121fec1f701cd072e0e585c116e609fc5f540eb81d6124a03dc07b06ca18021b7c5e501020ff20e5c5c104fa09ec5b240b189c2072a01bc0b1006d0a0656e8b1305022c7a087c10f020e2cba0e0c1c10642198a09cc52b06dd042e08589090882243a085c4530876245202bc5ed0bd2015a084c447086a25b2082c1050212042a013cc9f0271009601280271611122624485850989042e5da810702162bfa260c13b098118ce20b841500c504ee27d813a83af075c5858261163d04f65ce8b2d027a29da2ffc5ff1815183607080df13de03b22ffcb2f04ca2f6a2fccb1714d204f45c745bd822e31f2262c2c10d0d0e761ce82c705822252247c4c5091d12262c2848911ad161616182b9058e21e22a0c63911f512d625a82c9058e21b2293c36905d5135e2ef89f0898b0b1c164886489770edc2a5837e83f307e430044b591fe0b0c448448f91c60b0c440448985720af4435444385f20bca215c5e7121a00c445141c38b961f2c0e182f308360be21bcc2b906b90dc616088d086031f342848365068a0e5a044c5bd0a8101b6044808306020dc42a5806d06f1030e30a80c286bb0b541ae86da885318dc49e442389ea31b2210c44318190f0e2e58c73074716ac2fd4375983615cc60a436f8c26147c293835709890cee5c1817716a50cde3068a8a860b08fc2c2421b959a2e8c0b98b7a82db13dc0e541638bce17f42d1829082c305840b187f482c32e8c0b68aaa829312445ab413382c2057c54a40878a722a32027c04f0b3e146c07e8035009e027c19182fb0266021c1c084bb06dd021e04f85b30b6212bc25a80870b9a123c507895f04e104ce04f832305f6167c28d85a70a5a16cc099838106de0c1461e8c73023a17fc1ba8c57043504ce04f85b30b3e169c19d866b18e630c4507404f9882013c01a413183ee1aea066c3c318e5013e027835b01021092027cc41009d031614482f2812718cc16082c711a5013e01a804f018a02540408c4880af295c0a28b82809f0334027811f018a188c049805708a610aa066c04f026211fc21085e70d1e31642e6409382660252033c1490631015e4c989bf137624642ad80e903de054c0a88a46809f00d402780670142015c12983a318e5019e02780670e6208541794067809e015e1ee80cd018231ca027c613018a0cdc24284bb0142015c48380d9009e1eac033810107ae108c22980928847264c4bc88f11232035432443d787ae0b24229887c87af221c16188f08203179c08043378c26115c062804f035207dc34187ab012a15645d3833708a610a219bc99312f223c44db8919077e171412583b4809f031404a87ab14ca013c19b842b08a6264c49f88f11182195c2b183d2812b02544b0845112f1013e21186130716013c179433786a615a41eb839906520cdc0d3448391e223cc31b88ee8873120c21c82c510e9120e47888d3057e219a21cc887056e)) (q (ReplayFast.packedGroup 6 0x5ce01f803b01ba0fe401e824d02e611ac230883882e720242318812829b2e942bc8b928263155c01f803b01ba0fe401c8183010e05341ea87e9177e0f7c5ad40dd808e00fc00580dd02620594024804d034a1072098c0dd0092011c01f800d001600e401d812d042e05940cc40dd8016011c0428039007603742ab83d881bb011c024803f0072066424f8396807b062c0248047033200f41788173089a114c22a813100121f4406e84ba826305cc22a845306ae1f4206ec00f18d901fe06d8136807b00e401d80dd02ea05a40b98047007e00f4005818b04b613d404287db02621cdc164807f0446298a0c5c0390d9a13d40b9845508821f5a098c18b02620b9a0bac1e109a603740c5820d03221db40ba420d8c7205ca0f0c481031605cc01f825b08b5037612f8049001a03742118136831718140c5803b0092011c0cc848702e60034005803907da04ac0f082c1024208342c28223905a196c3ca420d807a00e401d8175168a059c55041e1801a002c0958049008e06643dd81e1032205d20c5c4750b9e01240238199007200ec10b800d00160ffc0954175807a00e401d828282e731040ba8173084604c20b9c743008e002c041803902ea012401f803d0076096c198827509ea1f8c03f8a33148a05cc0b38181149a295453382f108de06620bacc4102ea08343a1417598821f24090823f18821da401f825b109a15843e4822310ba175442e87690f920034005812b02ea0b9c12f878505720d740c5837b08ae20440d288228447121c2b38605109a0c143d384ed0a2505d601e8039007605d2106c76900161f2415e81f1001a04ac09082230d3a19d410684f50fc50836023800b0402020c01e803900fe0834517822914990a3631b8810806b18e401a428396a22ab40b98b8084bf179c12f42758ed221340e287a684d311d42df425f807a00ec1a841e18d6a1e2c0e2874e83b70ba4601821f0a320e6a055c5e5085d0016208856d11da32f40f081db0802045405585f704be00141cf81a684bf0e54297851a83b723b41a38cbd03c217bc2b684d10b4216b412f806309ee076c1ca83970a3e02a429682f283b702dc1d681db05e5097e1f4846480d723b465e81e100d603bc1d783c884830d4c120424d807200fc2df847d077509062ac840481370ca404d4227841e17320bec17d05a505d61138174834f069c1f8876281c7038c1684239818e1c32116c11301e71e8c67980f28457046419e87a3017e133c31883e90a4508861a284b88423065c0ca80628417160425441ff81de0dba0dbc41107621a52015c5dd03fd003e007801d0023152c1a9856904d2130c1088c28801f003c27f8238801f18041db854b0b0619bc20d8419047e0f1c1218011001e155c4968a5b056200ac1e181b683ff15840e284d883f3125c5ac41ed8242025a0f4c2bb057e217a0d3c4af0cf905462ac8293044102960fc84a8813318f4004409583be10c203ec2e505c601f43a7878b062e121c35a803f0076178462085fd0c020dbc3d687c90b7213b43da87750c0e02643d9407d85ca0ba4165807d012a310416087a6812b093c243803d00723104160884d0ed217740e2856103e2025433d867914521a641418097054e05cc556407d890e00e401d82e505d208d403e8c41014a05440f4822f08f617ac40e84331059054601f8039007608bc23a875d08660ad43ac407d890e0b9411a807d1882029203ec2e500760ba401c822f08ea1e54314862b090e0b8c30882cb0016003c01c803b0c7a000c11f81ff0c2e08bc0a887710b9617ec2bf858100fa123427e4151801e08d412f8303005605440d387430f920adc05241a7807a00ec0d3872b0f1609d43df41a783e20aec470869d0cea069c105879903d220f20d3c72703d21cf20a8c03d00761c843a7874b0ec20adc11640e38ba6148204ac2ed05e60b2c445406b80761b9a004c009125600d44bd80558ade2eba01ac05501c625dc30f803480ab054404a8009125618541d581350a960d5c5f78055045601ac23b81a6812b310404a415192ee038e3128526801300244bb808d0a4d022619e88a28013038c4bd823701c625ec302800911ba259407d80e312f6181448580e901120b04090832d169206340a8866b05e60a3c52340e3801223742e580e312ea13dc21e40e38112157c071896505ae1a943898699079a22da071c01d001223742e587f10bca17ec2fe850709fe00c43198241028502264bc800910162372004c00912f602244b2846b0bae31044bc82bb06ba22da044c08912ea038c37d897681c700242934089811230ec4b54089801225ec2ea824d024a11a440d88b6801308dc00489770c0a242c4b282cf011225d400489770c0a242c12680e903da21f415b80e3116d07b6302890b0ace0c142768389116d0226187808908f625aa044c00912ee22dc0f88ce905961814485824d0dc61a6c514844b13ea1dfa004c25f188217844bc8089057600244ba856b03da242c1598973095608dc1a58965051a25aa004cc4112f222dc004884f1215149e4bd8515988219da196c24f0a2a115c235897b061e22dc4ba832d0d0a0d3228ac2cf01d206143338699065a22da20bc125078211a428a40fb81f6032429942fd914631bc17e40e383e2176c0e280e2882b105420b852688630c8421844c982b6054c26445b18c6e) (q (ReplayFast.packedGroup 6 0x54059826d166e310430089d7055a1224049823f09220c846308b3509b60544078404185d201cc13c82e9008207ec642404185d23184674817c80432c74593827d15bd005605982e9032a056c04e80e1002a127401081fb189a3214020823900da056402c8073850201cc58a827f15c101ce13e827b15b501b60e5805988de042a020cc4d046200fc01c826a8043056c04e82e9004201b402087f700b101b617487f70042005424d8457032a056c04e8c410912013411f874d0c0213b427d806d128a17c431b88cc80db0e744a886370aba1764313871719c2072447c83790d69008600a849d093606540ad80e1013a12041748021182a30145938c17065e043c1ea840f0d7e1a4c06b814117aa2e6c1908239039632845f54021802a06540ad80e1013a02cc17480410042194411f817d0c2211c42b3812f028a039c036404187c205f2010c09d05d21fdc04f4015832a056c04e80b305d203f43ec80410016192402482670c02275c27d870102fa02cc024807b134e00840dd801509ce023c0bb402181660124300807506ca19241808a65011e01cc010839480830ba43ec80fd188206540ad80e1013a02cc11d81df03ce180424f8411134e095c3c4824702f6010425a87330c6e05c20bdc1cb000605ec0a281d90966233a12bc4890396000c04f837484ab14c41cd42478172101a0eec2df0349075e157825d0e1906960eb8254813b0ba407e809d0bce192432781e713d20f8a0adc2e902b6164412c88a303ba06920adc19505d208b40ad82470512283c137820f042631cc2d584e902fa01060bd804102aa29ec51b81811491091e2e582e9048e183c40583150c92154c12b8332848f03f412382e90f22056c11681950166098406d8013011e09cc0bb424785d21fda0adc5cb032a0ba427182750f22091c3fb822d0166056a123c49d01662994047807308de004c13580db0976171c2a9824682b705f4138815902b6051c5778a5101b614ec10a822284eb0654507821308de04ba139c651013f027c16940f98b3e03e4330427182fa0b52134c41904cf140430041d98c8e099c0fd81d884cf191c27381d98606099c2b981d88287050c06d80190f8a088a130c0d307861aa402440f98c6e03e212fc8890c6e221a053c49b093e0ce2021c0a70086137212bc5ab08bd09362088680844b16a4258419f8c26109c2d4845e8163067c058422384ae09c210dc54f04e105ee60c8b7303022b1a0bbc21b044605ec0bb8a9684472a9c0c08b4a8433086416e865e8433228416f891a83533104460409d847a08ec0248081187208f411d809d009604c66208130813b08f411d80490c02179c2fe8081032a0ba409d8365013a06a407a421187b603a4311858f15ba098456c41498bf617f40f2841b00160522106cc410969082662088fe83fb119c20f41f99882261a007cc41116207e445581fd115e003c22788a883fb3104458808d0b6107e662088b1011a22cc31c88ac83c3017402f87d5064d070e0ac822e813b166c04e41a988e60fda0c5c5f30a4502660808c4112ae02640c581c2834b09cc14585f30679062e08086371882255a080cc4112aa06940c58953036e25340d4892707da026c4ac89050abe0f4438b8ce1116a25540c58953039213b408041a9834a06a40e1c5eb12b106a60d28955036e25344ab818b12a60b5c23581c70e261a641e688b4834b255c2268008831725540c5808d12b1062e30f895709ee00d4080c3b101fa162c254824504860122035c06b011a25c2035cc4112de18e431b800912da003c1354005863611cc002806b07f10016239831b0009026e0d48331013621c4170864f05d5026e170810110e203f44e8824505d5004612280a2800f04d41d580110136001a005c00b0421060e005841482eb002c2d34173801607f2066c00b019905a600584c08277002c09d4165801618ca0a4c00b0885040e00581c2809f002c02740fd80161122075c00b068503760058224805b002c01640a380160f2a03fc00b06c101f6005810280eb002c10c406380160ee2026c00b05f1012e005836c8093002c1b5404780160da201fc00b06cd00f60058358803f002c00f403b8016018a01cc3fd145500de01b8495029100de0fc8b7c801b14a429883988017003400582e3006e012402380fd03320bba01bc00d0092011c07e8199007e00e401d807d02d20ad4178400d81fa028c006800b01fa037401e804700960e2c1dd84eb048d0036005861501ba0124023804b009a003463688f707fa156401b80fd0145003607e80a30092011c07e819905de03f402380490332003403f80fd007a0eec06e838b0016185400680750aaa03aa005c049008e03f40cc800d0016059201bc38b006d0596095816482630ea413540fd826203f40b2c55701a104c606e846f05e103f606e849d02ca09a462080fd02621ffc21d882282cb11bc06e413188a618dc40140fd807a1fec229885481bb037407e8049008e066409840dd81ba05940408c3882cb002c023803f02ca021407e8049001a04b406d84bc81fb082401f8039007603741fc8047001605cc0b28175056a150c2cd80fd0306119c3eb84551045060e3e9843f100905d601f8209007603741fc8175102611a4402835b007e00ec1fc803d101a19641464175807e002c023817302ca11ac3f384511005) (ReplayFast.packedGroup 6 0x26d2075c84f008e18f431c844513090186235846900c10396281800a81c7171434540df88e6128a06ec1fd0c821a9206bc46d00fe11b406585c2819f170c23683c50d42032e11c8c53094500ee1a280b50075032619e88a301f5030e1f4818a817b104425140318bea00c2015c1eb005502ce1d8847e8147028c2c540a79662055c53c407d957e15e4564406f8a2e14d40aa84c480cb12741424041825e01bc61c80cf0255007e008801f03ee009c4ec80ad192e020402081390849010630081e505520cac6398c4107e606ec280800b00c9009e08d801f015a07dc01381f308b2325c4e280490c0606c463a8876804f16ac2d1801f0082106424f814914ca009a020c4d5003f0bcc020801f017a0fcc3a385ec8083007c07f8111017a09dc05981f70a32087c208841b08320bcc005819703ca05a402081f305ee029a00fc0bd0166146407f807f1846007c03e84190356002c2e640b3818602cc17940c381fe07ec11987010bda07942dd40b3816607dc4eb81db03e502ce30080ff0a3207dc329811103ca0d1428485e30bfa020405982a4817b0bcc263832b042502ce21283f2816304a41e9407d98a20d7c03e40ab899208ba043c4cb0a722a040b58086813f26744cd86391321007e03f812718a218541af8425003e16842d483c5035a137c2e689ed0101026619582f2811f115422980988107310419d806108d60e0203dcb750af22daa039cc4113190186620833b131e018431b83d280c3081c22b83b101fa129202fc05d00be018415040719356114c0354047808e03f4033cc4100c9011e1798007811a001a022c2e7002101062d183a2807b0b5c20b402f8b420892014c3490185004600882ea803b0d4c033401582ca01ea003c245048600740078015000e08fc014811906fa01144f74029801e08fc102401d801e09141218015000e013a00ac04904161802003c2450486059430080a3002a07440e7857f0b0215f44eb85e50e0a08fc0ba83b3003a001c076807104aa00bc0d0803c800f090c1228165003a179438281b7188211dc0038294802b007412182450bce005403981650b42168c30080a303fe1a5c07780b107f60e3c0174015848a08fc00a80290082003c10240418bce007407080df00620a8400c816d02c500a6122823f002a133c0078029129e12dc0098083026d00a60078245047e090c02780490149005618885e7003a172c0ba80e280230bb4007c2e90166010412180d70052003c2f38be102260044300818301e9003e17480410c6a3104023800f002a02cc288826d0c0202ac047844d114a23340ee8924811f232c10c81a480830ba40478ce9013e1724020811b0d81023e007801501660ba462080d7011d02562a088fc811f06640898be100b319cc0014047802a02cc02385111145011e04a8243047e023c08b8059008d02562e5800f002a310404f80951242245c31c8922812b003c00a8c41013e19ca039c1650d7101660088601067e011605e8142804301d40758600801f003c08b8040801f035c174800f002a1c0401087470c910086007821305d20ab43808c4104f2008400a82790d66072c059826d07ae18042c0848d02fd008611c81d6801f310400782e90089003e02c82e9004230140078279002a01cc6308be7038a025411f86df013b02744dc8637136d027631d863d138d025635a8015011e10e431786390c3a23e2039c059004202cc03982430053074412d811b005101ce1748c05002a023c04e4021801e016413c801505d208d4010809500e6093c14f869d0d36323c51480cb019206fc1908c61194606942b1855d11fa336c472818303a1032605980c8819709e40598ce918c203264e881ca80e709e40398ce918c2209c35a407384f202cc03981a503c60c840e58beb0226269c0e286b502ca04ec300407391a6235c31c88d88043008400a82e900e6023c13188d311ae18e431e88d90c6a2352039c01501662744007808f03e2016413c801505d208d403981bf18c233a4064823f087218bc2ec84630dfd03261748ce9002a0276353809280e7003c047824f0042016400a82e900e609fc04e40ab847e13fc0de409d84c608d409f809709120b0434e823f0aca23ea039c0b316ce01cc136860080e70754131810705361a34336813f169601cc5b181d30336080405c8a4880e7079c03981bd09fe1922039c21502aa2922007c02101ba310404e808f04c6003c00a8072813b016413c801505d2288404a809d034a078c19081cb134e1c3400c80cb019202ac0dd409d9136225c31c863d013a227206ec05900420ba460280dd01ca0554310845914e5039602c82e9180a023c1ce40dd80b20ba4249408f878603740694073912e226c0f4863d047e226202cc2e9002a0164047807304260b7416c8c4101ca08fc1f6889d11920b1443040e581ca149446340e58e6a027e2f0809f07c9023e072808f0395039613c8c8518c207ec67482db05a5023e13c80b304721c345ca8013011e05e4561409584f20ba411680950395035e4eb85a30b56027e06e85fa80b309f4010827905d2027c13180590b0e0c840e5409f84f200541748073042612cc62082d91136227444b863d013b18d444c4073859e0b64007406d8c7a18ec620894a8043008402cc11300830054072402185d2008403982790082025417489e30d66)))) (q (q (ReplayFast.packedGroup 6 0x13e046801d009e015e451821305cd013e046801d0162151c02b82e6809700742e5808d009e012403d85470d7202c44514049847a08ec00e808d001e0524081804b00920b9c0c9802101a60c1c02f404f803a0234007827905ce084c183804f047a08ec00e800f00960124010805f0f51013e10980570f82013a02bca39098d013604e86de806700d428a81f8804b075c0504023810601b200ec00f003a008c012804302650096011800f099e0342011c023003a001c046800f05120094026804f184600ca026c02500460234007894f009d009601180250c46253c170803d810230e40974025801e3164012841b0832013410240258c02047403a84a880470074003808d001e179401180250512316401984110952104c30080b70276064a019c095044e00f2012c15f08ee015c3224023801e133c06884cf001e008c17083dd0b99008e0638289099e0f6c00e8007011a003c33e821d0c0201740528023095202f4067812f00f21392011c4cf004a19f4082809500b216342ff818f0322002406a8b1d150e0a5c019816f0046108419283f51655029600381890c86003c1d385cc8143076445f40738c86067201ec58d0b821c6c132858f02ce2aea00ec07314ca007410a803d03ee0b8411e823b000e023400780a1014a275c30081f3059a197408e802106ca12a41b7804e814b012405d40a180e6299400e8215007a07dc170823d0476001c046800f0142029405dc059012a05943b189ef013e1634108814b09e502960468007001e007411d823d007a0b840fb80730142025410a89d703e602ec0a9858c8143012c024803f01ae008431186f7023901e61f98689068a0e141c3838b19521f52039c01d007a003c0fb86f70b9900f6003808d00c6023400e82e7047a08ec00382cb001e08d402580490742128c35c86010102115c2e484ed03ce07442ad86371872015c03c86370af61bd43798c270c4e1a942ca80f500e600f40d040798a1614dc0888127021e038c089401d803a078a02bc41101bd007606280c1000e0234007829d05c2038402b801d0e0e060c184810702c6158c050401d801e023406282e101c2001c060829d00ae03bc02d84e5059608d42ad80a502b606ec0d680f102aa176462e81eb086e1bfc38b8141037e071464783a90402054403c810d02d2022c057801c814b003c04680c505c2038400380c1053a015c07782cb046a029416180ea814b156c052813f01ce06c2077c457017a0182073c1eb0bb2317437f8717037e07142d781990c86178c646853f025102962ad846918ba1c5c2d78c8f014203bc0bf86d10b6a06fc07d86430bc6323429f810e814311a462e87150496176430485c507820ed44f880a5080610440a781790c86044a02bc609012a015c0e585d90496039c0d581a90012069448e85c507821c541da89f10141039e31d810881c3001c272800f01c2199401f40c5811a0832060c007011a083431b81ce81630d1c05840bb841e01a4060812b0e623162058c1190099027e04f80b102f618ec0bb40b18c6e18f44ca40578c4a016404d80828087299409b804314ca031402b40a38c460d8c213406d928201b44a44083810618ec31c816a8143027432181b6810710a40be407d83fa221201ac985006a041a03dc1d50e0d01be02089ec80c7024c0f3863b03a1010607e800b09361044007849f00c6186c02080bb0b11018e0978027011a020c07c814c804f01c400bc43b0882041a005c411001e009c028811b093e126c0cb829d1032084c00882e1134e1064005818d0146005c031811f0c7e01bc05380b100f6060403e406f841a073c0ef855b00de11ac0f781e5040603aa031c145097a083423581de802f185424d849f014232fc53280e7145a005c009806283f7001c0ca84f90b15025604a81fa804f126c01342018ada0542099c505026614f204ac0950c7a18ec10440e3877e175c23580e28293179c2e58591121a10640a4408984a2179c044829083e31a7c334869b19ce0bfc24580e908c206120c9c6010bfa0d140c9405180a2065c4ea405180a214420ebc1d7061218e44634051893e07c402484dd18ce014411141f184da126c1a48117141e109c2a44063872e0bd4031831c810707c4220808283ff05ac1278706813b310404e409f9882027a04acc41012907f6620825e81f3310407c4071988201c202ccc4100b107ee620848283e3310419d41e998820e72085cc410215079e620895083c7310424441df9882123a0eecc410d8d076e62084a683b3310429241d798820e0a0eacc410ce5024e620809283a7310414a41d198821d320e7cc410e65072e62086fc837b310436a41bb9882321a0dbcc41136106c662088bc835b310444d41ab988226ea0d2cc411341068662089348337310449c4199988226a20c1cc4111f505fe62088ba82fb310449f417b9882264a0bccc41133105de620899e82eb31044cd4171988227020b6cc41139105ae620894682c731044d5415b988223320aacc4111d1054662088f8828731044b141419882236a09fcc41110504e6620888e825331044d24127988223d2089cc41132d04466208942821f31044be41079882260a07dcc41130103d6620896881e3310446f40ef988221fa072c26901c903ae620887308a621ba022c08d01d60a7402240ed8d3e03a423081210322) (ReplayFast.packedGroup 6 0x1802006c353066a0c62001c49d004d0006007800305520fac30a80170002001c00780ff0bda01740f280d9001a1732000c4730d8a116432e8a0514ca01a416680af025a0f3c000834f0951005e007800305560fac30a82410ab20ea443b8393144e01dc32e82cd025a001c64f82990002003602086008007001c00b800f0c2a0aac006847300660bdc0178485013217340cb8c0300060092016c02708de010461c85a10b522624250402b825e007200bc055002e04bc23a801c802f11ec00b40098012083200ec01d005601fc00785cb033e0332015c01d0056010409884a0803b00ac00e870b0c26152200ec02b0946010c0b08217003a00c4007401d822a172c00e802d034d00c60218161042e00ac17080bd0ec500b6143852080571914015835b085a0f141b181730192003a015c0670086085a014c09b121a003a011c1c3010d00762e580c3034d003e0138067004e010401e800e803300640c0815c80332a1c0ab8a34800317442d28001037215dc32a400f804e019c00780410942165c098400f803a11d400e802d00220b9c0078c670289003e239849d0936299435c859d032e003c01080810c02275c2f386b9085e00d45e4801b0032004c66a82a5010a16dc377401d8062003c0168011003a1844314852b004600a409e85790bf100a600780ad14ca274401a4023802218a431582e519861d1c00783870492019405a85fd0c0217241a080290382051200ec011005a00c417380230056179c09089ff0a562bb406a801c806b182c2bc8544805b00c4013802d00760ddc01a403b805a024c21a803a805b17ac016403b80760dc40aa403b858e0ae40cd402d808218040408045032a065c00781e3084e1284633803b0442079401680ff14ca07a40ac8aeb150608a4574404583ce156c0ca81970082003c0c6845708e6127400882cb0c6e180409d81bd0c4e1c643348c67028e061c0c2808b02b20cdc2bc8aea806f084c39883f3004e01041958601098e1e72001c1fb000500d62b88062804715c4011401d8ae20072019c0b3000500c60238002805f1534001402d8ae203e2015c571012900a62b881e0804b0e34001402181fa000a00bc31f0005003609a8002801715c40dd40098c4a0182002c5ad005d000e00b8021001a015401a800d00e200fc0028021001a01c4001800912ce09e408f800b06e6023a005c02100aa26140c6800b032e06540d78601027600aa006c00d0d7a01c2006c00d00e2002400182790042001401280e908de24bc4c280a308d627e401484a31872100c1de8619061900a6127818d024200a2012c0090042259a006c023000609e43568009000a00344ce89bd01da06ca006c003049e00242ec800d132211ac090881b00490026010806b000608dc13c80cf0059000e018807100060084002803300121bc44c240098c7200241d28455020100ce010800508da11e4278403180060084002809b12ce24bc42782a3130900b601080348057157c4bf40278022001c179402188a6001200ac6130855003631c8005800a00b40d54005802a00840138163001a104411b890d02da060c00289c3095a175401581c70e2a026c083835502d500ae006823702da005404d81da800b0054002800c802b0034239800d08221f040c185e50042009c0b184a3032e0654340860d002a0874300812303ca1332010c02702c600342348020804f30ec0064021846e05b2006c021061200ac0b6856302ea11ac2eb82df0c4e1c4c34c87170b5e07740d5800d0e0e009c0c181cd02d6311409081f50272164c2c88313034605c42cb816301ba10fc2868143097e0bec43b402780420c24015816d02ea11ac2eb81dd03560034383837902d6009c237817280430c24015816d02ea0b7c0ee81ab001a1c1c010816b05c207340c1846b020e316406a802708de2ce2010c309005605b40ba846b0bae07740d58021037e0034383829d06f21bac09781830116228c064846f0aea0cac055402d888e041a015c00d109e1c1a010c00d0e0e0084427816c804305d423581750bae0c2400687070042060c1bc833102d5008600680890e0d003613c802102da01542f5800c804305d42ef827908d60b74184891d0e261a64010816b03fe07b2010c02b02ea0c242b18021020e0efc0a78403004e11bc10984a3065600fa015c17508d6177c184891d0e2a339c0d58323020d00a616e839103de199c2878408804305d40c18107077e0c24125846b0c1203a42ef8279123a1c545148ce709ae0d341f381710616270a006c1750bc205ac00182cf03fe06ac1a58163024a07c404b8308800f001c006401d80660114004400d811a012400e85cb09ca016c02b800d05c216442f386b9005200b40548021017e08ac1f784ee80430944168807309c10036046801d00ae0034012804900b61394165800f046a016417380f304a6086c01080310f8218043e5809f09da0134074802b006e01f2018c03100a61542018c61500610036006801d0fd60124046802985ce03242c8808900e60b42006c00f0092139400e825304360084254805b08ba084c3f585cb005228e406d85e303e6006c18e800c80930124025823b003a02340078025009e1f043d4890d01a6275c30087cb013e103407b8059036a13b432681a3004201342b081c90db232943558715081603a41e880371365)) (q (ReplayFast.packedGroup 3 0x127400080088007002c002800309450016005800509320074065800f001a308a007c5cd14ca008a006c00b093200742cc80088017019c01340058016009c4518117039a0bf4006867f050a003c097801d08fe00140c5851d0a5e0dfc0e9400f802a002a006c027008200a2005c09b001d0026016802a800f0004007806f01a5000603380010082065c01f89d7003a07cc24e80390a910006033802d00ce001c0088017006e11cc24e8c03000202e40068548800f019c00880410c02008400b8c03013608e40038055005a007c12683eb01721e7439886470016002400c400b8406029c085800b0422077a00bc04101ca) (q (ReplayFast.packedGroup 1 0x1374009801b08e601440018197002e00143008cd501221522003c00b0002009c2398006800b00b400540018002002400540018002009a001c00b0006) (ReplayFast.packedGroup 0 0x9c0058001000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19709 : (runProg 6 (evenMask 217) (s19709,get4 s19709 0) p19709).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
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
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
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
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [5, 9] [48] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6221 := (m.poolC false [10, 46] [48] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h14 h15 h46 h64 h78 h79 h87 h92 h94 h96 h103 h106 h124
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s19709 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4586 u106 106),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1076,Z6262,Z1076,Z1076⟩,⟨Z2241,(R Z7650 u94 94),Z2241,Z2241⟩,(R (R u124 (R Z3103 u92 92) 124) u128 128)⟩,⟨⟨Z251,Z5163,Z251,Z251⟩,⟨Z1358,Z6884,Z1358,Z1358⟩,Z2454,Z3566⟩,⟨⟨(R u4 Z554 4),Z5429,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1736,Z7079,Z1736,Z1736⟩,(R u124 Z2706 124),Z3839⟩,⟨⟨(R u15 Z723 15),(R Z5781 u106 106),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R Z1975 u110 110),Z7294,(R Z1975 u110 110),(R Z1975 u110 110)⟩,Z2904,Z4298⟩⟩,⟨⟨⟨Z35,Z4642,Z35,Z35⟩,⟨(R Z1127 u94 94),(R Z6536 u94 94),(R Z1127 u94 94),(R Z1127 u94 94)⟩,Z2334,(R (R (R Z3207 u94 94) u110 110) u128 128)⟩,⟨⟨(R u4 Z352 4),(R Z5215 u87 87),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1470,Z6919,Z1470,Z1470⟩,(R (R Z2501 u110 110) u128 128),Z3596⟩,⟨⟨(R u15 (R u14 Z602 14) 15),Z5504,(R u15 (R u14 Z602 14) 15),(R u15 (R u14 Z602 14) 15)⟩,⟨(R u4 Z1822 4),(R Z7122 u92 92),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u117 Z2741 117),(R Z4124 u87 87)⟩,⟨⟨Z859,Z5821,Z859,Z859⟩,⟨Z2030,Z7365,Z2030,Z2030⟩,(R u121 Z2933 121),Z4355⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4686,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1224,Z6745,Z1224,Z1224⟩,(R u46 (R u14 Z2358 14) 46),Z3331⟩,⟨⟨(R u65 Z418 65),(R Z5296 u87 87),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u14 Z1510 14),Z6973,(R u14 Z1510 14),(R u14 Z1510 14)⟩,Z2599,Z3732⟩,⟨⟨(R u46 (R u14 Z659 14) 46),Z5571,(R u46 (R u14 Z659 14) 46),(R u46 (R u14 Z659 14) 46)⟩,⟨(R u68 Z1860 68),Z7164,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u53 Z2761 53),Z4182⟩,⟨⟨Z924,Z5858,Z924,Z924⟩,⟨(R u57 Z2089 57),Z7474,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 Z2954 57),Z4402⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z5072 u87 87),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1299,Z6803,Z1299,Z1299⟩,(R u15 Z2408 15),Z3428⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z5383,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R u96 Z1580 96),Z7044,(R u96 Z1580 96),(R u96 Z1580 96)⟩,Z2649,Z3794⟩,⟨⟨(R u15 Z707 15),Z5691,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u117 Z1917 117),(R Z7205 u94 94),(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u53 Z2819 53),(R Z4232 u87 87)⟩,⟨⟨(R u68 Z1006 68),(R Z6132 u94 94),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2207,(R Z7567 u92 92),Z2207,Z2207⟩,(R u124 (R u121 Z3026 121) 124),Z4506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4596,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1093,(R Z6312 u94 94),Z1093,Z1093⟩,⟨(R Z2265 u60 60),(R (R Z7691 u92 92) u94 94),(R Z2265 u60 60),(R Z2265 u60 60)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R Z280 u78 78),Z5177,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1387,Z6892,Z1387,Z1387⟩,(R u64 (R u46 Z2466 46) 64),Z3579⟩,⟨⟨(R u4 Z561 4),(R Z5465 u106 106),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1764 u106 106),(R Z7085 u94 94),(R Z1764 u106 106),(R Z1764 u106 106)⟩,Z2715,Z3866⟩,⟨⟨(R u15 Z730 15),Z5789,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u103 Z2010 103),Z7304,(R u103 Z2010 103),(R u103 Z2010 103)⟩,(R Z2909 u128 128),Z4314⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4652,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1135,Z6664,Z1135,Z1135⟩,(R Z2345 u110 110),Z3256⟩,⟨⟨(R u68 Z366 68),(R Z5223 u87 87),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1485,Z6926,Z1485,Z1485⟩,(R (R Z2506 u110 110) u128 128),Z3633⟩,⟨⟨Z645,Z5527,Z645,Z645⟩,⟨(R u4 Z1831 4),(R Z7129 u94 94),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u117 Z2745 117),Z4134⟩,⟨⟨Z890,Z5830,Z890,Z890⟩,⟨(R u103 Z2058 103),(R Z7400 u92 92),(R u103 Z2058 103),(R u103 Z2058 103)⟩,(R u121 Z2937 121),Z4366⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4694,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1235,Z6755,Z1235,Z1235⟩,(R u46 Z2362 46),Z3352⟩,⟨⟨(R u65 Z427 65),(R Z5312 u87 87),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u14 Z1520 14),(R Z6995 u94 94),(R u14 Z1520 14),(R u14 Z1520 14)⟩,Z2607,Z3741⟩,⟨⟨(R u14 Z663 14),Z5583,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1871,(R Z7178 u94 94),Z1871,Z1871⟩,(R u117 Z2781 117),(R Z4194 u87 87)⟩,⟨⟨(R Z964 u87 87),Z5871,(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R u121 Z2125 121),Z7493,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u124 (R u121 Z2974 121) 124),Z4416⟩⟩,⟨⟨⟨(R u65 Z206 65),Z5084,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1310,(R Z6819 u94 94),Z1310,Z1310⟩,(R u15 Z2417 15),Z3465⟩,⟨⟨(R u15 Z512 15),Z5395,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R u96 Z1640 96),Z7055,(R u96 Z1640 96),(R u96 Z1640 96)⟩,Z2663,Z3803⟩,⟨⟨(R u15 Z711 15),(R Z5759 u106 106),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u46 Z1933 46),Z7221,(R u46 Z1933 46),(R u46 Z1933 46)⟩,(R u117 (R u103 Z2835 103) 117),(R Z4248 u87 87)⟩,⟨⟨Z1023,Z6144,Z1023,Z1023⟩,⟨Z2219,(R Z7582 u92 92),Z2219,Z2219⟩,(R u121 Z3036 121),(R Z4556 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4616,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1105,(R Z6364 u94 94),Z1105,Z1105⟩,⟨(R u124 Z2274 124),(R Z7699 u92 92),(R u124 Z2274 124),(R u124 Z2274 124)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨Z334,Z5192,Z334,Z334⟩,⟨(R Z1391 u92 92),Z6902,(R Z1391 u92 92),(R Z1391 u92 92)⟩,(R u64 Z2471 64),Z3585⟩,⟨⟨(R u68 Z574 68),Z5477,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1787 u39 39),Z7090,(R Z1787 u39 39),(R Z1787 u39 39)⟩,(R u53 Z2731 53),Z3881⟩,⟨⟨(R u15 (R u14 Z762 14) 15),Z5798,(R u15 (R u14 Z762 14) 15),(R u15 (R u14 Z762 14) 15)⟩,⟨(R u103 Z2021 103),Z7334,(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R u57 Z2917 57),Z4338⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4660,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1154,Z6716,Z1154,Z1154⟩,(R u46 Z2350 46),(R Z3260 u128 128)⟩,⟨⟨(R u68 Z373 68),(R Z5233 u87 87),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1497 u94 94),Z6937,(R Z1497 u94 94),(R Z1497 u94 94)⟩,(R u121 (R u117 Z2544 117) 121),Z3691⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R Z5549 u106 106),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨(R u4 Z1837 4),(R Z7134 u94 94),(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u117 Z2751 117),Z4154⟩,⟨⟨Z903,Z5841,Z903,Z903⟩,⟨(R u103 Z2064 103),(R Z7424 u94 94),(R u103 Z2064 103),(R u103 Z2064 103)⟩,(R u121 Z2942 121),(R Z4382 u106 106)⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4708,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u121 Z1265 121),Z6770,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u46 (R u14 Z2366 14) 46),Z3359⟩,⟨⟨Z436,Z5332,Z436,Z436⟩,⟨Z1566,Z7025,Z1566,Z1566⟩,Z2611,Z3776⟩,⟨⟨(R u46 (R u14 Z667 14) 46),(R Z5665 u106 106),(R u46 (R u14 Z667 14) 46),(R u46 (R u14 Z667 14) 46)⟩,⟨(R u53 Z1891 53),Z7189,(R u53 Z1891 53),(R u53 Z1891 53)⟩,(R u117 Z2785 117),(R Z4206 u87 87)⟩,⟨⟨Z970,Z5970,Z970,Z970⟩,⟨Z2145,(R Z7513 u92 92),Z2145,Z2145⟩,(R u121 Z2981 121),(R Z4476 u106 106)⟩⟩,⟨⟨⟨(R u65 Z213 65),Z5098,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R (R Z1336 u92 92) u94 94),Z6827,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,Z2430,Z3527⟩,⟨⟨Z535,Z5401,Z535,Z535⟩,⟨(R (R u96 (R Z1657 u92 92) 96) u128 128),Z7062,(R (R u96 (R Z1657 u92 92) 96) u128 128),(R (R u96 (R Z1657 u92 92) 96) u128 128)⟩,(R Z2690 u60 60),Z3823⟩,⟨⟨(R u15 Z715 15),(R Z5767 u106 106),(R u15 Z715 15),(R u15 Z715 15)⟩,⟨Z1957,(R Z7242 u92 92),Z1957,Z1957⟩,Z2859,Z4256⟩,⟨⟨(R u53 Z1038 53),Z6178,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2225,Z7599,Z2225,Z2225⟩,(R u121 Z3040 121),(R Z4564 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4626,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1123 u94 94),(R Z6454 u94 94),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u124 Z2285 124),(R Z7738 u94 94),(R u124 Z2285 124),(R u124 Z2285 124)⟩,(R u64 (R u46 Z3170 46) 64)⟩,⟨⟨(R u4 Z341 4),(R Z5204 u87 87),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R (R Z1419 u32 32) u60 60),Z6911,(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,Z2485,Z3591⟩,⟨⟨(R u68 Z587 68),Z5492,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u103 Z1803 103),Z7112,(R u103 Z1803 103),(R u103 Z1803 103)⟩,(R u117 Z2737 117),Z3885⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z5809,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u103 Z2026 103),(R Z7350 u92 92),(R u103 Z2026 103),(R u103 Z2026 103)⟩,(R u57 Z2929 57),Z4348⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4672,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1186,Z6732,Z1186,Z1186⟩,(R u46 Z2354 46),(R u64 Z3267 64)⟩,⟨⟨Z387,(R (R Z5273 u87 87) u106 106),Z387,Z387⟩,⟨(R u14 Z1506 14),Z6946,(R u14 Z1506 14),(R u14 Z1506 14)⟩,Z2576,Z3725⟩,⟨⟨(R u14 Z655 14),Z5564,(R u14 Z655 14),(R u14 Z655 14)⟩,⟨(R u68 Z1853 68),Z7142,(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u53 Z2756 53),Z4166⟩,⟨⟨Z913,Z5846,Z913,Z913⟩,⟨Z2076,(R Z7450 u94 94),Z2076,Z2076⟩,Z2946,Z4394⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4720,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u121 Z1274 121),Z6790,(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2402,Z3417⟩,⟨⟨(R Z487 u78 78),Z5339,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u15 Z1570 15),Z7039,(R u15 Z1570 15),(R u15 Z1570 15)⟩,Z2635,Z3786⟩,⟨⟨(R u46 (R u14 Z671 14) 46),(R Z5671 u106 106),(R u46 (R u14 Z671 14) 46),(R u46 (R u14 Z671 14) 46)⟩,⟨(R u117 (R u103 Z1909 103) 117),Z7197,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,(R u117 Z2789 117),(R Z4224 u87 87)⟩,⟨⟨(R u4 Z989 4),Z6068,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u46 Z2154 46),(R Z7525 u94 94),(R u46 Z2154 46),(R u46 Z2154 46)⟩,(R u57 Z3012 57),Z4486⟩⟩,⟨⟨⟨Z225,Z5113,Z225,Z225⟩,⟨Z1341,(R Z6845 u94 94),Z1341,Z1341⟩,Z2439,Z3538⟩,⟨⟨(R Z544 u79 79),Z5410,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u65 Z1698 65),(R Z7071 u92 92),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2699,Z3832⟩,⟨⟨(R u15 Z719 15),(R Z5772 u106 106),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R Z1971 u110 110),Z7259,(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R u64 Z2879 64),(R Z4274 u106 106)⟩,⟨⟨(R u117 Z1059 117),Z6221,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2237,(R Z7645 u94 94),Z2237,Z2237⟩,(R (R u124 Z3099 124) u128 128),(R Z4574 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4588 u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1087,Z6296,Z1087,Z1087⟩,⟨Z2242,Z7685,Z2242,Z2242⟩,(R (R u124 (R Z3104 u92 92) 124) u128 128)⟩,⟨⟨(R Z275 u78 78),Z5170,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1367,Z6885,Z1367,Z1367⟩,(R u64 (R u46 Z2457 46) 64),Z3568⟩,⟨⟨(R u4 Z555 4),Z5430,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1738,Z7080,Z1738,Z1738⟩,(R u124 Z2707 124),Z3840⟩,⟨⟨(R u15 Z725 15),(R Z5784 u106 106),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R Z1976 u110 110),(R Z7297 u94 94),(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R Z2906 u128 128),Z4306⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4644,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z1128 u94 94),(R Z6538 u94 94),(R Z1128 u94 94),(R Z1128 u94 94)⟩,Z2336,(R (R (R Z3208 u94 94) u110 110) u128 128)⟩,⟨⟨(R u4 Z353 4),(R Z5218 u87 87),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1471,Z6920,Z1471,Z1471⟩,(R (R Z2503 u110 110) u128 128),Z3613⟩,⟨⟨(R u15 (R u14 Z603 14) 15),Z5505,(R u15 (R u14 Z603 14) 15),(R u15 (R u14 Z603 14) 15)⟩,⟨(R u4 Z1825 4),(R Z7123 u92 92),(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u117 Z2742 117),Z4126⟩,⟨⟨Z864,Z5822,Z864,Z864⟩,⟨(R Z2052 u39 39),Z7367,(R Z2052 u39 39),(R Z2052 u39 39)⟩,(R u121 Z2934 121),Z4356⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4688,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u96 Z1226 96),Z6749,(R u96 Z1226 96),(R u96 Z1226 96)⟩,(R u46 Z2359 46),Z3337⟩,⟨⟨(R u65 Z421 65),(R Z5297 u87 87),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u14 Z1517 14),(R (R Z6982 u92 92) u94 94),(R u14 Z1517 14),(R u14 Z1517 14)⟩,Z2600,Z3735⟩,⟨⟨(R u14 Z660 14),Z5575,(R u14 Z660 14),(R u14 Z660 14)⟩,⟨(R u68 Z1862 68),Z7173,(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u53 Z2762 53),Z4184⟩,⟨⟨Z930,Z5864,Z930,Z930⟩,⟨(R u57 Z2095 57),Z7480,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z2955 57),Z4406⟩⟩,⟨⟨⟨(R u68 Z174 68),Z5074,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1300,(R Z6808 u94 94),Z1300,Z1300⟩,(R u15 Z2411 15),Z3430⟩,⟨⟨Z493,Z5388,Z493,Z493⟩,⟨(R u96 Z1583 96),Z7045,(R u96 Z1583 96),(R u96 Z1583 96)⟩,Z2660,Z3799⟩,⟨⟨(R u15 Z708 15),Z5703,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1924,Z7206,Z1924,Z1924⟩,(R u53 Z2821 53),(R Z4234 u87 87)⟩,⟨⟨(R u68 Z1008 68),Z6136,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2210,(R Z7568 u94 94),Z2210,Z2210⟩,(R u124 (R u121 Z3027 121) 124),Z4508⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4602,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1098,Z6318,Z1098,Z1098⟩,⟨(R Z2266 u60 60),(R (R Z7692 u92 92) u94 94),(R Z2266 u60 60),(R Z2266 u60 60)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨Z281,Z5181,Z281,Z281⟩,⟨(R Z1388 u92 92),Z6895,(R Z1388 u92 92),(R Z1388 u92 92)⟩,(R u46 Z2467 46),Z3581⟩,⟨⟨(R u4 Z563 4),(R Z5466 u106 106),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1765,Z7086,Z1765,Z1765⟩,(R u53 Z2722 53),Z3868⟩,⟨⟨(R u15 Z731 15),Z5792,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u103 Z2011 103),Z7317,(R u103 Z2011 103),(R u103 Z2011 103)⟩,(R Z2910 u128 128),Z4316⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4654,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1137,Z6666,Z1137,Z1137⟩,(R Z2346 u110 110),Z3257⟩,⟨⟨(R u68 Z367 68),(R (R Z5225 u87 87) u106 106),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1487,Z6929,Z1487,Z1487⟩,(R u57 (R u53 Z2512 53) 57),Z3637⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z5544 u106 106),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u4 Z1833 4),(R Z7130 u94 94),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u117 Z2747 117),Z4136⟩,⟨⟨Z891,Z5833,Z891,Z891⟩,⟨(R u103 Z2059 103),(R Z7401 u94 94),(R u103 Z2059 103),(R u103 Z2059 103)⟩,(R u121 Z2938 121),Z4368⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4702,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u57 Z1239 57),Z6764,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u46 (R u14 Z2363 14) 46),Z3353⟩,⟨⟨(R u65 Z428 65),Z5320,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1553,(R Z6998 u94 94),Z1553,Z1553⟩,Z2608,Z3756⟩,⟨⟨(R u14 Z664 14),Z5586,(R u14 Z664 14),(R u14 Z664 14)⟩,⟨(R u53 Z1877 53),Z7179,(R u53 Z1877 53),(R u53 Z1877 53)⟩,(R u117 Z2782 117),(R Z4196 u87 87)⟩,⟨⟨(R Z966 u87 87),Z5957,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u121 Z2126 121),(R Z7502 u94 94),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u124 (R u121 Z2976 121) 124),Z4418⟩⟩,⟨⟨⟨(R u65 Z207 65),Z5086,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1313,Z6821,Z1313,Z1313⟩,(R u15 Z2420 15),Z3467⟩,⟨⟨Z517,Z5397,Z517,Z517⟩,⟨(R (R u96 (R (R Z1654 u92 92) u94 94) 96) u128 128),Z7056,(R (R u96 (R (R Z1654 u92 92) u94 94) 96) u128 128),(R (R u96 (R (R Z1654 u92 92) u94 94) 96) u128 128)⟩,Z2665,Z3805⟩,⟨⟨(R u15 Z712 15),(R Z5761 u106 106),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨Z1937,(R Z7228 u94 94),Z1937,Z1937⟩,(R u117 Z2843 117),(R Z4250 u87 87)⟩,⟨⟨(R u53 Z1027 53),Z6148,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2220,(R Z7588 u94 94),Z2220,Z2220⟩,(R u121 Z3037 121),(R Z4558 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4620,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1108,Z6380,Z1108,Z1108⟩,⟨Z2275,(R Z7720 u92 92),Z2275,Z2275⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u4 Z335 4),(R Z5193 u87 87),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1392 u92 92),Z6905,(R Z1392 u92 92),(R Z1392 u92 92)⟩,Z2472,Z3586⟩,⟨⟨(R u68 Z577 68),Z5484,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1789,(R Z7096 u92 92),Z1789,Z1789⟩,(R u53 Z2732 53),Z3882⟩,⟨⟨(R u15 Z765 15),Z5800,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u103 Z2023 103),Z7340,(R u103 Z2023 103),(R u103 Z2023 103)⟩,(R u57 Z2918 57),Z4342⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4666,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1155,Z6718,Z1155,Z1155⟩,(R u46 Z2351 46),(R Z3261 u128 128)⟩,⟨⟨(R u68 Z377 68),(R Z5234 u87 87),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1498 u94 94),Z6940,(R Z1498 u94 94),(R Z1498 u94 94)⟩,(R u121 (R u117 Z2550 117) 121),Z3719⟩,⟨⟨(R Z651 u79 79),Z5555,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u4 Z1838 4),(R Z7135 u94 94),(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u117 Z2752 117),Z4162⟩,⟨⟨Z905,Z5842,Z905,Z905⟩,⟨(R u103 Z2065 103),(R (R Z7434 u92 92) u94 94),(R u103 Z2065 103),(R u103 Z2065 103)⟩,(R u121 Z2943 121),(R Z4384 u106 106)⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4714,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u121 Z1268 121),Z6776,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u46 (R u14 Z2367 14) 46),Z3375⟩,⟨⟨Z440,Z5333,Z440,Z440⟩,⟨(R u15 Z1567 15),Z7028,(R u15 Z1567 15),(R u15 Z1567 15)⟩,Z2613,Z3778⟩,⟨⟨(R u46 (R u14 Z668 14) 46),(R Z5667 u106 106),(R u46 (R u14 Z668 14) 46),(R u46 (R u14 Z668 14) 46)⟩,⟨(R u117 (R u103 Z1900 103) 117),(R Z7192 u94 94),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,(R u117 Z2786 117),(R (R Z4214 u87 87) u106 106)⟩,⟨⟨(R u4 Z973 4),Z5981,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u46 Z2147 46),(R Z7516 u92 92),(R u46 Z2147 46),(R u46 Z2147 46)⟩,Z2999,Z4480⟩⟩,⟨⟨⟨(R u65 Z214 65),Z5100,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z6830 u92 92),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,(R u103 Z2432 103),Z3530⟩,⟨⟨(R Z540 u79 79),Z5402,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R (R u96 (R (R Z1658 u92 92) u94 94) 96) u128 128),Z7065,(R (R u96 (R (R Z1658 u92 92) u94 94) 96) u128 128),(R (R u96 (R (R Z1658 u92 92) u94 94) 96) u128 128)⟩,Z2693,Z3826⟩,⟨⟨(R u15 Z716 15),(R Z5768 u106 106),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1963,(R Z7248 u94 94),Z1963,Z1963⟩,(R u64 Z2876 64),Z4258⟩,⟨⟨(R u53 Z1039 53),Z6180,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z2228,(R (R Z7633 u92 92) u94 94),Z2228,Z2228⟩,(R u121 Z3041 121),(R Z4566 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4628,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1124 u94 94),(R Z6456 u94 94),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u124 Z2287 124),(R Z7739 u94 94),(R u124 Z2287 124),(R u124 Z2287 124)⟩,(R u64 (R u46 Z3174 46) 64)⟩,⟨⟨(R u4 Z346 4),(R Z5206 u87 87),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R (R Z1420 u32 32) u60 60),Z6912,(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,Z2487,Z3593⟩,⟨⟨(R u68 Z590 68),Z5493,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u103 Z1808 103),Z7116,(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u117 Z2738 117),Z3886⟩,⟨⟨(R u1 Z814 1),Z5812,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u103 Z2027 103),(R Z7353 u94 94),(R u103 Z2027 103),(R u103 Z2027 103)⟩,(R u121 Z2930 121),Z4350⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4674,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u96 Z1219 96),Z6733,(R u96 Z1219 96),(R u96 Z1219 96)⟩,(R u46 (R u14 Z2355 14) 46),(R u64 Z3272 64)⟩,⟨⟨(R u1 Z389 1),(R (R Z5275 u87 87) u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1507,(R Z6949 u94 94),Z1507,Z1507⟩,Z2581,Z3726⟩,⟨⟨(R u46 (R u14 Z656 14) 46),Z5565,(R u46 (R u14 Z656 14) 46),(R u46 (R u14 Z656 14) 46)⟩,⟨(R u68 Z1854 68),Z7149,(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u53 Z2758 53),Z4170⟩,⟨⟨Z914,Z5848,Z914,Z914⟩,⟨Z2082,(R Z7451 u94 94),Z2082,Z2082⟩,(R u57 Z2951 57),Z4396⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4730,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u121 Z1279 121),Z6793,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2404,Z3422⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z5361,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1571,Z7040,Z1571,Z1571⟩,Z2646,Z3787⟩,⟨⟨(R u46 (R u14 Z672 14) 46),Z5680,(R u46 (R u14 Z672 14) 46),(R u46 (R u14 Z672 14) 46)⟩,⟨(R u117 (R u103 Z1911 103) 117),Z7199,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,(R u53 Z2808 53),(R Z4226 u87 87)⟩,⟨⟨(R u4 Z990 4),Z6070,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2189,(R Z7526 u94 94),Z2189,Z2189⟩,(R u57 Z3013 57),Z4488⟩⟩,⟨⟨⟨Z228,Z5114,Z228,Z228⟩,⟨Z1346,Z6853,Z1346,Z1346⟩,(R u103 Z2441 103),Z3539⟩,⟨⟨(R Z545 u79 79),Z5413,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1712,(R Z7072 u94 94),Z1712,Z1712⟩,(R u124 Z2700 124),Z3833⟩,⟨⟨(R u15 Z720 15),(R Z5773 u106 106),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R Z1972 u110 110),Z7262,(R Z1972 u110 110),(R Z1972 u110 110)⟩,Z2882,Z4286⟩,⟨⟨(R u117 Z1067 117),Z6234,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2238,(R Z7646 u94 94),Z2238,Z2238⟩,(R (R u124 (R Z3100 u92 92) 124) u128 128),(R Z4576 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4592,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1088,(R Z6308 u92 92),Z1088,Z1088⟩,⟨Z2243,(R (R Z7688 u92 92) u94 94),Z2243,Z2243⟩,Z3105⟩,⟨⟨(R Z276 u78 78),Z5174,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1385,Z6886,Z1385,Z1385⟩,(R u64 Z2460 64),Z3574⟩,⟨⟨(R u4 Z557 4),(R Z5444 u106 106),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1760 u106 106),Z7082,(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R u124 Z2709 124),Z3854⟩,⟨⟨(R u15 Z728 15),(R Z5785 u106 106),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u103 Z2005 103),Z7298,(R u103 Z2005 103),(R u103 Z2005 103)⟩,(R Z2907 u128 128),Z4308⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4648,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1130,(R Z6548 u94 94),Z1130,Z1130⟩,(R Z2342 u110 110),Z3211⟩,⟨⟨(R u68 Z361 68),(R Z5220 u87 87),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1472,(R Z6922 u94 94),Z1472,Z1472⟩,(R (R Z2504 u110 110) u128 128),Z3620⟩,⟨⟨(R u15 Z615 15),Z5508,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u4 Z1827 4),(R Z7126 u92 92),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u117 Z2743 117),Z4130⟩,⟨⟨Z882,Z5826,Z882,Z882⟩,⟨(R Z2055 u39 39),Z7385,(R Z2055 u39 39),(R Z2055 u39 39)⟩,(R u121 Z2935 121),Z4362⟩⟩,⟨⟨⟨(R u68 Z159 68),Z4690,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u96 Z1228 96),Z6751,(R u96 Z1228 96),(R u96 Z1228 96)⟩,(R u46 Z2360 46),Z3341⟩,⟨⟨(R u65 Z422 65),(R Z5308 u87 87),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1518,(R Z6986 u92 92),Z1518,Z1518⟩,Z2601,Z3737⟩,⟨⟨(R u46 (R u14 Z661 14) 46),Z5579,(R u46 (R u14 Z661 14) 46),(R u46 (R u14 Z661 14) 46)⟩,⟨(R u68 Z1863 68),Z7175,(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u53 Z2763 53),Z4186⟩,⟨⟨Z935,Z5865,Z935,Z935⟩,⟨(R u121 Z2121 121),(R Z7491 u94 94),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u57 Z2956 57),Z4408⟩⟩,⟨⟨⟨(R u1 Z176 1),Z5079,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1302,Z6809,Z1302,Z1302⟩,Z2413,Z3452⟩,⟨⟨(R u15 Z500 15),Z5389,(R u15 Z500 15),(R u15 Z500 15)⟩,⟨(R u96 Z1586 96),Z7050,(R u96 Z1586 96),(R u96 Z1586 96)⟩,Z2661,Z3800⟩,⟨⟨(R u15 Z709 15),(R Z5754 u106 106),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨Z1925,(R Z7217 u94 94),Z1925,Z1925⟩,(R u117 Z2833 117),(R Z4238 u87 87)⟩,⟨⟨(R u68 Z1012 68),Z6138,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2212,(R (R Z7578 u92 92) u94 94),Z2212,Z2212⟩,(R u124 (R u121 Z3028 121) 124),Z4510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4608,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1100,Z6340,Z1100,Z1100⟩,⟨(R Z2267 u60 60),(R (R Z7694 u92 92) u94 94),(R Z2267 u60 60),(R Z2267 u60 60)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u15 Z289 15),Z5185,(R u15 Z289 15),(R u15 Z289 15)⟩,⟨(R Z1389 u92 92),Z6898,(R Z1389 u92 92),(R Z1389 u92 92)⟩,(R u64 (R u46 Z2468 46) 64),Z3582⟩,⟨⟨(R u4 Z564 4),(R Z5469 u106 106),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1773,Z7087,Z1773,Z1773⟩,(R u53 Z2724 53),Z3875⟩,⟨⟨Z758,Z5794,Z758,Z758⟩,⟨(R u103 Z2012 103),Z7323,(R u103 Z2012 103),(R u103 Z2012 103)⟩,(R Z2911 u128 128),Z4322⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4656,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1151,Z6668,Z1151,Z1151⟩,Z2347,(R Z3258 u128 128)⟩,⟨⟨(R u68 Z371 68),(R Z5228 u87 87),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1495 u94 94),Z6933,(R Z1495 u94 94),(R Z1495 u94 94)⟩,(R u57 (R u53 Z2518 53) 57),Z3641⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R Z5546 u106 106),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨(R u4 Z1834 4),(R Z7131 u94 94),(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u117 Z2748 117),Z4142⟩,⟨⟨Z895,Z5834,Z895,Z895⟩,⟨(R u103 Z2060 103),(R Z7412 u92 92),(R u103 Z2060 103),(R u103 Z2060 103)⟩,(R u121 Z2940 121),Z4374⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4704,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u57 Z1242 57),Z6766,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u46 (R u14 Z2364 14) 46),Z3355⟩,⟨⟨(R u65 Z430 65),Z5325,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1564,Z7006,Z1564,Z1564⟩,Z2609,Z3763⟩,⟨⟨(R u46 (R u14 Z665 14) 46),(R Z5663 u106 106),(R u46 (R u14 Z665 14) 46),(R u46 (R u14 Z665 14) 46)⟩,⟨(R u53 Z1879 53),Z7182,(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u117 Z2783 117),(R Z4198 u87 87)⟩,⟨⟨Z967,Z5958,Z967,Z967⟩,⟨(R u121 Z2128 121),Z7509,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 Z2977 121),Z4420⟩⟩,⟨⟨⟨(R u65 Z208 65),Z5087,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1334,Z6823,Z1334,Z1334⟩,Z2428,Z3489⟩,⟨⟨Z523,Z5398,Z523,Z523⟩,⟨(R (R u96 (R (R Z1655 u92 92) u94 94) 96) u128 128),(R Z7058 u94 94),(R (R u96 (R (R Z1655 u92 92) u94 94) 96) u128 128),(R (R u96 (R (R Z1655 u92 92) u94 94) 96) u128 128)⟩,Z2666,Z3806⟩,⟨⟨(R u15 Z713 15),(R Z5764 u106 106),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u46 Z1942 46),Z7229,(R u46 Z1942 46),(R u46 Z1942 46)⟩,(R u117 (R u103 Z2844 103) 117),(R Z4252 u87 87)⟩,⟨⟨(R u53 Z1032 53),Z6160,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2223,(R Z7589 u94 94),Z2223,Z2223⟩,(R u121 Z3038 121),(R Z4560 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4622,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1114,Z6392,Z1114,Z1114⟩,⟨(R u124 Z2276 124),(R Z7735 u94 94),(R u124 Z2276 124),(R u124 Z2276 124)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u4 Z339 4),(R Z5194 u87 87),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1393,(R Z6907 u94 94),Z1393,Z1393⟩,(R u64 Z2473 64),Z3587⟩,⟨⟨(R u68 Z581 68),Z5486,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1790 u39 39),Z7098,(R Z1790 u39 39),(R Z1790 u39 39)⟩,(R u53 Z2735 53),Z3883⟩,⟨⟨(R u96 Z803 96),Z5801,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u103 Z2024 103),(R (R Z7343 u92 92) u94 94),(R u103 Z2024 103),(R u103 Z2024 103)⟩,(R u57 Z2922 57),Z4344⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4668,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1182,(R Z6721 u94 94),Z1182,Z1182⟩,(R u46 (R u14 Z2352 14) 46),Z3263⟩,⟨⟨(R u68 Z378 68),(R (R Z5248 u87 87) u106 106),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1499,Z6941,Z1499,Z1499⟩,(R u121 (R u117 Z2551 117) 121),Z3721⟩,⟨⟨(R u14 Z653 14),Z5557,(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R u68 Z1848 68),Z7139,(R u68 Z1848 68),(R u68 Z1848 68)⟩,Z2753,Z4163⟩,⟨⟨Z908,Z5843,Z908,Z908⟩,⟨(R u103 Z2066 103),(R Z7439 u92 92),(R u103 Z2066 103),(R u103 Z2066 103)⟩,(R u121 Z2944 121),Z4388⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4716,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u121 Z1270 121),Z6780,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u46 (R u14 Z2368 14) 46),Z3412⟩,⟨⟨(R u14 Z459 14),Z5336,(R u14 Z459 14),(R u14 Z459 14)⟩,⟨Z1568,Z7037,Z1568,Z1568⟩,Z2623,Z3780⟩,⟨⟨(R u14 Z669 14),(R Z5668 u106 106),(R u14 Z669 14),(R u14 Z669 14)⟩,⟨(R u117 Z1903 117),Z7193,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u117 Z2787 117),(R Z4218 u87 87)⟩,⟨⟨(R u4 Z978 4),(R Z5990 u94 94),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u46 Z2149 46),(R Z7522 u94 94),(R u46 Z2149 46),(R u46 Z2149 46)⟩,(R u57 Z3010 57),Z4482⟩⟩,⟨⟨⟨(R u65 Z218 65),Z5108,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R Z1338 u92 92),(R Z6840 u94 94),(R Z1338 u92 92),(R Z1338 u92 92)⟩,(R u103 Z2435 103),Z3531⟩,⟨⟨(R Z541 u79 79),Z5406,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u1 Z1663 1),Z7068,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u124 Z2694 124),Z3827⟩,⟨⟨(R u15 Z717 15),(R Z5769 u106 106),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1966,(R Z7251 u94 94),Z1966,Z1966⟩,(R u64 Z2877 64),Z4260⟩,⟨⟨(R u117 Z1056 117),Z6202,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2233,(R Z7643 u94 94),Z2233,Z2233⟩,(R u124 Z3086 124),(R Z4568 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4632,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1125,Z6460,Z1125,Z1125⟩,⟨(R Z2290 u106 106),(R Z7757 u94 94),(R Z2290 u106 106),(R Z2290 u106 106)⟩,(R (R Z3205 u110 110) u128 128)⟩,⟨⟨(R u4 Z347 4),(R Z5207 u87 87),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1447,Z6914,Z1447,Z1447⟩,Z2489,Z3594⟩,⟨⟨(R Z595 u92 92),Z5495,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1815,(R (R Z7118 u92 92) u94 94),Z1815,Z1815⟩,(R u117 Z2739 117),Z3915⟩,⟨⟨(R u65 Z840 65),Z5813,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u103 Z2028 103),(R Z7356 u94 94),(R u103 Z2028 103),(R u103 Z2028 103)⟩,(R u121 Z2931 121),Z4353⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4676,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u96 Z1222 96),Z6736,(R u96 Z1222 96),(R u96 Z1222 96)⟩,(R u46 Z2356 46),(R u64 Z3278 64)⟩,⟨⟨(R u1 Z401 1),(R Z5290 u87 87),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u14 Z1508 14),Z6950,(R u14 Z1508 14),(R u14 Z1508 14)⟩,Z2582,Z3729⟩,⟨⟨(R u14 Z657 14),Z5568,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R u68 Z1857 68),Z7155,(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u53 Z2759 53),Z4172⟩,⟨⟨Z916,Z5849,Z916,Z916⟩,⟨Z2083,Z7458,Z2083,Z2083⟩,(R u57 Z2952 57),Z4398⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4732,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u121 Z1280 121),Z6794,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u15 Z2405 15),Z3424⟩,⟨⟨(R Z490 u106 106),(R Z5375 u106 106),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u15 Z1572 15),(R Z7042 u92 92),(R u15 Z1572 15),(R u15 Z1572 15)⟩,Z2647,Z3789⟩,⟨⟨(R u14 Z673 14),Z5685,(R u14 Z673 14),(R u14 Z673 14)⟩,⟨(R u117 (R u103 Z1913 103) 117),Z7202,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,(R u53 Z2810 53),(R Z4228 u87 87)⟩,⟨⟨(R u68 Z999 68),Z6110,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2196,(R Z7528 u94 94),Z2196,Z2196⟩,(R u57 Z3014 57),Z4490⟩⟩,⟨⟨⟨(R u14 Z243 14),(R Z5150 u106 106),(R u14 Z243 14),(R u14 Z243 14)⟩,⟨Z1347,Z6871,Z1347,Z1347⟩,(R u103 Z2444 103),Z3540⟩,⟨⟨Z546,Z5414,Z546,Z546⟩,⟨Z1729,Z7076,Z1729,Z1729⟩,(R u124 Z2701 124),Z3835⟩,⟨⟨(R u15 Z721 15),(R Z5777 u106 106),(R u15 Z721 15),(R u15 Z721 15)⟩,⟨Z1973,Z7278,Z1973,Z1973⟩,Z2892,Z4290⟩,⟨⟨(R u117 Z1069 117),(R Z6254 u94 94),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2239,(R Z7647 u94 94),Z2239,Z2239⟩,(R (R u124 (R Z3101 u92 92) 124) u128 128),(R Z4582 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4594,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1090,(R Z6310 u94 94),Z1090,Z1090⟩,⟨Z2264,(R (R Z7689 u92 92) u94 94),Z2264,Z2264⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R Z279 u78 78),Z5176,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1386,(R Z6891 u94 94),Z1386,Z1386⟩,(R u46 Z2465 46),Z3575⟩,⟨⟨(R u4 Z560 4),Z5450,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1762 u106 106),Z7083,(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u124 Z2710 124),Z3861⟩,⟨⟨(R u15 Z729 15),(R Z5788 u106 106),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u103 Z2008 103),Z7301,(R u103 Z2008 103),(R u103 Z2008 103)⟩,Z2908,Z4310⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4650,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1134,Z6620,Z1134,Z1134⟩,(R Z2344 u110 110),Z3237⟩,⟨⟨(R u68 Z365 68),(R Z5221 u87 87),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1473,Z6923,Z1473,Z1473⟩,(R Z2505 u128 128),Z3632⟩,⟨⟨Z644,(R Z5522 u106 106),Z644,Z644⟩,⟨(R u4 Z1828 4),(R Z7128 u94 94),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u117 Z2744 117),Z4132⟩,⟨⟨Z885,Z5827,Z885,Z885⟩,⟨(R u103 Z2057 103),Z7398,(R u103 Z2057 103),(R u103 Z2057 103)⟩,(R u121 Z2936 121),Z4364⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4692,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R Z1231 u87 87),(R Z6754 u94 94),(R Z1231 u87 87),(R Z1231 u87 87)⟩,(R u46 (R u14 Z2361 14) 46),Z3351⟩,⟨⟨(R u65 Z424 65),(R Z5309 u87 87),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u14 Z1519 14),(R Z6992 u94 94),(R u14 Z1519 14),(R u14 Z1519 14)⟩,Z2602,Z3739⟩,⟨⟨(R u46 (R u14 Z662 14) 46),Z5582,(R u46 (R u14 Z662 14) 46),(R u46 (R u14 Z662 14) 46)⟩,⟨(R u68 Z1864 68),Z7176,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u117 Z2780 117),(R Z4190 u87 87)⟩,⟨⟨Z958,Z5868,Z958,Z958⟩,⟨(R u121 Z2123 121),Z7492,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u124 (R u121 Z2973 121) 124),Z4414⟩⟩,⟨⟨⟨(R u65 Z202 65),Z5081,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1305,Z6815,Z1305,Z1305⟩,(R u15 Z2414 15),Z3462⟩,⟨⟨(R u15 Z506 15),Z5390,(R u15 Z506 15),(R u15 Z506 15)⟩,⟨(R (R Z1605 u79 79) u87 87),Z7053,(R (R Z1605 u79 79) u87 87),(R (R Z1605 u79 79) u87 87)⟩,Z2662,Z3801⟩,⟨⟨(R u15 Z710 15),(R Z5757 u106 106),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u46 Z1929 46),Z7218,(R u46 Z1929 46),(R u46 Z1929 46)⟩,(R u117 Z2834 117),(R Z4246 u87 87)⟩,⟨⟨(R u68 Z1015 68),Z6140,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2215,(R Z7579 u92 92),Z2215,Z2215⟩,(R u124 (R u121 Z3029 121) 124),Z4512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4614,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1101,Z6351,Z1101,Z1101⟩,⟨(R Z2268 u60 60),(R (R Z7695 u92 92) u94 94),(R Z2268 u60 60),(R Z2268 u60 60)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R (R Z328 u79 79) u87 87),Z5188,(R (R Z328 u79 79) u87 87),(R (R Z328 u79 79) u87 87)⟩,⟨(R Z1390 u92 92),Z6901,(R Z1390 u92 92),(R Z1390 u92 92)⟩,(R u64 (R u46 Z2470 46) 64),Z3583⟩,⟨⟨(R u4 Z566 4),(R Z5471 u106 106),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1779,Z7089,Z1779,Z1779⟩,(R u53 Z2729 53),Z3880⟩,⟨⟨(R u15 (R u14 Z760 14) 15),Z5795,(R u15 (R u14 Z760 14) 15),(R u15 (R u14 Z760 14) 15)⟩,⟨(R u103 Z2014 103),(R Z7333 u94 94),(R u103 Z2014 103),(R u103 Z2014 103)⟩,(R u57 Z2914 57),Z4334⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4658,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1153,Z6715,Z1153,Z1153⟩,(R u46 Z2349 46),(R Z3259 u128 128)⟩,⟨⟨(R u68 Z372 68),(R Z5231 u87 87),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1496 u94 94),(R Z6936 u94 94),(R Z1496 u94 94),(R Z1496 u94 94)⟩,(R u121 (R u117 Z2538 117) 121),Z3642⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R Z5547 u106 106),(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨(R u4 Z1836 4),(R Z7132 u94 94),(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u117 Z2749 117),(R Z4150 u106 106)⟩,⟨⟨Z901,Z5837,Z901,Z901⟩,⟨(R u103 Z2061 103),(R Z7423 u92 92),(R u103 Z2061 103),(R u103 Z2061 103)⟩,(R u121 Z2941 121),Z4376⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4706,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u57 Z1248 57),(R Z6769 u94 94),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u46 Z2365 46),Z3357⟩,⟨⟨(R u65 Z431 65),Z5326,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u15 Z1565 15),Z7022,(R u15 Z1565 15),(R u15 Z1565 15)⟩,Z2610,Z3775⟩,⟨⟨(R u14 Z666 14),(R Z5664 u106 106),(R u14 Z666 14),(R u14 Z666 14)⟩,⟨(R u53 Z1881 53),Z7185,(R u53 Z1881 53),(R u53 Z1881 53)⟩,(R u117 Z2784 117),(R Z4200 u87 87)⟩,⟨⟨(R Z968 u87 87),Z5966,(R Z968 u87 87),(R Z968 u87 87)⟩,⟨(R Z2131 u106 106),(R (R Z7512 u92 92) u94 94),(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u121 Z2979 121),(R Z4474 u106 106)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R Z5092 u106 106),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R (R Z1335 u92 92) u94 94),Z6826,(R (R Z1335 u92 92) u94 94),(R (R Z1335 u92 92) u94 94)⟩,(R u103 Z2429 103),Z3493⟩,⟨⟨Z529,Z5399,Z529,Z529⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),Z7059,(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,Z2667,Z3809⟩,⟨⟨(R u15 Z714 15),(R Z5766 u106 106),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨Z1954,(R (R Z7238 u92 92) u94 94),Z1954,Z1954⟩,(R u117 (R u103 Z2846 103) 117),Z4254⟩,⟨⟨(R u53 Z1036 53),Z6176,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z2224,Z7597,Z2224,Z2224⟩,(R u121 Z3039 121),(R Z4562 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4624,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1118,Z6416,Z1118,Z1118⟩,⟨(R u124 Z2278 124),(R Z7736 u94 94),(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3158⟩,⟨⟨(R u4 Z340 4),(R Z5201 u87 87),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1396,Z6908,Z1396,Z1396⟩,(R u64 Z2474 64),Z3589⟩,⟨⟨(R u68 Z583 68),Z5490,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u103 Z1802 103),(R Z7108 u94 94),(R u103 Z1802 103),(R u103 Z1802 103)⟩,(R u53 Z2736 53),Z3884⟩,⟨⟨(R u96 Z804 96),Z5805,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u103 Z2025 103),(R Z7344 u92 92),(R u103 Z2025 103),(R u103 Z2025 103)⟩,(R u57 Z2928 57),Z4346⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4670,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1185,Z6722,Z1185,Z1185⟩,(R u46 Z2353 46),(R u64 Z3266 64)⟩,⟨⟨(R u68 Z379 68),(R (R Z5270 u87 87) u106 106),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1505,Z6943,Z1505,Z1505⟩,Z2560,Z3722⟩,⟨⟨(R u14 Z654 14),Z5562,(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R u68 Z1851 68),Z7140,(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u53 Z2754 53),Z4164⟩,⟨⟨Z911,Z5845,Z911,Z911⟩,⟨Z2070,(R Z7447 u94 94),Z2070,Z2070⟩,(R u121 Z2945 121),Z4392⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4718,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u121 Z1271 121),(R Z6783 u94 94),(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2401,Z3413⟩,⟨⟨Z464,Z5338,Z464,Z464⟩,⟨(R u15 Z1569 15),Z7038,(R u15 Z1569 15),(R u15 Z1569 15)⟩,Z2634,Z3783⟩,⟨⟨(R u46 (R u14 Z670 14) 46),(R Z5670 u106 106),(R u46 (R u14 Z670 14) 46),(R u46 (R u14 Z670 14) 46)⟩,⟨(R u117 Z1905 117),Z7196,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u117 Z2788 117),(R Z4222 u87 87)⟩,⟨⟨(R u4 Z984 4),Z6046,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2151,(R Z7523 u94 94),Z2151,Z2151⟩,(R u57 Z3011 57),Z4484⟩⟩,⟨⟨⟨(R u65 Z219 65),Z5109,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R (R Z1340 u92 92) u94 94),(R Z6842 u94 94),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,(R u103 Z2438 103),Z3534⟩,⟨⟨Z543,Z5407,Z543,Z543⟩,⟨(R u65 Z1689 65),Z7070,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u124 Z2697 124),Z3830⟩,⟨⟨(R u15 Z718 15),(R Z5770 u106 106),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨Z1969,(R Z7254 u94 94),Z1969,Z1969⟩,Z2878,Z4266⟩,⟨⟨(R u117 Z1058 117),Z6212,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2236,(R Z7644 u94 94),Z2236,Z2236⟩,(R u124 Z3092 124),(R Z4570 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4634,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1126 u94 94),(R (R Z6496 u92 92) u94 94),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2321,Z7840,Z2321,Z2321⟩,(R (R Z3206 u94 94) u128 128)⟩,⟨⟨(R u4 Z351 4),(R Z5208 u87 87),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1469,Z6917,Z1469,Z1469⟩,Z2498,Z3595⟩,⟨⟨Z599,Z5499,Z599,Z599⟩,⟨Z1818,(R Z7119 u92 92),Z1818,Z1818⟩,(R u117 Z2740 117),(R Z4122 u87 87)⟩,⟨⟨(R u65 Z849 65),Z5816,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u103 Z2029 103),(R Z7359 u94 94),(R u103 Z2029 103),(R u103 Z2029 103)⟩,(R u121 Z2932 121),Z4354⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4678,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u96 Z1223 96),(R Z6738 u94 94),(R u96 Z1223 96),(R u96 Z1223 96)⟩,(R u46 (R u14 Z2357 14) 46),Z3317⟩,⟨⟨(R u65 Z415 65),(R Z5294 u87 87),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1509,(R Z6972 u94 94),Z1509,Z1509⟩,Z2585,Z3730⟩,⟨⟨(R u14 Z658 14),Z5570,(R u14 Z658 14),(R u14 Z658 14)⟩,⟨(R u68 Z1859 68),Z7161,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u53 Z2760 53),Z4174⟩,⟨⟨Z917,Z5852,Z917,Z917⟩,⟨(R u57 Z2086 57),Z7471,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z2953 57),Z4400⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z5057 u87 87),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1288,(R Z6796 u94 94),Z1288,Z1288⟩,Z2407,Z3427⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z5380 u106 106),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R u15 Z1573 15),(R Z7043 u94 94),(R u15 Z1573 15),(R u15 Z1573 15)⟩,Z2648,Z3792⟩,⟨⟨(R u15 Z706 15),Z5686,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u117 Z1914 117),(R Z7204 u92 92),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u53 Z2817 53),(R Z4230 u87 87)⟩,⟨⟨(R u68 Z1002 68),Z6112,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2198,(R Z7529 u94 94),Z2198,Z2198⟩,(R u57 Z3015 57),Z4498⟩⟩,⟨⟨⟨(R u14 Z248 14),(R Z5155 u106 106),(R u14 Z248 14),(R u14 Z248 14)⟩,⟨Z1349,Z6872,Z1349,Z1349⟩,(R Z2450 u79 79),Z3563⟩,⟨⟨(R u4 Z548 4),Z5417,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1734,Z7077,Z1734,Z1734⟩,(R u124 Z2703 124),Z3837⟩,⟨⟨(R u15 Z722 15),(R Z5779 u106 106),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R Z1974 u110 110),Z7284,(R Z1974 u110 110),(R Z1974 u110 110)⟩,Z2898,Z4294⟩,⟨⟨(R Z1070 u87 87),(R Z6256 u94 94),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z2240,(R Z7649 u94 94),Z2240,Z2240⟩,(R u124 (R Z3102 u92 92) 124),(R Z4584 u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19709 ok19709)
