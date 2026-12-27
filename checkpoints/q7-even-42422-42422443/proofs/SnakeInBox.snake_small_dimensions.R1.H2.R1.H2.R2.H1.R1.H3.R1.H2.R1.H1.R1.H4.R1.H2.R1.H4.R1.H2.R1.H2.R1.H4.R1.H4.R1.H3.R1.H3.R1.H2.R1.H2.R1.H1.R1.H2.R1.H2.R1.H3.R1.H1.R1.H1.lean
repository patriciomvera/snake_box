import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s32207 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3244383) (lf 140750777352262) (lf 90117)) (node (lf 127005875298467) (lf 837768490630152236) (lf 127005875298467) (lf 127005875298467)) (node (lf 6107553867) (lf 8486421110491804434490) (lf 6107553867) (lf 6107553867)) (node (lf 7315497005) (lf 124806382223392) (lf 7315497005) (lf 7315497005))) (node (node (lf 1646745) (lf 117656670355500) (lf 1646745) (lf 1646745)) (node (lf 12282388627) (lf 125351037239340) (lf 12282388627) (lf 12282388627)) (node (lf 62127843434513) (lf 8486484170782192386124) (lf 62127843434513) (lf 62127843434513)) (node (lf 8523800663) (lf 1044938474623098940) (lf 8523800663) (lf 8523800663))) (node (node (lf 10182836929063844724740) (lf 1135007169977434119) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12416639145) (lf 138546787385390) (lf 12416639145) (lf 12416639145)) (node (lf 6376087579) (lf 125351842578516) (lf 6376087579) (lf 6376087579)) (node (lf 1148555360443678910) (lf 846773496498847758) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 10805747853) (lf 9060614228) (lf 10805747853) (lf 10805747853)) (node (lf 13356277955) (lf 9371972909123995729972) (lf 13356277955) (lf 13356277955)) (node (lf 9003074085041039229092) (lf 1022407284762116108) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3391789) (lf 936845490254381088) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1335431) (lf 3260777) (lf 7969876248729490063420) (lf 1335431)) (node (lf 15637749927) (lf 1144014369366392876) (lf 15637749927) (lf 15637749927)) (node (lf 5436448837) (lf 102262098264122) (lf 5436448837) (lf 5436448837)) (node (lf 16040911055) (lf 1022420480512458788) (lf 16040911055) (lf 16040911055))) (node (node (lf 9887652990688889487364) (lf 112159112134702) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 101716973740181) (lf 1135006070465789998) (lf 101716973740181) (lf 101716973740181)) (node (lf 5839167571) (lf 1144026463994773580) (lf 5839167571) (lf 5839167571)) (node (lf 17249001689) (lf 1022435876628267088) (lf 17249001689) (lf 17249001689))) (node (node (lf 14429905047) (lf 102263507779642) (lf 14429905047) (lf 14429905047)) (node (lf 103916399648923) (lf 7527109350565335220276) (lf 103916399648923) (lf 103916399648923)) (node (lf 6510256205) (lf 1135024762163822678) (lf 6510256205) (lf 6510256205)) (node (lf 3260681) (lf 6789122476433113088020) (lf 3260681) (lf 3260681))) (node (node (lf 12819062935) (lf 1035947767908483077) (lf 12819062935) (lf 12819062935)) (node (lf 918844288368394372) (lf 7896125297933001785398) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 9076870067985174806694) (lf 1022405085873045518) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3473719) (lf 972865486751203360) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1613957) (lf 3424627) (lf 1613957) (lf 1613957)) (node (lf 11068316684945203691532) (lf 1035940071326973996) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1695823) (lf 102262098362426) (lf 1695823) (lf 1695823)) (node (lf 811059) (lf 124806919225400) (lf 811059) (lf 811059))) (node (node (lf 1140973581) (lf 139646903238702) (lf 1140973581) (lf 1140973581)) (node (lf 1499191) (lf 102262098051118) (lf 1499191) (lf 1499191)) (node (lf 52232775721031) (lf 981897975981359182) (lf 52232775721031) (lf 52232775721031)) (node (lf 1108019664322756792) (lf 792718206208000012) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 14563877015) (lf 981896874993221639) (lf 14563877015) (lf 14563877015)) (node (lf 8389107757) (lf 8486421107193269551156) (lf 8389107757) (lf 8389107757)) (node (lf 12913288357932669026390) (lf 1144034160576036954) (lf 12913288357932669026390) (lf 12913288357932669026390)) (node (lf 3195157) (lf 8560145015501272629268) (lf 3195157) (lf 3195157))) (node (node (lf 11208532131) (lf 139646433230853) (lf 11208532131) (lf 11208532131)) (node (lf 127008023109831) (lf 1135007169977679926) (lf 127008023109831) (lf 127008023109831)) (node (lf 1007725) (lf 1022405086275698708) (lf 1007725) (lf 1007725)) (node (lf 3522881) (lf 140749300875302) (lf 3522881) (lf 3522881)))) (node (node (node (lf 335897) (lf 3441023) (lf 335897) (lf 335897)) (node (lf 11879645328) (lf 126450682986540) (lf 11879645328) (lf 11879645328)) (node (lf 131405666967695) (lf 981896874993287244) (lf 131405666967695) (lf 131405666967695)) (node (lf 9224480056518695862450) (lf 17181925552) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 7674638256168252850316) (lf 1135006071070359604) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 105015642742935) (lf 1144027563506122798) (lf 105015642742935) (lf 105015642742935)) (node (lf 972895731106496662) (lf 117654187327572) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 9445872513900345131196) (lf 7674692288364302270476) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 12550627475) (lf 1035941173053407310) (lf 12550627475) (lf 12550627475)) (node (lf 69823216705583) (lf 8043744285419708792884) (lf 69823216705583) (lf 69823216705583)) (node (lf 811043) (lf 139646433362016) (lf 811043) (lf 811043)) (node (lf 3178785) (lf 1153035863883120662) (lf 3178785) (lf 3178785))) (node (node (lf 1026913085091496068) (lf 1144040758115811430) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 7047159881) (lf 1144014369366736950) (lf 7047159881) (lf 7047159881)) (node (lf 1958059) (lf 1022420479572934678) (lf 1958059) (lf 1958059)) (node (lf 3178833) (lf 1044938479454978108) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 155659) (lf 3514795) (lf 140751448440912) (lf 155659)) (node (lf 1035927981128999046) (lf 981883680853491756) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 13758980291) (lf 927843783457488954) (lf 13758980291) (lf 13758980291)) (node (lf 1957999) (lf 1022421579755667488) (lf 1957999) (lf 1957999))) (node (node (lf 1812045835) (lf 9060483116) (lf 1812045835) (lf 1812045835)) (node (lf 1482805) (lf 139646433230892) (lf 1482805) (lf 1482805)) (node (lf 62128917192721) (lf 1026932871938179148) (lf 62128917192721) (lf 62128917192721)) (node (lf 7986667575) (lf 1022431477373730878) (lf 7986667575) (lf 7986667575))) (node (node (lf 12147957909) (lf 918836587625283642) (lf 12147957909) (lf 12147957909)) (node (lf 833265998702641304) (lf 126451354222638) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 120410684874907) (lf 1135033558256894036) (lf 120410684874907) (lf 120410684874907)) (node (lf 3187075) (lf 936845489046421518) (lf 3187075) (lf 3187075))) (node (node (lf 87971266199692) (lf 138547525812308) (lf 87971266199692) (lf 87971266199692)) (node (lf 14161600707) (lf 1144013269855240244) (lf 14161600707) (lf 14161600707)) (node (lf 1892455) (lf 846753702403866636) (lf 1892455) (lf 1892455)) (node (lf 3359023) (lf 140749300826144) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1597579) (lf 3391851) (lf 1153040264479834172) (lf 1597579)) (node (lf 12416589993) (lf 981886979388424236) (lf 12416589993) (lf 12416589993)) (node (lf 114912724082829) (lf 963872581281824826) (lf 114912724082829) (lf 114912724082829)) (node (lf 1657386792662171752) (lf 124805576376356) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 13758505101) (lf 117656804573230) (lf 13758505101) (lf 13758505101)) (node (lf 103916265447589) (lf 100061195714606) (lf 103916265447589) (lf 103916265447589)) (node (lf 14430134467) (lf 1035941170838667342) (lf 14430134467) (lf 14430134467)) (node (lf 17248985321) (lf 140752723771472) (lf 17248985321) (lf 17248985321))) (node (node (lf 2214797335) (lf 927853682350473292) (lf 2214797335) (lf 2214797335)) (node (lf 9224227824150619963546) (lf 8043618184630142189620) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1567320846489043020) (lf 9298185951520720978006) (lf 1567320846489043020) (lf 1567320846489043020)) (node (lf 3195149) (lf 846773496901500948) (lf 3195149) (lf 3195149))) (node (node (lf 87971266216078) (lf 1135026961187028999) (lf 87971266216078) (lf 87971266216078)) (node (lf 1026932878649892996) (lf 8486421108292781178934) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 62129454243881) (lf 1022418280012775438) (lf 62129454243881) (lf 62129454243881)) (node (lf 3309881) (lf 855780697230000164) (lf 3309881) (lf 3309881)))) (node (node (node (lf 581639) (lf 3449251) (lf 581639) (lf 581639)) (node (lf 90673421238057828838834188) (lf 113255335444524) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 44535523106831) (lf 9298185936127558189114) (lf 44535523106831) (lf 44535523106831)) (node (lf 2056437) (lf 124807321878590) (lf 2056437) (lf 2056437))) (node (node (lf 5435957261) (lf 918833288956182580) (lf 5435957261) (lf 5435957261)) (node (lf 30239992635415) (lf 112155823800366) (lf 30239992635415) (lf 30239992635415)) (node (lf 103367511432038939215151174) (lf 113257214640206) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1040507) (lf 7674584201973245181964) (lf 1040507) (lf 1040507))) (node (node (lf 12416458905) (lf 1026932874152804428) (lf 12416458905) (lf 12416458905)) (node (lf 16980091067) (lf 8043708256622689763380) (lf 16980091067) (lf 16980091067)) (node (lf 6510338129) (lf 1035947768579670106) (lf 6510338129) (lf 6510338129)) (node (lf 3326229) (lf 7231844335302459260950) (lf 3326229) (lf 3326229))) (node (node (lf 12013854883) (lf 125353251962980) (lf 12013854883) (lf 12013854883)) (node (lf 8486466157489772093574) (lf 963870383332311094) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 909355) (lf 1022418280415428628) (lf 909355) (lf 909355)) (node (lf 3227973) (lf 1044926379995152422) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1187975) (lf 8925855788) (lf 1187975) (lf 1187975)) (node (lf 1466419) (lf 981902372551442476) (lf 1466419) (lf 1466419)) (node (lf 936862535504150670) (lf 112157702914124) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 8389566517) (lf 1022431476971077688) (lf 8389566517) (lf 8389566517))) (node (node (lf 1812127763) (lf 837769595309211702) (lf 1812127763) (lf 1812127763)) (node (lf 9076653869361651925158) (lf 7516880942) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1108003719927611542) (lf 1144031961552699476) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2089087) (lf 1153029266142167052) (lf 2089087) (lf 2089087))) (node (node (lf 14698111123) (lf 1135020364855738446) (lf 14698111123) (lf 14698111123)) (node (lf 17114325179) (lf 8412697181293080428596) (lf 17114325179) (lf 17114325179)) (node (lf 1859747) (lf 9371981942711529554020) (lf 1859747) (lf 1859747)) (node (lf 3293473) (lf 936845489851727898) (lf 3293473) (lf 3293473))) (node (node (lf 1368103) (lf 139646903238768) (lf 1368103) (lf 1368103)) (node (lf 15638012103) (lf 9371972910223507357750) (lf 15638012103) (lf 15638012103)) (node (lf 1663147) (lf 1044959918186889238) (lf 1663147) (lf 1663147)) (node (lf 3424599) (lf 936853187909517374) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 548899) (lf 3457381) (lf 17181311070) (lf 548899)) (node (lf 3825541159) (lf 98963563118636) (lf 3825541159) (lf 3825541159)) (node (lf 14698537163) (lf 8412643141396086767674) (lf 14698537163) (lf 14698537163)) (node (lf 7584210991) (lf 1022435873407041568) (lf 7584210991) (lf 7584210991))) (node (node (lf 9597722763) (lf 8926396460) (lf 9597722763) (lf 9597722763)) (node (lf 31339638464533) (lf 1135033558256893996) (lf 31339638464533) (lf 31339638464533)) (node (lf 114912858316945) (lf 1144026463994642508) (lf 114912858316945) (lf 114912858316945)) (node (lf 2023607) (lf 1022431477776384068) (lf 2023607) (lf 2023607))) (node (node (lf 10256777027746147745798) (lf 981886982408585274) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 32439015923739) (lf 139646433361966) (lf 32439015923739) (lf 32439015923739)) (node (lf 1126020317460381850) (lf 1144052852273938516) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3416479) (lf 7305793436785970806798) (lf 3416479) (lf 3416479))) (node (node (lf 103364831641740) (lf 117656670568534) (lf 103364831641740) (lf 103364831641740)) (node (lf 55531042086981) (lf 7896044233139708969014) (lf 55531042086981) (lf 55531042086981)) (node (lf 108203214782563297027211302) (lf 1022431474018287628) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3522863) (lf 846764697184600096) (lf 3522863) (lf 3522863)))) (node (node (node (lf 7158066364012550996100) (lf 3375473) (lf 891820484667686980) (lf 7158066364012550996100)) (node (lf 1400875) (lf 1135009369000722476) (lf 1400875) (lf 1400875)) (node (lf 130306155323533) (lf 981886979791339578) (lf 130306155323533) (lf 130306155323533)) (node (lf 1657386792527921232) (lf 1022418281623388198) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 9961448974183116652550) (lf 125353251864622) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 134702591025301) (lf 1135007169977434158) (lf 134702591025301) (lf 134702591025301)) (node (lf 981902380672499858) (lf 8043744299713359953998) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16443449529) (lf 792711609138135052) (lf 16443449529) (lf 16443449529))) (node (node (lf 3825410069) (lf 112155823800327) (lf 3825410069) (lf 3825410069)) (node (lf 4094124085) (lf 9297996781644673400884) (lf 4094124085) (lf 4094124085)) (node (lf 53332690001999) (lf 9371981935014948159574) (lf 53332690001999) (lf 53332690001999)) (node (lf 3326221) (lf 96766956126228) (lf 3326221) (lf 3326221))) (node (node (lf 104463940632718) (lf 125353386082400) (lf 104463940632718) (lf 104463940632718)) (node (lf 98530627489893313900199942) (lf 8043708257722201391158) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15638257893) (lf 1022425976594284558) (lf 15638257893) (lf 15638257893)) (node (lf 3440955) (lf 140749300858916) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1630343) (lf 3391869) (lf 1630343) (lf 1630343)) (node (lf 11142112669538808283150) (lf 1035941170838618156) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 52232104534031) (lf 927853679062138956) (lf 52232104534031) (lf 52232104534031)) (node (lf 2023651) (lf 124808529838160) (lf 2023651) (lf 2023651))) (node (node (lf 11879456911) (lf 98965106884660) (lf 11879456911) (lf 11879456911)) (node (lf 101717107957927) (lf 112157702848558) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311441748167) (lf 9371972923417646891086) (lf 119311441748167) (lf 119311441748167)) (node (lf 2089211) (lf 855780695619387404) (lf 2089211) (lf 2089211))) (node (node (lf 1270046982567772170) (lf 1135019265209892940) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 4228341815) (lf 9298086853637220974644) (lf 4228341815) (lf 4228341815)) (node (lf 53332689952801) (lf 1035953265466703968) (lf 53332689952801) (lf 53332689952801)) (node (lf 3277079) (lf 846773497035718678) (lf 3277079) (lf 3277079))) (node (node (lf 55528357404707) (lf 1144039658738401380) (lf 55528357404707) (lf 55528357404707)) (node (lf 5436416071) (lf 8486484158687564480566) (lf 5436416071) (lf 5436416071)) (node (lf 1958125) (lf 1022425976996937748) (lf 1958125) (lf 1958125)) (node (lf 3211591) (lf 101166881685560) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1187973) (lf 100064618266668) (lf 1187973) (lf 1187973)) (node (lf 3959840803) (lf 1135024762163740716) (lf 3959840803) (lf 3959840803)) (node (lf 1071970524325265550) (lf 963882476886474828) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 2072821) (lf 882808887701962812) (lf 2072821) (lf 2072821))) (node (node (lf 14161191059) (lf 100064618610742) (lf 14161191059) (lf 14161191059)) (node (lf 9076653868811560468630) (lf 117655261069358) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12691760790363645214744) (lf 119854284357716) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 14093884496544365527102) (lf 5903633721598635327502) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 120409073868947) (lf 119855827861588) (lf 120409073868947) (lf 120409073868947)) (node (lf 4228358177) (lf 1026919677798645812) (lf 4228358177) (lf 4228358177)) (node (lf 107598678076773038304280612) (lf 1144040757645934694) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3227941) (lf 6789140497428692369440) (lf 3227941) (lf 3227941))) (node (node (lf 56628540203047) (lf 102258474074156) (lf 56628540203047) (lf 56628540203047)) (node (lf 14564335817) (lf 1144014369366868022) (lf 14564335817) (lf 14564335817)) (node (lf 8389533805) (lf 846761398985261082) (lf 8389533805) (lf 8389533805)) (node (lf 3227993) (lf 891820490170613828) (lf 3227993) (lf 3227993))))) (node (node (node (node (lf 1335429) (lf 3457383) (lf 7231979461982978293816) (lf 1335429)) (node (lf 7046897705) (lf 100061195714604) (lf 7046897705) (lf 7046897705)) (node (lf 1679437) (lf 963872580610719802) (lf 1679437) (lf 1679437)) (node (lf 8523735119) (lf 1022408385884373028) (lf 8523735119) (lf 8523735119))) (node (node (lf 11476885643) (lf 98964972404782) (lf 11476885643) (lf 11476885643)) (node (lf 93091568025198314593337380) (lf 837768490630152238) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 114912791199888) (lf 1035940071998275660) (lf 114912791199888) (lf 114912791199888)) (node (lf 16577781975) (lf 1022431477910601798) (lf 16577781975) (lf 16577781975))) (node (node (lf 118209782161559) (lf 1026922976333217797) (lf 118209782161559) (lf 118209782161559)) (node (lf 94905178124557991190806554) (lf 7896026217641687826484) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 8389402715) (lf 9371927891819419615318) (lf 8389402715) (lf 8389402715)) (node (lf 3383707) (lf 6789077440436839301140) (lf 3383707) (lf 3383707))) (node (node (lf 10805764239) (lf 119853210615815) (lf 10805764239) (lf 10805764239)) (node (lf 97926681115943859833552900) (lf 9297996782744185028662) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 9076870068535266394310) (lf 140752723214348) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3473717) (lf 8560181050895361425440) (lf 3473717) (lf 3473717)))) (node (node (node (lf 565253) (lf 3482023) (lf 140751447769168) (lf 565253)) (node (lf 12550758563) (lf 963882476215304236) (lf 12550758563) (lf 12550758563)) (node (lf 8707800064226900869260) (lf 9298140900131284402234) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 958515) (lf 1022425978204897318) (lf 958515) (lf 958515))) (node (node (lf 13892722831) (lf 8926396462) (lf 13892722831) (lf 13892722831)) (node (lf 9002857885867424759956) (lf 102260219002926) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 48933972254741) (lf 9298122896727891165262) (lf 48933972254741) (lf 48933972254741)) (node (lf 15638143161) (lf 7231790286609372577804) (lf 15638143161) (lf 15638143161))) (node (node (lf 5973155865) (lf 963882476215304199) (lf 5973155865) (lf 5973155865)) (node (lf 68723570860085) (lf 7896125296833490157620) (lf 68723570860085) (lf 68723570860085)) (node (lf 69825364451415) (lf 1026940568519573594) (lf 69825364451415) (lf 69825364451415)) (node (lf 3260687) (lf 1153022669609173012) (lf 3260687) (lf 3260687))) (node (node (lf 1297089471455625232) (lf 138546787385349) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 127007486189767) (lf 100062001266742) (lf 127007486189767) (lf 127007486189767)) (node (lf 15638241449) (lf 1044959917650018318) (lf 15638241449) (lf 15638241449)) (node (lf 3350935) (lf 846773498109460518) (lf 3350935) (lf 3350935)))) (node (node (node (lf 335877) (lf 3539325) (lf 335877) (lf 335877)) (node (lf 11142328850567594819598) (lf 117653516222508) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 114912858300615) (lf 8412643151291691417676) (lf 114912858300615) (lf 114912858300615)) (node (lf 2056403) (lf 127558583976040) (lf 2056403) (lf 2056403))) (node (node (lf 14026940557) (lf 1026919680013271092) (lf 14026940557) (lf 14026940557)) (node (lf 135802102669463) (lf 981897974504865838) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804250415255) (lf 1135020364117442638) (lf 135804250415255) (lf 135804250415255)) (node (lf 14020088513050675347516) (lf 96766419255308) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1269907) (lf 963883579015348302) (lf 1269907) (lf 1269907)) (node (lf 8523341879) (lf 1026919677798547508) (lf 8523341879) (lf 8523341879)) (node (lf 53332287299617) (lf 126451354222688) (lf 53332287299617) (lf 53332287299617)) (node (lf 3195163) (lf 96767090343958) (lf 3195163) (lf 3195163))) (node (node (lf 99517145063587) (lf 1135033558256893957) (lf 99517145063587) (lf 99517145063587)) (node (lf 5973286981) (lf 1026920777310273590) (lf 5973286981) (lf 5973286981)) (node (lf 1941675) (lf 1022405086409916438) (lf 1941675) (lf 1941675)) (node (lf 3342663) (lf 882808892869345340) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1253521) (lf 113258623778860) (lf 1253521) (lf 1253521)) (node (lf 12148170915) (lf 1035947767908483116) (lf 12148170915) (lf 12148170915)) (node (lf 62127843434573) (lf 9298122895628379537484) (lf 62127843434573) (lf 62127843434573)) (node (lf 16980549813) (lf 936852083230507068) (lf 16980549813) (lf 16980549813))) (node (node (lf 12013756563) (lf 100064484524086) (lf 12013756563) (lf 12013756563)) (node (lf 3825639465) (lf 119854284357678) (lf 3825639465) (lf 3825639465)) (node (lf 14564384921) (lf 126450683084884) (lf 14564384921) (lf 14564384921)) (node (lf 1153061709118619886) (lf 792721504877150222) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 12684894363) (lf 125351037140999) (lf 12684894363) (lf 12684894363)) (node (lf 175926021685280) (lf 1144013269855109172) (lf 175926021685280) (lf 175926021685280)) (node (lf 134705812644005) (lf 1022398488668962828) (lf 134705812644005) (lf 134705812644005)) (node (lf 3227943) (lf 828759099197292576) (lf 3227943) (lf 3227943))) (node (node (lf 88859811120685952352403462) (lf 125351036829740) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1663051) (lf 7896125300132025040954) (lf 1663051) (lf 1663051)) (node (lf 7315693645) (lf 1022435873004388378) (lf 7315693645) (lf 7315693645)) (node (lf 3391835) (lf 140750643134532) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 155653) (lf 3277151) (lf 972891880533196880) (lf 155653)) (node (lf 819747502366670982) (lf 918833285130780716) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 5302214667) (lf 918836586081779770) (lf 5302214667) (lf 5302214667)) (node (lf 16980484325) (lf 1022418281220735008) (lf 16980484325) (lf 16980484325))) (node (node (lf 1646761) (lf 119855827861548) (lf 1646761) (lf 1646761)) (node (lf 12550824099) (lf 126450683084844) (lf 12550824099) (lf 12550824099)) (node (lf 62128917192781) (lf 981896876469731404) (lf 62128917192781) (lf 62128917192781)) (node (lf 8523800631) (lf 1044959920737026108) (lf 8523800631) (lf 8523800631))) (node (node (lf 10182981044251920580612) (lf 1144014369836744758) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12416639129) (lf 139646433230894) (lf 12416639129) (lf 12416639129)) (node (lf 6107521051) (lf 1135032458745249876) (lf 6107521051) (lf 6107521051)) (node (lf 17249067261) (lf 855780695753605134) (lf 17249067261) (lf 17249067261))) (node (node (lf 12684894357) (lf 138546787287045) (lf 12684894357) (lf 12684894357)) (node (lf 13624713411) (lf 9298194940028278063156) (lf 13624713411) (lf 13624713411)) (node (lf 8707908163813707907236) (lf 1022408384273760268) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3440941) (lf 972874287273410592) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1597575) (lf 3309929) (lf 7969930291925018607676) (lf 1597575)) (node (lf 11879653541) (lf 918836583665713196) (lf 11879653541) (lf 11879653541)) (node (lf 44535388872717) (lf 1135009369000935482) (lf 44535388872717) (lf 44535388872717)) (node (lf 17114718415) (lf 1022425978070679588) (lf 17114718415) (lf 17114718415))) (node (node (lf 9887797105876965343236) (lf 113258623778862) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 103915996995749) (lf 1144013269854748718) (lf 103915996995749) (lf 103915996995749)) (node (lf 6107603027) (lf 9372081008709192351820) (lf 6107603027) (lf 6107603027)) (node (lf 17249001657) (lf 114355853836368) (lf 17249001657) (lf 17249001657))) (node (node (lf 7896026202252887867526) (lf 1135009369605242938) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 105015911211163) (lf 7600896326860307644468) (lf 105015911211163) (lf 105015911211163)) (node (lf 8389402709) (lf 1144031961552781398) (lf 8389402709) (lf 8389402709)) (node (lf 3293449) (lf 6936696429023057936404) (lf 3293449) (lf 3293449))) (node (node (lf 12819062927) (lf 1035947770123173978) (lf 12819062927) (lf 12819062927)) (node (lf 8412634141899923931268) (lf 8043699250522946633782) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1908841) (lf 1022407284896333838) (lf 1908841) (lf 1908841)) (node (lf 3178809) (lf 140748226543648) (lf 3178809) (lf 3178809)))) (node (node (node (lf 122887) (lf 3473779) (lf 122887) (lf 122887)) (node (lf 11068532865973856059428) (lf 112157702848556) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 52232238784587) (lf 1135009369001033786) (lf 52232238784587) (lf 52232238784587)) (node (lf 679987) (lf 103365904982076) (lf 679987) (lf 679987))) (node (node (lf 2214731791) (lf 139647037456430) (lf 2214731791) (lf 2214731791)) (node (lf 34638441930791) (lf 1135009369000722478) (lf 34638441930791) (lf 34638441930791)) (node (lf 52232775720983) (lf 9298140911126400680014) (lf 52232775720983) (lf 52232775720983)) (node (lf 1153056760108089528) (lf 792721504742932492) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 10805780629) (lf 112159112298572) (lf 10805780629) (lf 10805780629)) (node (lf 68723570810925) (lf 918833287546896436) (lf 68723570810925) (lf 68723570810925)) (node (lf 12913288357932669026382) (lf 1026940569324912730) (lf 12913288357932669026382) (lf 12913288357932669026382)) (node (lf 3227925) (lf 7674728321559367811092) (lf 3227925) (lf 3227925))) (node (node (lf 11476967587) (lf 139646903238752) (lf 11476967587) (lf 11476967587)) (node (lf 7896134315035445444742) (lf 963870382258569270) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 892971) (lf 1022407285298987028) (lf 892971) (lf 892971)) (node (lf 3547567) (lf 7969840207837843128358) (lf 3547567) (lf 3547567)))) (node (node (node (lf 598041) (lf 3473791) (lf 598041) (lf 598041)) (node (lf 1450128) (lf 7516880940) (lf 1450128) (lf 1450128)) (node (lf 113813078204559) (lf 112156629172300) (lf 113813078204559) (lf 113813078204559)) (node (lf 2007157) (lf 846777891659677752) (lf 2007157) (lf 2007157))) (node (node (lf 1204243) (lf 1144013270325116980) (lf 1204243) (lf 1204243)) (node (lf 135802505322647) (lf 119852807913518) (lf 135802505322647) (lf 135802505322647)) (node (lf 1108004270019068054) (lf 1026938369496236116) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 1153060609606975676) (lf 7969840193544191967244) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 12550627467) (lf 113258624057422) (lf 12550627467) (lf 12550627467)) (node (lf 69823216672815) (lf 963869282746941492) (lf 69823216672815) (lf 69823216672815)) (node (lf 1876195) (lf 1144052852273938528) (lf 1876195) (lf 1876195)) (node (lf 3211553) (lf 828759098794639386) (lf 3211553) (lf 3211553))) (node (node (lf 8412526037914533249156) (lf 1144040758250029158) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13490512069) (lf 8486529194683838267446) (lf 13490512069) (lf 13490512069)) (node (lf 1859787) (lf 1022425977131155478) (lf 1859787) (lf 1859787)) (node (lf 3244369) (lf 140750106263612) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 286731) (lf 3375461) (lf 118759067730008) (lf 286731)) (node (lf 1035927981061849222) (lf 98962489376812) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14698520779) (lf 7896134307331279798330) (lf 14698520779) (lf 14698520779)) (node (lf 7584211047) (lf 1022424878290599968) (lf 7584211047) (lf 7584211047))) (node (node (lf 5033271307) (lf 125353251864620) (lf 5033271307) (lf 5033271307)) (node (lf 29140480991253) (lf 1135032458745249836) (lf 29140480991253) (lf 29140480991253)) (node (lf 101553310987325458780586000) (lf 1035940071327137868) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2089207) (lf 1022435875420307518) (lf 2089207) (lf 2089207))) (node (node (lf 810731505810817156) (lf 927843786880041018) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1531963) (lf 1135033558256893998) (lf 1531963) (lf 1531963)) (node (lf 137453652033738) (lf 1144040757645852756) (lf 137453652033738) (lf 137453652033738)) (node (lf 3195139) (lf 96766553473038) (lf 3195139) (lf 3195139))) (node (node (lf 103364831690900) (lf 139647037456468) (lf 103364831690900) (lf 103364831690900)) (node (lf 14161633475) (lf 9372080995515052818484) (lf 14161633475) (lf 14161633475)) (node (lf 57731273252903) (lf 1022421578413490188) (lf 57731273252903) (lf 57731273252903)) (node (lf 3408175) (lf 6936804522011184791584) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1335443) (lf 3457387) (lf 7969930293024530235454) (lf 1335443)) (node (lf 15637815465) (lf 102261024309292) (lf 15637815465) (lf 15637815465)) (node (lf 112713566560397) (lf 8412679170193105797178) (lf 112713566560397) (lf 112713566560397)) (node (lf 13577312605488510992464) (lf 1044959919126413348) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 918813498284261508) (lf 6442827781) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 103916265447573) (lf 981884780365135918) (lf 103916265447573) (lf 103916265447573)) (node (lf 14430134419) (lf 113257214541902) (lf 14430134419) (lf 14430134419)) (node (lf 17248985305) (lf 1044959922616074328) (lf 17248985305) (lf 17248985305))) (node (node (lf 3825410071) (lf 927853682484691020) (lf 3825410071) (lf 3825410071)) (node (lf 9224218816401005428890) (lf 837768493180338228) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 53332690034775) (lf 9371972927815693402198) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244301) (lf 855780696156258324) (lf 3244301) (lf 3244301))) (node (node (lf 104464343318678) (lf 1135026961925505114) (lf 104464343318678) (lf 104464343318678)) (node (lf 1630279) (lf 9298077847537477845046) (lf 1630279) (lf 1630279)) (node (lf 62129454227529) (lf 846754801915494414) (lf 62129454227529) (lf 62129454227529)) (node (lf 3326265) (lf 882802294994272292) (lf 3326265) (lf 3326265)))) (node (node (node (lf 1171591) (lf 3187075) (lf 1171591) (lf 1171591)) (node (lf 11068532865973856010252) (lf 981897974504865836) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 61029271347279) (lf 9371972912422530613306) (lf 61029271347279) (lf 61029271347279)) (node (lf 2007267) (lf 124807724531780) (lf 2007267) (lf 2007267))) (node (node (lf 5436088337) (lf 918833285130780679) (lf 5436088337) (lf 5436088337)) (node (lf 34638307581975) (lf 963882476215304238) (lf 34638307581975) (lf 34638307581975)) (node (lf 103367511432038939215151126) (lf 1135020364117311566) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1007707) (lf 792724803277864972) (lf 1007707) (lf 1007707))) (node (node (lf 14563942553) (lf 1026932871938015239) (lf 14563942553) (lf 14563942553)) (node (lf 16980091061) (lf 927840485727911988) (lf 16980091061) (lf 16980091061)) (node (lf 6510338081) (lf 9298194960918998990938) (lf 6510338081) (lf 6510338081)) (node (lf 3162391) (lf 7674566193072293806102) (lf 3162391) (lf 3162391))) (node (node (lf 12013887651) (lf 1135032459349426276) (lf 12013887651) (lf 12013887651)) (node (lf 8486466157489704943750) (lf 9298122883533751631926) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 811051) (lf 846758100450377748) (lf 811051) (lf 811051)) (node (lf 3293509) (lf 846777896827060280) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1253511) (lf 98964972404780) (lf 1253511) (lf 1253511)) (node (lf 3691421747) (lf 117654187327532) (lf 3691421747) (lf 3691421747)) (node (lf 8781587041621250719886) (lf 1135019264605585484) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 7852564565) (lf 1044959920468590648) (lf 7852564565) (lf 7852564565))) (node (node (lf 10134659219) (lf 918834388467810358) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925142) (lf 138546787287086) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1777753) (lf 119853210615892) (lf 1777753) (lf 1777753)) (node (lf 14093884496544902529118) (lf 936825694615896076) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 12550627467) (lf 1144027564110495822) (lf 12550627467) (lf 12550627467)) (node (lf 17114325175) (lf 981883682330198068) (lf 17114325175) (lf 17114325175)) (node (lf 1876069) (lf 1135032458745348196) (lf 1876069) (lf 1876069)) (node (lf 3326241) (lf 96767358779418) (lf 3326241) (lf 3326241))) (node (node (lf 30239724216359) (lf 139647037456496) (lf 30239724216359) (lf 30239724216359)) (node (lf 14027399365) (lf 9298194941127789690934) (lf 14027399365) (lf 14027399365)) (node (lf 9224444023323630321834) (lf 1022405086678351898) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3473751) (lf 104465416568894) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359079) (lf 140753059053672) (lf 77978150488493595035746308)) (node (lf 7046766631) (lf 1135006070465789996) (lf 7046766631) (lf 7046766631)) (node (lf 13893197963) (lf 927843785336537146) (lf 13893197963) (lf 13893197963)) (node (lf 8523735143) (lf 124805307940896) (lf 8523735143) (lf 8523735143))) (node (node (lf 10403029131) (lf 138547391594540) (lf 10403029131) (lf 10403029131)) (node (lf 33538661720085) (lf 1144040757645852716) (lf 33538661720085) (lf 33538661720085)) (node (lf 114912791199944) (lf 1026932872743518284) (lf 114912791199944) (lf 114912791199944)) (node (lf 17114783975) (lf 1022435875822960708) (lf 17114783975) (lf 17114783975))) (node (node (lf 10256777044238889312262) (lf 102261024309253) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 94905178124558541550665770) (lf 1144052852273938478) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1126020317460381850) (lf 981902372954128470) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3482023) (lf 7674728318260832927758) (lf 3482023) (lf 3482023))) (node (node (lf 10805797015) (lf 1135024762163740677) (lf 10805797015) (lf 10805797015)) (node (lf 97926090784102505085681668) (lf 8043618185729653817398) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 131407277777095) (lf 1022435872064864268) (lf 131407277777095) (lf 131407277777095)) (node (lf 3375413) (lf 1153024869437767712) (lf 3375413) (lf 3375413)))) (node (node (node (lf 106501) (lf 3408241) (lf 936856480941473860) (lf 106501)) (node (lf 3154485291) (lf 1144016568389681196) (lf 3154485291) (lf 3154485291)) (node (lf 130305886822541) (lf 8412697184591615311930) (lf 130305886822541) (lf 130305886822541)) (node (lf 974965) (lf 846767996055027750) (lf 974965) (lf 974965))) (node (node (lf 9961593089371192508422) (lf 126450682675205) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 103915996881045) (lf 1144014369366392878) (lf 103915996881045) (lf 103915996881045)) (node (lf 5973385285) (lf 963883576398102606) (lf 5973385285) (lf 5973385285)) (node (lf 17248887001) (lf 5903624713299868942348) (lf 17248887001) (lf 17248887001))) (node (node (lf 5972893717) (lf 112159246417996) (lf 5972893717) (lf 5972893717)) (node (lf 4094124077) (lf 9371783757939645825076) (lf 4094124077) (lf 4094124077)) (node (lf 69825498701911) (lf 1135024762163953750) (lf 69825498701911) (lf 69825498701911)) (node (lf 3162383) (lf 140749300727828) (lf 3162383) (lf 3162383))) (node (node (lf 1318945) (lf 126450683084805) (lf 1318945) (lf 1318945)) (node (lf 98531217785703672605851654) (lf 927841585239539766) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638257865) (lf 1022431474152505358) (lf 15638257865) (lf 15638257865)) (node (lf 3473723) (lf 7969840206738331500580) (lf 3473723) (lf 3473723)))) (node (node (node (lf 139271) (lf 3416479) (lf 139271) (lf 139271)) (node (lf 11142328850567594852390) (lf 113257214492716) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 52232104501263) (lf 7896134317226884448332) (lf 52232104501263) (lf 52232104501263)) (node (lf 2023635) (lf 114361021456464) (lf 2023635) (lf 2023635))) (node (node (lf 14026940559) (lf 98962489376773) (lf 14026940559) (lf 14026940559)) (node (lf 105015777091735) (lf 1135019264605519918) (lf 105015777091735) (lf 105015777091735)) (node (lf 119311441748119) (lf 1035941171509903438) (lf 119311441748119) (lf 119311441748119)) (node (lf 2056411) (lf 882802293383659532) (lf 2056411) (lf 2056411))) (node (node (lf 1270064574753816586) (lf 1135019265344110668) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 4228341807) (lf 9371873829932193398836) (lf 4228341807) (lf 4228341807)) (node (lf 6510288977) (lf 125351842578528) (lf 6510288977) (lf 6510288977)) (node (lf 3293463) (lf 855780696290476054) (lf 3293463) (lf 3293463))) (node (node (lf 55528894341157) (lf 126451354222597) (lf 55528894341157) (lf 55528894341157)) (node (lf 5973286983) (lf 981884781841825846) (lf 5973286983) (lf 5973286983)) (node (lf 1941731) (lf 1022431474555158548) (lf 1941731) (lf 1941731)) (node (lf 3227975) (lf 1044936280431722552) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1253509) (lf 102263507337260) (lf 1253509) (lf 1253509)) (node (lf 3959840787) (lf 1144031961552699436) (lf 3959840787) (lf 3959840787)) (node (lf 1712209) (lf 8412679180088710447180) (lf 1712209) (lf 1712209)) (node (lf 2007269) (lf 1022424880169648188) (lf 2007269) (lf 2007269))) (node (node (lf 10403111059) (lf 1026920779524898870) (lf 10403111059) (lf 10403111059)) (node (lf 1515577) (lf 1135024762163740718) (lf 1515577) (lf 1515577)) (node (lf 12691792317210438467608) (lf 1135026961187029076) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 115457101795695841518534718) (lf 6124994650483552600078) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 120409073868939) (lf 6443139077) (lf 120409073868939) (lf 120409073868939)) (node (lf 4228325409) (lf 1035926877187604532) (lf 4228325409) (lf 4228325409)) (node (lf 107598678076771388835266596) (lf 9372081023002843512934) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3309861) (lf 6936714450018637217824) (lf 3309861) (lf 3309861))) (node (node (lf 88858040197222780681601030) (lf 5637521452) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15638077641) (lf 9372080996614564446262) (lf 15638077641) (lf 15638077641)) (node (lf 7584194637) (lf 1022421579353014298) (lf 7584194637) (lf 7584194637)) (node (lf 3277145) (lf 936856486444400708) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1597573) (lf 3539303) (lf 8560145035292481929272) (lf 1597573)) (node (lf 11342766245) (lf 981884780365135916) (lf 11342766245) (lf 11342766245)) (node (lf 44535388921869) (lf 981886979388637242) (lf 44535388921869) (lf 44535388921869)) (node (lf 8523735087) (lf 124806382256164) (lf 8523735087) (lf 8523735087))) (node (node (lf 7453250302387237781643) (lf 100064484048942) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 93091568025196665124454420) (lf 918833285130780718) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 114912791167120) (lf 9298194953222417596492) (lf 114912791167120) (lf 114912791167120)) (node (lf 16577781943) (lf 1022435875957178438) (lf 16577781943) (lf 16577781943))) (node (node (lf 12282159251) (lf 1026922978548154426) (lf 12282159251) (lf 12282159251)) (node (lf 105016045559987) (lf 8412535051706494795828) (lf 105016045559987) (lf 105016045559987)) (node (lf 6107603021) (lf 1026938369496318038) (lf 6107603021) (lf 6107603021)) (node (lf 3178761) (lf 792718206744870932) (lf 3178761) (lf 3178761))) (node (node (lf 12819112087) (lf 119855827910746) (lf 12819112087) (lf 12819112087)) (node (lf 97926681115943860034904068) (lf 9371783759039157452854) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 9076870068535266394278) (lf 1022398488803180558) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3522869) (lf 7969930276531855818784) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1155205) (lf 3539313) (lf 140751984640088) (lf 1155205)) (node (lf 12550758539) (lf 981896874993221676) (lf 12550758539) (lf 12550758539)) (node (lf 1062963875027697804) (lf 9371927876426256826426) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 974947) (lf 1022431475763118118) (lf 974947) (lf 974947))) (node (node (lf 13892706443) (lf 138546786975749) (lf 13892706443) (lf 13892706443)) (node (lf 9002839869819446395028) (lf 963872580610506798) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5704818709) (lf 9371909873022863589454) (lf 5704818709) (lf 5704818709)) (node (lf 1153056760913527000) (lf 7674512144379207122956) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 10268893333) (lf 963882479503720524) (lf 10268893333) (lf 10268893333)) (node (lf 68723570860077) (lf 8043699249423435006004) (lf 68723570860077) (lf 68723570860077)) (node (lf 69825364451407) (lf 1035947767908532314) (lf 69825364451407) (lf 69825364451407)) (node (lf 3293455) (lf 7231970434992514236436) (lf 3293455) (lf 3293455))) (node (node (lf 1319065) (lf 138547391594592) (lf 1319065) (lf 1319065)) (node (lf 118211393151171) (lf 1026920777310175286) (lf 118211393151171) (lf 118211393151171)) (node (lf 1049465172316979368) (lf 140752723230734) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3375425) (lf 936845490657034278) (lf 3375425) (lf 3375425)))) (node (node (node (lf 204817) (lf 3359103) (lf 204817) (lf 204817)) (node (lf 91277957943849737030778894) (lf 119852807913516) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 114912858300559) (lf 9298086866831360507980) (lf 114912858300559) (lf 114912858300559)) (node (lf 1859795) (lf 17181311075) (lf 1859795) (lf 1859795))) (node (node (lf 11879587985) (lf 1035926877187244037) (lf 11879587985) (lf 11879587985)) (node (lf 105015642841255) (lf 113256140750894) (lf 105015642841255) (lf 105015642841255)) (node (lf 118211661586583) (lf 1144027563506401358) (lf 118211661586583) (lf 118211661586583)) (node (lf 141304224719037) (lf 1044931879969292300) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1269899) (lf 981897977524863054) (lf 1269899) (lf 1269899)) (node (lf 8523341871) (lf 98963563380788) (lf 8523341871) (lf 8523341871)) (node (lf 827491) (lf 1135033558256894048) (lf 827491) (lf 827491)) (node (lf 3244315) (lf 140749300744214) (lf 3244315) (lf 3244315))) (node (node (lf 125906229436579) (lf 1135033558861054054) (lf 125906229436579) (lf 125906229436579)) (node (lf 7047028805) (lf 1035927976699232310) (lf 7047028805) (lf 7047028805)) (node (lf 1958115) (lf 1022407285433204758) (lf 1958115) (lf 1958115)) (node (lf 3195211) (lf 936852088397889596) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1384593) (lf 113258757996588) (lf 1384593) (lf 1384593)) (node (lf 12148170899) (lf 119854284357676) (lf 12148170899) (lf 12148170899)) (node (lf 44535523155985) (lf 9371909871923351961676) (lf 44535523155985) (lf 44535523155985)) (node (lf 16443547829) (lf 972880880249536572) (lf 16443547829) (lf 16443547829))) (node (node (lf 14161240211) (lf 100064618741814) (lf 14161240211) (lf 14161240211)) (node (lf 3825639449) (lf 1135026961187029038) (lf 3825639449) (lf 3825639449)) (node (lf 119311374549144) (lf 7516979284) (lf 119311374549144) (lf 119311374549144)) (node (lf 9445881521099734106302) (lf 792723703900438542) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 10403094669) (lf 125353386082388) (lf 10403094669) (lf 10403094669)) (node (lf 175926021652512) (lf 8486529193584326639668) (lf 175926021652512) (lf 175926021652512)) (node (lf 128108474179749) (lf 1022399588180606988) (lf 128108474179749) (lf 128108474179749)) (node (lf 3309863) (lf 846773497706807328) (lf 3309863) (lf 3309863))) (node (node (lf 100616656707747) (lf 7516569644) (lf 100616656707747) (lf 100616656707747)) (node (lf 5302231115) (lf 8043699252721969889338) (lf 5302231115) (lf 5302231115)) (node (lf 7315693613) (lf 1044959918455324698) (lf 7315693613) (lf 7315693613)) (node (lf 3490139) (lf 936857585956028486) (lf 3490139) (lf 3490139)))))) (node (node (node (node (node (lf 90119) (lf 3318163) (lf 114361021218896) (lf 90119)) (node (lf 1035920284480454790) (lf 927840484519739436) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 99739700883462732043010058) (lf 9298077849736501100602) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15906676941) (lf 846764697520144416) (lf 15906676941) (lf 15906676941))) (node (node (lf 7379454317793767374980) (lf 6442811397) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 12550824083) (lf 7516979244) (lf 12550824083) (lf 12550824083)) (node (lf 62127843418129) (lf 9298140910026889052236) (lf 62127843418129) (lf 62127843418129)) (node (lf 7986798679) (lf 140750105632828) (lf 7986798679) (lf 7986798679))) (node (node (lf 10182981059645284720644) (lf 1144014369970962486) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 12416622761) (lf 1135032458745249838) (lf 12416622761) (lf 12416622761)) (node (lf 52232909840411) (lf 1144039658134208596) (lf 52232909840411) (lf 52232909840411)) (node (lf 17249059068) (lf 882802293517877262) (lf 17249059068) (lf 17249059068))) (node (node (lf 12684894349) (lf 138547391594580) (lf 12684894349) (lf 12684894349)) (node (lf 14161584323) (lf 9371981916323250487348) (lf 14161584323) (lf 14161584323)) (node (lf 9003056068993060733092) (lf 124806382059532) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3457325) (lf 96767761432608) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1204363) (lf 3342697) (lf 1153035866433257532) (lf 1204363)) (node (lf 12416524453) (lf 927843783054671916) (lf 12416524453) (lf 12416524453)) (node (lf 5436448781) (lf 1144016568389894202) (lf 5436448781) (lf 5436448781)) (node (lf 139654017630414) (lf 1022431475628900388) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 9887797121270128132100) (lf 8926167086) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 103915996995733) (lf 837769590141796398) (lf 103915996995733) (lf 103915996995733)) (node (lf 6107619411) (lf 981897974504915022) (lf 6107619411) (lf 6107619411)) (node (lf 16577798361) (lf 124808529166416) (lf 16577798361) (lf 16577798361))) (node (node (lf 1253401) (lf 1135009369739460666) (lf 1253401) (lf 1253401)) (node (lf 9224227824150620029098) (lf 837768492375031860) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8389402701) (lf 8486529212276024311894) (lf 8389402701) (lf 8389402701)) (node (lf 3326217) (lf 792723704303091732) (lf 3326217) (lf 3326217))) (node (node (lf 12819030159) (lf 119855693824090) (lf 12819030159) (lf 12819030159)) (node (lf 1026930679425286276) (lf 918834385984782390) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 62129454243941) (lf 1022408384407977998) (lf 62129454243941) (lf 62129454243941)) (node (lf 3211577) (lf 828759099465728036) (lf 3211577) (lf 3211577)))) (node (node (node (lf 188423) (lf 3539315) (lf 188423) (lf 188423)) (node (lf 11068532857727317475340) (lf 1135019264605519916) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 44535523139599) (lf 1144016568389992506) (lf 44535523139599) (lf 44535523139599)) (node (lf 111830139851395718072385586) (lf 124807187660860) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5435957263) (lf 837768495663366196) (lf 5435957263) (lf 5435957263)) (node (lf 34638441930775) (lf 1144016568389681198) (lf 34638441930775) (lf 34638441930775)) (node (lf 48934106488855) (lf 9371927887421373104206) (lf 48934106488855) (lf 48934106488855)) (node (lf 1153055660596461752) (lf 7231844329804901122060) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 12416393365) (lf 112156629106695) (lf 12416393365) (lf 12416393365)) (node (lf 12685107381) (lf 9298077846437966217268) (lf 12685107381) (lf 12685107381)) (node (lf 12913288357932668993614) (lf 9298185953719744233562) (lf 12913288357932668993614) (lf 12913288357932668993614)) (node (lf 3277077) (lf 792721505414021142) (lf 3277077) (lf 3277077))) (node (node (lf 12013838499) (lf 139647037456480) (lf 12013838499) (lf 12013838499)) (node (lf 8486430125394151096454) (lf 8412679167994082541622) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 909411) (lf 1022408384810631188) (lf 909411) (lf 909411)) (node (lf 3178821) (lf 8560136018197622521894) (lf 3178821) (lf 3178821)))) (node (node (node (lf 598057) (lf 3539327) (lf 598057) (lf 598057)) (node (lf 11879645328) (lf 138546787287084) (lf 11879645328) (lf 11879645328)) (node (lf 131405532684431) (lf 1026932871938080844) (lf 131405532684431) (lf 131405532684431)) (node (lf 8389566565) (lf 1022420481854636088) (lf 8389566565) (lf 8389566565))) (node (node (lf 1543675923) (lf 1144013270459334708) (lf 1543675923) (lf 1543675923)) (node (lf 135801968320663) (lf 6443139118) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076770979996205891734) (lf 117655261069396) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1153060609606910140) (lf 7231979437793722482700) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 14698373275) (lf 113258758275150) (lf 14698373275) (lf 14698373275)) (node (lf 12819325111) (lf 9371909858729212428340) (lf 12819325111) (lf 12819325111)) (node (lf 1892579) (lf 1035953266137808996) (lf 1892579) (lf 1892579)) (node (lf 3244321) (lf 846773497304154138) (lf 3244321) (lf 3244321))) (node (node (lf 1026919682161262724) (lf 138547391594608) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 14027399367) (lf 1026920778115612726) (lf 14027399367) (lf 14027399367)) (node (lf 1859755) (lf 1022431474689376278) (lf 1859755) (lf 1859755)) (node (lf 3260753) (lf 882809992380973118) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 548875) (lf 3391845) (lf 140751985311832) (lf 548875)) (node (lf 1384489) (lf 1026919677798285356) (lf 1384489) (lf 1384489)) (node (lf 13758980235) (lf 8043708259921224646714) (lf 13758980235) (lf 13758980235)) (node (lf 8523751535) (lf 1022425977802244128) (lf 8523751535) (lf 8523751535))) (node (node (lf 1812062219) (lf 126450682658821) (lf 1812062219) (lf 1812062219)) (node (lf 33538930286629) (lf 1144039658134208556) (lf 33538930286629) (lf 33538930286629)) (node (lf 101553901283135817486237712) (lf 112157703012428) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2023655) (lf 1044959920871243838) (lf 2023655) (lf 2023655))) (node (node (lf 1237015) (lf 102263507550266) (lf 1237015) (lf 1237015)) (node (lf 34638710399003) (lf 1144040757645852718) (lf 34638710399003) (lf 34638710399003)) (node (lf 137453652033690) (lf 138546787516500) (lf 137453652033690) (lf 137453652033690)) (node (lf 3260675) (lf 1044931880103510030) (lf 3260675) (lf 3260675))) (node (node (lf 103364831690892) (lf 117656804655190) (lf 103364831690892) (lf 103364831690892)) (node (lf 8338874188302428700867) (lf 7527109351664846848054) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 108203214782563847118798918) (lf 1022424876948422668) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3440943) (lf 7231952427191074488352) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1597587) (lf 3506539) (lf 936853182406590526) (lf 1597587)) (node (lf 15637881001) (lf 1026922976333217836) (lf 15637881001) (lf 15637881001)) (node (lf 130306155323589) (lf 9298122885732774887482) (lf 130306155323589) (lf 130306155323589)) (node (lf 1657386792662171728) (lf 140752723410980) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1171471) (lf 8926265390) (lf 1171471) (lf 1171471)) (node (lf 101716973625493) (lf 100062001020974) (lf 101716973625493) (lf 101716973625493)) (node (lf 14698569923) (lf 1135020364117213262) (lf 14698569923) (lf 14698569923)) (node (lf 17248985273) (lf 140752723837016) (lf 17248985273) (lf 17248985273))) (node (node (lf 5972893719) (lf 112155823800325) (lf 5972893719) (lf 5972893719)) (node (lf 9224227823600260169882) (lf 8412553066105004310580) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332690034767) (lf 1035945569556414550) (lf 53332690034767) (lf 53332690034767)) (node (lf 3260685) (lf 891809493175287828) (lf 3260685) (lf 3260685))) (node (node (lf 104464343318670) (lf 1144034161180262490) (lf 104464343318670) (lf 104464343318670)) (node (lf 47834058006599) (lf 9371864823832450269238) (lf 47834058006599) (lf 47834058006599)) (node (lf 62129454227497) (lf 1022420479036063758) (lf 62129454227497) (lf 62129454227497)) (node (lf 3359035) (lf 936845490522816548) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1237127) (lf 3219847) (lf 1237127) (lf 1237127)) (node (lf 34637770743823) (lf 113256140750892) (lf 34637770743823) (lf 34637770743823)) (node (lf 52232238784527) (lf 1135009369001164858) (lf 52232238784527) (lf 52232238784527)) (node (lf 2007251) (lf 124807858749510) (lf 2007251) (lf 2007251))) (node (node (lf 9731956877) (lf 927840488345157684) (lf 9731956877) (lf 9731956877)) (node (lf 93696104730989123407855654) (lf 981896874993221678) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103367511405016791359471638) (lf 1144027563506270286) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1007675) (lf 828759097855115276) (lf 1007675) (lf 1007675))) (node (node (lf 14564139161) (lf 112159112429644) (lf 14564139161) (lf 14564139161)) (node (lf 138551150198964) (lf 8486430114392524308532) (lf 138551150198964) (lf 138551150198964)) (node (lf 53332690018385) (lf 1135026961187209306) (lf 53332690018385) (lf 53332690018385)) (node (lf 3211543) (lf 7305658333195195957270) (lf 3211543) (lf 3211543))) (node (node (lf 8338730055520019054755) (lf 1135032458745249799) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1646665) (lf 981884780768084022) (lf 1646665) (lf 1646665)) (node (lf 614443) (lf 1022420479438716948) (lf 614443) (lf 614443)) (node (lf 3342661) (lf 855785096081817656) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1384583) (lf 98965106622508) (lf 1384583) (lf 1384583)) (node (lf 3959857203) (lf 1026938369496236076) (lf 3959857203) (lf 3959857203)) (node (lf 1071971074416656526) (lf 1144026463994544204) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 7852564533) (lf 855787289937690684) (lf 7852564533) (lf 7852564533))) (node (node (lf 10403094675) (lf 927841587856785462) (lf 10403094675) (lf 10403094675)) (node (lf 9076626847213796245654) (lf 139646433132590) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332287348821) (lf 1026940568519524436) (lf 53332287348821) (lf 53332287348821)) (node (lf 14093884496544902529086) (lf 1153035863212032012) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 14698111115) (lf 117656670355540) (lf 14698111115) (lf 14698111115)) (node (lf 139650796044470) (lf 9298140896832749518900) (lf 139650796044470) (lf 139650796044470)) (node (lf 57731139018789) (lf 1144039658134306916) (lf 57731139018789) (lf 57731139018789)) (node (lf 3178789) (lf 140749300776986) (lf 3178789) (lf 3178789))) (node (node (lf 30239724199971) (lf 1144052852743716988) (lf 30239724199971) (lf 30239724199971)) (node (lf 14564270277) (lf 9371981917422762115126) (lf 14564270277) (lf 14564270277)) (node (lf 1941613) (lf 1022407285701640218) (lf 1941613) (lf 1941613)) (node (lf 3178841) (lf 1044939578966605886) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 1138821) (lf 3408231) (lf 7674692312553558081592) (lf 1138821)) (node (lf 3825541157) (lf 1144013269854748716) (lf 3825541157) (lf 3825541157)) (node (lf 14698504387) (lf 9298086856935755857978) (lf 14698504387) (lf 14698504387)) (node (lf 7449927759) (lf 1044959918857977888) (lf 7449927759) (lf 7449927759))) (node (node (lf 13624254603) (lf 138547525812268) (lf 13624254603) (lf 13624254603)) (node (lf 64324987297813) (lf 138546787516460) (lf 64324987297813) (lf 64324987297813)) (node (lf 941365585509941392) (lf 9298185946023162839116) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 17114783959) (lf 1044959921273897028) (lf 17114783959) (lf 17114783959))) (node (node (lf 12282175639) (lf 102261024309255) (lf 12282175639) (lf 12282175639)) (node (lf 94905178124558541550665754) (lf 7527091336166825705524) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6510305365) (lf 8412697199984778100822) (lf 6510305365) (lf 6510305365)) (node (lf 3514795) (lf 882783598598979598) (lf 3514795) (lf 3514795))) (node (node (lf 10805797007) (lf 1135024762163740679) (lf 10805797007) (lf 10805797007)) (node (lf 97926681079912863791333380) (lf 837769592691966006) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 135805324288167) (lf 124803965763596) (lf 135805324288167) (lf 135805324288167)) (node (lf 3391797) (lf 7674728328156437577760) (lf 3391797) (lf 3391797)))) (node (node (node (lf 172037) (lf 3441009) (lf 1153035866970128452) (lf 172037)) (node (lf 3959791659) (lf 927853678659469356) (lf 3959791659) (lf 3959791659)) (node (lf 1062963875027697860) (lf 8486484160886587736122) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 958563) (lf 1022420480646676518) (lf 958563) (lf 958563))) (node (node (lf 9961593105863934074886) (lf 126452763508782) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 6936804533563976614036) (lf 918836583665713198) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 7852466261) (lf 8486466157483194499150) (lf 7852466261) (lf 7852466261)) (node (lf 17248886969) (lf 6051198665889813790732) (lf 17248886969) (lf 17248886969))) (node (node (lf 3825475609) (lf 963882476215304197) (lf 3825475609) (lf 3825475609)) (node (lf 8389107771) (lf 7600977391653600460852) (lf 8389107771) (lf 8389107771)) (node (lf 69825498701903) (lf 1144031961552912470) (lf 69825498701903) (lf 69825498701903)) (node (lf 3211535) (lf 7231952420594004721684) (lf 3211535) (lf 3211535))) (node (node (lf 6509830169) (lf 126452897726560) (lf 6509830169) (lf 6509830169)) (node (lf 98531217821732469624815622) (lf 9298086854736732602422) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638257833) (lf 1022435872199081998) (lf 15638257833) (lf 15638257833)) (node (lf 3506491) (lf 7674728330355460833316) (lf 3506491) (lf 3506491)))) (node (node (node (lf 204807) (lf 3441021) (lf 204807) (lf 204807)) (node (lf 11142328842320922066958) (lf 1135020364117164076) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 100949364644900102929465414) (lf 8043708269816829296716) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2023603) (lf 124809066709080) (lf 2023603) (lf 2023603))) (node (node (lf 10805715085) (lf 98964972765236) (lf 10805715085) (lf 10805715085)) (node (lf 135802505339063) (lf 1144026463994478638) (lf 135802505339063) (lf 135802505339063)) (node (lf 135804250415303) (lf 9298194954321929224270) (lf 135804250415303) (lf 135804250415303)) (node (lf 2056379) (lf 891809492638416908) (lf 2056379) (lf 2056379))) (node (node (lf 1270064576834265106) (lf 1144026464464650316) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 8523341883) (lf 981883680853753908) (lf 8523341883) (lf 8523341883)) (node (lf 6510288929) (lf 1135032458745249888) (lf 6510288929) (lf 6510288929)) (node (lf 3326231) (lf 882802294054748182) (lf 3326231) (lf 3326231))) (node (node (lf 88253503491431971867082756) (lf 126452763590758) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7047028807) (lf 9298140897932261146678) (lf 7047028807) (lf 7047028807)) (node (lf 2056429) (lf 1022435872601735188) (lf 2056429) (lf 2056429)) (node (lf 3260743) (lf 140749837828152) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1384581) (lf 112159112134700) (lf 1384581) (lf 1384581)) (node (lf 12282405043) (lf 119853210615852) (lf 12282405043) (lf 12282405043)) (node (lf 44535523156041) (lf 8486466156383682871372) (lf 44535523156041) (lf 44535523156041)) (node (lf 2007221) (lf 891816086956720188) (lf 2007221) (lf 2007221))) (node (node (lf 12013723795) (lf 1035927976698888197) (lf 12013723795) (lf 12013723795)) (node (lf 3825655861) (lf 1144031961552699438) (lf 3825655861) (lf 3825655861)) (node (lf 12691792317210304249880) (lf 1144034160575987796) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 141304358953151) (lf 792716007318929422) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 10805797013) (lf 9060483156) (lf 10805797013) (lf 10805797013)) (node (lf 4094107681) (lf 98963563479092) (lf 4094107681) (lf 4094107681)) (node (lf 130307766132933) (lf 138001326563388) (lf 130307766132933) (lf 130307766132933)) (node (lf 3162407) (lf 792724804620042272) (lf 3162407) (lf 3162407))) (node (node (lf 88859811084653856798556166) (lf 119852807602220) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15638143177) (lf 7600977394952135344186) (lf 15638143177) (lf 15638143177)) (node (lf 7584194605) (lf 1022425977399590938) (lf 7584194605) (lf 7584194605)) (node (lf 3293529) (lf 107763951452228) (lf 3293529) (lf 3293529))))) (node (node (node (node (lf 1138823) (lf 3178857) (lf 7969876246530466807864) (lf 1138823)) (node (lf 11879653543) (lf 100062001020972) (lf 11879653543) (lf 11879653543)) (node (lf 42336231399437) (lf 102261024522298) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449731119) (lf 1022418281489170468) (lf 7449731119) (lf 7449731119))) (node (node (lf 1155085) (lf 100064618266670) (lf 1155085) (lf 1155085)) (node (lf 103916265447603) (lf 1026919677798285358) (lf 103916265447603) (lf 103916265447603)) (node (lf 114912656949392) (lf 9371981929517390020684) (lf 114912656949392) (lf 114912656949392)) (node (lf 16577650871) (lf 124807858077766) (lf 16577650871) (lf 16577650871))) (node (node (lf 14429642899) (lf 1026922976333217799) (lf 14429642899) (lf 14429642899)) (node (lf 105016045559979) (lf 8486322028001467220020) (lf 105016045559979) (lf 105016045559979)) (node (lf 8389353557) (lf 1035945568885276758) (lf 8389353557) (lf 8389353557)) (node (lf 3211529) (lf 6051252713483388846100) (lf 3211529) (lf 3211529))) (node (node (lf 12819112079) (lf 1026940570734198874) (lf 12819112079) (lf 12819112079)) (node (lf 125907840311491) (lf 7600977392753112088630) (lf 125907840311491) (lf 125907840311491)) (node (lf 8781695141208057757862) (lf 1022399588314824718) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3359031) (lf 936836689732173856) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1220741) (lf 3359091) (lf 1220741) (lf 1220741)) (node (lf 102266058326154) (lf 112156629106732) (lf 102266058326154) (lf 102266058326154)) (node (lf 1062962225558880396) (lf 1026922976333529146) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 974931) (lf 1044959919260631078) (lf 974931) (lf 974931))) (node (node (lf 927820697673220230) (lf 138547391594542) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 9002857884217955877012) (lf 981886979388424238) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 7852433429) (lf 981897974907617358) (lf 7852433429) (lf 7852433429)) (node (lf 1153056760913526968) (lf 792716007184711692) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 10805780631) (lf 981896874993221637) (lf 10805780631) (lf 10805780631)) (node (lf 4094074925) (lf 918833286473154612) (lf 4094074925) (lf 4094074925)) (node (lf 69825364418639) (lf 119854284406874) (lf 69825364418639) (lf 69825364418639)) (node (lf 3326223) (lf 7969840197942238478356) (lf 3326223) (lf 3326223))) (node (node (lf 1319057) (lf 138546787385351) (lf 1319057) (lf 1319057)) (node (lf 127007486173379) (lf 1035927976699134006) (lf 127007486173379) (lf 127007486173379)) (node (lf 909421) (lf 1022399588717477908) (lf 909421) (lf 909421)) (node (lf 3408193) (lf 96768164085798) (lf 3408193) (lf 3408193)))) (node (node (node (lf 335889) (lf 3383707) (lf 335889) (lf 335889)) (node (lf 11879645328) (lf 6443139116) (lf 11879645328) (lf 11879645328)) (node (lf 131405666967751) (lf 9371873843126332932172) (lf 131405666967751) (lf 131405666967751)) (node (lf 1859763) (lf 17181728944) (lf 1859763) (lf 1859763))) (node (node (lf 14027071633) (lf 1035926879402246196) (lf 14027071633) (lf 14027071633)) (node (lf 105015642841239) (lf 1035941170838618158) (lf 105015642841239) (lf 105015642841239)) (node (lf 135804116066455) (lf 9372081009808703979598) (lf 135804116066455) (lf 135804116066455)) (node (lf 141304224653501) (lf 140749300662284) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1532059) (lf 113258623926350) (lf 1532059) (lf 1532059)) (node (lf 34638576148527) (lf 1135006070466052148) (lf 34638576148527) (lf 34638576148527)) (node (lf 843875) (lf 1144040757645852768) (lf 843875) (lf 843875)) (node (lf 3277083) (lf 7674692293861860409366) (lf 3277083) (lf 3277083))) (node (node (lf 125906229469349) (lf 1135033558256893959) (lf 125906229469349) (lf 125906229469349)) (node (lf 5973352521) (lf 100063075106870) (lf 5973352521) (lf 5973352521)) (node (lf 2056431) (lf 124806382141462) (lf 2056431) (lf 2056431)) (node (lf 3457359) (lf 972880885416919100) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1646737) (lf 8926167084) (lf 1646737) (lf 1646737)) (node (lf 12550856883) (lf 1135026961187029036) (lf 12550856883) (lf 12550856883)) (node (lf 62127843434569) (lf 981896875395989580) (lf 62127843434569) (lf 62127843434569)) (node (lf 2023543) (lf 1022435875286089788) (lf 2023543) (lf 2023543))) (node (node (lf 7748434236364146507923) (lf 1135007169977434117) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11511025036863824265240) (lf 1144034160575987758) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1794139) (lf 138546787385428) (lf 1794139) (lf 1794139)) (node (lf 1153061709118619838) (lf 7305658328797149446158) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 12684845205) (lf 126450682986501) (lf 12684845205) (lf 12684845205)) (node (lf 1597507) (lf 1026919678603984948) (lf 1597507) (lf 1597507)) (node (lf 130307497435301) (lf 1022401787203895308) (lf 130307497435301) (lf 130307497435301)) (node (lf 3326247) (lf 882802294725836832) (lf 3326247) (lf 3326247))) (node (node (lf 127004935774371) (lf 138546786975788) (lf 127004935774371) (lf 127004935774371)) (node (lf 6107537483) (lf 918836585008037946) (lf 6107537483) (lf 6107537483)) (node (lf 8389501005) (lf 1022407286104293408) (lf 8389501005) (lf 8389501005)) (node (lf 3342685) (lf 108863463080006) (lf 3342685) (lf 3342685)))))) (node (node (node (node (node (lf 548871) (lf 3342687) (lf 1044949474571255888) (lf 548871)) (node (lf 8486322021408760414342) (lf 98961684070444) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 13893214411) (lf 9371864826031473524794) (lf 13893214411) (lf 13893214411)) (node (lf 16980484301) (lf 1022420480244023328) (lf 16980484301) (lf 16980484301))) (node (node (lf 1006739467) (lf 8926265388) (lf 1006739467) (lf 1006739467)) (node (lf 6863008549520194945170) (lf 138546787385388) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 62128917192777) (lf 9371927886321861476428) (lf 62128917192777) (lf 62128917192777)) (node (lf 7986798647) (lf 140752723607612) (lf 7986798647) (lf 7986798647))) (node (node (lf 12147925139) (lf 918836587491065914) (lf 12147925139) (lf 12147925139)) (node (lf 12416622745) (lf 1144039658134208558) (lf 12416622745) (lf 12416622745)) (node (lf 104576584825607806998102042) (lf 126451354222676) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3162371) (lf 891809492772634638) (lf 3162371) (lf 3162371))) (node (node (lf 12684796045) (lf 138546787287047) (lf 12684796045) (lf 12684796045)) (node (lf 13624729795) (lf 1135006070466281524) (lf 13624729795) (lf 13624729795)) (node (lf 9003074083391570215076) (lf 1022418279878557708) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3522861) (lf 1044931881311469600) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1335435) (lf 3359083) (lf 972880879913992252) (lf 1335435)) (node (lf 15637749925) (lf 102260219002924) (lf 15637749925) (lf 15637749925)) (node (lf 5167947789) (lf 8043744288718243676218) (lf 5167947789) (lf 5167947789)) (node (lf 13577312605488510992464) (lf 1022435873675477028) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 13758472331) (lf 9060384814) (lf 13758472331) (lf 13758472331)) (node (lf 99517816152213) (lf 918834384642424878) (lf 99517816152213) (lf 99517816152213)) (node (lf 14698602707) (lf 113256140800078) (lf 14698602707) (lf 14698602707)) (node (lf 16577667257) (lf 1044959922079203408) (lf 16577667257) (lf 16577667257))) (node (node (lf 1677910037) (lf 1144016568860000314) (lf 1677910037) (lf 1677910037)) (node (lf 9224227824150620029082) (lf 7896044232040197341236) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8389304397) (lf 1026938370301657174) (lf 8389304397) (lf 8389304397)) (node (lf 3178765) (lf 828759098391986196) (lf 3178765) (lf 3178765))) (node (node (lf 855771900466610318) (lf 1135026961187028997) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 1026932878448541828) (lf 8412634131997808754742) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 62129454243913) (lf 124806382075918) (lf 62129454243913) (lf 62129454243913)) (node (lf 3277113) (lf 846773497975242788) (lf 3277113) (lf 3277113)))) (node (node (node (lf 319495) (lf 3252619) (lf 319495) (lf 319495)) (node (lf 11068532865973856059404) (lf 1144026463994478636) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 52232238784583) (lf 1026922977138868282) (lf 52232238784583) (lf 52232238784583)) (node (lf 2023669) (lf 104465416609854) (lf 2023669) (lf 2023669))) (node (node (lf 2214731789) (lf 837768495797583924) (lf 2214731789) (lf 2214731789)) (node (lf 31339772698647) (lf 927853678659469358) (lf 31339772698647) (lf 31339772698647)) (node (lf 52232641372183) (lf 1026933971449806926) (lf 52232641372183) (lf 52232641372183)) (node (lf 1024123) (lf 792723703766220812) (lf 1024123) (lf 1024123))) (node (node (lf 14563877013) (lf 112159246516300) (lf 14563877013) (lf 14563877013)) (node (lf 139100906021045) (lf 9371864822732938641460) (lf 139100906021045) (lf 139100906021045)) (node (lf 6510338137) (lf 9371972930014716657754) (lf 6510338137) (lf 6510338137)) (node (lf 3293461) (lf 6789122477532624715798) (lf 3293461) (lf 3293461))) (node (node (lf 11476983971) (lf 1035953265466703877) (lf 11476983971) (lf 11476983971)) (node (lf 8486466154191170060422) (lf 8486466144289054965814) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 909387) (lf 124806382125076) (lf 909387) (lf 909387)) (node (lf 3195205) (lf 972868785286086694) (lf 3195205) (lf 3195205)))) (node (node (node (lf 79791760605869320014184452) (lf 126452897726469) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11879645328) (lf 139646433132588) (lf 11879645328) (lf 11879645328)) (node (lf 1071971074416656582) (lf 1035940071327039564) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 8389566549) (lf 1022421581366280248) (lf 8389566549) (lf 8389566549))) (node (node (lf 1812111379) (lf 837769595174993974) (lf 1812111379) (lf 1812111379)) (node (lf 7010591510958326464662) (lf 125351037141038) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1108004270018969750) (lf 1135024762163740756) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 1139548161054703804) (lf 882782499087351820) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 12550627475) (lf 1135020364721520718) (lf 12550627475) (lf 12550627475)) (node (lf 140200551866551) (lf 981883681256456244) (lf 140200551866551) (lf 140200551866551)) (node (lf 1859779) (lf 9298194966416557129828) (lf 1859779) (lf 1859779)) (node (lf 3277089) (lf 855780696558911514) (lf 3277089) (lf 3277089))) (node (node (lf 1026919682362613892) (lf 138547525812336) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 14564270279) (lf 9298185933928534933558) (lf 14564270279) (lf 14564270279)) (node (lf 2056395) (lf 1022435872735952918) (lf 2056395) (lf 2056395)) (node (lf 3342673) (lf 891817191635730494) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 548883) (lf 3424613) (lf 127555160834142) (lf 548883)) (node (lf 2751782949) (lf 1035926877187244076) (lf 2751782949) (lf 2751782949)) (node (lf 13893198019) (lf 927843784262795322) (lf 13893198019) (lf 13893198019)) (node (lf 7584211023) (lf 1022431475360464928) (lf 7584211023) (lf 7584211023))) (node (node (lf 5033287691) (lf 126452897726508) (lf 5033287691) (lf 5033287691)) (node (lf 33538930286613) (lf 126451354222636) (lf 33538930286613) (lf 33538930286613)) (node (lf 114912858317001) (lf 1135019264605683788) (lf 114912858317001) (lf 114912858317001)) (node (lf 2023639) (lf 1022425980218163268) (lf 2023639) (lf 2023639))) (node (node (lf 10256632912558071889926) (lf 102263641767994) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 34638576050203) (lf 138546787516462) (lf 34638576050203) (lf 34638576050203)) (node (lf 137453651968154) (lf 139646433362004) (lf 137453651968154) (lf 137453651968154)) (node (lf 3293443) (lf 140749300678670) (lf 3293443) (lf 3293443))) (node (node (lf 103364428988556) (lf 1035945571099918422) (lf 103364428988556) (lf 103364428988556)) (node (lf 1613893) (lf 7600896327959819272246) (lf 1613893) (lf 1613893)) (node (lf 108203214782563847118798886) (lf 1022425976460066828) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3457327) (lf 7969840204539308245024) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1597603) (lf 3285391) (lf 7674737355146901635140) (lf 1597603)) (node (lf 8560118009301034123428) (lf 102262098051116) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 114912724033677) (lf 9371909862027747311674) (lf 114912724033677) (lf 114912724033677)) (node (lf 1657386792662138960) (lf 124806382272550) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 43433863553039) (lf 6442827783) (lf 43433863553039) (lf 43433863553039)) (node (lf 134702591025317) (lf 1026920777309929518) (lf 134702591025317) (lf 134702591025317)) (node (lf 14698569875) (lf 1144027563506171982) (lf 14698569875) (lf 14698569875)) (node (lf 16443580633) (lf 140753059471464) (lf 16443580633) (lf 16443580633))) (node (node (lf 2214797333) (lf 112159112200268) (lf 2214797333) (lf 2214797333)) (node (lf 1548349) (lf 837768494254080052) (lf 1548349) (lf 1548349)) (node (lf 69825498701915) (lf 9298194958719975735382) (lf 69825498701915) (lf 69825498701915)) (node (lf 3293453) (lf 936845489449074708) (lf 3293453) (lf 3293453))) (node (node (lf 104464343285902) (lf 125353251864672) (lf 104464343285902) (lf 104464343285902)) (node (lf 56630687948871) (lf 7896134305132256542774) (lf 56630687948871) (lf 56630687948871)) (node (lf 13282128667113555558440) (lf 1022421578547707918) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3391803) (lf 1044931881579905060) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1368199) (lf 3375485) (lf 1368199) (lf 1368199)) (node (lf 34637770711055) (lf 1026933971449659436) (lf 34637770711055) (lf 34637770711055)) (node (lf 43435743043599) (lf 1144016568390123578) (lf 43435743043599) (lf 43435743043599)) (node (lf 2007219) (lf 114361021259856) (lf 2007219) (lf 2007219))) (node (node (lf 10805715087) (lf 98964972666932) (lf 10805715087) (lf 10805715087)) (node (lf 105015777091763) (lf 112156629106734) (lf 105015777091763) (lf 105015777091763)) (node (lf 103367511432038939215052822) (lf 9298185947122674466894) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2072827) (lf 846773496364630028) (lf 2072827) (lf 2072827))) (node (node (lf 1269787) (lf 112159246647372) (lf 1269787) (lf 1269787)) (node (lf 1564735) (lf 927840486801653812) (lf 1564735) (lf 1564735)) (node (lf 53332690018337) (lf 1144034160576168026) (lf 53332690018337) (lf 53332690018337)) (node (lf 3227927) (lf 828759098526203926) (lf 3227927) (lf 3227927))) (node (node (lf 1351717) (lf 1144039658604183652) (lf 1351717) (lf 1351717)) (node (lf 4899528773) (lf 8412697182392592056374) (lf 4899528773) (lf 4899528773)) (node (lf 109412288176133264657432618) (lf 1022421578950361108) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3162439) (lf 936849889374634040) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1646727) (lf 100064484048940) (lf 1646727) (lf 1646727)) (node (lf 3959873587) (lf 1035945568885194796) (lf 3959873587) (lf 3959873587)) (node (lf 1071971074416623758) (lf 8043744298613848326220) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 7852433461) (lf 1022421581634715708) (lf 7852433461) (lf 7852433461))) (node (node (lf 12013707411) (lf 100064484294710) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651826838) (lf 1035945568885194798) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 103971162662587912732344344) (lf 1035947767908483156) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 14093884496544902398014) (lf 792714907807285262) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 14698373275) (lf 119855693643860) (lf 14698373275) (lf 14698373275)) (node (lf 4228358201) (lf 9371927873127721943092) (lf 4228358201) (lf 4228358201)) (node (lf 107598678076773038304280644) (lf 1135033558256975974) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3195173) (lf 7674692296060883664922) (lf 3195173) (lf 3195173))) (node (node (lf 56628003266595) (lf 98959536537644) (lf 56628003266595) (lf 56628003266595)) (node (lf 15638012101) (lf 1135007169977909302) (lf 15638012101) (lf 15638012101)) (node (lf 7584194661) (lf 124806382174234) (lf 7584194661) (lf 7584194661)) (node (lf 3211609) (lf 140750240481342) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 1204357) (lf 3424615) (lf 7969840217733447778360) (lf 1204357)) (node (lf 7046766629) (lf 918834384642424876) (lf 7046766629) (lf 7046766629)) (node (lf 14698504331) (lf 9371873833230728282170) (lf 14698504331) (lf 14698504331)) (node (lf 7449927727) (lf 140752723378208) (lf 7449927727) (lf 7449927727))) (node (node (lf 10403045515) (lf 139646903238700) (lf 10403045515) (lf 10403045515)) (node (lf 93089501971846011145191444) (lf 139646433361964) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 941365585509941392) (lf 9371972922318135263308) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 17114783927) (lf 140752723673156) (lf 17114783927) (lf 17114783927))) (node (node (lf 14429659287) (lf 102263641866298) (lf 14429659287) (lf 14429659287)) (node (lf 94905178124558541550600218) (lf 7600878312461798129716) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6510305357) (lf 981902374027870294) (lf 6510305357) (lf 6510305357)) (node (lf 3547567) (lf 5903633724897170210836) (lf 3547567) (lf 3547567))) (node (node (lf 12819112091) (lf 119853210615813) (lf 12819112091) (lf 12819112091)) (node (lf 97926681115941660810297348) (lf 8412553067204515938358) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 128108608413863) (lf 1044959917515800588) (lf 128108608413863) (lf 128108608413863)) (node (lf 3424565) (lf 8560172043696106668064) (lf 3424565) (lf 3424565)))) (node (node (node (lf 303109) (lf 3457393) (lf 972891875030270032) (lf 303109)) (node (lf 3959808043) (lf 112155823800364) (lf 3959808043) (lf 3959808043)) (node (lf 936861435992506508) (lf 981886980865081402) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 958547) (lf 1022421580158320678) (lf 958547) (lf 958547))) (node (node (lf 9961593105863866925062) (lf 126452897726510) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 9002857885867424759972) (lf 927843783054671918) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5973385237) (lf 963883577471844430) (lf 5973385237) (lf 5973385237)) (node (lf 17248755897) (lf 792714907673067532) (lf 17248755897) (lf 17248755897))) (node (node (lf 5972959257) (lf 963882479369502796) (lf 5972959257) (lf 5972959257)) (node (lf 33539064504365) (lf 918833285667848244) (lf 33539064504365) (lf 33539064504365)) (node (lf 52232909938767) (lf 9372081014206750490710) (lf 52232909938767) (lf 52232909938767)) (node (lf 3244303) (lf 7969822183543728963604) (lf 3244303) (lf 3244303))) (node (node (lf 6509830161) (lf 8926396512) (lf 6509830161) (lf 6509830161)) (node (lf 98531217821735768226848774) (lf 981884780365381686) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15638241481) (lf 124804099981326) (lf 15638241481) (lf 15638241481)) (node (lf 3522875) (lf 828759099599945766) (lf 3522875) (lf 3522875)))) (node (node (node (lf 204805) (lf 3473789) (lf 204805) (lf 204805)) (node (lf 11142328850567594852366) (lf 1144027563506122796) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 100949364644900102929465358) (lf 927853679867445324) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2056419) (lf 15235154014) (lf 2056419) (lf 2056419))) (node (node (lf 11879456909) (lf 98965106982964) (lf 11879456909) (lf 11879456909)) (node (lf 101717107859607) (lf 113255335444526) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311441649815) (lf 9371981930616901648462) (lf 119311441649815) (lf 119311441649815)) (node (lf 2072701) (lf 936845488912203788) (lf 2072701) (lf 2072701))) (node (node (lf 1270064576834265098) (lf 113258758045774) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 4228309039) (lf 98962489638964) (lf 4228309039) (lf 4228309039)) (node (lf 6510223393) (lf 1144039658134208608) (lf 6510223393) (lf 6510223393)) (node (lf 3162395) (lf 936845489583292438) (lf 3162395) (lf 3162395))) (node (node (lf 88255274414891845003001860) (lf 126452897808486) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5436416069) (lf 9371927874227233570870) (lf 5436416069) (lf 5436416069)) (node (lf 1941707) (lf 1044959918052671508) (lf 1941707) (lf 1941707)) (node (lf 3293511) (lf 855787295105073212) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1646725) (lf 112159246352428) (lf 1646725) (lf 1646725)) (node (lf 12550840499) (lf 1026940568519524396) (lf 12550840499) (lf 12550840499)) (node (lf 53331750412365) (lf 963882477960216652) (lf 53331750412365) (lf 53331750412365)) (node (lf 16980549861) (lf 1022425979681292348) (lf 16980549861) (lf 16980549861))) (node (node (lf 14161207443) (lf 1035927978779656246) (lf 14161207443) (lf 14161207443)) (node (lf 3825655849) (lf 119853210615854) (lf 3825655849) (lf 3825655849)) (node (lf 14564384969) (lf 125351037239380) (lf 14564384969) (lf 14564384969)) (node (lf 141304358887615) (lf 7305586271203111387150) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 10805797005) (lf 125353251864660) (lf 10805797005) (lf 10805797005)) (node (lf 175926021685304) (lf 1135006070466150452) (lf 175926021685304) (lf 175926021685304)) (node (lf 130307766132901) (lf 1022395190134030348) (lf 130307766132901) (lf 130307766132901)) (node (lf 3211559) (lf 7231871362397781671968) (lf 3211559) (lf 3211559))) (node (node (lf 88859811120682653817520134) (lf 6442827820) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8560262142083443769540) (lf 918836584202731578) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 8389501029) (lf 1022431474957811738) (lf 8389501029) (lf 8389501029)) (node (lf 3342681) (lf 1044942877501489220) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 1204359) (lf 3228009) (lf 7969930289725995352120) (lf 1204359)) (node (lf 12416524455) (lf 1135007169977434156) (lf 12416524455) (lf 12416524455)) (node (lf 5167996941) (lf 1035930175722389562) (lf 5167996941) (lf 5167996941)) (node (lf 17114718439) (lf 846766896543399972) (lf 17114718439) (lf 17114718439))) (node (node (lf 42332338626571) (lf 102263507337262) (lf 42332338626571) (lf 42332338626571)) (node (lf 101716973740197) (lf 98963563118638) (lf 101716973740197) (lf 101716973740197)) (node (lf 1728595) (lf 1135019264605814860) (lf 1728595) (lf 1728595)) (node (lf 17249001705) (lf 1044959921408114758) (lf 17249001705) (lf 17249001705))) (node (node (lf 118209782145171) (lf 1035930177802911802) (lf 118209782145171) (lf 118209782145171)) (node (lf 105016045559963) (lf 9371765743541136310324) (lf 105016045559963) (lf 105016045559963)) (node (lf 8389353549) (lf 117655261151318) (lf 8389353549) (lf 8389353549)) (node (lf 3227913) (lf 792721505279803412) (lf 3227913) (lf 3227913))) (node (node (lf 10403111055) (lf 1026940570868416602) (lf 10403111055) (lf 10403111055)) (node (lf 125907840344261) (lf 918834385179476022) (lf 125907840344261) (lf 125907840344261)) (node (lf 9076843046387410583718) (lf 1022401787338113038) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3408183) (lf 8560226086891635212320) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1351813) (lf 3391859) (lf 1351813) (lf 1351813)) (node (lf 33538124849165) (lf 1026932871938015276) (lf 33538124849165) (lf 33538124849165)) (node (lf 1062963875027648652) (lf 1035930175722487866) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 974899) (lf 140752723427366) (lf 974899) (lf 974899))) (node (node (lf 1187857) (lf 138546786975751) (lf 1187857) (lf 1187857)) (node (lf 9002857885867424645268) (lf 102261024309294) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1761367) (lf 8412697195586731589710) (lf 1761367) (lf 1761367)) (node (lf 1153056760913395896) (lf 6936651388628737638412) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 12416393367) (lf 981896877879017548) (lf 12416393367) (lf 12416393367)) (node (lf 8389107765) (lf 8412634130898297126964) (lf 8389107765) (lf 8389107765)) (node (lf 12913153249393756520526) (lf 1135026961187078234) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3178773) (lf 7231979442191768993812) (lf 3178773) (lf 3178773))) (node (node (lf 2617548835) (lf 138547525812320) (lf 2617548835) (lf 2617548835)) (node (lf 127008023044291) (lf 100063075008566) (lf 127008023044291) (lf 127008023044291)) (node (lf 893027) (lf 1022401787740766228) (lf 893027) (lf 893027)) (node (lf 3473729) (lf 1044931881714122790) (lf 3473729) (lf 3473729)))) (node (node (node (lf 598033) (lf 3408255) (lf 598033) (lf 598033)) (node (lf 1450152) (lf 125351037141036) (lf 1450152) (lf 1450152)) (node (lf 114912858267791) (lf 963882476215369804) (lf 114912858267791) (lf 114912858267791)) (node (lf 1728691) (lf 17181311099) (lf 1728691) (lf 1728691))) (node (node (lf 14027202705) (lf 98964972896308) (lf 14027202705) (lf 14027202705)) (node (lf 100617327796375) (lf 1135020364117164078) (lf 100617327796375) (lf 100617327796375)) (node (lf 1108004270019068102) (lf 981902372551442516) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 1153060609606975724) (lf 7231952416195958210572) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1794203) (lf 113258758144078) (lf 1794203) (lf 1794203)) (node (lf 69823216705591) (lf 1144013269855010868) (lf 69823216705591) (lf 69823216705591)) (node (lf 811075) (lf 138546787516512) (lf 811075) (lf 811075)) (node (lf 3326235) (lf 7969840199041750106134) (lf 3326235) (lf 3326235))) (node (node (lf 810740302977712260) (lf 1144040757645852677) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 7047094345) (lf 1135007169977778230) (lf 7047094345) (lf 7047094345)) (node (lf 1958091) (lf 846759199962005526) (lf 1958091) (lf 1958091)) (node (lf 3490127) (lf 103365904941116) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1384601) (lf 9060384812) (lf 1384601) (lf 1384601)) (node (lf 12282388643) (lf 1144034160575987756) (lf 12282388643) (lf 12282388643)) (node (lf 62128917192783) (lf 8412697194487219961932) (lf 62128917192783) (lf 62128917192783)) (node (lf 8523800679) (lf 103360737558588) (lf 8523800679) (lf 8523800679))) (node (node (lf 1220629) (lf 1135007170581987382) (lf 1220629) (lf 1220629)) (node (lf 12416639157) (lf 7516979246) (lf 12416639157) (lf 12416639157)) (node (lf 6376087627) (lf 139646433230932) (lf 6376087627) (lf 6376087627)) (node (lf 1153061709118554302) (lf 828759097989333006) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 12684845197) (lf 8926396500) (lf 12684845197) (lf 12684845197)) (node (lf 4765294659) (lf 9298185932829023305780) (lf 4765294659) (lf 4765294659)) (node (lf 9003074085041039229124) (lf 1022405085738827788) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3375405) (lf 891809493980594208) (lf 3375405) (lf 3375405))) (node (node (lf 127005875314855) (lf 139646432821292) (lf 127005875314855) (lf 127005875314855)) (node (lf 5302214723) (lf 8412634134196832010298) (lf 5302214723) (lf 5302214723)) (node (lf 8389500973) (lf 1022408385615937568) (lf 8389500973) (lf 8389500973)) (node (lf 3162463) (lf 1044943977013116998) (lf 3162463) (lf 3162463)))))))
set_option maxRecDepth 524288 in
private def p32207 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc4a8b5c86521ad45a613b83450579204640888390f31459e11a833322154596336855b0bf608cc19e85710486458e40788490f05458613582f5059940663c787b29e7f3cfc1489018a0eb41d4322515f807a00fc13a915e8f1321743c4515f85fe0aea8aec1d31c4138f61078e3ca287450c033515b89321eea8acc07100ea09728abc83910211c2602187088e3f211c38f80668ed71f9c0dc87b90ed5215633285f70ab60aec15c81cf065e15c436c880f109221528aac13f0109454e26b81aea26f44dc27951518fda1d2e425874aa2570524895483f90a620fc322514f889213144ac47218e42019a8a6c1b9226b44d43a7514ba28a040c8a4c7ef0e8321343a051478a3a35028a2c3d909e9450e898871ca27f146489f514199d6149c63e513f8a3e1474631513d81ca044265dd13d0a5614b42978cbaa27b44f466685371a4544f629c853b1965346665e853d1a25331668c8531198942562998535196132166429095191e146c67e50958a2a145c6354c859a7e32142908cf28e534254394513b8cda210642488410c891e5642987948fe3211c3f851398ec21cce4258732a26f1fc489ac8470ec944ce40c87b2a2632134394512f8a2a308a896c14b2257036c04251298a2a2622893c33b067221aa892c0dd0109448e0a686bc9a2b01143a68110933f14bc68a499d933e267404249af935e26c404247218e42040c4178744a13b13d4033909d0fe54486114825c8ee3211c3b8511f939e2744042511d81a6021288dd04906ed44660a68084a22f08d419d8316a22b129c1c483c2a21b1b4c287850d0bbe4432404c6d10d26187c37d46f18d9614bc37847e990921fa23efc8090fbd444e06f8084a2231f0c3db481990722062853c6cd06be429a378c3550de1216e42d87ad0ddb1b24376863f0625443e24c884ea21b194c380510b8d9a0d4485351098106099a855c55d2155441e33f86130dd544162f1865b0a2116361d7858ca2071694314510186820de287fc3ef010943f636a90f9065641141418285219d1d5e4258756a1f7427403350f98daa17a411c823b20851ea640287a88e331c643bf50f78c1a1baa415c82b0b9d43d634a86f8a19b1b1c34086ee8a271b5432f8283050a433428948518daa0594287850d0bd2197c19647118e222142879c4790c5943c613e87aea1df057487250ed8d921bc2875c6190de1414e36a9052a1d30de4873c85110a61ef2265c4ed0995439636a827d06ca0c9a871c6d506d21c02870d0a30f11098e05c825c84bf098c03d825ea1bf1b540b7904e89cf1a7409082f089c3139c32984e0a1bb186c364868306c61bb286dc413081e00c286cc79121af1b2433f86130dd916462ae8590a1ab159431083c10d321682869c22104361602413c719104e173a868c5cf109e217441347fb8aca15a410247158e2a1fea85cc6d521711fe642987f8a19f105c866c4150061432e2068409006143262fa885b0e3220c431450c78ace15a401850c58d0214f437550c388e611b2860c16702d600c285fc85110a620ca384c7090e6602ca85ed047106142ee3c4885d106142e61a486e6a16f183485ac6c90dd942ce2b186770c0616023d7c69d02420baa3c8d0a310b51c4e2ae87af0f661c44389878b102a20ac12d87910b2142c632f84e88f23113c2e747178e2e1e42857c78d102f212440b50ad8466094a414c8290b9d42ae1d78590a153035c13250a784de0c4a18cc23704de0c62264c4a109911bae36486eaa14b08dc12950a390ba213a3c7c8390f1d42863c7883910c5427e075810a8407013c101509d905e1c8284dc3810789426601f821b0382078a15fc2d306110ad615a864f057d425e3a09095909a1d8a0abc4a70a1905560ab800902a903be07880ef0cc1424e13a82eaa1233de410c8f86a11f00f40a28084a11b07040f081df0cf60ae2845c1c103c13e7e33a82b89f2f01441c3840707853e567ca8f9707ae3e7a191c3232113071c11e4f9587be0f6c7ca5087880e17aa842c03b086202aa841c04f043e0212840c05107d2021283fc5650da21a4c330507d8cea0af283dc181030a0af23b7c84d0edd41e610d804f0382081a3e7c84b0f9d41de1f98084907b213c38c87ad107a0c4c2e586448b7f16fc2e18645062641d642088490f61418e3699062a0e701e427d416d894213b4264416982d205b4018449990ba1eb2249c49300fa1262838c3bb006141662ad866d0bf64162834c12109c5415613b82bc96132c24547457f8ac615fa829c3270652193c2ec86e69a931d3c423873699a71a743304b09961235bc66990531a91334e367815f0a1e102c64c85211a0d2c262ff8d7116121c6442786c9068241a436c4b099ae2216c584852f0a6a14cc6a48cd320ca34b2584cd710d924154378835b161141be367860708161b9c3268510a0db21941bc87c18e2e1f02835c3ed0d7541a63338d06a0cf0e7401850658da6129c831c4110a15418633485ff06861b6282bc3150c72415a82fc85f20bb214c3d7505b84da0c4a82cc1d30ae5415e18b85c30db1415630d8b08a0a7145468350518e66212c3f0504f894e144a414c853105141361c083e30ce60e92825c61b06b60ddc37690498f76411e42e885aa08b144432f832aa087144425684af0061410634b8700a07f14c41fd83af08a940f603c807f04cd) (ReplayFast.packedGroup 6 0x47fe19c882ca3fb09d47cf51fb84fe08128fcc2ff0d7d47de13a82ff056d47d65a18477169d47961a291e4a3e7466c19551cd8c4247328f8c67b0afd470e33991c2a3df1a2c37e51ed812200c28f5c68d0b4134b634386891a5947a60f88252a3cf15743438840a3cb09dc19348538c3a214a11dc23b0651478e2d1859aa3c31c7c39b44cb8942132a8efc26f06291e6e3cd8644a3bb087c10451db8b4616028ecc0790939475e30283a4a3ab059487e51d3866608d418b51d184ee1982829c34920a5473e205850aa3871a348e151cd8782119a8e5c38507414726349861f0df1471e2ff83410db147162d183ab0b31470e2d891bf8b32167c2e890c5237e080a3c8c7910db147060e281dea37f07042c051bd87020f0a8ddc61f0d260f9c1fa8598a3731f443e38394a36f088410151b58392080a8d9c3930f9a019a8d8c6030cee1b7a1cfc605073e15fa8d7c83f10bd44f6301913ca35b19c482d51ab845a16ea8d4c3450655469e1148308a07f16ec35d45f98bf240fa8d2c70b0e6944f633b857ea257175c36f51178d161be241bc477106d423631190f4a0d3181c372505b8c0e1b7a82bc22303cd412e33886bca08b08ac2dd5043894e142a81fc3910add217634588558c461be2429c233101d11a62ef8468909b0e041e3484b905220523c9c66d0f251c4e30e871290931b1c42a48478da6410a2e0c03f211916fe2e085be908b1b1c82b48438d92412a2c6c6850b1920e636a9044906f185481f482f8d3a41a2416c6cd20b520ae022913c904b08a489548238d9a445a15fc13f057d208630890ac86330d7418c43178d9a0c5a2b7c55b0add040601a810083af00dc0eb41d5806e07521ccc03907310e5601c8394872700e41c9439780720e5a052c0330149028601980a0814700cc0514111808a0442089c0450225043e022810e8163010c05840b3808602ca05bc043016d02d602180b483eb011c0fa41f7808e07da0f9c04703e507e602381f8820b00d4082439b80720e6a081c03502050ece02483b2876b01241da43b180920ec21dbc049076d1bbe36486ee8b1f15742c7478190a61e02406c8531019204e42e88128f3b21743ce4013905e004a396c82f0e59207e41788208e7320bc39c47e5905e1f923eac82f0fa91f4e423881e8f93211c3e44779908e1de23a7c8470e9d1d0e42387428f87211c3e9479b8f861e6a3c3c7c30f0d203e41c882a900f20e441b479790921e5a402c849101d1ee63dc88068ffb1ee43fe47cd8f721f323ffc7b910491fde3dc87f68fcf1ee43f347d98f721f623edc80510451dee402877a8ee720143b94405909a1012385c84d0e151f1e42687c68eb321343ac470790961c1a3bac84b0ffd1c9642587748c8b21143224723908619122e7c82d0b9d10163ed840480cf1c94033471d8e46019a38dc71d00cd1c3638d806680271c34009470f8e1e004a385c70b0025468e43286f2a1d71b2487543138d9a0c4a18ac6cd06291bce36486f28a0f1b2c28345718ab615c22b9c55b0ae50e1e028838688b3014422c511580a2445287ac6d121e9434e10d8202a18b158c869509f807a427a84dc0512135422e30c90c4a09f1b4c82741578da6055a191c21b2115026604c8322a10b03648424205809e0812103c04f040d082e027820a878f01441e343cb80a20f2a1e2c05107890f0e02883c2879301441e446fd8da21bf237dc6d10df51bfe36886fe8df31b4437c47018da21c02820c6d120810826027820883c300fc0f0450f8da6143a286c6d30a190cb636a832c8a171b4c28545118da61442371c6cf0dc507362b481cc871b159c1c640bd809602f22d0c5650b41048e0268122815700ec055410b807a042a2c0c5630b0116162b185848b3f15942cf459d8aca16722cdc5650b3516662b2859883bf00fc0ef41e7807e079a0f1c03f03c5079601f81e4874701041d143a180820e821d3c041074d0e9602083a4875301041d443258daa0c92193c6d5064d0ca636a832886571b5419550618d8e41822c1c5630b05161e2b185868dcf1b3c37346e58d9e1b92370c6cf0dc11b7e36786dea3271b1c8c94021807e0082882c6d322091fee02787faa09b010482647078e0e004a8d0c06702021d0438e519f878e159c1c48660a33b198407e8fcaa337179411d82390cc2466625484ab00613f2e2f28fcaa29704cc01c914a9f97178c04d90c69ea33ee47e582c71ea1465e0c8818b012602aa22cc459070f0e1c1e251958c96194435d51938d961b3461c51918bf6074c121518580a21382362c3032309046608c91868d871b0c32386c4a31f104c05d809aa31b1954327918b8d761af40a68308a313101c236518789f213828c2c30101090086036802103c5460e026804f05e145ae3488303022a0baa3dbc7b70f8645aa486c55d0c2e1a1c4865181846e216e1b0885a921b07c42c7485b8c36202e363885a8f5b241c293890c8e331c643d647938ab6202c3c985710532168c17986bca2ff19942fb86d98d8e1b628bec7990f0b20e43c2517b868a45e601e803f0cea4152851c2372215416e11b905a90b71b64851885a8fbb20e43ee517786b60d5444f51758a721baa8b9c8590f820dda86cc6c721b21b628a5c4b9229545c62688660a2cb074c8b2516f850e19828afc67522bd45b613b832f04d2248c366823706ba)) (q (ReplayFast.packedGroup 6 0x4db602380431b494dae04880bca6d31d4408853679ba213146de536581ce452a9b1c72903714cee2b185692675382e2b68e0aa6c304a40884de3809201146f1535f8ca2196c271535d89762d629adc0b908d94d1e9ac93471c214d662ab85551d414d5e2b18569044e078a9aac5630ace0e929a9c5630aca411472e53518fb61c729a7d05d06254d361798376a69716947575349858e37629a3c5531c1d4cde01e9336a67b194432e85650ad24cf29a2ce2b1bae0a44735439b80ce1f341cd534387d60364217849ca683158c2b28d051a1e1694685533f81b2125299ec20505d94cee11281e29a331ba465d8d18a6730874102533781da024c86353358ac61594040807f0b754cce33b86e6a663188c820532f86a2459c8ad8378a65b14e42978c28a657309c2998c30a653072414353278282135c091532587020e92991c4db09ba1982990c7630e82040298fc21f040d427e09d909ea63b07040ef531b849e3ee2192c28304720c928dbc5a1236e166298cc587044e15fa98bc48308fe2b1a98ac6a30d5a1982989c04d009606c2289c16f0a264c3a988c40b0a1d4c3e0b790f90659144e32f8512a61b0d9c820530b8d0642d2984c22503cd4c1e01581e2a60b1ce43ae479b83a61e6a2c6c55d0b194c0e31190e2a603471c85f92eea5ff19c4381905a8a27144420b8512a2eb1a048ba52078d22481a97ed0df02de17a419652078daa481a97dd11110ca42d297cc20505d14bde1ac90b4a5eb1694979c60b25dd4bc685a85c906254bbe2fa8628883f107c12352ed901e1c8a3cdd24904d61e6a835c3a907de41aa975c3a91ff14ba611381e6a5cf18341aa9252a5cb0d5411a924ea5c716c436052e1a2b60dda96fc2750cc14b7630685f30906189a96dc235062520364068832a5b31e1c41d42b984f6041c15c52d78d220bfc84952d58cd20ce436c52d3a17a1baa968c14709f54b3e5848d58a59b0dac09152cba5964b3452d851914c94b3628a852314f94b2e52e8a750a3a2a1a964c493093a034c23852c781ea03dc352c6af0d4a1982962c24f03e54b0e09192c181ee03d433052bf87621cf63ec873ca55f4abc386443f8ba2177c21c4437887e175c21b476b81961dac24552bd84f209fc18452bb850608e419552b9879e0dfc08192a507254ade3b281b8a10f0e941d08605210d4abe3a5810e8aeb00cc064870c885b15d421683a2a53717642f4843aa51f0fcc24e5109855a042a81ec67b0b0d11be3ec875488d311a4237503b8c3e1c0281cc35b06a60d5c5cd4cb5a55e404465a808324313e8e947876c996b32d4957929b10ba3e8c88490109f473e8c81c8559207640f480852b5a002114c787503da07a13ea959c0df09394abe65a854b255d4ac606c849aa55f097c7c452ad84ca4a9e041807f09f54a7e949849c996b32d495380db253d4a9e65a929b254e052c94f8265010613ea953ccb5254e0994114822b0d854aae0af850ca313188c8c452a98ba2177c21d52a7a02240342a69008996b217465a52a58f9a1d2265ad1ef01ba126c1f883e507e64a8494d91c9033a0dac8848209202640048068f0f20223f042c584c108a632d2951c5df0ba210f2950c08300f6126a94dc6950dfa4234950910925364042950c25f253d1c260468708a53f40442a49008a53b0f5438f529ba2124a6c80683f1093603742a58f88a53713ac2a78f8901ba066c24d83e509c1442606f910909354a662f88669248f0cfc36c50b184ea491a273c69d024242c42735297900e1efa94ac6790dcd4a4e21484310bd50bbe10a8037008a04ac87d42e785de1954173529184560982947c72503e948fe066923e81f303e4330528d81a6117c05e528b81ca040a944c1c503c54a1e2bc81e2a50b040400480a0a5071814940c6730b0149fe3b9872ea4fb15ec1d2527b81ce040a401c739100549be148926ea4f31d3493bc741020549d6280925ca4e70024051527182061cfc3a5882aa4df018c03281d724d20412936c1d724d707dc392876ca4d31dcc3a35267858e06fc0fb525f810e497a932d1310e69484e08092130221498e1c083a0a4c30e04274525f8166496c39a525d81d2054c088874f0eb5496e89880a2a4b3054c3ab87268ddb411c24c86eca4af1ef43dd905d208e1bb292ac65d0ca20bb2929c6cd24a2203c3d988630dd9494631d8641249f42d4926d05f062541c68cc921d09be0474838524b844a0782924c26b05ea0a62923c69105d14916094922d01d21cdc3a78110a1ff010487f524396620ccc5095241867a0cc4518523f812202aa677d23f19f21464677523f8a46147469d523d8962198291dc4a5094233ca91cca2b0682310a91bd075105948d631f8312a46703a40875231841e3eb2917c0c31f0148b604680b2a457032c0628ef8a4530f747535227896e040a912c0d72241488e3b9871ca44317fc33386d8a43f1ee43aa521da332138a68dc23704ad21361f1884c83ab06fc0ea499f9a56267c68d425d81a2097290dc341066a0cfc500521980fa097290bc6210402168290ac10124271d043a6521184d6479a907c47718ed483610b90fa86530c9c19486550bc21bea18ac26d06620c528fcc69123f1482e17f91fca413304c23b8c02908b0cd4422520784fa19828fcc67523f14816310869907821662901c1d30cda15c2900c63f0de5) (ReplayFast.packedGroup 6 0x142aa45c3310bde520c38c92daa913183419e9140a90f0cf41199190a90b0cd411b917f221e442aa41c1d3046a090aa2fc84f0b92517aa40c4a7239d51fe30d906d21d951f61a1823320c24644a3dc78710b11e463c890b4a8f34b5488791fea8ef169448652db84da0cdc96d45918aba164294fc0d9253d47ce36a91f2a8cf17c4a3344f1826613c29dfc3cf277d029610780a4a73f084c9cf42b1828a0ac29ccc12f273151d61f284faa3371b548cd519f80a2467a853c683214d0e4e1f08392a89f0304a2754398be250e2a39c5f10c514e8e19993a2a7b303a49ec4803811a200aa38c54b27994cb609481b8a6574cb4995526387d6498a928c5c524a1170610d85c0a6171834985545582825152a29c3d328a551460989450a24b013489243bd82620ef2a06c0c528194ec606293b0a76f03149db53ad87b64eb29dec3e3277949fe096927ea8df04bc081525f8182497aa2bc14128ad10b61f9842c8b270fa42c9529586964a52943c227250d4fc611093f083ab083c0ea5109828a4422858c2ff2161163630a858ca42f1a6c90b546d84460782917c0c5245d20ae093882a86331b3418c532587c64c92a35c0cd26d54cc61b59330a5f70fb49aa503b8d2640ea8dec3e3237911661f28458a1a70704869509b87c6426a191c03f0645429e1af92fb214d518e1989462a8d30cfc8b99298a88309eca2054678f224c2aa32ccfb0bea29728a4c1332291518e1a992e1274951860de81bb0109517e24c8312a8bb16f42e1924ea8b71a6c2d0511984524462a2cc3a3005202aaa2bc4d902451e7e41f879f0599515616b84d3024550561d094150749514e2608447076147c60ef91f103c1489e3468598a0a3039c09992268727086409c871e800f00e43e4871f000e0e4a001c0c1010e11342a893b720a2122a000c0010006054aa28c2910209513e213925ea89b072c11e544b8d1e13a29a8c0d926a141de1159076a89310649f4544781be4a42a22c0dd0939164e2c9845d0789510e21793e8a18b4314102544184f200c2a1fc0df04c1211e069849482e3211c0b88030a24b04f489251d18daa4742a1ec27904f6436a0b1c163287705848635439a38e42fe85f862ca86f0f941e240b581861cdc1ad80b4a86b1ccc3a580b30012043aa19c61104ad50c61b291e4a85f15743058826a667180c999542d8bb21b9aa15c86521d9475e8eb843aa61f197c98754298be24b52a13c1d31f4d50961f68434a847054c3ab873ea4f3039493c5421832e143aa0fc3d706fe111c16a528b824e4a2a7cbc469109a4fa47cb862108d9507689893de99c715b46715351885e02aa07dd3510b5d03e607d80f8a8371094a0bc087282d50660449274a82f030405154158c0a16029edc44727b5504e2a485010a7d50460df81f2a81f0f9c042540d811a4ec2a05c6a70d6203baa04c41927bd4d8e9b180a2a80f1d8c0dc540587ca117c1e15403896e49c23f9c7f309e550063ec8066a7ff0fac21783a0a7fb106405153fba1f61d9c0dc53f98832124a9fbc6ab0d424b029fac5570371450e04480c922864f829f9c3f1029603749e353ab82964eaa278c4f124ee1fba9f8c597040d4c8699081b8a7df0fbc1d253ed87d20f1a9f5c01f002e0fac89253e987020f8c1d053e7885e12529f2c3ed09f5200e062844d0a92140405988030a854f8e3ab8152a7c3032421180a2a7bf022405153cd825e4f329eec695274d4f6e1e883b0a7b304a48a68110a6ff08b40425279824e49e49bf53d785ae4f5610f8308a7a7175c23853d1810e030405953cf87ce0f0a9e6c0e527310b5626383b0859f0b541678660a797089c84053c98d2e1bf237fc6230dfd4a76024929ca78f005c00f8084a78b071414342af802a0074042429f855e0a7c33053c387a2111c24553c1884e028a40ac3f101ba12522c8c83f102a16429dfc04906fe46ca158c10b05420ac433053bd870221341e193bb8c42166a9dcc12f24f54ede22680b2a4fb0fbc93e53b5849e02c29d9c21b26394ec622480b2a75f01ec04180ab00520e82390c0350e414eb61bf858b07654eae01d80d50109118622d84610bd54ea61f8849ca74f188c38053a586620d4c41653a386aa08d437651418d060d6417a911b216932161c283a688cb119464291410a4614946304465a27e3212231c46308ca17aa9d0c0e709764ae293fc4c50221025606c8429012a02aa052c0a524fe07521dec0e705220402125c02f077a0812120c2410b86092a2bcc57921314e7e02383d50b161c743bd81f6a41b00dc096804507c248329cec12901d24534087514982064524277507380fa41ca9cdc20f037e075a9ccc1b9212e040a83bc0df20ed4e5e01c83d921f5374604680b09b8b37142c58dd0a72b0dc472253938ada33da9c8ce4506ea39029c7c097218d49160619244a71b01340279254a7172f841a88c44a7130d541ac8b94a70f056c8635375a6ea387473282931b914e160618db2a7070a3c0988100a703049c9bfc0e5021d4df6328865d05e2460c08d8fcaa6e7194432e819d03320bc271ed3731d2a0f5c7534e199c3238f4715537b826e04bc6ea5379811202829bbc29316b14dd69ba8dcd051a370a9bac28f05223882739c3911ce5386610b82131c314dce1ef83db1d214a1638f871b0e561d0494253718e6e02ca9b7c2ad2675))) (q (q (ReplayFast.packedGroup 6 0x44aaaebc6190a7a1bcaaeac60d214d574e38c8246aba302a40c855ab8bae143a1cec6050cf615fc1ce858103b6419c8cc9441020e056408e80fca197466486595ab0061573e053840d0875573609d8122a96f19eca5b55cba8ba1e42122c2330489572634c91be83c7042c03f81e2ab8f1834a3355b984de56e2ae2c229211d570e2f994cf04890e361dd838cab83183430c8cc8a37f15fc9f491beab7f08d485351c589461284689513387f6189c8e2845486330c64899890cab7b057ca7955bb827e048aadcc2350676569c8878312a03b0fec80e55b78c1a45d2adac32305d956ce2f7920322c7458c8c855398d3654e2408c1d32406204414d55b18c0e1b9aa51c02d0056528a927c3610c3608dc92755af8bea17cc51e52ed8d92157430992ecab335664ac255ad8c3a0fec413551188025442ad5d4af073a0e32a72c55d29c9216e19d82350bfe216aad4c43b18ad569e19d9220ab4b17bc40743f7874e0fdaad1cc8f199611e46af521fa43e2cf2140c27f050156860af8156a98353046428510ab33057cacc559f818606e2aced0430bbe43d2acdc6fd21ea0c7caccc5df209d487e5ba8479169514fe90f853eab2f1a543305595a7461dfa411d10f104556263009588a96f5544a5b559385461982a87c36b2a1d564682e953510510e1e27483e7070d47a611991e8a1bf05948d485e921bd563e823877eab1b059419585e90a21562e01f803d0579562630c83fb24a5561e33c92deab0b1a5438051b787821a6431091b6ab070d6cabe5575aaea2cac19f8c42a473559491c46458d921912ac0c34921dd55fe2fa862caac31b3482e9560aafb186c85a557b867a210aabcc64f04d21b9c1978312a5e31ec49784645a4a21914420911125e3218497852518b96494212dc0ad04b5559eab38c4506b62afaabbc1af0356025c05e5575866a0cc45bb5573aae62ddc19e8a86aae70cfc1a08a0aaae317fc1a08790a8630574a18556f87de4d52ab6c15901f955ae32684e8aad351ac0d4556786aa0d4c5815565866a558e1998a868dfb1a5437e50f982ca43e237dc36b0d2e1bea219c36902de10caab0d535107d557e1b59040aabb155c801521581ca049c90a42c9859221023cec79d0f75556e1b587aeaab311fc92f55578c3e1662aaac3ed075153aea7581109a2b1c2c0938d14aaa718443165551808200fc2c354b7a96e40f2aa7c36923c9553612f8fdcaa970dac09081aeaa93102c21d5547828a042aa6ec5ff238e08cca6e8856a9334e9456a543b86ae0dda0b5c65104fa0d94a4c816b230650eaaa2c69d2335550e3a187e2a3cb05748f2483d866a1b1c1a8826f0d1216fc41e86d8aa831264a9a553f84f654f62f186608a270d94289553b8d1e19d413b919b235109ee13c827aaa7318842cc5537a8821982a9ac5cb0c820c4aa99c5a32a5d1cbe17e872f014554c63838726aa5b168ca96552f8d2219d417f86c0aa5b0bcc360552b8ada0e52a94c3df27f5549e5eb835715f954963399318a35309dc8d4552387be1c7aa90c23304851ea61ef848a8e5f1ea4397551f951a169454947098e121f82a8ec04700860962a8dc64f0caa1b02a8cc4732871545e2d19282aa2b0ddc1bc83df0432032c09a93faaa27443c8e355118c3a203aa87c15f2219543602780510b4121364268466aa17070410254fba38e439ca7d550982ca5312a83c0b32a0b44e40dc53638112031c9b155038c0a15fa90ad215021d54060738100a643039c0979320a12f425c0dc54ff8fc61f241ca54fd8c0a160aa7dc34106ed53e63078628a9ef0f7c3b554f58ef61c3aa79c4110a1d45be016802f22dd41d6366826f22ce1a2483a51f78cea47daa78c353046e0c5aa77c38f013a10daa76d25f048d53ae0098750a9d3157430a880ea9cf129c33054e58c2a209aa71c02f073a4c62140c2810061538634d859ea9bf181c94a54dd8f0a091a970c15f2621478e19992e125b542be308878f100e20848f192ee8b1f094c857858ea9b71ecca6cc78f100e094c31491e383d2478aa6bc23725c20c4a3b9c7730e1d535630f86930b353cde076810a9e6b3cdc79a54d38f7a0ddaa68c46d07f2203aa67c41b0c5940f681e858107de0e82a66c5f30bde3252a65c4070875496e92d871aa9930ccc52254c786ae0de280ec601101d3cde25b84bb20393cd679a84b31e6d43ce30790f2a98b1434287865f0bd20caa833c67b20cd10ce19685e10bd21c043298510885710ac21985eaa98717442ef8434a9830e0c1d354bf87da0e92a16d42d065552f63088628a97716c4a5cc68d0b35419e302857f20ce1602a5bc1db0061528e98c94a3074152d603387e7091552ce2c0858507c60e0430283a08f2b1e543de40fb87be03eaa58c147021552be02883bf0061509e19e9426a95b177c288480d8bde169497a880d240552ae23984369027204c41854a99e1a114c7ff54a7809a012c0d7438b871612c2a52c3492665528e98c808307de077c2c054a18bea091aa4fc3731e3d4c36986949d8bc2526e0ae9498a0cf076c83353198b0e4c640ef549984fa0d94196530b86b24c2aa4bd2ef292b209c41847a1846e09bc0f882cd859a094c3c787a0a927168c3145491817211a2867c5f70cca15c213dc65f04f6433c28854738c2251caa47d48d02d2143428784af082e00c2a46c4ad082a) (ReplayFast.packedGroup 6 0x2a5c19e81d31c424d4e1a48704962320446278b110e0a0a242b18d6d0ad22a5c0f2833d03a60d247104b118ac635b4b4785a31622459454b4e298d7e0fd49a9481190225a1c14496830ac635b42f1865b0ad22a5c0f281d31c3a38847398dfd02f214446f68d4f0a0238a2739c23504da0dccaf7919090235a1c5c488111ce65a3cb48c34b0e095a3e328864b0d7939ce73983f50d664d4a739cb8910220d2c32896870c961c1435f4811ad0e20442b18d6d2d06192cb4386510d7a1b0468787052b624bec7398ca0ad1b0bfc5c4517d84da19b411a81d3232245f414c568b8bc6158c2e9856707d65a2621d83a6a8df0024a3756878ac635b417f8b89152e5a1612c8b10ad070ccc54b538f81e64e3ab40c6bf07ea16ea408c5a30ac635b42b48a972ca617ec8fb8b890cda4dd4136833701fe2042b3cc6210782516ab3bc3f1093556ce11995b2aa8b036c890511d87e244728c1c7810f1543c61ad8fee905f17a41b290f104fa1a748c1815d065a551432686b1105d4bf65af8d0b14ce343c4068d048bd3057401d804106ca09f497e8327065a17642f4834927a710f42324cd38502334a492d677122d243e2e893d29213242449292e12cf1242649289090a4e243ab3bc06b00de13ecb4094812ced5a064848521121d512e028804d094e512ab3fc695094e4692b3ec623080e11c2b3dc06f00d613eab3cc9110a3a243ab3bc9110a2a243ab3ac3e707e2119ab26d64d2aa558f62ff963ca79700fc9e5567387ce4c9c26b802d078559c61198256acdf0d24a8451a5809a0144274510192ca258c0184693a34a02ca219c6730b621a4a0b7c16f0866195432f9100aa0f021ca83566d884a113492f566b858e07daa07c051281d185630e835103e2185440d8717214959a6220853108ee124c81b566786aa4b6a12cd3a50e32521a128c2590b9209423cfc26b0cde0bd43cf56578c2e595ab32c33b046a0d84b31c61b10151c563408714acc30f941e3565f8c721b6230ac6850c2954de33a86d30bc6105ca9b553d8da654f4288553f8cea1b4c25386952a7e413aa5bc4a10d021912994c4ad095e175ca5b505fa5b6417ca6645a18aca1a641e086212bb219842d0812125824ca212dc25b08e1597620980bb08e156962ad95a4ac73029c21e55418d9a1b6442b884f2a8258e2868c55b0bee43448bf565ba74a4936b0294bc9017202cb2d86392499596e85a8633101559662f886d8acaf0d7485181f12032094ab2ac67521a6080c10f82b6aca7089c0f050ab850608e419646158c2a42aa8edc6dd23b618a2a34c35728d1572e0498030a9cf186c1ad86f28c871b4ca73463d86660c4a31bc6430c7a18dc19a945f86aa5174ae5945f0db159462059420ac9f19d401f803d05754d6e248935aa35305748d442b98cea0ae4083924b20a9331665d8cc4a96f105c20594b6abf3152c1bc46938d26187cafc9556ac9b4a5c1bc55f9abf2166a887d10f2bc940860e090c49e7b3cf425d9020ac9714ac2988bb0a20352b438050e7a38e439c88048538ab6214a8f0c1c30479438630891e100864382b24cff90ada3ec2b23c5351819591619a8c0c90a717ec42956438776119ab20c60d0c362ba2b1fc61b06b643b2b1ec2331051485eaec83c1239a485c08f90daac771a04ac15235a1da1bbc2e49234ac7308dca88472f818e06d439752018d9218641fd880f0f66218c9008312ac6f183487650e1846e0cd48bf90e104ad478630886c70bde156c19a8353046e45fc42b884f10b21e3c403880f09321f048528d1b2aa652f4a78837706f2084c06284450b5648b409a91e0ac6b097c1a08fe2ab4f11fcaa948239046569ab19c26f107d58c6307861115c158be42b880728e558b63118466ac57119cb14c3e7078d589e34786c0a6ff0fcc9bf4c3fa17a43ca600cc01187d307e345870310a930066008521183d58962998c358d0243da600cc35180151fe1ad947e986b307c28a92e11869588e1b593c8ac4309ac337883eac3f5134330561d838e0bb2b0dc14b010a0f9c1f88468ac33073c85952f78d064bdab0bc2f528d158563818cb4ac271a2c38040b1810e02c2b08c6710dbd583e1f680410096034488c560d8d62134c33050f9a01a3ccc25c8ff89097212c486464fa1f2193ab05c0130eba0542b04c1cf0481581e2d190b2ac0b201c3d9560381ca1c82a89d51322cd57b61fe880eabaf42cc9d9859a9f47083c7d1558d86925632ac3c6cf2b0d54ae1ed952aa9c71814a7154cd8d02575a0b5c5e502d517e633585f8a8ab17c4a6652038bf6480a41cc0f728a9193e1a481650656193caf68838a55f011c9575601825e1c82affc0bd035944ae0af912aabfb0fc424a55578d26555aafdc473087557e686994b2abef071c10555f58c3e1a4c869859aabe70d2c33c44cd8092011426655f18c065542af7c719062557b62eb86e6abd7023492e470f8fb61c3aaf4c1272427039490955e7a0ba579611b8312a1e717cc87955d98d325762af1ccf10a5e33eaaf0c0b901c1577e23f862c948b120c2f9862c8ee717cc52246e3806e1dcc9cd46798cf21b8aa75c12d29d557762fd8b7c98b311fc2418c58966b120c59a55db8a6a43aa3dac3e10e3d1c5688888650f6a1c5425285390de6171c2834fa3837e3e8c0eb55d9878213a2aeac2352ba944ae286850f0c9a)) (q (ReplayFast.packedGroup 6 0x278401088c3068a27fc2b18b0713a215a40f28d8d1545230e4f088c31626158c5838665158a544c4ff48c380420d2c4f089d10ac615a40f288c31c3a285458381d313fd2856461856313a22e042b28b85171216947358e4111cb5a5494848c38042159446182f51709230e2b182f506922392010c0211cde230c157836c91cb2ccc50a8b8122ce1ecc5c4880725e9230e01089d11cca230c47282f511c6382a472c65d0bca0cac73288c32c9e058a461c04d009e5a5a010c9d10ac6230c6b4801f00d60084472810b26e935a64618a939526238c50a83331c162cca549c33d0662225c7058a3291872784461865d13c21794549832b1ad20cd45624d698c96174c37389e116252a4e32585d315261b9c5894b8ba69237fa549c9d10cba593c19a81631589278615785650ad2082c4f0836d1c6e07c4b438b8b1cde0ccc5494b8b8aca15a4157820b13c20db471b81f113a2399c17a8b8517160d2c6b94b8b8aca0abc2b4820b13c20db471b856303e235a4a42968693c35a644f08b11171607c42b285631ad219742f2832b13a20d145c28a931b1b0bd40e98e1c971719742f289e106560cbc2b28569055e082c4e885631c620bd41a48345142a2e145c08b8b0466185c129938d0f1527862b28569055e082c4e889e11c6238dc18f81971c6a0dd46ff49e1855e15946c681f113c2058ab4cd6990aca07c44e885e51c820bd48d48b84ad3315942b482af041638bab4bcde1058e38d2b46cb111cb15a1e60081f115891e86343861706ba1e82a6ec5db0bc6119a8cac08101060c226e2cdc51bad27468ca89d1055e537404080830612547e2b1856729be0e9a9a0d3411d314bf697e8e0ca9bb4d544e8519593a24beca6e8705232948a691483e107be3a82914d2291d554d06753858b1c754bf66ff858b1c29492e20c83a6a28f451c67f50c180de4d52757c5690ac60782754c4b309763752749c3db07c23a4a74ac5650ad24c7a747ce8f0ada388a71fc5630ad2492a716cd2308c9363648289e303e2230a4e8c5690ac6492c2e9864b1c5a2744373870493a338b43828e2d29ba158c2b2834b25fa1adc4e88e9509663aaa4e8ce2d06961adc2b1856525fa36342f185d32a3e38fc21e8ea913a23a5c72a84b31c953a5e114943e9c7f48940c392189b1b38b4a6e85630e0a38fc7158d8d218138fe6b089eb13d24d0428a88111a9d38b672e8565055e15a4114820729ba158c7578e971c5a38fc2b68d6917d207c458356399b323852a6ec22d0d6a5a541338e5ca433486472a53c7a6ca37ba860cd6d2d0e2e22705c5e50cba382a748c2af0bca19742b4856711822acc4618351158a43041964d8d8ba64a524e8c5631b1a273c4e88d571022145c6a34d8d9b1a15b42108e249b1b36342128e90a71b1c448bf42e9834a0ba29bec2151c354d2e70d856d1c954cf621783a2a677155c74c52f986825372979c5650ace135c1e352558aca15a499c51ab82c60cb28b9c3eb26a9447e8b9917e9c17058c1954dbb8aca15a499c92549b33382c6fe4d238bc6174cb1c48118ad2159cb46458d8ba6192c36f42af8b1a0bfc40885630aca36642c68d230d6e0abc88f825f1b75447e034807100fa209406e8e550aa63942754c5630aca327464b880d168d36ee8d58e54855f20442c68d230e0a1ad4180826706060bfc17985630aca15a42b395811b76447c9e382af1d5200c472c85a513c536ee691858d0d6e39546dd91aaa433371c25c8e4aa35715547004dbb9a461c142c686b71caa36ec8bec5d30c9606143734ea9924e225c4718e29866645f26ddc58d1a461adc17f8301102201dc6dd82d7057e064c0cc937c9b77194432d85630aca154c72883e509ca4bf42768a731a6234ac4068b649a4716342b185651a4646ac35c83f31b763ab42a98ea89b7716342b2856305fe20446cccd571aba2de44068a889a4720442b185651a46355c9a58d5c9a47163440883011cba489413380d11b32037c6dd8ea9090655622c6c6510c964cec2c68e288c4f194432d865d0cae192c0cd81972339163699d92190aca158c3138835102e1acc2d1938d0ca2176c32e85671a4616ec03a822105da046c09090c727da4bccb2e858c9a47194432e85650ad2020c99e8d23034a4be2691c083267a048499d83e907e648642b28627106a205c35985a30bb6178c23592f30b1b348c6ae858d19995a562b185652d1f01f403d85baa5e739542a38e568c4f158c2d188110ace4bcc9f78626a5e7158c2b28a8d25e635a2313c5e30ba615942f786272d1e10d423986308c4f17bc3138d5d2d27120c31846278bde182c97a862709062a22b47cc9d25ea291ab41c60b260148662b28563267608ac90c9044a6774cec9c686510ac615a42b3864b0d825a0c9a092fb04be386c725856d139e355c28a8d472d1b05a4882551f8ac61594a8f568384be3962b40c34918014cee2b1856926760792af7c7050d794cee2b1856928da158c2b481e10cba4cec328821b05d20bb40cd9391a722380299dd6911cba2c462b1856928d920464088c4f16222e2499d95ef2d02174c3258705068e1b9ab40c6510ac61594325968f044e5a02af7d33b16222e244088c4f0cba192c1a282b6a6775a34588c28916224cecaf79682ad0f074c54b56838ac635b454b81d31c5957be1448b112676158c6b68811189e) (ReplayFast.packedGroup 6 0x393268cc049008e38e2667ca3d191a2cf4644880d1915142e50a8e6b06be142a658cd3d0a3a357a285c50b142932a60419354981b01247358db0969b00dc0198d8092d3010c0528a150aca06e43b087670e6648b4220909b12c243ec01b8e25281a388a4b0c20d0ff63862426c0cb27090e8e01a80371b850d7e2ed85e308ce51aa052ca15014a0e8c1af450ba2e625a21d1d35507460604b4543a380824d54528968a86bf02941d18a15109a142c2b193252182010432885db0bc6196c2f2865d0cae192c3848d9f12c20614313919d1f9636bc196811d023636dc38084710a0200849958d190fc20d7cb258cb092c3367c6d88e8d0082176c2f1865b0bca19746d6832b031e399c0538db308d6431c07e819b1b5e36dc1868501088e3032285c5e30cb6142a426d17312c102961d18a150ac6159c6d093ef22e6029470044e58512427a052d2fb0ca2192c360884d0096159c2b480411c1e02940648d7f012200c40758dd925f638442a9925501a2194432d85650452423c1f18e0d25fa13942628d1c814b2d346fe92551bfe034442692fb1c22230c70a8e0f07be085c01b804b008215a42b380a51afe024401880e301d6376409692af058e448470140a59bfe011c6f58e151c1e0f7c6fe8217006e158c2b38089014a1c6c89893fd074d02966f580891bfe4bec7088139025a380c6ec8e8d0832427c14482ab014a08fc703484d9c2a383c1ef8dc1109a35fc0648e01195204c40998e032c1e3842654cb4d1bfa49546ff80471c2a085c01b80410ac6159c38d9131195237ac92593de995349546ff804b0ad2159c04b938f0062376407192af0596068c704484d8096159c2b48041012200c432d865d28d62134608c70901f921362ed85e30aca04744264b4d9c7e37ea528c5690ace012c0488031149f196c32e8199032a03f21d1c3a3142a4d541f585650882426c71a8e4a904b0b1c93c47e1888214d468c448d9b1e114c6ca43a3942a158c1d1848d264a3832246ca1522e61232384c159270d123650a85630ace4fbc3f080ad0bb6178c2f2865d0ac61594735846b1d3e25a4746841902ee06148be8df51cee0cac384848d19aa300419d8a508e13333c527833b182112361ef80c50b4a1c2424647e18ac64c9474c43a3942a0e8c3f09173104a25860c08968904b55bc8b983ab1ba6178c2ed80ad08d619742b285690c96394499c9341104a39a45888e2505760a445a648258aca25846e98041104a0fb475084b7195137ee97d8dbf8ca2192c3604d4b824e580a39dc77b0e7532fe28084c724b92cce2b1856520891f868b98e0e8e430b5c74a43a3875611cc1e880c5008628542e987e1074625a40bb81811b7e3a34ae793550082158c2b4856700de020c1f783ed006207846fd8df901c637b409984b7042e1c824b4c5e30ac6174c2b39688874737ac4b480c508e6178c2b185d30ace10ec6bf83a3010e109405183ed0e6238443f38553091525a62f185db015a11cc23580410ba6192c0bf86e7197e25a40ac8b32997f38dc6ec817b1b82178c2ed80ad08e611ac06285690ace385c6a58169197e147428f85192516550c2454d4b8bc6176c056846b0aca013c6a589610d664bf265fc17f1c0e256c0b196448fc3178c1d585db015a11cc235865b029e14443f08cbf0a32148c6524cbf8fc2154c32d85e3029e14441d585db015a11cc23585630ad23a4465f8cc32a3e292c5a481e503a64bec7134e918fc2154c2f183ab0bb602b4239846b0ba61454746843b195a02342b185d30ad2192ca8f86df0dce45f40f281871c2237f46e093b10e6e1d0ca2886b71c053a362b18567074d1f862b1856724960f44062848b0fc21ccca064e6b8ac64c92733c5630ace0fac99e4e65a12a3462725cea508923a7271bc04d01e62cca6a5ce0f1c2202b42ed85e3009a01446a58dd908d6453c7064e35889a114c74c40a1a4ca0282718c3e725e5387608887550fee13ca6c6c0c727b1352e328865b009a01442724b9b8bc6174c3258b9a99df33bc6ad8d090a2a352a5cdc181030610f45cd4d69809647b25f9c3f109f52fb607590c697371b9c2324b8b8a964cb2461c04b11852e262b285672cc12cce2b485670076572a58fc5630ad207924e8c0e713a12c4e25f882a954b03040584aa38e061192549c0cb03711e8e39287a305f9288607291a0942b097c72549d1825e0402482c3591549212683690d68adf030c6d342af9bba03ac6e34021855e00841ab8021069e3a42157c2af15660abc481890500420d3c2f2865d235640e2010c2af0ac600845f4884917e615bc2d186650aca2fb4510968317e1212642482af0ade00842b18be90ad22884b2988e51546386a424c56f055e0084482856317d2274432e85690c962884b2982b7163e2a4c8ae456f855e00842b28bed0ac62fa42b785a517e115be15780210ac62fa4746856f17e628844248a151c562a8e0e9834b163d28562b1856903ca0d1c1b6484993a20abc01089050cba192c7418a932d1a0ada2b7c2af0042158c5f485f70cca2854197917f10ae455c867856f039e2a8c157856317d2274432e864b268a212458f4aa3871e0abc2f185d3030e365c21e84271759285615780211206241474183351c162e6a103c5650ad2087410349ff9716380a4f0d64f11c5230e01e85690ace025c07680308043)))) (q (q (q (ReplayFast.packedGroup 6 0x41ec052838f0aca33bc23284191a46431c0288dc500a2029407284bb2572234473b82931c4512360528def1b8e03a425d9270865b1974131832d09e21f8442681850c9615a42b1946d20f645f405288c30a7e12347558dd51c4e39f42b6829326b9230e32d85e30a2202941c785d3086a1192246c5690ac651b4052935f171214fc2468dc326ce375c2598ce2891b02941c785630972123474f8e771c463a3c9bb448d81ca1232426c11b00b602947088dc11b4212e407280c50206383c39f935f17121d2c93f8e0c8fc315a42b1946d014a0e3c325811b0cba05dc0bf8e111b8237f46d08e07057a12e432bc293018a2d64707853f2c7113c6131803b0cb619740258c1109c50cb608d832d1c011236262848c865b098c2f1865b0cba05dc8be851101fa138c1968da7097e03147288e5517121314726432d80be4d7c19644e3807615a42b38d68891b017c05284b909e10cb6052838f1caa371c90c80e52292339c28c8cde84c71234131832d26be2e242718e4d1bba395426280a5071e178c2e9843d0fc1138e27180bf2241138e196853f04c636fa196c263091a0304064811b1c1e36cc72892551c763a846f286510bb6196c2f2865d033a3a24178819505963a942718701065a130c5c883550041098e24680c1019221346d98e511186195c11482628caf194432e864b133a195c2b283e7233e12fc24680c9109a230c72892551c76379473482c70192046c70780c11b66016c328819d032a044c74493a71bee1d3401080e901121d641aa8150933b230c42694dc9187213424680c91ca203046d992551c76012c08d8e0f1bca02fc32885db0cb619742b2864b118601dc1fa83e7268226740ce87091d120bc4a9e82cb0d6e3a9427486f919762f424cec48d0192394492a8e3b1bca02941c785e30ba610e42b185651cd236ec1638be317520e445de48c3a4aa38ec025814b1bca02942b185650ace0f144619119010a39a46dd822304560b1c7128ea7268215b45f148c3802a02f2426c48d01820fc442688c31b4e15bc0a58b1091871234060884d173615bc29f8db907e201445c485650ace0f146db8d9d133a36ec6d482071b4a0b1c46184bf00b61c24a0c8d9e918702942b1803f118623ca4cec4bf0296016c05f80a50bb6158c1149119211e00fc6cd90651b46484c2b68289135e2674184852f2abe00825cdc14b07e22c46328865b09d213ea461c56d1b45213624680c102363684700856f023614fc92a92fd1c2a38346ec80a5071e194432d85630aca384c27484c71a4a2c446cc47fb8bc6174c21e47e1884e12cc62f448d891a363c6bd811b1afe02fc32885db0bc6196c2b285670ff6138c3f083e7078a213423680a5071e178c2e9843d27512136028811b1afe19442ed85e50cba15a42b3819d032a293c05d8d8b065a1c04018917700411fee6ca86510bb6178c32e86570aca159c3258b890796467c6c8846d01060f9c0ce87fb1b26362c6c19373098615341658bc28fc3046c6bf80a5071e194432d865d0c9605d4a9e8b9a891b35ec328865b075621346bc80e51b2a13a426380a506fe0eac08d8d7f0ca2176c32d865d0c960abc2468d77033a0654380953d0fc20082426cd7b1b0202941bf8d7b109a36440628d77118635f40748d95088e0aba426c11b1afe00f4052837f1af6016c02f8d871b0a14fc6cb81751afa03a4088874d0ea21d543e387d50fee0ed42c58d83009e081c10e8fcb1b764fcc1798d93109a13cc2b6952b0a420e5a6c3c11b1afe02941bf83ab1af6194432d865d0c96230c6be80e9055e11046ca84e92a7a02941c785e30ba610f440a85011b2612cc66f4d81898e36521afc22b0076194432d85650ace0d7c9f69081028e138a68ec4c30221346602f805d0fb616ba599c04f040e44646dd42af80b6017c157456f88be15942b394368237097c08d453f87e62cca157c2af02210e9e1bf83b0855f1d443ea83b0823715bc1d380cb1ca2046c025803b0122431c071805b014a0abc25d8dc7266e37bc68c844108be395c726854b0a02131c29f81109a330e9c2b780bf26d50abe2b783a702360434025803b0122431c2f1865b0cba174c32582af1c92068c6f780fd0a22395c2808187020e1b9c7228b55067e33ca157d395055e061c6e342af821a196c32e80ff2ad9046e025803b0122431c328865b0cba192c1578ddd1c6e37bca9e8e571a324ee439f87570a02055408d81a5176e0d447244d19809600ec04890c7055e12ec0524ca9841a085c6544a15a2621d04a3780a2814b285497d80a49953158c2b481e11c35303675582171c4d2fb6a0e871a969b34643908de292d3158c2b285ba92c308b487f484d9b024dbc6c3450b809a2fb2052ca150ac6159c9f78a1522e602921d3c0c71b090e8e09b81291bcd02960528a1526b248a46548eaf0a1621344b083a31b6a368c6068137006e085c03387e71b6632a42b1856726aa01f41f183a70832122c1338d1c8747029450a80410ac6174c2b48567074604dc9bd81291bce03ac02680312b9e0e9a1d1c961014a28546548eaf0a1621349149359008225a41d18e19042e013c3848dec874728546548eaf0746010c052935927f50e8e01b83a3169a05ec6f64961814a142c4268a1519523abc91493591b723aac7158043026e00dc0dc876512c21c7a68ecda70892) (ReplayFast.packedGroup 6 0x3cbc1498fac883b2314405867100e201d4132841d065e0cf4ad888c900e200ec01f807711aa12742418ed7047e3eb220ec8c50bea0cb4119807100ea0994405861b0d9200ec01f804111be3e9c7678fd91c8623640e9856d292e0fe420e88c90c0e10f246cc80b00e201d4132832d118a237c1ad8fd709e20d8c46188d929120d9442648df90160d8c47788df0692230a477cb7b1015237e46285f5065a08cc1ad807100ea0994405861b0d9200ec01f804122ca521c0e987e12c921dfc3c28ec71f560fe436e90470f7e107421e89432bf258da462c07100ea099440584f1065a186c364803b007e01044e488c5124225ec46f8891067a08cc2fd916503a659247638fab1f4e1f8436e841d07f210f44a648c5901613c44e4832d118a237c12c8890918b0cb430d915f112223e4452c3332b7d22662f7835b0c36440c85e90d690172264038803f00ea09944058fb09133202c1b188a511c2226444948a580e201d4132832d21e21ba48af917b06d92266405836313ca0cb430d86c900e200ec0208075046617d40e9826113963fe476e8e5b0ce62204671883312a210744144881807e0104aa885850bda524a405c6e90e091eb689b81b88cc710947f945e984da493a21fc32d0466186c464890723220d84376877e865b10fc2f48363117a22e43068869065a0d1c44f95bf1b0d0cb621f8869117218342f48675007a00fc1969055113656fc44f45e98cea00f401f832f20aa227c1998868887f229444c8363117a13c44588071007a00fc020807504ca21a40e98fab09763c921b1c43f10160d8c1a2832c86c71eb433183630c1a1edc2f4485b807e0104a7e47b780760104a8c84368bd30d8c43585e91b2a217a2f4c3630dd217a444087b7186917a640585e9087d202e21f87ad0cc60d8c2f8880b10b6457c6c0887290b721a4405c3630be2183442d889f067608d48bb880a90b710fc3d6866306c617c4306803f0082216c8af88c516b251f442b891b100e1814a498582887f1eb433188ef087e24bc43746638cc6199c3328ce312ed10fe1b188ef04661eb42f8860d00760104497835b238e0d04a1c957121b2215c239867d11ee10fca6c492f8f5a0d8c2f8860d0076010486e8863100e52ac31648ef86c61834452889b10d2199c34183592ae123ae43490dd10dd1eb66c7835b0f5a0d8c49b88eb04ee45e4b27832f05e624bc3338d2511dd24be1b1860d28ce53ec43748eb91d624dc1b18d8b0cd2147c497852711de360cae3492f8a4e25ba475c9370f5a0d8c49788eb0cce571c197851d22f2360c49f49378f5a0d8c8af896d1192365c42f90b70d0217a449b4d9786c63656388929892db457c1b1896d10be1c442939299119d25b61b190b70d023654293896c9b2b17a43d6c7ad1b1f228429388a49b17149c46747ad86c617c43d68d7d866a0d846be4d87a2be226a6c1c32f007a00ec0c781652435360689391809aff457c4734d7d846e598a4c8c33b10150d8e4bf8363117223e46be884f208e1264ac186811322457c46f8d7f0bd224826bfc36123fd35f61b188f922be237c830889086c722e430d83630d06199cab888909af7114c92f4d798ce616126bbc9c90cae25326b4c12105cd359e44984f11115352e179911e9a4b0d6488d930a99c700fc02086050b0d325688d90ec982318343144be38b462f4630692ee977b01146a54b9ba17a4c2a5bdc34911892d6683086d9067623124d7c9af08792cce2ad913a962317b42fb85f12aa227224ffc423282d27867b882931f1526be203849a933b0ccc997497b868e45e2479c8e304ea2782264c3af0991230e48d84f11245213647984f111fd02c62fb85ff1115028604380c1014202c23f0c55b104e1dfc8c846578c0a195a3dbc8970a66221a371d203066e458a32bc6732aa115be34e867504ea190a278c6772be112361a5832c86bf1edc96d432d8cea09d4ac542f1809e013432f865305e10af60418081072a15ac983810a84c749a41de4207840e40cc2249030840f114c226902e80a7046c052865b0cba158c2b4864b04c6014c6ec818102ee06146de80fd1bc212ec2718d9d040e37746f4946d1bb641ec2b69376840f014c0628de50a7e3772029c263023602fc052838f0bc6196c2b185d30ad2192c15e818102f6061c3738511065a51b40298e0f086a03142108da109c6041c1038c9506be58e2103ce07067e2cec28e8b3680a7046c13182bd030215a42b1832d28da37f40bd8deb01d219742f281870656381c2e9864b0dce014c052838f0aca14fcb1c848d1b4202342788e0d06fe15bc1038dff25fa06fc60083390dc5081e1038e971b7515be2b185650ad2359c99c92fc89e3046c02d8b89097e49d4709448d8ad2158ca3680a5071e060429f96390cba05ec2f281870656381c2e9864b0dce159492a84e30ade4bf40838c0116f60ce46b3432d84c60af408d81811c010af6131811b014a0cb40bb817f1b8212ec700811b1c0e3704052838f0cba158c2b4864b28da13c46fe82bd0cae3682196c32d04c6046c052838f0cb619742b1856901fa138c2468da1018a383c70083f128da14fcb1c80bf04c600ec599811b1b8202942b184bb12f649e488c89fe891b196c32e80fd065a098c01d805b017e178c2b185690c96052c0c2917d0a22230c1f884fb097e1234a36853f1666)) (q (ReplayFast.packedGroup 6 0x12a4a0a43638d221b02175c2e723f60baa196c3f12565098606393de816300d40198eb280ef183c40387dd08f244ca03ac5f52a4101ce682825915d901c611a86e2808304b4088403f890611e4607403d8266130c27991511055002e12792c5001602da01dc015009a455200dc4d7264e00b41e34019846a574c85140178072108c1eb91b2802b00ec00a8675007e010400c889f0036226c00b88b10b0a21a445c91670b621ecc45a88070c16220200bc03b0032227c00d889b002e1994a898868803300641a98017066a08dc00a8675162201dc8bf86d90c72199caf287b3100e25fc4bb86111101006600c803b10e5006601d801500320d4c1ab8d7e803301c400b8341007a00ec00a801900ea01cc48d8665223e0bccb2782750406248430893010b4653541304077802a213c42c84990f820c4c1bb826905e6593a039c233002e0d042ff801500e653ec36c82f3109e593c24c8269062501ce03880170cce19944bb407180e60d4c0384073807e010400a86750b0a168c6718233002e0d042ff803b0d8e2484483861111024c0441986350f02107cb1e4071802a005c1a085ff00e201cca8986d911f2216413a87c1269a593a039c03f0082005433a85850b4618e4af287b322be16c440c88f9121a2752038c03f0082005433a85850b46005c1a08070807b00ec00b80150cea0cb401f80411182249c19a8353112e00f44e7858513d2168c038c61111024c0441986392bcd00f619688c10076249c1a98017066a0054144803d1a9623ca01ec01700760cb449388c1290a240a01dd17b0029005e00a8675007a00fc8b483631246005c1998892802f0d8c491801b11fe01d400c8203117a0cb44f6841d13b653542d8801713c9006e8af8014802f01c403a826506c600548af89cb0bde005c2d18363002a457c47f88bd065a27b400d94bd1066417401d86b510b900ee1b188bd002a00f401f82b522da593a00dc36300e200f4020807712ce261424d89bb08fe3fcc797900909721acc801401786c623fc03a8019040622f419689ed29aa276c2d281f11f7d00561b1801900ea12343c9803b0bfa168c00a88bd13ca254442d89cb1126169412c89db124653549868202802b00ec00a80731252253445085f1091a4a6442b88072aa611fc4a140158bfa168c039848d10b602c400a889110d221e494c8857100e569c4434015891a19a403980151172228c307943908fe22b200ac6c70bfa168c42d80b1091a0d0c00a86110cd21eda00ac2330bfa168c42d801500e6123400b8019003644044e4861d0fc2100497089a48bfb00ec24685fd0cae22448b28d768caf17f401d848d06c6202c4a8889322ca195c4e5480bac5e4a622fec073091a0d8c45e88b9114619a4307930110d1098648f85a5123500ee039803b1146258c308836312ce17f4246929910ae201c316848312b900ee01d88b90c1e12341b188bd0cd211e4a1c88688077098401d480988a63fea130c26108f211dc4db42618c0208cc038807504c218741fd807700e6106424b848d06c600f401f8e531e5e3eb47278295052620a480e883310ae18b436c89e480770d8c448803b112509362f9824d21e656b4418403b88f217cc038807700e6106424b848d007a00fc020866910121b6401d84271f6a0a4c7a1403b807a00ec01f8ebb05263b22404c4790be6187485f407380e61e4e19689e906c627b4460848d2532215c40394730b4600fc02087931af2273a3c9c32d11820d8c4f6929910ae1e14a4388968bf31a2c8714073891a0d8c039807100ea09942fc88bd26620c2447f82f506ae3f341b49463124517e6246833f0d1617e42f8929910b21f043c9837705ea188c99890e3113651e447347938d160d3c9d345f98d16123445c85f928c64c0c49045f9891a0bd499888f8891b0d8c47088d50a46233a20dd2db03a612643c9436380e201d4132848d06c6106c01d803f09e33f8c76e823f1f611236448841b007e21a436b8d6706c600f402085ef1fc63ccc7d89649297a0a4c41a886b100a537c43a85f910f90d8e381836288370d2c20d441d846e595a20dc3630d161c0c33884f100e601d403b841b06d6202437e841c887f1844a6d441d89f640fa20dc3630e061a2c3388075231613c403b85bb06c61c0c8e44363865a270c27889cf118201c403b889722b2106c1b181d311c6537c246917912aa12741b6903913d2120c7f4441b865a225c27889cf11820d2c1a488e304b2249a1b1c32d112e456401f8fa706660cf4493897b11c5081e1038f131e2a111c78842cf859e198414e918c865b0cb420e8237118a0d6c30d8363109a457c20d8d6710d617bc9d283310f66444492b8379100e219444395530aa258da20dc32d083a08dc18588c5101613c430d85f506664e8c973877f10620fe4a509553083611cc437843f129121be01d80410c0e10e2426c41d06160cb4462835b00e201d4132880b09e2186c1b186e9007e01041b68fa91fca21bc41888c31116229442648c38bde15b4a5e486f883a0cb430d9047274623aa20ec32d118a0d6c038807504ca202c30d83630dd200fc020841d12f6457c461887306da239c7d48fe521ba15b4864441d883a0cb4462835b00e201d4132880b0c3621ac43988c9228221bc1a483651fad23263388071007a00fc03b832f2b6221d4443849d0906) (ReplayFast.packedGroup 6 0x1c0c66a40f981f214bc08f85191ae5047e4d080f90a5614bc698852d19ae35c4308882f18020d4c11b81210d3a278c0848b85274a518c3d9849905e61e3c3dd90a5286607a405682ed0cbe13a41dd833106f20a040d9815b0351042613a82ff06960bb415b821b2a1503e64d0852d0a5e042408f86710a5e14b465d84ff19b6233c08f86cf105e305c1a9812112d61a6c01084df06061e2c3de8833214a0de41bb81e90366154417981a90c5a0bb407c815b0bde17cc13f8cd1136e317226fc82f09be305a27fc0ad0a5e14b465d811f105e305c1a9823719b650cc3c5830309bf0ccc52b4303a0ba233c1a982370a5a14bc416953516a653c4296852f0d96141441494df0be6317208fc51919b90426297852b1366268429781190a56047c1dc869b0c42543447089c3010a0c0c539852b0a5e137c11981151a6a184434d84fd09fe267c3f08b6504ea424c08482ed069e073c0f48253230622923f0cd350bea1a6c14487e10b360b9c2d183652cb630ba3f0c6050b2e4ecc94044ff8a5614bc26f85f504660454308869b0d9615ac4e3859b064604245b284ff0fc1042613a81090575271e34d85a30b2e4594176827516c9270e34d81ff0b6a166a4d9c1190a2e31ea494c1131a924f4226fc33d06662d94a188c2e84ab0de48ad882c823f54e4310945b03d2168c08c8d3509be101c470847108ce02b42398255023e08dc36a8c2e823f11cc2d1811f0462095226fc11919d2046428d8c7a84ab184412a90bb0c5d047e23980210bd64a3c30386051a6e34ac69a8a730cca1844a1c41198d361884a869679078248141008221023e254420991cd08e20fcc06981190109047e9029679044208041e0869b0c4254344e184df2bb2047c0a0892913da11c24d0c52f0a562c3434d88eb0c42543457a967907820484100965d12a213a2475c52d0a5e2b822cac59520f10ba64758e2884a302b41bb825105e607a417482ec92fb1b2caf648f58d4219e2122c5f50489236e34586be91670fac24b488d844a0c22312c6250bd5219e1a994d68cf303bca58429790ce25f44d08b1113b2193c6008037052e277c44689d3046a0ccc452860d2b290a5e433897d13422c444ec864f180219e446d8331052e22cc44646799622276447a87030cf10a5e58889d912fa268447a9333138e219c3278c01006e00e401a826d06620a5c3cc915720b2223247ac86712fa268458889d90c9e300401b8035065e0d2c46d888d04da08d412489df11660a5c3cc8785114a274a459cb1113b20bcc17a88f50d2219c438186bd13a646c42d189c72b6622ca124c23504da00cc01b80352cce0d543d987b10f0a1e5c124829b0c6651724bec97d0a2a26ca588c97d111a0d0458888db111a17fc01980372442215c3c28249046208d48d48c00962322342ff8033006e0d0c83088570f0a092411988b2848b00cc01b824494a30cfc19a8b20942b0b1c90a47098412082c041802f0789005600a87088a17005428549ed802a44720b1c01502c5189e00a862693d300547054811802a20424f2c01514a1276e00a953e93ab0054a9b49cf802a51824e5c015281d272600a8cd29387005490b49bb802a586a327c0150c9d26de00a90ca873b00541ce4281802a0a024d6c0152a75144e00a851282d700540b549a5802a52ba4c5c01520cd09ee00a827a930b0054a47497f802a44924bdc015287925de00a944082e300540b8496f802a44624b6c015261d25a600a91d482d300540b44967802a41da4b1c01520e1257600a91f292ab005490e4951802a46624a6c0152335252600a9196928700548ce493f802a3f2a362c0150d8924de00a912c925f005487e4929802a436a493c015218d248e00a9082806300540184085802a0212331c923084e198a491ced708423b4a490c6d12b2d247e1c584b10712119a102c61f0409246e00a83f12225241e095810e920710bc9d748ff883259a247cc35321c123de347960c807b0f7401e48f3818e2852477c0c7171523ae1998e7291cf1b1c86842b980560ae245ec5ef117922e62fd88b8883f4bec20f48e387e625a2470c40726b5001e093800691bf039c9c143a7879e0e9a00dc3e700352366107941091ab030c6e8416f86d205ba1c6c4a90719233e3069630919319d48e842b78cea0ada462c675250d1926324864b0c9a191c15848c38b9a570a460c67f25d922f6305910291730cc4a4148b5a6aa421a458c67520f522b63659510914b17d4121467b8cf640f2451c039277d228600a83f5045644b200bd3b70aa25412003c0e50201001621180070e56028c002800d002d227e1c293ee9137165c8cf45798cea15e23dbc12701ca131c3db9368807b153401e48978d02517a449c0150bca46aa448c9bf0cce25d2445c6712171221e33886e69103220428c9128910325c429189aa88d717442eb846a90fb180c94a4879a3621acc89e48758aa63e72439c9ad0a2a262a15dc675057521be04680c30e7e1d0439987570ec648b40a9852d037121ae09b8555037121a621e843b07d6034c24d485b802a4dfa426c4c727b120660198bec8f6f1ce43ea80b3001a0ec23c9c37f079e0e5a371c21f028a0a841844657844a0ab498391088bfb00cc060870c891b051c085867522120fb435c86a7282a0e14158441f828e0fb427d86b10d4e1ae4a0582b12212))) (q (q (ReplayFast.packedGroup 6 0x2ef40028f5483cb32ec0f28f2d8ad21982795c20d263a36da794c3d707be3fda793c21504323eba792c3751fb53c6e1ba8fe09e33031c2138818873700dc2b683db07353c561ea8dd29e271c7c043872b27813c467ca8bbd1e953c1602480471e993bce02380431de534166828c889df710846444ef78ede075a765c0451d953bc6027821d01093bb62398f9507be0f449de8f9893c3278414782911ee53ba67aa84231ead3b069e8922d1d813b4e241847f12553b3e2a8855920153b2e0218ef09d93021c9db4ebb9e923e3450a8f769d6704c409781271e8d3ac676683751d9d3a9e39f87450e664f44177cef51e1a3bfc77d8f0507b60bba752c3d7072d39de73b8f2e9d433c9c1ba8f289a6b012c69a4e9f9b6e3a7602780849d33401c1ed8ff29d2b3e24748cfe306ea3f52747c7051d1b1a2c9d34e89a022130c7ad4e779f9e3d5c50a8fba9ce73adc76e8ebd1d961adc50a8ecc9cd703040648f08890b3c3c92f8edc89031224242848118ad39a675e8ed91daa131c6b94e679cce031c0658ed69ccf3b0c0648f809ccb3be492f8ec29c1b383477c80c11d85394e0ec82ba9ca33f3c1b98fe89c9b49e47e782c51fd1334e3488cd29c973e1c7a283df177939269d489cb2cfa126a71fcfd306e63fb271dcf4f06e63d4a71cc13502523c6271ac5570a964012715c04b019a0212712cf1b1e5e3bbc4018f309c3b48bc9158f089c2b3cbc2ab8f1e9c271554aae46318c623ec2707c1b91c1b031c0618eb09af73cc475b8eef1af63cb2705cf27293e3caa318d39b1f8118be7ea8f331f8228547ad45bd8c6216f43174e098aae4022701cfd51bff3e241b98fee935f26bc24e4dfd8baa179c21d4dfb97ea28f423f8a34982f4c5c60b8ace9bef01441f180849beb1b4496686f5258137b607080849bd704fc16b81229bd3010c77b4105825e425c0824de787b6374a6f2c0f30245378e06c849c9bb719cc2bf4db19b621caa5b2c0c728112d865b08b649baf135c0a084fa9ba7011401a870d16271d2c58984fa9b8b052c9f24d8f9b1e1cda6e1c6cf08c9370636786d10e0923ae4758afc9b7b0f5c8a142e385c6515a6ddc449281a1cf41d34db98cea0a9c3304db79b6e3edc1098fd29b6f084410c8fbe9b6b0b4cadd4db3a52602aa3c9d2a50f2536c610c9522847708ec0184daf818e012440c4dad805e4c623dbc4530f6d36a61e884470f6d369e12780a09b2b114c6ca4da59b4a10942108ee89b4b40d42138eec9b473c3c22490009b431c0c338868b0dbe174437c4d9f8c46590a6cec6cd046e1844a4a95528e3308d419991670e32229219dc33b046a17fcb2f83129b3728dc2768a3892ab052406e885a870f0e1c4aa4991846a26426ccc6752b25365e2ff966493db012c4f64d9581821eda0e5c1cb0cc10b561e882d493bf03a41ee89de9b1f086401a81312539362e224940d0e7a0eca6c3c0352509360e06c83eb27cd36061f9849a9aff0f5ca7f848a8fb31f643984d798af60c8a6bbc0cb084a23bc3b087630e9644c493993609ae703949b04d67829613ea44bc26d066219a444b425586a60cc412a4d4b8ac6161ca92802b038a48f26a4d19f14da0f1a529c47714a52f1e341867f0d022f1a5fac48317e934de1ee84f49a6b03440424d318af64ba2695d313036206ac06780849a0b16946454cdd8c4229da662c04f0442021265dc1c503c9106e19b841a95bb1844307860b15b92d8e2eb85d1009601442384b6196c614bc2998b6096c72d9c29c8b6296cb2de45b7852b16c930be335866f1701305e57f847915b52fd623c8a4c847f08fc2b689f8951b2a2c9048c40951700fc5fe847f17e901ce5af8a6700e63092540d389271529de34685b12bad28fe65d8a3e94db00b4017828694bf14bc29d8a4c947f39946628d40945b28b42b68f3e945b3d04148901a868f19d413b834728592836303888a93f327e45458cdd13f22a2c52f852725c228fa4fcca8113f230bc53b49f9982e2a346828349145a0d541a58a0d150227e4ad08a6c9a0b341451f8d1d8ce256c2682ca5f0a422a02671c27903c1337653b851d14bd335e253892099a719d417f86bc982f305c5404c3586924aea4fcc6810a661bbc42f905d274a27e24eac26d06620c4a20ac41513a9305e65a8703182e2a2a617c51514bd305e2918a5e97e300ac258432780f20c220b3c28502ce0c9a5f6cbf1175a120c5f04b8b8be65a4a5c2c203043e088435e4b7b8c1a08d41aa8333274613fc9298831299d2d66337826d296d004600881f696a702048ec4b11844e08b415d4b0d8c0218b257ac26d16652bbe15481de95c302240a84a7381ca4e0a537c0c126f1295e09683d3098a13ca4f1c5f3100e533c40749df825a38724ecc0c927bd274e381908c938f03a40a949c3809e07044c249b38ac619cc33042518d0219fc41782512b0234ba128c67f0d0220bc1b289c3136609f433e863314de471c42b88590f1e1f040ae8aef21ce06cc12881ac93870d0453749b78ef24dc24d9c6810cfe20bc1ad8aee934309d415b499f828e4f92467c0e91a39211e0609505154920b634685b10fc319cc35e469d87ca117c42344ff846a1834aca94a0823f0d4c08f44df846e0cd430885f129b21ecc42b95e5060718e4b2c411f866a550207cc0f9023e187caaf411f81f214b499896230a32) (ReplayFast.packedGroup 6 0x59ec95390730d661adc24e84192cfa262c7129325054625dc1258e0d1ce63c4c753925f000e3bba101c6750c4611a42368e4500a20e2c4bd907e814f3a340024095851a001431186d1040e1c0c101809501b20fc424e967b0d6e3a3c27d80a708621a8435583690282051c21581a901fa062c32f8461069a478415d4203800a0a343118a21247e101cb3a92d1000a0a3436893310c46288491f840708ce080c0a0891f0245080e002828d0e06081c0c581ab06d20d3433a82890dea188c510923f080e59d423384190176012c9988441254e1acc35b8e2504f225dc10183811c72097c4128e771c6a3a643b5482584be3c7c75d84bb1049288610386d103522884234891f9c624fda146cdf5028e2fcc00293311bea3bb4381828d29e6063431186d1035206ac02580bb0dea0da41a68675020e0a94493891f0cc1389636882bb2bea467a6fac28d031136de21b929b080e0fb445a838108cd200e2128ebe8903101c303843a885706a402580bb01fa1984a2685ea851b0014103cd6720e61a847ba4205854a1982002d2a720e600140a38207213e03acae68eb3259a42c4763820523ee009c0c1817d2bfd081e8398005133e1c0cb3b820702f610dc7db4207800a081ca3581810351081eb3d9073000a267c3819677051a02f40138437040d0a3614692a720e600140a389cb133e1c0cb3b82670dd206a41b481831e4610dc545866310060cd4a64428da0e600144cf87030d4259dc38085d10bbe10d4058c50f08c9001600290731c4a0684058809302fe1a84a3586b7032e1bdc6fa86b32cee4a9c133967b0da20dac1b480151f4e08241e48db71e0a0a3476b8e1d1c723c6c75083df09010a3670e8e4b051a478421540b18d6e41cc0028e25032e59dc95382671cce37d420c87030d421acc1b581a306d205640ad8fa704120f246db8f0501623d9476b8e391e363a841ef80351d621c7c9fd872b0aa2505c78540b187923c1483992a704ce36dc71c96771cce59ec1a684370512262c1f680b1074a00bc0f08eb51cee38d47d793fa9ecb3c7c7bd80b1051e3de2712cdf50d4241ccb3b92a72cf61c042e885df1c4a0504a1280849c4b41ccb3b80051bea1a843808e252aed02c671c8db701623e02712c5df0ba205dc6e284389beb3efc0024d87812602aa002cd87000a1aac83996771c4a37d47b1d2fb19c5389635986b70d421aac38180051b0e1bdc71295691ec5120671a84809ec71acc35b86a10d561c0c0028d870dee38940c44ef3817a06a2206c437005210348eb4e25a0e64a9c3748dc51ace06740cd950307ce438c1339677086e06141928f651ed1361e00296130bbe17448399677255210d4a358dc50359120601a93fa800b41cc38186a10d6e1accb3d8fcf0dee00140558027040f26142324005a0e64a9c13396770dd206240c781b31b8a359c0ce819b079a0f9c8dd955f21c608241a682891ed23bcc6db8481151a3d8c3318e251ce604c40028d87097626741038b9c9f9f1c0c88684649f97155ca944fbf8e063ede0af84648163399c0588fb68137103404d4a21835228840d648f391e6501a404c8091e11338e2e985e308690c966718f9e84770c940b3823a99c7338c15a40fd8cba196c07e4eed81d65732510c14125990a366db8e391e3e38747c08eed051a00d45104fb79dda288678f8f45008a28826f4c0451bd1392e78f8e4b09763df27dac3ed070a50527d7c3d107be3ffa7d5c1411bc93e9e8dd955729aa0f0c01782029d8f07041024eb79ce63adc76382911d993e9625d8ff29f3b59dc21c4f999d9610da7cacf271f4a085c7e94f179b323c5a7a0cf410cba176ca9e831f2c253d0636886611e820c84a5696129f1b08ac69a4f11a59258b276bcf111f01365674c8cc7a00a3cbc7848ed71ff636547ab4c5998b2331c62c847919113c6e78d8fd29d67557c0914e399c723aca1e4c3e7079137d60a08df49f173fac1b98f849463486c1988c49284e28c27a5cf4b20753d0e5ef847f176923c60f293c5136523b6478847f11d935263688d491e8659f49d44f699ed23c240468f8a9ecb38947b1880324360a3c5a8847f16ed200e7ef8f6510063c027c5ce251ed23fec7ab8fcf200a04c465f4f7785ea0d5c7e64f75810601bc4dd819d274d0bae1b582ea9ec73f447b188031dfd3dce59a8a8d04aa305a791cff31ff63c248028ed71e43114ca274e519ca23e0278ed4a9201d278616f81c904150a364f08f1d1e420a347914f7182423d1a3b9c5f10bea1dca796c6692cb13bf6024804700863bf275cc035007200cc75c4f1783be4a247964de9809237a2759ceb31e2e04ac7904f5597ea285a59ad21f08fe2cd27a7c20d041236da7a6c129026a3d3a75ac035006e00cc75a4f299fee3ca476d4f4ba9aa41fc7a4c1c905b60a1a765c3f1135d391623483e71e8536160528d851c8a396411f8e1a8d2f3b2c7bc42eb8d2e0baa07ec0fd124d3d1e2b3916e9e4b0dac0d748259ef23d147ba88251e3d392e7258f1e9de701147794f119e4a3f3a725d0911c963c427a1c62308da11a420783c69e0b01147824e4d9c9a3d5a71cc12f1c713d0636886f506361982794d44f1e193c4e75e8f55289e3bd2765cec31efa3d147c38ecb1df200cc09583db1e253a667948e989e7f3cfc7fb83cf1ffd3cfe1ed83d51fe13c9e7958f26800b)) (q (ReplayFast.packedGroup 6 0x3fd410c8de6813338e435086b30d56124c20c9677017e01e41f892b1254212fc38296910d9e181c75e8d7b01323c746e9854b1c1e1d843b1874b226235cc3178e689ba73ff47e88f5907aa3c9c6e94ebd89a219847a491c125024c9421e92a30b3611621e4cf871e3e3d140728f851efe0f242638e0d055e4d0c1bf8f7c938f02344e3447d88fa4fea6dbcdb70a2a148c57d4db795ee147458045d5a9964aa42ea8db685533e2470482a88133383404c8f271cca1ede6f48d7b006a1edc7858f071e1a152c1ea93fa8f6f497c76c8ebd1db63b541ea87b69d8b46b41a64eb19eda3ccc80093a11ff13a368048f6d1f123ccc70480e701964e62549c5571525316620394c308cd10268d883ed08125552516c437040e198c59a8a8d18b22b74a458549147926ce59a8c59136628b47d44e7387be16ba726cf851f023b0cb368ef89c4b0d6c1aa8ab49b8b3e2c7e84dbda16e42f46084d878ace15942f185db2c55331e7268f2e97db324463e853918e12d065a08ee708423baa5a0c425084e40ca56ecadd1ff90b760d681a905ba0db256ecfd11ed63cc47fa813127412856280854918fa30c453a95af16f63502105d0d3041609e415b49b393660d541ac8b8c93672fb41a88c068163088c0584815967e16945a047e1884210947628edf06e63b9204dcecb0bb2026a3b9c36d2c3a08f237ccc310a3e310a246c0dd27510c96969862c83cf17bc2fa89f881630c940f34005800a217405843a5830e3a5207bd6231dd903d66de8e73296200b41d240b184be03d400296231dda02c4a35818102f606a2058c00501ea588c776814701ee02c424686b90df205f474a448d800a445c36885db01ea1a2cb118eed01ee02c43b9817d01da17440a3810b0cea1af424691091bb613c424789f88ee7051c37cc1a9254227b2058c0050162445a140c3f509f502c695485d12c220a0495485df016103de07b810181ba59da07bc005222e4aa48f785df2842174414640f58df204040a080050da21a2c8f7885d222e4b3401680f701ea26cca5f8ec729851be6080800523de445c0d085d10bbe5844058410184be04021d7c17f1d290406002810110ba1dcc00286f902022174a3581a9075e1ae4b1191c902fe4a9c1048a14875f001437c810110ba51ac0d491170ba21a2c1d794c32c220fb427d814d0d7a19d474646f9800a04041d7885d0df21dce1f892b08cf7031478743af800a04041d7885d28d50ebe08083af20e6361c0d443af800a47bc88b81970bbe3bba15ac15902b6262c0ae834c85533d6c9e68f32853f03248044207a00e331c1ea8ffa8203001488b820710ba3714103810103210a060af828c82031b443458005222e17442ed8e2505520a7c12f867523de0ebc144885d102a065c76e8f331eda040427e82808203039c044825f02a61d6c3ae87430e5a001c080805b1dd24f7a14fc6b907da472caaa829f25010aa600291171c4a081c3458675056a482c86991ef0bb60ebc12f8a14853b19d435c830505523ed414e462fa82e3bd22ddcd99070a1f82103c0051c4a1a2c8f791170bb619d41d7820725460fb414491c9254e13ec0a696230412097c31743af8da20504766420784be081c35c83ae840f00143458e250cea1af41fa85a31dfe0d2c1a2832f222e17448f7834f10ba472495390730b763edcb1184930ee6097c8e481a91de602b4014867b039e402456e8a8b182e3ac41038d1b04de1e2c7aa878104853bfe00291170bbe05e4777c50f05010b5622382d49d9b4b049664eb58be242fcb2c47e1a97e49f43f04e25800a445c7128eb510ba37166e281909c4b001488b85d11d6a58448f7885d1b8a38940c443c987920f547bf4ec7a0e659da6e2c5df0ba241cc6e28f9c942b3f8c7998fd5051e285275ac005222e1744b088ec7000a47bc75a81911c4b0c7c1a643c99f0a3dfc77c8f1f0f6e3d121d7c005239221741e4868b1c4a32d41d74ec7800a3ad40cb91ee9d7f04bc09a8f389d6b001488b85df1d6a193428882809d6b3ad40c44ebb88a63c2275ac00523de052c34592a71ace0fd435e836b06113ace80c8d1a9d632a2c11b8c16854f0a9c11392889d4f053427d4ea18a4a145c57d4e9996022bdc28f8ace9d1b05fc7c48e092ae63f8a73bc385096139ce3398605250203bc88486bc91e323c4a0a4e45a2725032204c4370c0e46c421d8409074928567e08f5b142a3f5271fccef1c6338c480946f98d163714a6186f887170e2c7e04e358c96197432d89429c633f042c590009c5308447e24e2587da0ea427d8673224537ee17a94629beb08bc0424dbd8cea0aac35e4d498ce228861a58678875f124c3318c5718e2322c1d79000923f3ccc25d8ff8904b497c787448fac92404a14ec6610d7a0a748c5442b95162cd462c8e291bf50e2e0238eb91dba3fe47ea8f6d042236f2146d61108c90a066d08464840f305c545924d2bc9080e36282810d7a331417640a78cbe0bb204ccecd24be3bfa04ace3f0aae53da002c099028e2fcc04c8147012a03b4085815f000a188c10181a32c2502668398095000a4cc431186d1014e081c0ae86f5034605fc6c39189091e10bc218967d254e1acc35b8b890d5615fc94f83250132166c6a44207814e097c04a81a30dea057c0ad815d02b21c0c002820726623eac2208191069a0a2433a820307e2) (q (ReplayFast.packedGroup 6 0x1e143df8378850f13a432f8fb506da4ecc17640a7855201e40ab8101014e06741ce8695050d0e7615480a7019e06640ce810103661c14b4886dd111613dc350839d1ee60e0c254cf2f1f4a331a1cec40d0179029e15481011b821acc355807902ae029c1ce804d02421364269811d127e19840e482878e024aa455141c98e0a5a4436e888b09ee4f1414389cf039208ba1cec0a700f206c2053c2a902021acc03c81570336029c38286950dee438c27b8465086e10341e2834d073a10eea5f9325095213a21e2c88112ea26fc28e899a814f368436e80790552052c35981010336370435584f70d42222cb4881bd014e0e0c43c83c500a213444e58e350cc2079416dc22f05b60db21e2c6b32d220d3c5164383a3964fa427440a789ee10dc954843b070652fca0a8a7727660f1405384e8855301e40c441c388be1184274831d0cbe1dca03cc17f02be05f40e1819500f2067c2d380b9055216a22bec6472ad50aa62be82a88b53119403c81c3033e169c05c804b0baa117c2ea83f102ba13e4347808509d2193432f86bd16223b122d3c1c3032a01e40cf80950b4e0aa62048e67123e0aa22d3c1c300f2119404a8097033e012c0ae8dfd086e3d8c1a6868f0b760aec32f926112ed070e0af81c28b030fc424e8607135d15f68d883f1093a416c30386470c9a26bc242d32509d1070e0bf807903861214347904b236258448d685d10bae11b4238928f07825a3a242c465077f11041c3c4190909070e03c81c3070e135c0bf83bf0812369413f43bf84fe1064232438782f205fc0be8079040f12fc10342e78d1e193482684e885471b3c82596110ba61a9213fd0091b46121211ed011256a1212103d0111eb63b747998f891ae644d447741fb9fde3d6c1628fd4838701e4b3b80dd038607160d08e02838701e424991ad2cee03740be84bf02c60c7c0d74163869a0a247ad95e91e650256069967680f301e40d180950d2a4e9c380959928d617442ef8869154505667da89510386118204ac7050dba1b3c35084f90d6613dc3558079033e06540be8e39012e068c025815902fe057400a81fb1cce071422080b90baa02140b191cb1c9639443f0809482c7067c27483bb02c5071673386ab2d221c1436e86cf0d4213e435984f7097e071432f84d10f5e169c7288dc50aae38ec5408d771da1071602584e90cc207144d28287070e0b9c8448624838b00bc13f81c5282a160421b8e510fc226ca0fdc04b002a057404b819f01a659dc4d78461054608f40e18fb480f305e40be815f0d1e1aac03c81fb08d213441dd84f9040d086e2f185db08d9081e6e086ab08d201441f386b302fe058c6f641fb82fe01e435980e1040e13e427b821b1b82068418f815b077e197c2be82ed009e02140fd89508afb2a8c1b643c99e563e521dfc1a1063e469427482a3002a02143308163077e0f241b582db04ea1c14117913d19750f265368d990e1208ba103c17f09f21acc27b8079043637040d080e1255210dc151849f0cbe12a42688fb5297e16642be820720420bb2103c6b303420c7c1a7814f065e0db438182b52326249410388ed23be09bc3d88e4d19de155c44891e68547469427480850702058a10dc21b09b206ba10dc6ab09f21acc27b807902fe03840d7804d0242134c00a8085043616a4368903b12420f244f082a3045d16a6b488dc3079305747b88162843705740bf92a91bfa584c33081632d2229b20b1c06d02b2056c00a80310cc207240e2822e81e71a8427c83f1092239244e5808509d2013c053c0a706d9024e0bf89ae80f301e4079831f07e21aac27c80930e06058c24e8e4900da59f426883bb02b2056c00a8031124209e41a6416389221192049c6a10d661aac03c80f303420c7c38286dd02c601b41e483f100f601b4274865f06da0bb410d81fb1f6a254404989ae82c701e407987050d5606840b1805107930eec26887050d9e0c7c0ad8015064327241b641638d66481435084f909d205fc22083c91bd238e41f88e0d02c6472c75c913d1e7e18bc794854b27f616a42d68d5082c7110420c84911d3e1eda079c44107e2529c9ee81af22a61aac090811709b2134c359920501e6127403d8f4f0412378ca5384650d2e1b3c19081630cc11a5e7068efd1c161a5c77c8ec31f0e3de47bf8d8f27a11a5e01a812f1b8a152c54093fb1fda0f547f340f381e61244203808508e217742ed86610642278411782a32789169e71c90911f0e3d1478f8f151efd026647585350a5e2b6203cd67700d200540ad815d02b2124c1f892b100f2169c0d0809885df29fc28a8a6681331acc84886ab09261064b3b80bf00d20fc4958869705de426c99284d10132262c7a545a78832454c177cef91f0a3dfc2298e6480f359dc0ae8493083202fc1f892b1254201e40d7915302421acc25f8d7b006a04bc6e2854b1c1e1d843b187650eea44c41778a810dd21c0c81d8545041233bc7a78f1d1dfa169c38f42ef9da2505c78140998d421acc355849307e24ac495087052d221b3c3038ebc80f3068471c967700d200540ae81590d421acc3558493083202fc03c83f125624a8404c86d11e4a1c0c15a82ef1bd213a46bd9557095200d47a794bf1e7e18bc6e9c54b27f50bbe26893250cc23c5c317854b1c1e1d8c3b3913105de505c8da8eb68c5f3f447ac900f1e62) (ReplayFast.packedGroup 6 0x10dc95480850b36089471f8381282903d603c86b71dba02240738e6b0812198c9ef872701e71d5c070c1530173140480840a980f21adc27b8185288a0efc080409b813601e40a684f70d6e39740bf95a1035a02e423283c501520214182834d0daa0c6c07040b9835a1adc36796110ba243d40d480b911ed038647b81a88137062404d80e11c3a01e40a684f70d6e1a9c4918e5d1e663e24097815f02ba03cc8a980f508ca0f1421b8dfd0d8a0a741a640f59dfa1ae435b86b105e646c420486df235a0d2c235842b26123eec7f98fad0cc6401c91884bb073503ce0ae815f00f21ae435381a101e611941e28437056a10ea079c07909ee1ac435c86b705e646c420486df235a0d2c2e885d721ea11b41b6842b0d8a01446ca409b80f20fc435b86a70d62026c6f18429256242340bf81ad0352134c26b81b101e5026e03c809b0d6e06240af80f522a6119420c823c81eb06240d080790d6e081a053cdb715ca2bac28c8ae281371ac435c86a70d6e0fc4367858d0dbe46b42e885d7093a124c03d847109a20b3c8a940798136061c04d818501ea029c04d8079023a3e240ab92cb013a40447998f6d1d1a382428084bd1b6e4be469f411d80f213dc053809b2686378c95881ab08be106408e41ab89ee026c6f180a700f206a426b8419268604767c48ebf1d6103d605380f521ea1744b0840f581360614053809b235a48fc3478079035a06a426980b90545029e04d8187013606ac91f86ab0d1e026c0d58091009604740538f6301ea51ac2038d9f2c5a4c0c26881dd124106ae08e80a70136061403c8157035a06a408b8dc10e0a1aac35984f706d2119426b955709a613640268f63124227841a680a91b3237d208ec09b07e24ac46f18429014e061403c84f90d1e03d498193a7023a012c22f80911c560694274834d0cbe394c4a8411d8c4606a426b847081eb1c14053c70300f2026c0c280a70db61b7435980f5247e0d2c08e809b247e3d8c34786cf00f2135c26881ab0cc20c6c0e18435080e51aa0e1c09100960e04190411d823a3164a35411d8d1e13dc367834903860484269811d1e8e23c20e1c287035503d604d818500f206b40d4812106920db2053c09b030a026c9a183f11bc610a4958838d0db61b743678079014e013426c84d309ae047438180f3035a0244271803103961182079c1a5017211c42ed8660814f026c0c38079035206ac04883f12562012c07e86dd0d9e1a3c38181c2813703cc03c815708ca1a3c053809b0b1a03d2053c09b03061b6c04d86b3014e399c347815925f60d2c1e4909f014a00e47008e3d1e9a395c2a593fb008a37720acc6cf144103d63678d4881e7029c04d8079086e4a6c6fe83ed26aa103434781831cce056402581e501ea1abc0e486790cbe134c4a8889f056603cc0e6882d04120b047c4900920223db47ad8549273907961f693550d661aac47a82b3054a5a447da892082b310dc1f69355030605640d441c98d5e0722053c09b00f20fc40539445275201a406981a901d624fc0ac41b18bba179c238415989b2427c33a834b0362081205cc31b05b9029e04d807907e2051c34780a70306056410281e50096025405c845b08be27b484680bb01e613a40d5838d0c9a19641018679068a0db2102d09f09a619d41528e610cc1079603c809b030606a20e4c6a5054a19e20acc09b028e01e40ac868f0d561acc0c181b113da025490280bb08be012c2398157065e1c1474786d1069e0694274865b095623d44c582b3045e07a40f38cef2596182c316883310621c443c488211b6e07248bf8aea83631c1436881a9009a03ac84f84d3127e08120acc6cf0d1e3524053d2fb0ff5026e0ac807902ae119427c84f70362029c04d8079086e0aa40ce819901e634aa0d8c15900f2055c232868f09ee0564053809b00f2055c0c4843708320f144e781b1264a09fa0d8c6730b721af20acc0790136029c0c484f70d1e412c0a58409037a331479990091faa04c41c540a7813601e41f880a703624c4c0c4814b01ba02149d4868f02b2066405d845f01e613a47cc864d0cbe25442ec86bd198a089c0e641c99b6e2b9a0d8c07902b206740c44159813601e40538441031203741c393a881e71a3c17386bd0b72227c24240a78202062204dc07905521aac053809b0baa370407993dd1d1e4c4c36e84f70d4205640cc80bb070603f4445866303621344b0f84628363055c274865f0f5e2b742548a150a922a047b3415988d2135c0d840f38552026c6e080a70baa1acc3558079033a066c234805109a213549f48943063603cc38286f708da25ec1a640f3833a11a40288dc10d56066c4a1831b07ce086c381887901e6079416d89ce81e7561c1b6409b814e0aa435986ab00f20374350809b009606740cc80bb08be3a3c07e84e90d9e1b740ac858081370aa40a583f10d42037424680a70d661aac03c80f30da24e9c37b90e31b423924b3e819b00da13441dd89430392026c0eec97706990726992941503ba0d32079c2a907e21a8406e80a70d661aac03c832f0e0a5a4436786dd0b024d54079931303620484269811d03921982079c3f10e0a222c06e85810d9e1a8424686b3240a06cc0cd80f300da0a1c26883bb264a1174a598943116a073c118834f05da0de43de87bb20ba411cabc8c0121ae28ca176c5f50486)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x28e203bc33313f2156c19883550d921a0429986ef10c21fa42dd8077094219ac2658841021a09bc0408521142d01de29983550d021bbc43188070666298c51b815f25ba53cc28885a51492194c03b8a608b77281c2908a028b532c942908b208b4f057c8374581ad1e4a3a040c27505fe47dc34895b480fb01f4040810b129112ae19e8333164d12a6255896909521604255459b8cce59622c0c70502be53cc0c6809d0b0248e47c992e1205204dc249902507ba032c9fa87ad0eca1fc42748493204a2a3481495c106aa1a0485a885f0e2234dc33385272cb232322c0cc431ac6357c91c84ff150d13a604d8d60897b29941998c2288c311846704387860e0e1a242c4e9097911de24284768a8315547ee44f982be143a27bc5550aae0dd480f44bd897a21d47d044e98a8e152c2a48f9a897b15542ab9036895712ac38284b584be3f8a255c4ab0e0a12a46908d3f1ac6357c306917510c6201c2328d63150e55cc5e886750b461b0c35d8305060e1a346ad85a51aaa18141cf9281010a0ab4ae844ab86824b2a254c70504be3e242aa900c891b44bc61c44858a8e152c7c744779f221554813446d81865414916433b88c60cec6908c431ac60d5467e870523f240a45ef84b504de52da19dd14708d60cec689863719d6199c41e8bcd0e0a47e219dc51d19c20d5429c90cd10be4174388833b259511ae618851d1839118eab28c431862147419a8c1c88c3225c5ab445d88ba0b6e29182da88bb327c2908d0c873702941cd88a31c450baeaaf81210c3e0baa22dcca108ee336a213c0a5084e10846c8443b8df22ff221ac0d91b6510ae7508acd0a322b4a1c8c97513620e444a344298a2a1484641441ba22250aa207c04b00a211a2206cc2108132ba46809485177d0b3e2068409059e0d2403c8cfb083632c2206c409059e01e46208cfb081e1c0c206959d1a791036251832f081a19bc1a58b74881f102403c8cfb059e357c28e840f1a7910368468cc90d9a588c37e91c915fe2f741a78d59046e428c0f8826f0d0e16fc3894409881a0d2420682cf00f2106c20482a98552343220dc68f094e566c3558f40881b0b3c6d0840c882b145461b440d8d1e01e420a8d0d13020aa4253840d069910561678409081f0d340b1c15f02c5103620a9042881301e415c42e786d60b9a1e4c0ad0366552a15cc52305710efe3348b56863f06bc18f81a887771b2433f91af220d0e7611a8a5c87170d4caf24387860a0212173c12125ad0b3e03c82cf069256841c342db8a4a31a2167c2cf0d665a441ce42cf87160eecad08079059e33ec634851719e10b3e03c834b077e19c434782cf05ce30dc6418a7b16d60d54300966704da106c8888d4310ca435c16d42e78ce20d2c2518515188232345ba8a8506aa0ff4136866f0c0208d420d88c11aa60b6e66e92ce859f01e419782e7186e320c53d8b6b19820b3c16d42e780f20cbc1738515188232346648b75150a0b6e1aa82da877f343c65085211ac10eee23284a70d1e057c827944b082a0d321c5c38b0d661c14b488349073b568403c839d1a1e33ecaf18c2114c62d6c1aa96672222219486b90eb16124814655439d80f20cbc1c6839d188234f45428b7506aa128c136866f2cce1914888867f10ca4b3c9028cc905ce43aa1cec0790a2a30dc53d8b6b06aa599c888886521ae2c249028cc1059e43aa1c6cd610a2a353a1c5d481235a01e41c3c2dd070e0aa467d43878a3a0c862918d3c85db0d541ad8ac085cf0b9c297853b19910b9e6b0852d19b50b3e6a782cf1a790b766af82b91a190b6e30c8601046a4b6c90091110c76468a167c53519810ae628a8d4c8553146467841e59382244c44281e511a5026e154809b08fe317203cc25f00f10ad604c8ada8553120c04d42a587a2362a151c08d002d0a761bf83cf07690a1e2a881b884ff1f3c1da42498ec21d8c3a5913124e6044211ec0e926c108be044925c8417204423240178196005a104c19d0c4d02a609780a8840f47741054205826e233a101c5f316f5079619e824883bb010c2fe41cb841e499a0e4c3450571070e1128aee835719744494163acfe276a0acc40f0719047630894d881eb19dc8ed40f18b8e230a05dc0c7103102a606395068137333423c8c90812b369c7f74091a0ca119203cc09100f2061c0be815705561adc35386b1012a397433c81591bfa119204ac09100f20aaca5880f1213e1a9c04d809508be13a204dc09100f20aac84f818302fa06a2048c09100f2026c067819502ae06640ce81850096053425f84f70d6e1a9c04286fd060a02a47b68f331dba404407380890a02054c3ad875d0e9e1cb441580bb08ca3d8420c89d8817746b41a48a151ead02a627b8199032a012ca22809508be02ec274895121563b12048c0a90136012c03c814d05e612fc19784f72b4203d47c4811d02fe02440668e2b1eda02ac3628305235a0d3418590110a9614040aa8bcd0ebe34943dc8540823b3e24799812f009612fc733818902ba068c0cf90110dfa152c0dc87610e9620ac08e834b02c504761a682f3236246b408e86c515023d4a08ed5e108563d5a07ad5a100f21ae427b80a90136053404a80d308be4ea49028923235a38fa054c6b700f1026e03c809b030a053427b86b70d4e1ae435880a91e6605e4ad081bd1eda248c07a8465078a) (ReplayFast.packedGroup 6 0x6442b186510c961aec2e996110ad238dc4a996530cba41f4ab949a58ba65844052838f0bc6158c0bf843d12f30e4410549539b9a254c0728de08387062c317807d0d6a00842b481c31d2e3804052838f0ac6046c2aa8c0d1baa37e47558e270976039c749856d12f25802317c1890c961944317894292a312cc84e494392860292010c0a5071e338c9a3802112a2109c7548c6292a302942b183911022174c0bf858d910e1192010d105014a0e3c67185d3031211942c68703111648fc4a881a905a600824a8d56712a1262e052838f0ba615a411291f09313046c700431f863e02924c0d21b2482490a231c053014a0e3c7418dcd1c4237842318217177925ee32e907d0ac6486c518924292a7029473e914b1b99250e72a93c71b8d0e8e1d18942804300841b6871512a302947458dcf26ca37ca4a4d37d1c81250e708812d1bb124fe0378069093924867128ad506a6301a18fc3cf07b23a6a03cc079000902f605e831e92271a3c33886e5059e1afa483c9072011095e30d8256920f40047878ff91b763db215ac2191c51026615a809915ee14ec581462fa44a18bc854490589aa45c247ac0d311e923de2a68f8291eb117c46948f1889a111c78348ed97b62f7444c8bd891d716c46ed471586aa1c52274c55913bd026e04d84e891a70f9424d48cfa6363c02461cb3523e90c9e03d83268dff3a3c37f48858d0e185c44248c186b621e4824957c89931a14264441b8836314c2418cb6883711fc907436186c2106caf248b58ada16ba31bc3f50c6d0e7e33985b7073d225e1ad957d214242b2449c1e929751e7617a835703e20ddc3ce916091230d6c1ac8aaa910b07c41ab826b05ea0b32312c6730c4921e61ad837890eb0324a5a48698bea08cc1234819846a08dc4fd46978d020d54a66869710bd0eee2ae83ba8fc30d545ac47b7a5ce18b404e83f92bf516d6b0295528b6708dc1b09252877318841dc85b3244d07fe34685b503fd1dce11b835328651d7e09f92c28e2b0d6c482471389421b34136866f246d1c263d9838a888b1114a194701839e0ada26fc35309bd1be641a94bc8c57111431546eb96ce2f3436ac2f528d11b0e20e8cf88d571884a5c46a785ea55ea178ca7529122f320b5c36502d60584178896c8d43318c8798ca68d2f12842ee46598b4652f21dfc667077d191e346867325c5177633785dc8c771a2413788408a6f14dc66445db8d022f0a238c5db171211c20ffc1ff277518de32686530d79118668f8cc918822f7457f86151ab10ae62a3846085530ae4154462f84561b02313cbf70a4a308a312cdad1a9518661f591ca8bfb171c4c485c70a42254a2f3c691050917561f78cc48b8f148c29289328b7f039ca1195008a833f8c1b88fee8a2303044e3930524590b161628906895357043754477947a2fd454244639e7a12cc25b8f3a88c3402c2aa8f8488b7181caa4443588161044249433b8d521a7c330409b8136116a142c67525bd09f680b8fc3058e3d7a0eccbcb09da2f0203bc1d9056d009601289e900ee09f4012864b0ba61b9c01080a508c639f419d84b319fa118460e427d804a192c2e986e70e0a01f675685551c2d0096254802500ee221c303843500fa221c30385ed0bb21b3c288815d20a60cac0c5834f0caa197c13e82850562546c2d18dbd0d021a0c5e1407d910e181c03e84359a8233fc28d8c9080fb10d423b833300fa053c288818d013a13fa288cd3d191a146c67d447798622ff428d8c1c886b29d452e82e98a3628f203ec35523a64444432807d04062fb4b1b407d9a3e1c5469e40778952057cad58886804b12a403b88870c0e17642e886cf02ba46a40c5832b04be009432a865f050a0ac476b855300f90586338920680fb3b5c2ab8f82804b2d4c012818d032205840854025886a378c012807c80ef12a403b82e908ee30ec612851b1a3a301a23bc2e908ee144433a86e70c0e145428b8bf68a230ba499988870c0e175223bcc27183613b423b86750dce181c2e34477a66630cc5948a2903a60cf47d98f8f20ae1502174c2e908ee144433a86e70c0e145428b8c6c8a230ba423b8515266601ca23bccf50a42347464342e99a3a0ba423b85110b52146c2ddca59040633922d4c51518bd14461aa852f0d02145c377886310be201c82e851122ce14546348b9f2a662f42288c515146d11de2d484770a42296c1018cf088ef318451d84ed06665532174d33305d211dc28b83550b7d11de1aa852f0d02129428b86ef10c2217c82e84770b4e145459b42e985d216a41aa86810a661bbc42f905d0a22179c2fe85bb04062daa2fec35504da599c33694b714b5179e19883330b750ba66308b3b147631fc63784ed06620ba47c745dd84da0cc4ab045d58b8e175428b8bf88bab171c28b8bff1446300c590962510c61e14a438ab48b8f30dc6138bfb14521834b128483217a2c322dfca3918ee31cca458b388b53345c637820314d1169e3668af488ef11dc59f451196d211deb3389f880ef01dc23b85a7184a148460344778b4e01dc23b833309ef291c2908a6680ef169c03b84770a2213dc5fc8521183113de23b95bd09262a342d484ed1f3613dc709830502be42a40c645a998422fdc6048c3f2c491446288833d0b5114465138521144501de2d39333110e17442eb85ed08ee0ccc03b8a590a42)) (q (ReplayFast.packedGroup 6 0x18b417b8135018603ea32dcba1159652145fc4651996a31c2321cba10c8628e2325c52318bd190e19995d518ed0a0613a91f919a645ac140462f86aa321a2c0d0390b0118962ff86d88bd71a6c9dd45e78c1e209a2f2cb3f04062e022f1c8a5039e03d21e3d03b27ba0f1a2c0c7150b01174e09680e5280516ce33386651a0116361ac835b155116065598351158915be571963b19bd15b62d895c88ad30d541988b588acf1b3c30186248acb157411b884a802b00544824563802a1d7a29fc0151b71142e00a85e68677005419d4285802a0a1227fc0152629058600a816089c700549614471802a335a231c0150cf110f600a856e88730054321442b802a2322213c01527ed0ac600a82b087470054991439b802a481a1c8c015258d0e3e00a86a481df00540774361802a17aa18fc0150cc10b461bf83b4857b207c3f942bb87d2445215ccbc72169085e10b88b4851b186c2d9427f8c360d82113c61b112d086e27582b884170d5c8f440a58c220292104c33309fd06d616886e2835704dc3d641098d2204220b4c3cd0579046e2158e9881fb17fc4c840a586a64292049c51916a901f613f870c8043037c1f8896e802b01f400a806f0042194432d91a51acd01f600a802100fa05dc8be9105078901f603e80a5071e0054034806f0ba626ba03ec64b014a0e3c00a85d319c6046c3738021002a060c0c2828d084e24ca00ac811004201f42e98887014a0e3c2f1801503024f4a00ac01501fa1acc03e80930ba6221c32e8f9f13d202942b18b1f26ea26040da935d1b9903f603e89e90126008400a814b02d203741f880850ba6221c328865d0c961af411381aa8127008400a816901ba0fc403e85d3110e1adc1c38092802b01f42e98887004205a406e80a5071e158c2b28209002a36fc1f985811b0226bc691818102ee03f40cd8e8e802b00840b480dd224205a4010814901ba216c03e85d3110e262c00a881113d202941c7865d0ac611943fd8d230302279445880fd051a2604390819b036a39bc4678ae6841305a401086510c961aec4aa86be812727a404941ab856e024a0b4c07d102202941c78ce30ba6163203ec0210416052c1678bf304160b3c010807d030a060c40892a720e608240d58267059e361c01081830cba4a9c75782bb069a36840b4407d84160084aa2807c84170084052838f0bc6174c1058185002a060c21e84930ca2178c2f28569231e249c4b18a4f08e1082e0108183043602941c78ce30ac61594105834b084e0a346328c67166e28dc4068c68841702941c78ce304150a3675480a48437061401041b5814a38842b68e828043097c010411b814a158c2fe83908127260474340218042397404986b72721024e12f8021059e024c1f892d100420b3c04983f109f60504b3d9073275202941c787fb02fe348c07e4093823600841678e5d0d6e024c72c85d3014a0e3c71e8ce30aca159cb148569254e05f46f791f11292061c2138e010436155c99d81b51b5e364210dc5630aca070e6828c8c8127046c0108e5d0d6e39642e98989014a0e3c67185650ace0b3cb148569254e070c2138ca923e238040498dc7097624c41cd41c380420b3c72e80a5071e338c0bf910508ca1c0c91f821b02d328fc72b411b80420b3c1fa933509f5024e09781351b9101f635b8e5c80a70b3c7534021814a0e3c2b185d30ad2159c0108dbf00fa014c049811b11c6221c6719347072205a4232411b8cba01fc11382b71e6d024e029817d00f9014e0108053023601f40108dbf014a0e3c2e98093268d046e03e80211b7e197408d8f9f26ae4dd446b8014823701f40108dbf014a0e3c2e9811b0127238c1f9807b0125046e052838f0ac6338c08d407d804236fc03e853f2722070c0108dbf00fa14fc7008dbf0a7e155472a41c3814a0e3c2e9807d004236fc471807b07e626bc0c3862e80fb00846df88e500424e44052838f19c6441403e81c3069611920e1d347014a0e3c67185630aca118a03ed347030e250a029d391004223946df40218ac600849b781c300a605f40bd807d1d2e361203ec02100a602941c785e30ba605ec21e85630d6a01f408dc3910029014e08d818d014a046c0e180210556427c9af83a317122d3418f828d0d6a3a5c7008053134a15546548df91e32364a029c1c300420aac14680a526de427c9af8b89169a1ad474b831f0746014c01c8e1b1caa396410b8950851b02941c785e30ba6046c21e91050519046e0e18e971c0215942b48021030e179432e832b0872070c2e988870d6a254c17f931f020e138c9b78e1905123a5c88280a5071e25e44d2811b1c5a142a08dc0a5071e3a4c08d936d00720e8c38d876f1c3638bc9a5939a92f302942b18e1b1caa39642b684b319ed254e010936f0d6a254c2e988871301254e05285631c0e39f47108e83096615549c944398ba600840c388870386036488281450ca2192c35d83c510b5070e01080a5071e158c2e981c302fa338c9a3888712f1070e01080a5071e178c2b185d30aca070c21c9347031a0aac231c427199d070e01080a5071e174c6719105030e1632010c1c3004226c40c889530d6a262c01080d9224200840e18953136238dc9af8b89063e1ad4231815d0ba6221c4bd49b1814a0e3c2f185d302fe10f449f8014934b15547554953838601f44d2807d0386) (ReplayFast.packedGroup 6 0x33846538275183a20bc5dc815d15ca186c86e88630f1e0a0467e8349257646dc67c820b14b90a065728275183a20bc5dc90dd10be1c440ae8975135a5194140431995ca186c13a8c1d28ca25d4327851312d233f45dc858d065e0d1434183bf0f210a065ab83bf248d09d613a8bb9002a33fc341826f19f60e745ab94652616218c3c7880715ca493c05294bd066a07a40f885a319fa33e4a6f86ab0d41005613a8bb919f61b34a3280150b46297411a916706661ecc3c78807050233f4381885d15ca132c65386110ee633dc31595a485030cd413a8cfb12e62b9426588f919ed005652e828119ee0e745ab801504f2195413a8bb919f619d48b38333222221641958cfd0e062e1457294d50d850a0613a8280802b09d45dc826f073a2d5c33a801506321a2c35d86c10e060bcc67e833510ce2b9218cc39d16ae19d42d18319085641fc24f8ce10b6233dc8e4827517721c0c67e8665107910ae2d18cf915ca33ec13a842b17710c6613a8bb919f62b9418c8cf9085707c4486881b0e2e029218ccae50d2a33ec30f91c909be1c0c67e40158da233ec1ce8b570cea001403c8471002a33ac572831908561acc8e4442b8b4633ec308839d16ae19d4002847119d609d45dc86cd28ca33e42b284010d662174653431999f62b94308827517720e745ab86cd28ca555c67c820703e210ac18c85650a0a3f22215c27519f6169467b828194ba0ccc265427599f60e745ab82750502168c215836b05fe54bc3d78004885733ec14085a3073a2d5c669870519fe297410194df18c50a061ce8b5704ea0bfc2ec836b2662556c140870319fa10ac2838cea8bb333fc67d860d28ca304441893a314b916a610185a8873b176467f83550662519467d860d073a275497390a722222ee443290d7216e33e43408ce12b4233ac2008119194d17662ec826d28ca33f419c92d5109e12641c58ae48bb30cc413686cd28ca1a2c3818855235a2b946538c630716187411b83fb0f6653a44078cf90ab6187c67b86fb0995166e34784388a0f329ca328ae5023f0cd411b811f0c6a18e4456870889972b945dc84330d8510aea32897512e6057c5728cfb06a623e4a3c8cf716ae143c994850c86230c44283432b8cca5962164c3350b3509a62fa82538f0a201c2f141c984d20b240e4958117490726134823909960b24a5281c9093e12842528253167a522443b864f1475094e13b958d18c10726160826904721a042658253216e21844318807059209ac59e81c9147a2f442d18277069259bc682868d085612c401783892caa167a135c26b0d3509a611c86810996094c85b8863100e218416483490d92197425286610ba217642f6860321de05748d4832b04d2195433c869b1536280ca5e90af10291a6e3648b33291227e233ccb1516662e9a330c88b0591197616482390996094cb3785330d0242dc43087e910c6201ca52888b18fe174451d8bd125ea168c6409227075605b463044cb8592253c32783639906323428a8c6885930b242658c6906c6320c28a8c8c86c70d8c321d2950bae13e2265c2c904a608e434090b710c6217c4328785100e41743e084cb0c8624c4325c5a9146d190e12982390c861a0485b88650f82217c82e8863100e1e1451e89450b51190e11c84a10d02094c85b88650f82217c82e88610fd2218c403878506c614cc276816d099a0eac2d485a3252a21f42e889f9244e169452044cb84721a0412990b710be21843f48863100e0b241b1834b0d922f4451b84a1147a14cc265810d10fa02044fc8a170ab619acb19436384a608e43408363168642dc43188070c862f44501464386c608e41298b430d0242dc43287c110be417443188070f0a232c50185a98c1a17d419982350412474c45283770c5a0de410a83df026a02ea1b1c25304720cc45ac86810bd22b22164c25304722ad4340836316422fdc5fe8c03094214ccb1288610fd2132c086834b17ee1b2443e8bff144602042ad866b044e0b245c6436397fa186c340853329ce218c3c2878f100e288c601833d0bea59c4aa9955910d1094e374835906b624841a490ef154d08e6638836318f6094c565835b0c9631e41a58c770c862fe48d482772862178411c8ba11472595434185f5044e36f40f885a3297231d2129c25318f60d8e32e8aca84a716a41b185a918f22ce451c9061109e411c1298ba121ba2b2a129ca3920c2213c82388570f1e1e14a4d8acb046217841ad95830c36521c1288253112631ca32dc60d0bea0d5411a93a324ae20c4328c3790aae18b22d4cc710b522fe43288c7b0c87196c32145a99276193c2d48c6e8cbb31c4345865118f20d8c330865d1671198663b8611067e19a475a93030835197636b954f06c5194638186508cb70c2c1b18acb18ee19c432d8c7b0e0600148fc88db16720bcca31465b98e20b0449c89350cb619742fa8a388cbb0d4c308823724ae0de40db8377026a1bb441894bd0c5a0864243855121f609fc3d3826d05f9196e1998a3886c72fe4565893518f20d8c63988f918ed0d8e63c865b17f22b2c32e836305e60bfca318b388cbb0cd42d18c7728e620cc181d05d0e220c0c1c543638ce60d8c32e8c7b1b2e28e232ec00518ed196e5fc8335159608dc49c8935174209bc88587b309321e3c40387bb0cb631dc30885f110ce1074a63877328e6))) (q (q (ReplayFast.packedGroup 6 0xf7c1ed8095a0124d0c7fc401b80364042029c4410929006e7ea80071f123b7406382251f6200dc03d808300fe248c7e08047045a404c10681f3201a006c1ed83d51ff240041c0822d044a020c3589414803708347ea822d00f6020c03f89231f82011c1128fb1006e001c7c48edd018e006c6e98f891cc2018c0948137025e3d6c8068f3303420b4c0d280eb083e40447b68eed264e3c3c7fc84bf200238c408784530fb20eda00dc0071f123b7406382251f6200dc03d808300fe248c7e081bf008e08b4809820d1cc23fbc04a8f0f0036014c7ad819f20223db40f9900d047602ec0978f33083e3fe4247810f0e561dc4272939a84770f7c1ed83d520123fe4800845f0702135c9e740bb812a3c3c0638fc1008e1c3405d93fb0e4a10642a8835703ee402434e8e3083e704dc1f0854f27f5014e03d808300fe248c11682251f623f040038f891dba3fbc063901302520b2c029900d241a1d4408981d589864042029c08300a6150200dcfef000e3e2476e80c7044a3ec401b807b010601fc4918fc1037e011c1169013041a398400d8f5b02520b2c0f987250ef61c343a983e107b64e048068ff9083e3cca00dc20d00f6020c03f8923045a08947d88fc1037e00dc0038f891dba3fbc04a8f0f1cc2067c7b6801b026e04bc8068f33083e03ac7fc810f0e561de40f981f505824c9c718410f9dba022406393c08037083403d808300fe248c11682251f623f040df8037000e3e247f780951e1e067c7b69011018e404c00d87650e5606e4130854f0aa2106480693a92011006e02387790e3e4a740f981f507c2400416085890036403204ac0c71f82011c8098087049e4ed439b8779258a07d416082cb0b1238c47ad801b201a04dc3da400780f6020c03f89231f820894003819502ee065c0bc8f0f1dba13c404a400786de002c7ad807b010601fc4918fc11eda001c0c181851e663b740938089202219e42808f0f02a606743ad8fef0e9e043a003cf6d00163d6c1128fb100f6020c03f89231f823f8c0ea8f330526485400382cb0e7e3fbc3ab819d20223c3c28089c683ab3f8c7b6836f044a3ec401b807b010601fc4918fc1037e011c116901300da060476e84f1011208fc0ea898106162b84b05875d06fa1cb411d8a6f033a3c3a0eac28903aa4b2c3b684fd27c508fe7f191b120d208fc975439d997e40421b7c00b1eb603a407286251ed9038679983cd07e20fac1f2900d1ff243e4800813306fe114c26083b124ee1f4205bc28f1fc502860708f6c8017066c0cc8f0f01423ccc09e8fef0016064c7b6901101ce02340de86791fc60c340a8875b0eba1d0c39c88df1faa02dc220844d08a640244699000816f023491680b700b6093ca808fc105124f52005c2c11fde0284799819302423db480893c901ce023433c8fe3061a0dbc1ce81511faa01743ad875d05ae1de439c8fc10016093c87295670a622aea33ccf6d011a039c0de81851dba0304b3685012012054c3ad875d0e861ce439690511d82505c8068441083257f21cec30d06de05447ea875d05ae1ce49da8fc08143066c7f780a11faa060c1b78fe28143066c7f781751eda404405081210dfa568428088912a4d02860cc8f0f01d6066c7f78175027a048c6f58fc1049e06040c18edd1fc64394050839d09e1198626982b08cbb0fcc6624657818e030c76e8655a47e3c3a327c1a50a810a8e09782a28c574fa47fc462582ea3cca2f6c1771db9178e0ba8f6c812f025c94645d38702501214fcff927d240020adc1290a721d843a580c302f63ccca38882b123e131ca219000820b0a7c044842524b2028a004d00d0aaa04dc2f1817b1e6612dc0ad8f0f01864e6408280092012005c808415b833e40447ad84c30ba50416806815d0bc605ec79984b702fe3f8c0ad8555020a0a2484286e52ae9178e8068555026e3b7406381b90ec21d8c39991310bc640442f68f0f27a2505c22093f88bff46f480045ed8eca1fc40cf8f5b14ae130c800824908321a722f1d00d026e155406381b90ec644c480483dd283606ac787819f1d1117660948f332022152c0dc87610e9635cc25f84c728ea40022c7cb130ec1163606580c3201227b478745659e6605ec76e45398a96567a289c28f2429141e119811c89a30b3cb13446789a2129c16784670bae101c37084648a0b10949b144cba22a143224fc08d01ca1d843b187330e961d5c3a08dd110560544003928b0d121c4a087c0e90596043a238c8031eb910ae30b81f10b1d0e761568657266626021b3c0e50976040a1a3c5ff0c4a51ec121432b809a4612194c3531d660e2a13ac275183a0a0467f831906d205741a4870306510c6652e8cfd19f6097c1408cff04ea3074195834f06ce2ee4b0b831916ad0cae1a0828119fe09d460e832b2c2652745dc432b95ca09d460e83572c2e3f5c1a28b5686330a0467f82752a9e3072140c32b19fa297418c83bf15ca186c1ad957105021a04670432b94ba0c6413a8c1d2b022ee45ab948919f50c6618c8ae50c3609d460e946502ba50c48d4858d177208c452e86830de6218c3c2878f2ce20e74675832b08560d1c67e442b8a3e0d04a76439d84ea30741a2815d12ea24ba195c275183a0574572943117721a0c18c8a5d0b1a186c3798863235208c4a3288ad0c6a0d1cab88cfc86330c6467585390a76) (ReplayFast.packedGroup 6 0x403d84c7200201441f389ce80f702b40298007201a01ec1f883ed07ce241a03dc001139e014c0058f5b1eda03a4003900d00a2400422980950ea207cc7ea807b1d4d025639c87d527a250341d380951db901ee00580510afa014c7b681570a02256c4cd8b630dbe2202029c625032a3c3c0299009089a19ec003900d0296002c7ad8001024e03946d4900100a20f9c4e593ab1dba4f4439b874f022212fc8394053832e3fbc0ca8f0f000e40340a5800b1eb6000406e83f113963a7404290011f82131c12782cb1152139c44e400780a63db40ba81bb000d014e0058f5b098603a402080a10e99001e0cb8fef032a3c3c0058f5b098613ac0008f3301ca00f480480dd01c2021474e832b1f82093c45440018002002c05b4001876e01ec79980070002403409c80531eda065c0d081a31f123d6c8088f0f0986153c06180bba29a35ca03dc00100a63db403d80b980123e2203dc0530bc500060298f6d000e000476e817702fe0bcc74a40018002001c95384d71eb602dc095807a816f3d6c0298f6d000e0bcc0cb817502f207ec79985131fc501ee00092a72022135c7ad80531eda001c179807f1f12031c27881a31e1e021c00b90091d2a05f42ec40538002001c03d808300a610640e280bb1f12002c7ad812b016e060476e80890172267c21b849b11ea110441240b9897e02e492e40bb838a001c17981b3017502de79992a7097e0b3c05b95e8838b014c20c800705e6403409c81c51eb6002c1478edd040a1d8c3a0822c851f002c7c49363047f153c808420580163e24157886a838b001c806805308320bcc0e28f89040a44c43a082611dba08b682883a51e65081600381c51f121d341029010838b03a409c80a10e9a075408840a18e821d640e280a11db907160c090511e65014e000800700f6020c0298f89026a071476e9011045a1a74804855126c6108c315422d9f120224787801720121254220854b08d9071600380531f1204d40a78001010640442a58501038a08b4220846d0ca908b64cb899918fa0834041933f197a402423d847527f50716a7984ca80a7001c005836f1eb6014c787819d1fde0b143a687410eb2028476e818503023f8c46f8f3281430dbc0a780a080a7001c04681c51dba40440058f5b00f6020cb3685012012014c28841c580163d6c095818503023f8c799828f017216fa000d001038a3db40008f89000e002c7ad80e903e608fc76e874d0eb24044280822d033a3fbc0c28155061a3f8a11fc007200200047c481c51eda002c7ad812b202208ee0448cbe83e7002c7ad812b0222003626390108003071400381351eda0034800807b01060004787823f0b0500060008edd038a3db40448007026a40040f9839d1eb507ce00381b305e607ca000c1b3000e0bcc0008f5b0526001c09a81c51eda4004061823f20124d0c11d8ff8847f3914549423b800e04d41068431076100060038135038a3db40069001000208ec2324001800e04d40e28f6d001a4004024820d010613f4a79933f201238241e880cb15264fec3b08757000108ee0868049041a01ec04191b128b2195c91f8ff91e1e00e41e783b1047e43ec28b875d138d0716800800705e607147ad812b0aca08ec1d78edc8477001c1799001001a07147ad812b0aca08ec03d8083084a160e24e90088acb3d6c0bb8195032e3b7478781fb2022114c263892889e306cc1dbcdff000d071600382f300160712006d001000e0bcc006800b076e07147b643b780163e24003813508320bcc10682af076e10c62a59010876f002c7c4936303723b743b387e507623fe49a19009278640421d8c04900720f3c9fd42af80163e2406182939e1e07ce0d28e02801b106480080071eb604ac0f98f8904763db407490110a96131c65f9363109a003476e82af088255a211fcf5b041a030c11f823d248a57ac9ec874d0882382428a9131114609847fc8d831db908fe7ad84bf098a4a9c806423b9eb640447c48009000e04ac17984c704763c3c0d18e02847701fc04180c30a72163c124856483e7001c7ad812b20020bcc0f98f0f04763db40cb81fb2022131c22981130ea21ce49e885ec847707cc800822d9e1e02340038f5b02560e720f9c0071eb604ac20c900105e606740ca901103f63db426380e902261d343aa87590f72006c80480a11dba4d0c7fc93a103023cca050cf6d0112028200dc01b282502ee95382cf1d29006e80084472021001e106807f00f6020c7ea8923044a08b40038f89003602ec0f9823b047e38c480480cb1f6200dc7e080471cc238249fd8129026e04bc7ad900d1e6603ac20f8649091e530c2c2859d1aa108fe80480cb045a02ec1128fb1006e01ec041807f12463f04023820d1cc238249fd8129026e04bc7ad900d1e6603ac20f86491ff2123c2c28efa84773f54116801b017608947d8803700f6020c03f89231f82011c0038f8903e64024065820d04764fec2a89010847701ec0368083025204dc0978f5b201a3ccc07586c5264d07ce00d808325623f54112822d00364d0c2478ff90176404c03d808300fe248c7e08441093a10640f9900106fe46e49d641f39faa08b400d9343044a020c03d80071f1212742188583091e02ec7d8803700fe248c7e08047041a117c8088f0f0a96030c9fd92e1025e34e47998501021f05ec7b640bba026)) (q (ReplayFast.packedGroup 6 0x534799807b11ea20ac006900080f7003c7ad8f3301ca3f540038f890e9a1d2c3a0876127063f8c03d80c71dba4d0c0bf8f6d123e4ee203dc00f1eb6001c9968f8880a7001c7c4800f1eb604a406580531e6602ec0078f5b00a63ccc0038f890196002c787807b03463fbc1b98fd5029a404409484c7200206e41f3858e80f740440078f5b00a63ccc0038f8901963db4990939d109a4f6480084bf07ce3a9c17a8fd480a740440058f0f000e3e240298f6d034602e2029c147000e3e240078f5b0252014c76e8d8d26c612fc211899f1ff1014e0078f5b00163c3c0038f890002033471589cb07da40047fc84c7283e0096237823c801f002c78780071f12000480880531e6604ec012858d13da40242a8800f019a38ac4e583cd07da0fd48008ff9088e0dfc2108d7f09161dac24787e3026a1f247ea82ad02d1003e0058f0f2022067c7b68007034a014c79980251f1204ec00089ed20121544280858d1fde398476e8505084a0414031813504c2003c7ea872b0e4e1cc420f87c90eae1f9c3fe8ff902aa122c2948371072a0c3c225844311cd00960058f0f2022067c7b680071f12403409b854f00f602a480483dd004a3b749b181ab0832108c260829e804b4034054900907ba01ec0058f0f2022001c7c4854f00a63ccc02581ab097e03dc0c38024815301ec0058f0f2022001c7c4854f00a63ccc09d804b0002034c04283cd07ca4004050c4c1035501ee0058f0f2022001c7c4854f00a63ccc09d804b000202fc065808520120fac7fc84b304e9014e80880071f1203fc02980cb018e402476e934300f6403487c854f04e901ee0038f89000205042c6405380a6002c78780071f1204bc80881a5000206e4701854f0aa204fc80689ed2011014e0058f0f033e3db43b1874100a6002c787819f1eda001c7c48741277203fc0a0807b059e13ec1f6891e80f7001c7c4800b0c9e3c3a005c0a100163db40038f89018601ec0d08f5b202202d40be817f1e663b742a594710152247c2208453059e17fa05acfe3000e3e240058f6d00f606847ad81292022028406185390ec21d8c3a58741016a056c0bd90091e6636a45398d7320023f5425f83e71d4d02d60038f8900163db403d901103423d6c09485390ec644c43b087330142030c76e8191010e59b49e893c1014602d480484531ff210641f8900109aa0e0a03dc00b1eda001c7c4807b017305f42a0407b9e6601ec3b191310ec21ccc0058f6d01723d6c8088fef02be05740038f89018615040bf8edd0a96021c55280a306a603cc20c95f3087501ee0038f89025e01ea05cc007015a04340d740b7a8361ca454940b582f6267c76e8ff9010e4f02050c00b1eda006e00380b8802702d42a2400b800e028405b800b000e3e2473080eb002604dc09a900d1faa0b8c3308db48027002c84f808d000e3e248088017201204ec026814f000257cc29c854b0ec611b4898844108a640041f28085099603642328b651db9002e0038f891e6604bc073800b10de4042005c00b1eb63ccc07380071f1204bc00d80c3000254041448013245a03cc39982bf0ec2404474a81b90546153c804900d01c2050416784fa8027001c7c48f33025e002c7ad80c3002606e480882a308a6153c8049001201a0f946eb40f3800e00047f78e03049e04fc7e082d70611014e828900c8027023479980e701e61d82005cf3301ce001c7c4812f006a053c00d808d0186010c0568e5b021a069c1a780530ec21d8c3b387330e961d5c3a080b3047a002c0a8861d0d12127c1378013046e237c16640539e66039c0038f89025e023406181b902ae1cdc3ad80b302a2054c0d6874d0e82014a0d6c01b046e18740a780ad000e04340d3834f01ce3e240978035011a030c021823d00161a241378dfb13a21d1400990a5059a1e2c1ba934e802712fc22081eb03da43ec00983cd075a0df41e1900082af001c7c48f33025e1d0c3a793b92a0208f400584ed05120bd425f82c1201a3f540a6919509f5006e003801b0143053c05681a88037006c0038f8911aa1ccc3b08e61014202dc80881ad1faa06d40dd900d026e055a0ddc0eb0c9220e4171831e835b1ccc3b080071f1204d429c41578a9e567a05bc007029e02b40d640a18036001c7c488d50e6e1d0c799812f2a020a240508e03027e4f5a050c0071f122354799812f0e6e1d0ca8082890036000417082bf1faa0ef47d89099105a41e204ac2c70015006e0038f8911aa1ccc3b0801b1faa04d403dc5392021006e0038f890186023446a801b1f8201ec7d887370ef2083c0df81f50d0e025416087330ec21dc473080a1051218c4435900d083e1ae424740a1828a000418440958e6a1d6439b8743000e3e2472f8e5b1e6604bc07393b92a020ef40a8815309460cc4b10835129a501ee0038f8911aa1cd43ac87370e8602340e7807b1e6604bc07393b92a020544198826d0cde0bd41a883770f2a0a6203dc0071f1201ec15682b31d2101ee160909f1eb60b1c7ea81451119006e7e0801b000e3e2446a87370e9e002c7ad877911b23ec409781351e663f54156909e80a714549dc401ba022001c7c488d50e661d8429c400b825248ca003d01100163d6c0008007201a052c0298f6d00f63c3c02580cf13da272c042900920020fb42638ff9283e1f0c400801a80f7001c806800b1eb6) (ReplayFast.packedGroup 6 0x54e0a9806900da099c0a841538a6a14f429d898d2896266a0a8c0510096046e08d8ffc829b183caef411d8e0a006a018c6990c42543490283f521aa088408e95d90282021408c86af0d6605f4a48849113da41ac96481b102b2104c1c8838f01c200c414185a0823b48141fa90d504421a64310950d20ca053404286b30d72047424889ed121e244c232414d89a6461a08ec64d08cd046e78584492009040e0819004820b086c805854b1f05040e2a39002815b0d448f14079983e01e2048c55111ed01e69988015020601e40488bbe80f3040c03c9065002a05349988105015a15ac28e840c820b0c8467840ad820644fc03c9065014e188c47084070206053403c906523264f741a7801526621b440df81af020a16cc6238d011aca09bc11b84a30159041647081bf080e19cc302839f04be0d8411895f7020a300468395b9151d04169658341020a10741c38885165d04160f88687068210ac7dc85a309a1040e03c9065002a0b72056c6170d0e07c42c891e707561e3412d4079802a05349988441015a10cc03c8c4d020a34cc6868d6b0942156c3359075152901e600a814d00f24cc40568433002a10240818af1179252146934103a66202b42198015012212842d9883c815b1bfc1a78015029a4cc422080ad161e31340828d331ade34346af86cd1a5a15740f884a109da1e7c5c3841d065e081c0818d4d0a563f1c83992a704ca3ef2056c015029a4cc403c811b015a148c68f411b866a2efc683841d15d102b633384a1107a02462918bdc80f330842918c40802b188c0a88015015a097c3119613069e024400a8151066a4cc408d82c910ae213c42c880709321f041bb837900f2148c5564079826a0cd42f882f722161724314862d07be032c03c88ab115e4fea03ccecf0aa201e47ef411b95ce2aa4332951313e502b619a85f10d9a184411b83530159024600a8151066a17c436686232c260d3c0488611046e02b608d86d90c6a18e4194838b015a1ecc403880f2aa60fe4861411b846e18443668857109e1e3c40384992866554ca9a80ad08e65342048c15302a200543119613069e0474048811b0ce61a2c311841120ca418c00284ad0d824fb42db8f1082a74b84053411d866a0bcc1bb87bd20ba1c44422814f29e6029a048d331086500560a88091000a047465a86ff069e1bd400a867302a6056c0b49331088210cc0bf8a9082d305a4a9687a082b7024408e8005266211045e581030389054e08e9331156200540a88441020610cc0d1411d960200540a8933108822f7c219817f150d005604881510d9a4cc4311868b2c260d3c08e8bdf1602355469081bb002a09bc11b855b0bde1a24250866b02b5047604881510882040c0ea811d15e62bac582923b0cd6156c83a89fc823b11040818091000a04746948d451a0613b40d3411d83aa054411b826f0882040c3119613069e1a2c04886cd0bde054c0f681ad1a5e04743d9916714e106b60a98689247606b20f6c1d502a617bc0a882370c46584c1a7868b1a1204743d9916714c906b62f7855b0c46584c1a7868b0cd6148441f87230f1620cc08e94332aa6326c05681ac83ab11040818091000a4cc45e581c583b22f540d3c52b04be402a070c67512ee0c7a048c1a70c46024499888e1037e06ec9ee834f20ca054422080a719de4b2c199817f01c22f520dfd1b721aa0f041dc81fd1d3a045c8c341bb97be2c046ad81531aa906be0258051081e59f449f41a7a7ba0d3c83281510d9a4cc4220817d034e2f7c50f8bd515622fac2fa8235066618442ae81af294222940e781b51756497c302877325021c5c2d1883b25dd06d624183fd1b3906be308877f0f0e1e24413883b28660ff4aa980ad175606b62399188834f4cc40be8441034605fc96541a396162bec4fe855d0c1617d411a91670e321ecc0e7880712fa4bbca8b8ad282ff184413785f50666459c00c841d06521ecc92f8d5b100e120c586417d8782470a0b4c687121a10ac40b85c30df1054ea3b8813117905460a6815302a21104081848c82b70474391415382a605420abc341144d054e0a685190a46189c9708c1a82a305340a895bd08d50546621814d8c4617e2087c5f3090604362da93a4820b33649988bee82074b84ade8cad0a42316a07fc60f07f611e422b40f794a22d12079c579063d03862fa82350aba182c07087bd10661942070c6cb20ba20a4281831681a71ecc4319234819b18342fa823527460ccc10488310f6d02ee11982688173443c36c40b58c1a0d542d492ee815308cc1a340538a3a09d200dc25f0001003e2bd889f0a7d0036075812328ae1982005c793020500261679072800f4afc9164001800e3e24000800b00123db2005c00b1e1e014c80480071f12006c76e800d22620004806800f1eb6098420c869d2002131411f8d8c80a7000480683dd000e3e242ac801b1dba031c0078f5b2022130c0d5401b80a6006a03dc44128d5006e03d87550fee000480680071f12003c7ad812900363db4274900926863fe41ec855509e5006e000801a80f7003c7ad800700f63e22006c00f1eb6001c7c4874d001a014c03dc82b047a043c7994053801e3d6c00081d5201900360038f891dba031c3b18001201a003c7ad8129047e06e2000c001000e10c47c44001801e3d6c0058f0f0002014c80489ed028e)))) (q (q (q (ReplayFast.packedGroup 6 0x301c19b823523220cdc13681d30bf619b43c188050f2e15cc145c4bb05350a0e2b5827b0a3601ca13dc28304de291c0e985fb18da128c13d85a30cda156c365833d0516328c1a48c911942169464e90ef175a1e6c92486890f3231ec4039205029a3172145c51d18d90a0e27e851b03fa0a2a13dc27b04de2b548b28a4684f7146c13d826f09fa15ac1408d1110162bb213dc27b03f60a0c145c51f1a210a0e13d856b09fa0a060fe807284f7146c650426f968e146c5af42658d061a9a0fec1fd0ce2096c13281fa84d3145ca6f81fa84cf096c0fd4265869256c212dc517030f146c13a4185830a2aec55f95a104c9061612d8ac50d022afc560962510c6217c3c2880704d22af42528517156a099c12d8ac51582183455f86c90ce256c4a6f89f104be0cbc54c957f0bea05342398ab7090202740c281872942090470a85cb052a0a2c41f426984b62b1455f8ac12c4a218c403815f13e253cc2fa814d156d099e56185231571096e12d8abe84cb2af428a8ab884b72ae4b0a8523158506d60da8aec84a30724648423f9736291211ec10f15f908b628b81fa84170724650420784d2218a05dc32f017507ee6348ac9043631b451b85f503f62fdc1ad822d18d6183413a820710c61e3c40390ad17a205340f485a318a21aac1058c66840f09d410d8c6d15920d6c634860d25ee58dc86b9625173e319c103823883f7086c63681fb18d108b610d86d70239086e10d8da118d5086e36b821b04ea31a40fa8ac884372fdc1b4885108c9082e1059581173d01b633a827700da46a20fdc1fb02a628da103c275023214d462841538c1a054a0fdc355126207ec633867f18d242dc431885f10ca1e14403905d0f82192a0fdcc6903f631942d585ef0b5a2b2411b860d06aa24b44988a370666082492b837906ee0a34063808b026a496a0fdc68d0b460d54498867318d207ec6358603227a46fc9f494e1159207a4052878b0f1e1c5c82e87810f7e20ec32541fb98d217c46be8ac8802b09d40fe8cf3002a07ec60d41fd802a306c6d08cf503fa296a102c3290f16190441441fd99e2080c0268c6083f733c457181f58be20cd41a981d50f7a20cc1bc81f38aae554a0eac335060500560ea80151b4233d200acae319e218440ea80150ce209d4ad88c61148a20c482390dd21de2eda0eacae314b608cc67986c7002a33c430881d516aa19a419f906128fa097c97c9301068e215c6768e4313c6168c0e7928318c1075667981d52a9e1c120eaca5b2c6a0056571801519ea186c1978349068a33cc5aa8a5b228207545db401584ea33c46d081f308fe005465241f399e62b8c308832f1d6a19a41a28b5483db18e4319833325c90756830884f208e1264b338c1b105e15ba089c129229a044a018c3c10061071619d83e90d52165c26d919e837f05040d141bb839e22920d8c26d066209fa077c26f062503860779546803b00740704021803a00820d7c01d12a906b600e95c4834f00744b041a3803a246a0bfc01d114105e600e89ce82e300749944165803a26ea0adc01d1359054600e827a829f00744c240fd803a05c207cc01d12d9024600e8966810b007487f406f803a2572036c01d129901ae00e893680d300748474051803a0212027cecf2009012e7c280911f01008e3068324803f20c4abf401d8096056c07e806b00d2007c00e814f0216008c027806d11d1013e0bf815100d201bc027402380a205fc02586e900460c2c1b6402382fe1a0c0ad814f0046234417a887f2af6229a011c01f00d6056c0a7810b01fa01a400e802300da231a011c06b02b6053c00f810b01fa01a400e802300db0d240c78d1d0155008e17a805101fa056c025806d00d6053c184801f02160544011806f122e249428a8f3512220e8421796510311013e24e88fb10e2013630380cc8097056c0a7815b02a2013c02589b5009a05fcac08c0111ba09b4198827f116d01360bf80f90a66268cad0898e809703f4025804d0352056c0a8817f036601441a781a7110e0cbc424405181fa4c4a027c06900a2013c037945b0c42126a0adc06900da099c0bf86e90e0a00020a7c1ad02a103f60a7815b01fa245c492815100d201b40378671093a56c4a1f81790209056e0a7815100d201bc44586070939053e0a781650789053e48480fd835e05fc1aa814f02a201a4028804f00de03f40d1911110ca06c4303849b21ae056c4eb80cd111d06c649f8150835f054407e81ada9be24fa07ec17f06aa053c0d680fd1112208c14040fd82fe06b41aa8051009e14640d780fd0c12184c8f5815f134506be0af8882835b26fc44a83330cb6279a0d3c06900de2d8c303849683470c548e9886c82ff054449f817f138a4b84439417f80d2054403781af093505460a8806900da099c000417d8a4e09d20b4c8311489056e31091ea82b309446004153a74620c45e8415182a2054c27e83c482a705440a989ab137e4b842fe415382a6054418c897125c2171a0a9c5231336149c970894682a3054c025805108d20544381896a82a31c0c4e289eb08fe01a4028804b00da09947fd8ebb02a1054e025805108d201340a9895712be25940ad84e102b213b44ac415b8ce2255cb3d82cf289656c44ad851b12550566025805108d2013427089590a66589481b885f1da6417430394df1116233443d96671215) (ReplayFast.packedGroup 6 0x45440e87cf28a639fa00bce790abe157409f8229002e00ec6fb83ed1cea017470281931be20a94156405d845200ec1e68e7b1cf2156406580a11cfd005e73c80db01a2035c7028dab1b12021c00680171cfd015600680551cf601747198137027e0b4c73680631ce204c410682131d02390c042809101b6034406b8e791c0a36ac6c48559049e211a0e0c3eb01be00ea098c137027e015473d813107ba0f8473c8e81034f02447214131858215842ae805d1c6607dc2ad813702621df43ff877b1b9600d40318e71027e011c006871d017e069c09dc5af1d0104c609b805d1c660b042b0855d0ab603ac84f91090512387c107926c80c704dc02e8e3300c6372c0758131041e442470f406380aa39ec1ec813705a639b402e8e33058200342b0855d097203cc3e587cd0ef61d240fc824f1b56067c031413780ba38cc02a8e7b058215842ae8e63042207dc3bb87c7026e372c09d8e7107b203ca09dce6300ba38cc10882c10ac215740fb87770ede04dc6e581391c3e47f402a8e7b0efa1ffc08a8d311d0104e62b0855b0522075a09bc0551cf6398c16085610aba0174719821103ee1df43ff81151d0235d40988e71213e04ce4d08691001d04c616085610aba017471981f70eee1f1c02a8e7b0abe156c094c3d909660e5a08ac55d0ab608641f085ae80bb0b5c73182df00aa39ec160800d0aba156c02e8e8104320f842d787ff0f560bf4144909f1b960a442e08e1e81e7157c2ad84b9072d0176090805d05ae398c17282df058200346ba85610ab603cc18f82850af2427c70f8dcb0522075c3b787a505f903ce17282df1aea193408a80f31cea0fa444d4115822a39e406580c5055a381208ac0bf022a1972079c0551cf60f4c024805d05ae398c00685610ab603cc7388d791342387c84f80371b961c6c1488ef681e7015473d83d300920b04006855f0ab600e49cb80670f4e1f341cb84b905fa13946e5405d85ae398c10a8e1f01e635d47218d791ce2193402e82e505be015473d86bf038a39d40e082210b82078409d85b70abe156c0488f8d00a239e46d580db01ae11247028d890ab2108c6bf405580aa04a40988e3305ae398c8fe80f3043208543268e811c3e42640e08d790aee23ac8624131825208441098e630d723a02094c0551b9600d40a082c1001a15842ae81291c66011c0fb87250262381409081331b56030c38683cd09f504ce0988055033e062a098c2c10ac215740948e3303ee1ddc02380551b9600d42af81931be2039c158870a825304a470281931be205042af855d1c86036c10e89cb0346066473a8e79054a36aa02bc4bb00ad04be10e806a8257135c73a8049001a01841ea940082530b8473682d7024f0dcc7314125819639e4721821d034503ce6ba8211043208547198e811c3e0b7c17280f280c749ec6f840618abe157425f84d71cea0f541da40578abe156c1cb83991d4a0f3420c94451cf1015684f806100aa398c160800d0ac2157414480571c661e8c0fb405780aa268403080571c0a39fc0758d7505ca0704142814f0302134c2588d8903320e241c28dab1cea3c84738406180aa398c0a08d75041a084410c82151c663a0470f82e5213e0fd429f805109a641ca02bd09f00aa398c16085610aba015c39281f71c660b8402dc3731cd9015e02a89a1028200343b08e430446068c73c8e7f01960a1a02ac2d305ae42c484f400d8ac2157403080551c0a04bc09a81291b96398c6ef800d05820b5c84f8e3324d60a62006c0551c0a04a46ef812f1b9604d473181371cf604946ba800c80ab01540c98ddf024e05d46e54055843e016c031855f1be201547318139026204ac73d8dcb1bbe3bb473f8199097e135c6d58e75000f114c00340559be20a546e581271bbe04cc73d80e700ae01542b0855f0536207438382b1811a0ab60cc8daa85371ae4740806300c215742ad85ae852b087c0928295234e390a14ac1811b12022410f805b00ae015403085610abe041c14c876d0ee21c1c39580e9052a377c3478eec853315842ad8298843f016c03085610aba0b0410f8e7b026604b409c8dcb1bbe398c0ba80eb05ae0b646f88e3303ee1ddc898829485330a24156829a852b35d40c08d890112028c9e08419084a39c473c86190561087e14a8ddf0256398c0938dcb0582015c02a85610abe0a64719821f02f205d40c083ed07e237c46c48e711cf203a4044953127c10a660938dcb00ae015403085610abe15740fb87770ef21cdc14c8dab032a37c4074870b055f0224151c1811b110a660938dcb0532023414fc1751be10a6e0eb8e1e8533016c02b80550ac2157c9da870b1cda03a40cb8df0852b0b0402d80610ac215740c9819b033237c47368dab011a0a5471981f70e764ed214ac1991b5639fc09082d71cc604c46e581811b12359cb3683f11cf10a4e29181fa851f1a3caf7428ba446075a141c0cb1f950a0625b928a84f70d5411a83332b1102e60a6827b106102a608e80b9015201cc5068515188909ee36584010bcd02e605c8b790a2a02a205cc0a90172145454440b9866209b4054856b185e074c2fd823504861e0c402879705164162054c56b09fa09bc0548c2516be19b42fb833904da2bb41a980b881532d7c27e81fd1a22299c1a181d30cda02a4576426f85023442039c26f0ad609ec0398283148e)) (q (ReplayFast.packedGroup 6 0x372c0728035008a15842af882b0e9a1c2c0bb8d89010e06546d5403d8092381473c803d1b96001c6ef806301d20a7a031ce790092381401e8dcb00ce018c0ba82af1be1019e0038ddf098639fa031c0071bbe01142b0855f00821d3438580330545018606280131ce2001c6ef8045001a15842af870b00ae1d342208449022239d425f91bc807b00f473f40578ac2157c349403d800e00f46ef40499cf2032c2ac80491b9612dc00393cd1bbd012673c855901960f740098e71000e377c00681b90ec21f3c0218e7527d210643b58441237a12fc9ec8249009237c2021c55f0aba13141da4013808639ec2ad855f002604a202ace630272387a021c55f0ab6004c01c8e8107b60e5420c8e4308420cb473c40398d663a12009ce4300260f6c74083d71cf20f6473d87cd0e92001c6ef800d0122051c1b38dca8027004c70287c50e96001c6ef80431cf6018c6e581470072032c09280611c8639e47198df10042025473140399c86001c6ef8045001a1f3401c8067041a010c73d80631b96051c3e287cf034639e402a8dab01a2272c02b4055808639ec0318dcb028e1f2439587c50f9e00e403e8e7500aa035c4ff8d8880fb157c2ae84490765018e3e68749000e377c006836680c3031c024c17b1b11010e0098e050f8e1fbc00684b30aaa4512009c7c50072004c0218e7b0972002c6e540438086036c7214043808639e40a587cb0ef601243e287cf0072001c6ef805500af39d4a0f8e7e80ab1f343e580071bbe0114006855d0ab60f9c4e5820d00ce03146d58e431f1a3464740404382961f2c3bd80490f8a1f3c3ed80071bbe15742ad80dd07e201446b3820d097e16bc14e8e811cea06bc66280428093001c6ef855d07b20f5c1ed83cf1cf639e47408e750296037432e81af00874f2c00bce331cc6072c70f40138f9a1d240038ddf00264a2c6e540138f8a00e4005c0071bbe01142b0855f030205d46c48df1011203a43834007801a157c2ad8055002e39c473f80131b9603ac77684bf000e39d49938e7b07b2002c1cb87c70fde151c277400b8026372c0758055000e39d49938e7b002e12cc7384007801601540098dcb033236ac77684bf1cfe064c6f880171ce2157c1e7800701820a8a009c00b032637c400b8e71007215842af80e7033236ac021808d0e0e1f1402b400b9cfe002c2a58e04801701540248df1034239b473f800b1b963bb403184bf002639d2005c0491be2067c6d580171ce2002c73d83d91c0a003407987c70ec6567a024c0171ce2002c73d83d91c0a01246e584b901e64a949dc4049802e39c40058e7b07b20154006855d1dda12fc0308dab034a39b4024806380aa3bb47028d75213e19d41d182a1024d018602a8eed097e39fc00b8e71001639ec1ec8e05007200346ba85610abe156c02180c3213e0a2433a80071cea137426d83a30a7e0a8470f8e63042a0a2a024c4f31cea1fb43e782d08017050402a80491bca37c47028eed1b96048c071802d002e39c4006800b1cea59cc1f3844108da36ac0d28e6d02ce0f1c2c0400b801a156c25d800a8093381400b8e71007235d42af855d0ab612fc26984d909ae39fc73a8049079e0b443e887d70f9e1f1c3ed8761072a004c6f88e8500c21acc6e58e81213e085c29f8e1e8027005c73883cf0aba0b443e188011c0a067c0d08dab1cda114c0094061883200342b0855f01ce1c2cacf81b9013e36ac91f8d88802f005c721405d8abe15741e9807c80b70e042c9842d27e2165c0e3845906c1005e2b0855d002e0fac06f80851cc6016c702813d12fe0244778820d1d0238cc02e8e7b022a207439281f70586066c736405d827a01546ba805d0246109c742405b802e0214731805500b63bb46e580631cf606fc7d5820d044637c40308e1e80c7005c02a805b1dda372c0068555096e018c20c842f1b12031c4794063802e0214731805500b63bb46e58555096e037c459844101621f6c08a8e8100c60282058c0551dda372c00687690e8e567c8288dab033e37c2031cdcb1cc615842ad806324de387a050c00d0abe157427a87ed0fe21f3c3b283b32b3e39d42e98daa80b7005c0428e6300ba39ec2aa805a80bb05040df8091041a088c740805d1c3d021611481c080b7005c25f805b010a0f8474081170121021600684f280c715ec058405b802e1fd43ed8115288e3a0201dc3e1057a045200bc03b00c6005c25f8e051cf239ec2ac83dd019639ec0d58e04802f016c6d5804300aa3bb46e580350076381473c80631cf615641ee80cb002e398c00692b7001a0e4c38f8e81042a084470f806b9af238ca02dc03b1c0a005c73181a500b5018e01d8e05002e398c73c80551aea05041f680631d0208ac7c680851b56035c6c4806b0722048a035c55f097e135c73f8e751d921cf49ed40638282032c02a800d0ac2157c10c83df00c6387c11180511a6a035c6d58d89008600cc2ba808702561c1c071812280c7086402a803702563eac7768df11b96018613181388077005c73180550aba156c01d8e7b07da05fc035812f1d020ad41118e331c3e0174776819b0332372c7368dab0522093c7d1405d806e15742ad8061025634643eb403b81b604f400b8e631cf200341ee803b1de20144719820d0456088c0238e811c3e045401b87ff00ce0314156403b8abe0fbc1f18e811cea) (ReplayFast.packedGroup 6 0x167c9d990b280e707f4612406f82ba30d2035c1c9180d01a61aa91e280cf16ec60c406584b22bf2031c60d10c6219440387c12afe54545e840618d0214f4011405f840601340e4405d83a64164a77824080b759bc0fe405986aa0d7a02bcb2d009a179202ac5f5065e094a028c70316dd013e08d88f110110126b0480f4808b183cabf4043897a0cd40ab4041809e3e1201ec48314a500ee13c807680732f945ec803917d232d401d870317cd00ee01d803917d205bc55781f5172d00e600f89f900722e5c101804d174d007e00f8039172e2c6c5f380412851007e5dd801f17ce199c01e884f238e27e200fd4df174e27e45ec84830c1a00f400f40398c1a2f6401c8be7007a20c45228a0d174d0106427803da08e00f41ad8aae807b1834b1b90b50d022f14ad08bcf0a5e2f6201dc519179d00e62918bba806f09dc0ae806e806b088c12e402f805e33042958cb6805f14c42968d16805b01cc64b402987960fda012c1350505008611b82051a35005e366863a80271a1c3ce400f8a5e591a006c18905560632005c3f11acd001e0038ddf0016372c072800d1cf6019c020874d000e377c0058dcb0e8200341408e7a801b002c0068017032100360078dab002639d400b8d89000e377c00681951be208ec73f400f8abe15840038ddf0016372c0728035008a005c6c480870e161d3439a8707002639d4007800d004a20ac9c08aa5075a0b040ee81eb1c66434c70f82151c8600847314025800e377c0058dcb01ca00d40228017004a3622009c0171b12001c6ef800b1b96039401a80131ce201142b0855f070200a49e784bf005a36ac0438d14805b00bc0098e710702005c6c4800f1cfe00a49e784bf24c61064016402f802e36240078029018e0404702402d8016372c0038ddf001a20ac124874d11de44c470293df032a37c2014c0071bbe002c6e580e5006a003c022844108be36ac012c0c1010e015a00bc0131ce2003c9ff8029001e004c9a88e708017004c738800f07d600940a3800b1b1210bc06c93af00a1002e00b805f002639c401a80071bbe00b474083d51cea4fa420c8e7f005e1c9c898800b0ec623bc702402f801e028ca0b80891b56025c6f8402d8072009200bc02d0e4a390c0128147002639c400783eb000e377c2ae802101be068c7788223002d00b60168025006a001c6ef8045001a15742ad881d0e1a031c7028e4302fe04ea016c025028e003c10681a31c85009673d8025005a3622012c067001e004c73880071bbe510c0c0817b1cea38146f883d3004a010a016c00f002639c404e80371c3e00b4112803c805b027401b8e1f0092004c73880071bbe35d42b0855d1cc600b401d8e8124fa15ec017838507020a9c0f188c51cea0c7c09983d3008616543eb8e330ef659aa01dc067006a003401d81150aaa20740058e04805b00d40098e71000e377c02285610abe00b407180ed24fa37c474080890e1e0452024c00f002639c4106803d1cc60864108806b1d0100f60a2910901da4fac0c64037802639c400783eb006e08547218e6301be06b201bc03d0aaa38140ba80371be100f6033800d007a3a041f0803b1cc61fcc01a80131ce2003c1f580071bbe011400690fb017e06b4721403d806a003c0098e71000e377c02285610abe157401e8e630092381406e814302ea17546f88e3301d20224a7a81ca8093019c01a800f002639c40038ddf008a00346ba80c700ba044c73a82c1058e016c719403d801e05140d3403780ce00d40038ddf008a15842af80e9011253aa01ac0131ce2003c01a8dcb0066362401b80d9085e157414b83eb12060ea40348646806f03641f5814712060142007c0131ce200346ba855d0ab639e401e8e7b0092381402a8035006e016414b8dcb1c3e1a3454987650fa639cc74086af001e118a02ace7900923814065803d1cf6004c73880071bbe00342af8e7f0aa201846e580e503721d843b187670f9e1d2c3b787e505aa4d8473a84bf00a9018673c80491c0a39fc0308d89002639c401e8e7b000e377c6bb84bf133d018673c80491c0a01840098e7100c6155c01e8e7b02f6372c0038ddf01ca032c0068a930ec21d8c3b3874b0ede1f949b084bf00f639d402ac381237a4fa422084190ed61ea40328e8124fa1ae402a406380c236ac0318dcb000e377c07280491c0a36ac73c80131ce200f473d83ed001a2a4c3b087cf0e964d8425f807d010a39d203ec3d100f902167cb91bc80c701247028e79001a05ec05b8d8880c339e40038ddf1be203a40318dab011a0182031c0491c0a001c6ef8df11cf2032c0098e71001a17142e580850112362403187590aae4f64549939d097e1d843ba807b1cea46f473f84410a02150c853815480f739e40248e05001a2a4c3b087cf0abe15741e8807b076502160038ddf01d201142b0855f0e16018e3b180491c0a39e40068a928093004c738803d1cf60fb473c80071bbe011400685610abe052c0248df101d2018c6c480330192022438587070e4e02146d580cf00a2083438d83d127be512473a4085800e377c074806080c7018c0c08dca80c700f473d80491be2018c73c80071bbe003473f8501105657ac3aa8dab0f7201eca094063802639c41f684bf1acd01260098e71000e377c02484bf1cfe131c73a932527d246f43028177299501260038ddf02ea))) (q (q (ReplayFast.packedGroup 6 0x442d68bd0807f218c40380ac806f152cb1b403180361ba438286dd00d222641ad80371802080c018403780361ba49a9403180d2054ca4580cd06962052007c003001e00c405080690036226436e8c8b019a5a02018c06900060cbc00780370d021a0c31f809f003608cc44c835b01421b7401f87b30c7a00c201fc0370cfa027c119835b0bea18343648785100e569428388692afe0fe4310809d08e656a201bc35b0c1a42d41138863008e1e14122809f06b617d430690b51b7a230442188630b5a16ac09a8785100e21a443a957e801f006c37480691132027c0018203065e1b24306855b001e218c97b835b216e1a043828031869230045ca8c0f023230a2007c2330f0a278c434400380d2027c11988990ab617d430680a10ce2003c5e8957f0b46000c01b8031011e080c01f920511da3004a44930b16e6218c13b897d0b3634ea01fc2030bea18345d9803f29124c2c5a5886304ee25f42cd8cbc811f00c4034800f000600dc5e885a30ce2027c04792052b62315a047c0310ce201a444c95b1191500c6034800f000600dc5e885ad0b461834abf867111320d6c522803110c6217c43287850f1e41743e094872a3a02d4ad8808f1802205404bc15d02b5023e1ad88630f0a521c3478bd10b461834abf85f5240a141c05680a3118500c62448671013e22641ad860d25ee58dc297855100221efc1bd82f32b62589c5d4803117390046119860d0d921e3cad288212866023c05987370e6a1de40088404806f19c404b803706b602dc43287c1016102de30692f70bb642da058cbd10b46027c1ad860d0f0e1c5c8889487104254740f480b50d5652e46078b4b014717848d440978ce222641ad860d05722f1c431885f10ca089c3c2905d0f82011c05a8c01006e56c4b3781c9030e34ea01bc60d148a028a001c069001e2f442d585ad0c1a55fc04f823311320d6c36482c1006e000c43180970f0a1e3cad288212866031404780b103a226dc0fb40b18ce203c4051d5b10391000e119835b0c1a42dcb1b863f0006056204bc60d11320d6c431885f10ca1e143c7905d0f82547405a8096806f1a44034800f17a216ac2d1860d2afe0d6c2fa8037240a028c338823306b6183485b96370c7e20bc05880038412080c19992570652000c43c40b1ab622a3201bc691001e2f442d1860d2afe19c4034809f04be08cc1ad8037015a42dc31f868101621aac3108323215e47dca1387b3164e12ac18940b1996656c420d40ad8c1a55fc04f835b0bea218c42f88650f0a1e3c283905d0f82521ca8e8621016a2a2ca6f8b22806f1a441ad85f5006e028e43185070ba2221a01bc30b001e2f442d186e900d2027c12f835b216e58dc34080a30d5654e40ff8323049608048fb942716c253140b9841101f9003e374867100d2027c44c835b0bea183441a8833106220143c090470f124e8ca4390b72c6e2084319868103d200dc0078159023217ac2d18571039e47dc5b0966f164d003e340800f01471ba451f816b1815003e4178c0f164610f4007403786b620c43c4882103d2411c85b86810c6658dc30692f700d220cc3c09487274620d4402801b013e17d401b80a3171e2ecc58b8baf0a5e09dc2cd8bb0806f0d6c4189047216e19f430692f700d220cc3c094872746226415c8c01006e2c72051c6ab21aa168c35a8b19172215c413b8700813f08cc1ad855b0bea1834364809f2aa620cc4188829208e1e24b1b84512865027e119835b0ab617d430686c9013e218cb1b8443089a20a43c59670813f08cc3c7844510a5025e4178c0080d3028402bc01f0bea183402b8355046a08240a993a304060ccc92b92e706f20ddc418808b018e04d4abf8671006656c4051894b1b61015e02b801f21de01a43068c3d148a20c482396251856568428b8c3280d3015c00f86712b6207244178bfe80af007c30680392616218c403957f00d219c402b406980d2120c61e82752cde146c69c40698ce256c40e48bff191207ec86f851518fd015e9858863100e522400f860d16e22914ad88b3e803f183419780ad003e015c01c94892b7e2dfc1a48b2c80af007c05083490582027c04b832f0bea1ba400d86dd0db6015c0588069123224740c280b718561a04b1285332af636f446082270046218c43082fb05f206dc243847f01f615643c787e90e1a162ca199435099d02de1a4801f00361b6c374805700d2061436e80b1013e0cbc30695a1186614bcb1f8c9510c60bcc4038be309a101a60a9806900be168c17984d0816330f410180cd1911027e056835b160a0d6c04ac3550129007e1a5809f003e02c4985409f818219d40568097065e183437480bf016e31240a992570b46027c1bb40c1815a0d541a28c48817f20bc05bc0ad0c1a02c485a8681069634a2058c8650f82217c82e8863100e1e14056834b068a273405a8c48815b1b5c050c6e90239027e179828e812f08cc11a8185046608c41a28a9d2912526c01c409586920612048c091141a312a048c5f5011a56f40488cd0811b006c6d080891b4217d40488cd1012a11cc0464095846a17d419e8481013a091c3bf8499274a2c1a048c47f011b043458340898112015611a93a50c2201543d9408995da145457e40878c1650bc0b4408585ea02b203ec60300ee4fa4475407583a61e1403a818480f7146c0fe40778b62) (ReplayFast.packedGroup 6 0x17ea52801f1b4230ea018c677003e416ca5287031875004e001801f002619dc018805f00de56c482d94a51452019c61b406f80be007c00a84bf0a42072202fc67700be56c482d94a50a2a308451380678c1a589443180bb0309017e25f8517039100c60188013000612fc03385170392145433b95b1065e1a0429983550dde217c82e84bf00be17a4b3389f280bf281c02f8b5a80cf007c00a80030062007c2b4806716d500c643e80138006004c25f8a0d0392007c03a40138062000c03784bf003e004ca6f81c900eb145c03540138ce212fc00f8a011652145c0e495b100262cba037c6710062000c25f806f0a2e0724a6f95b1065e01d4306861b153d01d61aa86810a661bbc42f905d0ff2129492886c910c201d4420807b062e020c28195908107079caee8a1080f7173418840758c7207b41c589ee80df019c25f801f16d6537c0e4806b8a420052033c6810a660d5437788650f82217c82e88610fd2218c4038785097e007c00a84ed0942148426681c9016a537c504403180061a0429986c9003e00c4033833104da0d5497886ef10be4174b3389f91666129400a4067800600c4033801f0a2e0052033c003097e07240118607006228344438c21065e14cc0f395b710c6201c0c281f328fd00c625f85690a42072428a80238c0e007c5068887145230dc009c00f0061000e13a80031b42004c01f84bf00d6019c0e48607004501ae25f801f00d6094428d8a751a7a003c57b406b8ce2007cad88a0d065e1f8461e8c3114563104adb807510c500fe00f8d410152355a009cda1000609d433884bf0c06006c01f8023002656c450694e300d6358454480a1188901ae1978275097e007c36787e1186228ac62080492b6e17d4306869100fe218c40380f52382077c5f8831e804712fc5bc806703922834041401384ea180c33884bf003e0944a5180a31cee008c037806b188a0e6c009406b803e146c0358161186101be00f8d3d00f63102009c06b151235745818be1067a004a035c01f0a360bc2033c01f0a362d9a011c3310cde12fc00f91c50d9a09b43f08a891aba08d42ae86850e4635842fa8022809331145158b2b188252245ca403f803e159c34f913c80073684001801f1a8212fca6f818704a1008e5448785100e2294b0c85a30b6200fc3144003804612fca6f8251069609d400f86810a3629d41018c3104ee46a4037958115ee17845e696550006089ca5d81f11a75008e25f94df04a209d400f851b1a79007e970801f2b4208e4035809f2cde1484033401f80d612fc0118049013a072430380cd097e01ac04e81c9239e194ca6f809f0a661a0402490f710c21fa443188070046007c0568a0709da13240b68a0f075601dc0f3814c815b14cc34b81b113e50276035809f0a661a0402490f710c6201c879801e8093027c00f84bf00d601240e480230a4209ec53140498046007c03594df2116217c82e804914c60176b338b5a809301ac00f908b10c21fa4431878f239e194c33895b1065e537c011966f0d02027c29986e90d9213b4264816d259e0eac03b881905da2d645088b7d153e095c22788528047007cb37806b0d02027c29984bf004628bc845886310c21e143f480490392537c8e78c21165e194c27684c902da30041d58077188e521c0c24049813e008cb3785211841008e035801f0d02027c29984bf21ee218c403802321e60722011d1cf0ca6537c035809f0a661a0487b88610fd2218c403801f08fe59bc0228a2709da13240b68c01075601dc0f395530309007eb37867100d61a0404f85332b7a02b48d695b129be0cbc0588a251646304c2fa860d21ee008c431847322ae1e14403845b00ba0274024801e816319c405695b1065e537c30384bf00d656f405880b30fc2033450240b38fc22d3a058c06b2b7a02c2056c4bf00d60724b37809f2b7a02b429080b19492017c65540ad8a42302204fc6432b42027c13a806b2b7a02b4526805f199102b60568a0b0d2e29aa056c35500be2dd482f8d1e813f19c4ad0966f00d656f46078a2b1852310429e86810bea12a4011886308e62a343c2845b2b6202741978869030901ae6d0806b2cde31140358a890c862de46b0809f1aae46c499980a180aa2c0a04fc2591605026e94b943a80d7057c988806a812b5a146b6406b812a56f40358caf0a423172035d5a1012a01ac6748521047101aead0966f012a56f4321809f0142026c290820b00d6291c5a38c9711724b6402240a1813e190c04a95bd01360284051c68d00f9028605087dd100e028c02284f68147328441b8d70814313b429887eb0992148464e409f8c8659bc04a8b5f03f63094687810f15d90256381912a811f040c2a985492015020e5958a0b019a2dd203fc691010601fc2dc83010d82134427d403d88ee00f451a847f1485022e11a83330d9a183c23f957f0bea20cc41d905d0f0256443e091d3062652841fd83ff08060de413982712a620982023c14109c5005e250866b002d00fe3058d5c806f0d2401b94a5000500de33895b12cde5604555807b154d00c6034832f069202540c280118bea183411a820902a6080c92b92e7214e522c04585ad06ee1cbc1bc400f80d21ba400d8003001e1c140188349065e006c374868d0e0a027c44c835b0bea183401f92f72c6e14bc01b964d06f2120c24487bf100e)) (q (ReplayFast.packedGroup 6 0xc52a405f80062a1a02ec0031781016e0018d0280b3000c68640578006342202ac00319cd01460018b5c809b000c532404b8006308a024c0031959010e0018982807f000c1a68030806f22349ea81cc80631ab435186d301c2057c0c7818b01aa143c9888417015500b681184251dc5008e2a6812d09863dbc1178ee0803f000cab140139432000c50f8527142e14749708a1a8023000c021400f823a000e6d0801f001e00440018a6b14d2145452c4011801e007c0098a7b0022003c00f8013005a008c514402d8c1a007c53a8a0d2b0228ec11f8a1a8047003c00f8a7506aa008c504802d149614d4875885f208e41744ea85c310620532016c00f003e0d54016930b21ae286c08c8a78805b003c00f885f20ba4e944fa4023803e537c51d802d0046218a016c01f14ea4c2cb1b8a1b0a6a012c5254023803e29d430688071489004e008800f002609d401194df05d1008e5428275141619bc2518023105e28ac19889f704da0d54322867f150609fc08c8a5e804709d433786710d9228741ac86832616218442f921104d617745418a2b141a00b2009c0110a2a14bc338800f002608b450695b1065e289c503826d04fe27ca009c51504d100460078a89003e0bba007c013001e368401180110696537c13a801f002a07ec19980071a1e18040da40238006004c0078da1002208d4366801f0dae33a413a826f16be19dc347801b1a1e17d401180892b61008e00f801504ea07ec03e83fd010e342a008c01f00e5003e009800f00460044018801f002a017488888652c821bc2018c01f03fa3082008c013001e537c6348601003e00541fe81fd18420ccc1468ae8801f004c011801f001e537c1338014801f003c008805b16490046018833306aa004402b4031846a183419993a302a61dfc2d1806c801f183419e800f046a4e8c1aa815329161dfc2d1806d00d1003e02d8051003e005429791b1001e4cca011c2750027004c338805f141a56c4018803f009a003c33880132b622834001805f29be0cbc018803f009a008c61482cf0e0601240908915006e079429d84e12ace303c1e08054804700c4a6f8a0d0ce256c402680592912007c0318c2700462e4c167839f00fe05e412f810480c714bc007c1850c1a0cbc119800f040e58fa02cc01f16561454594403f8026017c0188a0d003e00fc02c8063188230dc623852f030a521cac7963e80c7018cb33911110ca007c12c861b1aa61bc46a14063803e2be428a8afe80b3004ca6f801f00c500fe00994df00be00c433895b1141a1c0c00f94e3073e016401f806396ea14545b54059803e1054620403f8ce2007cb33835500b24444967886519ba29dc2d8806b0c12134487682f328c60262018c703003e0e34a6f87030ce256c45068031007e31140508b788063537c381801f0a2a00c202fd1ad002500de303801f1a7a35040668c3080632dbc03280670061004e01b801300be018c00f842880c7004c01b805f0006018c290801f04722fec4e982350666321c317860d02a64e8c00885a30efe31fc036c1bb2165018e009803700be007c290893d12822fec62a808b1b4218ba02fc01f18fa30c469e82031b42350201bcda100265604001801f00be00dc11c8c831746522404b8b3a806f000c009958100be007c01b8d131a7a2f34a44809716cd00de00180132b02017c00f80371a2e2f4c347806d16d6099457c40378c1a29144189047261600da02fc01f1a82148464340559802018c86b402d8c0615b2009c25b002600b428a8b3d17fa0d2c6468055174a459c8888865261601d202ac235066647dc0e78da1114a32443bf83550c1a1bb2025c12102320422020c04b0082153caae402d8a2a000c11c8013012e2cf2009c0030472004c28a8c8d1b423244a44882f1749004e00182390026017c037826d0cde128c0168c9900aa368465040558a5e0eea016c235067a17d402a8da1003600b40e782430efe1264b339498805b0214144802d00ae581c0a9402d8ce200b45d686032166161c09086b327d21382037c05f002619bc25186cb191601bc6448c8d00e2073c85985a302a601d66d08c9080e356bc2ae823504da0cf412187831b42210433f8c9080df017c009856b038601c202fc0130512017c6d080a3192e015c649405f84b22b4402ac2891b42522c1aa80a880a3003c0c240138a2a2ff2001c0030026014428b80030026017c03780550512014401686710006004c02f806f00aa0a240288a0d2b6201d4054809113f101d654b8095189d0156028867700360154ad880750a2a343a03ac01f0a2a01cc0448a6680ab01d400d8051097e007c1058055180e14540fe4055a666291c02a8ad480eb145c028406f8006004c02885150a2e19c4381905b0435017e001801300a21454001801300a208b4a6f801325fe017c5af406b99ba1a341e1807680bf000c009851500a3007c028805f29be019497f8b6e80cb007c50691ad0e0629fc6a380651875017e00d801f0e0601ac643405180be0144033801b0e06007c643823d1a9d019e33b856b003e56c482d870314fe02346a740518cee007c03394df00a2416a033c4bf00be006c00f86cf0e06353c53f8c8716de08d4199834b00ce2f5c90591f70a16041c0e78e77114a44f43c385a310762e2a033c333046a442c38c87b3039e201c85985a31715) (q (ReplayFast.packedGroup 6 0x58c82180b5020a03442ef8237083a00ac03a4003807600d401e8085008208e4004801f00de1844023806b000609b4a31825506520f2401c4047806a00f404280410472058c07d4041807a025c01a8085007601e40398531092600c425f8005206e13b40fd403d806a00f40fd8523192100f601d800900f2011c30780fb003a07ec333803c806b1ba40074031806a042200ed2e100f200ec0048a8b2b42001401881090d1617c49558c170c9a075400e88330cb100c601d848308fe00c2019c04909da031a00dc52502f9006602d804b0b4e0142005c00f04be0dac0048079069e1a2c020801b0dee002c00c805900c600cc0274063820611fc76780c9133a018a02cc1630009013e12f807920064b84249403389d6097c03c92e10926023a00cc0090d16002c00c80670a2a013200cc019016614540254019866600cc00c80dd01be022c04f403381ce0224070808a803308d42fa8019083a00ac01980e901160232005c09100be027400580a9046e10742fa802b014101061b58009008200b413a86670a3a29d45e6951318610106345825f001201e433a815f02c64b840a880052a7a007415d85a30082011c2938c0904ea07d456b4047803e315c0fa8ac68083124c2f8804f29f2067441980410e2209d43338022807301b417a806a804f003c004c16f014e097c013816f00f200ecaa7930d0c22011c004847f007a19a433380928013002401c8519169100e6119802f0c2219a440586d528fa50e41a385a30072120c0e792831739011e02986ea804f0da40b780790d1600ecaa7930d004e017c08080a3015208cc17a888506ae50ec02380a0804f00ec013847f0206018c062835704660bd419e888528760234023c7bf0c3e42ba013c03b0c22009c04f8063018a55fc17a833d0135009e01d8047064e465424d8fe91c9e0d5c06b80270025011e02380590a2a017202cc3571c8e3f3417a8077004f08cc013404781ae3ddc03d403f88d6027201ec02f1d6900ee01f803b007900fe01f8274807b011c01f803d25c20b6c13a4047802a00fe01e8523007a147469e852725c2323201ec03d021e030a01ec0c325c201642908070807713f40874035890611fc039403183f6148c039400380060cc400f40278bea02e2011c02f2cb1002628c800181ea000497082750a4e28f2000c0f5005e00049708030800303d4017815f000206cc886850f0a1a0d3c0b889f921d245fa000c00101ea4b840af8675007a543c03c86d1029e143401386530926121402380091de5000607a802f096a003401780f502be054401e950f00260adc7cf8eed000206a401a90d31ea1000607a803d005e543c0af81511f3e3bb415b84b525c219d4009816f000206040a7910d0a1a270c13e81db00761bd46cd8c8502f2007429383f3004500f60b1802f290200c60b7807d00f2097c249803d1fb500be017834101e900be017832f2a1100be008833506821474514852725c2007a016c5230a32005200bc55b002d00ae1ae843f01dd007e034829317f90076360800d0d75000683980008017007c04e4001a55a0074015899f0302002c21b8175000203b401680fa80031adc000402b82ea4434015401d83060072015c181133e002c21b80fa803b050c0cb819b133e00c400e942129e6053c2869311291a175c2ef8d670056193432993cf07ea042c2cc857f01020db4002810d08c100760c0899f003a03b400280792cee00fc0178d3d0a6e347a01fc43716820d8a00ec181006206744cf92ad007e001403c9623239259dc2308437005e00745a08519190500fe9538165147e4042018c369001d00b628686371acd0076061807f0a2e01c2006c03101da1ab4351801d060a0c1c17f86d300f2053c95e84390ac6057cab4815f001900a607e862c803b13e435686a300621b4c1838305029e4af421c948d004e007435b86b50bbe104420581710a125304076816f086a55140478179037a00a40558663191a2ff456784df012d008e0fd801108e200b40118b40806f00dc5158341013900de19a801e806300c401f80f70cbe03e418e8365017a052401b814e817b00c401f80f701f20d94193815f094e12bc6da94f30a1e105c05e40f7807e1b4c01884ff06362142001c00301ed043e00182a8821b000c22e41098006568a083c00303b104160018980814f000c053410380063d0a080c0032ae503f6001945481f7000c23240f580064b2a079c003247503c6001919281db000c38240eb80063552074c00313b9039e00188ba81cb000c4d440e38006269a070c003117d037e001890081bb000c47e40db8006261a06cc0031731035e0018bd481ab000c57d40d180062a82067c00315e5033600189948197000c4c940c980063052063c003197103160018b508187000c6af40c1800634fa05fc003137902ee00189b8816f000c61640b580062cc2059c003187102c60018d10815b000c57540a980062f7a051c00316ed02860018d5a813f000c5da409d8006310a04cc0031a41025e0018c8e812b000c665409180062c02046c00319a902260018ade810f000c69740858006328a041c003198501fe0018d4c80fb000c1a6407b80062db203bc003142501d60018b8280e7000c62d40718006327a037c00315a501b60018baa80d7000c5a2406980063012033c00314f901960018a7080c7) (ReplayFast.packedGroup 5 0xec00780030002002400692e1000a02cc28a809c800b0004004800d25c203c403c8005012a02ec05f80c100be00dc30784010bea08d404883532b2200843c587bd106602bc052837906ee01149778213026a11f2002c0030002002400692e1000a000c0008009001a4b8403c8353000e145404140078a2a038c0728012800b145406a40038006000402880070092183c005805504ea009c02586cd066209b400880b1002e4b840028015080200643428057015a4e9411b88670f665694179864700b5006602480510016015413a804b0022005c05892e1002a100407980050a6202b4028804b04da0cc423f860f00864e944338dfb04aa1ecc3d882f3026a06dc3c787dd100e006432380a508aa16f402b81ef273d0046136833108fe1a041aa945d00c1002e005804b001202c4417804d29120172005c60f066209b400580b1015a37ec12a832907920172005c33106aa09d429a95db01a6217c403905d13aa170c0a6400780f2003a001c0010016012c001804900f202c41aa860d01b6010c02680110bea08d49d1815324ae20c41bb83790c5a0864012400380020134005804b01b6010c13a808b06a602b2000c00f005e002403c8001003a000c5a58c0f1e5a09b4427849907162b6a001c01d00020024001802f000e006c427849916ce30c4136838b15ed006e94c8b66800f00740008007077e008a003c4010c1e00740008009005e17c4363885700fa001c407801b023e08d44fb401b830a08cc515400180f20024001801d04ea199c0298c310002006ca89800505ce2f3200ec0030059006e00485f1005a03d401f82750592199c28e88572a2632f44038bcd2a6653e2001d2e10036000a005c00b23c9005e007800d802e003400180790062124c1b58079000a4104304801d012a0324044803306a640aa00ed03b000a007401583fb207600142f9801f019e021c2ae8d9c803f23fc29884ed1d4640b405686cd07f617cc11b824d0b9e1f7c07f401d87f617cc04e809101421b3411b94e5106243ca00bc00d01f6007400f809d013202a403c809504ea183c0488615014210cc0758029002e20d200fc00d000a000c00f802b816e01e4064804b09da23fa00fc0fb003a003400280030be601e4249802b020e00cc1fd8351006a13b4298801f015900d606580cd01160192015c25f2005007e7518d9c8027022c033400d802601e4018849301f656740068163020a01f480a401385e6007c03c8031092600ac00980d906d600d2009c079006a0d3c1b580dd01be027c0458012806b56142ef904301f500ae054809d01220dac17583531fd208746b4401f85ea000c2f980fb0d2a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32207 : (runProg 6 (evenMask 217) (s32207,get4 s32207 0) p32207).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z232 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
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
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4225 := (m.poolC true [22, 47] [1] 0 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4227 := (m.poolC true [22, 47] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4479 := (m.poolC true [37, 42] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4483 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 61] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  intro h15 h24 h32 h46 h64 h78 h79 h86 h87 h96 h106 h111 h112 h120 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s32207 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3753,(R (R Z7672 u24 24) u64 64),(R u1 Z4 1)⟩,⟨Z958,(R Z5074 u86 86),Z958,Z958⟩,⟨(R u53 Z1885 53),Z5527,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2763 53),(R Z6302 u24 24),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z172 68),(R Z4154 u86 86),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u121 Z1277 121),(R (R Z5172 u86 86) u112 112),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2040,Z5682,Z2040,Z2040⟩,⟨(R u57 Z3011 57),Z6561,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z461 u14 14),Z4363,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u124 Z1429 124),(R (R Z5296 u87 87) u112 112),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R u46 Z2299 46),(R (R Z5775 u106 106) u120 120),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨(R Z3263 u111 111),(R Z6972 u24 24),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R u78 Z689 78),(R (R Z4576 u106 106) u120 120),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u65 Z1689 65),Z5407,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2608,Z5974,Z2608,Z2608⟩,⟨Z3528,(R Z7428 u24 24),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3797,Z7743,(R u65 Z26 65)⟩,⟨(R u68 Z1006 68),(R Z5101 u86 86),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u46 Z1935 46),(R (R Z5547 u106 106) u120 120),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u117 Z2844 117),Z6362,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R Z249 u14 14),(R Z4206 u87 87),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1317,(R Z5206 u87 87),Z1317,Z1317⟩,⟨(R u57 Z2086 57),(R Z5704 u120 120),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u124 Z3084 124),Z6654,(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R u79 Z538 79),(R Z4406 u120 120),(R u79 Z538 79),(R u79 Z538 79)⟩,⟨Z1479,Z5328,Z1479,Z1479⟩,⟨(R u46 Z2359 46),(R Z5800 u112 112),(R u46 Z2359 46),(R u46 Z2359 46)⟩,⟨Z3355,Z7071,Z3355,Z3355⟩⟩,⟨⟨(R u79 Z743 79),Z4629,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1760 u106 106),Z5445,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2665,Z6042,Z2665,Z2665⟩,⟨Z3577,(R Z7480 u111 111),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3837,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z1097 u24 24),(R Z5133 u86 86),(R Z1097 u24 24),(R Z1097 u24 24)⟩,⟨Z1977,(R (R Z5568 u112 112) u120 120),Z1977,Z1977⟩,⟨(R u57 Z2927 57),(R Z6450 u24 24),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4250 u87 87),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1341,(R (R Z5231 u87 87) u120 120),Z1341,Z1341⟩,⟨Z2194,(R Z5728 u120 120),Z2194,Z2194⟩,⟨(R u124 Z3102 124),(R Z6767 u24 24),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R u68 Z581 68),Z4483,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u32 Z1515 32),Z5358,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R Z2424 u15 15),(R Z5822 u112 112),(R Z2424 u15 15),(R Z2424 u15 15)⟩,⟨Z3413,Z7143,Z3413,Z3413⟩⟩,⟨⟨(R u65 Z840 65),(R Z4669 u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1808,(R Z5471 u106 106),Z1808,Z1808⟩,⟨(R u53 Z2723 53),Z6110,(R u53 Z2723 53),(R u53 Z2723 53)⟩,⟨Z3619,(R (R Z7577 u24 24) u64 64),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3883,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R (R (R Z1231 u86 86) u87 87) u120 120),(R (R Z5152 u86 86) u106 106),(R (R (R Z1231 u86 86) u87 87) u120 120),(R (R (R Z1231 u86 86) u87 87) u120 120)⟩,⟨Z2013,(R Z5664 u106 106),Z2013,Z2013⟩,⟨(R u121 Z2945 121),(R (R Z6492 u24 24) u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z384,Z4306,Z384,Z384⟩,⟨Z1384,(R Z5267 u87 87),Z1384,Z1384⟩,⟨(R Z2237 u111 111),(R (R Z5754 u106 106) u112 112),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3206,Z6842,Z3206,Z3206⟩⟩,⟨⟨(R u78 Z631 78),Z4536,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1568,Z5382,Z1568,Z1568⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R Z5849 u112 112) u120 120),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3469,(R Z7282 u64 64),Z3469,Z3469⟩⟩,⟨⟨(R Z913 u86 86),Z4706,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u4 Z1838 4),(R Z5493 u112 112),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2745 117),Z6194,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3689,(R Z7650 u24 24),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3763,(R (R Z7677 u24 24) u64 64),(R u1 Z12 1)⟩,⟨(R Z968 u87 87),(R Z5080 u86 86),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨(R u117 Z1903 117),(R Z5532 u106 106),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2806,Z6314,Z2806,Z2806⟩⟩,⟨⟨(R u1 Z180 1),(R (R Z4164 u86 86) u112 112),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1288,(R (R Z5177 u86 86) u112 112),Z1288,Z1288⟩,⟨Z2050,(R Z5687 u112 112),Z2050,Z2050⟩,⟨(R u57 Z3015 57),Z6578,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u78 Z478 78),Z4376,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R Z1441 u96 96),(R (R Z5303 u87 87) u120 120),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2339,(R Z5781 u106 106),Z2339,Z2339⟩,⟨Z3318,(R Z6976 u24 24),Z3318,Z3318⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R Z4584 u106 106),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R u65 Z1700 65),(R Z5414 u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2613,Z5989,Z2613,Z2613⟩,⟨Z3536,(R (R Z7433 u24 24) u64 64),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3803,(R Z7762 u64 64),(R u65 Z30 65)⟩,⟨(R u68 Z1013 68),(R Z5107 u86 86),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1954,(R Z5552 u112 112),Z1954,Z1954⟩,⟨(R (R Z2881 u24 24) u64 64),(R Z6390 u111 111),(R (R Z2881 u24 24) u64 64),(R (R Z2881 u24 24) u64 64)⟩⟩,⟨⟨(R u78 Z269 78),(R Z4220 u87 87),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1325,(R (R Z5212 u87 87) u106 106),Z1325,Z1325⟩,⟨(R u121 Z2123 121),(R Z5712 u106 106),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u124 Z3089 124),(R Z6670 u64 64),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u4 Z551 4),Z4470,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1497,Z5332,Z1497,Z1497⟩,⟨(R u46 (R Z2372 u14 14) 46),Z5805,(R u46 (R Z2372 u14 14) 46),(R u46 (R Z2372 u14 14) 46)⟩,⟨Z3373,(R Z7108 u24 24),Z3373,Z3373⟩⟩,⟨⟨(R (R u79 Z753 79) u111 111),Z4643,(R (R u79 Z753 79) u111 111),(R (R u79 Z753 79) u111 111)⟩,⟨(R Z1764 u106 106),Z5449,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2673,Z6058,Z2673,Z2673⟩,⟨Z3586,(R Z7503 u24 24),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3861,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1101,(R (R Z5138 u86 86) u106 106),Z1101,Z1101⟩,⟨Z1984,Z5575,Z1984,Z1984⟩,⟨(R u121 Z2931 121),(R Z6458 u24 24),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z347 4),Z4266,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1355,(R (R Z5248 u87 87) u106 106),Z1355,Z1355⟩,⟨Z2210,(R (R Z5734 u112 112) u120 120),Z2210,Z2210⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6800,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u68 Z589 68),Z4490,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u78 Z1536 78),Z5365,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u46 Z2456 46),(R Z5828 u120 120),(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3420,Z7194,Z3420,Z3420⟩⟩,⟨⟨(R u65 Z851 65),(R Z4678 u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1816,(R Z5477 u120 120),Z1816,Z1816⟩,⟨(R u53 Z2729 53),Z6126,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3635,(R Z7630 u111 111),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4122 u86 86) u87 87),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1235,(R Z5157 u86 86),Z1235,Z1235⟩,⟨(R Z2025 u111 111),(R (R Z5668 u106 106) u120 120),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u57 Z2953 57),Z6510,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4316,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1389,(R (R (R Z5273 u87 87) u106 106) u120 120),Z1389,Z1389⟩,⟨(R Z2241 u111 111),(R Z5760 u106 106),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3211,(R Z6862 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R u79 Z638 79),Z4548,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u79 Z1595 79),Z5391,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5856,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3473,(R Z7337 u24 24),Z3473,Z3473⟩⟩,⟨⟨Z917,(R Z4718 u120 120),Z917,Z917⟩,⟨(R u68 Z1854 68),Z5498,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2751 117),Z6226,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3719,(R Z7654 u24 24),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3780,(R (R (R Z7686 u24 24) u64 64) u111 111),(R u1 Z17 1)⟩,⟨(R u4 Z978 4),(R (R Z5084 u86 86) u120 120),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 Z1911 117),Z5536,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2810 53),Z6330,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z4174 u86 86) u120 120),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1302,(R Z5185 u86 86),Z1302,Z1302⟩,⟨Z2060,(R Z5692 u112 112),Z2060,Z2060⟩,⟨(R u124 (R u121 Z3029 121) 124),Z6606,(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩,⟨⟨(R Z515 u15 15),Z4392,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1464,(R (R Z5309 u87 87) u120 120),Z1464,Z1464⟩,⟨(R Z2346 u110 110),(R Z5788 u106 106),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3331,Z7009,Z3331,Z3331⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R Z4606 u120 120),(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨Z1729,Z5422,Z1729,Z1729⟩,⟨Z2639,Z6006,Z2639,Z2639⟩,⟨Z3543,(R Z7450 u111 111),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3826,(R Z7800 u111 111),(R u65 Z34 65)⟩,⟨Z1023,(R Z5113 u86 86),Z1023,Z1023⟩,⟨Z1966,(R Z5559 u112 112),Z1966,Z1966⟩,⟨(R (R Z2885 u24 24) u64 64),Z6406,(R (R Z2885 u24 24) u64 64),(R (R Z2885 u24 24) u64 64)⟩⟩,⟨⟨(R Z302 u15 15),(R Z4230 u87 87),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1330,(R Z5220 u87 87),Z1330,Z1330⟩,⟨(R Z2131 u106 106),Z5717,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u124 Z3094 124),(R Z6719 u24 24),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4475 u106 106),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u32 Z1501 32),Z5338,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2406,Z5810,Z2406,Z2406⟩,⟨Z3380,(R (R Z7115 u24 24) u111 111),Z3380,Z3380⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R Z4652 u112 112),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨Z1787,Z5456,Z1787,Z1787⟩,⟨(R u124 Z2694 124),Z6074,(R u124 Z2694 124),(R u124 Z2694 124)⟩,⟨Z3593,(R (R Z7511 u24 24) u64 64),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3874,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1150 u24 24),(R Z5143 u86 86),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z1992,(R Z5653 u106 106),Z1992,Z1992⟩,⟨(R u121 Z2936 121),(R Z6470 u24 24),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4276 u106 106),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1369,(R (R Z5254 u87 87) u120 120),Z1369,Z1369⟩,⟨Z2217,Z5742,Z2217,Z2217⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z6820 u24 24),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4506,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R u32 Z1554 32),Z5371,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2463,(R Z5838 u112 112),Z2463,Z2463⟩,⟨Z3427,(R Z7228 u24 24),Z3427,Z3427⟩⟩,⟨⟨Z871,Z4692,Z871,Z871⟩,⟨(R u4 Z1825 4),Z5483,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2737 117),Z6142,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3644,(R (R Z7640 u24 24) u111 111),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4132 u86 86),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u57 Z1253 57),(R Z5163 u86 86),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2029 u111 111),(R Z5673 u112 112),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u124 (R u121 Z2973 121) 124),Z6537,(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4344 u112 112),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1393,(R (R Z5281 u87 87) u120 120),Z1393,Z1393⟩,⟨(R Z2266 u60 60),(R (R Z5764 u106 106) u120 120),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R Z3235 u64 64),Z6902,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z644,(R Z4560 u106 106),Z644,Z644⟩,⟨(R u32 Z1609 32),(R Z5397 u112 112),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2582,(R Z5865 u120 120),Z2582,Z2582⟩,⟨Z3491,Z7400,Z3491,Z3491⟩⟩,⟨⟨Z935,(R (R Z5059 u86 86) u87 87),Z935,Z935⟩,⟨(R u68 Z1862 68),(R Z5505 u120 120),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2755 53),Z6253,(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3727,(R Z7660 u24 24),Z3727,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3789,Z7697,(R u65 Z22 65)⟩,⟨(R u4 Z990 4),(R (R Z5092 u86 86) u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1924,(R Z5542 u106 106),Z1924,Z1924⟩,⟨(R u53 Z2820 53),Z6350,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4190 u87 87),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1310,(R Z5194 u87 87),Z1310,Z1310⟩,⟨(R (R Z2080 u112 112) u120 120),(R Z5698 u120 120),(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨(R u121 Z3039 121),Z6630,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z529,Z4397,Z529,Z529⟩,⟨Z1473,Z5318,Z1473,Z1473⟩,⟨(R u46 Z2351 46),Z5795,(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨Z3341,Z7042,Z3341,Z3341⟩⟩,⟨⟨(R u79 Z736 79),(R Z4623 u112 112),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨Z1737,Z5429,Z1737,Z1737⟩,⟨Z2660,(R Z6026 u64 64),Z2660,Z2660⟩,⟨Z3568,Z7472,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3830,(R (R Z7841 u64 64) u111 111),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1067 117),(R Z5129 u86 86),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1973,Z5564,Z1973,Z1973⟩,⟨(R u57 Z2918 57),Z6422,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u79 Z316 79),(R (R Z4238 u87 87) u120 120),(R u79 Z316 79),(R u79 Z316 79)⟩,⟨Z1337,(R (R Z5225 u87 87) u106 106),Z1337,Z1337⟩,⟨Z2151,Z5723,Z2151,Z2151⟩,⟨(R u124 Z3098 124),Z6740,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u4 Z566 4),Z4479,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1507,Z5354,Z1507,Z1507⟩,⟨Z2413,(R Z5817 u112 112),Z2413,Z2413⟩,⟨Z3386,(R Z7127 u64 64),Z3386,Z3386⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R Z4665 u112 112),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨Z1797,(R (R Z5466 u106 106) u112 112),Z1797,Z1797⟩,⟨(R u124 Z2707 124),Z6094,(R u124 Z2707 124),(R u124 Z2707 124)⟩,⟨Z3613,(R Z7568 u24 24),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3879,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨(R Z1154 u24 24),(R (R Z5148 u86 86) u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2004,Z5657,Z2004,Z2004⟩,⟨(R u121 Z2940 121),(R Z6486 u24 24),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z373 68),Z4290,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1377,(R Z5260 u87 87),Z1377,Z1377⟩,⟨Z2225,(R Z5748 u120 120),Z2225,Z2225⟩,⟨(R Z3180 u64 64),(R (R Z6826 u24 24) u111 111),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),Z4520,(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨(R u32 Z1560 32),(R Z5376 u106 106),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2472,(R (R Z5843 u112 112) u120 120),Z2472,Z2472⟩,⟨Z3443,(R (R Z7235 u24 24) u111 111),Z3443,Z3443⟩⟩,⟨⟨Z892,Z4701,Z892,Z892⟩,⟨(R u4 Z1833 4),(R Z5488 u112 112),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2741 117),Z6174,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3651,(R Z7644 u24 24),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4146 u86 86),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u121 Z1270 121),(R Z5167 u86 86),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2033,Z5678,Z2033,Z2033⟩,⟨(R u121 Z2979 121),Z6545,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4354 u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u32 Z1405 32),(R (R Z5288 u87 87) u120 120),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R u124 Z2278 124),(R (R Z5769 u106 106) u112 112),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R Z3258 u111 111),(R Z6934 u24 24),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨(R u78 Z681 78),(R Z4567 u106 106),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R (R u32 (R Z1630 u24 24) 32) u64 64),(R Z5402 u112 112),(R (R u32 (R Z1630 u24 24) 32) u64 64),(R (R u32 (R Z1630 u24 24) 32) u64 64)⟩,⟨Z2601,Z5958,Z2601,Z2601⟩,⟨Z3501,(R Z7423 u24 24),Z3501,Z3501⟩⟩,⟨⟨Z943,(R (R Z5067 u86 86) u87 87),Z943,Z943⟩,⟨Z1871,Z5523,Z1871,Z1871⟩,⟨(R u53 Z2759 53),Z6274,(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3735,(R (R Z7666 u24 24) u64 64),Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3754,(R Z7673 u24 24),(R u1 Z5 1)⟩,⟨(R Z964 u87 87),(R Z5076 u86 86),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R u53 Z1887 53),(R Z5528 u120 120),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u117 Z2784 117),Z6306,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u68 Z173 68),(R Z4160 u86 86),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u121 Z1279 121),(R (R Z5173 u86 86) u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2044,(R Z5683 u120 120),Z2044,Z2044⟩,⟨(R u57 Z3012 57),Z6562,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R Z462 u14 14),Z4366,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u124 Z1430 124),(R (R Z5297 u87 87) u112 112),(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨(R u46 Z2304 46),(R Z5777 u106 106),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨(R u124 Z3291 124),(R Z6973 u24 24),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R u78 Z690 78),(R Z4581 u106 106),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u65 Z1692 65),Z5410,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2609,Z5978,Z2609,Z2609⟩,⟨Z3530,(R Z7429 u24 24),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3799,Z7754,(R u65 Z27 65)⟩,⟨(R u68 Z1008 68),(R Z5103 u86 86),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1937,(R Z5549 u106 106),Z1937,Z1937⟩,⟨(R u117 Z2846 117),Z6374,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R Z250 u14 14),(R Z4210 u87 87),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1319,(R Z5207 u87 87),Z1319,Z1319⟩,⟨(R u57 Z2089 57),Z5707,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u124 Z3085 124),(R Z6661 u111 111),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z543,Z4414,Z543,Z543⟩,⟨Z1487,Z5329,Z1487,Z1487⟩,⟨(R u46 Z2360 46),(R Z5801 u112 112),(R u46 Z2360 46),(R u46 Z2360 46)⟩,⟨Z3357,Z7072,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z745 79),Z4632,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1761,Z5446,Z1761,Z1761⟩,⟨Z2666,Z6046,Z2666,Z2666⟩,⟨Z3581,(R (R Z7487 u64 64) u111 111),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3839,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z1098 u24 24),(R (R Z5134 u86 86) u120 120),(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨Z1979,(R Z5570 u112 112),Z1979,Z1979⟩,⟨(R u57 Z2928 57),(R Z6453 u24 24),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4252 u87 87),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1346,(R Z5233 u87 87),Z1346,Z1346⟩,⟨Z2196,Z5730,Z2196,Z2196⟩,⟨(R u124 Z3103 124),(R Z6781 u24 24),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4486 u112 112),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1518,(R Z5359 u120 120),Z1518,Z1518⟩,⟨(R Z2425 u15 15),(R Z5824 u120 120),(R Z2425 u15 15),(R Z2425 u15 15)⟩,⟨Z3415,Z7146,Z3415,Z3415⟩⟩,⟨⟨(R u65 Z843 65),(R Z4670 u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1813,(R Z5474 u112 112),Z1813,Z1813⟩,⟨(R u53 Z2725 53),Z6114,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3620,Z7592,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3884,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R (R (R (R Z1232 u86 86) u87 87) u96 96) u120 120),(R (R (R Z5153 u86 86) u106 106) u120 120),(R (R (R (R Z1232 u86 86) u87 87) u96 96) u120 120),(R (R (R (R Z1232 u86 86) u87 87) u96 96) u120 120)⟩,⟨Z2016,(R (R Z5665 u106 106) u112 112),Z2016,Z2016⟩,⟨Z2946,Z6493,Z2946,Z2946⟩⟩,⟨⟨Z387,Z4310,Z387,Z387⟩,⟨Z1386,(R (R Z5269 u87 87) u106 106),Z1386,Z1386⟩,⟨(R Z2238 u111 111),(R Z5755 u106 106),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R Z3207 u110 110),Z6843,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R u78 Z633 78),(R Z4538 u120 120),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1571,(R Z5383 u112 112),Z1571,Z1571⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z5852 u112 112),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3470,(R Z7332 u24 24),Z3470,Z3470⟩⟩,⟨⟨Z914,Z4708,Z914,Z914⟩,⟨(R u68 Z1848 68),Z5494,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2747 117),Z6206,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3691,(R (R Z7651 u24 24) u64 64),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3775,(R (R Z7679 u24 24) u111 111),(R u1 Z13 1)⟩,⟨(R Z969 u87 87),(R (R Z5081 u86 86) u112 112),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u117 Z1905 117),Z5533,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2807 53),Z6318,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u1 Z182 1),(R Z4166 u86 86),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1296,(R Z5181 u86 86),Z1296,Z1296⟩,⟨Z2052,(R Z5688 u112 112),Z2052,Z2052⟩,⟨(R u124 (R u121 Z3026 121) 124),Z6582,(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R Z490 u106 106),Z4380,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1447,(R Z5305 u87 87),Z1447,Z1447⟩,⟨(R (R Z2342 u110 110) u111 111),(R Z5782 u106 106),(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨Z3319,(R (R Z6979 u24 24) u111 111),Z3319,Z3319⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R Z4588 u106 106),(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨(R u65 Z1703 65),Z5417,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2623,Z5994,Z2623,Z2623⟩,⟨Z3538,Z7434,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3806,Z7782,(R u65 Z31 65)⟩,⟨(R u68 Z1015 68),(R (R Z5108 u86 86) u112 112),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1957,Z5553,Z1957,Z1957⟩,⟨(R Z2882 u24 24),Z6394,(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R Z277 u86 86),(R (R Z4225 u87 87) u112 112),(R Z277 u86 86),(R Z277 u86 86)⟩,⟨Z1326,(R Z5214 u87 87),Z1326,Z1326⟩,⟨(R u121 Z2125 121),(R (R Z5713 u106 106) u120 120),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u124 Z3090 124),Z6682,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R u4 Z554 4),Z4472,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1498,(R Z5333 u112 112),Z1498,Z1498⟩,⟨Z2402,Z5806,Z2402,Z2402⟩,⟨Z3375,(R Z7109 u24 24),Z3375,Z3375⟩⟩,⟨⟨(R (R u79 Z754 79) u111 111),Z4644,(R (R u79 Z754 79) u111 111),(R (R u79 Z754 79) u111 111)⟩,⟨Z1765,Z5452,Z1765,Z1765⟩,⟨Z2678,Z6061,Z2678,Z2678⟩,⟨Z3587,(R Z7504 u24 24),Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3866,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1102 u24 24),(R Z5140 u86 86),(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨Z1985,Z5576,Z1985,Z1985⟩,⟨(R u121 Z2932 121),(R Z6462 u24 24),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z352 4),Z4267,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1358,(R Z5249 u87 87),Z1358,Z1358⟩,⟨Z2212,(R Z5736 u112 112),Z2212,Z2212⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z6806 u24 24),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u68 Z590 68),Z4491,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u78 Z1545 78),(R Z5366 u112 112),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u46 Z2458 46),Z5830,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3422,Z7196,Z3422,Z3422⟩⟩,⟨⟨(R u65 Z854 65),Z4686,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1817,Z5479,Z1817,Z1817⟩,⟨(R u53 Z2732 53),Z6129,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3639,(R Z7633 u24 24),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4126 u86 86),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u57 Z1239 57),(R (R Z5158 u86 86) u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2026,(R Z5670 u106 106),Z2026,Z2026⟩,⟨(R u57 Z2954 57),Z6526,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4322,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1390,(R (R Z5275 u87 87) u106 106),Z1390,Z1390⟩,⟨Z2242,(R (R Z5761 u106 106) u112 112),Z2242,Z2242⟩,⟨(R Z3232 u64 64),(R Z6871 u111 111),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u79 Z639 79),Z4552,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R u79 Z1598 79),(R Z5393 u120 120),(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨Z2560,(R Z5858 u120 120),Z2560,Z2560⟩,⟨Z3475,(R (R Z7340 u24 24) u111 111),Z3475,Z3475⟩⟩,⟨⟨Z922,(R Z4720 u120 120),Z922,Z922⟩,⟨(R u68 Z1857 68),Z5501,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2752 117),Z6234,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3721,(R (R Z7657 u24 24) u111 111),Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3784,(R (R Z7687 u24 24) u64 64),(R u1 Z18 1)⟩,⟨(R u4 Z980 4),(R Z5086 u86 86),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1913 117),(R Z5538 u120 120),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2817 53),(R Z6338 u111 111),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4182 u86 86),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1305,(R Z5186 u86 86),Z1305,Z1305⟩,⟨(R (R Z2077 u112 112) u120 120),(R Z5694 u120 120),(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,⟨(R u121 Z3036 121),Z6610,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R Z518 u15 15),(R Z4393 u112 112),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1469,(R Z5312 u87 87),Z1469,Z1469⟩,⟨(R Z2347 u111 111),(R Z5789 u112 112),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3335,Z7010,Z3335,Z3335⟩⟩,⟨⟨(R u79 Z732 79),Z4613,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨Z1734,Z5423,Z1734,Z1734⟩,⟨Z2645,Z6010,Z2645,Z2645⟩,⟨Z3563,(R Z7452 u64 64),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3827,(R Z7805 u111 111),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1027 53),(R Z5114 u86 86),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1969,Z5560,Z1969,Z1969⟩,⟨(R u57 Z2914 57),Z6409,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z303 u15 15),(R Z4233 u87 87),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1331,(R Z5221 u87 87),Z1331,Z1331⟩,⟨(R u46 Z2147 46),(R Z5718 u112 112),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u124 Z3095 124),Z6733,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4476 u106 106),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u32 Z1502 32),Z5339,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2407,(R Z5812 u120 120),Z2407,Z2407⟩,⟨Z3382,(R (R Z7117 u24 24) u64 64),Z3382,Z3382⟩⟩,⟨⟨Z758,(R Z4653 u112 112),Z758,Z758⟩,⟨Z1788,(R Z5457 u112 112),Z1788,Z1788⟩,⟨(R u124 Z2700 124),Z6078,(R u124 Z2700 124),(R u124 Z2700 124)⟩,⟨Z3594,Z7526,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3875,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R Z1151 u24 24),(R (R Z5144 u86 86) u120 120),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z1995,Z5654,Z1995,Z1995⟩,⟨(R u121 Z2937 121),(R Z6471 u24 24),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4285 u112 112),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1373,(R Z5256 u87 87),Z1373,Z1373⟩,⟨Z2219,(R Z5743 u120 120),Z2219,Z2219⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z6821 u24 24),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4508,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u32 Z1555 32),Z5372,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u46 Z2465 46),(R (R Z5839 u112 112) u120 120),(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3428,(R Z7229 u24 24),Z3428,Z3428⟩⟩,⟨⟨Z882,(R Z4693 u120 120),Z882,Z882⟩,⟨(R u4 Z1827 4),(R Z5484 u120 120),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2738 117),Z6146,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3645,(R Z7641 u24 24),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4134 u86 86),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u57 Z1254 57),(R Z5164 u86 86),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2030,Z5674,Z2030,Z2030⟩,⟨(R u124 (R u121 Z2974 121) 124),Z6538,(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R u65 Z424 65),Z4346,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1394,(R Z5283 u87 87),Z1394,Z1394⟩,⟨(R Z2267 u60 60),(R Z5766 u106 106),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3237,Z6904,Z3237,Z3237⟩⟩,⟨⟨Z645,(R (R Z4561 u106 106) u112 112),Z645,Z645⟩,⟨(R u32 Z1612 32),(R Z5398 u112 112),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2585,Z5868,Z2585,Z2585⟩,⟨Z3495,Z7401,Z3495,Z3495⟩⟩,⟨⟨Z938,(R (R (R Z5063 u86 86) u87 87) u106 106),Z938,Z938⟩,⟨(R u68 Z1863 68),Z5508,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2756 53),Z6258,(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3729,(R Z7661 u24 24),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3792,Z7703,(R u65 Z23 65)⟩,⟨(R u68 Z999 68),(R Z5094 u86 86),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1928,(R Z5543 u106 106),Z1928,Z1928⟩,⟨(R u53 Z2821 53),(R Z6354 u24 24),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z225,(R Z4194 u87 87),Z225,Z225⟩,⟨Z1313,(R Z5196 u87 87),Z1313,Z1313⟩,⟨(R (R Z2081 u112 112) u120 120),Z5700,(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨(R u121 Z3040 121),Z6634,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u79 Z531 79),Z4398,(R u79 Z531 79),(R u79 Z531 79)⟩,⟨Z1474,Z5321,Z1474,Z1474⟩,⟨(R u46 Z2353 46),(R Z5796 u112 112),(R u46 Z2353 46),(R u46 Z2353 46)⟩,⟨Z3351,(R Z7056 u24 24),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z737 79),(R Z4624 u112 112),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨Z1738,Z5430,Z1738,Z1738⟩,⟨Z2661,Z6030,Z2661,Z2661⟩,⟨Z3570,Z7474,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3832,(R (R Z7847 u64 64) u111 111),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1069 117),(R Z5130 u86 86),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z1974 u110 110),Z5565,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u57 Z2920 57),Z6426,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u79 Z322 79),(R Z4245 u87 87),(R u79 Z322 79),(R u79 Z322 79)⟩,⟨Z1338,(R Z5226 u87 87),Z1338,Z1338⟩,⟨(R u46 Z2154 46),Z5724,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u124 Z3099 124),Z6742,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u68 Z574 68),Z4480,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1509,Z5355,Z1509,Z1509⟩,⟨Z2415,(R Z5818 u112 112),Z2415,Z2415⟩,⟨Z3388,Z7129,Z3388,Z3388⟩⟩,⟨⟨(R u79 (R u78 Z785 78) 79),(R Z4666 u112 112),(R u79 (R u78 Z785 78) 79),(R u79 (R u78 Z785 78) 79)⟩,⟨Z1802,(R Z5467 u106 106),Z1802,Z1802⟩,⟨(R Z2715 u120 120),(R Z6098 u64 64),(R Z2715 u120 120),(R Z2715 u120 120)⟩,⟨Z3614,(R Z7572 u24 24),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3880,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1155,(R (R Z5149 u86 86) u106 106),Z1155,Z1155⟩,⟨Z2007,Z5661,Z2007,Z2007⟩,⟨(R u121 Z2942 121),(R (R Z6489 u24 24) u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z377 68),Z4293,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1378,(R (R Z5261 u87 87) u112 112),Z1378,Z1378⟩,⟨Z2230,(R Z5749 u120 120),Z2230,Z2230⟩,⟨Z3197,(R Z6827 u24 24),Z3197,Z3197⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),Z4524,(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨(R u32 Z1562 32),(R (R Z5378 u106 106) u120 120),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z5845 u112 112),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3445,(R (R Z7237 u24 24) u64 64),Z3445,Z3445⟩⟩,⟨⟨Z899,Z4702,Z899,Z899⟩,⟨(R u4 Z1834 4),(R Z5489 u112 112),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2742 117),Z6178,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3663,(R Z7646 u24 24),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4148 u86 86),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u121 Z1271 121),(R (R Z5168 u86 86) u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2034,Z5679,Z2034,Z2034⟩,⟨(R u121 Z2981 121),Z6549,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4356 u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u32 Z1406 32),(R Z5290 u87 87),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R (R Z2290 u106 106) u112 112),(R (R (R Z5770 u106 106) u112 112) u120 120),(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨Z3259,(R Z6947 u24 24),Z3259,Z3259⟩⟩,⟨⟨(R u78 Z683 78),(R Z4568 u106 106),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R (R u32 (R Z1631 u24 24) 32) u64 64),Z5403,(R (R u32 (R Z1631 u24 24) 32) u64 64),(R (R u32 (R Z1631 u24 24) 32) u64 64)⟩,⟨Z2602,Z5962,Z2602,Z2602⟩,⟨Z3505,(R Z7424 u24 24),Z3505,Z3505⟩⟩,⟨⟨Z945,(R (R (R Z5069 u86 86) u87 87) u120 120),Z945,Z945⟩,⟨(R u53 Z1874 53),Z5524,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2760 53),Z6286,(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3739,(R Z7667 u24 24),Z3739,Z3739⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3756,(R (R Z7675 u24 24) u111 111),(R u1 Z8 1)⟩,⟨(R Z966 u87 87),(R Z5077 u86 86),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1893,Z5530,Z1893,Z1893⟩,⟨(R u117 Z2785 117),Z6309,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z174 68),(R (R Z4161 u86 86) u112 112),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u121 Z1280 121),(R (R (R Z5174 u86 86) u112 112) u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2046,Z5685,Z2046,Z2046⟩,⟨(R u57 Z3013 57),(R Z6565 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R Z466 u14 14),Z4368,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R u124 Z1435 124),(R Z5301 u87 87),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2310,(R Z5778 u106 106),Z2310,Z2310⟩,⟨(R (R (R Z3314 u96 96) u112 112) u120 120),(R Z6974 u24 24),(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩,⟨⟨(R u78 Z692 78),(R Z4582 u106 106),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u65 Z1694 65),Z5411,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2610,(R Z5982 u24 24),Z2610,Z2610⟩,⟨Z3531,(R (R Z7431 u24 24) u111 111),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3800,(R Z7758 u64 64),(R u65 Z28 65)⟩,⟨(R u68 Z1010 68),(R Z5104 u86 86),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u46 Z1939 46),(R Z5550 u106 106),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R (R Z2857 u87 87) u120 120),Z6378,(R (R Z2857 u87 87) u120 120),(R (R Z2857 u87 87) u120 120)⟩⟩,⟨⟨(R Z253 u14 14),(R (R Z4214 u87 87) u106 106),(R Z253 u14 14),(R Z253 u14 14)⟩,⟨Z1320,(R Z5208 u87 87),Z1320,Z1320⟩,⟨(R u57 Z2095 57),(R Z5709 u106 106),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u124 Z3086 124),(R Z6662 u111 111),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z546,Z4416,Z546,Z546⟩,⟨Z1495,(R Z5330 u106 106),Z1495,Z1495⟩,⟨(R u46 Z2362 46),Z5802,(R u46 Z2362 46),(R u46 Z2362 46)⟩,⟨Z3359,(R Z7083 u24 24),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z748 79),(R Z4634 u120 120),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1762 u106 106),(R Z5447 u112 112),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2667,Z6050,Z2667,Z2667⟩,⟨Z3582,(R Z7501 u24 24),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3841,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z1099 u24 24),(R Z5136 u86 86),(R Z1099 u24 24),(R Z1099 u24 24)⟩,⟨Z1981,(R Z5571 u112 112),Z1981,Z1981⟩,⟨(R u57 Z2929 57),(R Z6454 u24 24),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z341 4),Z4258,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1347,(R Z5234 u87 87),Z1347,Z1347⟩,⟨Z2198,Z5731,Z2198,Z2198⟩,⟨(R u124 Z3104 124),Z6785,(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4487 u112 112),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u78 Z1532 78),Z5361,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R Z2426 u15 15),Z5826,(R Z2426 u15 15),(R Z2426 u15 15)⟩,⟨Z3417,(R Z7190 u24 24),Z3417,Z3417⟩⟩,⟨⟨(R u65 Z845 65),(R Z4672 u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1814,Z5475,Z1814,Z1814⟩,⟨(R u53 Z2726 53),Z6118,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3632,Z7595,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3886,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R (R (R Z1233 u87 87) u96 96) u120 120),(R (R Z5155 u86 86) u106 106),(R (R (R Z1233 u87 87) u96 96) u120 120),(R (R (R Z1233 u87 87) u96 96) u120 120)⟩,⟨Z2022,(R Z5666 u106 106),Z2022,Z2022⟩,⟨(R u57 Z2951 57),Z6494,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4312,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1387,(R (R (R Z5270 u87 87) u106 106) u112 112),Z1387,Z1387⟩,⟨Z2239,(R (R Z5757 u106 106) u120 120),Z2239,Z2239⟩,⟨(R Z3208 u110 110),Z6848,(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R u78 Z635 78),(R Z4540 u120 120),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u79 Z1591 79),Z5389,(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5853 u120 120),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3471,(R Z7333 u24 24),Z3471,Z3471⟩⟩,⟨⟨(R Z915 u86 86),(R Z4714 u120 120),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u68 Z1851 68),(R Z5495 u120 120),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2748 117),Z6210,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3692,(R Z7652 u24 24),Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3776,(R (R Z7681 u24 24) u64 64),(R u1 Z14 1)⟩,⟨Z970,(R Z5082 u86 86),Z970,Z970⟩,⟨(R u117 Z1907 117),Z5534,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2808 53),Z6322,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4169 u86 86),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1299,(R Z5182 u86 86),Z1299,Z1299⟩,⟨Z2053,(R (R Z5689 u112 112) u120 120),Z2053,Z2053⟩,⟨(R u124 (R u121 Z3027 121) 124),Z6594,(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨Z493,(R Z4382 u106 106),Z493,Z493⟩,⟨Z1450,(R Z5306 u87 87),Z1450,Z1450⟩,⟨(R (R Z2344 u110 110) u111 111),(R (R Z5784 u106 106) u120 120),(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨Z3323,(R Z6980 u24 24),Z3323,Z3323⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R Z4596 u112 112),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1706,Z5419,Z1706,Z1706⟩,⟨Z2634,Z5998,Z2634,Z2634⟩,⟨Z3539,Z7436,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3808,(R Z7784 u111 111),(R u65 Z32 65)⟩,⟨(R u68 Z1016 68),(R Z5109 u86 86),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1962,Z5557,Z1962,Z1962⟩,⟨(R (R Z2883 u24 24) u64 64),(R Z6398 u64 64),(R (R Z2883 u24 24) u64 64),(R (R Z2883 u24 24) u64 64)⟩⟩,⟨⟨Z281,(R (R Z4226 u87 87) u112 112),Z281,Z281⟩,⟨Z1328,(R (R Z5215 u87 87) u112 112),Z1328,Z1328⟩,⟨(R u121 Z2126 121),(R Z5715 u106 106),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u124 Z3091 124),(R Z6686 u64 64),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4473 u106 106),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1499,Z5334,Z1499,Z1499⟩,⟨Z2403,(R Z5807 u120 120),Z2403,Z2403⟩,⟨Z3376,(R Z7111 u24 24),Z3376,Z3376⟩⟩,⟨⟨(R (R u79 Z755 79) u111 111),Z4648,(R (R u79 Z755 79) u111 111),(R (R u79 Z755 79) u111 111)⟩,⟨Z1770,Z5453,Z1770,Z1770⟩,⟨Z2679,Z6062,Z2679,Z2679⟩,⟨Z3589,(R Z7506 u24 24),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3868,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1143,(R (R Z5141 u86 86) u112 112),Z1143,Z1143⟩,⟨Z1986,(R Z5582 u120 120),Z1986,Z1986⟩,⟨(R u121 Z2933 121),(R Z6466 u24 24),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z361 68),Z4272,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1363,(R Z5250 u87 87),Z1363,Z1363⟩,⟨Z2213,(R Z5737 u112 112),Z2213,Z2213⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z6818 u24 24),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4498 u120 120),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R Z1548 u86 86) u96 96),Z5368,(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨Z2459,(R Z5833 u120 120),Z2459,Z2459⟩,⟨Z3424,Z7220,Z3424,Z3424⟩⟩,⟨⟨Z859,Z4687,Z859,Z859⟩,⟨Z1818,(R Z5481 u112 112),Z1818,Z1818⟩,⟨(R u53 Z2735 53),Z6130,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3641,(R Z7634 u24 24),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4128 u86 86),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u57 Z1242 57),(R Z5159 u86 86),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2027 u111 111),(R Z5671 u106 106),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u57 Z2955 57),Z6533,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4328,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1391,(R (R Z5276 u87 87) u106 106),Z1391,Z1391⟩,⟨Z2243,(R Z5762 u106 106),Z2243,Z2243⟩,⟨(R Z3233 u64 64),(R Z6873 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u79 Z640 79),(R Z4554 u106 106),(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R (R Z1601 u87 87) u96 96),Z5395,(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨Z2576,(R Z5859 u120 120),Z2576,Z2576⟩,⟨Z3488,(R (R Z7342 u24 24) u64 64),Z3488,Z3488⟩⟩,⟨⟨Z928,Z4730,Z928,Z928⟩,⟨(R u68 Z1859 68),Z5502,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2753,Z6238,Z2753,Z2753⟩,⟨Z3725,(R Z7658 u24 24),Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3786,Z7691,(R u65 Z20 65)⟩,⟨(R u4 Z984 4),(R Z5087 u86 86),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1914 117),Z5540,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2818 53),Z6342,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4184 u86 86),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1308,(R (R Z5188 u86 86) u120 120),Z1308,Z1308⟩,⟨(R Z2078 u112 112),Z5696,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u121 Z3037 121),Z6622,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u79 Z525 79),(R Z4395 u112 112),(R u79 Z525 79),(R u79 Z525 79)⟩,⟨Z1470,Z5315,Z1470,Z1470⟩,⟨(R u46 Z2349 46),Z5790,(R u46 Z2349 46),(R u46 Z2349 46)⟩,⟨Z3337,(R Z7013 u111 111),Z3337,Z3337⟩⟩,⟨⟨(R u79 Z733 79),Z4615,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨Z1735,(R Z5424 u112 112),Z1735,Z1735⟩,⟨Z2648,(R Z6018 u111 111),Z2648,Z2648⟩,⟨Z3564,Z7462,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3828,(R Z7807 u64 64),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1032 53),(R Z5127 u86 86),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z1971 u110 110),Z5561,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u57 Z2916 57),Z6410,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z306 u15 15),(R Z4234 u87 87),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1335,(R Z5223 u87 87),Z1335,Z1335⟩,⟨(R u46 Z2148 46),Z5720,(R u46 Z2148 46),(R u46 Z2148 46)⟩,⟨(R u124 Z3096 124),Z6734,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u4 Z563 4),Z4477,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u32 Z1504 32),Z5352,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2409,(R Z5813 u120 120),Z2409,Z2409⟩,⟨Z3384,Z7120,Z3384,Z3384⟩⟩,⟨⟨(R u32 Z777 32),(R Z4656 u112 112),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1789,Z5462,Z1789,Z1789⟩,⟨(R u124 Z2701 124),Z6082,(R u124 Z2701 124),(R u124 Z2701 124)⟩,⟨Z3595,Z7540,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3876,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R Z1152 u24 24),(R Z5146 u86 86),(R Z1152 u24 24),(R Z1152 u24 24)⟩,⟨Z1998,Z5655,Z1998,Z1998⟩,⟨(R u121 Z2938 121),(R Z6474 u24 24),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4286 u112 112),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1374,(R Z5257 u87 87),Z1374,Z1374⟩,⟨Z2223,Z5745,Z2223,Z2223⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z6822 u24 24),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z4510,(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨(R u32 Z1557 32),(R Z5374 u106 106),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u46 Z2467 46),(R Z5841 u112 112),(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3430,(R Z7230 u24 24),Z3430,Z3430⟩⟩,⟨⟨Z885,(R Z4694 u120 120),Z885,Z885⟩,⟨(R u4 Z1828 4),Z5486,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2739 117),Z6150,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3647,(R (R Z7642 u24 24) u64 64),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4142 u86 86),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u121 Z1265 121),(R (R Z5165 u86 86) u112 112),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2031,Z5675,Z2031,Z2031⟩,⟨(R u124 (R u121 Z2976 121) 124),Z6541,(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R u65 Z427 65),Z4349,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u32 Z1395 32),(R Z5284 u87 87),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R Z2268 u60 60),(R Z5767 u106 106),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3244,(R Z6905 u24 24),Z3244,Z3244⟩⟩,⟨⟨(R u78 Z679 78),(R (R Z4564 u106 106) u112 112),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u32 Z1618 32),(R (R Z5399 u112 112) u120 120),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2598,Z5914,Z2598,Z2598⟩,⟨Z3498,(R Z7411 u24 24),Z3498,Z3498⟩⟩,⟨⟨Z940,(R (R Z5065 u86 86) u87 87),Z940,Z940⟩,⟨(R u68 Z1864 68),Z5521,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2757 53),Z6266,(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3730,(R (R Z7664 u24 24) u111 111),Z3730,Z3730⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3793,Z7707,(R u65 Z24 65)⟩,⟨(R u68 Z1002 68),(R (R Z5095 u86 86) u112 112),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1931,(R (R Z5544 u106 106) u112 112),Z1931,Z1931⟩,⟨(R u53 Z2822 53),Z6358,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z228,(R Z4196 u87 87),Z228,Z228⟩,⟨Z1315,(R Z5202 u87 87),Z1315,Z1315⟩,⟨(R (R Z2082 u112 112) u120 120),Z5701,(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨(R u121 Z3041 121),(R Z6642 u111 111),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u79 Z532 79),Z4399,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1475,Z5322,Z1475,Z1475⟩,⟨(R u46 Z2354 46),(R Z5797 u112 112),(R u46 Z2354 46),(R u46 Z2354 46)⟩,⟨Z3352,Z7068,Z3352,Z3352⟩⟩,⟨⟨(R u79 Z739 79),Z4626,(R u79 Z739 79),(R u79 Z739 79)⟩,⟨Z1744,Z5443,Z1744,Z1744⟩,⟨Z2662,Z6034,Z2662,Z2662⟩,⟨Z3572,(R Z7476 u111 111),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3833,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R (R Z1070 u86 86) u87 87),(R (R Z5131 u86 86) u112 112),(R (R Z1070 u86 86) u87 87),(R (R Z1070 u86 86) u87 87)⟩,⟨(R Z1975 u110 110),(R Z5566 u112 112),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u57 Z2921 57),Z6442,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z330 u87 87),(R Z4246 u87 87),(R Z330 u87 87),(R Z330 u87 87)⟩,⟨Z1339,(R Z5227 u87 87),Z1339,Z1339⟩,⟨(R u46 Z2155 46),(R Z5725 u112 112),(R u46 Z2155 46),(R u46 Z2155 46)⟩,⟨(R u124 Z3100 124),(R Z6752 u24 24),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R u68 Z577 68),Z4481,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u32 Z1511 32),(R Z5356 u112 112),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2418,(R (R Z5819 u112 112) u120 120),Z2418,Z2418⟩,⟨Z3390,Z7132,Z3390,Z3390⟩⟩,⟨⟨(R u79 (R u78 Z786 78) 79),(R Z4667 u112 112),(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,⟨Z1803,(R Z5468 u106 106),Z1803,Z1803⟩,⟨(R u53 Z2721 53),Z6102,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3615,(R (R Z7575 u24 24) u111 111),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3881,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R (R (R Z1229 u86 86) u87 87) u96 96),(R (R (R Z5150 u86 86) u106 106) u112 112),(R (R (R Z1229 u86 86) u87 87) u96 96),(R (R (R Z1229 u86 86) u87 87) u96 96)⟩,⟨Z2009,Z5662,Z2009,Z2009⟩,⟨(R u121 Z2943 121),(R (R Z6490 u24 24) u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z378 68),Z4296,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1379,(R Z5263 u87 87),Z1379,Z1379⟩,⟨Z2235,Z5752,Z2235,Z2235⟩,⟨Z3199,(R (R Z6828 u24 24) u64 64),Z3199,Z3199⟩⟩,⟨⟨(R u79 (R u78 Z628 78) 79),(R Z4526 u112 112),(R u79 (R u78 Z628 78) 79),(R u79 (R u78 Z628 78) 79)⟩,⟨Z1564,(R Z5380 u106 106),Z1564,Z1564⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z5846 u112 112),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3446,Z7251,Z3446,Z3446⟩⟩,⟨⟨Z905,Z4703,Z905,Z905⟩,⟨(R u4 Z1836 4),(R (R Z5490 u112 112) u120 120),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2743 117),(R Z6186 u24 24),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3684,(R Z7647 u24 24),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4150 u86 86) u106 106),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u121 Z1274 121),(R Z5170 u86 86),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2036,(R Z5680 u112 112),Z2036,Z2036⟩,⟨Z2999,Z6550,Z2999,Z2999⟩⟩,⟨⟨Z436,Z4361,Z436,Z436⟩,⟨(R Z1418 u60 60),(R Z5291 u87 87),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2295,(R (R Z5772 u106 106) u112 112),Z2295,Z2295⟩,⟨(R Z3260 u111 111),Z6964,(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R u78 Z684 78),(R Z4569 u106 106),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1659,(R Z5404 u120 120),Z1659,Z1659⟩,⟨Z2605,Z5966,Z2605,Z2605⟩,⟨Z3506,(R Z7426 u24 24),Z3506,Z3506⟩⟩,⟨⟨Z947,(R (R Z5071 u86 86) u87 87),Z947,Z947⟩,⟨(R u53 Z1879 53),(R Z5525 u112 112),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2761 53),Z6294,(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3749,(R (R Z7670 u24 24) u111 111),Z3749,Z3749⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3757,(R Z7676 u24 24),(R u1 Z11 1)⟩,⟨Z967,(R (R Z5078 u86 86) u106 106),Z967,Z967⟩,⟨(R u117 Z1900 117),Z5531,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2787 117),Z6310,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u1 Z176 1),(R (R Z4162 u86 86) u112 112),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1282,(R (R Z5176 u86 86) u112 112),Z1282,Z1282⟩,⟨Z2047,Z5686,Z2047,Z2047⟩,⟨(R u57 Z3014 57),(R Z6566 u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u78 Z472 78),Z4374,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u124 Z1436 124),(R Z5302 u87 87),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2321,(R (R Z5779 u106 106) u120 120),Z2321,Z2321⟩,⟨Z3317,(R Z6975 u24 24),Z3317,Z3317⟩⟩,⟨⟨(R u78 Z695 78),(R Z4583 u106 106),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u65 Z1698 65),(R Z5413 u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2611,Z5986,Z2611,Z2611⟩,⟨Z3534,(R Z7432 u24 24),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3801,(R Z7760 u111 111),(R u65 Z29 65)⟩,⟨(R u68 Z1012 68),(R (R Z5105 u86 86) u106 106),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u46 Z1942 46),Z5551,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R Z2880 u64 64),Z6382,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u78 Z263 78),(R (R Z4216 u87 87) u106 106),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1322,(R Z5210 u87 87),Z1322,Z1322⟩,⟨(R u121 Z2121 121),(R (R Z5710 u106 106) u112 112),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u124 Z3088 124),Z6666,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u4 Z548 4),Z4418,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1496,Z5331,Z1496,Z1496⟩,⟨(R u46 Z2365 46),(R Z5803 u120 120),(R u46 Z2365 46),(R u46 Z2365 46)⟩,⟨Z3372,(R Z7107 u24 24),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z752 79),Z4641,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1763 u106 106),Z5448,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2672,(R Z6054 u24 24),Z2672,Z2672⟩,⟨Z3585,(R Z7502 u24 24),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3854,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z1100 u24 24),(R Z5137 u86 86),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z1982,(R Z5573 u120 120),Z1982,Z1982⟩,⟨(R u121 Z2930 121),(R Z6457 u24 24),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z345 4),Z4260,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1349,(R Z5247 u87 87),Z1349,Z1349⟩,⟨Z2207,(R Z5732 u112 112),Z2207,Z2207⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6794 u24 24),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4488 u112 112),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1533,Z5362,Z1533,Z1533⟩,⟨(R u46 Z2455 46),Z5827,(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3418,Z7191,Z3418,Z3418⟩⟩,⟨⟨(R u65 Z849 65),Z4673,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1815,Z5476,Z1815,Z1815⟩,⟨(R u53 Z2728 53),(R Z6122 u24 24),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3633,(R Z7624 u111 111),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3954,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R (R (R Z1234 u86 86) u96 96) u120 120),(R (R Z5156 u86 86) u106 106),(R (R (R Z1234 u86 86) u96 96) u120 120),(R (R (R Z1234 u86 86) u96 96) u120 120)⟩,⟨(R Z2024 u111 111),(R Z5667 u106 106),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u57 Z2952 57),Z6498,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4314,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1388,(R (R Z5271 u87 87) u106 106),Z1388,Z1388⟩,⟨(R Z2240 u111 111),(R Z5759 u106 106),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R Z3209 u110 110),(R Z6860 u111 111),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R u79 Z637 79),Z4546,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1592,(R Z5390 u112 112),Z1592,Z1592⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5855,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3472,(R Z7334 u24 24),Z3472,Z3472⟩⟩,⟨⟨(R Z916 u86 86),(R Z4716 u120 120),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R u68 Z1853 68),Z5497,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2749 117),Z6214,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3696,(R Z7653 u24 24),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3778,(R (R Z7685 u24 24) u111 111),(R u1 Z16 1)⟩,⟨(R u4 Z973 4),(R Z5083 u86 86),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1909 117),(R Z5535 u112 112),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2809 53),Z6326,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u1 Z188 1),(R Z4172 u86 86),(R u1 Z188 1),(R u1 Z188 1)⟩,⟨Z1300,(R (R Z5183 u86 86) u120 120),Z1300,Z1300⟩,⟨Z2057,(R Z5691 u112 112),Z2057,Z2057⟩,⟨(R u124 (R u121 Z3028 121) 124),Z6602,(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R Z514 u15 15),(R Z4384 u106 106),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1461,(R (R Z5308 u87 87) u120 120),Z1461,Z1461⟩,⟨(R (R Z2345 u110 110) u111 111),(R (R Z5785 u106 106) u120 120),(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨Z3325,(R (R Z6981 u24 24) u64 64),Z3325,Z3325⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z4604,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1712,Z5420,Z1712,Z1712⟩,⟨Z2635,Z6002,Z2635,Z2635⟩,⟨Z3540,Z7448,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3823,Z7797,(R u65 Z33 65)⟩,⟨Z1018,(R (R Z5111 u86 86) u120 120),Z1018,Z1018⟩,⟨Z1963,Z5558,Z1963,Z1963⟩,⟨(R (R Z2884 u24 24) u64 64),(R Z6402 u24 24),(R (R Z2884 u24 24) u64 64),(R (R Z2884 u24 24) u64 64)⟩⟩,⟨⟨Z291,(R (R Z4227 u87 87) u112 112),Z291,Z291⟩,⟨Z1329,(R Z5216 u87 87),Z1329,Z1329⟩,⟨(R u121 Z2128 121),(R Z5716 u106 106),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u124 Z3092 124),(R Z6710 u64 64),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4474 u106 106),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1500,(R Z5336 u120 120),Z1500,Z1500⟩,⟨Z2404,Z5809,Z2404,Z2404⟩,⟨Z3378,(R Z7112 u24 24),Z3378,Z3378⟩⟩,⟨⟨(R (R u79 Z756 79) u111 111),(R Z4650 u112 112),(R (R u79 Z756 79) u111 111),(R (R u79 Z756 79) u111 111)⟩,⟨Z1782,Z5455,Z1782,Z1782⟩,⟨(R Z2690 u60 60),Z6066,(R Z2690 u60 60),(R Z2690 u60 60)⟩,⟨Z3591,(R Z7510 u24 24),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3873,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1146,(R Z5142 u86 86),Z1146,Z1146⟩,⟨Z1990,(R Z5583 u120 120),Z1990,Z1990⟩,⟨(R u121 Z2934 121),(R Z6469 u24 24),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4274 u106 106),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1368,(R (R Z5251 u87 87) u112 112),Z1368,Z1368⟩,⟨Z2214,Z5741,Z2214,Z2214⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z6819 u24 24),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z599,(R Z4500 u120 120),Z599,Z599⟩,⟨Z1553,(R Z5369 u120 120),Z1553,Z1553⟩,⟨Z2461,(R Z5834 u120 120),Z2461,Z2461⟩,⟨Z3425,(R Z7227 u24 24),Z3425,Z3425⟩⟩,⟨⟨Z864,Z4690,Z864,Z864⟩,⟨(R u4 Z1822 4),Z5482,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2736 53),Z6134,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3642,(R Z7637 u24 24),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4130 u86 86),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u57 Z1248 57),(R Z5160 u86 86),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2028 u111 111),Z5672,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u57 Z2956 57),Z6534,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4330 u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1392,(R Z5280 u87 87),Z1392,Z1392⟩,⟨Z2264,(R Z5763 u106 106),Z2264,Z2264⟩,⟨(R Z3234 u64 64),(R Z6889 u24 24),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u79 Z641 79),(R Z4558 u106 106),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u32 Z1607 32),Z5396,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2581,(R Z5864 u120 120),Z2581,Z2581⟩,⟨Z3489,Z7356,Z3489,Z3489⟩⟩,⟨⟨Z930,(R (R Z5057 u86 86) u87 87),Z930,Z930⟩,⟨(R u68 Z1860 68),(R Z5504 u120 120),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2754 53),(R Z6246 u24 24),(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3726,(R (R Z7659 u24 24) u64 64),Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3787,Z7692,(R u65 Z21 65)⟩,⟨(R u4 Z986 4),(R Z5090 u86 86),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1917 117),Z5541,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2819 53),(R Z6346 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4186 u86 86),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1309,(R (R Z5189 u86 86) u120 120),Z1309,Z1309⟩,⟨(R Z2079 u120 120),Z5697,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u121 Z3038 121),(R Z6626 u64 64),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u79 Z526 79),(R Z4396 u112 112),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1471,Z5316,Z1471,Z1471⟩,⟨(R u46 Z2350 46),(R Z5792 u120 120),(R u46 Z2350 46),(R u46 Z2350 46)⟩,⟨Z3339,Z7038,Z3339,Z3339⟩⟩,⟨⟨(R u79 Z734 79),(R Z4621 u112 112),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨Z1736,Z5425,Z1736,Z1736⟩,⟨Z2649,Z6022,Z2649,Z2649⟩,⟨Z3566,Z7466,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3829,(R Z7834 u111 111),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1038 53),(R (R Z5128 u86 86) u106 106),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z1972 u110 110),(R Z5562 u120 120),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u57 Z2917 57),Z6414,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z307 u15 15),(R Z4236 u87 87),(R Z307 u15 15),(R Z307 u15 15)⟩,⟨Z1336,(R Z5224 u87 87),Z1336,Z1336⟩,⟨(R u46 Z2149 46),(R Z5721 u120 120),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u124 Z3097 124),(R Z6736 u24 24),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u4 Z564 4),Z4478,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1505,(R Z5353 u106 106),Z1505,Z1505⟩,⟨Z2412,Z5816,Z2412,Z2412⟩,⟨Z3385,Z7123,Z3385,Z3385⟩⟩,⟨⟨(R u32 Z778 32),(R (R Z4658 u112 112) u120 120),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z1790,(R Z5465 u106 106),Z1790,Z1790⟩,⟨(R u124 Z2706 124),(R Z6090 u111 111),(R u124 Z2706 124),(R u124 Z2706 124)⟩,⟨Z3596,(R Z7567 u24 24),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3877,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R Z1153 u24 24),(R Z5147 u86 86),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2001,(R Z5656 u112 112),Z2001,Z2001⟩,⟨(R u121 Z2939 121),(R (R Z6482 u24 24) u111 111),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4288 u112 112),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1375,(R (R Z5258 u87 87) u106 106),Z1375,Z1375⟩,⟨Z2224,Z5746,Z2224,Z2224⟩,⟨Z3158,(R Z6823 u24 24),Z3158,Z3158⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R Z4516 u106 106),(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨(R u32 Z1558 32),(R (R Z5375 u106 106) u112 112),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u46 Z2469 46),(R Z5842 u112 112),(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3441,(R Z7232 u24 24),Z3441,Z3441⟩⟩,⟨⟨Z888,(R Z4696 u120 120),Z888,Z888⟩,⟨(R u4 Z1831 4),Z5487,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2740 117),Z6162,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3649,(R Z7643 u24 24),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4144 u86 86),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u121 Z1268 121),(R Z5166 u86 86),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2032,(R Z5676 u120 120),Z2032,Z2032⟩,⟨(R u121 Z2977 121),Z6542,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4350,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u32 Z1399 32),(R (R Z5285 u87 87) u112 112),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u124 Z2276 124),(R (R Z5768 u106 106) u112 112),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3246,Z6910,Z3246,Z3246⟩⟩,⟨⟨(R u78 Z680 78),(R Z4566 u106 106),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R (R u32 (R Z1628 u24 24) 32) u64 64),(R Z5401 u112 112),(R (R u32 (R Z1628 u24 24) 32) u64 64),(R (R u32 (R Z1628 u24 24) 32) u64 64)⟩,⟨Z2599,Z5954,Z2599,Z2599⟩,⟨Z3500,Z7415,Z3500,Z3500⟩⟩,⟨⟨Z941,(R (R (R Z5066 u86 86) u87 87) u112 112),Z941,Z941⟩,⟨Z1865,(R Z5522 u106 106),Z1865,Z1865⟩,⟨(R u53 Z2758 53),Z6270,(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3732,(R Z7665 u24 24),Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3795,Z7718,(R u65 Z25 65)⟩,⟨(R u68 Z1004 68),(R Z5100 u86 86),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u46 Z1933 46),(R Z5546 u106 106),(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u117 Z2843 117),Z6361,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z232,(R Z4198 u87 87),Z232,Z232⟩,⟨Z1316,(R (R Z5204 u87 87) u120 120),Z1316,Z1316⟩,⟨Z2083,(R Z5703 u120 120),Z2083,Z2083⟩,⟨(R u124 Z3083 124),Z6646,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z535,Z4402,Z535,Z535⟩,⟨Z1476,Z5326,Z1476,Z1476⟩,⟨(R u46 Z2356 46),(R (R Z5798 u112 112) u120 120),(R u46 Z2356 46),(R u46 Z2356 46)⟩,⟨Z3353,(R Z7070 u24 24),Z3353,Z3353⟩⟩,⟨⟨(R u79 Z742 79),Z4628,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1750,(R Z5444 u106 106),Z1750,Z1750⟩,⟨Z2663,Z6038,Z2663,Z2663⟩,⟨Z3574,Z7477,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3835,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1093,(R Z5132 u86 86),Z1093,Z1093⟩,⟨(R Z1976 u110 110),(R Z5567 u112 112),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u57 Z2922 57),(R Z6446 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z334,(R Z4247 u87 87),Z334,Z334⟩,⟨Z1340,(R (R Z5228 u87 87) u112 112),Z1340,Z1340⟩,⟨Z2189,Z5726,Z2189,Z2189⟩,⟨(R u124 Z3101 124),Z6754,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u68 Z580 68),Z4482,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u32 Z1513 32),Z5357,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R Z2423 u15 15),(R Z5821 u112 112),(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3412,Z7137,Z3412,Z3412⟩⟩,⟨⟨(R u1 Z814 1),(R Z4668 u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1805,(R (R Z5469 u106 106) u120 120),Z1805,Z1805⟩,⟨(R u53 Z2722 53),Z6106,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3617,(R Z7576 u24 24),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3882,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R (R (R (R Z1230 u86 86) u87 87) u96 96) u120 120),(R (R Z5151 u86 86) u106 106),(R (R (R (R Z1230 u86 86) u87 87) u96 96) u120 120),(R (R (R (R Z1230 u86 86) u87 87) u96 96) u120 120)⟩,⟨Z2010,(R Z5663 u106 106),Z2010,Z2010⟩,⟨(R u121 Z2944 121),(R (R Z6491 u24 24) u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4298 u120 120),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1381,(R Z5266 u87 87),Z1381,Z1381⟩,⟨(R Z2236 u111 111),(R Z5753 u106 106),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R Z3205 u110 110),Z6831,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),(R Z4528 u112 112),(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨Z1566,(R Z5381 u106 106),Z1566,Z1566⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z5848 u112 112) u120 120),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3449,Z7252,Z3449,Z3449⟩⟩,⟨⟨(R Z911 u86 86),Z4705,(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u4 Z1837 4),(R Z5492 u112 112),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2744 117),Z6193,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3686,(R (R Z7649 u24 24) u111 111),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4152 u86 86) u106 106),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u121 Z1276 121),(R Z5171 u86 86),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2038,Z5681,Z2038,Z2038⟩,⟨(R u57 Z3010 57),(R Z6557 u111 111),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z440,Z4362,Z440,Z440⟩,⟨(R u124 Z1424 124),(R (R (R Z5294 u87 87) u112 112) u120 120),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R u46 Z2297 46),(R (R Z5773 u106 106) u112 112),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨(R Z3261 u111 111),(R Z6971 u24 24),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨(R u78 Z686 78),(R (R Z4574 u106 106) u120 120),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u1 Z1663 1),Z5406,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2607,Z5970,Z2607,Z2607⟩,⟨Z3527,(R Z7427 u24 24),Z3527,Z3527⟩⟩,⟨⟨Z952,(R (R Z5072 u86 86) u87 87),Z952,Z952⟩,⟨(R u53 Z1883 53),Z5526,(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u53 Z2762 53),Z6298,(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3750,(R Z7671 u24 24),Z3750,Z3750⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32207 ok32207)
