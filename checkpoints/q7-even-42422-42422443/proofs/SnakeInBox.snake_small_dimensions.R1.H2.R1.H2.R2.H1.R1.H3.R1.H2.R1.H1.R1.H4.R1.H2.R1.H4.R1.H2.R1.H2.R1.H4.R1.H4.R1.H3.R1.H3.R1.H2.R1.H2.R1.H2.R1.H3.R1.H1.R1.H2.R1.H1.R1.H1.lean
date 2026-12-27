import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s31257 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 3449251) (lf 155659) (lf 155659)) (node (lf 7046897705) (lf 113257214492718) (lf 7046897705) (lf 7046897705)) (node (lf 51132727140421) (lf 1022420479438716948) (lf 51132727140421) (lf 51132727140421)) (node (lf 7584194637) (lf 855780696290361366) (lf 7584194637) (lf 7584194637))) (node (node (lf 11476787339) (lf 1026919677798285319) (lf 11476787339) (lf 11476787339)) (node (lf 12282388643) (lf 9298077847537477845046) (lf 12282388643) (lf 12282388643)) (node (lf 123709085573321) (lf 1022431476434206768) (lf 123709085573321) (lf 123709085573321)) (node (lf 2007221) (lf 103364830920736) (lf 2007221) (lf 2007221))) (node (node (lf 810731505810817156) (lf 117656670568534) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 833265998702641304) (lf 927853680941187148) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 104576584816600607743361050) (lf 7674593209172499939340) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3195149) (lf 127555160834096) (lf 3195149) (lf 3195149))) (node (node (lf 990895282853150860) (lf 927853678659469356) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 97926681079912863791333380) (lf 1035951066443415642) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 130307766132901) (lf 999913476015652878) (lf 130307766132901) (lf 130307766132901)) (lf 3375437))) (node (node (node (lf 1597587) (lf 3539327) (lf 1597587) (lf 1597587)) (node (lf 3959808043) (lf 138546787516462) (lf 3959808043) (lf 3959808043)) (node (lf 130306960629957) (lf 1022438071759241238) (lf 130306960629957) (lf 130306960629957)) (node (lf 7584210991) (lf 8117504223624242528278) (lf 7584210991) (lf 7584210991))) (node (node (lf 81605370723237347941498886) (lf 100064484524086) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 101716973740197) (lf 1008906379606097974) (lf 101716973740197) (lf 101716973740197)) (node (lf 14430134419) (lf 1022435875286089788) (lf 14430134419) (lf 14430134419)) (node (lf 16376332472) (lf 14899478560) (lf 16376332472) (lf 16376332472))) (node (node (lf 2214797333) (lf 1135030260460388448) (lf 2214797333) (lf 2214797333)) (node (lf 9224227824150620029082) (lf 8412724216084984234060) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16980353229) (lf 5682263785514463297550) (lf 16980353229) (lf 16980353229)) (node (lf 3490079) (lf 107764756545596) (lf 3490079) (lf 3490079))) (node (node (lf 15100813465) (lf 117655261069356) (lf 15100813465) (lf 15100813465)) (node (lf 127007486189767) (lf 9371981940512506298464) (lf 127007486189767) (lf 127007486189767)) (node (lf 131407277777095) (lf 6493974571253223391252) (lf 131407277777095) (lf 131407277777095)) (lf 3490133))) (node (node (node (lf 1171591) (lf 125353251864620) (lf 1171591) (lf 1171591)) (node (lf 26941189316623) (lf 918833287546896436) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912858300559) (lf 1022420480244023328) (lf 114912858300559) (lf 114912858300559)) (node (lf 13577312605488510795824) (lf 7231916395095520575514) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 5436219409) (lf 1035930177802911802) (lf 5436219409) (lf 5436219409)) (node (lf 9002857885867424645268) (lf 918836586081779770) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12618104419007622332438) (lf 124809469624400) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 114852565098911132447113276) (lf 8560081975002093977638) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1269787) (lf 102258474074156) (lf 1269787) (lf 1269787)) (node (lf 139100906021045) (lf 9298122896727891165262) (lf 139100906021045) (lf 139100906021045)) (node (lf 1585320401323098192) (lf 6493974567954688507918) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3522863) (lf 8560181070686570725444) (lf 3522863) (lf 3522863))) (node (node (lf 88255274414894044026257412) (lf 1144040757645852716) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 5973286981) (lf 1022420478901846028) (lf 5973286981) (lf 5973286981)) (node (lf 15638241449) (lf 96766955749396) (lf 15638241449) (lf 15638241449)) (lf 3375457))) (node (node (node (lf 1646725) (lf 126452763508782) (lf 1646725) (lf 1646725)) (node (lf 91882494582086001678942224) (lf 9371954894725486215220) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 8781650092566125265038) (lf 1044959919126413348) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2007219) (lf 14899429402) (lf 2007219) (lf 2007219))) (node (node (lf 10134659219) (lf 1008918475777507404) (lf 10134659219) (lf 10134659219)) (node (lf 855785096552530086) (lf 1135009369000984634) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 1777753) (lf 5903624713299868942348) (lf 1777753) (lf 1777753)) (node (lf 140204511707326) (lf 103365904662576) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 14832607387) (lf 1026919677798285356) (lf 14832607387) (lf 14832607387)) (node (lf 175925887434800) (lf 1008923970718351446) (lf 175925887434800) (lf 175925887434800)) (node (lf 1013431976714764448) (lf 7305703364793423233038) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3506491) (lf 999920078051573848) (lf 3506491) (lf 3506491))) (node (node (lf 127005875298467) (lf 1026922976333217838) (lf 127005875298467) (lf 127005875298467)) (node (lf 5302231115) (lf 1022418280012775438) (lf 5302231115) (lf 5302231115)) (node (lf 2056429) (lf 999883789738131478) (lf 2056429) (lf 2056429)) (lf 3391851)))) (node (node (node (node (lf 1138821) (lf 3391869) (lf 1138821) (lf 1138821)) (node (lf 15637749927) (lf 123151745499182) (lf 15637749927) (lf 15637749927)) (node (lf 59928551661581) (lf 1022435872601735188) (lf 59928551661581) (lf 59928551661581)) (node (lf 7315693613) (lf 999895884366217238) (lf 7315693613) (lf 7315693613))) (node (node (lf 7453250302387237781643) (lf 1135006071204577332) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 6863008549520194945170) (lf 927841586313281590) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1008921229322191048) (lf 124809469362224) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 8523800679) (lf 12751994912) (lf 8523800679) (lf 8523800679))) (node (node (lf 84023517546404981246148614) (lf 8926396506) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 11585104750433446215706) (lf 8265105227498765598796) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 53332555817037) (lf 96766418878476) (lf 53332555817037) (lf 53332555817037)) (node (lf 3326221) (lf 103366441533496) (lf 3326221) (lf 3326221))) (node (node (lf 1812127759) (lf 1026932871938015276) (lf 1812127759) (lf 1812127759)) (node (lf 918844288368394372) (lf 125351842578522) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 9003074085041039229124) (lf 8560280120191559106574) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3408207))) (node (node (node (lf 106501) (lf 98964972404780) (lf 106501) (lf 106501)) (node (lf 33538393350187) (lf 8412535051706494795828) (lf 33538393350187) (lf 33538393350187)) (node (lf 8707800064226900869260) (lf 1022405086678351898) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8523735119) (lf 120956346138646) (lf 8523735119) (lf 8523735119))) (node (node (lf 113259362508934) (lf 1144014369836744758) (lf 113259362508934) (lf 113259362508934)) (node (lf 99517816152213) (lf 9298185933928534933558) (lf 99517816152213) (lf 99517816152213)) (node (lf 6241853461) (lf 12617474108) (lf 6241853461) (lf 6241853461)) (node (lf 1040507) (lf 7674638258362913259556) (lf 1040507) (lf 1040507))) (node (node (lf 5972959257) (lf 1135032459349426276) (lf 5972959257) (lf 5972959257)) (node (lf 1548349) (lf 9371954907919625748556) (lf 1548349) (lf 1548349)) (node (lf 140202833862863) (lf 855766402102116366) (lf 140202833862863) (lf 140202833862863)) (node (lf 3260709) (lf 120958896275516) (lf 3260709) (lf 3260709))) (node (node (lf 2885984291) (lf 7516930092) (lf 2885984291) (lf 2885984291)) (node (lf 127008023109831) (lf 9298194966416557129828) (lf 127008023109831) (lf 127008023109831)) (node (lf 1044962122311188646) (lf 7969714097152671875092) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3473751))) (node (node (node (lf 204817) (lf 138547391594540) (lf 204817) (lf 204817)) (node (lf 11142328842871013457934) (lf 927840486801653812) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 131406606508239) (lf 1022435873407041568) (lf 131406606508239) (lf 131406606508239)) (node (lf 958547) (lf 96767358402586) (lf 958547) (lf 958547))) (node (node (lf 14026940559) (lf 1135009369605242938) (lf 14026940559) (lf 14026940559)) (node (lf 11437512781245968695334) (lf 8265069188806141919290) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 122610110881991) (lf 1044959922616074328) (lf 122610110881991) (lf 122610110881991)) (node (lf 1139548161054703804) (lf 103365233573926) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 12550627475) (lf 6040174636) (lf 12550627475) (lf 12550627475)) (node (lf 140200551866551) (lf 1135020364117262414) (lf 140200551866551) (lf 140200551866551)) (node (lf 123710025212121) (lf 8117288046444081840142) (lf 123710025212121) (lf 123710025212121)) (node (lf 3473717) (lf 118760409858116) (lf 3473717) (lf 3473717))) (node (node (lf 125906229469349) (lf 837768490630152238) (lf 125906229469349) (lf 125906229469349)) (node (lf 7047159881) (lf 1022438071088152588) (lf 7047159881) (lf 7047159881)) (node (lf 893003) (lf 8117450179329202356244) (lf 893003) (lf 893003)) (lf 3375461))) (node (node (node (lf 1384601) (lf 9060614190) (lf 1384601) (lf 1384601)) (node (lf 1450128) (lf 1035926877858742324) (lf 1450128) (lf 1450128)) (node (lf 62127843434573) (lf 1022425978204897318) (lf 62127843434573) (lf 62127843434573)) (node (lf 1859763) (lf 90170691190816) (lf 1859763) (lf 1859763))) (node (node (lf 10403111059) (lf 112159246647372) (lf 10403111059) (lf 10403111059)) (node (lf 855784546461073558) (lf 1008908578629353530) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 6510288969) (lf 81373255860236) (lf 6510288969) (lf 6510288969)) (node (lf 3416479) (lf 990896383438061616) (lf 3416479) (lf 3416479))) (node (node (lf 12684894349) (lf 1144013269854748716) (lf 12684894349) (lf 12684894349)) (node (lf 1441184869865881632) (lf 8412724221582542372950) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 827491) (lf 96766553096206) (lf 827491) (lf 827491)) (node (lf 3408193) (lf 127558113624156) (lf 3408193) (lf 3408193))) (node (node (lf 1035927981128999046) (lf 1144016568389681198) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 6107521035) (lf 1022431474152505358) (lf 6107521035) (lf 6107521035)) (node (lf 2056431) (lf 855771900197208086) (lf 2056431) (lf 2056431)) (lf 3285391)))) (node (node (node (node (lf 1138823) (lf 3506557) (lf 1138823) (lf 1138823)) (node (lf 12416589993) (lf 139646433181742) (lf 12416589993) (lf 12416589993)) (node (lf 114912724082829) (lf 16845537300) (lf 114912724082829) (lf 114912724082829)) (node (lf 16980484325) (lf 999902481436082198) (lf 16980484325) (lf 16980484325))) (node (node (lf 9887797121270128132100) (lf 837769595174993974) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 33538930286613) (lf 963870383332311094) (lf 33538930286613) (lf 33538930286613)) (node (lf 1008921229322158224) (lf 16845766704) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 7986798647) (lf 8117459193125526880288) (lf 7986798647) (lf 7986798647))) (node (node (lf 963853893275631750) (lf 139646433181701) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 105016045559979) (lf 9298122895628379537484) (lf 105016045559979) (lf 105016045559979)) (node (lf 68725718605901) (lf 936853185493598220) (lf 68725718605901) (lf 68725718605901)) (node (lf 3227925) (lf 12752191544) (lf 3227925) (lf 3227925))) (node (node (lf 157231907782670) (lf 1144026463994478636) (lf 157231907782670) (lf 157231907782670)) (node (lf 1026932878649892996) (lf 1135033558256894042) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 9003074083391570215076) (lf 127552879132686) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3211601))) (node (node (node (lf 1155205) (lf 102263641554988) (lf 1155205) (lf 1155205)) (node (lf 26941055082509) (lf 8264979113515059462196) (lf 26941055082509) (lf 26941055082509)) (node (lf 1695823) (lf 1022435873004388378) (lf 1695823) (lf 1695823)) (node (lf 16040911055) (lf 6493974574551758274586) (lf 16040911055) (lf 16040911055))) (node (node (lf 2214731791) (lf 927843786880041018) (lf 2214731791) (lf 2214731791)) (node (lf 134702591025317) (lf 1144014369366868022) (lf 134702591025317) (lf 134702591025317)) (node (lf 7852498965) (lf 1859774) (lf 7852498965) (lf 7852498965)) (node (lf 2089211) (lf 7674728330355460833316) (lf 2089211) (lf 2089211))) (node (node (lf 12416393367) (lf 1135033558861054054) (lf 12416393367) (lf 12416393367)) (node (lf 33539064504365) (lf 1035940071998275660) (lf 33539064504365) (lf 33539064504365)) (node (lf 139653010940118) (lf 999881590177972238) (lf 139653010940118) (lf 139653010940118)) (node (lf 3391789) (lf 13289111622) (lf 3391789) (lf 3391789))) (node (node (lf 11476983971) (lf 123152819290156) (lf 11476983971) (lf 11476983971)) (node (lf 8486466157489772093574) (lf 1135033558256975974) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 62129454227529) (lf 7231862348601457147924) (lf 62129454227529) (lf 62129454227529)) (lf 3277145))) (node (node (node (lf 1106053) (lf 98964972404782) (lf 1106053) (lf 1106053)) (node (lf 3288719405) (lf 1008905279020679220) (lf 3288719405) (lf 3288719405)) (node (lf 122609439694991) (lf 15235022880) (lf 122609439694991) (lf 122609439694991)) (node (lf 974899) (lf 12751945754) (lf 974899) (lf 974899))) (node (node (lf 11879587985) (lf 927853682350473292) (lf 11879587985) (lf 11879587985)) (node (lf 101717107957911) (lf 8265105217603160948794) (lf 101717107957911) (lf 101717107957911)) (node (lf 122609976631447) (lf 15235514460) (lf 122609976631447) (lf 122609976631447)) (node (lf 2089087) (lf 855785096081768496) (lf 2089087) (lf 2089087))) (node (node (lf 10805797005) (lf 138546786975788) (lf 10805797005) (lf 10805797005)) (node (lf 17047216314) (lf 9371954909019137376334) (lf 17047216314) (lf 17047216314)) (node (lf 123710025179297) (lf 7674584203072756809742) (lf 123710025179297) (lf 123710025179297)) (node (lf 3506487) (lf 118760544075846) (lf 3506487) (lf 3506487))) (node (node (lf 1026919682161262724) (lf 1026920777309929518) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 15638012103) (lf 1022398488803180558) (lf 15638012103) (lf 15638012103)) (node (lf 909387) (lf 120956211920916) (lf 909387) (lf 909387)) (lf 3506533))) (node (node (node (lf 1138699) (lf 819754097288069172) (lf 1138699) (lf 1138699)) (node (lf 3691421747) (lf 7527109351664846848054) (lf 3691421747) (lf 3691421747)) (node (lf 62128917192777) (lf 1044959919260631078) (lf 62128917192777) (lf 62128917192777)) (node (lf 8389566565) (lf 999895885037305888) (lf 8389566565) (lf 8389566565))) (node (node (lf 14161240211) (lf 1144026463994478599) (lf 14161240211) (lf 14161240211)) (node (lf 3825639465) (lf 9371972912422530613306) (lf 3825639465) (lf 3825639465)) (node (lf 14564384969) (lf 855771899526119436) (lf 14564384969) (lf 14564384969)) (node (lf 3383707) (lf 8117450194722365145136) (lf 3383707) (lf 3383707))) (node (node (lf 14832279693) (lf 918836583665713196) (lf 14832279693) (lf 14832279693)) (node (lf 14161584323) (lf 8486529212276024311894) (lf 14161584323) (lf 14161584323)) (node (lf 1859779) (lf 103363622961166) (lf 1859779) (lf 1859779)) (lf 3547567)) (node (node (lf 3288670247) (lf 1008918473160097838) (lf 3288670247) (lf 3288670247)) (node (lf 13893198019) (lf 15234875406) (lf 13893198019) (lf 13893198019)) (node (lf 1859755) (lf 7969714098252183502870) (lf 1859755) (lf 1859755)) (lf 3457393)))) (node (node (node (node (lf 1204363) (lf 3408255) (lf 1204363) (lf 1204363)) (node (lf 3154485291) (lf 125351842578478) (lf 3154485291) (lf 3154485291)) (node (lf 114912724033677) (lf 792716004433461270) (lf 114912724033677) (lf 114912724033677)) (node (lf 1957999) (lf 12751912982) (lf 1957999) (lf 1957999))) (node (node (lf 918813498284261508) (lf 1026920779524898870) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 93091568025198314593337380) (lf 100063075057718) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 745555) (lf 15235219512) (lf 745555) (lf 745555)) (node (lf 16443449529) (lf 114359947362336) (lf 16443449529) (lf 16443449529))) (node (node (lf 1677910037) (lf 123152819290117) (lf 1677910037) (lf 1677910037)) (node (lf 103916399583387) (lf 1035940071327088716) (lf 103916399583387) (lf 103916399583387)) (node (lf 8389369933) (lf 114358605185036) (lf 8389369933) (lf 8389369933)) (node (lf 3227927) (lf 14899675192) (lf 3227927) (lf 3227927))) (node (node (lf 270353) (lf 113257214492716) (lf 270353) (lf 270353)) (node (lf 98530627489893313900199942) (lf 1026943867859796064) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 65427854647335) (lf 7969669061156398088212) (lf 65427854647335) (lf 65427854647335)) (lf 3375445))) (node (node (node (lf 122887) (lf 6040158215) (lf 122887) (lf 122887)) (node (lf 90673421238059478307651596) (lf 7600977391653600460852) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12322920481182758551566) (lf 16845586458) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 62129454063665) (lf 8117288053041151606810) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3288473613) (lf 1008908580038639674) (lf 3288473613) (lf 3288473613)) (node (lf 9002857885867424759972) (lf 918836584605384762) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48934106488855) (lf 124809469542470) (lf 48934106488855) (lf 48934106488855)) (node (lf 14020088513050675347548) (lf 120957285662756) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 14563877013) (lf 139647037456496) (lf 14563877013) (lf 14563877013)) (node (lf 8389107765) (lf 1144026463994773580) (lf 8389107765) (lf 8389107765)) (node (lf 53332555800657) (lf 7231817309306648477710) (lf 53332555800657) (lf 53332555800657)) (node (lf 3359023) (lf 14765506652) (lf 3359023) (lf 3359023))) (node (node (lf 55528894308389) (lf 125351842578476) (lf 55528894308389) (lf 55528894308389)) (node (lf 5436416071) (lf 1022395190134030348) (lf 5436416071) (lf 5436416071)) (node (lf 15638257893) (lf 855780696156143636) (lf 15638257893) (lf 15638257893)) (lf 3473755))) (node (node (node (lf 1646727) (lf 113258623778862) (lf 1646727) (lf 1646727)) (node (lf 7583703087) (lf 1144013269855060020) (lf 7583703087) (lf 7583703087)) (node (lf 8781650092566125297862) (lf 1022418281489170468) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 111830139851395718072385586) (lf 114359544709146) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1204243) (lf 963882476215304199) (lf 1204243) (lf 1204243)) (node (lf 105015642841255) (lf 1008908577555562554) (lf 105015642841255) (lf 105015642841255)) (node (lf 999917878962176150) (lf 15571116136) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 210015244730478) (lf 101166881374256) (lf 210015244730478) (lf 210015244730478))) (node (node (lf 12684845205) (lf 927840484519739436) (lf 12684845205) (lf 12684845205)) (node (lf 4094107681) (lf 9298194954321929224270) (lf 4094107681) (lf 4094107681)) (node (lf 123709890896033) (lf 999890386271125518) (lf 123709890896033) (lf 123709890896033)) (node (lf 3359035) (lf 118761215164496) (lf 3359035) (lf 3359035))) (node (node (lf 56628003282983) (lf 927843783054671918) (lf 56628003282983) (lf 56628003282983)) (node (lf 14564335817) (lf 1022405085873045518) (lf 14564335817) (lf 14564335817)) (node (lf 614443) (lf 855768601662275606) (lf 614443) (lf 614443)) (lf 3506535))) (node (node (node (lf 5033271307) (lf 927840488210939956) (lf 5033271307) (lf 5033271307)) (node (lf 12550840499) (lf 918834385582129206) (lf 12550840499) (lf 12550840499)) (node (lf 101553901350691461298454544) (lf 1022420481317765168) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7852564533) (lf 101165807632416) (lf 7852564533) (lf 7852564533))) (node (node (lf 3556974613) (lf 113258758275150) (lf 3556974613) (lf 3556974613)) (node (lf 12416639145) (lf 1135009369001164858) (lf 12416639145) (lf 12416639145)) (node (lf 1008925627905540248) (lf 87970325725196) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3260681) (lf 114361021104176) (lf 3260681) (lf 3260681))) (node (node (lf 990879889287708812) (lf 1026922976333217836) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 8338874188302428700867) (lf 1135024762163953750) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 107598678076773038304280644) (lf 107761669537806) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3162439)) (node (node (lf 3825541157) (lf 1144026463994478638) (lf 3825541157) (lf 3825541157)) (node (lf 44535388921869) (lf 1022407285298987028) (lf 44535388921869) (lf 44535388921869)) (node (lf 9224444023323630321834) (lf 7305658333195195957270) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3391859))))) (node (node (node (node (node (lf 286731) (lf 3187075) (lf 286731) (lf 286731)) (node (lf 11342766245) (lf 1135020364117164078) (lf 11342766245) (lf 11342766245)) (node (lf 44535388872717) (lf 1022425976996937748) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584194605) (lf 7231916392896497319958) (lf 7584194605) (lf 7584194605))) (node (node (lf 13624270987) (lf 1026919680147488820) (lf 13624270987) (lf 13624270987)) (node (lf 12282388627) (lf 9371864823832450269238) (lf 12282388627) (lf 12282388627)) (node (lf 123709085573265) (lf 936845487771353136) (lf 123709085573265) (lf 123709085573265)) (node (lf 16980549861) (lf 936853186835775520) (lf 16980549861) (lf 16980549861))) (node (node (lf 1237015) (lf 123154362794074) (lf 1237015) (lf 1237015)) (node (lf 1531963) (lf 9298086866831360507980) (lf 1531963) (lf 1531963)) (node (lf 12765696388194831515674) (lf 6936768482219049484300) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3244301) (lf 855787295641927736) (lf 3244301) (lf 3244301))) (node (node (lf 2214813719) (lf 963882476215304236) (lf 2214813719) (lf 2214813719)) (node (lf 125907571876035) (lf 123152819290202) (lf 125907571876035) (lf 125907571876035)) (node (lf 134705812644005) (lf 114358739402766) (lf 134705812644005) (lf 134705812644005)) (lf 3457357))) (node (node (node (lf 1597603) (lf 8925855751) (lf 1597603) (lf 1597603)) (node (lf 12550758563) (lf 139646433361966) (lf 12550758563) (lf 12550758563)) (node (lf 121509793800333) (lf 124809469149206) (lf 121509793800333) (lf 121509793800333)) (node (lf 8523735143) (lf 999913476552523798) (lf 8523735143) (lf 8523735143))) (node (node (lf 113809185431691) (lf 100063074762759) (lf 113809185431691) (lf 113809185431691)) (node (lf 101716973740181) (lf 9371954895824997842998) (lf 101716973740181) (lf 101716973740181)) (node (lf 117661905731730) (lf 1022438074309378108) (lf 117661905731730) (lf 117661905731730)) (node (lf 134155989614776) (lf 127554087092256) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 3825410069) (lf 1144037459580928096) (lf 3825410069) (lf 3825410069)) (node (lf 9224227824150619963546) (lf 8486511192379956658252) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 138553499295948) (lf 7674512145478718750734) (lf 138553499295948) (lf 138553499295948)) (node (lf 3522847) (lf 108864268189756) (lf 3522847) (lf 3522847))) (node (node (lf 15100813457) (lf 123151745499180) (lf 15100813457) (lf 15100813457)) (node (lf 118211393151171) (lf 1135030259722092640) (lf 118211393151171) (lf 118211393151171)) (node (lf 128108608413863) (lf 6789122476433113088020) (lf 128108608413863) (lf 128108608413863)) (lf 3359063))) (node (node (node (lf 1237127) (lf 125353386082348) (lf 1237127) (lf 1237127)) (node (lf 25841409253391) (lf 9298077846437966217268) (lf 25841409253391) (lf 25841409253391)) (node (lf 122609573945543) (lf 1022424878290599968) (lf 122609573945543) (lf 122609573945543)) (node (lf 13577312604388730732592) (lf 7674638252865355120666) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 9731956877) (lf 102262098051077) (lf 9731956877) (lf 9731956877)) (node (lf 1499191) (lf 9298077849736501100602) (lf 1499191) (lf 1499191)) (node (lf 122610110882003) (lf 15235416144) (lf 122610110882003) (lf 122610110882003)) (node (lf 14020088509751603462204) (lf 96768163708966) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 6107127827) (lf 112155286683692) (lf 6107127827) (lf 6107127827)) (node (lf 16980091067) (lf 1008919572671840334) (lf 16980091067) (lf 16980091067)) (node (lf 12986944727638820388896) (lf 855771899660337166) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3309873) (lf 108864805060676) (lf 3309873) (lf 3309873))) (node (node (lf 88255274414894044227608580) (lf 138546787516460) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 7047028805) (lf 1022424876948422668) (lf 7047028805) (lf 7047028805)) (node (lf 1049465172316979368) (lf 101165002326036) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3408225))) (node (node (node (lf 1253521) (lf 7516569605) (lf 1253521) (lf 1253521)) (node (lf 11879645328) (lf 8486529193584326639668) (lf 11879645328) (lf 11879645328)) (node (lf 8781650092016033906830) (lf 15235055652) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2056419) (lf 127553684439066) (lf 2056419) (lf 2056419))) (node (node (lf 10403094675) (lf 1026932874152804428) (lf 10403094675) (lf 10403094675)) (node (lf 855785096552530070) (lf 1144016568389943354) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 6510288983) (lf 6051198665889813790732) (lf 6510288983) (lf 6510288983)) (node (lf 140204511576254) (lf 882809992380973104) (lf 140204511576254) (lf 140204511576254))) (node (node (lf 10805747853) (lf 1035926877187244076) (lf 10805747853) (lf 10805747853)) (node (lf 175925887434784) (lf 117655261102166) (lf 175925887434784) (lf 175925887434784)) (node (lf 1013431976714698912) (lf 7674638246268285353998) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3522875) (lf 120960775323736) (lf 3522875) (lf 3522875))) (node (node (lf 819747502366670982) (lf 1035930175722176558) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 6107537483) (lf 1022425976594284558) (lf 6107537483) (lf 6107537483)) (node (lf 1941707) (lf 84672461881366) (lf 1941707) (lf 1941707)) (lf 3457387)))) (node (node (node (node (lf 1204357) (lf 3416479) (lf 1204357) (lf 1204357)) (node (lf 11879653541) (lf 125351037190190) (lf 11879653541) (lf 11879653541)) (node (lf 100344827939109294114947140) (lf 1022438071625023508) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8389501005) (lf 96767089967126) (lf 8389501005) (lf 8389501005))) (node (node (lf 1155085) (lf 1144013269854748677) (lf 1155085) (lf 1155085)) (node (lf 1482805) (lf 9298086854736732602422) (lf 1482805) (lf 1482805)) (node (lf 8265082710607389065360) (lf 11811971120) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 8523800663) (lf 7674728328156437577760) (lf 8523800663) (lf 8523800663))) (node (node (lf 118209782161559) (lf 138546787336197) (lf 118209782161559) (lf 118209782161559)) (node (lf 94905178115550791936065562) (lf 8412679180088710447180) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 68725987057755) (lf 7674674273965792755724) (lf 68725987057755) (lf 68725987057755)) (node (lf 3162383) (lf 936853188446388280) (lf 3162383) (lf 3162383))) (node (node (lf 157232310468630) (lf 1035940071326973996) (lf 157232310468630) (lf 157232310468630)) (node (lf 8412634141899923931268) (lf 1135032458745249882) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9003074085041039229092) (lf 120955809267726) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3440975))) (node (node (node (lf 172037) (lf 98965106622508) (lf 172037) (lf 172037)) (node (lf 24741897609229) (lf 819754095744565300) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854109071898132620) (lf 1022413882771505178) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8523735087) (lf 1044957169407819798) (lf 8523735087) (lf 8523735087))) (node (node (lf 113259295359110) (lf 918836587491065914) (lf 113259295359110) (lf 113259295359110)) (node (lf 103916265447589) (lf 9371972910223507357750) (lf 103916265447589) (lf 103916265447589)) (node (lf 5973254165) (lf 16845865020) (lf 5973254165) (lf 5973254165)) (node (lf 1007707) (lf 8117360116132747804708) (lf 1007707) (lf 1007707))) (node (node (lf 5973155865) (lf 1144039658604183652) (lf 5973155865) (lf 5973155865)) (node (lf 4094124085) (lf 8486529206778466173004) (lf 4094124085) (lf 4094124085)) (node (lf 140202699579599) (lf 7231799294908138962958) (lf 140202699579599) (lf 140202699579599)) (node (lf 3309861) (lf 1044957171957956668) (lf 3309861) (lf 3309861))) (node (node (lf 3422871587) (lf 138546787336236) (lf 3422871587) (lf 3422871587)) (node (lf 7896134315035445444742) (lf 9371981942711529554020) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1071983720075411622) (lf 999887088138846228) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3490135))) (node (node (node (lf 335889) (lf 139646432804869) (lf 335889) (lf 335889)) (node (lf 11142328842871013425166) (lf 9298086853637220974644) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 122609573945487) (lf 1022438072430329888) (lf 122609573945487) (lf 122609573945487)) (node (lf 958515) (lf 101165404979226) (lf 958515) (lf 958515))) (node (node (lf 10805715085) (lf 1135009369739460666) (lf 10805715085) (lf 10805715085)) (node (lf 11437512781245968695318) (lf 8486430117691059191866) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 122610110881943) (lf 15235481688) (lf 122610110881943) (lf 122610110881943)) (node (lf 1139548161054572732) (lf 12752044070) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 12550627467) (lf 123151745138732) (lf 12550627467) (lf 12550627467)) (node (lf 12819316918) (lf 1144027563506221134) (lf 12819316918) (lf 12819316918)) (node (lf 123710025212113) (lf 999887087736193038) (lf 123710025212113) (lf 123710025212113)) (node (lf 3522869) (lf 120959433146436) (lf 3522869) (lf 3522869))) (node (node (lf 810740302977712260) (lf 98962086723630) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 13490512069) (lf 124809469067276) (lf 13490512069) (lf 13490512069)) (node (lf 892971) (lf 107762072190996) (lf 892971) (lf 892971)) (lf 3391845))) (node (node (node (lf 1646745) (lf 138547391594542) (lf 1646745) (lf 1646745)) (node (lf 11879645328) (lf 1135006070466281524) (lf 11879645328) (lf 11879645328)) (node (lf 44535523155985) (lf 936839988602601510) (lf 44535523155985) (lf 44535523155985)) (node (lf 1728691) (lf 91270202834976) (lf 1728691) (lf 1728691))) (node (node (lf 12013723795) (lf 1135019265209892940) (lf 12013723795) (lf 12013723795)) (node (lf 1515577) (lf 9371954898024021098554) (lf 1515577) (lf 1515577)) (node (lf 6510288921) (lf 5903651734897633214476) (lf 6510288921) (lf 6510288921)) (node (lf 3482023) (lf 122058542809136) (lf 3482023) (lf 3482023))) (node (node (lf 14832377997) (lf 918834384642424876) (lf 14832377997) (lf 14832377997)) (node (lf 1597507) (lf 1008923971792142422) (lf 1597507) (lf 1597507)) (node (lf 843875) (lf 101164599672846) (lf 843875) (lf 843875)) (node (lf 3473729) (lf 15571075176) (lf 3473729) (lf 3473729))) (node (node (lf 1035927981061849222) (lf 927853678659469358) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13893214411) (lf 1022438071222370318) (lf 13893214411) (lf 13893214411)) (node (lf 1958091) (lf 7231844335302459260950) (lf 1958091) (lf 1958091)) (lf 3375473)))) (node (node (node (node (lf 1204359) (lf 3539325) (lf 1204359) (lf 1204359)) (node (lf 15637815465) (lf 1026943867054456878) (lf 15637815465) (lf 15637815465)) (node (lf 121509793849541) (lf 1022401787874983958) (lf 121509793849541) (lf 121509793849541)) (node (lf 15906676941) (lf 103364159832086) (lf 15906676941) (lf 15906676941))) (node (node (lf 9887797121270329483268) (lf 918834388467810358) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 31339638464533) (lf 9371909859828724056118) (lf 31339638464533) (lf 31339638464533)) (node (lf 1008921229187940496) (lf 1022420481854636088) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 7986667575) (lf 999907979665391648) (lf 7986667575) (lf 7986667575))) (node (node (lf 7896026202252887867526) (lf 139646433181703) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 105016045559963) (lf 9371909871923351961676) (lf 105016045559963) (lf 105016045559963)) (node (lf 6510321741) (lf 8117450174931155845132) (lf 6510321741) (lf 6510321741)) (node (lf 3277077) (lf 107764488110136) (lf 3277077) (lf 3277077))) (node (node (lf 1318945) (lf 113255738097708) (lf 1318945) (lf 1318945)) (node (lf 1630279) (lf 138546787516506) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 5682272796012252938260) (lf 1892455) (lf 1892455)) (lf 3244369))) (node (node (node (lf 1220741) (lf 112159112134700) (lf 1220741) (lf 1220741)) (node (lf 33538393350157) (lf 8486340042399976734772) (lf 33538393350157) (lf 33538393350157)) (node (lf 44535523106831) (lf 1022438072027676698) (lf 44535523106831) (lf 44535523106831)) (node (lf 17114718415) (lf 855771900465643546) (lf 17114718415) (lf 17114718415))) (node (node (lf 3288473615) (lf 963872583764852794) (lf 3288473615) (lf 3288473615)) (node (lf 134702591025301) (lf 9372080996614564446262) (lf 134702591025301) (lf 134702591025301)) (node (lf 12544308438262711205956) (lf 15235317828) (lf 12544308438262711205956) (lf 12544308438262711205956)) (node (lf 2056379) (lf 107763145932836) (lf 2056379) (lf 2056379))) (node (node (lf 14563877015) (lf 138547391594608) (lf 14563877015) (lf 14563877015)) (node (lf 68723570860085) (lf 9298194953222417596492) (lf 68723570860085) (lf 68723570860085)) (node (lf 139653010940110) (lf 82472901722126) (lf 139653010940110) (lf 139653010940110)) (node (lf 3440941) (lf 122059750883408) (lf 3440941) (lf 3440941))) (node (node (lf 12013854883) (lf 1135030259721961516) (lf 12013854883) (lf 12013854883)) (node (lf 8486466157489704943750) (lf 1144040757645934694) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13282128667113555558440) (lf 8117306064141126238228) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3359067))) (node (node (node (lf 1187975) (lf 100064484048942) (lf 1187975) (lf 1187975)) (node (lf 62125695688749) (lf 1026919677798596660) (lf 62125695688749) (lf 62125695688749)) (node (lf 131406606491847) (lf 16845635616) (lf 131406606491847) (lf 131406606491847)) (node (lf 811091) (lf 107762474844186) (lf 811091) (lf 811091))) (node (node (lf 14027071633) (lf 927853682484691020) (lf 14027071633) (lf 14027071633)) (node (lf 105015777091751) (lf 8486466146488078221370) (lf 105015777091751) (lf 105015777091751)) (node (lf 118211661586583) (lf 16846127196) (lf 118211661586583) (lf 118211661586583)) (node (lf 1720444884832141422) (lf 8117396151526836600880) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 12684894363) (lf 139646432821292) (lf 12684894363) (lf 12684894363)) (node (lf 17047216310) (lf 1026933972255146062) (lf 17047216310) (lf 17047216310)) (node (lf 123710025113761) (lf 90169483231246) (lf 123710025113761) (lf 123710025113761)) (node (lf 3522871) (lf 120959567364166) (lf 3522871) (lf 3522871))) (node (node (lf 1026919682362613892) (lf 100063074762798) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 14027399365) (lf 675618016075104270) (lf 14027399365) (lf 14027399365)) (node (lf 909355) (lf 14899380244) (lf 909355) (lf 909355)) (lf 3408231))) (node (node (node (lf 1006739467) (lf 837768495663366196) (lf 1006739467) (lf 1006739467)) (node (lf 3959857203) (lf 8412553067204515938358) (lf 3959857203) (lf 3959857203)) (node (lf 62128917192721) (lf 15235072038) (lf 62128917192721) (lf 62128917192721)) (node (lf 1024117) (lf 96767761055776) (lf 1024117) (lf 1024117))) (node (node (lf 7748434236364146507923) (lf 113258623877198) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11511025036863824265240) (lf 1035930176393625658) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 14564384921) (lf 7231844329804901122060) (lf 14564384921) (lf 14564384921)) (node (lf 3178761) (lf 107763951239216) (lf 3178761) (lf 3178761))) (node (node (lf 14832607381) (lf 963872580610506796) (lf 14832607381) (lf 14832607381)) (node (lf 13624729795) (lf 1026938370301657174) (lf 13624729795) (lf 13624729795)) (node (lf 1859747) (lf 990896381156360206) (lf 1859747) (lf 1859747)) (lf 3195205)) (node (node (lf 3825541159) (lf 1035940071326973998) (lf 3825541159) (lf 3825541159)) (node (lf 13893197963) (lf 16845488142) (lf 13893197963) (lf 13893197963)) (node (lf 2056395) (lf 8117288050842128351254) (lf 2056395) (lf 2056395)) (lf 3482023)))) (node (node (node (node (lf 1335435) (lf 3441023) (lf 1335435) (lf 1335435)) (node (lf 3020251171) (lf 1135032458745249838) (lf 3020251171) (lf 3020251171)) (node (lf 130306960662733) (lf 1022420479572934678) (lf 130306960662733) (lf 130306960662733)) (node (lf 7584211047) (lf 107762206408726) (lf 7584211047) (lf 7584211047))) (node (node (lf 1171471) (lf 1026920777309929479) (lf 1171471) (lf 1171471)) (node (lf 93091568025198314593337364) (lf 1135007169977729078) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6107619411) (lf 16845832248) (lf 6107619411) (lf 6107619411)) (node (lf 15638143161) (lf 999917875270189088) (lf 15638143161) (lf 15638143161))) (node (node (lf 2214797335) (lf 123154228707424) (lf 2214797335) (lf 2214797335)) (node (lf 105015911276699) (lf 112157702963276) (lf 105015911276699) (lf 105015911276699)) (node (lf 139103322218701) (lf 118756651761676) (lf 139103322218701) (lf 139103322218701)) (node (lf 3277079) (lf 127555697705016) (lf 3277079) (lf 3277079))) (node (node (lf 794657) (lf 117653784674348) (lf 794657) (lf 794657)) (node (lf 98531217821732469624815622) (lf 9371972933313251541088) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108203214782563847118798918) (lf 82473304375316) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3391829))) (node (node (node (lf 188423) (lf 123151745122309) (lf 188423) (lf 188423)) (node (lf 90673421238057828838834188) (lf 7896125296833490157620) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12322920481182758518798) (lf 1022407286104293408) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 13577312605488510992464) (lf 999887088541499418) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5435957261) (lf 1008908580172857402) (lf 5435957261) (lf 5435957261)) (node (lf 9002857885867424759956) (lf 8265060181606887161914) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12618104419557713788998) (lf 15235334214) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 14020088513050675347516) (lf 6789194543922755797030) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 12416458905) (lf 1144052852743716988) (lf 12416458905) (lf 12416458905)) (node (lf 8389107757) (lf 9372081008709192351820) (lf 8389107757) (lf 8389107757)) (node (lf 53332555800609) (lf 7674539167076483022862) (lf 53332555800609) (lf 53332555800609)) (node (lf 3408175) (lf 1818814) (lf 3408175) (lf 3408175))) (node (node (lf 55528894341157) (lf 1135032458745249836) (lf 55528894341157) (lf 55528894341157)) (node (lf 5973286983) (lf 1022398488668962828) (lf 5973286983) (lf 5973286983)) (node (lf 15638257865) (lf 7674638249566820237332) (lf 15638257865) (lf 15638257865)) (lf 3490139))) (node (node (node (lf 1187973) (lf 8926216238) (lf 1187973) (lf 1187973)) (node (lf 62125695672361) (lf 8412724202890844700724) (lf 62125695672361) (lf 62125695672361)) (node (lf 8191291231262545068174) (lf 1022420480512458788) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2056437) (lf 118757591285786) (lf 2056437) (lf 2056437))) (node (node (lf 1543675923) (lf 963882479503720524) (lf 1543675923) (lf 1543675923)) (node (lf 105015642841239) (lf 1026922976333479994) (lf 105015642841239) (lf 105015642841239)) (node (lf 972895731106496662) (lf 5903597691702104670220) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 1720444884832141422) (lf 855787295105056816) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 14832328853) (lf 963869282075574316) (lf 14832328853) (lf 14832328853)) (node (lf 4094042145) (lf 1135020364117442638) (lf 4094042145) (lf 4094042145)) (node (lf 123709622460577) (lf 91268994875406) (lf 123709622460577) (lf 123709622460577)) (node (lf 3391803) (lf 120960238452816) (lf 3391803) (lf 3391803))) (node (node (lf 56628540203047) (lf 963872580610506798) (lf 56628540203047) (lf 56628540203047)) (node (lf 15638077641) (lf 1022407284896333838) (lf 15638077641) (lf 15638077641)) (node (lf 109412288176133264657432618) (lf 7231817313704694988822) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3539303))) (node (node (node (lf 9597722763) (lf 98964972716084) (lf 9597722763) (lf 9597722763)) (node (lf 12148170915) (lf 8265060179407863906358) (lf 12148170915) (lf 12148170915)) (node (lf 101553901350691461164236816) (lf 1022424879364341808) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 958517) (lf 855787294031314976) (lf 958517) (lf 958517))) (node (node (lf 10182836929063844724740) (lf 1135020364721520718) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12416639129) (lf 1144016568390123578) (lf 12416639129) (lf 12416639129)) (node (lf 12765696388745191374922) (lf 6493992581253686394892) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 3293449) (lf 118759067680816) (lf 3293449) (lf 3293449))) (node (node (lf 990895282853200020) (lf 1035930175722176556) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 1613893) (lf 1144031961552912470) (lf 1613893) (lf 1613893)) (node (lf 107598678076773038304280612) (lf 8117459183229922230286) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3211591)) (node (node (lf 7046766629) (lf 113255738097710) (lf 7046766629) (lf 7046766629)) (node (lf 51132458688581) (lf 1022408384810631188) (lf 51132458688581) (lf 51132458688581)) (node (lf 1941613) (lf 8117315072439892623382) (lf 1941613) (lf 1941613)) (lf 3424627))))) (node (node (node (node (node (lf 286739) (lf 3219847) (lf 286739) (lf 286739)) (node (lf 11879653543) (lf 117655261069358) (lf 11879653543) (lf 11879653543)) (node (lf 51132727140365) (lf 936830092997951508) (lf 51132727140365) (lf 51132727140365)) (node (lf 8389501029) (lf 7674638250666331865110) (lf 8389501029) (lf 8389501029))) (node (node (lf 11476885643) (lf 98964972896308) (lf 11476885643) (lf 11476885643)) (node (lf 12550824099) (lf 927841584836886582) (lf 12550824099) (lf 12550824099)) (node (lf 123709085556937) (lf 1022435874480783408) (lf 123709085556937) (lf 123709085556937)) (node (lf 16980549813) (lf 990896382364319776) (lf 16980549813) (lf 16980549813))) (node (node (lf 5838675991) (lf 125353251864666) (lf 5838675991) (lf 5838675991)) (node (lf 11585104750433446281258) (lf 9371873843126332932172) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 1810525) (lf 7231916387398939181068) (lf 1810525) (lf 1810525)) (node (lf 3260685) (lf 999902483717783608) (lf 3260685) (lf 3260685))) (node (node (lf 2214813711) (lf 112156226453548) (lf 2214813711) (lf 2214813711)) (node (lf 125907840311491) (lf 1135030259721961562) (lf 125907840311491) (lf 125907840311491)) (node (lf 128108474179749) (lf 8117540248023215046670) (lf 128108474179749) (lf 128108474179749)) (lf 3490125))) (node (node (node (lf 7158066364012550996100) (lf 8925855788) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12550758539) (lf 1144052852273938478) (lf 12550758539) (lf 12550758539)) (node (lf 8707854109071898132676) (lf 15234940950) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449927759) (lf 114359276273686) (lf 7449927759) (lf 7449927759))) (node (node (lf 79174434898054) (lf 100064618741814) (lf 79174434898054) (lf 79174434898054)) (node (lf 103915996995749) (lf 8486529194683838267446) (lf 103915996995749) (lf 103915996995749)) (node (lf 6241804309) (lf 12617277500) (lf 6241804309) (lf 6241804309)) (node (lf 15571026104) (lf 6936768495413189017636) (lf 15571026104) (lf 15571026104))) (node (node (lf 5972893717) (lf 1035953267681312868) (lf 5972893717) (lf 5972893717)) (node (lf 9224218816401005428890) (lf 1008918474234003532) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 123710025162959) (lf 81373390077966) (lf 123710025162959) (lf 123710025162959)) (node (lf 3195173) (lf 114361826410556) (lf 3195173) (lf 3195173))) (node (node (lf 123156108083344) (lf 125351037190188) (lf 123156108083344) (lf 123156108083344)) (node (lf 127007486173379) (lf 1144037459111051360) (lf 127007486173379) (lf 127007486173379)) (node (lf 1071984270166999238) (lf 855771900062990356) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 3408215))) (node (node (node (lf 1368199) (lf 8926396460) (lf 1368199) (lf 1368199)) (node (lf 11142049619144025096206) (lf 9371864822732938641460) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 131405666967751) (lf 1022425977802244128) (lf 131405666967751) (lf 131405666967751)) (node (lf 974965) (lf 8117360110635189665818) (lf 974965) (lf 974965))) (node (node (lf 10805715087) (lf 102263507779642) (lf 10805715087) (lf 10805715087)) (node (lf 31339772698647) (lf 9371864826031473524794) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311441748167) (lf 1022438076188426328) (lf 119311441748167) (lf 119311441748167)) (node (lf 139104127525053) (lf 8560118003799113007142) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 6107127819) (lf 113254932529196) (lf 6107127819) (lf 6107127819)) (node (lf 16980091061) (lf 1026933971449757774) (lf 16980091061) (lf 16980091061)) (node (lf 1585320401323098144) (lf 7231844330904412749838) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3375413) (lf 8560226106682844512324) (lf 3375413) (lf 3375413))) (node (node (lf 125905424130211) (lf 139646433361964) (lf 125905424130211) (lf 125905424130211)) (node (lf 5973352521) (lf 1022431474018287628) (lf 5973352521) (lf 5973352521)) (node (lf 909421) (lf 103364025614356) (lf 909421) (lf 909421)) (lf 3490145))) (node (node (node (lf 1384593) (lf 8926396462) (lf 1384593) (lf 1384593)) (node (lf 1450152) (lf 1026919678603984948) (lf 1450152) (lf 1450152)) (node (lf 1712209) (lf 16845668388) (lf 1712209) (lf 1712209)) (node (lf 2056403) (lf 6493992592248802672672) (lf 2056403) (lf 2056403))) (node (node (lf 12013707411) (lf 1035940073407561804) (lf 12013707411) (lf 12013707411)) (node (lf 828762948696850582) (lf 8412724206189379584058) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 5973401625) (lf 7231790286609372577804) (lf 5973401625) (lf 5973401625)) (node (lf 1148555359906676926) (lf 936853187909517360) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 12684894357) (lf 98963563118636) (lf 12684894357) (lf 12684894357)) (node (lf 175925887369248) (lf 1135024762163773526) (lf 175925887369248) (lf 175925887369248)) (node (lf 1013431976446263456) (lf 8117360104038119899150) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3350935) (lf 14899937368) (lf 3350935) (lf 3350935))) (node (node (lf 1035920284480454790) (lf 102262098051118) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 6107553867) (lf 891790799799894030) (lf 6107553867) (lf 6107553867)) (node (lf 1941675) (lf 6493974572352735019030) (lf 1941675) (lf 1941675)) (lf 3506539)))) (node (node (node (node (lf 1335429) (lf 3441021) (lf 1335429) (lf 1335429)) (node (lf 12416524453) (lf 7516930094) (lf 12416524453) (lf 12416524453)) (node (lf 100344827939107644646129676) (lf 1044959918052671508) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8389500973) (lf 101165136543766) (lf 8389500973) (lf 8389500973))) (node (node (lf 9887652990688889487364) (lf 1144013270325116980) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 33538661834773) (lf 963870381855916086) (lf 33538661834773) (lf 33538661834773)) (node (lf 941365585509941392) (lf 15235153968) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 8523800631) (lf 8117450185926272122912) (lf 8523800631) (lf 8523800631))) (node (node (lf 118209782145171) (lf 138546787336199) (lf 118209782145171) (lf 118209782145171)) (node (lf 11585104749883086422042) (lf 8486466156383682871372) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 6241869901) (lf 101164465455116) (lf 6241869901) (lf 6241869901)) (node (lf 3178773) (lf 122058542874680) (lf 3178773) (lf 3178773))) (node (node (lf 157232310468622) (lf 112157702848556) (lf 157232310468622) (lf 157232310468622)) (node (lf 1026930679425286276) (lf 1144039658134208602) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 8707908163813707907236) (lf 1044957168870948878) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3457359))) (node (node (node (lf 303109) (lf 100064484048940) (lf 303109) (lf 303109)) (node (lf 33538124898317) (lf 7527109350565335220276) (lf 33538124898317) (lf 33538124898317)) (node (lf 8707854107422429315212) (lf 1022420479841370138) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449731119) (lf 14899396630) (lf 7449731119) (lf 7449731119))) (node (node (lf 1187857) (lf 918836587625283642) (lf 1187857) (lf 1187857)) (node (lf 103916265447573) (lf 1035927977370370102) (lf 103916265447573) (lf 103916265447573)) (node (lf 7852499013) (lf 114361960783952) (lf 7852499013) (lf 7852499013)) (node (lf 1007675) (lf 96768029491236) (lf 1007675) (lf 1007675))) (node (node (lf 10268893333) (lf 1144039658738401380) (lf 10268893333) (lf 10268893333)) (node (lf 4094124077) (lf 1026932872743518284) (lf 4094124077) (lf 4094124077)) (node (lf 1144037465621446862) (lf 7674521152677973508110) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3309863) (lf 14899707964) (lf 3309863) (lf 3309863))) (node (node (lf 11208532131) (lf 139646433181740) (lf 11208532131) (lf 11208532131)) (node (lf 8486430125394151096454) (lf 1144039658134306916) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1908841) (lf 87970862596116) (lf 1908841) (lf 1908841)) (lf 3211609))) (node (node (node (lf 598033) (lf 139646903238700) (lf 598033) (lf 598033)) (node (lf 11142328842320922066958) (lf 8265105214304626065460) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 131405666967695) (lf 124809469231136) (lf 131405666967695) (lf 131405666967695)) (node (lf 974947) (lf 103364428267546) (lf 974947) (lf 974947))) (node (node (lf 11879456909) (lf 1144016568860000314) (lf 11879456909) (lf 11879456909)) (node (lf 11437512781245968597014) (lf 927843785336537146) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 119311441649815) (lf 124809469722716) (lf 119311441649815) (lf 119311441649815)) (node (lf 1139548160517701820) (lf 114360350015526) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 102264984453258) (lf 125351036829740) (lf 102264984453258) (lf 102264984453258)) (node (lf 139650796044470) (lf 8412724217184495861838) (lf 139650796044470) (lf 139650796044470)) (node (lf 123710025212065) (lf 87970459942926) (lf 123710025212065) (lf 123710025212065)) (node (lf 3408183) (lf 14899773508) (lf 3408183) (lf 3408183))) (node (node (lf 1026913085091496068) (lf 98963563118638) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 14027399367) (lf 15234859020) (lf 14027399367) (lf 14027399367)) (node (lf 909411) (lf 114359142055956) (lf 909411) (lf 909411)) (lf 3424613))) (node (node (node (lf 1646761) (lf 139646903238702) (lf 1646761) (lf 1646761)) (node (lf 11879645328) (lf 1144013269855240244) (lf 11879645328) (lf 11879645328)) (node (lf 62128917192783) (lf 1022435873809694758) (lf 62128917192783) (lf 62128917192783)) (node (lf 1126034062429536434) (lf 855780696961450016) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 14161207443) (lf 1144026463994478597) (lf 14161207443) (lf 14161207443)) (node (lf 3825655861) (lf 8486529196882861523002) (lf 3825655861) (lf 3825655861)) (node (lf 12691792317210438467608) (lf 6051252709085342334988) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3514795) (lf 1044939578966605872) (lf 3514795) (lf 3514795))) (node (node (lf 14832607393) (lf 1026920777309929516) (lf 14832607393) (lf 14832607393)) (node (lf 4765294659) (lf 9298167937122211463254) (lf 4765294659) (lf 4765294659)) (node (lf 1876195) (lf 8117414147233648443406) (lf 1876195) (lf 1876195)) (lf 3506497)) (node (node (lf 1384489) (lf 963882476215304238) (lf 1384489) (lf 1384489)) (node (lf 13758980291) (lf 124809469083662) (lf 13758980291) (lf 13758980291)) (node (lf 1958059) (lf 7305631311597431685142) (lf 1958059) (lf 1958059)) (lf 3408241)))) (node (node (node (node (lf 1335431) (lf 3359103) (lf 1335431) (lf 1335431)) (node (lf 15637881001) (lf 123152819290158) (lf 15637881001) (lf 15637881001)) (node (lf 121510062301381) (lf 1022405086409916438) (lf 121510062301381) (lf 121510062301381)) (node (lf 16980484301) (lf 990896381693231126) (lf 16980484301) (lf 16980484301))) (node (node (lf 13758472331) (lf 1008906381015384118) (lf 13758472331) (lf 13758472331)) (node (lf 33538661720085) (lf 1008906378532306998) (lf 33538661720085) (lf 33538661720085)) (node (lf 1728595) (lf 936849884207251512) (lf 1728595) (lf 1728595)) (node (lf 16443580633) (lf 108862389141536) (lf 16443580633) (lf 16443580633))) (node (node (lf 963870386017198214) (lf 1026943869269082208) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 103916399648939) (lf 1008918473160212556) (lf 103916399648939) (lf 103916399648939)) (node (lf 8389402717) (lf 107761535320076) (lf 8389402717) (lf 8389402717)) (node (lf 3293461) (lf 114361557975096) (lf 3293461) (lf 3293461))) (node (node (lf 270361) (lf 1008919572671741996) (lf 270361) (lf 270361)) (node (lf 56630151028807) (lf 139646433362010) (lf 56630151028807) (lf 56630151028807)) (node (lf 65427989127239) (lf 5903633724897170210836) (lf 65427989127239) (lf 65427989127239)) (lf 3260753))) (node (node (node (lf 1351813) (lf 6040158213) (lf 1351813) (lf 1351813)) (node (lf 33538124849165) (lf 837768494254080052) (lf 33538124849165) (lf 33538124849165)) (node (lf 12322920481182758551622) (lf 138003608715290) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 139654017630414) (lf 7231844337501482516506) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 5435957263) (lf 963872583899070522) (lf 5435957263) (lf 5435957263)) (node (lf 103915996881045) (lf 7600977394952135344186) (lf 103915996881045) (lf 103915996881045)) (node (lf 12544308438262308438036) (lf 1022435875957178438) (lf 12544308438262308438036) (lf 12544308438262308438036)) (node (lf 2072701) (lf 108862657576996) (lf 2072701) (lf 2072701))) (node (node (lf 10805780629) (lf 138547525812336) (lf 10805780629) (lf 10805780629)) (node (lf 68723570860077) (lf 9371981929517390020684) (lf 68723570860077) (lf 68723570860077)) (node (lf 139652943757518) (lf 6493947546356924235790) (lf 139652943757518) (lf 139652943757518)) (node (lf 3457325) (lf 13960200272) (lf 3457325) (lf 3457325))) (node (node (lf 8338730055520019054755) (lf 1144037459110920236) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1646665) (lf 9372081023002843512934) (lf 1646665) (lf 1646665)) (node (lf 13282160193960348811304) (lf 90169885884436) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3391835))) (node (node (node (lf 1253511) (lf 102263507337262) (lf 1253511) (lf 1253511)) (node (lf 3288719401) (lf 98963563429940) (lf 3288719401) (lf 3288719401)) (node (lf 122609439662223) (lf 1022408385884373028) (lf 122609439662223) (lf 122609439662223)) (node (lf 811059) (lf 999907979262738458) (lf 811059) (lf 811059))) (node (node (lf 14027202705) (lf 963882476215304197) (lf 14027202705) (lf 14027202705)) (node (lf 105015777091735) (lf 963872582355566650) (lf 105015777091735) (lf 105015777091735)) (node (lf 122609976533143) (lf 1859806) (lf 122609976533143) (lf 122609976533143)) (node (lf 1720444884832141422) (lf 999900284157624368) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 14832378011) (lf 837768490630152236) (lf 14832378011) (lf 14832378011)) (node (lf 139650796044470) (lf 9298185947122674466894) (lf 139650796044470) (lf 139650796044470)) (node (lf 123709890961617) (lf 7674593210272011567118) (lf 123709890961617) (lf 123709890961617)) (node (lf 3227961) (lf 14899789894) (lf 3227961) (lf 3227961))) (node (node (lf 1368103) (lf 1135007169977434158) (lf 1368103) (lf 1368103)) (node (lf 14564270277) (lf 1022399588314824718) (lf 14564270277) (lf 14564270277)) (node (lf 811083) (lf 127553281785876) (lf 811083) (lf 811083)) (lf 3424615))) (node (node (node (lf 1812045835) (lf 918833288956182580) (lf 1812045835) (lf 1812045835)) (node (lf 3959873587) (lf 837769593765707830) (lf 3959873587) (lf 3959873587)) (node (lf 101553310987325458780586000) (lf 16845684774) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8389566517) (lf 855785095008026656) (lf 8389566517) (lf 8389566517))) (node (node (lf 1220629) (lf 1026933973664432206) (lf 1220629) (lf 1220629)) (node (lf 101717107974297) (lf 9298194943326812946490) (lf 101717107974297) (lf 101717107974297)) (node (lf 15101272265) (lf 7674566187574735667212) (lf 15101272265) (lf 15101272265)) (node (lf 3211529) (lf 108863462883376) (lf 3211529) (lf 3211529))) (node (node (lf 14832607373) (lf 102260621656108) (lf 14832607373) (lf 14832607373)) (node (lf 14161600707) (lf 9371972927815693402198) (lf 14161600707) (lf 14161600707)) (node (lf 1876069) (lf 12751847438) (lf 1876069) (lf 1876069)) (lf 3227973)) (node (node (lf 7046766631) (lf 112157702848558) (lf 7046766631) (lf 7046766631)) (node (lf 927853687049044106) (lf 1022399588717477908) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2056363) (lf 999887088273063958) (lf 2056363) (lf 2056363)) (lf 3539313)))) (node (node (node (node (lf 1597579) (lf 3473791) (lf 1597579) (lf 1597579)) (node (lf 3959791659) (lf 126451354222638) (lf 3959791659) (lf 3959791659)) (node (lf 121510062301325) (lf 1022425977131155478) (lf 121510062301325) (lf 121510062301325)) (node (lf 8523751535) (lf 8117459187627968741398) (lf 8523751535) (lf 8523751535))) (node (node (lf 5301739535) (lf 1035927978779656246) (lf 5301739535) (lf 5301739535)) (node (lf 93091568025196665124454420) (lf 1144014369366687798) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 6107586579) (lf 1022424880169648188) (lf 6107586579) (lf 6107586579)) (node (lf 16376463576) (lf 118757993938976) (lf 16376463576) (lf 16376463576))) (node (node (lf 3825410071) (lf 123152819290119) (lf 3825410071) (lf 3825410071)) (node (lf 105015911211163) (lf 1135019264605634636) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101305037) (lf 120955675049996) (lf 15101305037) (lf 15101305037)) (node (lf 3326231) (lf 12752224316) (lf 3326231) (lf 3326231))) (node (node (lf 6509830169) (lf 1008923970718318636) (lf 6509830169) (lf 6509830169)) (node (lf 113812943986883) (lf 1035951067114553440) (lf 113812943986883) (lf 113812943986883)) (node (lf 108203214782563847118798886) (lf 5903651739295679725588) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3424597))) (node (node (node (lf 319495) (lf 123154228576300) (lf 319495) (lf 319495)) (node (lf 26941189349415) (lf 918833286070501428) (lf 26941189349415) (lf 26941189349415)) (node (lf 12322920480632667160590) (lf 1022408385615937568) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 13577312605488510992432) (lf 87971265249306) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 3288604689) (lf 1026922978548154426) (lf 3288604689) (lf 3288604689)) (node (lf 9002839869819446395028) (lf 8412634134196832010298) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12618104419557713788950) (lf 1022435876628267088) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 14020088513050675216444) (lf 8117360117232259432486) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 14563942553) (lf 98959536537644) (lf 14563942553) (lf 14563942553)) (node (lf 68723570810925) (lf 963883575995449422) (lf 68723570810925) (lf 68723570810925)) (node (lf 53332555735073) (lf 8117261024846317568014) (lf 53332555735073) (lf 53332555735073)) (node (lf 3440943) (lf 15570813032) (lf 3440943) (lf 3440943))) (node (node (lf 88253503491431971867082756) (lf 1144039658134208556) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7047028807) (lf 1022405085738827788) (lf 7047028807) (lf 7047028807)) (node (lf 15638257833) (lf 8117360107336654782484) (lf 15638257833) (lf 15638257833)) (lf 3539291))) (node (node (node (lf 1253509) (lf 123154228576302) (lf 1253509) (lf 1253509)) (node (lf 7583703085) (lf 1008905280094470196) (lf 7583703085) (lf 7583703085)) (node (lf 8781587041621250719886) (lf 936838889090973732) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2007267) (lf 120956614574106) (lf 2007267) (lf 2007267))) (node (node (lf 1812111379) (lf 112159112249420) (lf 1812111379) (lf 1812111379)) (node (lf 100617327796375) (lf 1035930175722438714) (lf 100617327796375) (lf 100617327796375)) (node (lf 999917878962077846) (lf 6493893502061884063756) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 140203773386943) (lf 7231970450385677025328) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 12684845197) (lf 98962086723628) (lf 12684845197) (lf 12684845197)) (node (lf 3825606689) (lf 1144027563506401358) (lf 3825606689) (lf 3825606689)) (node (lf 1013431976714764496) (lf 855780695753490446) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3440955) (lf 14899871824) (lf 3440955) (lf 3440955))) (node (node (lf 88858040197222780681601030) (lf 102260621656110) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15638143177) (lf 1022408384407977998) (lf 15638143177) (lf 15638143177)) (node (lf 1958125) (lf 7674539171474529533974) (lf 1958125) (lf 1958125)) (lf 3309929))) (node (node (node (lf 10403029131) (lf 1008905281503756340) (lf 10403029131) (lf 10403029131)) (node (lf 12148170899) (lf 8412634131997808754742) (lf 12148170899) (lf 12148170899)) (node (lf 123709085573325) (lf 882802292242808880) (lf 123709085573325) (lf 123709085573325)) (node (lf 2072821) (lf 8117414157129253093408) (lf 2072821) (lf 2072821))) (node (node (lf 12147925139) (lf 1008923973335646294) (lf 12147925139) (lf 12147925139)) (node (lf 12416622761) (lf 9372080998813587701818) (lf 12416622761) (lf 12416622761)) (node (lf 12765696388745191374874) (lf 7674584201973245181964) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 3326217) (lf 120958090969136) (lf 3326217) (lf 3326217))) (node (node (lf 990895282853200012) (lf 102262098051116) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 6778560579) (lf 9372081014206750490710) (lf 6778560579) (lf 6778560579)) (node (lf 107598678076771388835266596) (lf 999907978457432078) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3293511)) (node (node (lf 3825606697) (lf 1008919572671741998) (lf 3825606697) (lf 3825606697)) (node (lf 42336231399437) (lf 1022413882368851988) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584194661) (lf 999890386807996438) (lf 7584194661) (lf 7584194661)) (lf 3539315))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3375485) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12416524455) (lf 1135024762163740718) (lf 12416524455) (lf 12416524455)) (node (lf 51132458639373) (lf 1022431474555158548) (lf 51132458639373) (lf 51132458639373)) (node (lf 7315693645) (lf 8117360108436166410262) (lf 7315693645) (lf 7315693645))) (node (node (lf 13624369291) (lf 1135006071070359604) (lf 13624369291) (lf 13624369291)) (node (lf 12550824083) (lf 8412643139197063512118) (lf 12550824083) (lf 12550824083)) (node (lf 123709085556881) (lf 1022438073504071728) (lf 123709085556881) (lf 123709085556881)) (node (lf 16443547829) (lf 122058542678048) (lf 16443547829) (lf 16443547829))) (node (node (lf 5838921751) (lf 126452763508826) (lf 5838921751) (lf 5838921751)) (node (lf 11585104750433446281242) (lf 963882476483821644) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 6510321755) (lf 7674638245168773726220) (lf 6510321755) (lf 6510321755)) (node (lf 3293453) (lf 8560136028093227171896) (lf 3293453) (lf 3293453))) (node (node (lf 2214780943) (lf 1008918473160097836) (lf 2214780943) (lf 2214780943)) (node (lf 125907840344261) (lf 1144037459110920282) (lf 125907840344261) (lf 125907840344261)) (node (lf 134705543946405) (lf 118756785979406) (lf 134705543946405) (lf 134705543946405)) (lf 3359055))) (node (node (node (lf 1089541) (lf 9060073516) (lf 1089541) (lf 1089541)) (node (lf 102266058326154) (lf 8264961099116549947444) (lf 102266058326154) (lf 102266058326154)) (node (lf 8117504253868195217548) (lf 16845553686) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7449927727) (lf 118757322850326) (lf 7449927727) (lf 7449927727))) (node (node (lf 927820697673220230) (lf 1135007170581987382) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 103915996995733) (lf 1026920778115612726) (lf 103915996995733) (lf 103915996995733)) (node (lf 6241853509) (lf 15235252284) (lf 6241853509) (lf 6241853509)) (node (lf 1024123) (lf 855780697229885476) (lf 1024123) (lf 1024123))) (node (node (lf 3825475609) (lf 125353251962980) (lf 3825475609) (lf 3825475609)) (node (lf 9224227823600260169882) (lf 9298167931624653324364) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 140202833862871) (lf 6493929531958414721038) (lf 140202833862871) (lf 140202833862871)) (node (lf 3227941) (lf 118759872987196) (lf 3227941) (lf 3227941))) (node (node (lf 2617548835) (lf 126450683035692) (lf 2617548835) (lf 2617548835)) (node (lf 127008023044291) (lf 9372081019704308629600) (lf 127008023044291) (lf 127008023044291)) (node (lf 1071984270166999206) (lf 7674566191972782178324) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3424599))) (node (node (node (lf 1630343) (lf 9060614188) (lf 1630343) (lf 1630343)) (node (lf 11142328842871013457958) (lf 927840485325258804) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 114912858267791) (lf 1022431475360464928) (lf 114912858267791) (lf 114912858267791)) (node (lf 958563) (lf 999895884634652698) (lf 958563) (lf 958563))) (node (node (lf 11879456911) (lf 102263641997370) (lf 11879456911) (lf 11879456911)) (node (lf 30239992635415) (lf 927843783860142138) (lf 30239992635415) (lf 30239992635415)) (node (lf 119311441748119) (lf 124809469689944) (lf 119311441748119) (lf 119311441748119)) (node (lf 1139548161054703836) (lf 101166210285606) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 6107389979) (lf 117653515911212) (lf 6107389979) (lf 6107389979)) (node (lf 138551150198964) (lf 113257214591054) (lf 138551150198964) (lf 138551150198964)) (node (lf 1585320401323032608) (lf 7674566188674247294990) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3424565) (lf 114362363281476) (lf 3424565) (lf 3424565))) (node (node (lf 125906229436579) (lf 1144052852273938476) (lf 125906229436579) (lf 125906229436579)) (node (lf 7047094345) (lf 1022435872064864268) (lf 7047094345) (lf 7047094345)) (node (lf 893027) (lf 7674728321559367811092) (lf 893027) (lf 893027)) (lf 3514795))) (node (node (node (lf 1646737) (lf 7516569607) (lf 1646737) (lf 1646737)) (node (lf 11879645328) (lf 9371972909123995729972) (lf 11879645328) (lf 11879645328)) (node (lf 53331750412365) (lf 1022420480646676518) (lf 53331750412365) (lf 53331750412365)) (node (lf 1859795) (lf 855774099891585056) (lf 1859795) (lf 1859795))) (node (node (lf 14161191059) (lf 112159112429644) (lf 14161191059) (lf 14161191059)) (node (lf 855785096552431766) (lf 8486511182484352008250) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 53332287348761) (lf 7674512144379207122956) (lf 53332287348761) (lf 53332287348761)) (node (lf 3162371) (lf 972881984928546864) (lf 3162371) (lf 3162371))) (node (node (lf 14832378005) (lf 1135006070465789996) (lf 14832378005) (lf 14832378005)) (node (lf 175925618933792) (lf 1144031961552732246) (lf 175925618933792) (lf 175925618933792)) (node (lf 1013430876934635680) (lf 999895883829346318) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3375425) (lf 14899970140) (lf 3375425) (lf 3375425))) (node (node (lf 8486322021408760414342) (lf 1135009369000722478) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 6107521091) (lf 936826794463068174) (lf 6107521091) (lf 6107521091)) (node (lf 1958115) (lf 6789122477532624715798) (lf 1958115) (lf 1958115)) (lf 3539307)))) (node (node (node (node (lf 1597573) (lf 3473789) (lf 1597573) (lf 1597573)) (node (lf 15637749925) (lf 138546787336238) (lf 15637749925) (lf 15637749925)) (node (lf 121510062301387) (lf 15234924564) (lf 121510062301387) (lf 121510062301387)) (node (lf 7315497005) (lf 8117414151631694954518) (lf 7315497005) (lf 7315497005))) (node (node (lf 9887797105876965343236) (lf 1144013269854748679) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 33538930286629) (lf 8412679167994082541622) (lf 33538930286629) (lf 33538930286629)) (node (lf 1008921229322190992) (lf 11812167728) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 7986798679) (lf 107762877497376) (lf 7986798679) (lf 7986798679))) (node (node (lf 819738705199775878) (lf 138547525812314) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 105016045559987) (lf 963882477960216652) (lf 105016045559987) (lf 105016045559987)) (node (lf 8389369947) (lf 103363488743436) (lf 8389369947) (lf 8389369947)) (node (lf 3195157) (lf 1044939579503476792) (lf 3195157) (lf 3195157))) (node (node (lf 157232310435854) (lf 1135019264605519916) (lf 157232310435854) (lf 157232310435854)) (node (lf 1026932878448541828) (lf 126451354222682) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9003056068993060733092) (lf 14899331086) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3490127))) (node (node (node (lf 565253) (lf 102263507337260) (lf 565253) (lf 565253)) (node (lf 33538393350181) (lf 837768492777685044) (lf 33538393350181) (lf 33538393350181)) (node (lf 8707854109071898083468) (lf 1022431474957811738) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 17114718439) (lf 127553416003606) (lf 17114718439) (lf 17114718439))) (node (node (lf 1140973581) (lf 927843786745823290) (lf 1140973581) (lf 1140973581)) (node (lf 101716973625493) (lf 1135007169977909302) (lf 101716973625493) (lf 101716973625493)) (node (lf 6241689621) (lf 15235530942) (lf 6241689621) (lf 6241689621)) (node (lf 2072827) (lf 103365099356196) (lf 2072827) (lf 2072827))) (node (node (lf 10805780631) (lf 126452763590758) (lf 10805780631) (lf 10805780631)) (node (lf 8389107771) (lf 9371972922318135263308) (lf 8389107771) (lf 8389107771)) (node (lf 123160269340878) (lf 8117243010447808053262) (lf 123160269340878) (lf 123160269340878)) (node (lf 3375405) (lf 127555966140476) (lf 3375405) (lf 3375405))) (node (node (lf 12013838499) (lf 1026943867054456876) (lf 12013838499) (lf 12013838499)) (node (lf 8486466154191170060422) (lf 9372081021903331885156) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 62129454243941) (lf 6493992585651732906004) (lf 62129454243941) (lf 62129454243941)) (lf 3227993))) (node (node (node (lf 79791760605869320014184452) (lf 139646432804871) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1450033) (lf 963869283820683316) (lf 1450033) (lf 1450033)) (node (lf 122609439695047) (lf 1044959918857977888) (lf 122609439695047) (lf 122609439695047)) (node (lf 974931) (lf 122058542628890) (lf 974931) (lf 974931))) (node (node (lf 14026940557) (lf 1144016568994218042) (lf 14026940557) (lf 14026940557)) (node (lf 105015777091763) (lf 9298086856935755857978) (lf 105015777091763) (lf 105015777091763)) (node (lf 122609976631495) (lf 1044959922884509788) (lf 122609976631495) (lf 122609976631495)) (node (lf 9335178535360133824700) (lf 14899527718) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10805797013) (lf 7516569644) (lf 10805797013) (lf 10805797013)) (node (lf 139650796044470) (lf 1008919573745631310) (lf 139650796044470) (lf 139650796044470)) (node (lf 123710025179345) (lf 6493992582353198022670) (lf 123710025179345) (lf 123710025179345)) (node (lf 3424567) (lf 114362497499206) (lf 3424567) (lf 3424567))) (node (node (lf 8412526037914533249156) (lf 1135006070465789998) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14564270279) (lf 16845471756) (lf 14564270279) (lf 14564270279)) (node (lf 1007727) (lf 118757188632596) (lf 1007727) (lf 1007727)) (lf 3457381))) (node (node (node (lf 7379454317793767374980) (lf 819754097153851444) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1466419) (lf 9372080995515052818484) (lf 1466419) (lf 1466419)) (node (lf 62128917192781) (lf 1022438072832983078) (lf 62128917192781) (lf 62128917192781)) (node (lf 2007157) (lf 7674638256163890004000) (lf 2007157) (lf 2007157))) (node (node (lf 12013756563) (lf 1144026464464650316) (lf 12013756563) (lf 12013756563)) (node (lf 3825655849) (lf 1026922977138868282) (lf 3825655849) (lf 3825655849)) (node (lf 15101272279) (lf 6493974566855176880140) (lf 15101272279) (lf 15101272279)) (node (lf 3547567) (lf 12752126000) (lf 3547567) (lf 3547567))) (node (node (lf 12684796045) (lf 100063074762796) (lf 12684796045) (lf 12684796045)) (node (lf 13356277955) (lf 9371954913417183887446) (lf 13356277955) (lf 13356277955)) (node (lf 1892579) (lf 999902480899211278) (lf 1892579) (lf 1892579)) (lf 3522881)) (node (node (lf 2751782949) (lf 112156226453550) (lf 2751782949) (lf 2751782949)) (node (lf 13758980235) (lf 1044959917650018318) (lf 13758980235) (lf 13758980235)) (node (lf 1859787) (lf 7674566193072293806102) (lf 1859787) (lf 1859787)) (lf 3441009)))) (node (node (node (node (lf 1597575) (lf 3383707) (lf 1597575) (lf 1597575)) (node (lf 1400875) (lf 1135030259721961518) (lf 1400875) (lf 1400875)) (node (lf 130306155323589) (lf 1022408384944848918) (lf 130306155323589) (lf 130306155323589)) (node (lf 138554371768524) (lf 122058542596118) (lf 138554371768524) (lf 138554371768524))) (node (node (lf 13758505101) (lf 1026920777309929477) (lf 13758505101) (lf 13758505101)) (node (lf 64324987297813) (lf 1026920777310224438) (lf 64324987297813) (lf 64324987297813)) (node (lf 712787) (lf 1022438074040942648) (lf 712787) (lf 712787)) (node (lf 16443580601) (lf 8117504229121800667168) (lf 16443580601) (lf 16443580601))) (node (node (lf 963870385950048390) (lf 1026943869403299936) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 103916399648923) (lf 1026932871938129996) (lf 103916399648923) (lf 103916399648923)) (node (lf 68725987057741) (lf 108861046964236) (lf 68725987057741) (lf 68725987057741)) (node (lf 3162391) (lf 120958627840056) (lf 3162391) (lf 3162391))) (node (node (lf 6509830169) (lf 1026933971449659436) (lf 6509830169) (lf 6509830169)) (node (lf 56630687948871) (lf 1144052852273938522) (lf 56630687948871) (lf 56630687948871)) (node (lf 57731273252903) (lf 6789077440436839301140) (lf 57731273252903) (lf 57731273252903)) (lf 3342673))) (node (node (node (lf 1613957) (lf 8926216236) (lf 1613957) (lf 1613957)) (node (lf 90673421238059478307651620) (lf 9297996781644673400884) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 100949364581849158054887438) (lf 15234973722) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 62129856913489) (lf 7674566195271317061658) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 2214731789) (lf 102263641817146) (lf 2214731789) (lf 2214731789)) (node (lf 6936804533563976614036) (lf 7896125300132025040954) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1761367) (lf 1022438074980466758) (lf 1761367) (lf 1761367)) (node (lf 68727329366109) (lf 114360215797796) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12416393365) (lf 139646903238768) (lf 12416393365) (lf 12416393365)) (node (lf 4094074925) (lf 1135019264605814860) (lf 4094074925) (lf 4094074925)) (node (lf 1843297) (lf 855768601125404686) (lf 1843297) (lf 1843297)) (node (lf 3522861) (lf 122060287754328) (lf 3522861) (lf 3522861))) (node (node (lf 1351717) (lf 1035953265466703916) (lf 1351717) (lf 1351717)) (node (lf 4899528773) (lf 1144052852273938544) (lf 4899528773) (lf 4899528773)) (node (lf 13282160193960214593576) (lf 6936768486617095995412) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3440987))) (node (node (node (lf 1384583) (lf 112159112134702) (lf 1384583) (lf 1384583)) (node (lf 3288719377) (lf 1135006070466101300) (lf 3288719377) (lf 3288719377)) (node (lf 131406606491791) (lf 1022413883442593828) (lf 131406606491791) (lf 131406606491791)) (node (lf 679987) (lf 999913476820959258) (lf 679987) (lf 679987))) (node (node (lf 7674638256168252850316) (lf 963882479369502796) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 101717107859607) (lf 9371909862027747311674) (lf 101717107859607) (lf 101717107859607)) (node (lf 999917878962176198) (lf 2056414) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 210015244730486) (lf 8560118009296671146032) (lf 210015244730486) (lf 210015244730486))) (node (node (lf 10403094669) (lf 918833285130780716) (lf 10403094669) (lf 10403094669)) (node (lf 4094107697) (lf 1035941171509903438) (lf 4094107697) (lf 4094107697)) (node (lf 123709890961569) (lf 8117315068041846112270) (lf 123709890961569) (lf 123709890961569)) (node (lf 3277113) (lf 127556637229126) (lf 3277113) (lf 3277113))) (node (node (lf 30239724216359) (lf 918836583665713198) (lf 30239724216359) (lf 30239724216359)) (node (lf 15638012101) (lf 1022401787338113038) (lf 15638012101) (lf 15638012101)) (node (lf 811051) (lf 6493947550754970746902) (lf 811051) (lf 811051)) (lf 3457383))) (node (node (node (lf 2885787659) (lf 918833285130780679) (lf 2885787659) (lf 2885787659)) (node (lf 12282405043) (lf 7896125297933001785398) (lf 12282405043) (lf 12282405043)) (node (lf 101553901283135817486237712) (lf 846773493613166640) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 958565) (lf 999900283083882528) (lf 958565) (lf 958565))) (node (node (lf 3556941843) (lf 113258624057422) (lf 3556941843) (lf 3556941843)) (node (lf 12416639157) (lf 9371981919621785370682) (lf 12416639157) (lf 12416639157)) (node (lf 15101272217) (lf 8117288045344570212364) (lf 15101272217) (lf 15101272217)) (node (lf 3227913) (lf 999913478297354288) (lf 3227913) (lf 3227913))) (node (node (lf 846764701211852940) (lf 1008908577555300396) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 14161633475) (lf 1035945569556414550) (lf 14161633475) (lf 14161633475)) (node (lf 57731139018789) (lf 7674728318260832927758) (lf 57731139018789) (lf 57731139018789)) (lf 3342661)) (node (node (lf 3288670245) (lf 1135019264605519918) (lf 3288670245) (lf 3288670245)) (node (lf 1679437) (lf 1022405086275698708) (lf 1679437) (lf 1679437)) (node (lf 1663147) (lf 87970996813846) (lf 1663147) (lf 1663147)) (lf 3359091)))) (node (node (node (node (lf 1335443) (lf 3506559) (lf 1335443) (lf 1335443)) (node (lf 3020251147) (lf 1135033558256893998) (lf 3020251147) (lf 3020251147)) (node (lf 130306155323533) (lf 1022435872735952918) (lf 130306155323533) (lf 130306155323533)) (node (lf 7584211023) (lf 999907978994302998) (lf 7584211023) (lf 7584211023))) (node (node (lf 5301985295) (lf 100063074762757) (lf 5301985295) (lf 5301985295)) (node (lf 103916265447603) (lf 8412724203990356328502) (lf 103916265447603) (lf 103916265447603)) (node (lf 14430134467) (lf 1022431477239513148) (lf 14430134467) (lf 14430134467)) (node (lf 16376463544) (lf 120957017227296) (lf 16376463544) (lf 16376463544))) (node (node (lf 5972893719) (lf 1135030260326170720) (lf 5972893719) (lf 5972893719)) (node (lf 9224227824150620029098) (lf 1144026463994593356) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16980386013) (lf 127552744914956) (lf 16980386013) (lf 16980386013)) (node (lf 3408159) (lf 8117450201319434911804) (lf 3408159) (lf 3408159))) (node (node (lf 6509830161) (lf 1026938369496236076) (lf 6509830161) (lf 6509830161)) (node (lf 118211393167559) (lf 9298194964217533874272) (lf 118211393167559) (lf 118211393167559)) (node (lf 108203214782563297027211302) (lf 84672327663636) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3473749))) (node (node (node (lf 581639) (lf 123151745122311) (lf 581639) (lf 581639)) (node (lf 26941189349391) (lf 8265060178308352278580) (lf 26941189349391) (lf 26941189349391)) (node (lf 114912858300615) (lf 1022413883174158368) (lf 114912858300615) (lf 114912858300615)) (node (lf 111225344864161882050265136) (lf 91269800181786) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 5436088337) (lf 1026922978682372154) (lf 5436088337) (lf 5436088337)) (node (lf 9002857884217955877012) (lf 8486421110491804434490) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103367511405016791359471638) (lf 1022438075651555408) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 14020088513050138345532) (lf 999895885439959078) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 14564139161) (lf 100059182383148) (lf 14564139161) (lf 14564139161)) (node (lf 12685107381) (lf 963883577471844430) (lf 12685107381) (lf 12685107381)) (node (lf 53332287299617) (lf 84671925010446) (lf 53332287299617) (lf 53332287299617)) (node (lf 3457327) (lf 8117459212916736180292) (lf 3457327) (lf 3457327))) (node (node (lf 88255274378863047984037892) (lf 126451354222636) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5436416069) (lf 1022413881831981068) (lf 5436416069) (lf 5436416069)) (node (lf 15638241481) (lf 999895884231999508) (lf 15638241481) (lf 15638241481)) (lf 3318163))) (node (node (node (lf 1384581) (lf 125353251864622) (lf 1384581) (lf 1384581)) (node (lf 7583703081) (lf 9298167918430513791028) (lf 7583703081) (lf 7583703081)) (node (lf 8781650092566125297806) (lf 1022438072698765348) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2007251) (lf 1044957169676255258) (lf 2007251) (lf 2007251))) (node (node (lf 1812127763) (lf 1008918473160097799) (lf 1812127763) (lf 1812127763)) (node (lf 105015642742935) (lf 102262098313274) (lf 105015642742935) (lf 105015642742935)) (node (lf 999917328870719638) (lf 7674485122781442850828) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 140204511707358) (lf 999902483180912688) (lf 140204511707358) (lf 140204511707358))) (node (node (lf 14832328845) (lf 1008905279020367916) (lf 14832328845) (lf 14832328845)) (node (lf 1441184869865881632) (lf 9372081009808703979598) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 8302034753247350751392) (lf 7231916388498450808846) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3473723) (lf 127557308317776) (lf 3473723) (lf 3473723))) (node (node (lf 88859811120682653817520134) (lf 1008908577555300398) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1663051) (lf 1022413881966198798) (lf 1663051) (lf 1663051)) (node (lf 1941731) (lf 8117261029244364079126) (lf 1941731) (lf 1941731)) (lf 3359083))) (node (node (node (lf 10403045515) (lf 1026919680013271092) (lf 10403045515) (lf 10403045515)) (node (lf 12550856883) (lf 918834387058524214) (lf 12550856883) (lf 12550856883)) (node (lf 114912858316945) (lf 936845486160740400) (lf 114912858316945) (lf 114912858316945)) (node (lf 2007269) (lf 999902482107170848) (lf 2007269) (lf 2007269))) (node (node (lf 12147957909) (lf 1026938371845161046) (lf 12147957909) (lf 12147957909)) (node (lf 12416622745) (lf 7896134317226884448332) (lf 12416622745) (lf 12416622745)) (node (lf 12765696388745191309338) (lf 90169349013516) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 3178765) (lf 14899609648) (lf 3178765) (lf 3178765))) (node (node (lf 990895282450497676) (lf 1135009369000722476) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 6778626117) (lf 1026943867054456922) (lf 6778626117) (lf 6778626117)) (node (lf 130307766132933) (lf 108861181181966) (lf 130307766132933) (lf 130307766132933)) (lf 3342663)) (node (node (lf 7046832169) (lf 1035941170838618158) (lf 7046832169) (lf 7046832169)) (node (lf 51132458688525) (lf 1022418280415428628) (lf 51132458688525) (lf 51132458688525)) (node (lf 8389533805) (lf 91269531746326) (lf 8389533805) (lf 8389533805)) (lf 3252619))))))
set_option maxRecDepth 524288 in
private def p31257 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c9a496c92b125a01ba858c2f7068d42be064806ea15b3dec1b050ab827e01ba854cf810ce6172435c50a78612427c28150a585d20b8407481310221428e06981a500d61242143c287050a411a850c6ab04ea051c7d184fd213f1d8c3b887bca13b1ac431786e09f5f151c7d787b2a13703440d25099820e1edc260909790021e9a84ac7c70f1d424e3b88762a1231fcc3eb508f84a20922846c8150eb21b5635486d50ca20c12845c7c30a8942267d98806a02b1ab480a4fc38d5a051c7be83070bb23f0a843c49b09f54216356814709fd420e06a849300da09b2378c7b303361bc43e08546a103202c3e14787902e1e1a810c56b204141fe1cb859aa07b1f1481e507d867609441b247e187d61092329c7b50fc2194a37cc6f9009d1d563ff8754a0f7126c25e50798de21cba836c61d20d941de3f185daa0eb041c71650738d4e1a2c36b46e98dd22022838c4690c8140ae35583e30c1640aa837d0470bf141b635587c5207a1ecc36986f10c8a201c35c506b902e1eca81ec6ab09fe13f42e8903c8db31aa436c50698c521b62833c6a70c1a0cec12886bf06ca4196404880b0ed11f16353881510321bc437488070f6a4192376c6ed0f89419627f84fd0b92192435c506381d2045a830c61d1f7d09a627184bc84cb09a40328264a0bf026c22f505d8c563efa1f8c3f307e2009282dc6a90d7241663a090578d521a2431186d4a0ab15ac2cf50538ade18c41d485aa8d8719cc36150518412080c2c550118bde01b410482032021413e2b7857303c9412e82585da8ca713ec32985da8fbf1bc43ef85daa09b176c12387e110161cea825c7e509f61eee37687ba937f1aa482586b9100e1bc43d98815137d412e1f286290d52191432486d3091e13ea824c80b0f69411e1f783ed00494116369848f891e1ed2821c603102a1bc43f5904184ba18f281fc7d5103540f632786d2a07715c42b98024a0731a2c3695037901e1e0e3f98782a06b146c30a86cca06718f4818c80910161fb2817cf790fd540b624c850d09f540ae40c86e90f6a205437888070a221ae432484faa053187436950118bc60fac1f89010a04f097432050258ada1a0c308858a8e83401c40a46ef8dde1d02375c6a90dd5408e39e87d590021f527c1cf830bb540861cb859ea03f051c71d501d8fae1fcc3d4501b819a09aa375c2190dd540662ed87b90fe61f8a375c6db103a1bac39f901784a2091a80ac2750609404e2ec8438a0230e242c6500f8266043a806c49709751b4e35486d2a0171ecc40b8780a0131ecc803c817100d40163f9873ea00702ac054801900c60442800c0e102011be63f486f89fff0a0c33680ed05c53ff61b783ac9ff700d410181ad039d0b0616a8300856f0adc33082c09ff3011410281e281cb039c072866c9fef09e418f4ff584ee0b8a7f9c3cd088a12327f8c66b09ad3fbe261866c9fdb03c42514feb806604dc0374fdf8b460f447ef4fe9835a07327f3c68105753f9630985c286e7113c1b94fe387d617e27efc0451fbd3f86022820700dd3f7e0f38023075d3f76267866c9fb7011c1e8806e9fb33a8c31c8e989faf1acc1a74fd58ade3f4e358866c9fa31a0415f4fcf829e054c15f4fcd85560c02392c8050e493f261018fc89f9704ec0d24fc9808a06b40f3477990061de27e3c6a70eb21d8437886ed100e1eec27e84ff0c9217243604fc5813e06327e1c6570a013f0635786110d061b227dfc6a90d1a1b6a7dec3db00dd3eee7dd86c1100e1bc43ac87f7060a175c32c4fbb8b8e172c32c83051f731fec400875c9f6f018c27c4fb5892e138c25d4fb3902e1d627d8cfa10a813ebe40b87c0891f1ba440c44898912019c2474fad88ce151a7c9c5690cf218247c94fab85da0d8a7d4c279057d3e7e3d9849906fe1bc43cc84b29f13138c2a04f758ada16224dfc6a90c520f94369864f09f51d6e3ad87bb0dda3e223adcbb30eb62e3c4df8bb10cfa1abc3548f9f1eea1b3a7cfc4991f3d3dd65d9875b171e26fc5d886af0d52179430a8b3107c6142427f8141028e2bcc7ba83249f4f20841b2876f8dde1dba7c4c81f1f113e961ea869c9f47051c1864fa19ef21f027cfc5050a422e3c59883e309f53e7633e86cb8d5e1b2a7cbc38500493e2e33a860d1f2d26fe3548a1d137e18ac36c88150de2201c7c54f97867a1aea7c5cf770a162e3a3adcbb30d521d6c5798f970de2201c1a18bb10a2a0ca47c586be9f2f20547c4cbb30d523e2436c475b86521aa47cb8bb10eb6201c3788759102a1b5c36c86510ba60c123adc3290d523e7440c86e90eb63e7c3258305043a26fa7cfc5150d793e7635486d70db219142e286ba9f1f0c1c3258f8e9f3720647ccc80b0eb53e5e3548f970eb61d8437486ed10321eec35486d70db2193c2e88f990a062e3a7ccc147171d3e5e1948345137e29a410e8f9584e60c127c9c1bb0af93e4623385409f1f0c242e586ba9f1b1aa43d987b50de21ba440388190d7217143694f8b8c1a26fa7c4c62b14393e1e354862b04321b547c2c5db10323e0e40587e09f031aac24c850f09f53dfe1b783cb0cfe0e327bec6ab028e0c227bdc7671ef3205c40a4f778c1a0cec35f4f758d562ecc28483e31eea206437487b5093213ea7bac27f155a3dce34686d69ee31bb440f4f6f8a2612ca1b9c37307653db6031806904d9) (ReplayFast.packedGroup 6 0x178c2ee868f0c4e15ac2cf8393072e2a2422e809b049a08644b741d984862ab434789d30c4e1a9c5589129103a1fcc3eb856b0b361e3c0ec87b30bc6177483f8a89207e1f8c40a8817100e1f242fd823d0bb60fec0328f3d01863f942e18a7f0b02145c4b786bf0ca708cc1178cfe87f71a9c450806f014a170403d8aa70ce215e435c837b0a0a0fec2138a7e81072ab4548868f155e045404186e7156218d482b881b10021e9c3d485ad0d4a138480686e7048604545568a910dce18d43d485970ca601947654653822a2ab454886e70c6a1ea40ff84311146227c71c83531c323cd408281870ca63a2429b81a49c730d4c79d84571ae91ea612189d3156215ac82b881d0fe61f5c347878f03b2189c2cd87b303aa10c471c478d95221a94270849709761ea43f9878d087a3cc61f28a989d9707a476546e795222ab431983b115120e5c7aa86dd1e61020e5568aaf01061b9c12181151522274c558856b0d1e415c40e87f30fae1e3c0ec86270b361ecc83f81d51c73228411e8809154e17040378f3d06a638e40628fc983363a2279ec0ad1146227c1a98e191e6a041423c4809a0ae20743f987e3102a205c3e4856b0d4e1814338857920b6176c1bd850507f60f7c2128a7e8f670d4c79e46e795222ab408a86b10dbe0e2c40485290f662a8454c8e0b0a163bf43738187031239cc0aa8e488dcf35a437380c5184f066c739480993a62a4455683b11512027c1cb8d7f1976452405547b393a609444b746e78a16126c34789d30c4e15ac35388a100de309c2e08aa70c0a19c435c880f100e20243f9881710161f5c3d987c30b3613f425c81830a890e2e5488aad06e60ec454483971ead020e55788a10106454c7618c91191a07a47e481eb0362019475680230bf21b9c80883eb154e0e2c2bb8ef2a2a716b48ab806503d23b1c1ae8e6b22a63b2a8abc5ad155a2a4434789d30c4e15ac3538d6106e62ac4894881d0fe61f5c2cf83931d9607ac00d80a508ba0fac54c902b14fd3b2e1a98eca9ac3274c5488aad07622a24054809f072e35fa373c9d315222ab41d88a890152027c1cb8d60800f1b9c0034653818211e21b9c6a50d621b7c29484f8810716b45568aaf0b2e4554041824386a63bba041c6a5155a2a4434789d30c4e1ac432986df0d3e085c121865d0bf213e41b985291ac2020c05551558b5a1a942708aad0b2e2a4434789d30c4e1a9c11e8653156244a440d88010f4e4032329c6a509c21a9c54886b10dbe1a7c33f8aa709f21814294849715122a6425d83e50a1e194c3d251538d4a1ac436f91518aa213e2613cd33184a309c8a5514fa1c6093223cc3b908f145360c28d68a29702948a4c081010617e28a3c04f01f61c3c37a51459b2206147314951a28a096412e8950a28b288412889c2a2870ebc2b883750cd9450633680f3227144fe2f88225044619b489ec49f0942009289dce811e4a14fc79351398be217bc044903aa26f3a04784835d1dc13dc60c0817b00fa02623c7c6230b391b6e354862908721b6c7b8878ea26b197434e51338cfe15b42c5869f041a4452898c31d0bf144be30481bb046d44b635586a9172d447688e912b808e1372894c6270d121b6a893c3e108ce10e2892cf1906ba3a82767cecf0482363a71ccd7504823b2a17dc2fb1c71162633f8fa50b11448e0859112a243136488fc65f0d41432600e83f32191447626e84d906ea0eb288dc567219b13d48665119826604c435051178cc2445634e869f027e0c02889c4f309b938e617c806e9c6b015c00a81ce9bd7010c02282e89a8b35146f581891c6937ce71c8df303123522887c56b0c4e1a44887511184424432840d0811011443e0ed859ca21b18ac803c6a7200d41e628c88aa8eb341e43ac510b8cbe131c35051098ad21f243a2857b053216b4175869ea20f19c430286bb8d4e1aea39ac7f30e6944167578dc505263c22881c19b18a144061f28f80a1ff15440d250fd867e43ee019803521f31a047d450f78442405235ec6a70d793e561108f94a11b126c27e50078d76401c84650f58fe61e32879c19b06c543c6409876f06c1416635390590d7543a60dd90e8a1df0a2433650dd8d024372876c279065209bc46490eb8d5a088418247cf84f20cfc15f47498f9e1fcc3a450e98cf215a4304825104320cdc2bd82370f9a200439950e784e20bb416450e584a22122871d0050ebd43861e290ca9f733ee432c50df8a4a159286ec033006a09dc86e4739902e1ce286ec2f7057931c60f78c70a197432c02750db809e432c04950d99f661d9a86bd00b0815435613f82e0a1a7066c75050b38fe61f3a5e7cc9118ca08c45e746f78ffe1bdc027447988f242cc02750d18f9a200440650cf826201ba38bc8030e2d433627b806ea17f04ec85f47f990161fe432c470f900a1c3a865c7010de9314e64d8c9106ba314a5c2c51916292c9e5c285070a1a2c9a5c2cb850a262c72864c3af08c5194e40586528e9f20043a750c78cf21fee40087fb0cb11ebe3ff87ae8e17200c385503f8d12188c22e83930db640fc2cd50c5843a0cb480a501d8d1e12ec80e859aa1871e44380c8050e01430609e90bf81a201ba85ec335066620a2418c33b065e20c285dc3d90d3942e6069806ea16f30e40c18c26a16742cc37b50b58f5e42ce3ff87929faf1ac47eb47278ffe)) (q (ReplayFast.packedGroup 6 0x2a844e986730a2a166455386050d72201c83590690dbe18cc544809f1b1e3fb455085150ce62a9c30286b9100e41ac8348f191ece3bfc1ab912502da3cb2834c52b1512412c54c45998a2a19cc35389d3155a2294450856d0cfe1a7c35085c100de07a483480c70b3241fe36f8d8f0c66027c54445998d6215ac29584c91fde2a2454c826f013e12648258d7f1ab61edc2cc87faa0d341a483bceff1d9e0314892506989c214542958a891532412c83587c120c7066c2a250518cfa1a7a827c2130b85412e24c903f87ca13ea81ac7b921ea449c2908a7ea05b12cc3ce87b6a03b149c27786df1012448431983ad20230084087500f81d2043a7f4c5251512440454c480989ba135c250810e8487020c4e98ab1155a200c40f86ed1032412440e90b3202220241218aaf0ce6403c45288a1042601bc2e180d10cfe1a842778fe8a02317ec8088aaf0cfa184430a8aa714fe19dc1bf869f0b5a15e2808c5fb0ce6416c2878a988487274c5588aad1006207c37688192092202455786730486403e352869f09de19fc5508aa70a2a181482d48098cfa1b1c35085051f1e13844048aa084872ab44e98ab11006207484886890c4e16b42ce881f0dda090c33f86a109c213bc5508515101315140c98fc8848716b44e98ab1155a189c5538809047a090a806c67f0b85400e33b900186fe15e27fec22106193fde31986de810709940414fed818e02a27f4caa11f930d4c7e44fe58dd2412454c8fbb8a1e35827bbc2190fb9116e2f5845a810722940418be51eed3e1e1b783ae97cb19f4350869f0b5a2a4455689d30c4e15ac7c385dd0bf6184430a86df0b8629fc4b7806504323eec1d88a8901520e5c04f880b07c22f947c187d29f7714a454c8aa10d56126c1f1850920953e1e2708a910c4e1b1c24b8e35072e2a2431986df0a9213e27bbcfbb13a62ac45488aad1006206482488a501061a3c2b5867d1f46178c2fd861514fe25bc7c383e115123ddc7efc5ad0d3d3f361a18a749eef0864401881d200a189c2b58f770136423a7ddc9d315622ab440188192092229404185dd0cfa3e8e3638f8f0a623e561a98f3a9f1f146c53f8f8b95321f9e1f187e69eff19e48844f778d5240fa23cc03f08f13dce01490da9e7b1ab48534ecb8d4e3eea75ac041229538e600890c89c6b15ac80e4deb9bd642926b0c6a72151205e3538f8e8b1315b42c4480b8d1e41fa375c62b0dd520163568fa290071aa489448018d5a3e523ffc211217d1ff6354908c8fef1aac84347f38d4e3dda160c13105811fc602190028fd31aa47b947e78d5640b23f2c4c31fd91f2e1068fcc86131ab418445798ad215e207dc02b01f5166e2b5859a838300b40e041bf805a06fa0dec02d03790e060178380812300a4048408d80520232047c029011d024e0148092821300ec08440a1807202820efc03d03bd077601e81dc838700b40e1439b807e0e6a1ccc03f07311b5e35486d68b3b15ac2ce473190161cc23cdc80b0f351f1e40587ca8f47205c3f24795902e1e8a394c7e90e511c163f487048eeb1fa43ca47718ffe1dd238cc7ff0e311c463ff87108ea71dc43a9474b8ee21d2a39bc7710e6d1c8e3b887228f571f1c3d547a18f8e1e823c2c7c70f091c863e387208fbb1fcc83b47cd8fe61fc23a3c8010e8d1e76400879c8eef20043e647658eca1dda3cbc7650f2d1dfe3b2877e8f7f1efc3ee47438f7e1d0a396c7bf0e591cae3df872a8ee720143b940079006001a32cc7fd0cb11f963fb86588bb71f9c2ed46fd8fca176a027c6fd009d1bee37d804e8deb1bd402746f38de6013a3b1c7630ee2208436947b5828e0c1c32b86a90612176432885d30da6206440587b50a05345e3549068860b1ab4182430d8d5a0c32183c6ad060d0c2e356830a8d731a9c35c46c18d4e1b0227fc6ab09fd140e355850289f71aac27d44fd8d5613f2280c6ab0a0115ee2b4857a8afb15a42be4cff8086403a40ac56d20a11f8e01990008faf011c7fe47b38086418a3d4c6af20691e9e3598ff68f1f080c7f4473f84123f7a0f1c04503c5079602281e483cf01140f341eb808a07aa1d7c047075d0ece02383b2875b011c1d643ab808e0eaa1d8c04707611b8e35886e28dc31ac437046df8d621b7a372c6b10dc907a602281e8839b00d40e643278d660c9a0dac57303690de62b883788157010405545ab8ade16aa088c0430221044e0218112822f010c08b411580860452054c0410151029602080a4814f0104053409980620262080c0330201043e021810e8b1715b42c5458f8ada163a2d4c56f0b51169e2b785a68b4b15bc2d241cb806a072a0e9c03503a5073e01a81ce83a300d40e84389806e0e221c7c037071d0e3601b838c872300dc1c8431f8d660c7a190c6b306410c8e3598322864b1acc19246e78d4e3e2a2c6c56d0b1916462b685908d9f1abc36746cd8d5e1b32364c6af0d911b1e35786c68d7f1a9c896438b806a38d21b9c045209d076601b8f7e81072abc55689d3010617740ec838b0b5a2a44347862706e62a2404f83970f190e2e0ec85e10bba274c5488aad07161b7c2cf83b11512358404f839700ca3bd46bf85c30186160468b896f04623ad22cfc52915422a64285896f07f7066c83341d98bba2ab454886a713a60454558912903b20fec8aa824287f720743f987d70e7e) (ReplayFast.packedGroup 6 0x2a42041c599010613d4272806d00d620241e886a50d3a1d9634083008b332a642cc8aa109ca020c5568ff70eca2ac4548907720ad1d9603584f1073f0e7c404459995322a242cc8aa08b3f1d94027459989ca2ab42cc8ab120ae141c40c904920951396556859f155e1394548889f229614a45588a9920ae206482490bea2972ab444f84e522ce2a427e4c6110d061b1a44fc4e50b3e2abc041867d15422a4454c9161045113962cf8aaf155a227c292852715122ac454c905709ca206244fc59f155e2ab4550889f0a562ac454c90571032412433e850709321f9c27e8a7f028e18547e4489f8b3e2abc04184f10cfa1a742df8aa70cee16b45508a990a66141c83487b92166227c7f4c5fb0c2a15e41bf8a7e913f2a64114867d154201b403580670d920694881914a8b3f3fa4548859f155a457444f8ab0a2cf457429a4fe98b3e2ab42938ab120ae20648248fe8a2cb3ad422e459fa2ca2ab455091671522138c2cf8ab120ae207c3769120a2cb2ab4550916715221a3c0418a89072e459427185150ce6125c25d86b90dd21e928b3c083155a19cc8b285150d72201c8358f7920d2415c55851658bf6181455385898b7e16221c3c613070e3dd28b1c7f9103144263089108a2c3126c036806b09c6141c7f2832906020d0453a896f028e087427e909f1ef93f967e086c9154e185433b8a7f1f1f0dfc8164d7d80fe0292114c67d20a20f74350408384522ab40418a911afa2ac482b881920923e3c557867d214e2a627c7caad113f3f9482b40838452227c0418aad09de16645589057103241247f28aaf0cfa3e3c8aa869c9f772064749c6e920923eea72ac0e91c3f04c40874d7d9522227c5568ff715120ec44e98397013e35f43f880a9018a454c70f8e930306395283bc819209241dc83f8aaf14fe457e33e8f1884532a8444f80830b3208a45584fcd94fe2a84544848908ce3d722cccff71512274c2cc809f00c602a46c7489f913e2ab47e68a9122ba2ac482b8a99103241245588a9121923f967f28818a2bb14a454c81ab15113f3655685250a4e3f345445155842a170a44fc083113e2ac4550822995322ab482b88210ede206431186a905d615ac0cd836706c60ca483b8aaf0cfa1b242fd861514fe25bc1f182291f05227e54c889f15222a840419155027604fc0cd915b89c63a728aacaa1113e2a448ac8aaf09f245528acc19b2117142c271901d9ac2422a44fcaa10a562a2454c889f155e066c33e850720d241ac3e0854708ce3c6453f48a3867e0c9244fca990a1641a43dd881120391f4e285864f0c8a13ec3dd88110d7218344b741ab8c4a15ac347839703ba202c2d6849b03562abc33e869d09c212ec3d284e5a0921ea20d5c89f114606aa0eec3e509361f4c3ec9049212a1eac281843d031213020d5c3970c4a0f9424d86ab0d1e15ac3398f810f721edc87a9091212e1fec21e84351016415425d809f013a0f1c0fa81ab09ca1bec39681dca2af12ec84b87b6a2ab19f4041869d042a170c7e083450601454e03f80aaa2970ca433e86af15120f941808341053e29d4336896f028e087424a8f3ca24b449477f50018c0e400286dd149205b143481687e6a01b206482487e69f9b2ac454c9057103241247e64f51a0121b02041cf51010613dc034900c9ea3020c55090db15223d442718f65027a434a7a8d0db0a623d4404180690c661b842cf8aaf20a244b47e085c29ac341243748d609ea3436c5488aa101062ab454483b1072e066c2718e95027a3d427b7c37f09c6125c33b8f6ea2930dec1bf8aa70c223dd2896c3430695436e86d8082a253042438b86f2a243145483151098d063dd286dc06909e64036352900d0d413f368808fcc9f1f1a0c3088f8f0d8d432655790bf8cfa429e853814714ea0d0c854c51f0d95429e24d85030ffa0f8c2828a7f214b18543634fcd955e1ea61f284990fce140c53f81471f9a1ea2846c07f014d421e10e8f3ca0ff14241f187f6a0ef206437490490a1635823c6c5090f1940763f9896e9f9329d41a186c89f4712cc3d087d09f2b145c7c5c60b0d713e2680486b897cb03240544803a1ea1ee236dc6150d9110ee29086150d99020e041846513a62ab45f2843b1562200c36d8a8908fa29fc40c90491f152f96041901d17ca3fdc7ca4be581064074550846513a62ab47c48aaf0cfa41dc5f28ab1100620648248fa30c2a124c0698fc8a0ef14ac3508ab11532138440185071f6140d637685409f13020c80e8aa108ca274c55690351522167c5588803103e1bb428a8f888b3f167c4e950358a562ac454c86730a2a1a247c6905b0b923e0280ecaa113a6124454480d30192027c0cd8d4c9e63122478cc6150a421b1a767c67f0b821a7a452c49b0a221e361f184fa8db71a2404f8f310db510ee04189d3155a407421d8a890b3718cc29486de88772a4434784650c4e027c1cb843b0f161f542cd85ad0f1916664e986df0c662a2404f8d8f015202ac062801900fe3a8408782439cc2060c71640838106090c55689d30c4e40745508599155e414445285c3209e01941048f190dbe3bfc31980a91d9d3c664e9852b1e322a240548a99013e141c6c548a58cfa414455689d30c4e229445086110b821b1c03781e9206a031c78c907ea06b41dc78cc5050a5641a4544809f206916660418243203a))) (q (q (ReplayFast.packedGroup 6 0x478e1f2862d0879439e0cd906b0f82151427087bd0ede419c32f90e705d61a82873c66b06c60ca41928223044a2114423913c864717742f685eb0dba10a40ba832283af075c041491da3c628520ebc5050a46075c29784990c6613f43db87bd0f761d3c84b87231022247408386930982062c83d83930336138450a91e321ce0b3452e82eb0d021a828f1c1d503b616ac5ce491d8fe626820ebc3f70a5647943dc900521ea478c0cd8199032a247448c8b4f142a0f9404f862d233610f41dc847b0f261bdc12a81d70495478e8f191e5893213f28f1c7bb10221fcc4cc84ff129d47865a784ff1429477e18b866ca3bb066c27f45db8dde176a8bfc3a922fd476e13a9196a3b344fc19251d787d646063189180a3ab1a1c7ba51758cfe45d28e9c499020e1a4c271907b0f4a41243fc91d18baa13ea8dbc6750c1a46da8e7c1db1bf91e6e3cd87a4a39b17b41938161063d472e03d8024a393183435c51c78a3a2b028e2c49b0a0a13ec1f1851d166d470e8b18a40a30b46d43fd8b8f0ad22e2433f9184a383182c7a851bf820e0e5c26051bd8d221a4c5bb51bb825a043a8b1c4990d1a09c433d91bb09f617442ea91631f7d46ee34687b70f761fec40f85cd1f7d46e6306898ca36f0cf436051b58ad61a443fd51b384f20c828d8c7c50dad3dde3168f76a35f16b42d351ad87ca0f8c58051ab884217e28d4c147061a176484251a78cea1af28d2c21d066a40528d1c09f0c5a0922893c09f0c5a449a8d0c1070d2609a624b8268a33f041c34984e320f54676083869320f5466e1f2809f0c5a10e28ccc52b15a9465e7e38306a32b04cc08a44ff87ca027c27f818d0e461ef28c9c0cb08511d2e3a58658a3230fac297518f840e07a28c6c5d90a05462e1288360a313018c249518784f20aea8b8c12f021d452e3058f890fcd4526309838ca2430cb410e8308a10f1b5c7d085449f9b09e43364f8d8ce6138c557c6bd153342042a24a9190321ba435c4a898c0a19c435c44e5833613f43de87bb20d61c8c40f87c1031a415c36c854701361d6c30c84650752117225dc0810155020e54c84e50976020c53a917115611ea624c8f8c89772a6425d8aaf0106139453a8ab10f522a2428790868f5329d48a58ab089773f3404184e515321ea4318851b14fe12643f387b90f6e42cc84b91210d3a45242d284e109de0e4c8168a910c8a12ea3d4ca7515622a24314851b14fe1ea424c87b90f7642cc40f91210d3a4524270902d0c8a1b4a8c0c3a908b13f367e684e5010629d48c051798c62197c1d485a50d2a135a7e6ca99154213942838f6701063f343188a751562421c557852114fe1f9c3dc90b32242414434e85a5027e0f3c1d484f8a24316e48bc8607154d421e24c8f8d210e1a2c5538a910b720ea48b44fcd954229d45588a891f9a0f9424c850709f641ac3e08f19155e421c8908aa709c246162dc869ca3070dfc205516186e20e2253ac62f0dbd13962728a7522c214a48c0cab1153245c633e867f155e2a9c2879086a2c329d48b88aa109ca458453a517f8b5a16928b0c67f154e14548b08ab1210e2a628b0c52b22c22a42853c60d06761aea53aca7509ca14a45588a990a4a2a4424d868b1f1a2abc85387bb103e1b5a8bdc67b0ff53e36339850f1ac23e3427d881922f545f67bc84fb22f717443694a75810613943188aa1153229d429883a90b4a16b455885070b722a9c33b9087155e3c6453f87e706fe181c3dc90b30af1421e33b84991ac2181440c86b9100e41ac27d8fe58ba21b6253ac52b1522138c53a917b155d29d624c8fe506523c641a18a7f14ea25bc1f18147210d45ee2959159152145e62d685b920062a9a8bbc5ad0d3945d62dc9168a2e71eec27e51718cfa2aba8b4c5a50b52177440a916903c545be3a086baa2db201c7bc86d8a2d706bc0e55169835a162a8b0c66f0cfa19fc5579161154d40d61b783aa8a2f145c7ca8467206a20428b3c1830979458630284e30a2a1ae440886ed20c51e7e23383e10c0e138c33b84970a260dfc259840b0f061e7a86dc5bb0b321a72272ca891532139433783e50cfa19fc5579169154d146e28d90a48b3318bc1e783dd0b49139604191610a6a2a64548849b0b322a2486d9167154e0f9433b84e5155e45a63028f810a1e3e2286dc4f50b761a72272c6770f521ee485990db0d3a16b427286c70a36400453f50db8cee13842a486c70c2a139453f85ad21b5459e31785b90d3e16942d3820707560dd41b78fd50b1e0a8488b51618b322a242938ab10c522a648a58aaf0f5245763dd881f0db1452e31486d91032412488050c98306386285fc51f0d8d166654485330b3214ba83bc56f09923fbc2d290698b5606cc3e9c20903c516660418aa115320f942cc87d3155e19f434e86a10b5a16e41758aa70336141c83487b90f7a42cc3b784e5113f0d8c19486c88fa7020c285889f099e1f4c337867f154e41a43028f889fd3204435c47d38a161ac4355856f0d3a19b42dc87d304de2a9c2b486050ce21ae440684990ff52ab609b8300913f020c31785a50b722a9c30286710d72201c83590688b33020c31786b10ade13242d285ab0d2a16f47f781b303c5139633b8fe8835712ac6e940838b3206ac5448a9909ca2ab40418a911fee2ac482b88191f76412486441ab9532166455680830356) (ReplayFast.packedGroup 6 0x401439190930eaa484c5db4755828e14a45ad8a2104423f147be835b234513960eb81450a0a47140eb84e5176e1eec40f922e89cb075c0a285050a4e14a45bc8b5b09360f9427d87b90f6e1ef4802874f212e1c8c8f881070d2613041c98397176218bc2d581d514420b3404f862d031e0d741254453828e465a0ebc14503ae471c3dd88110f7a424c282851d08a6182c8f34453958248a44fa41d7828a14140eb851d23da48b43dd91b9137e1f9c58087a90a4a1a2c58741d78da247340eb432381d204420a2c505064605142298af9028e421427e85d90ba20f94327865709360c345ad8b79212614ac41086d3176d114e0a28ba303360c8c2298bb709ca141424c84fb0ba21b644e1895104ca2084739876f02da059c1b29233066e29aa272c14508a614cc2988083176e2e8c359893512661aac282852307d612648b184e514d6050413c833f1b49114e0a28ba30336114c13f834912a20994736816d2411114e0a28ba303360c8c282808320962d6c2958b7909c6041c349907b0a8a1e543e04145864614140a28d61028a0c8c28291e5028e2ba40cd91f7211646620a2c32324721d542998531247605140a0850508a6066c5d289b10fe6201c7bc86d70db233c632785d109f5114e13f8cf108a6148a678ce8902da0c82229c3eb07ee09fc218850504ca114c733827f04ca0fdc8738cf09ccf285483389b099e30fdc3598c511ce6399c18881750bf233e420d842101723a64747808f077e33c2733ce671d01439e13f850502da05ac7338ee11a1e02e404787090f2e19cc35e88110dda15142a383c508ed399e3598339067621144b288471b4b1a048ec4453886217b42298449064a05b40ba8e731d2a3a6467c80b90772023c678d0c308ed1d5691c8323069248f413f8141064e088c900880f200a0c840ba817302da439c1328217065205143aa819b030a28544d88f8104a21744124475599e239b46d280b904fe0b0c291920107ee204c047876f0e060d8c3aa82eb024607f417982e10526399c10181caa47b0c8c91dc50523c948e604181d7246f1a343d4523585da09c416552318432468a1afc14706bd0c8e28287bb24620c8a919c2f72415480613f85050fe619cc35e86b906520ce48f7832112ca19fc0ad9200a463207c916922f8db218ac510522d903e2044915c6d90dae171432286b8a32f0cbc8cb51ff959a119c56051db86921b8227fc5ed064d0c8e83587c10f7620442828323176e2e94339819b0d721af42a28605065e0ce42708bad15f629b433f91ff03ad0c8e3dd88110a0a0c8c27f922b028e2be48ed8ae8a45713fc282922a902f0cbc40b522b8f7a424c9158af92242270a915c7bb10221ef484991db15d22854914c32f23bb08847be51db8ce6066c35e908b065e2b5227fc7bb102213fc0a38af90ce6429c4be507786961b8227fc52b0f7620443de87230a0a13fc5d18b5b1442066c7e244ff893219cc27f8ae9169e285419783e504423cf227fc19b0d7a0cbc56684ff13c90d7e19791da86471edc84b8323239a020c0eb8ba3233e2de2191c5230f7a1c8c3dc90f50d5614ac8e6808303ae47745d18b5b144205040cd849907ca466c316809f08ca10f40c7839302061ef43b783230d0229ac4a889c305da0cdc1af4323926a24cc8e686b10f7a1dbc3db83230d42136c175866b23b22544194835e864724d449986b106463fbc8ec895104ca05b461f432389c21ac43ce850504de09e4535867b096646d41bd8bb1064641da8eec50503ae2e8c5ad91dd1441489e13f866ca44b13848bb52238d0247fa909c7bd0f76424c40f9212a3eb12643f391f509f9486633d9218a44312645208f8f14c9485e59c8bad0c0e19f490b51c38d56470a90fc6ab09fa13ec0a085d507c60c94596826f0cee1fe290ec7e70a422ce290dc631075216922bdc1bb0cf215ea90cc67714c9485e59c8bad093219dc7c7837f09c245dc2bc51c78932141427e84fb028e0f8c8e34d61a42e40f40a38d611032484290bcafb242b051c8f251c5a38a2de4292904b16b5484e36c86d70ba61944186521195f648344f2520f86662002906c62b0db1482e13b8fe6a413055419052078ce61af2902c6850d91480e33e86a0a4030bdc15d51ff85ee1a828fec27705ee0ae28fdc0b7012547e60a3830aa3ef47940a3904b159947d60a38ac0a3e706ec14c51f1810647361a4827f239a1b828f7c6050c1a26e249cca41224e29220ebc50503ae24e428e91ed967219cc8a551eb86fe15f28f4c35321cd24e60eb8083174a066c2988939126e1acc2828d610ed23eac536833f04f21a0489f8353063d075e28281d70a52147424c91ad09f61eec40891b923cf19cc35c51b98c1646e28d9c33f0f4d439e19f91b2923b09e489f87a683af020c48e81d6a02f1ba43604fab86723eaa48ec50521ce14bc24c863323ce26c45b5860d067619cc08386930d82203c4068807200a425c83584c109f60e4c2ec85d1123a405c50a51e78336479c3f9833b20ce204440986ed0ede15141b184e105d60bb435086811399479e84589a0a1cf14ac8738b4f0ce6412c3dd8811239226c2873c52b21ce280482587bb10221fcc4a750e7833614ac83390e720962662873c19b20ce05043dc87bd20d643d439187c10a8a138487391e7031e027c4cc51e78206062426d83931332)) (q (ReplayFast.packedGroup 6 0x40bc3695283827213e248ec6b312394a0628a91e68eb71d6c5ce527fa4f204cc0888cff098e0b6c93b527da4fa141c28a89aaa4fb268c28789b2a4f7122424980c908c549e607580ed24ef1a543365275852606f2939c11324e303b4075866ca4df17742f58428a4db16ac2e1442f885e178c213526b850a088c1925269817e1e4c23a8431242d3f8e1c683890c263f8a933c5e50bee10aa932c3db09251d0e15781008e3b1a1c2c844618efe1c7222dc45b08c1098637d874304c1498e0cd8e9ca4c3066c74c525f883a124a92ec0cf0921496e036806909f1496609e81a4a4af09ac10882130d49495679283571e29434e29b90d2a49717742f5842aa1a701ac0d250a3a1a6492c12e82591fee064c8518944a4a73ecc3b38362a4a318e47b5524f80da0194248524d8b5e0e02925c2651dfd47ce2ff91f2a4930ef437b50a38a6e11b475090a31eb9491e2ff867506721aea922c27705c1490e1b4863d24831f343b5523f8d0a1b3a91ec411083e17e291dc1f9005a00ec08e86f8a4730e441c484f9002e170486651d38186474a38cc719021103be077866ca45f19fc2c55229896e13e2910c2d10cd91cae16e866c8e0f1cac383521f8b0a0e3290ec44309aa0eaa000c001011d1c563958714a4330dbc7c385b90719028603980a0a42f01ec06180a68dab3de47d986d4a4231da43b38f991ef21b52904c66905c9480635686550fba1d7c40e86d48cab193432a91f78da647d67cd8304a3e740cc35c507b87e241ea8f8c20d039947b613882ed053146c628591b0a3d719cc28a86bca3c303447e54a378b0a0e424b3ca37065a259a4bfc337065625fa8e9c07b01312e0628a850f1701471e251866c9eef3ddc1b051c58ca20c128e1c02b005e00b46d84cc985a60d4a636ccb518da165c66451b985aa04522dbc6fb0f7e16da8dac60d233319cc35d5197844209228c2c07b01493e1e1e58f86a307069c0de517f818e098a8b1c33b065e0ce44aa50e7a41a28527d0cfa10a8d3696359922696a7031405447a58c621e6e0f085aa828b05143cd850516a62e4c28f852106863f045c187a516362e240cd881d103e19dc303837f21661bb42bc8da50a892d4e0a2879b0a0a1e9440c86e916a541ee31885f89a8706246a14e678e8e0a6a6d3c685068209e436485e506491e6e0a28da70a422c6c28f8b83068614148e68fc1010628345c486070cee0dfc7338b470a562d8c2718497020e1a4c25e879b0965399e23383e1224e399c2054f778e621da26d3cda7028a149c5b191cd01061a4c2948b470a3a2c6c1f08b930c16125c33986a70a92141450686b9101e20348c286551eee26a2801c2712369399e3c387809b4f05145c98b83033614144d49067141933ae175836296a71fcc4d448e983f61be23d2cb950db218ac506475584fe0d2427f91da831b09fc1a48320828b14140a2818d0a4247d40c687bb103e1d540a39211028a147c0c68755028e2ba40cd906b0f821ee43c190b30a422b041f1851f15d214143d28fc102da05cc4be860f11d214ac56a893989c61512474cac115d212248ff8543081612ac6d347558f76207c3de9093031a1d549089121242627123aac1450a42147c0c685050eaa23a249ac60723d51d5683587c10f7a424c0a285210a3e06342828161068a05b40ba8755224224644b2475595d22b0451a819b093219ec67587550a562b54271902d0806150a474c7bd21261ee43c190b31f821e9489088e90f292466139832b060d23a64d8898d137212641f186771f1e23a4271852b134123a62fd89b1131a26644dc846723051e965608aef0932399a3aacae9091247fc71b418d828a147c0c6447987c610320c6c18d028a1abc28285310a6614841a18755243a47940a0867d08f2020c13f83250be219b424a84fb07c623a447391d888f347940a087e711d2239c23c91c28eab1eec40f87b921660d0c2908fc1242e1b6482b85c50c3218ac49a917f143911e613c91d8831b051428f818c83af041c3499234831b47340a285050106063429083430d563f040eb852b093213ec1f18b25161e2cb4083869309c619dc83d91d30f4a09c490f92210bca48120ebd1ad093213ea0c6c145031a050429083430f6e425c3a787b92166020c7e081d70a56126480181070d2612f4270867d0d421b2417585e5059609bc19241d786863f043db87470f72020c35591ad0f2a17942fd832504de09e43aa81d7169e2e6423c89b083af43d449c82ed12322d4c4cc921903ad246687a9127165a263423cc5691eed063604181450a0a14841a1818d086214ac24c87bd0e461edc84b87b90f0642cc7e09003020e1a4c260818b033606640ca8919164a2e641f186070cee0dfc20585790afa07ec23c500389322c3c5b98e678c0e19dc1bf8f8f0af236962708d618b5a26fe33e869c831b051429080830a0a0632272d13f063d06368d683430f721aac7e0818d03362d3c50a8b25173215a43038f771361063629783430f7a1c8c3dc90b3031a47842728fc10d5e19f436485dd0bbe17ec370831b1fde1a742d68935013e2c048018b52926b286480189f489cb0d0c7e084e50f2b19f436444e58f6e1d1c3dc90f50bca0c9413782790eaa027c49c8b5309ca26623aaca19129e2734272c67905da075e19b91f2828b05140eb84e5238e2be43dc87bd028e) (ReplayFast.packedGroup 6 0x84485542c98ff21d341644ff985a63fe29a5c38926960e329cbc4b901be04229cac03b023e1bda8eac1cb23aa07329c9c06d2723019c131538f83ea15dc0dfc1a7037d4e36064844b211928de1eb8a36a71704ac37b5389818e35f29c3c5ed0bee118a9c2c70126994e0e20b857f0721300e1098c02810b021c04285f88b43034c24944458b4211141d6538184f600929bfc0230399122e22580c9091542e609790b89f9b1acc7e6537d8a4248fa9bdc14b029240ea9bcc0c71d694dde1f0840aa6eb097485390310c814dce12c863ca6e319f428d536f89ba442c26b536d879a0eb29b5c6210491134e30884d2a6d31794367536790421b629b2c09f1ab94d8e84e85c2a29345242154427884e10ac30985a2850b40ec0ec836f0cda0a140125361818a423271ac3970b5e38d29afc1bb1d494d7697d866ca6b71354088535982620b5408753578e024cb29aac57507194d4e96e85b281e30eac98683ae81df03c40775351880a4d36039934ca69f01a403281a4a69b02bc047534b8c26162a9a4c3cf00dd4d1e34c80e4a68b154c0d253438df21ec427653418efe013a99fc02107a610641c45151879e04f42649150a67b1c0c04783f707114cee03a80bb21964cba230c10908c20e6a99cc01f03c60a0c336533787ae0e3299ac3d1075d160e3408582a6670dbc1e58388a6630f5427c532f8176100c047532d80ea023a995c52b26094ca61dc8398a64f08540375325827a03140d25323840e0c02990c5e308c54c7e9388110a63b0b6c336531b886211d298cc3cf07554c5e0708110a62b0b3c3365313841e3f6a924c03f24914c4634082791fdd4c3e005801300dd0ac6004801100dd0a8615882a10cd91e460318065059e0a7c18042b387b2034c24540018f261e443888701000203ea151c10105460acc336530d8c62169a985c4cb260d4c261ec8133099613e290fc3d7243d4b2e10192caa60f04cc1914441888211342fc53058c661b92400c32b10014c0e10e86d4a60314ac7fb51838d1a0bb485686d2970b0dc41c74b27a3062c9c28a8b84a307143c59347078a4605847e0409181221c1c8c152ff81ba0a4c07d45838b063fea396c133099604420efc72d03bd4bf60338065071a073e01181cea5f713440768110a5f303a467f52f788aa0eaa7dbc0671f6d4bd600d80a49f7b0f2c22a9034980703547de4bfb97f6165c6014c5985ee361a5ffc043008a4822147c28f18b2324c14a8bfea5e702c45f44c71880602ec04942918522048c07d4c618f9a1ee262acc5518e23182978c29523054bbe061918497f301d4046428fa5de30041478bf8a5df0a441498c5a98ab07ec0fa8c54a5db02dc05f8bc4855f0abc6c352db879e4b6a6c3c56d0ae6361a975cfb30e89310e2bb8c42983b00fc01d8c1ca5d3199c2b7857109b6136422183aca5a34ba462592d118914ba6974853f0a7a3312974ccbf0a7632f2973ccb30956332a972c44b242d4b8e24d84fca5c315b42b8838ca5bf15b42b79155209e331a96ec7bf0df54b6e2b7857109920eba96cc2eb06c14b5e6658cc30a7e314296ac5af19b14b4629c8c46a4e70f4c06784190925497e067925ea1b3079417250bb8cba0f6c85d4d87841a073a663cc5119320d746464c239972331c25c8c229aff08541804bf38ada15bc440c06b00d2170a39fc7bd21260c1a269c6830d9d0b7686c8364822700ec69982dd0d0200f46ad811305ae35ac16e803f1afe1f8c692873f1b0e076433f86951af23fec2698d908e7f1f8c69284ab1af20b7401f81d91afd168e1b7838c822700fc6bf811309aa363a089c1131b0e045c16e80e11a4a00fc6bf81d9095635e2089c03f1afe00f46ad873f1b220b74099811301c21a040ec86990cfe34946bc8d6b1ff6134e6a982930aee220216ec03d1ab600fc6bf8bf317e2134c09984cd079e49cc02182dd05ae1a7c2d1914289a74b446a6812f17e62fc426992d3a4e2043a269d2d11a9a04bc01e8d5b007e35fc5f98bf105be0b7416b8fff09a60442968c03d1ab64b4416f8d74a5a300fc6bf8bf125a22fcc938811709a7134c33652d1807a356c968803f1afe0b740d992cd03cd4b4610282071ad20d746b552cf840e079a966c5a30d391cae395810e8fc704b43f152cb835a072a3e9c5ab0fa61692964c591041e3dd2963c46f08da27aa8c9c0d323254b161a486e4a5430dfc95052c3841a074a902c34124094706452851123814b068b786d28e9706ec3a5480b8ad6202a95fc12f02214af68048500a577142c95cc6b9201240fa95bd0a72062410295ac3a924363d3426f85ab19fe082400f81e2a56704c408a52b1901e1f3431d52af80c6043a7a6c3a909ad06ae7a681ab1ec94ab67bc905685c3079417052ab8b5e186c82052a98da6174c18252a784ba08da18fc27f063d41063019040a3db0ffc11c474ba3da09c43a552a5a2c20e241b784d6a54742cc3dc52a18af2102c3c287d09f4b0e441eb8fa4a53f083c0e9529d87ae0e42337c61d240112f680484fc8597192c32286490cde1d3c84b82cb097a0bac27086a0a53743641b052998d624a5e13b866ca52b09741b05293843a0c12948c1ad03c54a3e23e87e08f8f1f1c3f6528d827a4a2e06981a4a51309f407e82baa50f184c212842d1eea033c2e085bf00dd3fd617b8ff4a50b19d419986baa05f)))) (q (q (q (ReplayFast.packedGroup 6 0x3a169f291a29c2b0cec8c54d739ae638540c38e8490170f94405546584ba09644a55463858e1feaa30c19b06c90216077808502990bd6283904a857709dc07f82f50575517e31785a4a42b141c83187c320924852707c2591c1d50363428345281951761ea8390a8b71fb43f587f51f321ce48cbc76f232d4fc610e832d27e1515e12c9456a8b3051c7684c618c0231843f354578c421902a2ac037006a1642a29c19b06cd4f562b694528b174f542c554539f9a09e424f91d90b16052c0e3913c9f1f12647c74c6198c23802a28c3e12815513e7d99292a7e710ac9f9842c9d9709d43398ecaa89b0f249a1514b8ce6143c8a5544b8d0209e489f88a2a89318c42d254478ce61a9ca22c49720453b2e24b8ecaa887001c37f43818aee0e02a20c031006605e2a1fc50f23c950f633f93ce914709e4451543b878e1bdaa1cc37f26ed50de10c92a6a3670d4c8d95435878e0804774543387824d0a4e0c9bd0b5e2702a18d06b0fcd50461bf9410a85f0cec4d6542da112429aa15c32f1f8719cc2878fc30d793b2e3498eca9f87201c7d9906b065e3f0aa02c045008e16aa8cbc2590c420c24a0291969f87143c7e15429828213f2a13c9cd04a22592a12c9a904a22832124c18509f6176412450c3a18611d2a11c1ad05c950860d681e4a52b429c8329294a83f037407d541d805600bc25a47718f261dc41c0541b8c26163227fc27f069213fc962529586764a52a0cc68723b10c7e1a4831e8f4715ac34787a2a82f187c31e50238ad6408aa0ac1471da2427c48c50ef8042008c877541388d24ddaa08c4b508f203d40458176a81f1ab413a90c50d263ee231bc37f0cee15a41f1850d0c0242cc3c187dd200218dc20551fd8d0247f2a06c27705710c261108308a81715ac31287dca81341ac7d98fc288f3143423c540780460e149e7428385060092a02c18506c9500e30f9402a6fb18549be540388d218ea94dc32d25364a4a811c68f0ff5167612390230b3946be80287cd048e18f40ea91aea803088412c929b06094ffe31785a6a7fb038c08053fb8d5a1edc3de87fb2126175c18653f987aa0e22768c50d1da1202e0a38f3c83bb0e5c0ee880aa03314341f19018a7ef09741b253d1a7a205329f8c499273f051c28683e3273e3df238ec3f90c81162e38e93f10b154fd61b893f0a7e712141c653f187ae0e229f7c47d27db0fac21553eb80420532781c50d1e054fa60668098a033406476853e5a0921cea838c60f0fb9098e10882629adf0d6c6b74e1181d24d626b7ce11030e35ba700c61f20e135766ae81871c013e5e3438f969e0719dc1bf93e51da312641f185009ceb3c0c768835b1ce94f9e3d187c8a7cb4a8c2be53e3a6b2043c07f82baa7c317742f58424a6d30f541c64e7da6d20c92707c6210c7935b66b68e7d030e383a7cbc6131eea3e5c2c553d5838e0092372d3cf0dca0e22190c35306413ba6027879708e93b9e33f85b922ea0f2e2c5858f07960dbc30983889b733ba46dc84a91dcd254e9ea895313894d4e1e39352a7bf04e408043a7808e0e9c012535f866e4d7a9eec20703c94f6e105917e8f8f17f42d792ab0f8e15ea9ecc465085d45962f685f10bee45929ebc13302214f5612e825114450dde1bb84a292a709644a94ff19fe233fc26f53d3803a029a372d3cf00da0f5c3724815902a0792372c1cb0b150c7e18f85ed0dc908e63018238a08f10bc2158037208d4156312839703ba41529e8c01d09453e5e0e38f96a79f164496481caa79b41043ef87eaa79716b431e53c9a2a602ac0408324a78f3a0472681851ae1176e31682510432176a9b9c62126e54f16011837527614f0e07e817a8bb70f942ed91a2a78349ac0e653b9865617f49dc93bf8eb24a4a8c1c61d066e09748c153bd866e094410c912ea743476c2f693a0a7770cbc1109107211240529dcc1bb043a4a9a9dbc32f0d76201c7d9868d202a174c96053b5828e1b6436b85d30ba2193c79e53b387a20eaa3a0c7410fd14a16373874124193e9e31582591f4e1b6239bc33d0432094c373912f0e6e204a907d2852112483a949c27306624a4a943c67f250d48e61ea9238a0f715bc83d51d98d664762272c6b309c93e163548f84810f17cc0434a918bfe2a428b7c5ff22dd02460f78090854704dc151501d8a0e40727c6c5151f1944fe359913ea287011c8a147638d1a1d8a9cec32b27394dd62ff9374a6e717fc9b95303865a4c0a988c6b326214ce61b993388cab173432a502d893240b27c7c6771f1d4ec631787d2a72f047c9cb50b9808642e297fc12325fd4bc60f792f0a4eb07e493a521987ae48629d7c44b17c94e0e1ed9382888b0f44222537d868a4df298bc12d262d4c262a793088567156c1594743826e1d0a922c2f72489202e312880aa43b0f3490e40a1815e02829d6c20b039946e609891b8a3df17fc8f753ab840a07923f2c3710fc94ea6108901aa523080c94841138072044a2d1c3cb0b454e9e1ea92e0a06b0f2c81a47d787961f5a3c7c0350f1d1d8e3b190149f0b15ac7c29056810f03bc043814ca74b0cac12c939ca7470ce412c90f1248d4e861a4831e95232a447df538184fa4e02143d047050e0524192516fa2de3efa9cfc7610f7614029ced29b10014e6e2908fc8a3ef17142e591f6887b09342ec843ca733053c0ab80d6a157) (ReplayFast.packedGroup 6 0x541e8599000aa0b05048f451c58c5218ac4ec45d99ef24712115c5d9045553fe10c8f82a9eb415c44f47a5a97a0ea48c087a5021a0fc2a47c50f1f021eec91651c58db21b5c2e991c488a713f432b84529ea344042878f508bab1a4c2ea52dd892e4b72a08c49906fe143425a52dd89c612ca2dac3e30a1a1264303837f0d5215a456587e71f1e1ee43db90b30f061f743ce9001081a102c31184b503f60f1c05d81250b693ee635482751f72405281bc5fd0a320dfc81b948aa5771874a7c50d78bfa141c1bf83e30fce11bc86b52b98d161ea295ac6890f5124e68408938a503126428792b883bb1a3c0ee4f458b5e3d12401c8030fcd40c68188f8aa3ef03542465037a06e504a8f1d48f2501472624c92baa2bb1264a0850878d1a47da70ace15214d3e360a08f8ca0c717fc9404aaf83360cbc5575045833640727d6c63125693e36768900929151dc63dc90f523c50f9e24c880d100e1e7483584b3207e3e041df847707ce1dc257bd45b26e52bd60cd8af3953247aa401c80323351ff682287fc95db0cb47cd4ae7901e1f349b94add80d601a42e186a495a706ec565422b845610322dad2dd0b692afe33e90be946745743f3489f8a362bd433e8f19113d278e0cd908692f711bc7d8489f957e227c57b89e310324124a82489f95ba146c57a867d113e3c6455f489f913e2b4c4bd8ae709c6141c3f3906b0f8215042378af292f7146c57a8add29aa535c5198aed12f606ec5659371157d2b2e3f392a31269227e44f852729fd227e5738add26022b2c28d8af50a0e0bd43de906b0ede1f047c684e10cfa1a84175819b1f5a2afc30a889e9f1b0bd483587c10a0e418a28dd1c90a362b9ca848af71f1a2b2c2368af29f1b53d428d8ae726023e3456951c9a39253d628d819b15cd472628d8ae70a2a151c3e186e923913e367c6833b12f5146e28d8ad329ea2bdc34587a915b953d656e851b15a6125c339850f0b362b2c95c85ff15e5146ea838abf0ce653d456e84992a122bdc9808acb15e6146c95c550995ba3a4c40c89e3a41a278aa83d48b100e41aca82c7e715b946c61e783ae9f5b066c7d64f958dd23e527c4c60b0a12193c3228f890f1940f6068826ca06340c4a2b4fe98f8a40f48d886d90f7619142e28fe8aa0708cc68e550180fe0532a7fcff713c62bcc565809f04b2363c7f68efea64f0f6c9934e2d9b1e061c71654fd84ba38028e4c5150ce647244bd4a898a162a22a7dc25906c953e67dd86d8a9ef187436c54f58a1e2b7228dc5fd0bfe2bb457a86830a35531e2778ff7298d06c60d881e2a9e7147c2b154f18cfa1b1aa77c699098e19b2a76cefb1b8212ac77954eb9d1e3a742558dac8dcb007400d86e48e970cdc3a5547d8f7651f2a74c49b207d539e0b68ea0a85b50b486254e587c61f721c0c3c30701501e3099406926b19dc49a548b8ce6522a800c677200115ee304857a850b011c1424a1f940e287c1cb8a02a6ef181c9bb54e38bba1b7aa70c5270dbd537e2878519163553762ee86c8a3a3126428791d10d82171c2e487fb0f6e3e02a6dc4650855469630691a4a9b30d2c37154cf80d6533a1e5d291079553561a294d4a9af147c7e454d58a3e1a1225fc03f007612faa69c499092e2d9aa68c61128a94dde1bf93769b97129c6e5537788ce4ddaa67c063091953363e18540a9970dec2d69108a9933e648754e018c023802a63c565298b13741e6911ca987434435c54c188da1902a5fc46f0c021902a48c5eb08591a1634286ca8cab1954a4853b5820e2d927cdc7b51f364ed2a5ec3a909bd1d8e10e8762a3ef09d48fb47638c3a1d8aa5dc0e327bd1a1e04f91e28b171a1c2c554b984424222186c2750619506613c9418a683004c9a05089a1120c128d2c335234a422684486c0a96f14649fd54b58c3a45ba1d3c3a70b5552ce2ff86b8a683015408043a387460de2733ce67101945a67ba933322d14ca69a09328a96308743b14b618932125c5b054af8a0a3f228e8c80d100e1fec83591d0a95b49c408b53fb8c3a2a42838c3e120e1175613a86ad0932051c9fd85030bb217547dc8804a7f709d40a393faa9571ff42479038a953187481c54a78f1e0b923a4c1bb0af61d2414e52eb84e608740dd830b25d60a72a52c021003e1b92a51c81505c95286315947aa47f0d1491f549f8c0618044c3549d8ff61edc27d549b9f661f22a4cc685068a1b22a4bc62d07c21f7aa35d46b0dc15256319852ea9270e141bc54918c521b4a886c335043a1834886548fa01250faa46c0c5014d522e28c8f8a85070a041415489819235f2a43d3030e5d521631492c0a8ff183ca3f458ba8aa162a152c2a50cd9520e7bc872ea90300d401982bea8ff18a41f092009c2b419470a500da01a1b5a6aecd5d1cd951f64088f8aa4630944918504d8ad6189c0ed904ca8f741143f354798932484e0a3921309f951de3dd87e6a8eb26c49f88b24a8e751944d8825114294ede6e88f6309563d2a954d04923a1175e35485d6a3ef47dc9db4f778c06409a32cc337277a09447bb4655891e40fa2ebc5d70cb21fec849881b2551175e2eb865494bf51cc52f8337136551ce19c833b12bd51c67938f2109563712960c60d06764b02a37c3d725c151b674f8f1706ba3bf2a34c61528d151ae319852f0dc551a6290946786861b328f2d09f23c9)) (q (ReplayFast.packedGroup 6 0x318c2bb93a719653e4632e8f9117e6399c7c486a107ba408c0d292dea15f318c64682311799408e32e86a1198e154466a4f898ada15bc7b1c06700ca170a748c61b256d399e2b7856d1f22084c9c8904e938315b42b789c0976718e46464a238ada15cc9d6474997661d242b6856f0cba3e441078e668e932ecc5118a6d0e922bec334865d067e0ae25d9cf8914470a2c5118d87176527160dd89c4976715b45d689c50376318a511c56d175a3e442d68a2321d227123a4c56d175a15bc5d9865d0d5a3d8c3a4867904e63e445f986a107ba170c96f8065034a3a44277891916f6534c811875c8e933d8c3a48f918cba1a7a3a4ca6d0e923d8c334865d1f220af485783dd02ca4b7a857cf63214b19743504f918ada15cca8a47499ec61d2432e8f630d3d3e2617b8a6c9ec70bac7b1856d175a0bdc536867904e627140dd82990e8b513c3a24f63865a2712748c1471729399e3508e2187ba170a3a4c5ad0ada2eb42b989c52a2a18248fe8a6d0cf20a3c139833101ea1d226c0c3d9092125ee1a488ca923b13bc4df48cf8d02520448e48cb8a4e1b8a463c3d9215d22fe7348cf9046239ca45dd00923d522de12c8eee916b3a7c7b1853f1eb522c677c8eb704623462456c6991fdd229612c8efc8d8314f429d8f588c47094412e88648a2f399c36043a7865e1b0a028c65f2a4d004e1d380511176004c0298047008201649b88517116212341f345178cfa116c2aa86c70bba4c821d3c6230026014445d83a70082011c28b847d08b5188e46580511176004c0238041115a188c458845b0aaa14647b348319b1638a40c38e9e8c47231c456805300b210c4246846900a222ec00980410086360471181872a11145e45883e79eba3d542198d8e874f010400980511176010c2328e2d2a11014629b801300a6011c020805909c2014446788c7116e0e9c1f388b1092211b47ae43a7918e14dc029804700820164456849308de142422d88b1074e1502028c53700aa016427c80511196145c311852100263d9a311c507116d145e4568513115a004c02184e1116e145c3e187c1074e41247bc88b10f1a415c24a94bd113d145e02380410a823e44232845b1161014602888b687cf18cc1f5846280a30144456850b0026011c02084e107ce22c422d83eb08ca118c2a086330c621f0471088ce87cf142c00984e1074e145c2a043a787ca011c02187c3209240fc3fb849509be22d2028c013008e010427083a708b622c42338050874f138423280518a164294a66401389c2188c45d83e7116222fc46588b70a163a444568f89002618cc4bd88ce8027138431188bb07ce22c445f88cb116e3a444568045002600440288015205620c4403906b114a22d429583a729ea233a418c60b0a1620c436150a5a0921ba43c686491f153a46285804700820fac748845d08ca150474987c29d2318cc31888cf256a227a710d2ad113d25ee30c86d312f6231a45fc8bf116d352602c805509f122fe6a488bf0c4622ec02a8053002600440208043029a388428388ad0a4206940cd8df29c4313847c788b69a93231c7e486110d060f9c458862300aa005c02c84f90a5622dc467861d0a4222b41c4947b1eea1a242dc889e87cf3524465867307cd35266a486231176138428b94af0a821f0c82482f5116d145e23688c687cf188c1f3851511750f9e27086231176145c6a485751c42204437685450a8202fc23683e7116d388641886bc9a9310c402c80530c46124445f86231176015c02c8e21119e352444f88c70b8611b42d78f5e9c431b4421886230a65352631794048c47188c2a488b70a1e143446588ad0ffb19f485246238aa2152427087fd1162149445a88b70936188c44f863128091ff62a785490ffa15440238013002201042708e211a92060c0a68d3c9c43061c74884331d2d1ff602380410086387471084331a5d188e3478013002201040218529029a22dc4678df30c461b4c3fe881b212e459a989c3cf07b21162688c60d29fd342e01a93129a0334046888d0b05a6081c0f1508f8432423aa93c043008e137a47cc8f911ee00927f9c2810cd90f2e33f85b9079510fe1e68ff3091a10fc2fc51bb81c246ea9a4c04726914dde28993769d37066c74d4fab82620c8a742c8010eb24ef2125c19b1f55091612585d30489202e138867b05da0b22281c71f07ca08840a3880b0a060d6c74242478c4e091aa92c335043a401e31590069f0b188c10e860f1f093e2e2888f8aaa470f341d755218d1e40822ebc4970d16175aa8fc2830cd9547698b94a68d0b0d14342517b893245ea871c2212346438c7be551b8c064f32a8cc095085947d610e8335200f401ca8c864b23e954663698645200d43de2ff86ba848f43dc0ed90e3048d545e340929103c6081c15c5515841e0732a89ce13030e35c2826c21904a24132810c6252041318612c8c60aa2308741968304a3e31a0401a8033057941f6340928901fa47c47d443cb8c5e517c1e585a6887b18b404f843c9c1b35ac70681871cf1114e0a384529f8b5444281471f828e0f947e2871f20923e6428186571ff94196853906520f909860608260aa231ef439181908ee3027c3b8904aaa1f10940ba8428aa1b54348004d859de615dc7564d499a9215446c2550da1a2522aa85c23b017208daa84cf5d0ab63a828bed06b22f9) (ReplayFast.packedGroup 6 0x13c3bf922907310ece93a871525fd079e04c817883bf3fdc53a83b08093181c950400580f632cc0028049182a05ac0b18c21095e2fd2024c00500f602b4024816303be311c05a918517b1077e03d80050092058c0ef815718524b9c2b9856d275a32cc1bd8163190232c433481570be205bc1928c410bbe19740b886cf0ade0dcc02694ff256a03f444f8a6306662ea20efc005009201ec0b1816f02e2312c659856d0ae630fc05980c117b2311c02680fd094e31240e885df0cba1b3c6258c3b193e2eec93e4049800a01ec659804902a2057c5fb84af18950126002807b0cce19a4079804d0766199c33480f30092001401880ad02d6440c0ef80b501661df42ad83d903ce3204a948461031230ca230ccb306f615bc5c08b270e9240ec0238bfb095e32ca0f3c1891855077e0b58cb3009a2f442578bea809300140ef81e708c205ac6598049181212bc662477d831230ba024ccb30092129c605446180f60ece9738c2883cf32cc03d8151189212ac5fb41df800a02b43338669009a35f4079404d806215cc2b891ca809312ac659400580f632cc1bd892501722c340028c3f190a01240b38bfc809332cc2538c86800b2efc58684db295e0ecc03d80ad19660dec2b6856f19022ee400282c303ce3f2c60a8c49189e4ad462284b9138100161b98bb9177e320458684db295e0ecc03d8049009a012c0568cb317963f2c6248c3d256a31141b684b9073611843be800503bd2f2e5dc83b300f602b47e58c1497732efc6408b0d2a45136e3338bb909b52efe58683b3124a02ec03d80ad1966311c65e81a5026a12ac6034b0d815a0ecc92c8b0c94cf04f45334b0d80f631424e0cb71144627021d9c92500f60ecc586855b1777153c6264b0d8176330a1d9c9250176199c1d984db09b214946448cc28767249405c807b19660ecc5dd8bcb161a2efc60a8559094e3082586ccb30ade312464285530ab232041b98c23198a31b42038b0c979732cc1bd85ef0bbe10b42ac8c50977f02e403d8cb30ada15bc5df8c3f188a32041b984b9256a2c341bf8b70977f32cc2ac84a719a12eee49280bb00f6311c5dd854d19812eee65e8cb3094e32fa1d9c925015e02ec2b78571295e0ecc5f4845519812ee61e692e8924b2494659807b177a0dec5e58bbf177215445dd4bbf99660dec09e8bba977301ec5de8a67815a0692492cbcb00f62ef409a80ad1966059c5e484a721fe2f1a221c3d9250501ee03d80b701622ee497693af179501ee221807b25e5110e2218bbf190244d2221c0b100f6110c5f18cb3177e32045f785730ada4eb45ed8577006202b42b783d92a562f54a948bdd0b2e24948558a6717c20b14552552b816201ec9848becaa5301140f390ab14cd110e058807b1912110c5f654ff888e32262b7857126d901ee03d80ad014932061ed94fe97bf0db41cc4bbf817a2f7c5df80bf19024b946444c5783da07fc0fd8c56aa4f0ee437c4c578ada15cc0e68c56a9eb4d5c37a528d98d24a3460e53dd8ade15cc9ee54cd808653325dfc0bd016e2efa60fc1290236307a634c03f007a31a23e3c987164a28fc59087c7164532dea7a8cb6a5e702fc979546f842a3faa659ccb3274e32cca379134aa4719743515519825e0692a84c56d0ade19742ad91550d4153fe2b6856f209d4e2e1dd938aa51b0b5c94654f5998a12e46104bb399b22ecc6614cb9998210cc65c42f98ce2181417c43af879e0eba5cfc6670086011c26d4b8197022e7c2838b90a39701048e554d387b213e2a66c0e12075530e070872ca95f15bc2b8952286e708141b9549b80ea02e4046544f8a9e13e29d5c03d03ea1bd29c8c6c702da1b22001c0030119451e06d914697bf02c405e8bdea5cf4b9c0c1818517a9079e2b78573040a079a990d1f111194b9e60a818917b1422610e9088a5ab177c32e86c6981b01ac036830097f72fec60652b5988a30f42cb8c4ea55b0fdc1c75209a41233626c3c2ab1b0d4a362b78573259d2f0e25c934297772f0c5e384ab1775482663985971975459e66c8cb30aee318a658c9c1189d2ff65fe8c84938b2eb44e28a6c988717c43348c4281a332c40688352a28715ec878d49b2525408e290842c993f30fc1178c40993b2f0464e8403193d3e469738c0e9a171a6c2b34c13977a30fc1188c3a97af304c5eb8187185133562a48cd498f7156c94643af8ade15c426683ae98b343c48834c43a6f60c92533c56f0ae64eac90449c1988630ea3a4c5ef0bbe54622bcc20f1a160f7493642f9a98615e2068c7490ada15bc7c880d105f216b48aa869b05ee0f5c53389c1199632cca8684a719a2147463d49c18e923e4406882f9042a3e2417b8a6718b22eac53789c1138d299e17c8f910ada15bc8aa83d705ee1a6c068856d14ce2eac5d78339199632cc65384a7095633440b98c0e9757177c32e90be85f33e44068865d05f21a748118cd885f30be433486630ada15bc32e8bab19b244d427a84ef228632ec2cb837318e531ee4c8856d0ade2cd459787c714892ff65fe84ab18f5440e2ef865d02d205ac36740d19f2215b42b780d117e6455434d8f8907b6440c0d292d6a2073e442b7856d05ee1d245cd8ba114c21f1c4da49c184da09740dd8c5681a31d242b6856f01a22e6c96a8ba081a33e443a48cd905f2270412e8c8d04da0344881502398b2))) (q (q (ReplayFast.packedGroup 6 0x86c9b8867d0e2a017c03085c30d3a24742708f8f11ce235c71a88e4869b4c54336829f222d086e9b88715004e017402d805f00c224b442f88e3120a166c47a8c61124d03de013837f11dd009e07b83fd0b1a009c86e821b10522004849882129ed086e07b83fd04420c0c2c6825906fa1c543158603065a4c0c337872f0fd60f7c11c945707f211941a6821b11c50d3601880370c2a10a2013c3fd060603dc2c6825900b6017c135837d0e2a18ac01386d1006a00dc1a68ea71dc620b43f588371082146c5d448378bfa15dc707482d87fa03dc3158f79260621ba1fec0f70b1a096402d805f04d60df431580270da200d401b83fd177e43745dc882f069a22447538ee320ba15dc82143fd87fa03dc2c6825900b6017c135837d0c56009c01b8c9f105220bc416883726e2313c4194837907a0d0c2fe8033006a00dc7528db71dba0a4c2bb819b248520b633e805b006600d403083290db620cc411883d092611bc6dd82951d51208e33e90a887fb03dc2c6825906fa19f402d805f04d60ff419483370db642a443a805b006200d4030887d092611bc68382351d510ff62c6860301ee086412c805b00be09ac1be862b0d5200c401a803710463a946818edd18ee20b40dd8577279a0f7c1fe88750c2a408a416c37d00b6017c13580f70b1a096441180331b6e00d475287150c5621fc1498c6c90470df4013882d10460d0c5dc482d980e0df2411c58d01ee4ef4457872e8b1b016c02f826b06fa1c5407b8035006e249c2c688c5177e221442290e90d9f188c6c2458d86fa1c5449380f70b1a221474288448b1b03dc31590dd108a228428dc32d29610df61be805b006a017c28d826b1d59146e013893304b203da1bec027126603dc12c80270a36221c1be88488a37016c02f826b01ee009c49988b70da2437487e834c86fb009c49980f70c561aa402d8031006e017c10c86030376099c4948ef31a12322c33f821f190a1fb447583fd1f05087e01a803728aa163c2fd93ca843703dc10c862b10ea22ac89786d50e5d03de07b821b004e21ac432861d104a087c1a0885529623ee210fc0f7104a219430e821b0d0200cc01a86cf1f52214ca58885484371a04019803506523ea442a832d104903de42880f7066e209207bc02710d61c5442f803701ee3c841bf843b10ad03de013886b06862144013886b0e2a217c41281bb0c12215413992931f6619f47bf4027906e187428d8673105a163486e8851104a1b9c40787cd0e6a42cc19e882300b6017c13385ff006600c4013803504ba4adc9ba88930b5a087c10d889d10be06ec7c98cfb1b5e0df499780f728851636416858d11320cfc367489d806a00dca0d4899906e187428d86731132094c90685ff006200dc40e88190f9a1ba432094b308ca14142174899906e20a49069009103116364168673106e17fc2c6889921ba3d444174899904a163641b85ff0c3a16348fa8854912700d401b863d225e16b4a0d885e8b1b20b428d8673106e17fc30e8035006e443412990dd10e62ff439b880f117a1f3430993cb0b1920b633988371126227441682591131227641b889304a6086428d85ff0c3a00c401b8899214e0cec9ba9059101e119444e926f235d226628d88370bfe1874018803720ba20749fd87cd0a0a4f643204893906e187442988250ce61a34960486f904a4174416451b8a36401c437827921f647c419482eb0ce620dc30e916f252a20b2437c8930a32401c449886f0cea20dc2ff803520b64fec44e8ee71131224e80388370c3a224c3398a910a1e2372803c83721ba401c43a9079103253da83cc83720131ba49235007a00e2064374948aa00f53dc41b4de9900e22be7bc94f68a37146c42b88552916201c7bc900710a2522c4038fb31bd1146e41b851b115e41e444888b38ce64fea457c8370bfe22ba437c83710de19cca5b451b906e17fc28d88af865e30ea28dd00920f220dca4588071ef2203c3e686730bfe416c814851b0d1622cc12c93731c0216b490d88aea01320dc2ff88ab1876483c19486cf10e9401e41b90611f7343744294f51a17a444261dc221200d226644c882d187621ba7a2c6731ea137a69498824906f2194315916d106e228486e88850dce211241bc68d0ce648dc42d862b258220da61dc37f0a3230ea6a1c9271382239a662c8070bb33ecc2ec4c2b8d1a30aa64fc8490e2a2102644c2eb18b1321601a80370c261642636d0ad0db1313e1bf8ef2989b3bcc2018d08987b18748204c3ba36e43447c94c2b843a3ee2603c34310e52ff637386bb066a21ca5fdc03b22512fde327902897972f2c2164bf58ad2431a5f7cfaf20fd2f8e2fd86050bfe51544934be18bfe1b0a5eec1891be92f6e6a68df7031238f2229ce331a8637a21d3c45320120e9a39fc73f09f92f5637882f497a319cc2ff92809247248c42687151256223402d803500be06ec49b826d04ba3ab25e5c3eb0921248e02d805f00c22f2c49d8685109a5354290892311de24dc136849304ba11bc77c4bcba1ba22a4339884d285a43f44664bbf868243ea5ddc88d04ee4c825dcc8bd0e2a23225d4c8990e2a229a586c60d21111f7e2b487df0e5e44ba531c3ad09bd2706309867f28a924962348f448efb0dfc7c947158d065342367c68104ee5202174c045008619ac1744461a69a10cc861439986da) (ReplayFast.packedGroup 6 0x16c02e942d0d76228440982770ede4b648f8405d806a00dc00486810b1e16b432590eb0ebe43742dc90911142443c497405b806a00dc00486810b1e16b4128800b06760172013c033001600243408027006a00dc43688cd065e2134128805b1256163c49b85ad00bb188410f92b70fda192ca64405b804e00cc466800b065e0024145805b19122eea02dc00b0066009c466886d277622a2019d0fd001100c631183f51089002e0048681006600d43e780f71192002c1968848801700c407b88c9001e229c02f800d03c621ac013893b044e24c49ff85b9001624ca018c0f721ca21aa007d0dd0011002e07b886b04b2016c02f826b01ee002486e8027127624a42fe800d00be018400585c30c5e1f4c2d680f710d6009c49d800f0b36247c70787ed0fea3e643b7803105d6514a018c0f710d600240198035056e43b48f8400f81ee009c49d805b001e018447d83ab29c2124448f846d1df1002e07b88a700be00340f1886b004e24ec9ff89310b5e076c760400981ee016c004803500be163402e80a7047a09ac14b85ad001621ac49988fb11d6227412c892905c62122005c2970b5a08f401a8037001600c422788e2806308f400588e710ae096414b805b00be09ac01a80371b09002e14b85ad00b6017c1358035006e22740058845104a210412c8d8480170a5c2d6889d00b6017c1358035006e002c367885e80170a5c2d6889d0b1a002c310867500ba00c401b93750e6e119447a842f08da147448a400b852e16b444e805b00be09ac004805d014e1634005800d001e00d447c89270c460b8e0dd809f1a9d0a5e11e858d052e0b8c42290e91a850b8e14b823d0b1a03dc17188eb109243a44e0892885c72b9c923429780ba163407b886b10ca216433a861f256e2092133c5dd0dc1090646085af117908fe33a8333297108f602d8031006e017c11f823d04d6313211ec05d047a23dc12c8858847f017411e88f710b2096402d805f04d6017402d806107ee123477c423d847a219430f858d01ee21ac33a846926ea209211ec23d0c1e086411f83e105c6163407b824108d224cc35386e7101e502c53a892e8483016c02f826700c201741fb848d0012029c2c68031052e10dc118824119bd0a5e307821900b6017c133862d07c2018402e83f7091a163407b8033006a320c6dd8ea918fe0a5c14a8f8320e21fb440786410d7624ca11fc33d013e08fa11ec0f7108a08f4424433d85c6163407b846908ce24cc422891b0cea0cf4293890123822422120c0330062003401a8ce719fa341c14982411a0108fe02d805f04ce18b41f0806100ba0fdc2468009014e163407b8033006200d401b8d7719be3544691823f1ac610e42048231052a0a5c3c49017109110de02d806100ba0fdc2468009014e00d404f8d50847b11a4300805b00c201741fb848d0b1a00cc01a80370d4e19d411e86bb0d7210dc2038eb1052a371a21bc033006200d4673829519f908fe01880371aee101c66f423d88d2180431683e100b6018402e83f7091a0b8c00480a70b1a003402f880f100e43d43e686410c7616b411f843717ce0e4ca4b945f047a07946aa423f88d21804019800d006a017c11f8241292e31ac6568c0518ba078c16982931929146e2fb842880bb0174171c027126e03dc49d886d0b1a491c40787cd26e616b401a803705c624ac227c67f0b1d0b8e013886d01ee24ec923880f0e6a4ef4426405d80ba0fd402e862310890176171859b01ee016c02f826b00ba146c48f42e38c661634006805f0672166c32c85ff248e203c40987cd0ede0d841b282eb05da066c42e8895241e4dcc45c85ad089e0b8ca2f81e48cb3166c2c683390cea246c32c891b00b6017c135858d00ba00cc01a81a5033636841498e648cb30d8462c87691f2a350a2c6c88510a2096402d805f04d60024052858d10f2027c6b4458d804e22342cd805b110a214412c805f04d6017443e851b834a309a171c05d00160d24962827f26b60b8a227c34921a90ff694981bb1f663dfa07bc05b00be09ac1fe862301ee00c401a83ff9dc2342411a8eac87fb211407b8035104a1ad464f8033006e09642fe8ee11b823ab46c28e0f052a1fbc414877726fa400441940f7868a03da1fac62304b22092123c3e30a124212113c221048d03de1a1851b01ee017402d800b001200340d283ff044e0fd40a6944087eb0ff484e8a750c5e15bc33e86af0016002400786c50a4217e41fa844f260216ac25182d91fa90ffe02e805b01ee06940058009029a510429083ff10e621ec43a93f110510ffe194865905d6163413983fe8cb319f438a805f00c2170c34f43ff81ee1c542c683ff060a3ecc3b390f310ba2454742883c8b1b1ad442a8bb90cb220ba28dc3fd0cfa1c5402f8061222a0d2c9b143ff8442087441243fd804e248a1fcd37720160bd21bec1db2a41086e2d6950681ef147c013837d10da24dc310821b26e223bc30380f70cfa016c018803700be1b2c194884d04ce08641298ef11a0a31f41ff87df29aa22321bec21b26e219f438a805f00c2166c1fc85c30d3a13841fe837d10ae3e3c42d43fd91a23e3c479437d80be1c54030867d07f2170c02d93710b36123410d80370c5a0df446e8909120e0dfc49243f98b36002c006800f00c218bc53a909d0a4e128c1d58fd50fa60b642d5437d8932)) (q (ReplayFast.packedGroup 6 0x13f485087bd12da1c8c84983091ffa0ca4139896103360cbc0c589bb02060aec91189370b3213e2613c01f0945301e03183008ff309c4355849b0e9b041c3fc874d2469301613b82f70579190e300846f0c85300e0f1820704121a7a49ac37f1f4624d238ec61d043a09741969303047248043f5871c8baf19ec13985d697fb01ac8c44bf999d2100c6e64be7841e085415e4be38c1e409a155c2ab03952f7e1b8838c977f036c1484bbb815e2fe25dcc11f077612e42764ba981764cb22e6c5d10b9a5272573c943013e2602548c25d04a227d250cc56d0cfe19b24e9d1730b692706a3b85b491a316d436b86d90f7633c2433c457244a3e3a431c2770571194609c93308c53082c15c45b5903e1b5c40f85b50db118662dc85d38cfe1a7a2dac537103e415ca7b86d115221d6c30c94050c5218ac2e9868b0d1a1944322856f0ec22884502886710c6274c50086af0cfa0ea490d879b0b72286440289e51382369425085b511a218544fa4a91903e2044285922a860f195c18349f38686148a4e0c223044a1acc50289d30cfa23349134239843a187412e948704710a362b48295051a4f9c2be493b87c63e2c28892bc8c970884197862104b217fc8d7875f101e43ac32590f692670cbc499493784ee0bdc1a282e505721e96101942087e718c4a0290530752486c0f08209021a23341f9918108c60f6c064912300dd043690d9053041207841d48631280a1e9426b94bd021a04cc1f888c708c524ce2ff86c3101e201c40990051f66465a498c6ab29c924be014802d005e00ac6d98ce3084636c2496c0cf091921f6234887c91230cfc448491f805e247c78f492b8652208a494c67f0d39249e07293de924b161473442c7a12e125c163944692470bac35242c7858e130248fc029005e00ac689816f1b91246ea188780922b1264a0e490f86720cbc5164909841a016e098805a920f02e40f890cb2935241697882950e52240638987ee80130024a6648c78012231a47dc00926f523e60048c4291ef00249a448f58012547a3d2c0090f4923ce00494188507002414148ef80124f52475c009289523a60048f9691cf002485c428780120a1a472c0092701238e00490aa850b002414248dd80124a1a46bc00924712346004907a919f00248ec44e580121392466c00922792326004913e918b00247b848c18012450245ec009227122e6004911a85f7002417d48ab801243323ffc0090ffd0fc600483f09153002481d48a780123f82450c0091fb50096004802480df0024037489d83ba261244cc9f313d607744f7489593da09444c14399876e0e62449cd0f04623aba448c00918862142446c1e9231e08243524887867e0ae2442c6670cca197ca56487f8c5e079243ec60b206121ee35391d08f9f00fc3e748798d5645ea11fc273047d21d601f938a90e709e4467486f8cd63fc22e5c607287108ae2e5822a90db007c83e486b8a4e531a432c673250120f633991c88beb17d441e40f788d203da430c3db2a11217e2b98ff28c4b19dca0841dd8c4a0772417c331105d21763038f0290b71a047e747ef82321fba42cc0dd0521215e1db8bde80631a040184855818e02921d1c49f07450aee34082ba90a71a048c348518d023f32426c68125112126340929885731a0415c48458cb6197432f82a290831a049f1483d8bca459241bc6ab2031176e35585da90674b847f1482f8cf24baa416c603254d18de3558636810f17bc04348298c02504a412c00907ba084c86047ef81b603ea3efd2fb0e550b5e16b8e1e8f9f02fca93429788060a5a3b2ce290312362a39bc1851a5d1cc60c18e2889a70d0c269472f8a0e145448747158bba178c22e46cf80a6004404c46b999ee3a5c2018e8c88d7184491f409d87c211ac04e843880ab015402981a48cb3066c80f44578fce4a8c80043b3834e0eca228c45708a217e215ec6810579191e26591948c4703147e5458f82624bec91092d28b1b3fb422b9378889f00247ff906e886f00249934409805253d21fac5fd0bfe2aa21d5c3bf005e02fc09386f4867b00a405786f2866704e408086810e860f5434d934b06e20a8a171c03f09d6138c99442bf83363e84a7b4091846a024214bc0b7265909061df83c71e8108f6015802919c1087e17b868104fe1e3c15e40f787c2187c21a40618c0650da02fce8906ba3c4202ec1310eca4b4a02dc2d505821a049694037805a23a201ac68104fa0afa019c46f08d22b22018c3411f51003e004806f2156084c34f400d8012035460190ab0d3d002e0048043219d002601980090d0200d401b800d10aa003c429800b10be163c018882510ca43142dc875f10c21f3430d821e801700cc0068855001e214c0058671285a2092006c00d0062002c197822100121a045f18061233100360068033105d009e12c8ec2801b016c128800b0676009c0198009001a017c02e88bd0ce2316417591f104ee078c4628621256e16b49ff824080bb016c10c825100160cec02e8061220e249a030c009100e204c7d9876f060a0d8413782eb23e1017610c800b06761834004805d252a1aec175880723e23ecc137830480bb19cc005405b80b600d401b80090d02163c2d68c8504320944005833b0c1a00cc35388c51156188410f92b70fda191c37487311a2247b4361405b80120944005833b0c1a) (q (ReplayFast.packedGroup 6 0x37347128f25120a3b325fccc8519c212ac5fc4ce19af2394c0c48e1a990b346c2018f489163261c4b887d5930a321490a47d39afe369c1a5465380a601947db8fef09861324167837911ca0c02141cd6908663bd2013c229004e0a0c182c67d0a4205b47e08fa4850719f435086c71f921854a2e42298cfa05543ea40278cfa009c37085dd2721009e33e86a1027a0a0c3638fc90d96185484d81a502d20d140b2806501a6074c0138f471a323adc6e688b11e2a3d6c149840712ad009e1418fc90cfa1b1c350813d034a0194365834503a60314056834302ca1abc34f85df24fe05a484d8653004e08a411887d31b6908a66e0867d0d8e177436f86cb065218542ef82290d42064c3578c5d26023fbc019826f043a0c147d987670fa608c41b247d39d6612bc75c4027804e33843e98f17095e3c4a3e9c7d3112707e40fe8eac8fa7044c09187d3112635e40c48e5291270efc1bf8f728fa738a42578e1a8ca7347467484af1a290a0e33e86a1027a1a7c11486af034a05b40b5806500a603143648fc118ba17742ef85e30bca170c36f80891fde130c264837924da0a0c0d987d287ff0ffc329889299c7495477c4ce19a4a367c0c48d9a932f141c4cb4759843a0cb4862875910593316a6e86e0995b0f4c2494c9f8936455ca744c95828e41ac7d9918d1ef9322627790de990b138c4c1463b8c021f343c1840b299618ea463c34b21391ca6340856f252d0a9634082a483871834a9241c1867247aa025c041118d000e3f787130e0a1ca40e181c10096000a641c5ef0bce117263fc52309460ddc0b88371085131f606292f708aa4f4a1e8c04707a251ba63bc5850f1d31ae93892be98bb04f427c4c5990ce0afa5eec18517b906be2b68591287a007c0d791c6989f34d471881871bad31362718fb1295127fe24b8693237d269600d89a493fb040c6f98183030e34f24dece8b080e33d2233c467133126ee29f8e588aef11bc2bb49b98a7e37324dbc0c700dd26be2c2929e85cf010c02282e6934b006414445d98bb2267e3e085448b5f16bc5914997828e47948fc4989872645d24bdc045041201ba4bcc6771f3e3b424b6cfb129ed25860d781d0929b09cc1fec33107f90c3610e830c9277188430f861b13fd24de241848100dd248e50a846913f9201613a821d100915de2348994846b08d42bb82be806700cc8ff8ae8806700cc55d846d156924667248e590c72398a45bc46f15f5221e2d689229017008401182888b6f15dc1e185b69003545415c43098d0209e41a08e7c857f0afc4bc8309137620044d786b78686208a324c5c90c921adc27d430986122692400c027137a26944e08989057e25e428384990b6a1eec27d85d129f251a44dd4309804e26f47dd8308857f009c4de82bf13762004339832f198a1af2400c2bf1376143c4d24751a48a1e3c6024445828e3fa215fc027137a0afc194834312f23e6c4d242bf857e10ec4c442bf904626e44d7846f0a2626bc4dc8027057e26f2122c27b0399062e23782be80bb494c48c4027929a062c4b68245132e027c01389b70ad6076c4d286910d5620044bc84450932202a013c245031642743a8834b00ba009a122c18b12da09142949301134a22dc4d7480183b6189c1108275229e20123a8d09d03160d2c0c5896d1002166c98089a50ea226ba400c78f031625b44cb805d013e1cf46b582ed12c209e4443473d815602a400d806503c5009e4cb809f12da009c4dc826504b23b646b482c5015602a47058019255d01760c5896d132e027c358873d136e15bc40093ff137209942de825900ba382c6b491530152392406281831ce520060c5896d048a1ac410381e300ba006c0558d33020e267c29389af134a066c6a6813b088a0a2c180402793720994013473d8b26076c8c78d5b22a602ac0548e3f0032018c062810f1cd6060c6ff418b9372253412c82650e7a0d244bc818b13760cbc8f78ee128b6383c1a385ad0f571a0417b869e83170d244bc867d0f56265c2cd9301134a26bc0c58147033614147248e730fab054c36547ab929a088421891a3013e1cec6b48f99015602a4400801b00ca25840e682f728191cf63d5894c8b330d24371424594ea26dc3688c4d0dc63fdc4d789b9129a265c2cc8259127625e41a4896d013e1a440ed82450e7a1f548108937133d24ee12c90e31349210e13b82f723fa547491945998b3225e4197832b137653544b045998da20ca418f894d12da269453a8599136e267c49d869112f511164b08843088a12544484c4da14626e2621c54721021b0a4bdc1db20aa265a45bc2c30f561d441a547ab9372099445b4751933e1a4c24d8107088a48d43a887ab233d24ee2cd89bc926f26f4980894d132e26942cc89791083126428145998a4e29d44db894d137225ec4b6826503b6096475f84ef111911164b0833f129a11144dd8823135e26e41328f9d1b4e066c12c84e582aa39ca222c279067e2534421889110da11140a0818d11d649ac4b688850946267ca8b8107278a26dc0ed8dfe888b210c4488279067e21b43408599133e139424f8349108219cc222893b1311111649b89af0a3a13bc29394e10d3a157422284dc926f47bc8f14599867e25342cc9159135d16662cd899727420f9404f896d020e3f12184d20d1299062e4cf89a5093625344d781470442) (ReplayFast.packedGroup 6 0x36d60bc8d89a42e349e5ed8d271a7e061c6f14d63a4b63edc1368fb71d0a14bc92d8e451b12148c0b6867d0d8a38dc7458e6b1d3236d46b14e8b8c661ac475a4e6ba4b63edc7428d890a4619f471b816d1cd536166c28f009b13496c7db8e851b12009c33e81791c6e474c39b8d3d189d3626593925b1f6e3a14722946b24b205e48e98f5b0d621cdc93f8e7712323bf431c81851b113a161ec84929bcb39dc6f289189d0719b434f829f222939fe12c936a9cd7313c31c8bdb1a22349c34d835d1c9539162b7856d1c422eca71bc72d026626dc98783dd176537ce6278def97b60d747064de5830a360a6a0c03d19ca34247798ed91c9207cc67448a59eb622944914d27830a060c6994c4f989e35040c281831a4d35066a081891bc934f6a328d4f0a1234f26efc3431c5535967038e4503123592063c0c7001d1cc63988e9e9b5f39e471e88bf1cd639a41d98dac9a8f37bc6a381891c6d34a66948ef893fb36bc72447318e62397239bcddf13fa1cdc6f94e7d8b7a01ba73bcfd91ce539be1ac8ed4831b49ac0c64e658cd60b926ecc6391bb1398e14583469cbf0fac2914e57885e499c1f583d510660dbc22c4e538696393c6028277038e436203ec07d0131146e2f2851a9c9f0cfc1a58c0504ee529a723d3a72355390e9d384249c7f10bc00e83ef229138d607282a9039a19b4719c023094538c6212817119cd38ae12e927c8ea31d441a34e1d80763872212c5df0bde109215bc5df0bde10b2122cfe7048a0ada454c6690cce22a2711c8e51fcd37b601f803b1bd9377e4fe8dde9c130f541b8934a9b7b36f47558e451da60ecc75e4dbb835a21fa6b3cd671b7618e4702ce090306391a6ffcfb724b136466c08428996332c421744538152114a4dbc1331b21084e10989b699074b6c6414d918d624c7a385c70b1b210ec61e783b09bf33bac1ae8e869be3084c8bf42b1a61e0ac40a6418d831a078a6cbc3f108b9358e7218d971ac5379e12e82591279377612c89229bb751942368d429bb33a0c772835d1e1536d60cd94649b4717fc958867521ed33d600d8db499cb00ac017802919c933be6778cf49b2336446ca811d1b45375e776835d1e1d33be05e8cee99eb33bc06080b919e9372600e93ea9b8f0c6c336428983660b641444dbb9cbe060c7154cb187b22f2a609ccb118260afa129c2531ce136de149800284830ee41204db5803e0532454c0f3115135de2b890ee9acf395c0c18e229a7334e40c38dda8b5f00ec2d749618306393a385c1211aed094e6b38e08814301cc01486f701421c0c129808c867b25840e885730cd9028619e870b014116be01f803d1bf108162d78b20808b0114102806e9b670314a8c4db19ce635a40c38e0a9b5f39cc0c18e0a9b4335d474481871c31367e2f386e09b23048c09081191bcd354e6a98ec2936f01044db4d53878e4eaa329cd791ae2364411a8d5288a7114c3294d9d9ce63b846cdc3591db136666cc8f5f077a3d3a6ccc3c707723d5a6cbc1891c09356e34082fd0d45341e42494d899df33bc05b80bf1a0d33be67780bb1cdd337e6ad8d41015e33ba66dccdf1b2e02ec05a8cda9b2f33d40578d4699bf02dc05f80b119bd34861678d209acf061c6b34d939b06061c7124d77824e046c6cb4d6b8082030c0374d5b816e02c466e4d4ba9b2352c2974d558342068c0374d518a7a3be26a7c25d04b225223a9c7530f79310e2858c4297972f2c2494d4d8bc217cc2154d4b8c6641da6a1c25d04b2251269eca911a6f09644a14d31849e34c269ace591d32060c7124d31a26e34be1ad83571cf134a678a835d1d3115fe2bf86169a0704846814d219a4236740c38d9292474b1c49189f09a4b061c6ee4d2383ee3dca682c0451a09346e24d939e9a2702cc05c8cda8213036c0844d119c5e061c6c84d0591ca00940d68fd09a07049408c8df09a03046c0948d98904f097412c882699fb3a8c1ad8f2e99f7033c24943ab8e1e0eaa67bc67f1ee933c609e933099d30efc99d4ce78bbe17bc2144305860a043a670ce771ce20d5c73f4c858fc61a0418245878b0e0e42635c0cb2a312fe67eb805a97bb2f745fc81ff03e23b125fccbdd1d7607d476b4bdd83e608040fe8ec0970b3b1c0f88ed8947304cc47b49d3840250ea482c27f1191228624c89d29133008c9e746539bb238cc0c38d3688a7114c0c281831a510c16263931c859f0b3c5ee81831a610b3e71d8bdd1a9508a69fa866c804f009c28f82288507194c1418d1d08023452114c67d004e1b1c2ee86df0aa21a8434e82150b5a04ec17585df0d5e149c63585530dc21b2c7e493710b36064ca6a81a302d2054c1a1830104da228498a82d30b5602a45c2830504510a0e20184051e9508a611482cf05063be2167c895152222644b8871f130908a651c89eb156a4e9458040278cfa1abc114802702760b3c3638fc90d9617742ef85e30bca18540b486df0dc247842c78623034a0224342834300ca014c069879103a60c0433682d3170a06d4466830511622a443e9cd691c9206247054305860a194e7a38d19080e3d6a182cce10806100468e42cf860a009c09d82290cfa1abc0d291e10a42059c0b5816d00ce019406980c50d923f042ee85df0bc6179436f86e10112163c329869d22aa1f4c1a482cf24460b4c0e985ab07fe3f744588bf91d6e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22aa47dca1926d122ae6988e76802301f439888ab0aa2004434c930b0d6223ec6718bab069603bc9e8931499c701f4398930b0aa2152400888ab11f60604858834a91f714a48a98da0915701f42a4855103021544398852922a64c2c1898da08b7b4c2c6d040118e624c2c03e85510a5200448a986dd1b41004603e85510a92060439886e1062638dc03e85490aa2060403e85510022399c66340118e621b8418986b101de1a7c1328010895b0a0c66d8ae70b7a03c425683bf1a3a3d4c2308d8a8b7b3a3c2568e9e802301f43988dc909ea153c2a4814d1c7e4fe42a89501002214a42d6930b01ae22ac2de828311f622764c58981113a260a5eec13f09f101f603e83d909f204fc7db8c5d24b61cc49c68bdd04da0584398930b19b92f7603e8fb71d0a1cc48af83d918ba4e3492d84f9027e09b498588fb24fa36c46a08e0c8e531ca41a34923862e3aa2078cd79030e386a03ec0f10e6201f41ee84f918ba1a6c9858f6d02ba4bbc66e48fb84ba36c20e9cd29124609646d840f180fa1a5439886b107ba13e45f980ef18ba496c34d930b0a5e51ac31980f12322074c0b088fb2a023db466e48fb8c661a5434d83dd0d620c7442988fb1c8e2f742e141d387ba10bc93381d31b9220ca078d46b00fa1a5439886b107ba13e45f980ef18ba3edc92d869b261603c40b0870704da220447d950119bb44dc6978db091f71a5435880ef06360d2493b88b1a78a128a078d46b0a5e18cc03e86950e621ac41ee84f917e603bc62e930b03a637240789501266e3db44588283152236c2458c2831161074e189818081e31a542b685b901de540407840b58176030405a8cdc81e314bc6e4808523621c5203ec73101e2057c7db925b00fa46440788dff0e6214bc0e986810cfa1a6480d815d1a7249f412e8e771aa2091652f913683a718cc34f813f11ee4bbc22e407d8e6203c47db807c81e337fc39886b11c8a4644a3586dd1a92496c7db8eab030214bc0e98dc91b2635f434c867f0d023edc92d845d079e0764078826b1ff6338a0e9c6b111f60c741328d7d0bf2391c22e861311ee04fc12281d319c7338c1ff82bf19fa3612755c161062610ac2178e430c2a1f941a3868106993aa614f83469c8b39147db925b28d61b746ff87310a5e0604291867d0d9241442f1813f11ee35f422e434d869a1a7a722d46b0e620c4c7db925b0dba1ac42978d931c6f1a0433e83469b271a7c043813f11ee11749c49501176603ba573cd931d3128e60328300909319f436481610d8d194e14183ff15ce194a398c731147214a42a8854f0a92212435884f51c863aa490b8e450d2a38dc4934e459c8636247224ea9a62e349a722c42f02fa0e34735802127bd38de072842f02fa0a9c3368d9f86e2128a00bc699268e0a8c49384a305fa005c4554d898cfe184c91780e50e861a7a5eec613280e06ba424ca3909ee13d439893710a92153c2a886b117ba1cb48ca92fb004203ac50c838d084a212471b4bdd947215442948d8917b9366621786151f9210ac1f6838c97bb28e42a4855102f128e67db8a391b020f6427c8c5d08964c2409f925b04da37ca51ccfb724b2496c1358a390d361a646cf8d1e94733edc92d873117ba4bbc29792590c660fac51c4bdd8e62457c92d8fb704d6391492c83f70d6214bca3586331d5211540528eb5003a006c00c861309464f5c5ee813927be13e434083dd0d3d2f766778e450d6205dc3858e4f068e1d5418781e324ee16bc68c89191b322f72754c3eb1f6e496c92c8a3988ba28e46934e4b970238ac6a3cd471e0135061ae8e9e90f719cc43d4d0d9a82097c1ae8d0d1e2633a47254d419a823b0a71bd317232a1d546cd4bd7a5ce2f5a689c0bd1a25366e1a3817a97bb2f742044d31a26e34c46cd4d479d86165c77a4d3b82de10ba696c5dd292133f631c8cfc9a4b351c69681851a4934b669d81831a591cc671b85510e6215240bd93170a5236240be4ea59d3e3bf41ad8f289c6f496c7db826d1c6d3a4634f80e5054538de7db8e8524b2496c3988e910cfa38dc2978ea907ba13e409c817723a63a92754cfb71d0a496468f4e918e623edc74292590a462c9c7484ea798ba009c1ee8db58a4636d2752cc83136e349a720cd5f1c8206247014ea386b23c5a748cd390d363ca46978efc819b033480d8057001d3966007805704d538be36e85f89b07360c72c81891c491d963b28e5c9b3b34c46ce4d9f936e46e46cf4d1f9cee24640c18d3513fa18e47174d199a12347c31c8d189d1b43247284dd58d6242747ea85ab061e4ce41444dcd9b82375431c8dcc931f06146ba44ad931e12b45f4850f1d222c625f4cb1115862a042ea8b1c8e632fa40b9826517d204e439883d9289d1cc65f48e8d0aa213d4358873117563512398c6b1262e05bc74b82830e6227f412e898f930a143c4c74e9782724fe41c891610042286415381009d1b2fa409c86b124b613e472283dd1a8a36d2735c681055a1a7a6dacb271a7334e47ad4d458cfa0d144934d399dfa18e47b44d2b9a8a34e40c281831a551b3e06686cf001d358e77e8c2f9b8212bc7794be984ca358c2a4854f0aa214a43588179242e36d43968e6b1bca49e45f48c47030a30ba735c4f50a9e15443588e6b1d2e18e474691449d2f39ac7458e8da5be49e2745d14d123139ae73b8c5124f1) (ReplayFast.packedGroup 6 0x16f41598ea709ea068c00b80450d2a25ec49388a31a0e3994a6c41df82e214743288616808b1a7c33f945d0451003e0088ff7048a003c02281330022098c0889307242e077c35886df0bce49e4132857f9cee24646f28e8b0c7215fa22ecacf0656292a131c00f02d60916131800f048a0114099811100324fa2122c24504c70114099800f00221ac47fb86df02224c1c2ee85e7004203b4075927129e22864340936927c220048ca85991b3509160228133001e00443588ff70dbe04442ee85e701da03aca78927924e2286434c945d058213d4496856302d234e47ae82451e023c6c1ab8f2a848b18e46174099a3a638e404c404584ca011400780111fee485c12283d903be094c7fb80cf091a106490b826302ba35bc75040f19d4203c47b384af1ba5098e39b8d21095e34aa122c0111fee003c90b80451a4e2b9c0ae869b19b9077e20e80b4808b003c065804504c6077a022c011027a003c065816924b205440ef86df09ea11742f680450cc20b9419294d883bf003c065801102a23fdc5a9925909ea077c2ad82450fa521260ae8d9c90030f642ad925c8fe33edc06785628e7f0f648fb45d382c236721e1c0b901763be2007c0110d623fdc36f85ed0bce003c34083c3246653644288279064a03bc2e98d9f0c2d174e007868100221b7c2f386b1078648cc2e994d90bda09e419280ef21f2214417e869b0bba1cfc71991d48e7f1a6c1ea916128ba0a8491745d38022003c1e1923310a653621e1c0110dbe179c0078681136e3fdc35883c30c2e174c054c2f7015230122e9c0110dc6003c19f834a81530a941b880a887cf126439f43c3801e004419f86e307860bdc1a543c3801e0044340869f07ba0cfc34086df0bce17743718a751a0e393c7299161259109161f38d42801f099400740a9a6d2487c2e9400f80221b7c054800f1fee185c2de8245082a0602122c0110dbe02a4007843b1fee185c1ea85bd2496147427c813f21460912054c0111fee1b7c0078617078602a45f2924a815302a428e8fb681533fdc05446178bd6177469684290aaa194a1e1c0111fee1b7c00785bd0bba1b8c30b841529e20f0c0bc46178022185c7fb86df001e16f492581611a4d1cc66898cde8ca73edc6c046178d6204cc088802101da03ac47d45bd8bd617742de8fb719e236422dec5570ab6492a007c265001d02d62aa8488801f16f430b869b016a004400793071fee05848a98cdc8b7b003c00886df016a1b8c2ee94f10b79185e00780110dbe177442480b50022003c9838ff70c2e454c291855515cd185e05a80110dc6003c2dec18107870c4c1a343b187860ef47a140b5816a0f7462e8557001e004436f85ad1fee0acc09e85dd14ea054c0d188d707624a7c14183ff11390ec62e0943d002a355205ac0111fee003c9b082b3004e1b8c36f85e70bba29d41d886b102a6055469c8dff0a6e13d42de867f28ba02d477b89510a1e353a05acd19016a37341f380731a8612bc6af45bd9a321a7c30b8cf72586194a007c265001d15fe0c28d8c848304840938dc2801f00447fb800f0cfa1a54160824102f2155448c8e771a3e06143f88d8e858312246da4241801e19fca2e869504ca08a60088ff716a60acc53a83b11d4e346448c85370aae01d469c80b51eb9003e00886df0bce3fdc120800f136e3fb4167400f848205e4007855500221b7c2f382290d3626dc68f4229848205e400785550a3e00440bb86df0bce1b8c358869f136e08a40088a750dbe17747fb857f0b7908a6114830f068d003e6a48fb705824e4c7b6800e858300447fb848924b6090437187310d3639dc1608d668e6309040088ff71f6e1a7c1ee84f9026616f60548d268483004436f85e70bba29d47fb83b10dc61ac41598b531bfe14dc27a8557034626dc22e85bd0d3634e468c891900ea185c6c180b59a3202d4202808f0e121e5c12083e708e9185e34d916128ba4c5489945bd802237fc0d1845d0aae1b7c2f389b71fee2d4c159813d14ea1a7c46b85ad050616f4548889c8b7b36fc6b284af1c810b3e1678e608aff035c7b180ab003650f2256c5911ec5117627b84f51cb107967028e7080231cc4008815703ca1cc4008815b01c604e4080845d0ca213e41ec842e88bb153c27a842f1c7e390c3f2885102990dde3288fb71b0210ba042c6b10dba02120f2c7310022055c39881e500fe454c29482a99f6e02920f2c0110e62038c09c81010d021ac40f286330a52496c7db84f91d0a23dc1ee8c8308ba0ddc74841e5855215cc2b780110e62038c09c810102b215b433484ad05fa07943a1869b25b64e9c0ad852f0a9e22aa256c68110021a7a154c73100221ac4297854f0552005c132939885530044398814f0d6216f4297854f0dba038c09c81010d020564671815b26161a7c2d682a90572218c3358279010a37242bf8617263216e429b84ac99e710142008cf285531a0407182a9041e19b471a837727a2160489845bd80221cc40a785bc99c7056c0ac8f9c9757544c74048ab8506459c9048b2a810b19b418d8084819b3a7c6d684af1d1d01f6706835d1b61004645586990d3601f42948011242e1cc427b84f50a9e154498580cd15cf39dc6888db10c722b9a455c73100fa00440ae855111561a549858529242e13dc27a80cd19b922ae398807d0a9e00440ae855104ca)) (q (ReplayFast.packedGroup 6 0xd2a13ec0a1002a53c42f185dd04fa4c9438a84c908bd09f6a7885e30bba01f496a86af0d3209f422c828908bd09f603e94f125aa1abc34c84c3099209f438a40a1802a1a643fe94f10bc6177496a86af0d3613cc278928b0926019406480a103a719b41a68e8305a23682050c4c3098a49ea00ac01502de00540b28cc7002a02840b2815903a6005c122c07d09e2130c1228b27115636d2122cd3b1a9a205412240a1802a028432e85df274e1a7c7c48e8502de32c2050c01502de00540b2815903a6028498085bd002e005435881d300fa05940ac84c3102a39ac1a387371bbe313a050c1d3002a05940ac80a1002d074e00a807d054d028600a816502b2132c299844b1be501f635792d51a8901162998a62802b01140ae804502d2028432980a100fa01140b480150d5e4b5482891d30d72349c93f8f331bb63baa050c07d008a05a43fe946d24fa097477f407d808a057402284cb02d24bbc6934045808a005403e8b2703a63c5c05081530731028677e8f1703fa37440918d1d086239740508179264a116c266876481433bf405c8f5b0992132c7a98e29007e0ee405081831b164c9474f41d3802a011403e8b27114901f600a86af25aa53c433e85dd0bc601f40e986b908b24c94144c4c504fb09f40bc41d380fa19f4a7892d50d5e005426184c90e2a074c13ec0ef085654020e9d4f100fa0054264871503674c940bc407da9e2177403e86df068602ce1a88f3a80fb53c42ee867d002a4b543578045099614cc7f780270dc20c3c0bc80ef2a02074a022c015085e353472184f30ffa011426584c700fa0d1c04380a98d2a098a043cda525a501f634080a925a5011602281530ffa4c943b28e2b0fa5011600a842f24ce35349258e4309e201141598833098605e46e48313062e49dc73b83771ddd011600a842f249605e4022867f0d2a4da46e483130dc201462998262808b005472184f11c7e35340bc80ef029a0c4c30b401589e613c4194928b03660114067927319f649740ae809508620054052807d00a201bc0f68017099a235c48f80b280fb132c46b8736802b06cc278804524ba33ec20892730746025420f815d019e13cc945869f12f6414c03e833f002a4a7c2e181ed25de470c35983a3010e005c26688fb0bce118a043c43109e613c426488d70165005646e8015279d01f61a38087008201f2043c06f11ca2f9a03ec0430e5e1cda022c1b309e64a2c32984f3251605e403e847f008a1a0413d814b0626029479d84cb1b41011603e930108fe2004279928b02f213c4022814b08560c4c26380a51b41011623f869f10024a2c1588dc9041e3b3c9b485e10f1e03bc15e8277029a4be4022807f1b4101f6279928b02f206cc03e8681068e0c64189827d0bd6021a13ec27d1a5a021e370808684fb19fc92786950cb620040ec841726d217e40118087213a21fc066ce4b1e71021e2998f3a80fb16f4279928b02f20214043807c810b20040bc842b0626131c6d0407d8d3e16f440084f325160a2435880851a5a1b8493f807d01990216279928b02f213c4400869f0b7a06cc9c1827d0986132c0428da0851313cc945817919ea1a7c278849100a616f40d9853304fa2374a8a8347057a301497c80451b4109f66e4869f266e487c30c83ad068e0af4602827d10dd06ce279928b08ca13c427086af1f924b543fe94f120a219f467d8493091217747b180c926021ae41d485ab09963fbc0d9834502f203bc1448d5d1a7a1fc20d9c1b304fe300a47dc4f311f5240e2cb8b8091f7010c96984c711e923de35783468f1f1e3c1a3479185fa1ff41a341e789863fbc98a8791134a079a1cccd411df902ce1cc8dd11e2e3bf46c58f5301663d2a46bce2b185d0e6601f80391af502ce09180b3073122ae6698814913b00fc70e48158d2a205215ac5e90be6118a153c7e3098e1a0415a82a70cda334c5e7927c902b49dc15389268bc317842f9842c90034e9c15b47f192a625b4a32472f8e5e248428789028f1f0f64249861517951ae68288fc929e21ff42ee85e308be118c93283a91ec5194e593946c8c2f017c77745bd81923602256c5ef0bce117a215c6b323bd0dde6ec8dd685830b042838515141d0b06504850f142d0ace9f6924b0bc2395a13dd15f068d098e7ae92511dfd094e7e483d51b325172119cdf91e1908be35c8cf3137908a612c825d128d077e117823319d902d694881eb04f60ae2022c31b069d00468178640801f00447fb800e802f090c750400f84ca003c02281710d62003c00886df0bce01140b78163242e1fc41318653002e3672022c0110dbe003c02281df016a003c00886df0bce1ac40b3817302b64c5c2f685dd14ea347c34d869501ca249c45194d91a0e09dc8fe84a305ca008c40a878e808b003c1148011262e01148a986df0bba0564a78825312a2353c2878ea484c7003c98b81390022158c27c83dd15cd08a6022800f262e004436f85e70bd6177409c86b102fa08a42158d2d06ee0f642438017048a1a544bd8927054e0cfc17294d8848b39ac6c493df00420e32114c04500221b7c2f3800f0d6205f42ee8a75045204e41ee86951d2e13e44938563056a12b42464229808a004436f85e7001e1ac40be85dd29e24c5c73582c1124e158c34c8be51bde0792022c00f029e004436f800f262e179c2f681390d62) (ReplayFast.packedGroup 6 0x2062ff906c802b099400a405faa1e148a00ac01500be05b40408161186e31440c18c248103017c0408bb3002a05b41ec8cb3005e4e9c2f385ef096e132c1d7817324f60fdc6468cd918a2303c65d80bd18ae0ec40908240810300540b0801500be2fcc1ee8f8912f615b42f385790d3605cc0ba8c9918e6318c61b8c0f215e0eca02fc01502da00540b081870d2a017c00a84cb01021a6c27985230d5e0b9c119405f80be020474280c9030e1a6c6f9405f8102061c34d8d3513fa017c04383431bba4c041a84087802a148c040c1870d2a13cc0e980870102061c00a81610d3613cc0258df2810300540438415030e0f7492f817302c2103c20d86950d36083c104924f014608f426684cb06f202049c38088847b31d461c8c11193631945e783b28103110404083788147061c043801502e614840b0841b1a4e493c02b8695062e111c26f86650cd611045f388c9068d021e05181870d2a0f7400a8521048a170c11e84cb19ae131c27980870e524b4a11ec01502e6061c34d870b048a05d4677816101460fdc69a801713fa1324152823d1cf233e471e8e951bda07f499683b921950a961ee80170992130c2e186950d363a3485b8fef05b20a9429942d9a0a618c416c9068854b18bc7278dd4848b061c00a824509961a5426382090a4213cc66b82e7010e4b4c9228346848b00540b08d27030e0824107801502ea05840b980a30d3634a400b84c91b5e1414107892f041201941229337003a0292122c5af0e1634320d9c14707cd028e0c3869509e6074c0c384f30d361a542e080150146184c20a85910096314c18c84c31fde0a948b540a3802a05840ba81730c26061c2dc85c10d2a1a6c27983dd01460c1402184c709961334037824501ae090c66b84c709e60b9c96988fb10be020431a81b28487132c121430587ee1a6c18783051a4d0c3e385823d1d3239cc6d68e7919f238f46fb8ba903fa00ec3818ce90e223a3c97f8924860b184c182842907de02aa182c4131d1a005c25d85330d621b7472340a3802a05d430981870b8215d434a84f307ba0fac2148585070a0c1402184cb099a01bc22c845b014617a447d4305802a05840ba8173030e1a6c69383051b5a39e467c8e69117e36dc6fb4305830e4c0400a81610d2a13cc1ee804100de028c7468017098642dc020845111ea0c441aa4243860a1b8a0e9c4cb19ae0c520c3c01502da061c26581d31d41090601f86f5009e1dcc3bf830e83a700541218187099a132c1208e850912032415a81d320a2148a120c4f1002a090c92f8187099a132c0b984b707ee10547aa82411ed63bfc1d88398848304841208c1103a50e660ff80bd007e339492486f30dea1c0c3bc8773061e345412e91fa861f0db4926839a848700540b0830e830f00540b081871cee005c18b8bda830f0054278830f0486060c0c38d3f0b7a032418b844d092630d420d8eb48487378c0c28243062e34ca1bcc4c7099a0de447d422784b2089a1bbd2d501090cce659837b24ba0adc24443199c5a3a8218bc44b0b790c561738f3a861f347c2658262860b1ac409982e7a4e20c12160d3a7066502561dc8094821b04347d640b5a31e02d2159c50711410ac616a8bf8855714344bc42a78a16111214fc6010e390a263479054850f0cfc4364285990612b2084c119021109f60908d00837f07bc0df424587da524a0f3c2031b7506ce173844e81e3181c8ae40cd867e23ba006c3d90019028605b8408812b02ec230407d8cea145a028c6b3050901162fb8286802b13cc27880150d361a64022807d176634e46da872f00a205a40ae809705f603349698d1e80a301f402280150d3601446da83eb176613c41598d4d048a4fb421388ad0e2a248c0d94051802a1a6c03e8d391766011427984f11b6a02540b4921702ba025c028857f114e1ac426488ad27fe3aa45c08ddf1a8d025603e80150d3601146da8bb30d3213cc278924b085e353404a86df0dc2130c45693150f960a7c1878d772695025600a869b00a201f602280150d3613cc278928b00fa033c67d925d114e486c06680a119a21cbc5c0816f02ba025490484cd115103363598cd30e5e01bc0b7815d05fa366a050c045002a13c403e925d19f613cc94581d30142057400b40a1889222b491e83151d5101f6022807d100202165938cd080fb13cc94580150d3201f43589301091216f492780f1002a1ac40e98831002a4c0402286990d3613c40bc808519ea372405086df14ea21fc16083ad170209646a340a18d62074c34c869b09860d346d0407d802a1a6403e82ad124e1acc47b407d80fa0114279928b002a13c405086b319a62c9c0bc847f05620bf447b40a1808a02847b380cd164d074e34c84f329de0b4496940cd89e64a2c022817909e201f423f80150e5e01bc453869b24361a643c8842b0626131406640a1808a0054279928b115a248c0bc407d89e64a2c00a8699091216f492780a100fa03c6156892680fb00540508699010a01f2050c53319ad01f600a86990d3613c40e984c70a6605e46e48cf50d321a6c07882ab2695011600a86990ffa3f247d294f10bc6177403e92d50d5e1a6c27880a104fa05a48e9815d0afe163c26184c9115a0de42d28715053e01141a181e70dc109f600a869b014253c42ee92d50d5e1a6413e805106861b7c37084c3262a))) (q (q (ReplayFast.packedGroup 6 0xdec6238bbd045e311404a8bd8852f1974350866f052e056c2b342978d821ca433782af0a6e15bc2b9865d0d3a0854002c72b05ee4b3c8dd86550ca61dcc38e80050cba1a743618cb3005e15bc2b886f9052e1ec425b93350f1e0d6c5eb917f19191e3e6248c1517723112395c65d0d3a04dc3f1810100321caa3b9cc41185a060c60d4765a2c625fc4b3472b97ae3e2405247298cde32cc1bd8e3102ae1ca417b80fd009a46ec5eb47298fc6474c5eb471d98c607bc6394715988204a4650470b841a475236eccb3194212ac60042978d8632cc01782968cab307c32a4297a8660a5c62446c399660efc1e08cbc852f32cc01786f528661c0465e8c31052e2f1a360c5670d7305cc337ccb306f63e42107c20f1c41198e10782b88cb7312c61981831841196665c8bec8cab312408f8c148ca700f401d8c168c93485c5eb4639a2ce42bc15f463589a22142228c45117090c76359831d1c5d10ae2158e5a8bf31cdc69584011a4914e67948f270a723c921dbc3b7078232d22f4d3390e5517862018256802b005400742e18222045400f80eb05c11766277920289b319f43ca80330d41118626c85d90cd6233a13ec27d08c1176632f84d888c3340c230811f1b29170e06d8bfa8b7b18e423d4591878a11d485a85908b7707fca2645b78b7233da2d7c5bb1cf916461e284ec8b03379ca13457f80ca301a2bcc46f17dd15de8be899e83cb079487543878cfe16fc1c3454395222632299c2511341145e59c82ab17590e962b5862712610786a24930d074a07820d7c67f035d0f7e337864101160f7ca6d44df8d0228f2188c68106210e8631883a10b761692266c2211cfd0c4618886a0895b206c40c92a910f1124ea4193bc86670484199441b88363382248c5e7295e118a245c65f0d3d103e2078e868837106c782835d1dbd118613e8d031b5111460f981fd1d85113e01486f90e26398ca0f444d99660dec673444983fa07fc7834447981a2ff451c8492888b214c6e48e22835f22640d7442b937638f2174c2e905f5109e021813105f6045220fcf292a063bf220dc35b1cdd103e20789611bc1105e34b866c882703ac16d8116861f0c3c73d44119e5a0d6c77f440f8306385a204c9870aee26c21c7c6a50d4219fc94e41cf87220e3c03681ce880f12bc6e743ef8b02071ca5143ed8d024a5a0d8c20703610f9e6688ccb0a7631421d9c22b0c6d0ec630e83af8d1651ea1d6c677281d0a967ce82a487471874a55439988de144c626439584ee0bdca5391fc86af097419b836485bb0b7445a431185fe0c42199c1fb0b6d0c560ff86f8861f39d41ab8e6c85bb1b0474e85391d310a9616e82a5062a0c3c5b68ba71746187481c881d0f9a2e9c4d98a5f187a1a048bb4315867649f2187c5311d4214ec7b243058a623d8216ec5311ecd0b661a78f3a854b14c479642938a2a0c3a12bc2930462255a12accb3080e10045e2424387720efc79f40d187b2122a02fc91706fe2382019c05f00664b5402f817302da0584290817501a108f634d8cc681a300cc659856d002a03440cbcb9906fe2c92068c0330cce017c2b686630cba0d1419e8343196600bc27892e10bce19a42b78571002a0ca4270831501a24c0436f8265047a0eb42658cef183a331c34d8c130287318c66c81fb032e16da02fc143006613c400a832909c20cfc16c805f25c217bc2ef93010666543c042405f828600cc2f384e106520054278833f0cce198c32e82d925c217bc33485df02e605840ba805f047b4c0436f8d810b7a132c02988c08287005419482a51746050c57441e5a1264d9a0f0c1e10049074e1f18f848383204c3b79460830f0b74a88403384ca061c019823d068600545d183292602074a0c3c033047a00545749301169e2e0c24c85031429050e7e18b82806700cc1a18033047a00542709301030e4c440cd81431726295428a8a990381061e980819b02862e4c28a94e71ecd050e0cd901d16b6288417a87b9200a48c44e14033847a0a943588d450cfa4c0400a84e10486050c7f7826f0066061c5a38a0d065243ac3af900521ea3c6491891271309061e194830480672b7c56685072096066c83587c10a86457c0194143804e19f498084b7030e29d4a6c850502c20b0c0a18659141a079412889a88287230c56f8acd113e27940cd81e50ee238ec6d58df504aa095c1ca814302322fea182c50703650a9619484e1060a005427082a486f3066c1bc43859d26523c40c8fe486f314542a286ed24590d5636186490d790c5e346865486230bf403742e791760bd2120d17d0f8108f600a832909c208f41a182e6847b090400a84e1047a0d1400a832909c20c4418ac31515be2c6c5c185130336176218ac3151f3627045604315a8ea2ba2188cafb172a2ce4a0a8a6c861f144c59b423d865208f2120c015065213848af824105cf0cfc16cc2d905ce0c144d88a5d250a2852182c51515e90b9e5d2904517290b665db8ba31726066c28385450dda16d2120d15f002a0ca4270823d85b2090416c8673047a2b7c5578b82847b1264173921315d2066c11e42e7974a485457d42d997460a9657c92151725091617d91248483143c28a8b8283a726c45a781d3170508f65798ae8846718244a641d38c1a3d120c3d4e30d8d031e02080c681473d9c7ae853d1d41021e2ff903317c1) (ReplayFast.packedGroup 6 0x27ea0f2c25906cd065e0cb919b140d077e5be8ab30936426497141c5963e11a45a541b5838a06d20cbcb1108d22d020b8c3c70b7905be2848578828718ac0f240fd8bb21362079c32d047103462a780d081e3197c70440cf8a2240ac814864507c6193ca3e84fa819b19dc07840c38c120ff204cc3b905c5024634080cc810b039c63f405f8cf20a3202cc693058d01560158ce8809b1a4c3fc40138b9e1732005c67712690026097928a800b0024659837b009a177c009805300b2002c002855b1796002c002804d0ab6004c2ef94f100120104021815100bd0136026805480bf1cbc6198c2103122faa026c01319660dec21280090082002c1428047000a15446668cc10cb210044694013800a002c00481670a0a17c4334856d0bbe197406786c902aa0c94009804d17fe3f9c1c5828f110621c4444882b04ea19c419a8b0c809b033c002816b009a002e02a80050cba1a7443080050a6e002c00480470082017c0b1808480bf002c659837b084a00240218047173e194c04c8cb68017002c02ac00900aa0012005c00500122e7c02380430a9a147461186528013030c0028c7b001203cc048805e801303cc04885df0d9a23e4061866901fa002c15c800881fb179c00280c309ea068c2a886df012223e417d834f195d03ce04888f9000a030c09e8557213600140b3816b009a15cc2ef856d0cd23f9c0e880f30cba1b243b2404d8d361b0402640c381864292079c6691fce1134659837b18f2300462d8bc1193a095c64940c3818632cc66884a71995030e32e869d042a02442ef86c9000a19a42b6857302ce23e436e81cd1fa21d92048c005012204f401980c30ab6534a061c65d01861a7c06180051b0e05a407e82112079030e0488005196619a434d88250016033c0b28169057a030c2578c0e819f05b400240c399660dec2128c87192e317c65f8bc90bc2302a04cc6c31965024600281650cdd0216659837b198632ec5e68283012a2fc202fccb306f610942ef865d0d920212026ccb30ada329c66c8bcd046a318a002c2650009002e2b6856f0cba083c34f40098eca329a002c0050e163142002ccb306f6017c00580910132002c00281590272197402684f5018e17c406185ef011200245eb400b809a017c0028cb306f619740058e43056e32049d4869e80f7496c136400b80be0ddc002804d09ee197427a80c70066002c2f7854f09221cfa005c04d0ada001427a856f209e030c02f84f70cba031c29b85df29e215c401991b10016288c2b1822f050a336c29a800f00f632cc0178c5f18160ccc66740c389ea13dc32e86ce812305bc15b404d81860014019804d08860242061c00500be02441ec804d0066352427c8133018632cc1bd82b702ba1d2445440c3809a026602f85df29e22c9c02f8cd08123177c04c805f19660dec212804d29e22ecc668829301210266026800500660f745f984f8809b197402680c30d3e05bc15780fc80f70954a6f8b36809b001402f8571006617bc2b685df00f6153c0618099090e4fcc0ae865d0d3e001427a84270cce19a4079804d059d0266061865d0d3e361c07e856f000a00cc03d84f50bce153c06780991259030e11e800480f7017c00280330bce197403d869f1b0e030c2cd86e12372050c3248178818701ec32e869f1b0e030c0a1c15d01f9030e02f800500f6197434f856309ea00cc0bc86670cd214d414280c3009a109c079407b800a13d496f405f82e6017a019c4ef0065017e32e807b00be050c640869e80bf01ec32e869f000a05c40b0805e82e315b42b7820e80bf01ec00281430ade15c402f80332362002c6598c511986318c6078c37193207e41d592fe8287331c03dc16100f503f6659837b0ada18e203dc00500f615541ec803317b901ee002869b1b0e32cc1bd85ef0bbe15bc2b8805f006646c494681752a1e01ec1b98c55196600bc6288cc3181e30dc5e6812119d101ee94680050d3632cc017837b0ada01ec5d98c1302860246659856d032d017e66a800480170dcc6344005a14a0014337813700164ff417b8091201e136c659837b0bde177c0ab842d02b20a5c333856d07ce017c4488d4b05490246337815b00170244005817d0cde0ab400280910cde1f8c9a08cb306f617bc2ef800b085a04dc14b865d0d3a53c421b8b2701921cda005c0910bbe19bc0b786cd000a033c09b82970cba1a7485d83e7042a10dc1e8800b173e23f43978cb6812319bc0028171055e05cc2f88669064a04dc2ef865d0d3a1b2464093dd191a024463981df046203f43b241df807a32cc0178043008e19541db835b18522ef40ef8906846310dc06488bc812332cc0178ca1185a1c545e08c5b18f2319c1e08231007a241a002c66f055e04dc14b8cb306f615b42ef856f0ae615c4002815901c64ff414582f7259e196c21292d10d9a055c02f8025164e01c465f8c5f1792328c63784030121196e337815b000b19bc14b8cb306f617bc2b685df0ade1c74214800525a205f415687e30cb609543e340058e3a4b5c35c865d0cde0abc34e82150ade15cc002471d8cde0a5c659837b0bbe05c421294f101091c2e646835b194d1b0e25384af18111b06659837b0bbe15cc385407b80f6311c0608c3e8ca732cc2b688db06fe23fa14bc65d0d420a5c2b6856f0cba1a7485d9154876f0edc659422f9966)) (q (ReplayFast.packedGroup 6 0x2be20cbc51d00fa147428f85050932166c0cb8a8116222c0c349810720961edc3a790970596075c4ff84c117d2290c5998393062e4ec49e28c26832f166c0cb89d518c22a2a0cbc7e70f7243d41248197168109263f387b7212e1d3c3dc909109321a4c08381d7098209246308a4b0d021a7443385ad16aa443c1e58b588493273c50f86810796219c50d4239863e058427f41df80be14740ef8527260229d42b294cf049202720efc1df0a3a126411c91cd0b36452c5608b010a0627d212ac32f067228d211cc0830a0a166c339914b16022c3c82585d50f6e2b0484b814513fe29d459841df8a3a14140ef91cd0472092629386df0bda17742b28a7511961ac443582d50d421a949b7867f1ec60cd211cc59b2446452c48785ff04723d143178ab50c9627aa0efc07d0b36452c33984990bfe52cc7498865100e1cec3b487ed13d62bfc835862103bd08e63398499127652cc4078807102640143e6906b0ede44044f58aff03bf0a1497141c58b5a24a204ec809079a4db4808911c80fb166c2938a750aca21aca67810f101200849b6405f8a3e01f40e28b971726147458e805f15c20a7c4d5405f8a3e01f40e28b93172e53dc40e87cd21ea147458e861d00be02742b2846517c626aa04ec4b70c02243448585370a9614945a484691c02500c04e8e991eb206542dd405f90361e7440e87cd172e2e4c300861d0d7e14145b284970d16077c9118a57141e110c33d8e0f0b5a1a9434e82eb0cfe31b402f8b8a83bf2d9440d874f15364ed40eb8a5723d21ecc1a98e18838b01f428e8505038a077c58d860b291619cc4038f7920e6345c82d8b63168e2e3c90d85ad0b7254345c441df838a141411c41c580fa0714571851d163e522c4038fb303be488c52c92931359077e57186730a0a2a748d289ac838b01f428e8b1f2916203c3e68b95038a488c5088a590ade4dca0e2c07d0a3a2c7ca45880f0f9a2e540e281df169653f44d641df8aca2a74339848109060c4452c82ed252a26b20e2c51d163e522c406874f101e1f3487a87831226244429b85050a96077c25b8c89038a2d2c74c8f590c3e20a4700809d032a097a0efca9d16ce075c0838a59067e47a43d9942f1c25017e1bf805f096903de31891811e9a0ea43cd84a107e101f628e851f0a0a01f407b824903be1264086921315f10926124849924264aec560424987c6523a0efd479158503de03e851d0a3e141407b81df16762bf4a0a922314dd077e8a58b39158a17fc1d340f780fa147428f850501ee2cec541835f158903de03e851f22962acc57e94590f7a424c40289c6813716e48b4407d8a3a147c282807d013603dc0ef8b3713ee126430e8259241a207440c9005209213f4124824584ca39ca0efd2bb13ea06ae31594f881ef147c8a5810d028a28842b2862b29420ebc232868916f2200c5d880f716b5043630e8a3281ef043482983a10906447c16982e8813701f428e851f0a0a026c07b8a81166e1fa424c8255103247a4824942881ef1ea434692bb0105026e03e851f0a0a12643f387bb103e452ca7b8083028a095c3468565090612042a1831114d501f628e851f0a0a126403e8b3b167227e433994b30c42203c4038813200a1f34835876f050a50fa03ec51f22962edc03e8a2518c22d7c04d85650906120492b82448137452c28f807d244629bc5db8a2518c22d7c12c86210fce1ee480290b30d6603dc4e382650efa423c5d7809b0cfe313c1db86a081ef28940a4814b01ee07842d685b908ae2eba07bc6010fce1eec1f186bf176a136410c89c680fb147c35f851d0a0a03dc59d8b390ce617fca59880d100e41ac8808b050e9e19cc5418499287e05048f48a4506720bb413881d7200601f45898b3501ea14941d092a5035503de24c851f0d7e14143f387b90f6e1e0c87a874f22962edc55981df14de19ec0eb900316fa2ed407b8b5f1912149490d905307520e848bc848312f6446426e40f788d2172c07b8989175d077e28f914b0fce1edc3a78505067e47a413c814102b6052c7f390f9036e2b2c5d781c705d62acc2b88b7d0d26041c0ef82cd072645d45da81db144915c646683168adf221c9d142558932187495d8a8104aa290a2b6cd4f2849156e19585d6801706ec00545438cf609c424c801328f514463578611035d13d65488d370a85136e3a981d689b315ac31386fc895b42cc3be44918b5a11a430f863e889b0cbc7654443941e09645c94413910a4acc08a84130d4a2864440425f84be50ca002c0050c690c76002831c888300142f44417800a105a21fc00526390fb600283ec886f001498f434d800a0d32213c0051d2110960028c8485630014158405b800a016a1fec00512110f9e002892687a300143ef43b7800a163a1d5c0050b190e2e002922086ef00147e94373800a22b219ac005087d0cce00292d2862f001442842fb800a4c42171c005088103be00280ee8543001415042c7800a4c52151c00505450ade0029346855f00149ae42ad800a49c2152c00524fd0a5e002923c8527001475a40e5800a0392147c0051fb90a36002866c850b4dcc12c85ad04921a94175836684af418418b8b5a847337a411c42558d1a09c411ec4ad1f7d08e633994b2846b0f8441484690f021e1c21c42318e9e075a117c0050d62371a10acab9126627ba107cac71266) (q (ReplayFast.packedGroup 6 0x250a110c07d0d1608845209029103a1f341138c3d12ad089e110807d14821a2c81488210ede20647cc881d0f9a1cd443b895701431874301832d043a03cc12e9121105a0d84320836503f20f1c09380a08443156c03e41df80fa275c34581df145a0d144118abb1582125c27194a91036425c13481ab02060d14354846b157a25c41ca85690cee1baca318a7083bf1a2c0ef8abb0a3e3f2455e8ac112e2124c81441df8d161b5c410876f033625c41ab8ac0835714144f140c382820aca03ec22103562c4403e81df156e09cc0d58b110cfa01f428f8fc90186260a110c1ab16221adc03e41dfa9aa28ea0d5cb0f03562c4c03e81df0b362bfa0efc5ff10ca2c1a0d5cb07035627b20e1c68d0d4e19d4138833905da1d0435d86bd0b8a171c369881b0e8e1fec252829a8367017c2af4191822e03ac0ef40c381862c2a05ec32d042d01f60d98b0903222c4c05e8ab713da483440f86ed1032412440e900503362c3c583853104b2141c15982f50a8e050457f846500fa228a05ec0bd047d06ce58481b31622066c51d8675130641944f641b394762c240d9819116262c3c4c1825d066e070c55b83430a62099476f41c38c3a0974301821d260648443f593f70a7a19020c8c19113d906ce51d8b0903662adc1a18b0713062c3c0cd8337042e1d9c3b68f790dda23442a28547162613842328027227506ce195827303662c1a0e0d4f71ef6085a0cfc4990aed06465848b0f03222c440e08a3b0386067a0e0cb0f04b20ce40e092468323009c0c880bd156e066c1a48e88833f2c2435a819f03361ad45938e9e83871a0458885ff04b2064c0e1819316222c9c83389828387003c2cd86a10d3a2bfc17585ad282e49041b3419f9612141458883fb13050646587800f13da096446d80270322017c584819b04890646a788f9d0bba44b437040bd860602f44f68b0f0cfa09640c88b13001e488c3508a3b05d64e720c8c2590cfa064458481c30bf642fa0c8c2c311b223540c8819f0c06260a0cfc2590c4208849088365033e0d8409386d50fd6383c320820108e21be40a1875704e60bca0e1c67d0322188411092110daa0d843f582eb1fbe383a05ecab713da2c44197822703862c2c3028895220e30ec4098b130ede02f41b2819b1611070e5888227156e27b444a824d03860bac17b939d1475093619785ad15ee2c3a0e1c67f0d46093458981c3130509360078b0e844f2adc19789ed0442236446a8a7704ea40543af8fb3200a1f343b3824d161e096431085ff2802089ca7d84cd26e61904177812701624d4a126ca7713da4eec55b4191865a260a05ec9ed0b362bfc04f82c311aa2c1c05e8ab70eaa0d248a98d74817b0f94316809f23ba08840a390e30e3e1d7c3b08f3d017a401487a8721093a0934343919b032207c41dc811b17f508fe53b8983065a1d8c5874235a0ae1d6a10bc19b27ed079e10e82730662265a054c47d0bca14749f7928f012e168c2fa40818a92017a00bc08100be13dc27785550a9214740f3801701523a84132841081531acc0b082650151005e10b80171e5a0ce452a914b1481005e359816104ca449434c8437002d085e13f86b30d020bdc3d5833f042e10dc17291fd02b608243d286192781079e040805f0a9213bc27b81e70d6a02cc0078347046902a600b80a9086d08d612a8f2c83cf1ad411a8173262e47f47fa81e70d620d4211ac7ab05ee09dc602923317ce079c35883511fea08d430c82e083cf0bdc13b8681047e10dc1a882e503ce1b7a10bc6b305ee09fc34087ab042e301421b861907dd020602f84ef04be003c2a48505232a020428e88b320ea2d9c5898f8d002d0206282851d01022a0c8a58a9c810319cca598017100e05047bc808104ad097e02f84ef0a924654041851d04be166c53a86a720ea2d8c5878a0516ee46b4305904d1341097e83a8b63246e2dea12bd4a9151909263408437072908fe34084371fe908d60b98750843f458450c421784fe1a0417b821f086e0b9210ac9f9148a2cbc9de8990841f0e5c64f41dfa3764acc7f341d784e20ce443d404d8cf615a402641c586763d120cbc64d126101f610b85ed0bee417c9b5405f8a3a147c02f8197038a2e4c58e807d239a166c5708b49141e027c22184cd0dde1fd4700407d8a3e147458e8b930a0a01f45b28a0f0c422a6c2cd8b4907c211a404f823508720dfc3c58b8b212e0f2c4ff8b90838b065c02f81d7038a147458d860b0a0a473456f8a0d047e488c52a41c58b36473428e8505041e085491186730c3e11a40ef887d065e40dc4e58a0b038a368a0efc87d13b9075e0cb805f03ae020c28e850500fa2d8c2268adf028a28340418b63020e1ac453a86e3171e223420991ce83af017c0cb851d00fa19cc2cd850503ae2c1c53c89ef020e1a4c3108259296647cc40685ad0e9e1a7491a84de83af19cc0eb887d08d2187c33993751291075e3398a85167a27ec08386930c420964a4591f3101a16b43a7869d246a1a04523419780be077c0cb81d70a3e12648e6859b15f22d6c2818a2083af065c24c851d0a3e47342cd81d715862c0c28189f683af065c2cd91cd0a3e488c3f387bd2126075c63089e7282a273a0ebca0308ba477456741978a3a147c0cb8b370106075c03e8b7883af041c3f387b7212e166c5ad89ff176229d416581450baa) (ReplayFast.packedGroup 6 0x1c0c3d78bb883a3101409b4121808203b477e80811df615740498dc1094e3bcc724801b024104de0b18d0882433ef40c48d68823f053c6e040ed82aa053c6e080939dfa12a4045cefb0103154477f40798a9a3bfa020c5531dfd006e77d8c910036382c8dd87e307da134477f401b800239cc0a78e49026a3bf425b8103023e037c3e98eff1dde149c292801b0976523490b8ef9003201c4684810107861014451808f069e1c0c16187188037154c001ce730003022c68480010326006c4fe8db11c163bfc9c68ef9024e01fc14d803b1dde048400180e302b6056477e8405008207b409b80e30e860404756868103de3b0c1698cc922a607a4463852b116208ba020cf730e860ffa001c08b1a12064c00d89fd1b6207447058eff271a3be4093807f0536010401d81211b82000c37b86f90e061c4c3f7828b00f23bf40b08ee1052a0cdc7568f7318e20fdc77981cf01021c1a03cc0030336022c6848193003627f46d881d11c163bfc9c68ef9024e01fc14d803b024210140768ee900ca10c484640038036382c0cd808b0002064c6d88eff13fa4e3477c812700fe0a6c777812103da03b477e816103ea3c047708dc101b634246478c8b04a603ec389807907ee100c1658ef31d5a0ffc1eb83910aea000a03cc7050eea024c23a847b011e08b430f80792a350b2e1fb8403146e3bca0fac1fb03ea0b2c75642539dc2370414a8ead04a63c040fa82cb9d860af6169929084a73b846e082951d5a0a2c34d89af29d903b600d8dc1011600040c98eff13fa3bbc6488505030230bc2548efb0fca1a6c34c834c8117006c0c992ef1b6100060c9801b13fa3674000815d1a11000600d8e0b1dfe064c6d889fd03a20af46ce8eef062605646e081611dfa3b649c68ef9024e01fc14d803b0242022c202800101da1be477d87131ac61fbc1298e6280030bc48a9800126350af676c8193003627f46d881d11c163bfc9c68ef9024e01fc14d8041007604846a88efd02b605846e084451dc22efc389923b0df23ab4965845083a300ac0148dc102ae3422093c3c507720efc77d8ef51de6029e22a84c92069006e77f819b024e3bec00d84b709a2135477a81d11b8200ac15e83bb007e04840539342857b02fc05b80b11df234249728d68814f049c0538ed908a208044498f010b061a82053c01b09a2029c6488e1f05ae0b4476181f5082e3c020e8cc91026346ec088c3ed0fc5006e00d8ef9275e049c77d9317014e04440988dc11ad2061472480ed832636740b080a589523bf200dceef024e3bec1e280bf014e04440988ed9262e3704015806300d2045c090819305be3b0c228803d0df21c4c00d8d69030a392442480bf1b8200ac37b8703032634249a885d31df9006e6e08121014a006c03f8e4925fe507c756828b0395029e0938efb024200640748e49030a35a4777829b014e112c77c853f01da46e4070802119220ab4a76867f266e1a92076cefb086203840108c91096e0ab4a7685910cfe4ab2053c0e91c9206146b480e101da03ac00c8021024e3244053806729da28641c641278242324409981271dfe3bbc76c930b0e5a191c97d8e49003e006407580e105be0fb40c28dc108a235a4055802b1922112c22a8ef91dea1f3c38992ff1d5a28640e8429b815a02fc053844b1df1049e77791b909963bfa090cc910252049c08d81211df63b647058dc12376038498b82d1108a131c14642859372373a061c6810186233a0e2c60d038909a634981d684871cdc1898d6c823b1a4c3a640c78d2209a2027c4c7098a127c25084c30cca13c427980c7006613bc25b843108b2178c2fb83eb0d9220cc59385231eb63bf47a98f4b1c52227412180c110ae00bc3bd877f0e020a140f6804f023204746e88f1705fa4f7a142c4f3006613c46b5841f18e2347213bc699058d09d6293824484d3189c0ed859c84bf425c8d04257820e34ca12ac2ad19fd0936277800e848b017c2b0423fa23210da021c043225508f633e89a3040a219c4c340a1853e0282113c173057908867d98147060e3252009c013047908167e082be83c3009c93141df83be0d0c4118204808f512402381e0840b089c11081df06861b444f8853104b2081451f898704ca0cdc76f4205844e077c1028a7b13e209fc33e807d0d160d0c35782bb05ee10dc17281d50dd6261a102c22700fa08840ef823f092e081211fc2c306861b4426985050a3e093458a91830746541451f42058586089c03e868b044240a440d881d0f9a077c1a1823f048a0a1c1268c3d0b5a09e41a18823040a0c5c251802306ea545c2d4424d9046261a11fc271047d09164118a3e847f1aa45fa9183057d089e03e82270d16141c11f422783be01f43458221044e1a2c814881b212e20743e684d328ce2c5c2ee8985187a4aac2d68b190b4a0e4c7da422183be01f43458b1b0dae207439a86b7164a0884520824501860c22122c68b044d08863458221044f141411f422189a62cb44c693bd13e9077e0ef8221044d08fe27189e2844f2c6c576898c8443077c113822100fa08fc345902910421dbc40c8f99103a1f3439a94d5130e237c050423f80fa125c345902910421dbc40c8f991036425c40e87cd0e6a138c25f80a10fa9089e03e868b20522064824881d0f9a077c1108345104630f44c3807d130a141c3fb85c91c1e))))) (q (q (q (ReplayFast.packedGroup 6 0x874139882f06161d7c3b090b30f763e4c257850085d30d047ce9205028a538a076c61d07c6143417480ec86ab26fc1a8cc0d0afe35fc246813b0acd017e2a6854900bd050e2858354816709740a14049809227a41a880b313b247141af83671a2e20743e689df06fa27921b3c04913d24dc44eb89e529ee11a43008f3b103a3cd43e6854f1ac2500a1afc0b313b201244f48d1710321ba44f38673214e2502059c04906a23cec02480b313b62774298804913d20e144f3937113ae0ec44f240b3809227a4059852513ba277c1c289c113ce457c4eb40b38166012602489d9260227944ed804913b2166c4ef838b13ae0d9c0cd835e871701244ec89e513ba166c4ef816f13b501261c589df13ba0124403906b071a279c9b887e713ad0e3688089dc809327744f2804913920e344f385ff0a1e479a1c6c38b29aa277a024c38b13be279412689dd07ca19ec92389e726e2009c4df89d700be16b428684691f9201244f0438b93ba0bd43dc87cd13ca187c1bec46d1eee25021b3d15f13cd0d7e831851512710d5e0ef8b2882df066c0b7434d8c0217f458b43359736217459440ef81ca03bc0bb43218a42037a188c5270dbe177455f430d804e3a62184c34304cd0c1e0ed837d072e1f643ed90950dde10f2178c4bd1511088630e822085df16d446887bb10323e64909865723510ba628483e308de18ea0e4c5c1039248ba170c2650ada000216bc25902850b46128814280870ea429282d100861372168c5250095035e8a980d682870994000404b8752012a064c5ed0bca032414940cb84e60cac0a1405380a6032a061c0530185091602982448367014c0d9427580a609d2166c0530ae1017e029805e802f014c00b42cb80a6365a163c0530b5d0aee0298460856b014c82342ad80a6388a152c0531aa90a6e0298936801b014c006429580a651ba048c05301210a4602988ea850b014c474404580a60112136c05311c509ae029887284cf014c467425580a62332129c0531171092602987fe848f014c7f5402580a60092037c05300dd08d611a8e2684830a146d642359bee14fc712419d89ce06742a240118c3a0042117c6d1295208d202bc2410a81014e117805300ae09b4423800104a221a2117c05300ae09ac4138000845b08641d242278a0e1bc43f34221a6061fac61e410b85aa0ab470f40f78c3e530200ac0272406093400a82651b39013e0be94bb0301012e27786312436414c104804f297a04cc1f9869501ee012c15a825481ef11642f98332809f486c1ee9053041218c4a0280f700de131c027847f0096168418c40f7898e444a027c65f009e116a021d21b20a60824021810b126e03da0fac26512a600020f7c533140907a67038ed3058a3af20e8c46f17c506961d49174826f089c15c41278cf65112090c2c70d41047e8dd817e81e71dbc67540ed8f7220745fb84fa81d3142c0a38fc70442201c40b40df8c3a180c12e821d26060cb407987eb07bd032e34088a3120a0cfc15d86b304920bdc19f92330d660fb407391fd05761a0413f88a311e6179411284370b160b941b885b70f4902960a38247213e0c32050c321069d024e0fe82010c79022e744898f1ca102060bd817f0196069203cc2670d8d004e33d84990d1a09c4009406b858e0e2c20740418c3a0284820401b81d245c2001c9510003010400180011ce601ac00d87d300e7031409a81a480d70004739801b00821f4c03592ef1a1101ae6e080011ce6006c02087d3018a000c035816d24b201e477e406b9b82000c0008e73003601043e98e0b0c463b647708bbf0e1a1c4c38b8073021212dc0008e730036382c0208e491dfe1f4c0628003264a069477d806b272e31f477a407380060004739801b00821f4c70586231db23bfc16182c51d864ebc9488ef907863ab4093923a80833bfc0398efd000239cc001814f1b8201046b4932500f101060398efd000239cc00d8e0b029e37040a88d0901023be42578ef302a63b8408c8041000632449a88eef09521c0c77d871124b21f9407d829105163b6413b857e81030004739814f1b8201cc77e8c7b00f312a477d404180020104739407380021392033c0cb24b1016e98b91bb0fc6131c1f640418036382c06f80db023e392200dc01b1b8200ac0978003192236cc0898d691dde54649a7928b015a032c02d8ef91a123b6409180671c9205548078efd05be4d4422887030082274c77d82a51e01019e09780031b663bbca8c806725163be400d8dc119224d3c02d8ed9024635a40658d0900e602b401580dd1dfe4bec03c870326a22ea49978bbb1dfa0fdc779816d1dc20ffc1488a370b0e1c3c78084411aa501e600d8dc119223bbc001934f00b63b640919519025e4a2c77c80ad1b66044c015871113a6020497f941f1e023b84756828b02da358c2c292fc8037006c76c8c9101c23bbc95f91bb02c610940b382df1a123bec77e8ec308a204ac01e8078808302bc014804080f300a409780032a324a2c05680c51df235a4020d0e126a1006e64880e1025e040434083b71dfd000e001808b0082382c0498dc109c201e400d93168127029403cc00100f239ca040cc91283e216414a8ed907fa3ab2020c00300f201040498dc101020f0c09b40818a6e01040768efd01023bec0498dc11df239240908ef503a2058c6848075011e) (ReplayFast.packedGroup 6 0x2c674080091c26023e0ad80678306393202ac2b70e85006605f80191e4900de81a8f8703b24864966930c803302dc05880191a1e35c423e91d2803302dc0588d0f242e35c2004cf2d003200dc78480d51c9a00242a884cb29861cb46e2812322a23c8c01f93091e4a015401680671a1d015678481f303fa08040fc8ec91dc23cbc0738eae805b01546788f2080130064016808f1a1e02ec0048f24811f00640b581631b8a025479340098aa60022016cf27003200b46878163003205ac79484a91b8900b601b8f27011e3c8c26a80d1262e00a47848f27025651c40168fbd007a4ccc6b886f507ee4e12047c0d51c9a01d401480371e123c9c0958019025e4bec655803f0776036443a86f90df61c0c38987bf011e0fdc0988dc528e24bfca0f8eaf051628dc0e792cb1e5e15d476485970b65036601b8f0901e200f4a3840d580324c2c0a78f271b8a02860aa809589523ca201bc01919560edc3308f1d056246e416a8e11269e149c0504019806e03640708f091d02006429b809522763c9c29d8f29006e4c5c0bb841d06ba035477040e1806e0c8c7b68d9c812b4c2c04a94c325de05da04ad30b278d006601b80d900323c8c01b80e1012a3ef498b9470812b006479180e11e4e034474080370202044c98b809481c30064791930b1c9a0f3c01b8e81030a1cb407c8d7080333a04070930b1c9a03ec78481850e5a35c400c885506ba000207dc03701b1038601b93171e4e0eec740803f006e040404a80d9a3723c7204acdc500563a047938129095251c4794803d0dee02543c983f7084610546878f251ee602cc23d403d9e1207e401e40959e4e3714a388f0900563a0409486f90eae1c4c04a9105146e1a9204ac0fb05e603641618116806f3a0426584d51e4e3c8c0708dc5006e3c240888d0f025a0d742548ee11e5202541c79470807b00f4757409599560fdca38841508423c9404a83ab1ae104b67938e810a6e44ec29d8f291b3a035420a947081ab03546569470822300dc07084cb1b8a3c9c2548f2928e2108c1c74037825a32ac1db811101c237142658f2709aa3c8c1dd803f1d0204a425b810109523ca4a3884230d0213b43d886970cfe3cbc0e780371d5d04b608880e1099644ec78e9359267e51c2088c0e102ee384478e4103a8e60002080c0bf016e02c47928d0f25ca35c2070c12d01c213446558111021d03c609680e1195607cc10081f91d923cbc757858307a103461e281ad243a3c92056c2c3058a4a44764403d9e1207cc1008ec918ee3cba016c03f02263ef47914023a75e35c2003c3d5004600f400340238046153c79283c70d363cba011c13f09f2132434d8f23077a3cba003ce131b8a040407884c91e4612dc09f802d036e0f5434d8f2f0d3207ec9a5802306d6040c05680d1114e09b474080071d91040e08c803b0de6170c3bc82c30736164c2cb92cf1d91040670980f11b8a0f54794810101723a0406880f109923c8c25b811900760bac01681b707aa32a46558ca506e61a6434d826f1e5e4d2c0fd836b0de6170c25284b10ef20e6c2ca8597059102e67948119007606dc2a88249000205447ce81f71a1e0ffc05c8f730a32144c4d941019e521324791813f07aa05ec2a8869b1f3a3cbc593817f012e229c76485a9120500f60db83d5195604cc98584cb09f200f42a4817b01c21f8c8dd82c110c503c61ea803d1d0232ac08180f10272060c72680e305820404340869f1b3a069e1098baa81e337141ea803d1d02046c01d81b701a232ac06e869b1e5e03c434c803726960a3438981830fde3c74726828b04ee0c6c6bb40dd9b8a06dc784910524762402068c0bf016e02c47928d0f1ae21064068403d8aa23172003c1671b8a3abc0d3803d000200b40b581551a1e0ffc726949b01ba01d438186ff000e1c9c1b5938f037e4d5479041b982aa39320d6c3bb07823c8c1b78f2081cf06b407381b91e123fe478e40e78b06082c65580e7267106e6175801900420ab496541a9817e0ee437b8ee924d210cc6b84125823200ac01d83bb178503e601092f6818709e406140f7843a0cb4a3f408d813e096430f846d01ee1fac39c87872026468a03bc1bd035219e4046807711e223b44c88ac50c1206ec1398331043a06e410a912f2a1607fc09280f90e8a0a7210ac33104e606ec30485ad0cf21ccc39a87770e8e203c2be829d053212bc17591b720a22cea092c21d066206ec30486f70e0604949df823a824b049404741b98b622ce2092c33100ea0fa4185408d80ee0232066c1bb0a1a1df442e87d102821e143d080cc811b06a44c88575066e023459d86b716522ce44c882150e6a1dac10b408d932206a42ba850f236e203c39a821480ef06f40d4836706fa213c425850d06fe181c1f186790aea3b4442e82ab0f721edc0dc83c90f061e74206840b024a02ec37a8701011a01dc31b89c486fb0d9c0d481bd159614341bf860707c60df448d840c86fb212c427850d06fe181c1f1837d1236102a1bec075037219e41e380bb011a1c0c37b812528621e621b3cad3035106f622b81a913f243a44c841a983522912092c4990a1a0dfc3128125096506a6303850d06fe0f8c445888f0fce115c7c78acb0f721edc0fd83c90f061e7420584790c4a02ec09286f50e4a06a431b8a6c835306a411581bc86bf43c43be430b8932)) (q (ReplayFast.packedGroup 6 0x68c12c9257000102b603690a3155501b605682bf00da29cc14f8a7d0c2a0c82036c61d015e2a7c0368aa9057e22bc12e87eb297e51a453e40af8d6e02b6554806d153e17fc54b80cf14fa2194543847d25721ea454786890a4a475c552406d952e142c0368a730da2234440c87c50dd205048f48a290dce0afa036c2a7152d0196036806517ce029e03782950cc500ee13c803b22fd02866ae8d6f1d0d02660a7885b041a3f9a04ac2ff01fe214a047c20704060ae201dc2110c5100ae01d802b228d01fe2148559085901de10f83908037006c8dd818080eb4e24418406780ce4eda039c077165d01c62b4856b1655019e2548dca80c71464287833b130901562b3805f0ac9000e132800280a30d1c3b28006809f16ac9d985a68097099427a8000805b04ec016403d8d1a521201bc22903dd00ce90d905304120ea402584dd05be18c423181e31012018c97a402f873a0b2a016c13d15b900a616386a48047043c08a84a101d60dda00cc0c905c5003601986a0800f00640038e8102023cb2003c0190012384c0038d71015e06240278d0e800f001c793800d1b8a3cb4011816b0129008e00c8d0f0176015200cc0191ae2001c79380091c2600346e28bab0312028472640199e5a001c793808f0032001c0148f23275e3c9489d853902aa0314726803d086205ac687802d004600640038f27001a37140048e13006e00ac03a802f06d6026201ec0c5000e3c9c0048e13001a3714a469217003a01c46879471005a00bc01bc1ed007a04ec037402f80564e5499e402d818a434c00c40298032001c0048e1300523a0489d938d00cd00a622a8b528047001c00694708033001c79380191e4600346e280091c26008c74081831c9a2eac78e9389000200bc0924023800e3c9c0068dc509523ca40dc80191e46001c793800d1b8a12a479494710012384c796854d024a062401e86231ae1006600c80091c2600346e280071e4e008ca3884a91e524ccc20a8f25078a108c68783f7023213b40aa87ad26ae3932011c00d000e51c47938dc509523ca49998423001232ac0bb803703b22eac79680ef00fe133c028814c8033001c79380091c2612e479184b7001a00dca384007804600b474080190a6e0024709800d1b8a0464015803b1756060c7268f1d1e5a00a49c485491e4a0004794802f00e60d7437b8f090f2612bc09f8f2107aa001c34d8eaf1e5e08340b88d6b080a343a039c02d1d02002470981831c9a00a47928f2d17560ee41df8f23014e3c82017c1f103fa07dc7648f09057a3aba016c0b70047008c79280091c2600346e28119005600b47408bab030602fc7268f2d271200040398fb7096e132479183b9005e1f3c2e1871305861fbc145857f1b3900be0ff81fd005e3cba039c0091c263a045d581831afa3932017c69b1e1100b67968a67001a37140168f29095e3c841ea8c5d096e008c79280091c26036c08c802b22a23c8c1dc807302122fec38d802f007901ce0118f2522a23c8c1dc800d1b8a00b479484af1e420f5462e84c30012384c03980ad1d5e02e406e40ad858632ac056869b0d3208341509114815b002470980ad1e1101ce09e800d010100b609e80231e4a0024709800d1b8a0464015803b02aa05ac7268d0f031202ec7968d7122a2426c3118f2300023c241dc81fd01ba1be40168eaf0e3612dc0568108805f0024709800d1b8a0464015803b04921a6c0008f2f01820f1c18a4023805e39340048e130312008c796402f98f600a60048bab271a3cb2006c00d00523c940698135268a3cb2014c00d0012384c0588e4d005203140c48d70805300a46b880b11c9a00240c48e12805300bc0588e4d08ca01cc00681671e5a15440b186511a1e3c84217828300ea02ec1df932f00fa1c04006855102c6343c01481350012384c01d81050dea07b484d862300de00041ee8448805f00340b3802f1e4e0f1468780bb1e52101423285390162393499687090f2e11d42188e4d001a0024709818916a635c205bc5511e5901ce0398f2c8163053c0064073801a053c72680091c2606246b880730a4a2d4a039c0730019023e1e28055a75e3c92027c1511c9900be0b1800d8012384c7408067001a3c9c79680091c263a0408d803b01c6056c79481571a1e02dc5d5938d27123c9400083c5080a0d7478487431d5e0ffc691400d9d0200247098067005e3c84796800d0a92055c3f2804f01c6002418b9501175500be74080091c260344796800d0a9e3c942a48f2908020efc74080190012384c08d803b1a1e05f40718bab271200041ae8f091a161d0c79783ff03fe3dca006c0091c263a0404781391e5a00247098e81023600ec6558f29001a3c9405f80b10cbe130c27c8651076a0f3c1ee8f211e463cbc34f802f06da100402a8eaf03f6167c1c040b1995602c406c8f08816300347928f29016204e40048e131d02046c01d8cab01aa13e432883cf07ba3c847918f2f084e00bc20082010d0206a402740d59d0204e40048e13195613c40c18e4d02ae013c340835d084e069c770400d82723cb40048e131d0232ac1ec84f90986036400693df01c6019a006c139001902c609c8f2d1d0232ac0588f290a7a3c941ec84f90986035406cc2b70545035609c8e8101623ca429e8f2501aa013c006c681001a367206ac0091c263a04068c15700cd) (ReplayFast.packedGroup 6 0x12dc35785110b1201dc8b0838910160154357853100d60994892403b8022015433e84b70d5e009c78c946b047e00ec30886e51f923f042c485110e0e0d0c1c4807722c2202c09082a91a4d00ee02a867d1e32013401d8c59130d00ee02680550cfa3c64008803b065a4fc40708a3e809b0154008867d134629445bf8233007712dc02a946b0cfa3c64008803b06922b6455d80bf15c900ee35780550cfa031425b946b1e320d2c1a1947304ca031c01d8a7b147e013459040c780aa29449af8b7e8077219c3f38a5b09b60052008c055096e0d149be80111f3a3f0428280d7047a038c01d82e915d100ee02a834526fa00447e08f9d0a0a12dc06b823d01c619f47d286af047e097407380c7002a00ec53d40c780aa0d147e084b70d5e19f411f80d726fa3e94073800f137e16b4a4c823d0bf6041c063886715ca369c1328a130282306410c8621106d031e02a834526fa08f47e08abb050e0c5c4f888b10432031c59140e7a6fa015458a8b7f152a0dfc08382651c05038e25b805516c20cb465280e316fe0eb454a40e3843a4fc48508a7a8023004407184b700aa26d49be8357170e143401d8b9b068a3f0201dc7e70f721e0c1bf83b31595004602a84b726fa0d5c07183b113460a7c56c825d0d16527c008846508d22d0c1a28055293200042ee85e3007614c422f40e380aa12dc9be8357174a1a2c02a8ba5201a2e0a070c055043a08cc5bf8d1b1641037e33c874a80f7015403d401980322f92049c30f1cea024c1ae8eda80f73edc03d40dd9462257c06f8a5c81b7144c4f1406d881201b44c0846d1319036613285810001035e1a28842819f0ca40e040b788de01a60cd806881630504148408b8cfa0a2c045827b0db5022e039833700aa022c139821d01623f247e0816d016e09740009083019e035c237926081af265c58f40cf84ba19f414f929b03be0bac00640b79f92141405b92932126208446882e0816f079c5ca40b1811601cc19b80b7000209745d6828b1f3602c205bc08b04e60cdc127819b030d022e0398337019e0974003800101160704578408b9eda19f43578fc902da058406b8d27011602dc19940d7a7b637c481240cf95f62b044e08ade80e7033c03980d585a20122039c33700e5033e1458303019e09ec21d40cf8166079c58d860f043a09cc356828b171203245c795110ebe1d740938b63260251445a340c5818a0cf2064c61101924ccc2db406183761cd40308048819316e42d492cb204901a62848faf0f190176195814700b90156034831100aa003c02a80690a3e53c42ee86df0a9e4dc433e94d71f4a1adc7ce94d5017a032406740d184ca035a067d4d500d2535c33e93710a3e1adc05e86af00aa0f9ca7885dd0dbe153c7d28311047e009c0bc91d30bf1015628f94f10bba01a433e80790622166c013937129ae53543578055240626fc1ed835122aa0484169804f06ea16aa05eca4115822cb4119898c80e70d0c003406780ce4edc2038f4880d34dc4a6a806929ae02f403980d5019e1adc0ef82bf165a034455e40d5a6e21adc0ef8957148228b4068c91d0b5a0882067c6b700d24dc405e94d729aa01cc9b8882303be0ca448e85ad019e3e6c4b840cfa28615ec56088af0f9102fe33e8866817b07d403494d70fce1ef43dd9093103e53dc35b80bd12561ed205ec67d10ce2bba034d4d70d6e53549b880b1017a1adca6a94d7016201a428f80cf10460ca40c99371017e53dc2ec80f31041033e9b880cf00aa13bc068805f1f3a0ca435b80bf8d0a535c05880bf017b26a405e8a54817f02c403481df017e53dc5178975095a2072068c0cf29e501a60348a58819f147c34294d70d6e02c40678a59135a2b8c9dc8b94816302c452940cf8a3e53c42fd93710d6e1a14a6b80cf135229545c480bd817a2b7a067c4650c3a53dc40e87cd0ada1902064c15d05050316961929f091502fe05f829f171202f452a40bf92ba175c4cd40bd86be4ee458d40bb85ae012205cc3291f3502de085823f221610fa058c2bf15b64a4c7d9876701622dfc05e8b8881632b6c058825d171102c65c49371162e0d3415f9293053e1d7c5c687cd0b3609344df8491168901a657193b91359008636f85ed0aae06840b68155064a0aec3308022803f045408b80690042007c0f1804e8037006c08f40af806e0002056d0571a2e2e3c0218b4681270bac1948359061d023614b8180810f2134142402b80de0c041da828b005501b62378466805b47bc6214015954e2a5c0368aab005a164c056889711360054543859b0a562a7c547819b011a2aa41fa850b057e0cec12e87f31886203c4038811102611cc3e6906b0dda1dbc3fb819d06d217440499353010d0236056806d15560054543852b151e166c54f819b001e009c8ad401580da2aac0568431011a2a7c02f824d015e4dc400a868506a902be55483f510c90236218806d155614dc0cd846d015e0fd404640af8cfa3cc4186402d805a02bc54f819b00da2aac0589301150e2a5c23682f50a0e3eba058c06d15562a3c007915a815f2a9430d80ad00da2aac2938529049a015454b8a8f150e11941f2839703ba10d42d68789137e41248808aa8805b01b455580ad004e2aa41fa802d0a522a5c4328a86805b00b484d800104ba0afa046c08d13a102b60568a9f00da2aac126824513a2))) (q (q (ReplayFast.packedGroup 6 0x30c4b8401183ea19f40028055001a0044a3486db06523e6c4bb897d03363e9c0244011893219f402a898712ae141c1598013242605044b5897104fe0c22006c055138204344d84005a2be0b8402a8005001a19f40088349198a27cc03c401183ea012c30780550a1a0f8c24c807109f61ee43dd881f29ee285410c94a10c56065a006c04b27e2012c008800d1382126403080688023012c006805527e22bac0868ae8801b012c0058055001a00449f88ad080230154286930127e22b24024904b27ca48c2006c0050096002c357867d0022005406c83ed05ee5264006910b0c220e5200acad30115004613280ae800b1264025804100d62704002807700ae2ac40528afb052201340184005807601ac3408041009614341f184990016526430884fb10ce1ee43de80150f9a424c0028b7116e6186c0e840058f9a0154a4c85dd0dbe1a143629301091200148628010800b4c0434280270c1e09e46d382fb000a09949e4815b02be034490189bf04fa08d4398824105fe0bf42d6802b05d2096c237893b0c7d00ee03586810d5e00ec1a08279062e01cc3178f9d14ea369c0ad93c50296052468288b1051e16aa039c06b007609e41a0804b00822704340849900ee01cc133803182823b443db879d00f62b2c31281b701ea00c203dc0b7175901de00580b716f500ee02580411382002c463807715ae2a4c5bd821d218a1d7c01d863716e901de025804100d6231c4e0868100e601dc00a80a515e101de1fc90d715f62ac45ae90c52436086c3af40738c22026a035c04100d601c64e0804a80d701ac020804b001601c428681f51456293c9808a4907f2412c53287bd1f82424c1a190c501a901c6025804115a601cc0fa406b8082012c02bc46f044d010602b81f50096010402b806b00aa1434009810d154101ae02a8a2714c21a34806405780820154025800b004e4fc402b8ad1149a0d0c7e080cd16d1015e9f88055004e19f43079301017e015c30894a51f923f0438380fd0686387c2bf834b08a5015e02a8a5b15ca2d3419b8343194a176c509404180aa0d14025800b0082015c035807106a609aa038c10d16d501ae02a800b00d62b4414f8b6a80d7015424c806b01662e645748aa10ad219dc1968c2a80d701540868ae901ee074c5a781a51739015e02a83450c1e0f8c3558ba516de2a8c02b8aeb065a08748628ca50ebe1f7431b861f0c362e6c5a881a51741015e02a8ba50a1a0a440a08ed10f721e0c0268b9b066a18dc1bf822a809b1844048404180aa0d1433e804b001633147e0834b05d2219c5b48a13260231845a640118c1e227c11680488017002c0fa804d00220b8427184b70cfa009c78c805700d63e3c0388041131901c6271867d1e32015c0358f8f0a0e0a2c0598071166229d405e8343028a1b2a038c5690cfa0a2c24d86ab0d1e083c06f8b0114fe18cc8ed80bc80d701cc15f40578cf6141c271828b09361aac25b86af0aea18442c480c9035e01cc1bd8077205a4b74137898b0f461e62026c01100160b8425b915f09c601340358057001e29044b28f8f14ca3f041a193f1146901ae008800b22be0134170806b00af29140b78a6c809b0044170915f0cfa013402b806b89c6078202bc345093612dc02a800f00f6009c7e08d9d05ee2f7486d8057131a29fc59680710cee503c1748ac080af12dc1a2802700f6367417b8fc109c641fc7c787b7002a425c8ce404d8022002c8af84b700aa01347db807b1d0a015c62e83d507ba4424a4c85dd0bc614c4989826316ba2ce43cf8bac80af12dc026915f068a01ec008800b05c2138c02b80550a62106c17b82d880af01541a28fb71d0a01ec298841b0d363f046d382630282145a026c01109c612dc026805680c322dc562405780aa14c474d404d896e004417084e30a0e01341a2805502ce055491991e9069e14c479b404d80aa0c12020c00f24c500ee196821d04ba40543ac875f036e1f3481285ad0c85002e008800b0d060134020805700c2148436d84d300750186271868b096e036c0ef4057896e01549cd80c903be08bc247907e8083002c34180110d1612dc36b881920920184008804d0ab6010452a404d8016004434584e3035611aa005c011001612dca3481df073212dca3481df0d161b5c40d88190f3a412483f8f6f1711002e00580110d16015c36b84b710361e74035937d03be3dbc026406b9032412433e84b712aa28bc24d878d03be1b6c0678a3480af19f400580110d1612dc36b88192092015c030c49b0f1a077c05c86da80af010434586d710361e7425b8b8914aa4df47b781de80831a2c36b88210ede20647cc881b212e20743e68735096e138c24b8399097e077c020937d12b9002e0058010809b0afc0598aee80171a2c36884b700aa138c24b867b0ab6002c0ef86150a420134283819f00ae45f40c984650f324b741bd87e10a5a028a026c5210c2a51a4366803b92ea033c56f400b892e138c3458513073240344d4800b17110046008803b009a07d425b806100d6077c30a80c480c312dc02a806106ae031c4d180b31705031e02a87e707621ee44d884ad1731018602a867d0db651a419485d715ca25dc57494a900c22072062c4b700aa298403581df0a4251a406e406b80aa297452883b114c101367e48fc102da0d0c02a867d1e321c1c00886110076) (ReplayFast.packedGroup 6 0x3445182910bca005414380210082059c00c8d26804b01946ad402190a60bf40284015800a00a400688a30bca0ca493580450522006c00b868100260254011831703920e1c03784f9012e005420a8371008243e490f8928802b179428d919308fe2f9429782ce801b0ca4014801b000a1a04009809500460c5c00a800d092a14140a0815b21f2008430981c7008a1b7c18e86e080430cec17882be802b09e42ee85ed0bd618cc45187a72792055418e8318801b00a4002833b062e006c0098329033600444d48949002a418c4cd88130522127c3b7814b02b60ab417581e4800b006c0148013002e0ce419d8329002225944ae85ff001a00548f1895900aa0504002852b260a49ac019858104ca24f40f5896303b63afa00dc0290026005c19c833b0652009401d801112ca25742ff819b0a163a7c9a7903d00360084017814123c500be009817f031a160455681e880434d3c81e815102c649ac010818d039616046de401b98d6006a012c2650002005c19d800b005200bc0a58141004a09e41ad856d211600dc8f18e9f059a47bc0e3885a805f0094014829104ca00041ad8037211615b2012c01704ca040a00bc029003a0ca40148047004a014c00b802f006a3a7c17b8e1f06b647a403a800080a70ca4029404786720cec4ae838512d1009619c833b004a143c4ae4025865200a404a82790d021414359805300ae00bc01288a323660abc0a582f723fa0b9400787a5011e0b3429a80470b720732017c14927850096014822504460b342f280250392018c0548534804b00a41128223004a0b342f685e5005214140178063090e025c15a402f8d6601bc29a8293053600ba029c2790346068402991e92366052c0a4885b01321794111802500de07342df838319ed014e35983ed05ee48cc426814f02c6228c02982910bca17dc6cf807e80af099401485050652015c8f48353012639542b194890141015e19482f70835013e14d84ef0a4a06cc1cf82a4806b3a8c74f402d9bd2418a014c02906760cbc4be4029865e02ea00fd0490dd2050a009c34904fe00743588013274247343aa86e3003e0ca40ac81532616134450c8265005251cc6dc402985ba11940cd8003005a0b82009c34904ca0074009831f04724c1427f832902a6052c055803480270d2413f8265003a00a49958057274247343aa832902a6004c00040359aba004ea3980310ada142c0094029803a007e1a494950dc10076001801d0bfe166c13282e110ca350c000401d803a002600488ca803b166c00e801f069209fc9d0875500ae054c6f581d5005200d45008a0d0512287201ac265006a266430b82511f56357201ac09f1ae900a61328a05167e00dc9b2401f8b360074041801f16c628345a38307171d007e041801d0006166c00f8a01140a28748808289072e01643db401f8a1e020c00f8b3f16ae041c0ed805d067e064405a8dfb00be37f200fc50f010646f404f81d7003e09e419f8191016a4f2412b8b7703b635640a28d56803f29a41838a4e803b000c2cd86b10c5e427453a91db003e020c01a80290b56013c1c9801d015619cc353806116c628345a38a55020e125c04f827117a60472030c50f00ba44043b887b7140a08c44e6405d967e09a452440298e7a017402f8265005236742bf8c0d0362081c12388c5011a094a02ec05f06520c4c13280290486313c287856c805315440d181a1264600a201ac62f23b6166c3588681067e0c5c9e288b1009e03949488034801313bc004827480af12ec8a9832680ab0cec19c895a804f2b040138ab900aa2aec02b915900f9015e55d80270bfe4c0441e8ab480ab166c55a802717a22ae2028c66b09464dfc7e8404d9a862662002c0051cbd012e002844e80830014042403b800a297a018c00512a100ae0028522804f0014561402182f604ec040400f8502508a004c00909de149c53a93010b320684010802680130d2c277930116a6149c53a802b0aba531416f82db006200240078005272600042ae84851ece018c4a8400f8696149c9808a7509de1574a6282d505b6034c5a994e10bd617b42ee86b111ce1234007803b0082127c098400f8132003a020c1a10076058c3f1808927e6029c043403ba416003a018c527260229d42ae94c501a653842f585ed0bba05940a98169011200c4473848d085a1f5c26b8255036a2f7a018c55d07a6019a015c0050a3a099400082e112a2452c27a4027813a157200ad06304be2032009c2431ae500464b782d7127d003e00280508017001493e4003800600168af800b000a26a44c6867d10ce08141a2834312ca50544be400d8a0e11b45ea400ba2be002c006800500aa003c4d1898726022654630894a801f0014006800b26020154036848900260032005c005001601544cd899d1342003c4ad937d068a01f486b8204801f002c02a8005133a2684006800f00220a2c8af920300fa111c237801383360c32008c00b000a26840058055000a2674006800f0336266c901946b24460bac1a480bb00ba256a006c00d000a002c0fa8055133a266c283801106860bbc4b940118cfa001402a800d001626744cd81f50db6268400881de801b07d4002800d00264df4a34895d12ea032c4a4401380aa268c4c28513031626a2008c0ed21ae0afa006c1f500aa0014008937d068a00344c3850705de)) (q (ReplayFast.packedGroup 5 0x33e475081d9028a3a5401f804a801b00340014007800600140038003001214540cd8e9f000a19cc35e88130ede0d8c17588110dda003c2a281650012138400185150d421a946e8867f0b5a12ac17c8b88801f000c00485150ce6001435e88110dda066c2a284eb0a8e204c3b7836506c607f400b40098012003c0fa80030ce64ae4001907310321ba485389a88013003c00481f500060e145b1400f85c2000c287800f001219cc002942b003a2b548e080270a3a00442948f668023000ca15800f003a2b340e2800a8013004400481f48023000c002800f070a004405688190dd246d4005401180060e1400780050ce6020c84381c315be295419f827909de0254012804f168e00f400540098012003e0018005001e481c4038003000a0044574800f28122e0a008c00f0006001490388071ef200448738ba48023003c0018005240e204c3b7880f0e6a00440098aa1142a26c4a39860d2316086411b82eb05da06dc52e8279026d0046008800f1e7100460018b8300220d241c28ba480232a8400180050ce6001c19f8a5d13620bb470a8a14801f000c2878b828017001400a800b003207d4339800f100e3de468b905720e6264c4d3899b00860044a5a89a8801f0064339800e803300541c281f48017005400589b5070a268a005c015033600140058019107220d40fa802d245a0de48f584eb09d21bb440388130a8e3de43b7920d06c60d940fe82608033001400f881923d6201c8358f810ba21b640fa40158042002c00a40178182007c3e18547078a006c391867323d6452c173880d08ee1e743c989150dee4e5401c818e802b0b8400a801713622f444ca401783360b840028499003247aa00ac02305c200140098011002e26c48f5819b002a201c845896520d62684058943e802f10c417080050bfe2f84407880710261f34835876f002e20ec41f8029033206543f3894b28e6383ca2b943506c100a600294fb1295005e2ff800528c20b840cd908b23c6050401b8291002d008e1708005004617fc5f083a7102625dc3b7819b29f60122011c00512fa03a44d8402185c200742cd8005004217fc16b8f45128900864be89991082253a00dc7bd1026050a00bc005002e518200cc807102641ac3b7903f009a0d9200ac0050029005e00294730b02142c00ad1a710261dbc125400f800a43dc4d4400d800e001600680290652005c00280950d660bdc91991fd24461eac02d83dd001e13e4148814b059900160148005001a005c8d98353044a088c16685311e7500360238005802e001419d894b05ae26c2002c01b002e00ac1948029002e006c00286810026025401183170d66) (q (ReplayFast.packedGroup 1 0x240cd8003000a145433986bd10261dbc1b182eb10221bb42a38365018207f42a2846509d213ac2708007001a05b40b0817502e636b4350842b29d6) (ReplayFast.packedGroup 0 0x1328001000600c412e800a8007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31257 : (runProg 6 (evenMask 217) (s31257,get4 s31257 0) p31257).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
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
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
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
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4479 := (m.poolC true [37, 42] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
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
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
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
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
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
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6033 := (m.poolC false [6, 10] [48] 0 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6075 := (m.poolC false [6, 34] [60] 0 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6185 := (m.poolC false [10, 23] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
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
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 33] [60] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h31 h32 h42 h47 h64 h78 h86 h87 h96 h106 h109 h120 h123 h124 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s31257 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z3861,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z990 4),(R (R Z5264 u87 87) u120 120),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1935,Z6130,Z1935,Z1935⟩,⟨(R u53 Z2756 53),(R Z7229 u31 31),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z213 65),Z4291,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u121 Z1276 121),Z5452,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2061,Z6470,Z2061,Z2061⟩,⟨(R u124 (R u121 Z2976 121) 124),(R (R Z7452 u64 64) u128 128),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4606 u120 120),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R Z1441 u96 96),(R Z5659 u120 120),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2320,Z6812,Z2320,Z2320⟩,⟨Z3373,(R (R Z7687 u64 64) u128 128),Z3373,Z3373⟩⟩,⟨⟨(R u78 Z704 78),(R Z5127 u86 86),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1735,(R Z5818 u109 109),Z1735,Z1735⟩,⟨Z2599,(R Z7024 u47 47),Z2599,Z2599⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3886,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u53 Z1038 53),(R (R Z5308 u87 87) u120 120),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1967,Z6218,Z1967,Z1967⟩,⟨(R u53 Z2810 53),Z7279,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z304,(R Z4354 u120 120),Z304,Z304⟩,⟨Z1316,(R Z5490 u120 120),Z1316,Z1316⟩,⟨(R u121 Z2125 121),Z6550,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R u124 (R Z3101 u123 123) 124) u128 128),(R (R (R Z7487 u47 47) u64 64) u128 128),(R (R u124 (R Z3101 u123 123) 124) u128 128),(R (R u124 (R Z3101 u123 123) 124) u128 128)⟩⟩,⟨⟨(R u4 Z557 4),Z4668,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1496,Z5687,Z1496,Z1496⟩,⟨(R u78 Z2394 78),Z6885,(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3465,(R (R Z7747 u64 64) u128 128),Z3465,Z3465⟩⟩,⟨⟨(R u78 Z797 78),(R (R Z5161 u86 86) u120 120),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1797,Z5846,Z1797,Z1797⟩,⟨Z2645,Z7070,Z2645,Z2645⟩,Z3713⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4166 u86 86),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1135,(R Z5359 u120 120),Z1135,Z1135⟩,⟨Z2007,Z6310,Z2007,Z2007⟩,⟨(R Z2883 u64 64),Z7335,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z353 4),Z4402,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1340,(R Z5528 u120 120),Z1340,Z1340⟩,⟨(R Z2215 u47 47),(R Z6662 u47 47),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3183,Z7576,Z3183,Z3183⟩⟩,⟨⟨Z599,(R (R Z5059 u86 86) u87 87),Z599,Z599⟩,⟨Z1533,Z5723,Z1533,Z1533⟩,⟨(R (R Z2475 u47 47) u64 64),Z6934,(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,⟨Z3543,Z7801,Z3543,Z3543⟩⟩,⟨⟨Z889,(R Z5186 u86 86),Z889,Z889⟩,⟨(R u4 Z1833 4),Z5990,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u124 Z2707 124),(R (R Z7117 u64 64) u128 128),(R u124 Z2707 124),(R u124 Z2707 124)⟩,Z3758⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4234 u87 87),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1205,Z5402,Z1205,Z1205⟩,⟨Z2028,Z6394,Z2028,Z2028⟩,⟨(R u121 Z2934 121),(R (R (R Z7396 u47 47) u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4488,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1389 u123 123),(R Z5564 u109 109),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨Z2242,Z6733,Z2242,Z2242⟩,⟨(R (R Z3259 u123 123) u128 128),(R (R Z7651 u64 64) u128 128),(R (R Z3259 u123 123) u128 128),(R (R Z3259 u123 123) u128 128)⟩⟩,⟨⟨(R u78 Z688 78),(R Z5082 u86 86),(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R (R u32 (R Z1628 u31 31) 32) u64 64),(R Z5789 u109 109),(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R u32 (R Z1628 u31 31) 32) u64 64)⟩,⟨(R Z2503 u128 128),Z6975,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3595,(R Z7843 u47 47),Z3595,Z3595⟩⟩,⟨⟨Z958,(R Z5229 u87 87),Z958,Z958⟩,⟨(R u53 Z1874 53),Z6058,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2739 117),(R Z7185 u47 47),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3874,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1006 68),(R (R Z5285 u87 87) u109 109),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1943,Z6150,Z1943,Z1943⟩,⟨(R u53 Z2760 53),(R Z7235 u47 47),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z225,Z4308,Z225,Z225⟩,⟨Z1282,(R Z5460 u120 120),Z1282,Z1282⟩,⟨(R Z2077 u120 120),(R Z6482 u47 47),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u57 Z3010 57),(R (R (R Z7460 u31 31) u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z517,(R (R Z4634 u109 109) u120 120),Z517,Z517⟩,⟨(R Z1471 u31 31),Z5673,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2350,(R (R Z6828 u64 64) u128 128),Z2350,Z2350⟩,⟨Z3380,(R (R Z7696 u64 64) u128 128),Z3380,Z3380⟩⟩,⟨⟨(R u15 Z716 15),(R Z5132 u86 86),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R Z1760 u106 106),(R (R Z5824 u109 109) u120 120),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2607,Z7032,Z2607,Z2607⟩,Z3682⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4126 u86 86),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1078,Z5321,Z1078,Z1078⟩,⟨Z1973,Z6234,Z1973,Z1973⟩,⟨(R u53 Z2820 53),(R (R Z7289 u64 64) u128 128),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R (R Z332 u79 79) u87 87),Z4366,(R (R Z332 u79 79) u87 87),(R (R Z332 u79 79) u87 87)⟩,⟨Z1322,Z5497,Z1322,Z1322⟩,⟨(R u42 Z2149 42),(R (R Z6567 u64 64) u128 128),(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7506,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u4 Z564 4),Z4686,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1500,Z5692,Z1500,Z1500⟩,⟨Z2435,(R Z6908 u31 31),Z2435,Z2435⟩,⟨Z3493,(R (R Z7765 u64 64) u128 128),Z3493,Z3493⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5168 u86 86) u109 109) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1808,Z5855,Z1808,Z1808⟩,⟨(R Z2663 u123 123),Z7077,(R Z2663 u123 123),(R Z2663 u123 123)⟩,Z3721⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4182 u86 86),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R Z1153 u31 31),(R Z5369 u120 120),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2011,Z6330,Z2011,Z2011⟩,⟨(R u57 Z2917 57),(R (R Z7342 u64 64) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z367 68),Z4414,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1363 u31 31),Z5535,(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2220,Z6682,Z2220,Z2220⟩,⟨(R Z3206 u128 128),(R (R Z7596 u64 64) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u78 Z631 78),(R (R (R Z5065 u86 86) u87 87) u109 109),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1592,(R Z5730 u109 109),Z1592,Z1592⟩,⟨Z2481,Z6942,Z2481,Z2481⟩,⟨Z3568,(R (R Z7811 u64 64) u128 128),Z3568,Z3568⟩⟩,⟨⟨Z905,(R Z5194 u87 87),Z905,Z905⟩,⟨(R u4 Z1838 4),Z6014,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2724 53),Z7148,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3775⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4240 u87 87) u120 120),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R (R (R (R Z1232 u86 86) u87 87) u96 96) u120 120),(R Z5408 u120 120),(R (R (R (R Z1232 u86 86) u87 87) u96 96) u120 120),(R (R (R (R Z1232 u86 86) u87 87) u96 96) u120 120)⟩,⟨Z2033,Z6422,Z2033,Z2033⟩,⟨(R u121 Z2943 121),(R (R Z7410 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4500 u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1393 u123 123),(R Z5568 u120 120),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R u42 Z2253 42),(R (R Z6747 u64 64) u128 128),(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨Z3331,(R Z7656 u31 31),Z3331,Z3331⟩⟩,⟨⟨(R u78 Z692 78),(R Z5087 u86 86),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R (R u32 Z1632 32) u64 64),Z5796,(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z6981 u64 64) u128 128),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3615,(R (R Z7851 u64 64) u128 128),Z3615,Z3615⟩⟩,⟨⟨(R Z968 u87 87),(R Z5234 u87 87),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨(R u53 Z1891 53),Z6078,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2743 117),(R Z7193 u31 31),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3878,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1013 68),(R (R Z5291 u87 87) u109 109),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1954,(R (R Z6168 u64 64) u128 128),Z1954,Z1954⟩,⟨(R u117 Z2784 117),(R Z7254 u47 47),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R Z253 u14 14),Z4314,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨Z1300,(R Z5477 u120 120),Z1300,Z1300⟩,⟨(R Z2081 u120 120),(R (R Z6492 u64 64) u128 128),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u57 Z3014 57),Z7470,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4645 u109 109),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1475,Z5678,Z1475,Z1475⟩,⟨Z2356,(R Z6850 u31 31),Z2356,Z2356⟩,⟨Z3415,(R (R (R Z7704 u31 31) u64 64) u128 128),Z3415,Z3415⟩⟩,⟨⟨(R (R (R u15 Z731 15) u31 31) u47 47),(R Z5137 u86 86),(R (R (R u15 Z731 15) u31 31) u47 47),(R (R (R u15 Z731 15) u31 31) u47 47)⟩,⟨(R Z1764 u106 106),(R Z5830 u109 109),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2611,(R (R Z7036 u64 64) u128 128),Z2611,Z2611⟩,Z3690⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4136 u86 86),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1088,Z5333,Z1088,Z1088⟩,⟨Z1977,Z6274,Z1977,Z1977⟩,⟨(R u117 Z2844 117),Z7295,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u4 Z339 4),Z4380,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1329,(R Z5505 u120 120),Z1329,Z1329⟩,⟨(R u42 Z2155 42),(R (R (R Z6598 u31 31) u64 64) u128 128),(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7540,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4702,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1505,(R Z5698 u120 120),Z1505,Z1505⟩,⟨(R (R Z2450 u79 79) u109 109),(R Z6914 u47 47),(R (R Z2450 u79 79) u109 109),(R (R Z2450 u79 79) u109 109)⟩,⟨Z3528,(R (R (R Z7781 u31 31) u64 64) u128 128),Z3528,Z3528⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5174 u86 86) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1816,(R Z5864 u120 120),Z1816,Z1816⟩,⟨Z2678,Z7087,Z2678,Z2678⟩,Z3729⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4190 u87 87),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u32 Z1184 32),(R Z5390 u109 109),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2018,(R (R Z6346 u64 64) u128 128),Z2018,Z2018⟩,⟨(R u57 Z2922 57),(R (R (R Z7369 u31 31) u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z377 68),Z4470,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1370,Z5552,Z1370,Z1370⟩,⟨Z2228,(R (R Z6698 u64 64) u128 128),Z2228,Z2228⟩,⟨Z3211,(R Z7634 u31 31),Z3211,Z3211⟩⟩,⟨⟨(R u78 Z680 78),(R (R Z5071 u86 86) u87 87),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R (R (R Z1603 u79 79) u87 87) u96 96),Z5737,(R (R (R Z1603 u79 79) u87 87) u96 96),(R (R (R Z1603 u79 79) u87 87) u96 96)⟩,⟨Z2487,Z6953,Z2487,Z2487⟩,⟨Z3578,(R (R Z7826 u64 64) u128 128),Z3578,Z3578⟩⟩,⟨⟨(R Z915 u86 86),(R Z5216 u87 87),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u68 Z1854 68),Z6030,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2728 53),(R (R Z7169 u64 64) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3782⟩⟩,⟨⟨⟨Z175,Z4256,Z175,Z175⟩,⟨(R u57 Z1239 57),Z5419,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2047,Z6442,Z2047,Z2047⟩,⟨(R u57 Z2951 57),(R Z7431 u47 47),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4511,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u32 Z1405 32),Z5576,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R u124 Z2276 124),(R Z6784 u31 31),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3341,Z7663,Z3341,Z3341⟩⟩,⟨⟨(R u78 Z696 78),(R Z5103 u86 86),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u65 Z1694 65),Z5802,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z7000 u64 64) u128 128),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3620⟩,⟨⟨(R u4 Z976 4),(R Z5251 u87 87),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 Z1909 117),(R (R Z6098 u64 64) u128 128),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2748 117),Z7197,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3882,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u53 Z1027 53),(R (R Z5299 u87 87) u120 120),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1963,Z6185,Z1963,Z1963⟩,⟨Z2806,(R (R (R Z7264 u31 31) u64 64) u128 128),Z2806,Z2806⟩⟩,⟨⟨(R Z277 u86 86),Z4346,(R Z277 u86 86),(R Z277 u86 86)⟩,⟨Z1310,(R (R Z5484 u109 109) u120 120),Z1310,Z1310⟩,⟨(R u57 (R u42 Z2089 42) 57),(R (R Z6530 u64 64) u128 128),(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨(R u124 Z3094 124),(R (R Z7478 u64 64) u128 128),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4657 u120 120),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1481,(R Z5682 u109 109),Z1481,Z1481⟩,⟨(R u42 Z2365 42),(R (R Z6873 u64 64) u128 128),(R u42 Z2365 42),(R u42 Z2365 42)⟩,⟨Z3425,(R (R (R Z7731 u47 47) u64 64) u128 128),Z3425,Z3425⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R (R Z5144 u86 86) u120 120),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z1787,(R Z5839 u120 120),Z1787,Z1787⟩,⟨Z2633,Z7048,Z2633,Z2633⟩,Z3707⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4159 u86 86) u109 109),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1100,Z5352,Z1100,Z1100⟩,⟨(R Z2001 u47 47),(R (R Z6292 u64 64) u128 128),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨Z2878,Z7303,Z2878,Z2878⟩⟩,⟨⟨(R u4 Z346 4),Z4394,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1336,(R Z5524 u109 109),Z1336,Z1336⟩,⟨Z2198,(R Z6642 u47 47),Z2198,Z2198⟩,⟨(R Z3179 u64 64),(R (R Z7563 u64 64) u128 128),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4720 u120 120),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u32 Z1513 32),(R Z5704 u120 120),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2465,Z6924,Z2465,Z2465⟩,⟨Z3536,(R (R (R Z7793 u31 31) u64 64) u128 128),Z3536,Z3536⟩⟩,⟨⟨Z879,(R (R Z5179 u86 86) u120 120),Z879,Z879⟩,⟨(R u4 Z1825 4),Z5954,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u124 Z2694 124),(R Z7109 u31 31),(R u124 Z2694 124),(R u124 Z2694 124)⟩,Z3738⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4210 u87 87),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u32 Z1191 32),(R Z5396 u109 109),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2024,Z6358,Z2024,Z2024⟩,⟨(R u57 Z2929 57),(R (R Z7387 u64 64) u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z387,Z4479,Z387,Z387⟩,⟨Z1378,(R Z5559 u109 109),Z1378,Z1378⟩,⟨(R Z2238 u123 123),(R (R Z6710 u64 64) u128 128),(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨(R (R (R Z3235 u31 31) u47 47) u64 64),(R (R Z7642 u64 64) u128 128),(R (R (R Z3235 u31 31) u47 47) u64 64),(R (R (R Z3235 u31 31) u47 47) u64 64)⟩⟩,⟨⟨(R u78 Z684 78),(R Z5077 u86 86),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u32 Z1618 32),Z5745,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2495,(R Z6968 u47 47),Z2495,Z2495⟩,⟨Z3589,(R (R Z7836 u64 64) u128 128),Z3589,Z3589⟩⟩,⟨⟨Z924,(R Z5224 u87 87),Z924,Z924⟩,⟨(R u68 Z1862 68),Z6042,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2735 53),(R Z7179 u31 31),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3791⟩⟩,⟨⟨⟨(R u1 Z182 1),Z4270,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R u121 Z1268 121),(R Z5446 u109 109),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2055,Z6454,Z2055,Z2055⟩,⟨(R u57 Z2955 57),(R (R Z7443 u64 64) u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u42 Z456 42),(R Z4540 u120 120),(R u42 Z456 42),(R u42 Z456 42)⟩,⟨(R u124 Z1429 124),(R Z5582 u120 120),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R Z2290 u106 106),(R (R Z6792 u64 64) u128 128),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3355,(R (R Z7677 u64 64) u128 128),Z3355,Z3355⟩⟩,⟨⟨(R u78 Z700 78),(R Z5109 u86 86),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1706,(R Z5812 u120 120),Z1706,Z1706⟩,⟨Z2581,(R (R Z7015 u64 64) u128 128),Z2581,Z2581⟩,Z3642⟩,⟨⟨(R u4 Z984 4),(R Z5257 u87 87),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1928,Z6114,Z1928,Z1928⟩,⟨(R u117 Z2752 117),Z7220,(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3866,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u68 Z999 68),(R Z5266 u87 87),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1937,Z6142,Z1937,Z1937⟩,⟨(R u53 Z2757 53),Z7230,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u65 Z214 65),Z4292,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u121 Z1277 121),Z5453,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2065,Z6471,Z2065,Z2065⟩,⟨(R u121 Z2977 121),(R Z7455 u31 31),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z493,(R Z4624 u109 109),Z493,Z493⟩,⟨Z1447,Z5661,Z1447,Z1447⟩,⟨(R Z2321 u47 47),Z6819,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3375,(R Z7688 u31 31),Z3375,Z3375⟩⟩,⟨⟨(R u15 Z706 15),(R Z5129 u86 86),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1741,(R (R Z5819 u109 109) u120 120),Z1741,Z1741⟩,⟨Z2601,(R (R Z7026 u64 64) u128 128),Z2601,Z2601⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3907 u87 87),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1067 117),(R (R Z5309 u87 87) u120 120),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1968,(R Z6222 u47 47),Z1968,Z1968⟩,⟨(R u53 Z2817 53),(R Z7280 u47 47),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z311,(R Z4355 u120 120),Z311,Z311⟩,⟨Z1317,Z5493,Z1317,Z1317⟩,⟨(R (R Z2131 u106 106) u109 109),Z6554,(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,⟨(R u124 (R Z3102 u123 123) 124),(R (R Z7488 u64 64) u128 128),(R u124 (R Z3102 u123 123) 124),(R u124 (R Z3102 u123 123) 124)⟩⟩,⟨⟨(R u4 Z560 4),Z4670,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1497,Z5688,Z1497,Z1497⟩,⟨(R (R Z2395 u106 106) u109 109),Z6895,(R (R Z2395 u106 106) u109 109),(R (R Z2395 u106 106) u109 109)⟩,⟨Z3467,(R (R Z7753 u64 64) u128 128),Z3467,Z3467⟩⟩,⟨⟨(R u78 Z799 78),(R (R Z5165 u86 86) u109 109),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1802,(R Z5848 u120 120),Z1802,Z1802⟩,⟨Z2649,Z7071,Z2649,Z2649⟩,Z3716⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4168 u86 86),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1141,Z5361,Z1141,Z1141⟩,⟨Z2008,Z6318,Z2008,Z2008⟩,⟨(R Z2885 u64 64),Z7337,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4405 u120 120),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1341,Z5530,Z1341,Z1341⟩,⟨Z2216,(R (R Z6670 u64 64) u128 128),Z2216,Z2216⟩,⟨(R Z3184 u64 64),(R (R Z7577 u64 64) u128 128),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨(R u15 Z612 15),(R (R Z5061 u86 86) u87 87),(R u15 Z612 15),(R u15 Z612 15)⟩,⟨(R u78 Z1536 78),(R Z5725 u109 109),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R Z2476 u47 47),(R Z6937 u31 31),(R Z2476 u47 47),(R Z2476 u47 47)⟩,⟨Z3550,(R (R Z7802 u64 64) u128 128),Z3550,Z3550⟩⟩,⟨⟨Z890,(R (R Z5188 u86 86) u120 120),Z890,Z890⟩,⟨(R u4 Z1834 4),Z5998,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R Z2715 u120 120),(R (R Z7127 u64 64) u128 128),(R Z2715 u120 120),(R Z2715 u120 120)⟩,Z3759⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4237 u87 87) u120 120),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R (R (R Z1229 u86 86) u87 87) u96 96),Z5403,(R (R (R Z1229 u86 86) u87 87) u96 96),(R (R (R Z1229 u86 86) u87 87) u96 96)⟩,⟨Z2029,(R (R Z6398 u64 64) u128 128),Z2029,Z2029⟩,⟨(R u121 Z2939 121),(R (R Z7397 u64 64) u128 128),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4490,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1390 u123 123),(R Z5565 u109 109),(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨(R u42 Z2243 42),Z6734,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R (R Z3260 u123 123) u128 128),(R Z7652 u31 31),(R (R Z3260 u123 123) u128 128),(R (R Z3260 u123 123) u128 128)⟩⟩,⟨⟨(R u78 Z689 78),(R Z5083 u86 86),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R Z5792 u109 109) u120 120),(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R u32 (R Z1629 u31 31) 32) u64 64)⟩,⟨(R Z2504 u128 128),Z6976,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3596,(R (R Z7845 u64 64) u128 128),Z3596,Z3596⟩⟩,⟨⟨(R Z964 u87 87),(R Z5230 u87 87),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R u53 Z1879 53),Z6074,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2740 117),(R (R Z7187 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3875,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1008 68),(R (R Z5286 u87 87) u109 109),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1945,Z6154,Z1945,Z1945⟩,⟨(R u53 Z2761 53),(R (R Z7237 u64 64) u128 128),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z228,Z4309,Z228,Z228⟩,⟨Z1288,Z5462,Z1288,Z1288⟩,⟨Z2078,(R (R Z6489 u64 64) u128 128),Z2078,Z2078⟩,⟨(R u57 Z3011 57),Z7462,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z529,(R Z4641 u109 109),Z529,Z529⟩,⟨Z1472,Z5674,Z1472,Z1472⟩,⟨Z2351,Z6833,Z2351,Z2351⟩,⟨Z3382,(R Z7699 u31 31),Z3382,Z3382⟩⟩,⟨⟨(R (R (R u15 Z728 15) u31 31) u47 47),(R Z5133 u86 86),(R (R (R u15 Z728 15) u31 31) u47 47),(R (R (R u15 Z728 15) u31 31) u47 47)⟩,⟨Z1761,(R Z5826 u109 109),Z1761,Z1761⟩,⟨Z2608,(R (R Z7033 u64 64) u128 128),Z2608,Z2608⟩,Z3683⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4128 u86 86),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1082,(R Z5323 u120 120),Z1082,Z1082⟩,⟨Z1974,Z6246,Z1974,Z1974⟩,⟨(R u53 Z2821 53),(R Z7290 u47 47),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R (R Z333 u79 79) u87 87),Z4374,(R (R Z333 u79 79) u87 87),(R (R Z333 u79 79) u87 87)⟩,⟨Z1325,Z5498,Z1325,Z1325⟩,⟨(R u42 Z2151 42),(R (R Z6568 u64 64) u128 128),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7508,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4690,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u32 Z1501 32),Z5693,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2444,Z6909,Z2444,Z2444⟩,⟨Z3495,(R Z7766 u47 47),Z3495,Z3495⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z5170 u86 86) u109 109),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1813,Z5856,Z1813,Z1813⟩,⟨(R Z2665 u123 123),(R Z7079 u47 47),(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z3722⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4185 u86 86),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R Z1154 u31 31),Z5371,(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨Z2012,Z6334,Z2012,Z2012⟩,⟨(R u57 Z2918 57),(R (R Z7352 u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z371 68),Z4416,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1364 u31 31),Z5537,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2222,(R (R Z6686 u64 64) u128 128),Z2222,Z2222⟩,⟨(R Z3207 u128 128),(R (R (R Z7604 u31 31) u64 64) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u78 Z633 78),(R (R Z5066 u86 86) u87 87),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R (R (R Z1600 u79 79) u87 87) u96 96),(R Z5731 u109 109),(R (R (R Z1600 u79 79) u87 87) u96 96),(R (R (R Z1600 u79 79) u87 87) u96 96)⟩,⟨Z2482,(R Z6943 u47 47),Z2482,Z2482⟩,⟨Z3570,(R (R Z7814 u64 64) u128 128),Z3570,Z3570⟩⟩,⟨⟨(R Z911 u86 86),(R (R Z5200 u87 87) u109 109),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u68 Z1848 68),(R Z6018 u47 47),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2725 53),(R (R Z7151 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3776⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4246 u87 87),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R (R (R Z1233 u87 87) u96 96) u120 120),(R Z5413 u120 120),(R (R (R Z1233 u87 87) u96 96) u120 120),(R (R (R Z1233 u87 87) u96 96) u120 120)⟩,⟨Z2034,Z6425,Z2034,Z2034⟩,⟨(R u121 Z2944 121),(R (R Z7422 u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4506,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1394,Z5571,Z1394,Z1394⟩,⟨(R u42 Z2255 42),Z6764,(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨Z3335,(R (R Z7657 u31 31) u47 47),Z3335,Z3335⟩⟩,⟨⟨(R u78 Z693 78),(R Z5090 u86 86),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1659,(R Z5798 u120 120),Z1659,Z1659⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z6991 u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3617,(R (R (R Z7852 u47 47) u64 64) u128 128),Z3617,Z3617⟩⟩,⟨⟨(R Z969 u87 87),(R Z5247 u87 87),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u117 Z1900 117),Z6086,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2744 117),Z7194,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3879,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1015 68),(R Z5292 u87 87),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1955,Z6170,Z1955,Z1955⟩,⟨(R u117 Z2785 117),(R (R Z7256 u64 64) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R Z254 u14 14),Z4322,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1302,Z5480,Z1302,Z1302⟩,⟨(R Z2082 u120 120),Z6494,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u57 Z3015 57),(R Z7471 u47 47),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z543,(R Z4647 u109 109),Z543,Z543⟩,⟨Z1476,Z5679,Z1476,Z1476⟩,⟨(R u42 Z2359 42),Z6859,(R u42 Z2359 42),(R u42 Z2359 42)⟩,⟨Z3417,(R (R Z7711 u64 64) u128 128),Z3417,Z3417⟩⟩,⟨⟨Z758,(R (R Z5140 u86 86) u109 109),Z758,Z758⟩,⟨Z1765,(R (R Z5833 u109 109) u120 120),Z1765,Z1765⟩,⟨Z2613,Z7037,Z2613,Z2613⟩,Z3691⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4142 u86 86),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1090,Z5335,Z1090,Z1090⟩,⟨Z1984,Z6278,Z1984,Z1984⟩,⟨(R u117 Z2846 117),(R Z7298 u31 31),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u4 Z340 4),Z4386,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1330,Z5508,Z1330,Z1330⟩,⟨(R u42 Z2157 42),(R (R Z6626 u64 64) u128 128),(R u42 Z2157 42),(R u42 Z2157 42)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7545 u64 64) u128 128),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4714 u120 120),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1507,Z5700,Z1507,Z1507⟩,⟨(R (R Z2451 u79 79) u109 109),(R (R Z6916 u64 64) u128 128),(R (R Z2451 u79 79) u109 109),(R (R Z2451 u79 79) u109 109)⟩,⟨Z3530,(R (R Z7784 u31 31) u47 47),Z3530,Z3530⟩⟩,⟨⟨(R u65 Z851 65),(R Z5176 u86 86),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1817,(R Z5865 u120 120),Z1817,Z1817⟩,⟨(R Z2690 u60 60),Z7091,(R Z2690 u60 60),(R Z2690 u60 60)⟩,Z3733⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4194 u87 87),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1186,(R Z5391 u109 109),Z1186,Z1186⟩,⟨Z2020,(R (R Z6348 u64 64) u128 128),Z2020,Z2020⟩,⟨(R u57 Z2926 57),(R (R Z7376 u64 64) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z378 68),Z4472,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1372,Z5554,Z1372,Z1372⟩,⟨Z2230,(R (R Z6700 u64 64) u128 128),Z2230,Z2230⟩,⟨(R (R Z3232 u47 47) u64 64),Z7639,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u78 Z681 78),(R (R Z5072 u86 86) u87 87),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R (R (R Z1604 u79 79) u87 87) u96 96),(R Z5739 u120 120),(R (R (R Z1604 u79 79) u87 87) u96 96),(R (R (R Z1604 u79 79) u87 87) u96 96)⟩,⟨Z2489,(R (R Z6958 u64 64) u128 128),Z2489,Z2489⟩,⟨Z3579,(R (R Z7829 u64 64) u128 128),Z3579,Z3579⟩⟩,⟨⟨(R Z916 u86 86),(R (R Z5218 u87 87) u120 120),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R u68 Z1857 68),Z6033,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2729 53),(R (R (R Z7171 u47 47) u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3786⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4258,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u57 Z1242 57),Z5425,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2050,(R (R Z6446 u64 64) u128 128),Z2050,Z2050⟩,⟨(R u57 (R u42 Z2952 42) 57),(R (R Z7433 u64 64) u128 128),(R u57 (R u42 Z2952 42) 57),(R u57 (R u42 Z2952 42) 57)⟩⟩,⟨⟨Z436,(R Z4522 u109 109),Z436,Z436⟩,⟨(R Z1418 u60 60),(R Z5577 u120 120),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R u124 Z2278 124),Z6785,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3351,(R (R Z7666 u64 64) u128 128),Z3351,Z3351⟩⟩,⟨⟨(R u78 Z697 78),(R Z5106 u86 86),(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R u65 Z1698 65),(R Z5803 u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7005 u31 31),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3633⟩,⟨⟨(R u4 Z978 4),(R Z5253 u87 87),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 Z1913 117),(R (R Z6100 u64 64) u128 128),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2749 117),Z7198,(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3883,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u53 Z1030 53),(R Z5301 u87 87),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1964,Z6194,Z1964,Z1964⟩,⟨(R u53 Z2807 53),(R (R Z7271 u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z281,Z4347,Z281,Z281⟩,⟨Z1311,(R Z5486 u109 109),Z1311,Z1311⟩,⟨(R u57 Z2095 57),(R (R Z6532 u64 64) u128 128),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u124 Z3098 124),(R Z7480 u47 47),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4658 u120 120),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1485,(R (R Z5683 u109 109) u120 120),Z1485,Z1485⟩,⟨Z2388,(R (R Z6877 u64 64) u128 128),Z2388,Z2388⟩,⟨Z3427,(R (R Z7732 u64 64) u128 128),Z3427,Z3427⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R (R Z5157 u86 86) u109 109),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨Z1789,Z5842,Z1789,Z1789⟩,⟨Z2634,(R (R Z7052 u64 64) u128 128),Z2634,Z2634⟩,Z3708⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4161 u86 86),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1101,Z5354,Z1101,Z1101⟩,⟨(R Z2002 u47 47),Z6294,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R Z2880 u64 64),(R Z7304 u47 47),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z347 4),Z4396,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1337,Z5525,Z1337,Z1337⟩,⟨(R Z2210 u47 47),(R (R Z6650 u64 64) u128 128),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R Z3180 u64 64),Z7567,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u68 Z589 68),Z4730,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u32 Z1515 32),Z5707,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2467,Z6926,Z2467,Z2467⟩,⟨Z3538,(R (R (R (R Z7795 u31 31) u47 47) u64 64) u128 128),Z3538,Z3538⟩⟩,⟨⟨Z882,(R Z5181 u86 86),Z882,Z882⟩,⟨(R u4 Z1827 4),Z5958,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u124 Z2700 124),Z7112,(R u124 Z2700 124),(R u124 Z2700 124)⟩,Z3739⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4222 u87 87) u109 109),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1195,Z5397,Z1195,Z1195⟩,⟨Z2025,Z6362,Z2025,Z2025⟩,⟨(R u121 Z2931 121),(R (R Z7391 u64 64) u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4480,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1379,(R Z5560 u109 109),Z1379,Z1379⟩,⟨(R Z2239 u123 123),Z6716,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R (R Z3237 u31 31) u47 47),(R Z7643 u31 31),(R (R Z3237 u31 31) u47 47),(R (R Z3237 u31 31) u47 47)⟩⟩,⟨⟨(R u78 Z685 78),(R Z5079 u86 86),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u32 Z1620 32),(R Z5748 u120 120),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2498,(R (R Z6970 u64 64) u128 128),Z2498,Z2498⟩,⟨Z3591,(R (R Z7839 u64 64) u128 128),Z3591,Z3591⟩⟩,⟨⟨Z935,(R Z5226 u87 87),Z935,Z935⟩,⟨(R u68 Z1863 68),Z6046,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2736 53),Z7180,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3792⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z4282 u109 109),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u121 Z1270 121),Z5447,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2056,Z6462,Z2056,Z2056⟩,⟨(R u57 (R u42 Z2956 42) 57),(R Z7444 u31 31),(R u57 (R u42 Z2956 42) 57),(R u57 (R u42 Z2956 42) 57)⟩⟩,⟨⟨(R Z461 u14 14),Z4546,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u124 Z1430 124),(R Z5583 u120 120),(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨(R Z2316 u47 47),Z6794,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3357,(R (R Z7681 u64 64) u128 128),Z3357,Z3357⟩⟩,⟨⟨(R u78 Z701 78),(R Z5110 u86 86),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨Z1712,(R Z5813 u120 120),Z1712,Z1712⟩,⟨Z2582,Z7018,Z2582,Z2582⟩,Z3644⟩,⟨⟨(R u4 Z986 4),(R (R Z5260 u87 87) u109 109),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1929,Z6118,Z1929,Z1929⟩,⟨Z2753,Z7223,Z2753,Z2753⟩,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3868,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z1002 68),(R (R Z5281 u87 87) u120 120),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1939,Z6145,Z1939,Z1939⟩,⟨(R u53 Z2758 53),Z7232,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4298 u120 120),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u121 Z1279 121),(R Z5456 u109 109),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2067,Z6474,Z2067,Z2067⟩,⟨(R u121 Z2979 121),(R Z7457 u31 31),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u15 Z500 15),(R Z4626 u109 109),(R u15 Z500 15),(R u15 Z500 15)⟩,⟨(R Z1469 u31 31),Z5662,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨Z2348,Z6821,Z2348,Z2348⟩,⟨Z3376,(R Z7694 u47 47),Z3376,Z3376⟩⟩,⟨⟨(R u15 Z707 15),(R (R Z5130 u86 86) u109 109),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1744,(R Z5821 u109 109),Z1744,Z1744⟩,⟨Z2602,Z7027,Z2602,Z2602⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4122 u86 86) u87 87),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1069 117),(R Z5312 u87 87),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1971,(R (R Z6230 u64 64) u128 128),Z1971,Z1971⟩,⟨(R u53 Z2818 53),(R (R Z7282 u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),(R Z4356 u120 120),(R (R Z328 u79 79) u87 87),(R (R Z328 u79 79) u87 87)⟩,⟨Z1319,Z5494,Z1319,Z1319⟩,⟨(R u42 Z2143 42),(R (R Z6565 u64 64) u128 128),(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R (R u124 (R Z3103 u123 123) 124) u128 128),Z7502,(R (R u124 (R Z3103 u123 123) 124) u128 128),(R (R u124 (R Z3103 u123 123) 124) u128 128)⟩⟩,⟨⟨(R u4 Z561 4),Z4676,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1498,(R Z5689 u120 120),Z1498,Z1498⟩,⟨Z2432,(R (R Z6900 u64 64) u128 128),Z2432,Z2432⟩,⟨Z3489,(R (R Z7758 u64 64) u128 128),Z3489,Z3489⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R (R Z5166 u86 86) u109 109),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1803,(R Z5849 u120 120),Z1803,Z1803⟩,⟨(R Z2660 u123 123),(R Z7073 u31 31),(R Z2660 u123 123),(R Z2660 u123 123)⟩,Z3718⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4174 u86 86) u120 120),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1150 u31 31),Z5362,(R Z1150 u31 31),(R Z1150 u31 31)⟩,⟨Z2009,Z6322,Z2009,Z2009⟩,⟨(R u57 Z2914 57),Z7339,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4406 u120 120),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1349,Z5531,Z1349,Z1349⟩,⟨Z2217,Z6674,Z2217,Z2217⟩,⟨Z3204,Z7586,Z3204,Z3204⟩⟩,⟨⟨(R u15 Z614 15),(R (R Z5062 u86 86) u87 87),(R u15 Z614 15),(R u15 Z614 15)⟩,⟨(R u78 Z1545 78),(R Z5726 u109 109),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R (R Z2477 u47 47) u64 64),Z6938,(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,⟨Z3563,Z7806,Z3563,Z3563⟩⟩,⟨⟨Z894,(R (R Z5189 u86 86) u120 120),Z894,Z894⟩,⟨(R u4 Z1836 4),Z6006,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2721 53),(R (R Z7136 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3762⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4238 u87 87) u120 120),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R (R (R (R Z1230 u86 86) u87 87) u96 96) u120 120),(R Z5404 u120 120),(R (R (R (R Z1230 u86 86) u87 87) u96 96) u120 120),(R (R (R (R Z1230 u86 86) u87 87) u96 96) u120 120)⟩,⟨Z2030,(R (R Z6400 u64 64) u128 128),Z2030,Z2030⟩,⟨(R u121 Z2940 121),Z7399,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4494,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1391 u123 123),Z5566,(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R u42 Z2246 42),Z6740,(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨(R Z3263 u123 123),(R Z7654 u31 31),(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨(R u78 Z690 78),(R (R Z5084 u86 86) u120 120),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R (R u32 (R Z1630 u31 31) 32) u64 64),(R Z5794 u109 109),(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R u32 (R Z1630 u31 31) 32) u64 64)⟩,⟨(R Z2505 u128 128),Z6978,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3613,(R (R (R Z7847 u47 47) u64 64) u128 128),Z3613,Z3613⟩⟩,⟨⟨(R Z966 u87 87),(R (R Z5231 u87 87) u120 120),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u53 Z1885 53),Z6075,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2741 117),Z7190,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3808⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3876,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1010 68),(R (R (R Z5288 u87 87) u109 109) u120 120),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1949,Z6162,Z1949,Z1949⟩,⟨(R u53 Z2762 53),(R (R Z7247 u64 64) u128 128),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R Z249 u14 14),Z4310,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1294,(R Z5473 u109 109),Z1294,Z1294⟩,⟨(R Z2079 u120 120),(R (R Z6490 u64 64) u128 128),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u57 Z3012 57),Z7464,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z535,(R Z4643 u109 109),Z535,Z535⟩,⟨(R Z1473 u31 31),Z5675,(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨(R u42 Z2353 42),(R (R Z6838 u64 64) u128 128),(R u42 Z2353 42),(R u42 Z2353 42)⟩,⟨Z3412,(R (R Z7702 u31 31) u47 47),Z3412,Z3412⟩⟩,⟨⟨(R (R (R u15 Z729 15) u31 31) u47 47),(R (R Z5134 u86 86) u120 120),(R (R (R u15 Z729 15) u31 31) u47 47),(R (R (R u15 Z729 15) u31 31) u47 47)⟩,⟨(R Z1762 u106 106),(R Z5827 u109 109),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2609,(R Z7034 u47 47),Z2609,Z2609⟩,Z3684⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4130 u86 86),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1084,Z5328,Z1084,Z1084⟩,⟨Z1975,Z6254,Z1975,Z1975⟩,⟨(R u53 Z2822 53),(R (R (R Z7291 u47 47) u64 64) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z334,Z4376,Z334,Z334⟩,⟨Z1326,(R Z5499 u120 120),Z1326,Z1326⟩,⟨(R u42 Z2153 42),(R Z6577 u31 31),(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7511 u64 64) u128 128),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4692,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u32 Z1502 32),(R Z5694 u120 120),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R Z2448 u109 109),Z6911,(R Z2448 u109 109),(R Z2448 u109 109)⟩,⟨Z3505,(R (R (R Z7767 u47 47) u64 64) u128 128),Z3505,Z3505⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5171 u86 86) u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1814,(R Z5859 u120 120),Z1814,Z1814⟩,⟨Z2666,(R (R Z7081 u64 64) u128 128),Z2666,Z2666⟩,Z3726⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4186 u86 86),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R Z1155 u31 31),Z5383,(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z2013,(R Z6338 u47 47),Z2013,Z2013⟩,⟨(R u57 Z2920 57),(R (R Z7361 u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z372 68),Z4418,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1366 u31 31),(R Z5538 u120 120),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2224,(R Z6690 u47 47),Z2224,Z2224⟩,⟨(R Z3208 u128 128),(R (R Z7622 u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R (R Z5067 u86 86) u87 87),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨(R (R Z1601 u87 87) u96 96),Z5732,(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨Z2484,(R (R Z6945 u64 64) u128 128),Z2484,Z2484⟩,⟨Z3574,(R (R (R Z7816 u47 47) u64 64) u128 128),Z3574,Z3574⟩⟩,⟨⟨(R Z913 u86 86),(R (R Z5204 u87 87) u120 120),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u68 Z1851 68),(R (R Z6026 u64 64) u128 128),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2726 53),(R (R Z7162 u64 64) u128 128),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3778⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4250 u87 87),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R (R (R Z1234 u86 86) u96 96) u120 120),(R Z5414 u120 120),(R (R (R Z1234 u86 86) u96 96) u120 120),(R (R (R Z1234 u86 86) u96 96) u120 120)⟩,⟨Z2038,Z6430,Z2038,Z2038⟩,⟨(R (R u121 Z2945 121) u123 123),(R Z7425 u31 31),(R (R u121 Z2945 121) u123 123),(R (R u121 Z2945 121) u123 123)⟩⟩,⟨⟨(R u65 Z428 65),Z4509,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u32 Z1395 32),Z5572,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R Z2267 u60 60),Z6779,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3337,(R Z7658 u31 31),Z3337,Z3337⟩⟩,⟨⟨(R u78 Z694 78),(R Z5096 u86 86),(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R u1 Z1663 1),Z5800,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6997,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3618⟩,⟨⟨Z970,(R Z5249 u87 87),Z970,Z970⟩,⟨(R u117 Z1903 117),(R Z6090 u47 47),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2745 117),Z7195,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3880,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1016 68),(R (R Z5294 u87 87) u120 120),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1961,Z6174,Z1961,Z1961⟩,⟨(R u117 Z2787 117),(R Z7261 u31 31),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u78 Z263 78),Z4342,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1305,(R Z5481 u109 109),Z1305,Z1305⟩,⟨Z2083,Z6509,Z2083,Z2083⟩,⟨(R u124 Z3092 124),(R (R Z7473 u64 64) u128 128),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R Z544 u79 79),Z4650,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1478,(R Z5680 u109 109),Z1478,Z1478⟩,⟨(R u42 Z2360 42),(R (R Z6862 u64 64) u128 128),(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨Z3418,(R (R Z7722 u64 64) u128 128),Z3418,Z3418⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R Z5141 u86 86),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨Z1771,(R (R Z5834 u109 109) u120 120),Z1771,Z1771⟩,⟨Z2621,Z7038,Z2621,Z2621⟩,Z3692⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4157 u86 86) u109 109),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1093,(R Z5336 u120 120),Z1093,Z1093⟩,⟨(R Z1998 u47 47),(R Z6284 u47 47),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R (R Z2857 u87 87) u120 120),Z7299,(R (R Z2857 u87 87) u120 120),(R (R Z2857 u87 87) u120 120)⟩⟩,⟨⟨(R u4 Z341 4),Z4388,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1331,Z5521,Z1331,Z1331⟩,⟨(R u42 Z2161 42),Z6634,(R u42 Z2161 42),(R u42 Z2161 42)⟩,⟨Z3158,(R (R Z7551 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨(R u68 Z583 68),(R Z4716 u120 120),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1509,Z5701,Z1509,Z1509⟩,⟨(R (R Z2453 u79 79) u109 109),Z6920,(R (R Z2453 u79 79) u109 109),(R (R Z2453 u79 79) u109 109)⟩,⟨Z3531,(R (R (R Z7786 u31 31) u64 64) u128 128),Z3531,Z3531⟩⟩,⟨⟨Z859,(R Z5177 u86 86),Z859,Z859⟩,⟨Z1818,Z5868,Z1818,Z1818⟩,⟨(R Z2691 u60 60),(R (R Z7094 u64 64) u128 128),(R Z2691 u60 60),(R Z2691 u60 60)⟩,Z3735⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4198 u87 87),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u32 Z1187 32),(R (R Z5393 u109 109) u120 120),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2021,Z6350,Z2021,Z2021⟩,⟨(R u57 Z2927 57),(R Z7380 u47 47),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z379 68),Z4477,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1373,(R Z5555 u120 120),Z1373,Z1373⟩,⟨Z2233,(R (R (R Z6706 u47 47) u64 64) u128 128),Z2233,Z2233⟩,⟨(R (R Z3233 u31 31) u64 64),(R Z7640 u47 47),(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩,⟨⟨(R u78 Z682 78),(R Z5074 u86 86),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R (R Z1605 u79 79) u87 87),Z5741,(R (R Z1605 u79 79) u87 87),(R (R Z1605 u79 79) u87 87)⟩,⟨Z2491,Z6965,Z2491,Z2491⟩,⟨Z3583,(R (R (R Z7831 u47 47) u64 64) u128 128),Z3583,Z3583⟩⟩,⟨⟨Z917,(R Z5220 u87 87),Z917,Z917⟩,⟨(R u68 Z1859 68),Z6034,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2731 53),(R (R Z7172 u64 64) u128 128),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3787⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4266,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u57 Z1248 57),(R Z5427 u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2052,(R (R Z6448 u64 64) u128 128),Z2052,Z2052⟩,⟨(R u57 Z2953 57),(R Z7435 u31 31),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z440,Z4530,Z440,Z440⟩,⟨Z1423,Z5579,Z1423,Z1423⟩,⟨(R u124 Z2285 124),Z6787,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨Z3352,(R (R Z7672 u64 64) u128 128),Z3352,Z3352⟩⟩,⟨⟨(R u78 Z698 78),(R (R Z5107 u86 86) u109 109),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u65 Z1700 65),Z5806,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2560,(R (R (R Z7008 u31 31) u64 64) u128 128),Z2560,Z2560⟩,Z3635⟩,⟨⟨(R u4 Z980 4),(R (R Z5254 u87 87) u120 120),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1919 u109 109),Z6102,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u117 Z2750 117),(R Z7199 u47 47),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3884,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u53 Z1032 53),(R (R Z5303 u87 87) u120 120),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1965,Z6206,Z1965,Z1965⟩,⟨(R u53 Z2808 53),Z7274,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u15 Z290 15),Z4350,(R u15 Z290 15),(R u15 Z290 15)⟩,⟨Z1313,(R Z5487 u109 109),Z1313,Z1313⟩,⟨(R u57 Z2102 57),Z6538,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R u124 (R Z3099 u123 123) 124) u128 128),(R (R Z7482 u64 64) u128 128),(R (R u124 (R Z3099 u123 123) 124) u128 128),(R (R u124 (R Z3099 u123 123) 124) u128 128)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4659 u120 120),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1487,(R Z5685 u109 109),Z1487,Z1487⟩,⟨(R u78 Z2389 78),(R (R Z6880 u64 64) u128 128),(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨Z3430,(R (R (R Z7740 u31 31) u64 64) u128 128),Z3430,Z3430⟩⟩,⟨⟨(R u32 Z777 32),(R Z5158 u86 86),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1792,(R Z5843 u120 120),Z1792,Z1792⟩,⟨Z2635,Z7053,Z2635,Z2635⟩,Z3710⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4162 u86 86),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1130,(R Z5355 u109 109),Z1130,Z1130⟩,⟨(R Z2003 u47 47),Z6298,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R Z2881 u64 64),(R (R Z7306 u64 64) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z351 4),Z4398,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1338,Z5526,Z1338,Z1338⟩,⟨(R Z2212 u47 47),Z6654,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R Z3181 u64 64),Z7574,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z5057 u86 86) u87 87),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1518,(R Z5717 u109 109),Z1518,Z1518⟩,⟨Z2469,Z6928,Z2469,Z2469⟩,⟨Z3539,(R (R (R Z7796 u31 31) u64 64) u128 128),Z3539,Z3539⟩⟩,⟨⟨Z885,(R Z5182 u86 86),Z885,Z885⟩,⟨(R u4 Z1828 4),Z5970,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u124 Z2701 124),Z7114,(R u124 Z2701 124),(R u124 Z2701 124)⟩,Z3741⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4226 u87 87),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u32 Z1197 32),(R Z5399 u120 120),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2026,Z6377,Z2026,Z2026⟩,⟨(R u121 Z2932 121),(R (R Z7394 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4482 u109 109),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1381,(R Z5561 u109 109),Z1381,Z1381⟩,⟨(R Z2240 u123 123),Z6719,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨Z3257,Z7644,Z3257,Z3257⟩⟩,⟨⟨(R u78 Z686 78),(R (R Z5080 u86 86) u109 109),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u32 Z1623 32),(R Z5749 u120 120),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R Z2501 u128 128),(R Z6973 u31 31),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3593,(R (R (R Z7841 u47 47) u64 64) u128 128),Z3593,Z3593⟩⟩,⟨⟨Z938,(R (R Z5227 u87 87) u109 109),Z938,Z938⟩,⟨(R u68 Z1864 68),Z6050,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2737 117),Z7182,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z206 65),Z4286,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u121 Z1271 121),Z5448,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2058,Z6463,Z2058,Z2058⟩,⟨(R u124 (R u121 Z2973 121) 124),Z7449,(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R u78 Z472 78),Z4596,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u124 Z1435 124),Z5586,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R Z2318 u47 47),Z6800,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3359,(R (R Z7684 u64 64) u128 128),Z3359,Z3359⟩⟩,⟨⟨(R u78 Z702 78),(R (R Z5111 u86 86) u120 120),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u42 Z1720 42),Z5816,(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨Z2585,(R Z7019 u47 47),Z2585,Z2585⟩,Z3649⟩,⟨⟨(R u4 Z987 4),(R Z5261 u87 87),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1931,Z6122,Z1931,Z1931⟩,⟨(R u53 Z2754 53),(R Z7224 u47 47),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3873,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1004 68),(R Z5283 u87 87),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1942,Z6146,Z1942,Z1942⟩,⟨(R u53 Z2759 53),Z7234,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z219 65),Z4306,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u121 Z1280 121),Z5458,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2071,Z6478,Z2071,Z2071⟩,⟨(R u121 Z2981 121),(R (R Z7458 u31 31) u47 47),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u15 Z512 15),(R Z4630 u109 109),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R Z1470 u31 31),(R Z5672 u109 109),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u42 Z2349 42),Z6823,(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨Z3378,Z7695,Z3378,Z3378⟩⟩,⟨⟨(R u15 Z710 15),(R Z5131 u86 86),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1750,(R Z5822 u109 109),Z1750,Z1750⟩,⟨Z2606,(R (R Z7030 u64 64) u128 128),Z2606,Z2606⟩,Z3680⟩⟩,⟨⟨⟨Z35,(R (R Z4124 u86 86) u87 87),Z35,Z35⟩,⟨(R (R Z1070 u86 86) u87 87),Z5320,(R (R Z1070 u86 86) u87 87),(R (R Z1070 u86 86) u87 87)⟩,⟨Z1972,(R (R Z6232 u64 64) u128 128),Z1972,Z1972⟩,⟨(R u53 Z2819 53),(R (R Z7286 u64 64) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z329 u79 79),Z4362,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1320,(R Z5495 u120 120),Z1320,Z1320⟩,⟨(R u42 Z2147 42),(R (R Z6566 u64 64) u128 128),(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7503 u31 31),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4678 u120 120),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1499,Z5691,Z1499,Z1499⟩,⟨Z2433,Z6905,Z2433,Z2433⟩,⟨Z3491,(R (R Z7762 u64 64) u128 128),Z3491,Z3491⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5167 u86 86) u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1805,Z5852,Z1805,Z1805⟩,⟨(R Z2661 u123 123),Z7076,(R Z2661 u123 123),(R Z2661 u123 123)⟩,Z3719⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4176 u86 86) u120 120),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1151 u31 31),(R Z5365 u109 109),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨Z2010,Z6326,Z2010,Z2010⟩,⟨(R u57 Z2916 57),(R Z7340 u47 47),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4408 u120 120),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1355,(R Z5534 u109 109),Z1355,Z1355⟩,⟨Z2219,(R Z6678 u47 47),Z2219,Z2219⟩,⟨(R Z3205 u128 128),(R (R Z7587 u64 64) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u15 Z615 15),(R (R Z5064 u86 86) u87 87),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R (R Z1548 u86 86) u96 96),(R (R Z5728 u109 109) u120 120),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R (R Z2478 u47 47) u64 64),Z6940,(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,⟨Z3566,(R (R Z7807 u64 64) u128 128),Z3566,Z3566⟩⟩,⟨⟨Z899,(R Z5192 u86 86),Z899,Z899⟩,⟨(R u4 Z1837 4),Z6010,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2722 53),Z7146,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3763⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4239 u87 87) u120 120),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R (R (R Z1231 u86 86) u87 87) u120 120),Z5407,(R (R (R Z1231 u86 86) u87 87) u120 120),(R (R (R Z1231 u86 86) u87 87) u120 120)⟩,⟨Z2032,Z6410,Z2032,Z2032⟩,⟨(R u121 Z2942 121),(R Z7402 u31 31),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4498 u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1392 u123 123),Z5567,(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨Z2249,Z6742,Z2249,Z2249⟩,⟨Z3317,(R Z7655 u31 31),Z3317,Z3317⟩⟩,⟨⟨(R u78 Z691 78),(R Z5086 u86 86),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R (R u32 (R Z1631 u31 31) 32) u64 64),(R Z5795 u109 109),(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R u32 (R Z1631 u31 31) 32) u64 64)⟩,⟨(R Z2506 u128 128),(R Z6979 u47 47),(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3614,(R (R (R Z7850 u47 47) u64 64) u128 128),Z3614,Z3614⟩⟩,⟨⟨Z967,(R Z5233 u87 87),Z967,Z967⟩,⟨(R u53 Z1888 53),Z6077,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2742 117),Z7191,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3809⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3877,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u68 Z1012 68),(R (R Z5290 u87 87) u109 109),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1952,(R (R Z6166 u64 64) u128 128),Z1952,Z1952⟩,⟨(R u53 Z2763 53),Z7253,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z250 u14 14),Z4311,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1299,Z5475,Z1299,Z1299⟩,⟨(R Z2080 u120 120),(R (R Z6491 u64 64) u128 128),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u57 Z3013 57),(R (R Z7467 u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R Z540 u79 79),(R Z4644 u109 109),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1474,(R Z5676 u120 120),Z1474,Z1474⟩,⟨(R u42 Z2354 42),(R (R Z6847 u64 64) u128 128),(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨Z3413,(R Z7703 u31 31),Z3413,Z3413⟩⟩,⟨⟨(R (R (R u15 Z730 15) u31 31) u47 47),(R Z5136 u86 86),(R (R (R u15 Z730 15) u31 31) u47 47),(R (R (R u15 Z730 15) u31 31) u47 47)⟩,⟨(R Z1763 u106 106),(R (R Z5828 u109 109) u120 120),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2610,(R (R (R Z7035 u47 47) u64 64) u128 128),Z2610,Z2610⟩,Z3686⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4134 u86 86),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1087,(R Z5332 u109 109),Z1087,Z1087⟩,⟨Z1976,Z6270,Z1976,Z1976⟩,⟨(R u117 Z2843 117),(R (R Z7292 u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z335 4),Z4378,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1328,(R Z5504 u120 120),Z1328,Z1328⟩,⟨(R u42 Z2154 42),(R (R Z6590 u31 31) u47 47),(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7530 u64 64) u128 128),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4694 u120 120),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u32 Z1504 32),Z5697,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R (R Z2449 u79 79) u109 109),Z6913,(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,⟨Z3527,(R (R Z7768 u64 64) u128 128),Z3527,Z3527⟩⟩,⟨⟨(R u65 Z845 65),(R Z5172 u86 86),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1815,Z5862,Z1815,Z1815⟩,⟨Z2667,Z7083,Z2667,Z2667⟩,Z3727⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4187 u86 86),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1182,(R Z5386 u120 120),Z1182,Z1182⟩,⟨Z2014,Z6342,Z2014,Z2014⟩,⟨(R u57 Z2921 57),(R (R Z7367 u31 31) u47 47),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z373 68),Z4420,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1368,Z5540,Z1368,Z1368⟩,⟨Z2226,Z6694,Z2226,Z2226⟩,⟨Z3209,(R (R (R Z7631 u47 47) u64 64) u128 128),Z3209,Z3209⟩⟩,⟨⟨(R u78 Z679 78),(R (R (R Z5069 u86 86) u87 87) u120 120),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R (R Z1602 u79 79) u96 96),(R Z5734 u120 120),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2485,Z6947,Z2485,Z2485⟩,⟨Z3575,(R (R Z7822 u64 64) u128 128),Z3575,Z3575⟩⟩,⟨⟨Z914,(R Z5206 u87 87),Z914,Z914⟩,⟨(R u68 Z1853 68),(R (R Z6028 u64 64) u128 128),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2727 53),(R (R Z7166 u64 64) u128 128),(R u53 Z2727 53),(R u53 Z2727 53)⟩,Z3780⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4254,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1235,Z5417,Z1235,Z1235⟩,⟨Z2044,Z6434,Z2044,Z2044⟩,⟨Z2946,Z7428,Z2946,Z2946⟩⟩,⟨⟨(R u65 Z430 65),Z4510,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u32 Z1399 32),(R Z5573 u120 120),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u124 Z2274 124),Z6781,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3339,(R (R (R Z7659 u31 31) u64 64) u128 128),Z3339,Z3339⟩⟩,⟨⟨(R u78 Z695 78),(R (R Z5098 u86 86) u120 120),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u65 Z1689 65),Z5801,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6998 u47 47),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3619⟩,⟨⟨(R u4 Z973 4),(R (R Z5250 u87 87) u109 109),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1907 117),Z6094,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2747 117),Z7196,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3881,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1023,(R Z5296 u87 87),Z1023,Z1023⟩,⟨Z1962,Z6182,Z1962,Z1962⟩,⟨(R (R Z2805 u86 86) u120 120),(R (R Z7262 u31 31) u47 47),(R (R Z2805 u86 86) u120 120),(R (R Z2805 u86 86) u120 120)⟩⟩,⟨⟨(R u78 Z269 78),Z4345,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1308,(R Z5482 u109 109),Z1308,Z1308⟩,⟨(R u57 (R u42 Z2086 42) 57),Z6518,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R u124 Z3093 124),Z7475,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R Z545 u79 79),Z4652,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1479,(R Z5681 u109 109),Z1479,Z1479⟩,⟨Z2362,(R (R Z6868 u64 64) u128 128),Z2362,Z2362⟩,⟨Z3422,(R (R Z7729 u64 64) u128 128),Z3422,Z3422⟩⟩,⟨⟨(R u15 Z765 15),(R Z5142 u86 86),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1782,(R Z5837 u109 109),Z1782,Z1782⟩,⟨Z2623,Z7042,Z2623,Z2623⟩,Z3696⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4158 u86 86) u109 109),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1098,Z5338,Z1098,Z1098⟩,⟨Z2000,(R (R Z6290 u64 64) u128 128),Z2000,Z2000⟩,⟨Z2865,Z7301,Z2865,Z2865⟩⟩,⟨⟨(R u4 Z345 4),(R Z4392 u109 109),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1335,Z5523,Z1335,Z1335⟩,⟨Z2189,Z6638,Z2189,Z2189⟩,⟨Z3175,(R (R Z7556 u64 64) u128 128),Z3175,Z3175⟩⟩,⟨⟨(R u68 Z586 68),(R Z4718 u120 120),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u32 Z1511 32),(R Z5703 u120 120),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2454,(R Z6923 u31 31),Z2454,Z2454⟩,⟨Z3534,(R (R Z7788 u31 31) u47 47),Z3534,Z3534⟩⟩,⟨⟨Z864,(R Z5178 u86 86),Z864,Z864⟩,⟨(R u4 Z1822 4),(R Z5871 u120 120),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2692 u60 60),Z7108,(R Z2692 u60 60),(R Z2692 u60 60)⟩,Z3737⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4206 u87 87),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u32 Z1190 32),(R Z5395 u109 109),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2023,Z6354,Z2023,Z2023⟩,⟨(R u57 Z2928 57),(R Z7385 u47 47),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z384,Z4478,Z384,Z384⟩,⟨Z1375,Z5558,Z1375,Z1375⟩,⟨(R Z2236 u123 123),(R (R (R Z6708 u47 47) u64 64) u128 128),(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨(R (R (R Z3234 u31 31) u47 47) u64 64),Z7641,(R (R (R Z3234 u31 31) u47 47) u64 64),(R (R (R Z3234 u31 31) u47 47) u64 64)⟩⟩,⟨⟨(R u78 Z683 78),(R Z5076 u86 86),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u32 Z1617 32),(R Z5743 u120 120),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2493,Z6967,Z2493,Z2493⟩,⟨Z3585,(R (R Z7832 u64 64) u128 128),Z3585,Z3585⟩⟩,⟨⟨Z922,(R Z5223 u87 87),Z922,Z922⟩,⟨(R u68 Z1860 68),Z6038,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2732 53),Z7176,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3789⟩⟩,⟨⟨⟨(R u1 Z181 1),Z4267,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u121 Z1265 121),Z5445,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2053,Z6453,Z2053,Z2053⟩,⟨(R u57 (R u42 Z2954 42) 57),(R Z7441 u47 47),(R u57 (R u42 Z2954 42) 57),(R u57 (R u42 Z2954 42) 57)⟩⟩,⟨⟨(R u42 Z450 42),(R Z4538 u120 120),(R u42 Z450 42),(R u42 Z450 42)⟩,⟨(R u124 Z1424 124),Z5580,(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R u124 Z2287 124),Z6789,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z3353,(R Z7675 u47 47),Z3353,Z3353⟩⟩,⟨⟨(R u78 Z699 78),(R Z5108 u86 86),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u65 Z1703 65),(R Z5807 u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2576,Z7010,Z2576,Z2576⟩,Z3641⟩,⟨⟨(R u4 Z982 4),(R Z5256 u87 87),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1924,Z6110,Z1924,Z1924⟩,⟨(R u117 Z2751 117),(R (R Z7201 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3885,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u53 Z1033 53),(R Z5305 u87 87),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z1966,Z6214,Z1966,Z1966⟩,⟨(R u53 Z2809 53),(R Z7275 u47 47),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u15 Z301 15),(R Z4353 u120 120),(R u15 Z301 15),(R u15 Z301 15)⟩,⟨Z1315,Z5488,Z1315,Z1315⟩,⟨(R u121 Z2123 121),Z6546,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R u124 (R Z3100 u123 123) 124) u128 128),(R (R Z7485 u64 64) u128 128),(R (R u124 (R Z3100 u123 123) 124) u128 128),(R (R u124 (R Z3100 u123 123) 124) u128 128)⟩⟩,⟨⟨(R u4 Z555 4),Z4666,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1495,(R Z5686 u109 109),Z1495,Z1495⟩,⟨(R u78 Z2390 78),(R (R Z6883 u64 64) u128 128),(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨Z3462,Z7744,Z3462,Z3462⟩⟩,⟨⟨(R u32 Z778 32),(R Z5159 u86 86),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z1796,Z5845,Z1796,Z1796⟩,⟨Z2639,(R (R Z7067 u64 64) u128 128),Z2639,Z2639⟩,Z3712⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4163 u86 86),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1132,Z5356,Z1132,Z1132⟩,⟨Z2004,Z6302,Z2004,Z2004⟩,⟨Z2882,(R (R Z7331 u64 64) u128 128),Z2882,Z2882⟩⟩,⟨⟨(R u4 Z352 4),Z4400,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1339,Z5527,Z1339,Z1339⟩,⟨Z2213,Z6658,Z2213,Z2213⟩,⟨(R Z3182 u64 64),(R Z7575 u47 47),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z5058 u86 86) u87 87),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u78 Z1532 78),(R Z5721 u120 120),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2472,(R (R Z6931 u64 64) u128 128),Z2472,Z2472⟩,⟨Z3540,Z7799,Z3540,Z3540⟩⟩,⟨⟨Z887,(R (R Z5183 u86 86) u120 120),Z887,Z887⟩,⟨(R u4 Z1831 4),Z5982,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u124 Z2706 124),(R Z7115 u47 47),(R u124 Z2706 124),(R u124 Z2706 124)⟩,Z3756⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4230 u87 87),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u32 Z1200 32),Z5401,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2027,Z6386,Z2027,Z2027⟩,⟨(R u121 Z2933 121),(R Z7395 u47 47),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4487,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1384,(R (R Z5562 u109 109) u120 120),Z1384,Z1384⟩,⟨(R Z2241 u123 123),Z6725,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨(R (R Z3258 u123 123) u128 128),(R Z7649 u47 47),(R (R Z3258 u123 123) u128 128),(R (R Z3258 u123 123) u128 128)⟩⟩,⟨⟨(R u78 Z687 78),(R Z5081 u86 86),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u32 (R Z1627 u31 31) 32),Z5752,(R u32 (R Z1627 u31 31) 32),(R u32 (R Z1627 u31 31) 32)⟩,⟨Z2502,Z6974,Z2502,Z2502⟩,⟨Z3594,(R (R Z7842 u64 64) u128 128),Z3594,Z3594⟩⟩,⟨⟨Z941,(R Z5228 u87 87),Z941,Z941⟩,⟨Z1871,Z6054,Z1871,Z1871⟩,⟨(R u117 Z2738 117),Z7184,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3801⟩⟩,⟨⟨⟨(R u65 Z212 65),Z4290,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u121 Z1274 121),(R Z5450 u120 120),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2060,Z6469,Z2060,Z2060⟩,⟨(R u124 (R u121 Z2974 121) 124),(R Z7450 u47 47),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R u78 Z478 78),Z4600,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u124 Z1436 124),Z5654,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R Z2319 u47 47),(R (R Z6805 u64 64) u128 128),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3372,(R (R (R Z7686 u47 47) u64 64) u128 128),Z3372,Z3372⟩⟩,⟨⟨(R u78 Z703 78),(R Z5113 u86 86),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u42 Z1729 42),(R Z5817 u109 109),(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨Z2598,(R (R Z7021 u64 64) u128 128),Z2598,Z2598⟩,Z3651⟩,⟨⟨(R u4 Z989 4),(R Z5263 u87 87),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1933,Z6126,Z1933,Z1933⟩,⟨(R u53 Z2755 53),(R (R Z7226 u64 64) u128 128),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3854⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31257 ok31257)
