import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s27102 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 8926511188) (lf 90117) (lf 90117)) (node (lf 3288686629) (lf 9298194966416557129828) (lf 3288686629) (lf 3288686629)) (node (lf 1513271052884049936) (lf 6493974567954688507918) (lf 1513271052884049936) (lf 1513271052884049936)) (lf 1040507)) (node (node (lf 11476770955) (lf 1080959575597416494) (lf 11476770955) (lf 11476770955)) (node (lf 12550824083) (lf 1022420479572934678) (lf 12550824083) (lf 12550824083)) (node (lf 1876195) (lf 7305658333195195957270) (lf 1876195) (lf 1876195)) (lf 3227943)) (node (node (lf 12147925139) (lf 8855274924974350483510) (lf 12147925139) (lf 12147925139)) (node (lf 9224227824150620029098) (lf 1022435874480783408) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 909355) (lf 936849888300892192) (lf 909355) (lf 909355)) (lf 3318163)) (node (node (lf 1319065) (lf 1135019264605585484) (lf 1319065) (lf 1319065)) (node (lf 7047028807) (lf 1044959922616074328) (lf 7047028807) (lf 7047028807)) (node (lf 132506789224625) (lf 1153029268558086192) (lf 132506789224625) (lf 132506789224625)) (lf 95666572345390))) (node (node (node (lf 1597603) (lf 131948912263173) (lf 1597603) (lf 1597603)) (node (lf 11142328842871013457958) (lf 1022420478901846028) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 51133264076883) (lf 936849887092932622) (lf 51133264076883) (lf 51133264076883)) (lf 9445872513900345131196)) (node (node (lf 9961448974183116652550) (lf 1080959576537169966) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 134702859460773) (lf 1044959918455324698) (lf 134702859460773) (lf 134702859460773)) (node (lf 9003056068993060733092) (lf 882809990636142614) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3424567)) (node (node (lf 5972893719) (lf 100064014549046) (lf 5972893719) (lf 5972893719)) (node (lf 12685107381) (lf 16845832284) (lf 12685107381) (lf 12685107381)) (node (lf 2056395) (lf 7231916400593078714404) (lf 2056395) (lf 2056395)) (lf 3408241)) (node (node (lf 810740302977712260) (lf 9298194953222417596492) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 15638143177) (lf 1153003977374351372) (lf 15638143177) (lf 15638143177)) (node (lf 679987) (lf 118760007991384) (lf 679987) (lf 679987)) (lf 918834388467810358))) (node (node (node (lf 1368199) (lf 1135033558256893959) (lf 1368199) (lf 1368199)) (node (lf 1450033) (lf 846754801915494414) (lf 1450033) (lf 1450033)) (node (lf 1777753) (lf 675621314140225556) (lf 1777753) (lf 1777753)) (lf 3482023)) (node (node (lf 10805715087) (lf 918833286070501428) (lf 10805715087) (lf 10805715087)) (node (lf 105015777091735) (lf 1022408385884373028) (lf 105015777091735) (lf 105015777091735)) (node (lf 9076870067985174806694) (lf 6936768489915630878746) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3227973)) (node (node (lf 6107127819) (lf 8412634134196832010298) (lf 6107127819) (lf 6107127819)) (node (lf 13624713411) (lf 124807186972732) (lf 13624713411) (lf 13624713411)) (node (lf 16980517101) (lf 972867685640241188) (lf 16980517101) (lf 16980517101)) (lf 3539321)) (node (node (lf 127005875298467) (lf 1035953265466703956) (lf 127005875298467) (lf 127005875298467)) (node (lf 51132727140365) (lf 792710506405560332) (lf 51132727140365) (lf 51132727140365)) (node (lf 1728691) (lf 140750240579644) (lf 1728691) (lf 1728691)) (lf 102263507894330))) (node (node (node (lf 1187973) (lf 810743596210094126) (lf 1187973) (lf 1187973)) (node (lf 1466419) (lf 1130500273425743892) (lf 1466419) (lf 1466419)) (node (lf 68725718556749) (lf 140749837598740) (lf 68725718556749) (lf 68725718556749)) (lf 3178773)) (node (node (lf 10134659219) (lf 1026919677798596660) (lf 10134659219) (lf 10134659219)) (node (lf 833265998702641304) (lf 846767996055027750) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 132506789388489) (lf 936833391063072794) (lf 132506789388489) (lf 132506789388489)) (lf 3375445)) (node (node (lf 12684796045) (lf 1026922976333479994) (lf 12684796045) (lf 12684796045)) (node (lf 1026930679425286276) (lf 1022435875822960708) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040911023) (lf 1044936280431722544) (lf 16040911023) (lf 16040911023)) (lf 3539327)) (node (node (lf 15637749927) (lf 1135032458745249878) (lf 15637749927) (lf 15637749927)) (node (lf 14027415695) (lf 140750240186380) (lf 14027415695) (lf 14027415695)) (node (lf 1040503) (lf 118760007237720) (lf 1040503) (lf 1040503)) (lf 112158642372613)))) (node (node (node (node (lf 1138821) (lf 9060434006) (lf 1138821) (lf 1138821)) (node (lf 3288637453) (lf 1135032458879664228) (lf 3288637453) (lf 3288637453)) (node (lf 1712329) (lf 1153009475066789902) (lf 1712329) (lf 1712329)) (lf 2056379)) (node (node (lf 13624270987) (lf 1135002771931185198) (lf 13624270987) (lf 13624270987)) (node (lf 11363464594523139899412) (lf 1022431474689376278) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 1876069) (lf 7969786155846221561878) (lf 1876069) (lf 1876069)) (lf 3391789)) (node (node (lf 5838675991) (lf 8412634131997808754742) (lf 5838675991) (lf 5838675991)) (node (lf 9224227823600260169882) (lf 1044959919931719728) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 109412288176133264657432618) (lf 846764697050382368) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3424613)) (node (node (lf 3422871587) (lf 1035940071327055948) (lf 3422871587) (lf 3422871587)) (node (lf 5973352521) (lf 17181728860) (lf 5973352521) (lf 5973352521)) (node (lf 8892402629997261095088) (lf 972874282710007856) (lf 8892402629997261095088) (lf 8892402629997261095088)) (lf 1026919677798285317))) (node (node (node (lf 303109) (lf 8926511194) (lf 303109) (lf 303109)) (node (lf 105015240155303) (lf 1022435872064864268) (lf 105015240155303) (lf 105015240155303)) (node (lf 51133264076869) (lf 846754801445732366) (lf 51133264076869) (lf 51133264076869)) (lf 1720444884832141422)) (node (node (lf 1187857) (lf 8855256909476329340980) (lf 1187857) (lf 1187857)) (node (lf 9002857885867424759956) (lf 124806919094304) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 57731273252903) (lf 882787996511272982) (lf 57731273252903) (lf 57731273252903)) (lf 3473723)) (node (node (lf 10268893333) (lf 100064014581814) (lf 10268893333) (lf 10268893333)) (node (lf 138551150198964) (lf 17181376635) (lf 138551150198964) (lf 138551150198964)) (node (lf 1941613) (lf 104465954013220) (lf 1941613) (lf 1941613)) (lf 3539313)) (node (node (lf 1026919682362613892) (lf 1135019264740130892) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 6107521091) (lf 7674566187574735667212) (lf 6107521091) (lf 6107521091)) (node (lf 2007267) (lf 936856486981271620) (lf 2007267) (lf 2007267)) (lf 1135007170581987382))) (node (node (node (lf 204817) (lf 126452897923174) (lf 204817) (lf 204817)) (node (lf 7583703087) (lf 1022431474152505358) (lf 7583703087) (lf 7583703087)) (node (lf 5973385289) (lf 828752501322055700) (lf 5973385289) (lf 5973385289)) (lf 3178761)) (node (node (lf 11879456909) (lf 9298077846437966217268) (lf 11879456909) (lf 11879456909)) (node (lf 135802102669463) (lf 1022420480512458788) (lf 135802102669463) (lf 135802102669463)) (node (lf 7584161895) (lf 846777895350665242) (lf 7584161895) (lf 7584161895)) (lf 3211591)) (node (node (lf 12550627475) (lf 102260353433658) (lf 12550627475) (lf 12550627475)) (node (lf 8338874188302428700867) (lf 140750105632828) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16980484301) (lf 104465954029606) (lf 16980484301) (lf 16980484301)) (lf 3391869)) (node (node (lf 8486322021408760414342) (lf 1080990361923141716) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 100344827939107644646129676) (lf 104465953816588) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 958565) (lf 936852082760745020) (lf 958565) (lf 958565)) (lf 112155823800327))) (node (node (node (lf 1253521) (lf 810743598894448686) (lf 1253521) (lf 1253521)) (node (lf 3557187603) (lf 1022424877485293588) (lf 3557187603) (lf 3557187603)) (node (lf 2105553) (lf 140747421220884) (lf 2105553) (lf 2105553)) (lf 3326229)) (node (node (lf 10403111059) (lf 98964502954036) (lf 10403111059) (lf 10403111059)) (node (lf 101717040758936) (lf 1130522264866586662) (lf 101717040758936) (lf 101717040758936)) (node (lf 8855486620552901755048) (lf 855774099891585056) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3359063)) (node (node (lf 103364428988556) (lf 8855464078357723643962) (lf 103364428988556) (lf 103364428988556)) (node (lf 56630687899719) (lf 1022431477910601798) (lf 56630687899719) (lf 56630687899719)) (node (lf 62129454063665) (lf 7305757426680649449520) (lf 62129454063665) (lf 62129454063665)) (lf 95666437783598)) (node (node (lf 12416589993) (lf 131949851967574) (lf 12416589993) (lf 12416589993)) (node (lf 1712271) (lf 1153002877996924942) (lf 1712271) (lf 1712271)) (node (lf 8523800679) (lf 1153035866970128452) (lf 8523800679) (lf 8523800679)) (lf 9060401236)))) (node (node (node (node (lf 1204359) (lf 131950455947350) (lf 1204359) (lf 1204359)) (node (lf 11068316686594471133196) (lf 1135039055949430896) (lf 11068316686594471133196) (lf 11068316686594471133196)) (node (lf 16174948553) (lf 828759097989267470) (lf 16174948553) (lf 16174948553)) (lf 14020088513050675216444)) (node (node (lf 1155085) (lf 95665968070702) (lf 1155085) (lf 1155085)) (node (lf 11363716799950764670996) (lf 1022405086678351898) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 107598678076771388835266596) (lf 104465953898518) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3359023)) (node (node (lf 100615582834835) (lf 100061598613558) (lf 100615582834835) (lf 100615582834835)) (node (lf 8389107771) (lf 138001327259708) (lf 8389107771) (lf 8389107771)) (node (lf 1941707) (lf 1153029267484344352) (lf 1941707) (lf 1941707)) (lf 3424615)) (node (node (lf 12013854883) (lf 1026932871938129996) (lf 12013854883) (lf 12013854883)) (node (lf 14027399367) (lf 1152999579327774732) (lf 14027399367) (lf 14027399367)) (node (lf 974965) (lf 104466222612540) (lf 974965) (lf 974965)) (lf 1080962875541815348))) (node (node (node (lf 1351813) (lf 1080989262411497479) (lf 1351813) (lf 1351813)) (node (lf 131403519221903) (lf 1022398488803180558) (lf 131403519221903) (lf 131403519221903)) (node (lf 51132995510293) (lf 1153029266276384782) (lf 51132995510293) (lf 51132995510293)) (lf 1720444884832141422)) (node (node (lf 5435957263) (lf 837768492375031860) (lf 5435957263) (lf 5435957263)) (node (lf 1499191) (lf 1022424878290599968) (lf 1499191) (lf 1499191)) (node (lf 135805324288199) (lf 972859989058846742) (lf 135805324288199) (lf 135805324288199)) (lf 3375425)) (node (node (lf 10805780629) (lf 8855473083357955145782) (lf 10805780629) (lf 10805780629)) (node (lf 12819284142) (lf 891816086956720188) (lf 12819284142) (lf 12819284142)) (node (lf 925805) (lf 846766896073637924) (lf 925805) (lf 925805)) (lf 3506547)) (node (node (lf 56628003266595) (lf 131948912230484) (lf 56628003266595) (lf 56628003266595)) (node (lf 13758980235) (lf 7231862344203410636812) (lf 13758980235) (lf 13758980235)) (node (lf 2023651) (lf 140750777417798) (lf 2023651) (lf 2023651)) (lf 102263507550266))) (node (node (node (lf 598041) (lf 1135039056553410672) (lf 598041) (lf 598041)) (node (lf 7583703057) (lf 140752723230734) (lf 7583703057) (lf 7583703057)) (node (lf 12765696388745191374922) (lf 6936768486617095995412) (lf 12765696388745191374922) (lf 12765696388745191374922)) (lf 3293449)) (node (node (lf 14027202705) (lf 1035926877187506228) (lf 14027202705) (lf 14027202705)) (node (lf 7010591510958326464662) (lf 1022435873675477028) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7047258185) (lf 140749837647898) (lf 7047258185) (lf 7047258185)) (lf 3375437)) (node (node (lf 10805797005) (lf 1080966172667183162) (lf 10805797005) (lf 10805797005)) (node (lf 55531042086981) (lf 124807858864198) (lf 55531042086981) (lf 55531042086981)) (node (lf 7584210991) (lf 1153024869840420902) (lf 7584210991) (lf 7584210991)) (lf 3506557)) (node (node (lf 3288670247) (lf 131949851967572) (lf 3288670247) (lf 3288670247)) (node (lf 130305886822541) (lf 972878683977744396) (lf 130305886822541) (lf 130305886822541)) (node (lf 8389566549) (lf 1153040264479834172) (lf 8389566549) (lf 8389566549)) (lf 1026932874152804428))) (node (node (node (lf 1646745) (lf 9297996778346138517550) (lf 1646745) (lf 1646745)) (node (lf 12282405043) (lf 124804502618132) (lf 12282405043) (lf 12282405043)) (node (lf 14564335777) (lf 693636812161368086) (lf 14564335777) (lf 14564335777)) (lf 3490079)) (node (node (lf 14161240211) (lf 8855473082258443518004) (lf 14161240211) (lf 14161240211)) (node (lf 11585104750433446281242) (lf 124806919225392) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 909421) (lf 6936768493214165762080) (lf 909421) (lf 909421)) (lf 3277145)) (node (node (lf 2214780943) (lf 9298239979323086733370) (lf 2214780943) (lf 2214780943)) (node (lf 98531217821732469624815622) (lf 1044959921408114758) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13577312604388730732592) (lf 8560136023695180660784) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 1026916381478387758)) (node (node (lf 385067) (lf 125352782102618) (lf 385067) (lf 385067)) (node (lf 1630351) (lf 675618015605342222) (lf 1630351) (lf 1630351)) (node (lf 16577781943) (lf 140750776664134) (lf 16577781943) (lf 16577781943)) (lf 125351037140999)))) (node (node (node (node (lf 1335435) (lf 9060728918) (lf 1335435) (lf 1335435)) (node (lf 11068532865974057336844) (lf 1022405085738827788) (lf 11068532865974057336844) (lf 11068532865974057336844)) (node (lf 6107619411) (lf 1153018271159943182) (lf 6107619411) (lf 6107619411)) (lf 141304224719037)) (node (node (lf 13758505101) (lf 8855473078959908634670) (lf 13758505101) (lf 13758505101)) (node (lf 134702859493557) (lf 1022424877887946778) (lf 134702859493557) (lf 134702859493557)) (node (lf 128108474179749) (lf 101165136838678) (lf 128108474179749) (lf 128108474179749)) (lf 3424565)) (node (node (lf 100065692762246) (lf 100064014532662) (lf 100065692762246) (lf 100065692762246)) (node (lf 499765) (lf 124809066774616) (lf 499765) (lf 499765)) (node (lf 1958091) (lf 140748226527264) (lf 1958091) (lf 1958091)) (lf 3391851)) (node (node (lf 6778331173) (lf 8486529206778466173004) (lf 6778331173) (lf 6778331173)) (node (lf 14564270277) (lf 828744804203675660) (lf 14564270277) (lf 14564270277)) (node (lf 974931) (lf 103366441795644) (lf 974931) (lf 974931)) (lf 1135006070465789959))) (node (node (node (lf 319495) (lf 125353252077668) (lf 319495) (lf 319495)) (node (lf 8781505959783715651750) (lf 1022407284896333838) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 48934106488855) (lf 1153040261392826382) (lf 48934106488855) (lf 48934106488855)) (lf 3195139)) (node (node (lf 3288604689) (lf 9297996781644673400884) (lf 3288604689) (lf 3288604689)) (node (lf 1396180759362191382) (lf 124805307924512) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 9076870068535266394310) (lf 828750302701420570) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3522881)) (node (node (lf 14563942553) (lf 1135007170112225334) (lf 14563942553) (lf 14563942553)) (node (lf 175925887369248) (lf 1130517868296405052) (lf 175925887369248) (lf 175925887369248)) (node (lf 8389501005) (lf 7674728330355460833316) (lf 8389501005) (lf 8389501005)) (lf 3408249)) (node (node (lf 88859811120682653817520134) (lf 126450683035732) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 51132727140427) (lf 6936768482219049484300) (lf 51132727140427) (lf 51132727140427)) (node (lf 2056403) (lf 127555697705052) (lf 2056403) (lf 2056403)) (lf 1080966174076698682))) (node (node (node (lf 1187975) (lf 138546921832453) (lf 1187975) (lf 1187975)) (node (lf 131953275027624) (lf 1022405086275698708) (lf 131953275027624) (lf 131953275027624)) (node (lf 12765696388194831515674) (lf 104465953882132) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3244301)) (node (node (lf 3422724115) (lf 98962087002164) (lf 3422724115) (lf 3422724115)) (node (lf 9076653869361651826838) (lf 1044959919126413348) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 108807456308923179341512744) (lf 140750240301082) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3211601)) (node (node (lf 12684845197) (lf 1026922976333447226) (lf 12684845197) (lf 12684845197)) (node (lf 125907840311491) (lf 127558584090728) (lf 125907840311491) (lf 125907840311491)) (node (lf 16175194343) (lf 882806693846089776) (lf 16175194343) (lf 16175194343)) (lf 3408255)) (node (node (lf 7046832169) (lf 138546787336278) (lf 7046832169) (lf 7046832169)) (node (lf 1062963875027697804) (lf 8560136003903971360780) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 7852433461) (lf 891820491110137924) (lf 7852433461) (lf 7852433461)) (lf 1135019264605519877))) (node (node (node (lf 1812045835) (lf 918829989951537198) (lf 1812045835) (lf 1812045835)) (node (lf 12550856883) (lf 1022405086409916438) (lf 12550856883) (lf 12550856883)) (node (lf 827491) (lf 7674566193072293806102) (lf 827491) (lf 827491)) (lf 3195173)) (node (node (lf 46732801155093) (lf 1080962875072053300) (lf 46732801155093) (lf 46732801155093)) (node (lf 105016045559979) (lf 1022424879364341808) (lf 105016045559979) (lf 105016045559979)) (node (lf 892971) (lf 1153018272367902752) (lf 892971) (lf 892971)) (lf 3440987)) (node (node (lf 157231907782670) (lf 112156226519116) (lf 157231907782670) (lf 157231907782670)) (node (lf 1646665) (lf 124808529150032) (lf 1646665) (lf 1646665)) (node (lf 141303419347153) (lf 104465416552496) (lf 141303419347153) (lf 141303419347153)) (lf 1135002772535476270)) (node (node (lf 12550791339) (lf 1135039055815114842) (lf 12550791339) (lf 12550791339)) (node (lf 1513271052884082760) (lf 828747003361181710) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 206716105818216) (lf 140751984623704) (lf 206716105818216) (lf 206716105818216)) (lf 126452897726548))))) (node (node (node (node (node (lf 155659) (lf 8456404999) (lf 155659) (lf 155659)) (node (lf 4093992997) (lf 1035953267077333092) (lf 4093992997) (lf 4093992997)) (node (lf 12396716465226405969936) (lf 828750301896114190) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 1007707)) (node (node (lf 13624254603) (lf 1135002771931168814) (lf 13624254603) (lf 13624254603)) (node (lf 1482805) (lf 124807321665558) (lf 1482805) (lf 1482805)) (node (lf 1892579) (lf 747680007689912342) (lf 1892579) (lf 1892579)) (lf 3309863)) (node (node (lf 12147957909) (lf 9297996782744185028662) (lf 12147957909) (lf 12147957909)) (node (lf 9224227824150620029082) (lf 1130522265537675312) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 811083) (lf 972878685319921696) (lf 811083) (lf 811083)) (lf 3514795)) (node (node (lf 1319057) (lf 112158642438220) (lf 1319057) (lf 1319057)) (node (lf 5436416069) (lf 140752723837016) (lf 5436416069) (lf 5436416069)) (node (lf 141303419117745) (lf 1153030368069730352) (lf 141303419117745) (lf 141303419117745)) (lf 918833288956182580))) (node (node (node (lf 7158066364012550996100) (lf 138547391594586) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11142328842871013457934) (lf 1022424876948422668) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 48933972369429) (lf 101164599967758) (lf 48933972369429) (lf 48933972369429)) (lf 1153060609606975676)) (node (node (lf 11745239183) (lf 1135002772065714222) (lf 11745239183) (lf 11745239183)) (node (lf 134702322458773) (lf 1022407286104293408) (lf 134702322458773) (lf 134702322458773)) (node (lf 9003074083391570215076) (lf 104463671722006) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3359035)) (node (node (lf 2214797333) (lf 1026920777310224438) (lf 2214797333) (lf 2214797333)) (node (lf 139100906021045) (lf 127558584041576) (lf 139100906021045) (lf 139100906021045)) (node (lf 2056363) (lf 792723700545093668) (lf 2056363) (lf 2056363)) (lf 3441009)) (node (node (lf 1026913085091496068) (lf 1035940072937799756) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8560262142083443769540) (lf 6493974566855176880140) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 111830139851395718072385586) (lf 12752191580) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 100064484294710))) (node (node (node (lf 1630343) (lf 1135033558995271782) (lf 1630343) (lf 1630343)) (node (lf 401455) (lf 1022420479036063758) (lf 401455) (lf 401455)) (node (lf 5973401685) (lf 6493947549655459119124) (lf 5973401685) (lf 5973401685)) (lf 3514795)) (node (node (lf 11879456911) (lf 8412634130898297126964) (lf 11879456911) (lf 11879456911)) (node (lf 135802505339063) (lf 1022413883442593828) (lf 135802505339063) (lf 135802505339063)) (node (lf 1908841) (lf 7674638252865355120666) (lf 1908841) (lf 1908841)) (lf 3260741)) (node (node (lf 6107389979) (lf 8855355991966666555450) (lf 6107389979) (lf 6107389979)) (node (lf 14161584323) (lf 138001326506044) (lf 14161584323) (lf 14161584323)) (node (lf 16175177933) (lf 828759099599880230) (lf 16175177933) (lf 16175177933)) (lf 3187075)) (node (node (lf 127005875364007) (lf 1080989262411497556) (lf 127005875364007) (lf 127005875364007)) (node (lf 51132458639373) (lf 8560081960708442816524) (lf 51132458639373) (lf 51132458639373)) (node (lf 9224480056518695862450) (lf 882808887232200764) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 102263037575175))) (node (node (node (lf 1253509) (lf 8412526041208705155118) (lf 1253509) (lf 1253509)) (node (lf 3691421747) (lf 124806918995988) (lf 3691421747) (lf 3691421747)) (node (lf 1777873) (lf 1153024868632461332) (lf 1777873) (lf 1777873)) (lf 3195157)) (node (node (lf 10403094675) (lf 1035926877187555380) (lf 10403094675) (lf 10403094675)) (node (lf 101717040857256) (lf 1022424878693253158) (lf 101717040857256) (lf 101717040857256)) (node (lf 132506789388457) (lf 1153035864151556122) (lf 132506789388457) (lf 132506789388457)) (lf 3424597)) (node (node (lf 87971266199692) (lf 1080966172667232314) (lf 87971266199692) (lf 87971266199692)) (node (lf 1026932878448541828) (lf 124807723843652) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1958063) (lf 140749837828144) (lf 1958063) (lf 1958063)) (lf 810743599364210734)) (node (node (lf 11879653541) (lf 125352782102614) (lf 11879653541) (lf 11879653541)) (node (lf 1712327) (lf 1153029266142167052) (lf 1712327) (lf 1712327)) (node (lf 974951) (lf 127556100358236) (lf 974951) (lf 974951)) (lf 112159112544332)))) (node (node (node (node (lf 1204357) (lf 125351037157383) (lf 1204357) (lf 1204357)) (node (lf 4094042125) (lf 9298240003512342544486) (lf 4094042125) (lf 4094042125)) (node (lf 1974481) (lf 1153011674090078222) (lf 1974481) (lf 1974481)) (lf 2072701)) (node (node (lf 11476885643) (lf 95665968037934) (lf 11476885643) (lf 11476885643)) (node (lf 11363716799950764785700) (lf 1022435872735952918) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 57731139018789) (lf 792716003963699222) (lf 57731139018789) (lf 57731139018789)) (lf 3440941)) (node (node (lf 5838659603) (lf 8855355989767643299894) (lf 5838659603) (lf 5838659603)) (node (lf 1548349) (lf 140754334122032) (lf 1548349) (lf 1548349)) (node (lf 1958125) (lf 1153024869437767712) (lf 1958125) (lf 1958125)) (lf 3457381)) (node (node (lf 87650737709102135901454371) (lf 1080976068271849548) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 7047094345) (lf 140753059471464) (lf 7047094345) (lf 7047094345)) (node (lf 9445818464107209818288) (lf 1153040263674527792) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 1026919680013271092))) (node (node (node (lf 565253) (lf 9060728922) (lf 565253) (lf 565253)) (node (lf 97318524477583) (lf 124803965747212) (lf 97318524477583) (lf 97318524477583)) (node (lf 64327672078421) (lf 1153024868229808142) (lf 64327672078421) (lf 64327672078421)) (lf 1720444884832141422)) (node (node (lf 1140973581) (lf 9297978767246163886132) (lf 1140973581) (lf 1140973581)) (node (lf 9002839869819446395028) (lf 846764697520144416) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 108203214782563847118798918) (lf 1153029266813255702) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3506491)) (node (node (lf 10805780631) (lf 8855464076158700388406) (lf 10805780631) (lf 10805780631)) (node (lf 105015911309487) (lf 104466221916220) (lf 105015911309487) (lf 105015911309487)) (node (lf 7584194661) (lf 882806693040783396) (lf 7584194661) (lf 7584194661)) (lf 3359091)) (node (node (lf 1368103) (lf 6040502356) (lf 1368103) (lf 1368103)) (node (lf 6107521035) (lf 720652912367501324) (lf 6107521035) (lf 6107521035)) (node (lf 2007251) (lf 972885284000301124) (lf 2007251) (lf 2007251)) (lf 100064484638774))) (node (node (node (lf 335889) (lf 1135039055815114757) (lf 335889) (lf 335889)) (node (lf 401449) (lf 1022435872199081998) (lf 401449) (lf 401449)) (node (lf 5973385241) (lf 7231862348601457147924) (lf 5973385241) (lf 5973385241)) (lf 3211529)) (node (node (lf 14026940557) (lf 918833288486420532) (lf 14026940557) (lf 14026940557)) (node (lf 100617327796375) (lf 1022424878559035428) (lf 100617327796375) (lf 100617327796375)) (node (lf 7047274569) (lf 104465953931290) (lf 7047274569) (lf 7047274569)) (lf 3227975)) (node (node (lf 12550627467) (lf 102260621869114) (lf 12550627467) (lf 12550627467)) (node (lf 1613893) (lf 140752723607612) (lf 1613893) (lf 1613893)) (node (lf 1957999) (lf 101166210580518) (lf 1957999) (lf 1957999)) (lf 3416479)) (node (node (lf 8486322024707362447494) (lf 1135033558256894036) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 112713566560397) (lf 882806691430170636) (lf 112713566560397) (lf 112713566560397)) (node (lf 958549) (lf 8560226102284798001212) (lf 958549) (lf 958549)) (lf 112159246417996))) (node (node (node (lf 1384593) (lf 9297978763947629002798) (lf 1384593) (lf 1384593)) (node (lf 3959873587) (lf 1022425976996937748) (lf 3959873587) (lf 3959873587)) (node (lf 1712289) (lf 6493947550754970746902) (lf 1712289) (lf 1712289)) (lf 3162391)) (node (node (lf 12013723795) (lf 8486529193584326639668) (lf 12013723795) (lf 12013723795)) (node (lf 101716906541208) (lf 124805710577702) (lf 101716906541208) (lf 101716906541208)) (node (lf 1049465172316979368) (lf 738678305993293856) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3424599)) (node (node (lf 103364831641740) (lf 9298185936127558189114) (lf 103364831641740) (lf 103364831641740)) (node (lf 56630687883331) (lf 1022435875957178438) (lf 56630687883331) (lf 56630687883331)) (node (lf 13577312605488510992464) (lf 7674692308155511570480) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 95666572001326)) (node (node (lf 15637815465) (lf 138546921832534) (lf 15637815465) (lf 15637815465)) (node (lf 1663175) (lf 6493929531958414721038) (lf 1663175) (lf 1663175)) (node (lf 8523800663) (lf 8560262135479863541828) (lf 8523800663) (lf 8523800663)) (lf 9060434004)))) (node (node (node (node (lf 1335431) (lf 138547391594582) (lf 1335431) (lf 1335431)) (node (lf 11068532865974057386020) (lf 138001326563388) (lf 11068532865974057386020) (lf 11068532865974057386020)) (node (lf 16174948497) (lf 6936768483318561112078) (lf 16174948497) (lf 16174948497)) (lf 14020088513050138345532)) (node (node (lf 9887797105876965343236) (lf 8486529190285791756334) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 101716973740197) (lf 101165405331482) (lf 101716973740197) (lf 101716973740197)) (node (lf 130307766132933) (lf 882806692101259286) (lf 130307766132933) (lf 130307766132933)) (lf 3457327)) (node (node (lf 819738705199775878) (lf 1026920777310175286) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 4094124085) (lf 12752191587) (lf 4094124085) (lf 4094124085)) (node (lf 1941675) (lf 1153030366995988512) (lf 1941675) (lf 1941675)) (lf 3457383)) (node (node (lf 8338730055520019054755) (lf 1080976068271882316) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14564270279) (lf 6051198665889813790732) (lf 14564270279) (lf 14564270279)) (node (lf 958547) (lf 882808893406216252) (lf 958547) (lf 958547)) (lf 1080962875676033076))) (node (node (node (lf 1613957) (lf 1080989263955099748) (lf 1613957) (lf 1613957)) (node (lf 105015105904783) (lf 1022399588314824718) (lf 105015105904783) (lf 105015105904783)) (node (lf 102762974726248130400632900) (lf 1153030365788028942) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 17249050865)) (node (node (lf 2214731789) (lf 837768492777685044) (lf 2214731789) (lf 2214731789)) (node (lf 30239992635415) (lf 1022425977802244128) (lf 30239992635415) (lf 30239992635415)) (node (lf 135805324288167) (lf 1153040261929697302) (lf 135805324288167) (lf 135805324288167)) (lf 3408193)) (node (node (lf 12416393365) (lf 1035927978309894198) (lf 12416393365) (lf 12416393365)) (node (lf 4094042145) (lf 1022425979681292348) (lf 4094042145) (lf 4094042145)) (node (lf 8389501029) (lf 1153024869706203172) (lf 8389501029) (lf 8389501029)) (lf 3539315)) (node (node (lf 56628540203047) (lf 138546787303508) (lf 56628540203047) (lf 56628540203047)) (node (lf 1663171) (lf 738667310877016076) (lf 1663171) (lf 1663171)) (node (lf 2023635) (lf 114361558073424) (lf 2023635) (lf 2023635)) (lf 102263507599418))) (node (node (node (lf 598057) (lf 131949851967493) (lf 598057) (lf 598057)) (node (lf 132503030849705) (lf 140754333843470) (lf 132503030849705) (lf 132503030849705)) (node (lf 12765696388745191374874) (lf 792714904452071444) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 3326217)) (node (node (lf 1204243) (lf 1080962874132299828) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651925158) (lf 1130522264732368932) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7047258153) (lf 846761398515499034) (lf 7047258153) (lf 7047258153)) (lf 3457357)) (node (node (lf 12684894363) (lf 1135009369000935482) (lf 12684894363) (lf 12684894363)) (node (lf 97926090784102505085681668) (lf 124808529952848) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 8523735143) (lf 104464745463846) (lf 8523735143) (lf 8523735143)) (lf 3539325)) (node (node (lf 7046766631) (lf 138546921832532) (lf 7046766631) (lf 7046766631)) (node (lf 1062963875027697860) (lf 101164465750028) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 8389566517) (lf 1044938474623041596) (lf 8389566517) (lf 8389566517)) (lf 1026932871938015239))) (node (node (node (lf 1646761) (lf 837765196658720814) (lf 1646761) (lf 1646761)) (node (lf 12550840499) (lf 1044959918052671508) (lf 12550840499) (lf 12550840499)) (node (lf 17248755873) (lf 1153006177068728342) (lf 17248755873) (lf 17248755873)) (lf 3522847)) (node (node (lf 7748434236364146507923) (lf 9298194940028278063156) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11585104750433446215706) (lf 846773493613166640) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 893027) (lf 7674638256163890004000) (lf 893027) (lf 893027)) (lf 3342681)) (node (node (lf 1812127759) (lf 1080966173606936634) (lf 1812127759) (lf 1812127759)) (node (lf 12027736550504451858438) (lf 140752723689542) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 141303419363561) (lf 1153024870511509552) (lf 141303419363561) (lf 141303419363561)) (lf 1080959577006932014)) (node (node (lf 483371) (lf 1080990361923141722) (lf 483371) (lf 483371)) (node (lf 1958031) (lf 8559964868217642598414) (lf 1958031) (lf 1958031)) (node (lf 16577773750) (lf 1044949469739319376) (lf 16577773750) (lf 16577773750)) (lf 125353386082388)))) (node (node (node (node (lf 1597579) (lf 125353251864666) (lf 1597579) (lf 1597579)) (node (lf 1433647) (lf 1022413881831981068) (lf 1433647) (lf 1433647)) (node (lf 5839151123) (lf 846777894545358862) (lf 5839151123) (lf 5839151123)) (lf 141304224653501)) (node (node (lf 918813498284261508) (lf 9298194936729743179822) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 101716973625493) (lf 1022431474957811738) (lf 101716973625493) (lf 101716973625493)) (node (lf 9003074085041039229124) (lf 140749837615126) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3473717)) (node (node (lf 1253401) (lf 1026920777310191670) (lf 1253401) (lf 1253401)) (node (lf 8389107765) (lf 12348842076) (lf 8389107765) (lf 8389107765)) (node (lf 1958059) (lf 8560036937906308562980) (lf 1958059) (lf 1958059)) (lf 3457387)) (node (node (lf 6778429477) (lf 8855464088253328293964) (lf 6778429477) (lf 6778429477)) (node (lf 15638012101) (lf 7231799293808627335180) (lf 15638012101) (lf 15638012101)) (node (lf 974899) (lf 1044938479991849020) (lf 974899) (lf 974899)) (lf 1135006071204577332))) (node (node (node (lf 581639) (lf 125353386295396) (lf 581639) (lf 581639)) (node (lf 8781442908838841073806) (lf 1022408384407977998) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12618104419557713788998) (lf 140747018567694) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 3227907)) (node (node (lf 5436088337) (lf 837768495193604148) (lf 5436088337) (lf 5436088337)) (node (lf 105015777091763) (lf 137999447457824) (lf 105015777091763) (lf 105015777091763)) (node (lf 9076870068535266394278) (lf 7674566195271317061658) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3547567)) (node (node (lf 14564139161) (lf 918836584202731578) (lf 14564139161) (lf 14564139161)) (node (lf 21475229728) (lf 972880880249536572) (lf 21475229728) (lf 21475229728)) (node (lf 1024109) (lf 7969876235535350530084) (lf 1024109) (lf 1024109)) (lf 3424633)) (node (node (lf 88859811120685952419553286) (lf 131948912263252) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 44535388921869) (lf 7231916387398939181068) (lf 44535388921869) (lf 44535388921869)) (node (lf 2056371) (lf 17181376604) (lf 2056371) (lf 2056371)) (lf 1135009369605242938))) (node (node (node (lf 1253511) (lf 138547391611004) (lf 1253511) (lf 1253511)) (node (lf 131953275027600) (lf 1130491477332590612) (lf 131953275027600) (lf 131953275027600)) (node (lf 51133398294605) (lf 882806691967041556) (lf 51133398294605) (lf 51133398294605)) (lf 3260685)) (node (node (lf 5570207763) (lf 1026919677798563892) (lf 5570207763) (lf 5570207763)) (node (lf 9076653868811560468630) (lf 140752723410980) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 132506789404901) (lf 7674728324857902694426) (lf 132506789404901) (lf 132506789404901)) (lf 3244369)) (node (node (lf 10805747853) (lf 1035930175722405946) (lf 10805747853) (lf 10805747853)) (node (lf 125907840344261) (lf 17181728958) (lf 125907840344261) (lf 125907840344261)) (node (lf 1974511) (lf 936849889374634032) (lf 1974511) (lf 1974511)) (lf 3441023)) (node (node (lf 11342766245) (lf 8456454230) (lf 11342766245) (lf 11342766245)) (node (lf 1062962225558880396) (lf 1153024868095590412) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16980549861) (lf 972885284402954308) (lf 16980549861) (lf 16980549861)) (lf 1135019265209892940))) (node (node (node (lf 1812062219) (lf 95663283666990) (lf 1812062219) (lf 1812062219)) (node (lf 12282388643) (lf 1022407285433204758) (lf 12282388643) (lf 12282388643)) (node (lf 843875) (lf 720658409925640214) (lf 843875) (lf 843875)) (lf 3260709)) (node (node (lf 10182836929063844724740) (lf 1135006070600597556) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 105016045559963) (lf 1022425978875985968) (lf 105016045559963) (lf 105016045559963)) (node (lf 909411) (lf 846777895753318432) (lf 909411) (lf 909411)) (lf 3473755)) (node (node (lf 1318945) (lf 1026932871938080844) (lf 1318945) (lf 1318945)) (node (lf 4899528773) (lf 1044959922079203408) (lf 4899528773) (lf 4899528773)) (node (lf 141303419347121) (lf 140750240481328) (lf 141303419347121) (lf 141303419347121)) (lf 95665967710213)) (node (node (lf 12550758563) (lf 131949851967578) (lf 12550758563) (lf 12550758563)) (node (lf 1513254010118275088) (lf 7674539167076483022862) (lf 1513254010118275088) (lf 1513254010118275088)) (lf 206716105818200) (lf 131950321729620))))) (node (node (node (node (node (lf 548875) (lf 9060728916) (lf 548875) (lf 548875)) (node (lf 2885984269) (lf 9298240002412830916708) (lf 2885984269) (lf 2885984269)) (node (lf 1712333) (lf 7674566188674247294990) (lf 1712333) (lf 1712333)) (lf 1007675)) (node (node (lf 10403045515) (lf 95665968021550) (lf 10403045515) (lf 10403045515)) (node (lf 29140480991253) (lf 1022424877619511318) (lf 29140480991253) (lf 29140480991253)) (node (lf 1859779) (lf 828759098526138390) (lf 1859779) (lf 1859779)) (lf 3326247)) (node (node (lf 810731505810817156) (lf 837769594705231926) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9224227824150619963546) (lf 96763667775536) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 811051) (lf 101165807927328) (lf 811051) (lf 811051)) (lf 3375461)) (node (node (lf 2617548835) (lf 112156226535500) (lf 2617548835) (lf 2617548835)) (node (lf 5973286981) (lf 127558583386204) (lf 5973286981) (lf 5973286981)) (node (lf 9445818464107210014928) (lf 936845485690978352) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 98964972666932))) (node (node (node (lf 106501) (lf 138546787336199) (lf 106501) (lf 106501)) (node (lf 105015240155307) (lf 1022425976460066828) (lf 105015240155307) (lf 105015240155307)) (node (lf 51132995625029) (lf 1044936278150021134) (lf 51132995625029) (lf 51132995625029)) (lf 1153060609606910140)) (node (node (lf 11745222795) (lf 7527091336166825705524) (lf 11745222795) (lf 11745222795)) (node (lf 6936804533563976614036) (lf 1022408385615937568) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1892455) (lf 140750240268310) (lf 1892455) (lf 1892455)) (lf 3391803)) (node (node (lf 5972893717) (lf 1080963973643976758) (lf 5972893717) (lf 5972893717)) (node (lf 16980091067) (lf 17181376611) (lf 16980091067) (lf 16980091067)) (node (lf 1663147) (lf 1153018272636338212) (lf 1663147) (lf 1663147)) (lf 3457393)) (node (node (lf 8412526037914533249156) (lf 9298239989218691383372) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1663051) (lf 828750301761896460) (lf 1663051) (lf 1663051)) (node (lf 2023669) (lf 127556101013608) (lf 2023669) (lf 2023669)) (lf 1026920779524898870))) (node (node (node (lf 204807) (lf 126452293746693) (lf 204807) (lf 204807)) (node (lf 7583703087) (lf 1022424877082640398) (lf 7583703087) (lf 7583703087)) (node (lf 5973401673) (lf 6493974571253223391252) (lf 5973401673) (lf 5973401673)) (lf 3547567)) (node (node (lf 14026940559) (lf 8486421107193269551156) (lf 14026940559) (lf 14026940559)) (node (lf 101717107859607) (lf 124806919127076) (lf 101717107859607) (lf 101717107859607)) (node (lf 62129454243941) (lf 7969786158045244817434) (lf 62129454243941) (lf 62129454243941)) (lf 3342661)) (node (node (lf 50031738707987) (lf 9298077849736501100602) (lf 50031738707987) (lf 50031738707987)) (node (lf 14161600707) (lf 1044938474623098940) (lf 14161600707) (lf 14161600707)) (node (lf 16980484325) (lf 6936768496512700645414) (lf 16980484325) (lf 16980484325)) (lf 3219847)) (node (node (lf 6715398561535624495238) (lf 1135032458745249876) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 100344827939109294114947140) (lf 1153018271025725452) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 2007157) (lf 1153029269363392572) (lf 2007157) (lf 2007157)) (lf 102263642112058))) (node (node (node (lf 1384581) (lf 8855247898978539700270) (lf 1384581) (lf 1384581)) (node (lf 3959857203) (lf 846758100450377748) (lf 3959857203) (lf 3959857203)) (node (lf 2105561) (lf 1153029266679037972) (lf 2105561) (lf 2105561)) (lf 3227925)) (node (node (lf 12013707411) (lf 1080962874132348980) (lf 12013707411) (lf 12013707411)) (node (lf 101717040857240) (lf 1022425978204897318) (lf 101717040857240) (lf 101717040857240)) (node (lf 1080992019110461640) (lf 140747823874074) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3473749)) (node (node (lf 103364831690900) (lf 1135009369000984634) (lf 103364831690900) (lf 103364831690900)) (node (lf 1026932878649892996) (lf 1044959921273897028) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1974385) (lf 855787295105056816) (lf 1974385) (lf 1974385)) (lf 837765197128482862)) (node (node (lf 12416524453) (lf 126452293746774) (lf 12416524453) (lf 12416524453)) (node (lf 16040730823) (lf 1153035863212032012) (lf 16040730823) (lf 16040730823)) (node (lf 974935) (lf 17181425756) (lf 974935) (lf 974935)) (lf 112158642372615)))) (node (node (node (node (lf 1597573) (lf 125353386082390) (lf 1597573) (lf 1597573)) (node (lf 7315365937) (lf 1080990362862747750) (lf 7315365937) (lf 7315365937)) (node (lf 16174948557) (lf 828753600431046670) (lf 16174948557) (lf 16174948557)) (lf 14020088513050675347548)) (node (node (lf 13624369291) (lf 1080959575597465646) (lf 13624369291) (lf 13624369291)) (node (lf 11363716799950764785684) (lf 124804636835862) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 107598678076773038304280644) (lf 1153018271696814102) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3457325)) (node (node (lf 5838921751) (lf 9298077847537477845046) (lf 5838921751) (lf 5838921751)) (node (lf 4094124085) (lf 103366441852988) (lf 4094124085) (lf 4094124085)) (node (lf 1941731) (lf 104464342810656) (lf 1941731) (lf 1941731)) (lf 3506533)) (node (node (lf 11208532131) (lf 1135019264605601868) (lf 11208532131) (lf 11208532131)) (node (lf 7047159881) (lf 5903597691702104670220) (lf 7047159881) (lf 7047159881)) (node (lf 9445818464106941382832) (lf 1044931877553274928) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 1035926879268028468))) (node (node (node (lf 1155205) (lf 1035953267681312868) (lf 1155205) (lf 1155205)) (node (lf 105015240155279) (lf 1044959917515800588) (lf 105015240155279) (lf 105015240155279)) (node (lf 51133264076821) (lf 104463134851086) (lf 51133264076821) (lf 51133264076821)) (lf 210015244730486)) (node (node (lf 2214731791) (lf 819754096684089396) (lf 2214731791) (lf 2214731791)) (node (lf 9002857884217955877012) (lf 1022420480244023328) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 108203214782563847118798886) (lf 936831192039817238) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3522875)) (node (node (lf 12416393367) (lf 9298185933928534933558) (lf 12416393367) (lf 12416393367)) (node (lf 12819316918) (lf 882808887701962812) (lf 12819316918) (lf 12819316918)) (node (lf 8389533805) (lf 101166076362788) (lf 8389533805) (lf 8389533805)) (lf 3391859)) (node (node (lf 25841275035683) (lf 125351037157460) (lf 25841275035683) (lf 25841275035683)) (node (lf 1679563) (lf 1153009474932572172) (lf 1679563) (lf 1679563)) (node (lf 2007219) (lf 107764488306756) (lf 2007219) (lf 2007219)) (lf 100064618856502))) (node (node (node (lf 598033) (lf 1135039056419192944) (lf 598033) (lf 598033)) (node (lf 401425) (lf 124804099964942) (lf 401425) (lf 401425)) (node (lf 12691760790363645214744) (lf 738671708923527188) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3227913)) (node (node (lf 11879587985) (lf 98962086985780) (lf 11879587985) (lf 11879587985)) (node (lf 105015642742935) (lf 1022425978070679588) (lf 105015642742935) (lf 105015642742935)) (node (lf 7047274537) (lf 936849887898239002) (lf 7047274537) (lf 7047274537)) (lf 3260743)) (node (node (lf 102264984453258) (lf 1026922976333430842) (lf 102264984453258) (lf 102264984453258)) (node (lf 55531042021443) (lf 140754334220348) (lf 55531042021443) (lf 55531042021443)) (node (lf 7584211047) (lf 1044936279760633894) (lf 7584211047) (lf 7584211047)) (lf 3441021)) (node (node (lf 1384489) (lf 126452293746772) (lf 1384489) (lf 1384489)) (node (lf 130306155323589) (lf 891813890684928012) (lf 130306155323589) (lf 130306155323589)) (node (lf 958517) (lf 1153035866433257532) (lf 958517) (lf 958517)) (lf 112159246434380))) (node (node (node (lf 1646737) (lf 837765193840148526) (lf 1646737) (lf 1646737)) (node (lf 3691405347) (lf 1130512368053829652) (lf 3691405347) (lf 3691405347)) (node (lf 2105505) (lf 828747003898052630) (lf 2105505) (lf 2105505)) (lf 3211543)) (node (node (lf 14161207443) (lf 8855464075059188760628) (lf 14161207443) (lf 14161207443)) (node (lf 1531963) (lf 1044959919260631078) (lf 1531963) (lf 1531963)) (node (lf 1080992019110232232) (lf 828753601639006240) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3178841)) (node (node (lf 2214813719) (lf 1026922978078392378) (lf 2214813719) (lf 2214813719)) (node (lf 12027664485213765386246) (lf 1130522267014070342) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 13577312605488510992432) (lf 7969840213335401267248) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 95666437799982)) (node (node (lf 15637881001) (lf 1035953265466703962) (lf 15637881001) (lf 15637881001)) (node (lf 13624729743) (lf 828744804337893390) (lf 13624729743) (lf 13624729743)) (node (lf 8523800631) (lf 1153040265016705092) (lf 8523800631) (lf 8523800631)) (lf 125351037140997)))) (node (node (node (node (lf 1597575) (lf 138547525812310) (lf 1597575) (lf 1597575)) (node (lf 11068532865974057385996) (lf 1022395190134030348) (lf 11068532865974057385996) (lf 11068532865974057385996)) (node (lf 5839167571) (lf 7674638246268285353998) (lf 5839167571) (lf 5839167571)) (lf 114852565098911132447113276)) (node (node (lf 9731940491) (lf 8855464071760653877294) (lf 9731940491) (lf 9731940491)) (node (lf 101716973740181) (lf 846761398985261082) (lf 101716973740181) (lf 101716973740181)) (node (lf 134705812644037) (lf 936849887629803542) (lf 134705812644037) (lf 134705812644037)) (lf 3375413)) (node (node (lf 83573018345606) (lf 1080963973643927606) (lf 83573018345606) (lf 83573018345606)) (node (lf 68723570860085) (lf 15235268792) (lf 68723570860085) (lf 68723570860085)) (node (lf 1958115) (lf 1153035864554209312) (lf 1958115) (lf 1958115)) (lf 3260777)) (node (node (lf 1351717) (lf 1135019264605634636) (lf 1351717) (lf 1351717)) (node (lf 15638012103) (lf 6493920523659648335884) (lf 15638012103) (lf 15638012103)) (node (lf 958515) (lf 936852088934760508) (lf 958515) (lf 958515)) (lf 1135006070465789957))) (node (node (node (lf 122887) (lf 1135032459349426276) (lf 122887) (lf 122887)) (node (lf 105015105872015) (lf 1022401787338113038) (lf 105015105872015) (lf 105015105872015)) (node (lf 102762974726248130400632852) (lf 1153035863346249742) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 17249042672)) (node (node (lf 3288473613) (lf 8412553066105004310580) (lf 3288473613) (lf 3288473613)) (node (lf 1396180759362289702) (lf 1022431475360464928) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 128108608413863) (lf 140747555438614) (lf 128108608413863) (lf 128108608413863)) (lf 3440961)) (node (node (lf 14563877013) (lf 9298239977124063477814) (lf 14563877013) (lf 14563877013)) (node (lf 21475328048) (lf 936852083230507068) (lf 21475328048) (lf 21475328048)) (node (lf 7315693645) (lf 936853187104210980) (lf 7315693645) (lf 7315693645)) (lf 3252619)) (node (node (lf 88858040197222780681601030) (lf 8456421460) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1663115) (lf 1153011673955860492) (lf 1663115) (lf 1663115)) (node (lf 2023603) (lf 140751448506448) (lf 2023603) (lf 2023603)) (lf 1026922978548154426))) (node (node (node (lf 79791760605869320014184452) (lf 131950321844336) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 132503030849681) (lf 1022399588717477908) (lf 132503030849681) (lf 132503030849681)) (node (lf 12765696388745191309338) (lf 1153018271562596372) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 3178765)) (node (node (lf 1543675923) (lf 1135006070466052148) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361651925142) (lf 124805576359972) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7584161865) (lf 1153024869035114522) (lf 7584161865) (lf 7584161865)) (lf 3490125)) (node (node (lf 10403094669) (lf 102263037788218) (lf 10403094669) (lf 10403094669)) (node (lf 97926681079912863791333380) (lf 124809066823768) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449927727) (lf 846777896827060272) (lf 7449927727) (lf 7449927727)) (lf 3359103)) (node (node (lf 3288670245) (lf 125351037190230) (lf 3288670245) (lf 3288670245)) (node (lf 936861435992506508) (lf 140749837533196) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7852564565) (lf 140750105575484) (lf 7852564565) (lf 7852564565)) (lf 1035940073407561804))) (node (node (node (lf 7379454317793767374980) (lf 918829987267182638) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 12148170915) (lf 140752723279892) (lf 12148170915) (lf 12148170915)) (node (lf 17248690337) (lf 6493974572352735019030) (lf 17248690337) (lf 17248690337)) (lf 3359011)) (node (node (lf 1220629) (lf 1035926878798266420) (lf 1220629) (lf 1220629)) (node (lf 94905178115550791936065562) (lf 1022420481317765168) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1007725) (lf 7969786161343779700768) (lf 1007725) (lf 1007725)) (lf 3359067)) (node (node (lf 157232310468630) (lf 1135009369135480890) (lf 157232310468630) (lf 157232310468630)) (node (lf 15503777987) (lf 1022435876628267088) (lf 15503777987) (lf 15503777987)) (node (lf 141303419363505) (lf 936853187909517360) (lf 141303419363505) (lf 141303419363505)) (lf 1080959575597105159)) (node (node (lf 3959808043) (lf 1135033558256894042) (lf 3959808043) (lf 3959808043)) (node (lf 1071971074081079438) (lf 1153003977508569102) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 7986815065) (lf 140751447752784) (lf 7986815065) (lf 7986815065)) (lf 126450682986501)))) (node (node (node (node (lf 1335443) (lf 125353386082394) (lf 1335443) (lf 1335443)) (node (lf 26941189316623) (lf 124806918930444) (lf 26941189316623) (lf 26941189316623)) (node (lf 6107586627) (lf 104465953832974) (lf 6107586627) (lf 6107586627)) (lf 139104664527037)) (node (node (lf 1171471) (lf 1035923580263383086) (lf 1171471) (lf 1171471)) (node (lf 134702591025317) (lf 1022435873004388378) (lf 134702591025317) (lf 134702591025317)) (node (lf 9003074085041039229092) (lf 846759199492243478) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3522869)) (node (node (lf 1677910037) (lf 1080963973643943990) (lf 1677910037) (lf 1677910037)) (node (lf 1024061) (lf 15235219548) (lf 1024061) (lf 1024061)) (node (lf 1859787) (lf 828759099465662500) (lf 1859787) (lf 1859787)) (lf 3285391)) (node (node (lf 88255274414891845003001860) (lf 1026932873683042380) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14564335817) (lf 7674521151578461880332) (lf 14564335817) (lf 14564335817)) (node (lf 811091) (lf 140750106329148) (lf 811091) (lf 811091)) (lf 98964973010996))) (node (node (node (lf 1171591) (lf 1080990363466727526) (lf 1171591) (lf 1171591)) (node (lf 8781505959783715651726) (lf 1022413881966198798) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12618104419557713788950) (lf 1153049057485979662) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3326211)) (node (node (lf 5436219409) (lf 918833285667848244) (lf 5436219409) (lf 5436219409)) (node (lf 101717107957911) (lf 1044959918857977888) (lf 101717107957911) (lf 101717107957911)) (node (lf 8781695141208057757862) (lf 720660608948895770) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3178821)) (node (node (lf 1269787) (lf 918836584336949306) (lf 1269787) (lf 1269787)) (node (lf 4765294659) (lf 1022435875286089788) (lf 4765294659) (lf 4765294659)) (node (lf 893005) (lf 882795693092667428) (lf 893005) (lf 893005)) (lf 3449251)) (node (node (lf 100617059360931) (lf 138546787336276) (lf 100617059360931) (lf 100617059360931)) (node (lf 51132727140421) (lf 7674638245168773726220) (lf 51132727140421) (lf 51132727140421)) (node (lf 1859795) (lf 140753059119208) (lf 1859795) (lf 1859795)) (lf 1135009369739460666))) (node (node (node (lf 1384583) (lf 138547525828732) (lf 1384583) (lf 1384583)) (node (lf 1080961229026295952) (lf 1022407285298987028) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 68725718605909) (lf 972878684514615316) (lf 68725718605909) (lf 68725718605909)) (lf 3326221)) (node (node (lf 1812127763) (lf 1080962874132316212) (lf 1812127763) (lf 1812127763)) (node (lf 101717107974313) (lf 1022413883576811558) (lf 101717107974313) (lf 101717107974313)) (node (lf 132506789404873) (lf 7674737332057157451802) (lf 132506789404873) (lf 132506789404873)) (lf 3260753)) (node (node (lf 12684894357) (lf 1135009369000951866) (lf 12684894357) (lf 12684894357)) (node (lf 918844288368394372) (lf 1022425980218163268) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16175194287) (lf 972878686393663536) (lf 16175194287) (lf 16175194287)) (lf 3473791)) (node (node (lf 11879653543) (lf 1035953265466703958) (lf 11879653543) (lf 11879653543)) (node (lf 1062963875027648652) (lf 936853185493598220) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 16980549813) (lf 114361960726608) (lf 16980549813) (lf 16980549813)) (lf 1135019264605519879))) (node (node (node (lf 9597722763) (lf 95663552102446) (lf 9597722763) (lf 9597722763)) (node (lf 12282388627) (lf 1022413882503069718) (lf 12282388627) (lf 12282388627)) (node (lf 811075) (lf 1153009475603660822) (lf 811075) (lf 811075)) (lf 3162407)) (node (node (lf 10182981044251920580612) (lf 837769591886659638) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 105015911276699) (lf 1022431476434206768) (lf 105015911276699) (lf 105015911276699)) (node (lf 1007727) (lf 104465953980448) (lf 1007727) (lf 1007727)) (lf 3490139)) (node (node (lf 270361) (lf 1035940071327039564) (lf 270361) (lf 270361)) (node (lf 5436416071) (lf 140752723771472) (lf 5436416071) (lf 5436416071)) (node (lf 141303419314385) (lf 7674728336952530599984) (lf 141303419314385) (lf 141303419314385)) (lf 95666438127662)) (node (node (lf 12550758539) (lf 138546921832538) (lf 12550758539) (lf 12550758539)) (node (lf 12396716465226405969936) (lf 693632414114856974) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 206715971502168) (lf 138547391594580))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 6040502279) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 4094042149) (lf 1080989263351119972) (lf 4094042149) (lf 4094042149)) (node (lf 16174948557) (lf 720654011879129102) (lf 16174948557) (lf 16174948557)) (lf 2072827)) (node (node (lf 11476787339) (lf 1026916379263680558) (lf 11476787339) (lf 11476787339)) (node (lf 33538661720085) (lf 1022425977131155478) (lf 33538661720085) (lf 33538661720085)) (node (lf 1859747) (lf 6936768487716607623190) (lf 1859747) (lf 1859747)) (lf 3375405)) (node (node (lf 1237015) (lf 918834385313693750) (lf 1237015) (lf 1237015)) (node (lf 9224218816401005428890) (lf 124806381666352) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 614443) (lf 140749837697056) (lf 614443) (lf 614443)) (lf 3391845)) (node (node (lf 3422855203) (lf 1026932871938097228) (lf 3422855203) (lf 3422855203)) (node (lf 7047028805) (lf 17180680284) (lf 7047028805) (lf 7047028805)) (node (lf 9445818464107210014896) (lf 1153035865627951152) (lf 9445818464107210014896) (lf 9445818464107210014896)) (lf 98964972716084))) (node (node (node (lf 172037) (lf 138547525812314) (lf 172037) (lf 172037)) (node (lf 97318524510351) (lf 1022431474018287628) (lf 97318524510351) (lf 97318524510351)) (node (lf 46734814781461) (lf 140749837549582) (lf 46734814781461) (lf 46734814781461)) (lf 1139548161054703804)) (node (node (lf 783705509597364358) (lf 8412535051706494795828) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 9002857885867424759972) (lf 1022413883174158368) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 65427989127207) (lf 7674728322658879438870) (lf 65427989127207) (lf 65427989127207)) (lf 3440955)) (node (node (lf 5972959257) (lf 1135007169977729078) (lf 5972959257) (lf 5972959257)) (node (lf 16980091061) (lf 17181728952) (lf 16980091061) (lf 16980091061)) (node (lf 9224444023323630321834) (lf 846777896021753892) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3482023)) (node (node (lf 1026919682161262724) (lf 1080976069211586636) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 6107537483) (lf 855771899526119436) (lf 6107537483) (lf 6107537483)) (node (lf 2056437) (lf 17181425848) (lf 2056437) (lf 2056437)) (lf 1080963975187660854))) (node (node (node (lf 204805) (lf 126452293746695) (lf 204805) (lf 204805)) (node (lf 62125695688745) (lf 1022425976594284558) (lf 62125695688745) (lf 62125695688745)) (node (lf 5973401625) (lf 6493992585651732906004) (lf 5973401625) (lf 5973401625)) (lf 3383707)) (node (node (lf 10805715085) (lf 8855355988668131672116) (lf 10805715085) (lf 10805715085)) (node (lf 135802102669479) (lf 846766896543399972) (lf 135802102669479) (lf 135802102669479)) (node (lf 7047274597) (lf 1153018271965249562) (lf 7047274597) (lf 7047274597)) (lf 3162439)) (node (node (lf 50031738707979) (lf 918836587021303866) (lf 50031738707979) (lf 50031738707979)) (node (lf 14161633475) (lf 1044959920737026108) (lf 14161633475) (lf 14161633475)) (node (lf 15906676941) (lf 792724800056721446) (lf 15906676941) (lf 15906676941)) (lf 3375485)) (node (node (lf 8486285992611741450374) (lf 125352782102612) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 100344827939109294114947084) (lf 846777894411141132) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1024117) (lf 1153030368875036732) (lf 1024117) (lf 1024117)) (lf 112159112200268))) (node (node (node (lf 1646725) (lf 9297969756748374245422) (lf 1646725) (lf 1646725)) (node (lf 3557187619) (lf 1130506870495608852) (lf 3557187619) (lf 3557187619)) (node (lf 1777825) (lf 1153040261795479572) (lf 1777825) (lf 1777825)) (lf 3277077)) (node (node (lf 14161191059) (lf 1135006070466101300) (lf 14161191059) (lf 14161191059)) (node (lf 833265998702641304) (lf 1022435873809694758) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1080992019110461608) (lf 828752502127362080) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3490133)) (node (node (lf 103364831690892) (lf 102263037837370) (lf 103364831690892) (lf 103364831690892)) (node (lf 1630279) (lf 140752723673156) (lf 1630279) (lf 1630279)) (node (lf 62129856913489) (lf 7231970450385677025328) (lf 62129856913489) (lf 62129856913489)) (lf 918829990421299246)) (node (node (lf 15637749925) (lf 1135039055815114838) (lf 15637749925) (lf 15637749925)) (node (lf 14027382927) (lf 140746884349964) (lf 14027382927) (lf 14027382927)) (node (lf 974903) (lf 7969885260326791331908) (lf 974903) (lf 974903)) (lf 112159246762060)))) (node (node (node (node (lf 1138823) (lf 126452897726550) (lf 1138823) (lf 1138823)) (node (lf 4093943821) (lf 1135033558391292006) (lf 4093943821) (lf 4093943821)) (node (lf 132505178579089) (lf 1153012773601722382) (lf 132505178579089) (lf 132505178579089)) (lf 14020088513050675347516)) (node (node (lf 7453250302387237781643) (lf 1135002771931217966) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 93091568025196665124454420) (lf 1044959918186889238) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 107598678076773038304280612) (lf 846777895082229782) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3522861)) (node (node (lf 84023517546404981246148614) (lf 918834387998048310) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 499771) (lf 124807187726396) (lf 499771) (lf 499771)) (node (lf 2056429) (lf 140750240350240) (lf 2056429) (lf 2056429)) (lf 3539301)) (node (node (lf 12013838499) (lf 112158642454604) (lf 12013838499) (lf 12013838499)) (node (lf 13490512069) (lf 6493893502061884063756) (lf 13490512069) (lf 13490512069)) (node (lf 9445818463007429755056) (lf 140749300269104) (lf 9445818463007429755056) (lf 9445818463007429755056)) (lf 1035926879402246196))) (node (node (node (lf 1220741) (lf 1080989262411497477) (lf 1220741) (lf 1220741)) (node (lf 131404458762415) (lf 140752723214348) (lf 131404458762415) (lf 131404458762415)) (node (lf 48933972254741) (lf 140750240202766) (lf 48933972254741) (lf 48933972254741)) (lf 210015244730478)) (node (node (lf 3288473615) (lf 7527109350565335220276) (lf 3288473615) (lf 3288473615)) (node (lf 9002857885867424645268) (lf 124807321747488) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 108203214782563297027211302) (lf 1153035863883120662) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3350935)) (node (node (lf 14563877015) (lf 1026920779055136822) (lf 14563877015) (lf 14563877015)) (node (lf 12819316910) (lf 1022424880169648188) (lf 12819316910) (lf 12819316910)) (node (lf 7584194637) (lf 140749837729828) (lf 7584194637) (lf 7584194637)) (lf 3424627)) (node (node (lf 56628003282983) (lf 126450683002964) (lf 56628003282983) (lf 56628003282983)) (node (lf 13758980291) (lf 828752500785184780) (lf 13758980291) (lf 13758980291)) (node (lf 2056439) (lf 140750643200068) (lf 2056439) (lf 2056439)) (lf 918836587491065914))) (node (node (node (lf 335897) (lf 1135039055815114759) (lf 335897) (lf 335897)) (node (lf 925745) (lf 1044959917650018318) (lf 925745) (lf 925745)) (node (lf 14564262040) (lf 828759098391920660) (lf 14564262040) (lf 14564262040)) (lf 3260681)) (node (node (lf 14027071633) (lf 1026919677798547508) (lf 14027071633) (lf 14027071633)) (node (lf 135801968320663) (lf 1130517866685792292) (lf 135801968320663) (lf 135801968320663)) (node (lf 7584161893) (lf 101165405274138) (lf 7584161893) (lf 7584161893)) (lf 3342663)) (node (node (lf 10805797013) (lf 1035930175722389562) (lf 10805797013) (lf 10805797013)) (node (lf 55531042054213) (lf 124807724646468) (lf 55531042054213) (lf 55531042054213)) (node (lf 8523751535) (lf 140749837746214) (lf 8523751535) (lf 8523751535)) (lf 3473789)) (node (node (lf 2751782949) (lf 1135039055815114836) (lf 2751782949) (lf 2751782949)) (node (lf 114912724033677) (lf 936849886958714892) (lf 114912724033677) (lf 114912724033677)) (node (lf 8389566565) (lf 972880879779774524) (lf 8389566565) (lf 8389566565)) (lf 1026932871938015237))) (node (node (node (lf 1384601) (lf 837765193974366254) (lf 1384601) (lf 1384601)) (node (lf 3691405331) (lf 1022435872601735188) (lf 3691405331) (lf 3691405331)) (node (lf 17248755921) (lf 7674539171474529533974) (lf 17248755921) (lf 17248755921)) (lf 3277079)) (node (node (lf 12013756563) (lf 1026919679543509044) (lf 12013756563) (lf 12013756563)) (node (lf 11585104750433446281258) (lf 140752723427366) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 1080992018976014504) (lf 828759099197227040) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3227993)) (node (node (lf 2214813711) (lf 1035930177333149754) (lf 2214813711) (lf 2214813711)) (node (lf 12027736542807803314182) (lf 124807858061382) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 13577312605488510795824) (lf 846773493143404592) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 95666572017710)) (node (node (lf 1400875) (lf 1080989262411497562) (lf 1400875) (lf 1400875)) (node (lf 1663119) (lf 7674521152677973508110) (lf 1663119) (lf 1663119)) (node (lf 7986667575) (lf 140750642446404) (lf 7986667575) (lf 7986667575)) (lf 125353251864660)))) (node (node (node (node (lf 1204363) (lf 8456421383) (lf 1204363) (lf 1204363)) (node (lf 11068532865973654683660) (lf 1022399588180606988) (lf 11068532865973654683660) (lf 11068532865973654683660)) (node (lf 6107603027) (lf 792711605917188110) (lf 6107603027) (lf 6107603027)) (lf 141304224719085)) (node (node (lf 13758472331) (lf 1026916381008625710) (lf 13758472331) (lf 13758472331)) (node (lf 103916265447573) (lf 1022420479841370138) (lf 103916265447573) (lf 103916265447573)) (node (lf 134705812644005) (lf 972878684648833046) (lf 134705812644005) (lf 134705812644005)) (lf 3391797)) (node (node (lf 100065759912070) (lf 1135007169977679926) (lf 100065759912070) (lf 100065759912070)) (node (lf 8389107771) (lf 124807724597316) (lf 8389107771) (lf 8389107771)) (node (lf 2056431) (lf 1153040262600785952) (lf 2056431) (lf 2056431)) (lf 3359083)) (node (node (lf 3557105701) (lf 112158642487372) (lf 3557105701) (lf 3557105701)) (node (lf 14027399365) (lf 828743704692031500) (lf 14027399365) (lf 14027399365)) (node (lf 974947) (lf 972880885953790012) (lf 974947) (lf 974947)) (lf 1135006071070359604))) (node (node (node (lf 188423) (lf 1135032459483644004) (lf 188423) (lf 188423)) (node (lf 131404458745999) (lf 1022405085873045518) (lf 131404458745999) (lf 131404458745999)) (node (lf 102762974726246480931749908) (lf 8560262105793049591822) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3162371)) (node (node (lf 5435957261) (lf 8855274923874838855732) (lf 5435957261) (lf 5435957261)) (node (lf 1396180759362289686) (lf 1022435873407041568) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 135805189808295) (lf 6493974574551758274586) (lf 135805189808295) (lf 135805189808295)) (lf 3473729)) (node (node (lf 12416458905) (lf 1080963974583681078) (lf 12416458905) (lf 12416458905)) (node (lf 21475328032) (lf 1022431477239513148) (lf 21475328032) (lf 21475328032)) (node (lf 893029) (lf 104464611246116) (lf 893029) (lf 893029)) (lf 3375481)) (node (node (lf 88859811084653856798556166) (lf 125351037190228) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1679437) (lf 828759097855049740) (lf 1679437) (lf 1679437)) (node (lf 2056419) (lf 118759604584536) (lf 2056419) (lf 2056419)) (lf 1080966172666970117))) (node (node (node (lf 1106053) (lf 131949851967495) (lf 1106053) (lf 1106053)) (node (lf 97318457376912) (lf 1130485979774369812) (lf 97318457376912) (lf 97318457376912)) (node (lf 104576584816600607743361050) (lf 846777894948012052) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3195149)) (node (node (lf 1812111379) (lf 98964502904884) (lf 1812111379) (lf 1812111379)) (node (lf 9076626847213796245654) (lf 137999715893284) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 7584161833) (lf 104463940157466) (lf 7584161833) (lf 7584161833)) (lf 3178833)) (node (node (lf 12684845205) (lf 102260621885498) (lf 12684845205) (lf 12684845205)) (node (lf 97926681115941660810297348) (lf 16845881436) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8523735087) (lf 104465954111536) (lf 8523735087) (lf 8523735087)) (lf 3383707)) (node (node (lf 7046766629) (lf 131948912263254) (lf 7046766629) (lf 7046766629)) (node (lf 8707800064226900869260) (lf 846753701934104588) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7852564533) (lf 1153049060572987452) (lf 7852564533) (lf 7852564533)) (lf 1035940073541779532))) (node (node (node (lf 1006739467) (lf 9298077843139431333934) (lf 1006739467) (lf 1006739467)) (node (lf 12148170899) (lf 1022401787874983958) (lf 12148170899) (lf 12148170899)) (node (lf 140751985574048) (lf 828750302432985110) (lf 140751985574048) (lf 140751985574048)) (lf 3178789)) (node (node (lf 46732801122323) (lf 9298239976024551850036) (lf 46732801122323) (lf 46732801122323)) (node (lf 11585104749883086422042) (lf 1130506872374657072) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 893003) (lf 792721501521838112) (lf 893003) (lf 893003)) (lf 3391835)) (node (node (lf 157232310468622) (lf 112155958083660) (lf 157232310468622) (lf 157232310468622)) (node (lf 1035937878814244998) (lf 1130522267685158992) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 141303419347177) (lf 972881984928546864) (lf 141303419347177) (lf 141303419347177)) (lf 1080959577141149742)) (node (node (lf 11745452195) (lf 126452293746778) (lf 11745452195) (lf 11745452195)) (node (lf 1712209) (lf 6493947546356924235790) (lf 1712209) (lf 1712209)) (node (lf 1693418338862825560) (lf 1044953867785830488) (lf 1693418338862825560) (lf 1693418338862825560)) (lf 126450682986503)))) (node (node (node (node (lf 1597587) (lf 126452897726554) (lf 1597587) (lf 1597587)) (node (lf 61026049777679) (lf 846753702403866636) (lf 61026049777679) (lf 61026049777679)) (node (lf 14161559698) (lf 882806691564388366) (lf 14161559698) (lf 14161559698)) (lf 1153060609606975724)) (node (node (lf 3154255887) (lf 9298239972726016966702) (lf 3154255887) (lf 3154255887)) (node (lf 134702591025301) (lf 124804905271322) (lf 134702591025301) (lf 134702591025301)) (node (lf 8707908163813707907236) (lf 1153024868766679062) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3408183)) (node (node (lf 2214797335) (lf 1135007169977696310) (lf 2214797335) (lf 2214797335)) (node (lf 8389107765) (lf 12349038684) (lf 8389107765) (lf 8389107765)) (node (lf 1859755) (lf 6936768495413189017636) (lf 1859755) (lf 1859755)) (lf 3375473)) (node (node (lf 125906229436579) (lf 8855473095452583051340) (lf 125906229436579) (lf 125906229436579)) (node (lf 15638077641) (lf 675616916093714444) (lf 15638077641) (lf 15638077641)) (node (lf 811059) (lf 114361961480272) (lf 811059) (lf 811059)) (lf 98965107228724))) (node (node (node (lf 1237127) (lf 1135033558861054054) (lf 1237127) (lf 1237127)) (node (lf 8781505959233624260750) (lf 124806918946830) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12618104419007622332438) (lf 6493929535256949604372) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3416479)) (node (node (lf 9731956877) (lf 918833285802065972) (lf 9731956877) (lf 9731956877)) (node (lf 105015777091751) (lf 140752723378208) (lf 105015777091751) (lf 105015777091751)) (node (lf 9076843046387410583718) (lf 1153009475872096282) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3195205)) (node (node (lf 6107127827) (lf 918836584605384762) (lf 6107127827) (lf 6107127827)) (node (lf 13356277955) (lf 103360737542204) (lf 13356277955) (lf 13356277955)) (node (lf 16175177957) (lf 936838888621211684) (lf 16175177957) (lf 16175177957)) (lf 3473785)) (node (node (lf 127005338427555) (lf 8456454228) (lf 127005338427555) (lf 127005338427555)) (node (lf 44535388872717) (lf 7969786150348663422988) (lf 44535388872717) (lf 44535388872717)) (node (lf 1859763) (lf 104466221858876) (lf 1859763) (lf 1859763)) (lf 102263037575173))) (node (node (node (lf 1646727) (lf 7527082325669036064814) (lf 1646727) (lf 1646727)) (node (lf 131953274978448) (lf 1022413882368851988) (lf 131953274978448) (lf 131953274978448)) (node (lf 68725718605901) (lf 101165002620948) (lf 68725718605901) (lf 68725718605901)) (lf 3244303)) (node (node (lf 3422773267) (lf 98964502921268) (lf 3422773267) (lf 3422773267)) (node (lf 101717107974297) (lf 124806919143462) (lf 101717107974297) (lf 101717107974297)) (node (lf 132506789404841) (lf 891797394789285914) (lf 132506789404841) (lf 132506789404841)) (lf 3342673)) (node (node (lf 12684894349) (lf 102263037804602) (lf 12684894349) (lf 12684894349)) (node (lf 8412634141899923931268) (lf 1022431477776384068) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1958119) (lf 101166881669168) (lf 1958119) (lf 1958119)) (lf 3506559)) (node (node (lf 12416524455) (lf 1080989262411497558) (lf 12416524455) (lf 12416524455)) (node (lf 1712331) (lf 104463000633356) (lf 1712331) (lf 1712331)) (node (lf 16443547829) (lf 140751448555600) (lf 16443547829) (lf 16443547829)) (lf 1135019265344110668))) (node (node (node (lf 10403029131) (lf 1026916379263664174) (lf 10403029131) (lf 10403029131)) (node (lf 12550824099) (lf 846759199962005526) (lf 12550824099) (lf 12550824099)) (node (lf 811043) (lf 828753600967917590) (lf 811043) (lf 811043)) (lf 3211559)) (node (node (lf 83418980840614172431630340) (lf 8412553067204515938358) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 105015911211163) (lf 1130517867491098672) (lf 105015911211163) (lf 105015911211163)) (node (lf 909387) (lf 882806692772347936) (lf 909387) (lf 909387)) (lf 3539291)) (node (node (lf 270353) (lf 1080976068271833164) (lf 270353) (lf 270353)) (node (lf 5973286983) (lf 124809066020952) (lf 5973286983) (lf 5973286983)) (node (lf 141303419314353) (lf 882802290162434096) (lf 141303419314353) (lf 141303419314353)) (lf 95665967710215)) (node (node (lf 837765199679471754) (lf 8855473108646722584676) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1513271052884082704) (lf 1153006176531857422) (lf 1513271052884082704) (lf 1513271052884082704)) (lf 1024123) (lf 138547525812308))))))
set_option maxRecDepth 524288 in
private def p27102 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd721b1c03306c50d86019836086cb00cc1b243018c120c02181c60906050c163048304860f18241834e158bfe385224fc481093d128e24084a28c4f181c31346258c0e1892310c6070c41187e303861e9e3317fc78c4cbd806232f238bc0410e2d2ed61058207176918de31b80069e5b02f47934f2b88862452794c2431ac53c9e1be8ee28113029c04380890a4d3c9602a80fb0cc6192a791c24f0486227a790c377090a0d142e1408f8b8603cc28f851d011e39fa78fc16b02ca01fc04d4f1d8aa612b211ec1f9065608f278dc5370336084a78cc6030c0227f278bc5570aa6226a65ec05d0026069263dc03f00820b6a603ccbd18f605cc6034f158ab63c4e203858a8eab37fc38246a38b9e07d42ab85ff0ea9191e32386a29e23173c299860f8bfe183a787c4c30482161a786c45f15a93c2e34d868d8e4e1a32784c02d00663c1e20683dc9c03380419b46118bfe1842708c1f51c213c162ad840b0b15397620c84528eab183c72e87549e071d4c780c64506693a3e2ff8e8f0c1d376e0cd8dda9df7066c77d4eff84ca0a2a6edc53708f2175c18c8263091e3766145870b8e161c9c34d4ca19bb6376421c8ca09dfb07cc1878e669df7175c23c8537048607c418c848f04263be6384873d0d1539a61218e689def146c2c546918eae1a4277ac1cf15d93bce113822d06113bc62ad840b0b093bbe2ae81f9065608fa776c06100ca095a775c55909753ba671086b09dcf1c9c3854ee58c1208b419744ab8aa612aa326c7350c9a0152771c4011dab3b5402a4ee18e121cf43a64edf8452071a335c7430cd51cb63a5872d0b45193e32780548cc71d143314413882601d276ec2b70eb61a8639e86a08e5f1cf439785a28d2f1d2c34b46ef8e6a1bba76dc32d047118c62f4855307ea0d9c318871109553b6622d89a89daf1b6432bc7450cad207606780749037207440d80748c9f193c07e871d0ccd394e02a8e530de13b5632687350db53b4e41c883b00e93b4670083349d9f04ec03a4ecd83e60c5c1794ecb8aba08f2764ce070ba213dc3064ec785e63b0422c4ec585b60b4c074812d02293b0e140827f1d113b0635686bb0dfd3afe3028dfc9d7b0c746ea46eb8e7a1baa75dc6bb0d591c4e39387129d73090c1114eb39d661d1a3aac7550d4618ae300862b0b360bba75bc6010bd618aa75ace210e8d399e3028e669c5718140a18e0505e2141c7154eb38eae1a8c7024eb18ac6149a757c4e71d5b07a41754eab880e0fd2754c3ad07a53a9e1cd80749d4b130c2c24ea39ca60152750c41908793a7e25a84ea8c8f191c343471b8a861612284c71b0a113a762ae82389d37157429347498bfe17ac316463f8c7e1d22739c603074e14e47394e9983f2149a74bce890a4d182e30586348deb1d5c37a4e1b8c12386a74ac5ff0a760c7412186131d270ce4748c7490e961aca1dac3b30a4d096e074811884b3096c035825887670ed41d980229d1f39ac746c6010bd2154c31544af88f612ba38bc483090e071a37ec6470e2e1422321c6430df93a2e3a586f69d130ec41d780229d0f18a470fce1f0ded0d1e046834701e2008a742c5310eaa191c38f8e83849e15b2740c4c509591c46388875a9cff121424380228c5f180431746d38e4e1b4a73ec5490c491b4636883c89cf71d243a587209cef092473b4e799bfe1c7a73bc5311cc215b434887570e3d39d620b845b08a139ce3ac863f0dee1d54323874708be18342c984509ce3153c3144e6f849e15ba736c4810bb6151424e4e6b9cba1d52320c6010c811c4639e87109cc307c47304e6983e20882320c1f10c8139663188e5904411a4e28486fb0e4e1c6a320c6310eba190434982430441399e13582ee9ccb081c2b646298c0218a2368c6f50eae1b42731c13b05d5398612482209cbf1bd472ec7570e8d396e39386929cb31a4c393875c9caf07142b081c89cab03840824e538e3a193a728c27d0b8603b416a42af85820b82152c2a50b5a0aba727c04103ba08a40e24e4d85860ba2072c0e701ca170a725c273060137ee2f88dfa9c9311b4235858a9c8f00bc09980749c8b12d41ca8e369c8706340d181a10bbe0aa2720c18d034538fe2a3854309d10fae1f58e3f06ee0f8c19f83d29c7f0e3c1c883d29c7b157c71dc3ad0a4d0006002800108620d4a71bc0411c6d38e602081df00e938de0e4802106ed38d6021839500e938ce304832c9c63053c0a982ac9c5f056c0af82ac8afb0e7c2be84ec8cf31d1433c4e2d83b601040c681c88d8f1d0c3634e2b8b42115a714c6070a8a176c3104e278c0217b43184e25873e01d2711c4f30c2a1d1c32386a30e560bbc28285a289e713cc27c85a305de1cbc39e86a69c431d5c3514e1f8c7e1d62707c4790bae14dc7074e1d84e60ab224dc4810935386e18183050b5a144c31346b9832a090410946458c8a1ae270cc14305ed385e08681749c2b174c29d831f0c1d384e3ac86a58e961a92708c26505dd383e0cd84909c1b0e6c27647198c021bd437b86470c7e1d1c3ac860d09e218a2172c6010aae07c431585090eb21d2c38c42e385ca01bc1714e0b8b8e14e43074e098b9a17ea703c603082e11742284e058c06050c1794e038486155c19a862b1c031ac46ffc7570ea937f62f6862c9bf7120c2b081c30981139e034806f04bd1396272807309cd) (q (ReplayFast.packedGroup 6 0x3ee629c8f449f6f04a40894fb587160ff27d9c31f0c293ec613983029f5f130c25d4fad8232096c07583029f57098c45b4fa9821a3a827d3c419082e26c27d2c10d0bde3a827d1c26b05e13e8609781169f3f05dc33986fe9f3b1a742d14f9b898612727ccc2430669115672f84549f2f04dc1744f958bca110c2fd4f938256044a7b4c4151ed13e4633186489f1f0c8c3134f8d8ba23e027c5c30f03e60bca7c4c6f30d4d3d8e20a84329dab0bec196491d84e6170a30ec61d0b8a245449b85e10c5a1d6c379891d0bf5396618381f906612476221891c924b1bcc2fd43fd9daa0ff230ec9251ec61874485845b1229187630e8925126e24742f5860b126a1524313830b0c5a1d643528f2f1cb13d8e49289370bc23d8c48583a7123a10647bf84509ec7249449b85e1123a106438c89351ec63dfc39347198bc2171c38c4f878c7e18327bdc5330b9e18327b1c5490286240419286269e7f178477ccf7f0e1124c620b8f7a91530d0c1ae461d9262120c2af8f3f0b4e171449b8925123a10647c389350bba176c45489151256110c7b88f6312160c2c30e8405075a149c1e983d903de0d2c04885370336085c77c84909f0f10642f58f7b12293e163ac8f838c7e3e0629d831d0c1d1c6638c845109ee13fc3068e6b0c513cfe49b8925123a245420c85eb1ef624d479f8f7f8c861d7c3164f7b8ba211743a1871908a21d647bd46bb8d761b6a7becdff08a23dee27f86289ef33b9c24646e586a214d42ea841508661b943708ee70dd2123421d8f7789860d9c25c4f759cd6183a7b9c6e70ea13d463078eb505e1345e2e385e51ea2110c70383670df2345c25c4f718b9210642218ef29edf05b46524f6d83c207127b5c0e902293da6221843a9ecf0c941964f6581120fd268bc6f3098617da689cd171a2610e463e4f639cfa38a44858ef312553d862a3835b0935194e32186529de70d447794f5f810a029a795c63f0e7124c649885e3123a24dc746875b0de63d744958f41126a171c79585fa9ebb172426385f89eb707b42764f5986420c1a7abc1e905c13d56325868303693d4e09d844e9ea310642218e0708761bac37c4f4f83a619327a6c1f906013d2e7a284548d5b1ab47974f49898e3b2629a8ec89de7116c77987089e8f19f41a94f459cbe18523a1ce8b0c7e1d0a7a1c01b014d3d062ed85450c3d3cfe79f814312020c943114f3f883211641d3890b1e7b152430f4f3b8a76183279cc5390c193cde2e38f358a72117c7998e5f0c193cce20c845f1e5b0e9c2284f2783c606a278ec1eb09d13bce21986e30df13b7e07481129d9b0e9c22a4ec986a21232763c1f505ed3b160f181a09ceb07ac2764e61867e0dda72ec4c70bed396619289009c87042408586370c79388e22185f68e130e9c38446318c0218c270cc03b1e59384601d8f269c0718147634dfd8c0239623abc1e505cd1d2e2ff8e22811300f4044474598f63b123a1c5ff1d9113d60188e4289e713d4279473d8c02380a320c5570c810fae02183ea8e77181470c473588f63c72399c6091de51cc63028e10895711ec255472b80823b7a393c6011cb91c963028ecc855f04b4157471d8aa2398238ac6011bf91c263018e748e0f032412f42f38c0a0bca246c479091903ee01380fa833b00a40ce435580560d521a9c02b06a50d5e015835681270094049410f806e043a07fc02701fd028601a80a0836f00e40db41b9807206e20dac039036906ee01c81ba81fb009c07e436f80760dba1b8c03b06e10db601d836c86e700ec1b9462d8c0218b2256c47b09591a263a586888e071d2c38346518eae19420c5c75703151ba63ab86e88d871c74361467b8e3a19ea32dc71d0cb51b7638e87148d9b1c7436e46cb8e3a1b3231dc7350c751b0639a86c08d031cd434046658e6a199235dc7350d951a7635d869c8d1f1aec34746738d7619ca373c7030dcd1b5638186d48ce31c0c33845098e4e1422380c7270e491bce39e873a8d331cf434c46e38e7a1b8a362c73d0e111abe35786c48dbf1abc37946cf8d5e1b7a35fc6af0d9d1a0e38086828c731d1431c467d8e8a1afa31bc7430c6d19d63a1867c8b471ccc2d146538e62168a328c72b0b45062e33a818a80ab194c02a464b8ca20152324c64b00a918f63248054800f18f4003463b8c76001a31cc639000d1ab635686bb1e631d843144e818a9a11ec7404f2f82860bc42d0860105e6141c2cd85010c521bde3ac874b0dee1162177c60505dd0bde30282f685e3181417842f58c0a0bd2306c5ff0c1918562ff86148c2717fc3094e0b8bfe382a22ac60308a91166301845888a3180c22844538c06114a22bc60308ad123e23c848e892311e42484eeb89063baa78ac5431e293c262a18f089caf010472b4e55805e395212dc03f04b539f63038e7c9c9718247254e4183b63902722c1e11c8915f60f6857c838b01040e241c78082071a0e4c04103910dde0218376839701040e541a38062068a184c6090611188e30386228327121c0c94349890a0d22260c4830981045601f8114823300fc08c4117807e045a053c03d014d026e016809a820b00bc0824113807e044a24ec4810939128624084a0897f120c25f44bd890612f225dc483097512e624184b8834300c40d041a9806206a20d2c0310349069e01881a686bf00cc1af435d8066) (ReplayFast.packedGroup 6 0xb2a71bc6690dbe1132529c1e11d3d294619f83608de31b0c37842cb859601c403982e9184d0b2e5288c39007630cc01c8c0f1c8a30f408c82cb003e03845f48a530bbe0d84618842f0fe2122c613829d1815294e01c8c0f20a2309a528c03b14a230ca165c03b18660b2c528c12f059f0e4c22742cb8072303c16582cf10170b3461742cf807630cc5288a530072303c25b905d02310b2e61c8039181e00ec6198a5314a2398461882cb1c5a391460584a1187a122c3f8844310150b2e16582cd059e0b147288114859701c403783771c6e0d1416782caa187077c0e44e5582523952860c18d034142fe13f81fb060142f625181e7093542ee2a38359094541ae2e4906aa17303047af50b78832116285ac715124a1d6a859c1ed026e0baa858c1e503513f5e2a083231fad3ee6799845f1f713dd67ba86288b1f066c844458d8b1e142c2c650af8a8610342c250ad82560452855cf81215339ec74150a7825a045a852c63f0c1d428e26785f69c7b120c71e506d8a6e066c83650a1898a1534741509f83c6095a84ed0690bed426e314850105dd426634c86f30e5e0a3421185faa12f17e484ac6f30e45424e1278212a12309e41804e838a623a0a847c4db211b15642c2508ba02618a2844ce3304c63e72843cee70df5421636a870ca107079c0d4508187360d9283fc2630ca134ee69e842d1a753cf63198f3ca0fb153c805507b9dfa3ba67748334a0f3093c19a507783e60bba0e2c18d038941d60f682e8a0c3153c2f084cf20c218a2839c4051d51418e831875c8e071c0c390507195fe1d6a837c4cf20db123c83485f8a0d7133c24650698e061ce27bccf790e7d419e3478728a0cb09dc08082a8a0c71c042b650619cf215aa82fc40506b9417607680eb0b85124e249863ca0b710bc06a80fe87bb0f7428883d4a0b309fc0fd8306a0af0dec19e80fd20760d4a82ac0bb20a71b6c1fd5051825a077c16282e6a09f12a40db83730d7e1a12826c36106ba151c71d44938cea06d410d80a6879b124c1e6835ea09712c41bb50498a2614941ec504785360412822c3a109d6128c27690438a7e13aa820c5df09452c0e217833d06a519de58186768d5f0d4c357865ca07f01cc80b503d8a1614641ec503b8d5e19a281cc6b1066d40de2f88561038612ea16cc5dd0c4d0b4616c85b505a13f8e0f68fe2a06b049406a8439021d40ce1d683d8960719d40db42a3817e2c0a072c1e7003a03941519031892e0692817c49909dd0b2e16585c29ffb3ff407e502d89320d82814c1b90cea19da811c49506c118ae6ff8e210c55403e2df85b105ad402e30285970a121aa43ae862a8b2f165c2cf90078c52384c1774ea78766401a724c1e5034538ce131828a96ef00cc7534b6d871202ec7714b43863a18243038b3986320c3c45c4b0380fa026a57fc6f30bf12ba620f85c295cf106420a89bc95af194439b474b84d61d2a344c689066916e6770848c844b166c17740a38b72150c203855b0146162477284070ab60eb41fa84070ab6150c051858903d216e41d683eb07fe0ba40348e3304490ffe16182bf1dd5028e1d68543080e156c05183f507d6101c1d6855b01460fd41ca837509b60ffa569c0af015a33ca567c133052e0baa530c0bb016230021ffc4070a860eb480743f987f201341ff40a38b720eb42a1855b07e2028c53084c10b5e17c429382330661298615f82350661028e1f8803d03da408c2bf85b9080e150c1d6900b076e156c2b280a28b730eb42a18407090612042dc84070a86156c530858895770e245bd4a6194c2120c1f54a6d951205c45244a6782660ab2530c1e9075a296e80683f494af2dac57384a9170116e60f684eb07360f4a051d0290c12148c2dc85bb065a0cbc72482bf014602941ec83d3073601d472384eb023612641ac81930046034c079815914ae2db45bb8ae915a62c0c0e880291c31295e52b8b3915fe081c5674a5787120fe436d86650dde296c52b8a61085a03ec5a1828715ad2986530833314cd295e07e844d14da10e452b4a5b9576296c815c42d01f940a629380870466029c05f83d89dcb030c1168ee50111409e1608116a04b01ac03482eaa0470b04810c12d05d1407e29d85d10c1d40762e585cd11ad406e2f48e8d0e2212aa80cc07d014d405e03882e89cc30e3c73050158bd23a347ae90138de61d6a112c527044a095a808ca73050e2b62807c36107a5403611680c304ad402e019802d07ad3fe613c8ff8a01304ac08b50078abe149a802c6990519400e28983068d131a24359500183f23f2a7ffc5c70c213ef620a8fbc9f9f14d47e74ffd8cb6199a7fdc265061a0bc27fcc32b03f20c227fbc3a707913fd62f0862c9fe704342f78fea9fe317ac3164fef8a72184a7f6c4ff1c0d3fae13182b68b231d7c3a8862f0c5a13c42c8860c9fd3043415b4fe783ea38127f2c5e11f8d3f6e37f86431d761d7c7ed4dfd8aae37f27f1c3a109dd3f860cd85d7091d3f7e131872e9fbb141c17b4fdb8c5e18b4280859b05ed3f662ab862e9faf17743104fd58bc61cba7e9c19b05153f4620b84529f9f0d442484fcd864209cc72c8fb09f970c847254fb186423ec27e4c31b066d3f1e3068fc59cd618b27e1c5df09353ece2e9853b1f653f0603e80229f7f155c44c4fbd821a110c21e4fab84d63eaa7ddc4430865))) (q (q (ReplayFast.packedGroup 6 0x12d45dc9151000a45346b681250cb6034c07e86670096007c2078661222e43fc6b58d67092a454a330c29d016616cc678465b8096034c1bc839f14a6193a207c0d3024a03f433384b50096007c054911721fe35ac6b3849509de103c1af400598a20014092914d1ad900165dc80110016001405480b3016e33c46b5839f00ea16ce09b8d54800b2ee48a880d318a212d4025801f0c9e0de400283b70b660e1489f45b398a22ee48a88005076e12d4069804b0c9e0de400f8d6d227e0de41bd83831ad235ac09c9120800b12d4069804b0c9e0de407e86670cb60044005801f15ea2bdc049800500f201dc6608c1301d203c40778c870b8619846b6904b1ad20df46b580c50b65454e277840706bd1986069804b01fa445c3308d6b07ce35a28a8cc51229a35b48a7c42d1add414e3269052a29b12cc8a440e587420392330c37f0cc1452e1de8d6e896b007c01d80391ad235141ca84b506ed125e327803b006a125c6b441398272033c14e512199e2416e1f891429caf33c405d80ad1ad60f9c6094a53816e35aa330c4390cc219b6363836c8b6701d4259c13b1aa912c62188d6e81cf0fa4609404b80963552072c139018d012e072804b190e073400f84b11ad2395c14182770b66039c628866d055a40b4259466d81ce31442d98e57050612c46b480e50096321c0e6801f0bbe0b1c259cd670cda448c6b640e78b66395c13b80e5039a007457a8af701ce0a7c89085c31a8a12cc0e4466d8872013c82d86610d8e19b22d9c01d01ca12c45298d711cae09dc02585b303ae347c14d80f302920cb46b246f18de2113272bc0e505c5294e0e68d7103a635140e48e57097112de0b98c12896303940258c87039a007457a8af714a63e5c1718cf104ee12c46b881d31a8a072425b85c301e205b466044b18096321c00f8af515ee453425883f10b86304c07881731981294e07282e30b56169457a8af70526177c68f81cf03ae35145298d70a24704ec174466d80a60cf41b640e581ca347c0e7914a858f0e6c1b040e58562012c643804f01a6007c07285f1058e35140e98d71228e35b48a68d690872043c33686630cfa448c141829b18a2416c8168d66a247014c0e6801d034a122424c8d67067a0d5c2178c510266448a8a6c39506ed03960728d7103a6452e6a2827d857e3592072c0e504f9451e09d914881cb2bd457b80e518a20ac400f828305260b7c078902d1982359c8a38d6d22930e8422751478096321c027905b0cc219ac81a905d9ad240860b9849787e2304a13ecaf515ee09f40258c87039a00740d284970b8603c46609021026e40c60b68cf0a0430734175404b839a2bd457b804b1aaa0b141648d4503a6073c6b890311a3d012e0e68d55025a012a40ec01100160e5c40e404b85ce40846b8804b039a2bd457b905d058a17c46a29031039e347a82ec12d039a0ba2810c1cd03a635146aa82c52041012e0e6801d009635c40e98d4521ce3552025c28301c23144029804f009607340698af515ee451c82e85df09ca13ac2b2839f07420e6c6b58d6d1ace10bc07f86670d9a10028a3c0e101d607342d282a9025a0b24174503181da007482e8293206145160e48d44a287304c8a0c17102de321c0748cc0a27f0d746b3513d867e0e3c1ae513b82a2330289ad1351add44e605b83bf012544de2368d72a26b056c0a78bb9198202dc1e0913380f2024a898c1ed00e944be0ad8bb8a25b08d46b2512ba0ba0452894c3bd06a5449e0708114a24b11cc6b9512383da0baa890c1cf1aaa0a6c68f429d8016004403a400f8012003c03a4293853a0a4c2e1511f8786024a88ec34106bd446e0f684ea852b041414a829f0b85446673080838abe12ea040c0810106149a816c39b205943060ed90c09c9f0b34727464f804e193a88bc027024a0e243275115867a12a41b75113825e3daa063c02d018e01d2888c56320311cc61868730a21f171c307462b83e618aa886c5ed1da218a2817c34306c53b6676c89fc9de314fc7784231844e08c429342198862415a108c21109f20862341c39b205d192e01c83810952192c34181b8a21701bc0398361003e0412884c0210349441e06b9105824a10b471bce3701f9440e0e78185033944060f681e50939194e32984569c4b034471250ff80560e1475150fd88722a3a87dcb0f06662bc287cc0851cfd43de5628b0f050e298a87ac0ad149143ce2b48ab4a1e329640928ab68ff313244e047f38902120c3f984c70ff143be24184cf098e267c1a889c8a1db120424188eb099223b286fc0f31cfd3bd686f8b6507062dea560cac11dea2b62875c57f09c943a6093812314dd439e16281c8a1cb02fc80c50e3817a02bc52450e1850e233a533c2e314ce0ba2560c1d703a62b0286fc38b070e2d7a86ec0b30176289a86dc29b1ca5436686c8b0903a22bb286cc1d903a62b72535ca6b0872295286bc07100e60baa830c52b20c143564be84c712f5434e47684c711e14346240848303da13ac03882ea9ca712042438e52a19f388434a50cd89162ac2543c03b006e2a1a4d7c481090626bc26389aca19710c446750c996ce10bc5c150c7956210bc55b50c5890212141b05051890612141bb4e9f8cea18f2729c1e5034939462ed86269c8b153c3174a53872a294a165c03705962fd2405ce5308990b2e01c8c0f1016) (ReplayFast.packedGroup 6 0xe1c88a512f824603f23a1c45d0e853d762f18f5c831711fc0c5505f8192417a0d2c1e703490f361cf83cc9ca30e7c72842d9864e0b62336c3230cd944b609491268d07079c341506b8a5641aa823c133208d423e29f908ea24b078c0d14ad381622b4a530c0bd14c1409e09690268e6b17a439a44ab8bd212aa395c1dd0e55444605f9110838b076c0e242cb806a0b2a528c38f14a144861cc90c49c8300c472050e7861a09248734ec39d123b0c0a48306a1ff1aac32184569dff173477f4e37824a38da873cee90e613d862708f60a0f717c42604ecf83d23b3a82fc1e304bd4176396869f0569416e1ce844ea09f0cac12b504d8a92189a825c037024219327e1c1a11f86068a818c07300da095c2ae825ea057156c12e50238ac60fd20d2c4990349408606b812520553d8e0618f5e9c4b00cc06583cf00ea00541af44b7819612da046c1eb1c49022e046808b0a4d39462c08e749ad700840d14d698ab60eb42a185269a8b14e41d3845f07891bc61c18429077a1bc41a9491d8c122472678c31b1e223cac7ae4c51861e41ea609c14b029239fa5dcc4830c120bfc1988ea70be2070425d4af78462294e0618088903b11847b146618cc20d72365c55104451af62a28e508cdb392c2ee86698a26189a330d04920990f561ea83d90a8e29422d9c2791e9912ce38a8e170ce21d7a258c54303d616045bb83d286ef171c7ba40ed8ab212e2072c12d0582044a025c33f20990016002807300de0ddc0728c8701c23144076914f01ca321c2588d69096600ec0708c5101a6012c529864e896312c400284b301ca321c0708c510096034c32780390b650dce29f849c8263122c4d640ed81ca321c07580ed000a01cc00f81311ad60dcc6b8838720be359a1b9c373000916ce6a281df1aa912de1e7809a8967039464380e118a200140378073024a0dda207c0a70436413a072c00500de01cc072812106ed0396002807300de03941bbc44f1ad9039e041837681cb039401b804b087235a425883f107c6304c6b5838901ce33040718c51004e193432c9141081e33c224bc3c101e301dc07840e781ca10e482e40e581ce039433440f18156024a073c0e519e235ac0738121224a35b2077c5470939039e0738c5101de359c0718cc1000a01ac0398017003e2bd457b81731826359405383f301e103be07780e718a2038c660802b092d03be0738c5101ca33c405b912e81cf009c01b8005009603bc0738ea3071635c41b9c1ed1aa9039e0728cf1016e2ee489d80ef0d9602c4609804d000a01ac00b9021014e039c6b440ef800a01ac03980d3002e007c57a8af70cce03bc0588c13014e158c07e8d6f0862359c6b280f184664132077c027092e330407880ef06e5125e01b800500d6012c00b81732042304c6b480a706fa1984073437381ea009c01b81070096007c07981310c9a1b6c1b9440f9ade05445dc83c100ee024a1b9c0e519e20fec0a88bb9078235ba073c373225a35146aa84a903da35c2072c037000a01ac025801f023e05b466080f101de038c628802701ce35ac05d81310c7a1b1c8a08d6518263d7c11a83f11a8a35546b481ed01ca0dca09cc185036903962548d70800b001407180e11982321c072903082630de41c5837d1ae235a457a8af70706103c6b340e5800a04c407281390539103e811904b0b8504e60718cc101c2321c06084b681cb03946b58005003a0de409c8d6d07420e4c1cc8d711ad2359c19e810102b644d46b78bb90cb20f0436084b306a904e600280e1190e038c660905d000a0384643812106f203946b580d3003a10e42078d67073635c409c86c70cd6043c15885b306e5103e0708c8708720de419e866d0273195489a40e5800a04c40708c870022002c09c80cf103a35b403a8d6702420de41cf83911ae235a421c833d081e1af407284291add103e00280e1190e034c00e86c70cd60dc408782b10b650396002801d06ae12242458d1f02020692002ca53000a35c42078d6d01ca31441c6804b01a6453c24b4e5780f21976049865d16071b3c1fd4a5394a635ac05d913719e1294e1f48c13015a19a62358cf08cc31afc02a45b3894a12a48a244b5876e024a259c4890916069468f44b187c60fc46b580b11825103e2338cf1081e416c6b4440f88ce33c42078d6b01cf4504073440f81ca00146b88c51004e012c2338cf101760e0401d840f190e18f433a816d228233046098d6502920cb419782b1043608d46a284a90375103e23380e902c90396628811b00a2048c08e812519e2321c6b680e9198203945dc8079092a359c1678d69067a103c6b58139873a04e224ac399089d103e1df91390cb21b0420740e598a204746438d55024a35b40918cf100a2046c0028d7100220074063839307320e746b48d671ad60cf48a580e50d9219f4207c4b106a5039619e911506de351425290e6800b31440088005081e048c0928cf101ca35b2207c0050022002c2078d6d0742039467884b300ea02fc8a1440f800a12d4628804b01a6002c8a780fd0cce1b0c24a8661076e103c6b3838521fe2c0c6b48e350b66395a330c00518a212d48a784950cb7005c04d44958096034c05480cb222e35aa207c0d3229e03f433486df096a012c00883cf1ad6445c1c480b1015202ec609844d16ee33c40958c8708720fc46b4400598a2)) (q (ReplayFast.packedGroup 6 0x3240b5834785360a540c98346868705940b3829501360d0c8cac40d07a536ae0f4825681cb03a40724c919b6e10b42188daa98bb30740b88c9098b7316c2148c5ca31711cc6cb842d1b3145562398c4ea0df41bc62c508982da3242837c4651b4610b46d04e9780d601a41744e6583060222726c4c90ad938ee0fc830487a328142638a0a87970f2c1e885269c372824643c5d506a2321c67fc41719fd32666678c9902da34126aec52b20dd33fe1d38456989f357c6ae842d189d324e6c88d57066633f2381c52b099e1c0c83541bf88b606fa381c7030ad900160028634990f421c2484c1f941226a470d8e4c856714641e9422f9c66465c19a4005a3160014273832504b216cc27a8c87045e281c15982730cda1774116904d0c4e269c28683511c360aa460f814f01c633fc0898171192513d60f482e88567281c27388f91d5a0c640cd8f271a4d08be0028241064a09642d982b30cda1774117904d0c4e143470d813d029213d471d85d50a62455426784171d2e06fc4878e6522c13a5e2ea8d651b860d444874e3b93e2267449785cb082e0e9c2f384570df21bcc74b44f58a62347c8aa84f50baa45546b2845b121d0ace12c81f90c120acc2a4904d0b5216b47a6822f1c750ace12c85b309ce3ab480e8149022642246cc8c991b460c6411488ef11d222b46a584170bce4584159918ea113347c8aa84cf08b6243c6ed88ca990f462c002832504b207e4273830704e60a04082846d02c9107e2a49072837f175429584cf082e0d441d38c8709190016002813d064a05240a581bf0cda177482686270a1614342948e1b083e281c4fd89a7082e0d4422d83a71b8635fc22b820b0da139361a8845b1afd386e1398363205e0d94010891d00e201cc0d18e4d054d107e84485d51c36093c2679155082e13d46c684e5210235fc1a88e6522c2107a8aac4cf0baa265c1a8906b0d8a3b9c391873f1d0645842a889290b66224227ac4cf0baa105c22d8e6522c213d44d185e3214217dc39184290d8a41aa732c73f0e723994745910b89fe1162844c24f13e2267468f8603082e0e9c22b86f90de642242d988970aa207c458250898b9624bc2f38e978bf638f622189e29c37093c6b78d1f0baa093c2678d7109ca359427a899712520d442f88d67205e247227ac45b083f243c2d985f110f2247427a81ab20f60dd420f4d65a2c20cd432287409a3f27c422d899c837f40740df88f9140e27ec18c819b08f2180c20b8d1f230e16cc49b85e72111347e6aa90b11a3d06fe1278d65063223bc3ce879f11d2133c73f8e1b0a9241342d285ad037e16cc43485511d061c8c83986c5069641aa0dfc60905c646546b081f909ca06fc2b08e969c3723bc465835108b635fc8408d8c9acb093c3048d6f1aca0bfc70d84cf049e35c484184e51a3e066c474845b1196152471e4e1b849e18244f8845b1aaa267486b854922aa35c471e9190990f421c22b4005864a46741928005063223e44778531049e11e426788e90c06321c13c85b3060e21a40f785130a4a154474191710e460e9c36288cb20d61014660c34b07a5321e80e82e3115a357c8b0873f1dce119483582bb88523572002c32520b2069c00288f9140e066c68f8d27230e16cc17140059c36416412780051ade347c15d88ef0f3a1e7c2678d7111d2116c465846d08d2152474483d302ca442c1cd84ee8577093c660819b1aaa0cd417182bb05821adc2d98307190e396c44b81ef02e61b2a8cec2730bba19a63348306a31b15442b6518ba3161af431a4d09985234240b88c9c960b105c22d83a7160a46328cdc19f004516ce19585b286830d041ae4e599cb20c0a8ccc4c3032a12728cbc6970d6546561988259230e355a8c9c135020946462679184a31f2c7c39b518d8d26115a8c5c3250c693d9628d851f0a4a3d928c4c1eb04bd461e127824311412c7e58f8b1b0ca146162648a02837f15840df8193210612ea6dbcdb718be10bc6d65183882e115a8c0c0d104bd45fe276849ca2fb42f4039839b034212728bdc531042945e67419095216945de30184170e5945d617482aaa2e7030c12f50bd894642f40d051719d061bf438f516f899e14ac773868d0e0241ac10a83bf0ae145b60f6839509dd399677387011cca123a8b5d03722d3130c2fc5167898615b28b2c24920c507de0fb81bd0325458e29985cf091d458626790b4a2bf07040c9515d80620194017806305d20a9222ac3a708be11547bd4a6794ce0a9a8adc4cf22b341c47225157a0b2068a8aac1ed09dd418e2a7852b1c8a133c8315153861a066c83b90cf1dfd452e186852b229645463239076a29f153c18c824f2219453618c824303e23c6a8a5c19b03e6424a8a2c1430c5e18b428084ff0b32380a8a1ce151cd739ac7ec514184f20c1a7a5c3a708be3d2a84bd0970ad944fe29b85d7099e42d48348fe0a277404c7225137863e07c41228e151e36104e347875288231044209507784ca0c4c83b47f9899e1fe285ac5e70bf1390e01b8e429d4f120c753463188f618c2025c38f0095192e0e9864a852b04cc14a506d8bc242d2822c5d720d92db60938b6c9e43010c790481d8ba22072315c30f0c550dde2f083769f7b07b4822459789f6165a779c5ef1f7939de2ea8ef289eb154473b41db83b613d289ac54f1c4d38961cb8e24a22b) (ReplayFast.packedGroup 6 0x3a0a106c01f0299076e1a88702810340dc5074005843e001431985cb010209040ed88fb063208347fc893905c6179c13183350d6a1ac434c86f3051a17ec211842d163d083647d813d063207e43048149029627f410689a908b633fc78086fe841b217442d8e7f1ad1076e10f81f904e63d6409e80050c66087c040857b0aba07e442e885b0c1205240a58e7f13fa149c0ed820c868b36cc1df8bd2841b172c19085b31272179c1d2841708ae1be437982c30bf5076e304845b1ad226a2040c0050c6627f40028633043e076c47d820d093e15742e58603082e1a4c1a28ff91272179c1318081081a16242618ddb216a282439c84db0e5a11ec5074081800a18cc10f855d0b961a4c7fc893904c6179c20b86091352116c1d38653163a1b4404080f5051a2c7c34a46d182f60cdc58f86b08103058c6828081013602fc0b78c228ca7180c5498652868b172c34984170c0615740fc885d10b618240a4814b1cfe149c1a282fb047206ac3688939037a0eca368c5e704c62c4c82e43458aba07e4304885d0296216c0a48e7f0a4e0e9409e84170c06172c2d98b0d068a24e462b85e704c60d1c32886f90e6e115c21685fa8d2714a42a1853f135228240cd83510d26124409e870f1ff21a747198938893f23ec2ae81f910ba216c30482e31ff20cac09e8149029608e473f89fd037a35a41d989a90a4e14f429f8693054b066c504420d863223ea0edc0050c66087c2ae81f910ba216c304827306420c1c09e8149029627f473f820d054a149c5dc834518ae462c0ed43459aaa05546cc8bc708b608244d48d27081a0ebc1ee902d0b11076e002821f0aba07e4190827303b50a9620b85290a8614fc34989a91412116c1d3835108ae1bec37f86d30c8a0f241048334841b0014319821f03f2217442d832113fa09cc183814b029239fc09e855d0c1208341a285271772127c8aa82a4893f18cc09e834502aa127c5db840d075e0f741078589205a3472152c0050c66087c19081f904e60c1c09e89fd068a2ee42ae81db854a305c0ed823b017e05aa1a2c4170a52150c29f869313522824107845b074e0d443688456841b0014319821f03f20c844fe8273060e04f41068333040e082c3498bb9068a11cc0a8814f17a62f442168b96868b0014319821f064227f40fc8273060e04f45d28155068a305c04c89a89773001410f855d03f21824319885d064209cc183814b10b6052473f85270b663a5c5dc82e91f2e01c47238c17800a087c0fc86090c6621741908273060e052c42d81491cfe35a478f4bb98aba077c0f6823b07c21622349c5430a7e26a4504855588b6321a1a3c5e71fbd087e10f80050aaa0d0c75685750af60d1c31988a311f60c641218609066a1adc359868d1d16453450484810d26332c5298c1d02de11b467e4693890218cc2ba857b0c123b9434982f91992306c236816f19f51a4e2408d6913521c244fe4555800a18cc10f88fb1146172c18c8243066a1adc35a868d0de64534504853f053e102c2ad8588868f001431988a3043e23ec18c82430b96217442d8149029639fc19a86b70d6a1a34379840b0ab64534504853f053e16241a183471d5a0414837429f8986136c14f441199ee305c0b88c8a868701bc0348256843f087c13980050c66217442d832106863ec418390590a26146c28f852503fa10442aa81010046160c772869307a62c1619f83f48d2717cc23681668be7032404d4555854a0aa40f185df0345127e31989a908b6357a208c32104e60d0c18381fd0a4a144c002863320b2217442d821f0c1210440808023093e26a420683d307b20cfc04c8f64893f001431989fd08b618cc45182431abd10461908273060e146c28982a50552177c8ab81e707ff102c2c44343800a18cc190885d10b6087c4518149029639fc1a1857b0aea160c7b183471f9642fc292802307ea11941ba89eb07d6110c76c8de0868f228c0f8857f0aea15ec09e89fd1e32217442d860905fe2ee46b48527141e26a41d2847b0aaa116c29e869319fd0d0e0028633064221740a5885b029239fc4fe82730b961824121840b068e26a46b482ff06850d1e09e841708b614f467f86f90dc60d1407a8155086e36141df8bc0868b116c15282a9032a177c70d429f8bf2178c507421f800a18cc451821f0486217442d86091f963ec4289851b0a4a07ec0fe89fd0292008c205829f05ba0d0c2bf8f6307ea0dd419f83eb13d63f0c24f89a91ee228221a1c63308ca35dc161c44313d50a7e28f851b0a263a5c6d58f650b120e541a28375067e17cc14990412235087e002821f08da18cc42d885d06620b7c16e841105860c84139830703fa149428f851b0a264164304816502ce040414a8023068a0d0c05f83f4843f0014319833105ba0b7c15f82c30642217442d89fd1e32228c0f8824304e6182409e82ff0292052c73f855b1ad226a422d8cff0dfe191419d817b232e0ffc002863310ba052c42d81491cfe0bfc09e832113fa3c640f8824304e6182414f8527068e05ac04c82a31352116c29e8b05182e087c6a343ff8a5215dc2a183ff1352283c2aa8b04853f0014319885d0296216c0a48e7f05fe104419089fd048609cc304829f0a4e16241a38b7720e63c7a14fc32110b6150c29f8f1f053e307a8cbc2dd057e0b0c319885d10b615ec2ba82570a4e)))) (q (q (ReplayFast.packedGroup 6 0x116c4fd4729940e370c89e90811bf6374c36ac4c714191b2e4d489fd000a006454980f68ae31bd47108e2a8103130c263808086b7116c7fb422f800a006407b822f0c6624dc77e827d8d4e1bcc3df89e8845f001400c80f7135224e40ed89fd04d6179c20b845b074e3bf435386ab1c421a8432186b1056e115c0b6833683b7001400c830f01ed06fe47d863311f103de4ba863312e5006613e8019045e093c0df8d770aca18d407b85490f860c3c0f981db0a621a3438082150ae202441fb903283b71cfc46f810f8b96043a07bc5650c6a152415886070b9609640ed8265061a439c3c0877b0efe14c40f98c17112e12042ed8691032a128c24e90bb06b6130c36586d501ee357a365c5310d161c8c10a8e830ae20244780469183e60c341098f0b1dfd076e2a4886911d20c3c2a881db1d061c843528fe683b7130c26784c911de23d42ed85f1093a430404141bf849e00646bb8691049e09f400c822f119614bc3e186050aca18d4303830f03e6076c47483a7037e23bc2ed801d11ea11ec2a69170803b12042f88dfb227a0dd485e801d04f62ba20dfc143037d076e465852f0f86186c2a288ef03b60d44341854d0e1e1b1447a868f0e4640dc10a857121020f046e14691849e09f400c822f0aca18d46bb8869119615440ed88ef0d7a0c2c2a285db119614bc2a881f5172a15b4390871f0e521a9434886451f161b2c0b78338972b130c264849d093623d4860913d097f17c425f4905a06e27da3e1c4c3099240dc47a47bf8b963e5237ec4151f751b562e586990de60a3421685fc8d070d44835466fa31e17e21dcc49d09460ee47ad46618bca17e230cc30d1dfd09f62b28635032e09f2224c1c305a509f61178019049e159431a832704f90ee689e8dfa84fb09c42ee85650d7a09f41538195077211243308619061e078c6e9825f00da13ba330c6bd0b960c3c7748d1e8773189c29486bd0c0a15942e582590c320c3c0f98af304261a1c34787290cc2225c4ce85510ade0ee437e4661899e3ba213ec6bd0bba159416e827d089219bc2728661061e374a330c56509ca0c3c6b8825f01a203246e58bd90782267433089a28cdf40dc8b68dfa8cc3428484a8f5c84fb189c28586bd0aca096430c830f04fa35c48408fe31ace10a46b6427d898646442f8827d097518661878d6e8893130c81b9190832f152416c410f8bca388a00cc22f0562159431a86070b9600143e187bf0f821f1412786d50616186430d8d5d1176305c4b68019120a03dc6af825909ce310c08786831b7240dc264896e821f15943e087c5049e357c2738c4306b60d6412c8481093a02340f58e7516ee158404c866081ef159486b90251d5e44047238c5305d603e407b8181025a04ec67b8c8b1b12110c224842f021e35fc3378b951d46135c0cb8d8d0932348a5cac0bb016636141e78bc0920b251c4828d5f04b238340f1905f1d8a097c5e9802100da03441ae8db3077e36b2482ceaf22020bac09d8d890577110c4af4019800a357445d86d50616159431a861b0c32093c1178607120a2e5415d84e7177e078c82f8ec504be006400e8183020a05340b14bbf8b96305c4b685310aca12745df81eb0132097a621c4a30936417c04683dc8577172c45d830b182e25b4298856518862efc0ca90c105761a0c6b084c912de17c481b84bb10e6152c81e81f107ee084c833856e85770f746ac846f05752efe24e84a307362efa621c16108ca313a5cac565000a093c36a8d5d1176172c1858c1712da241431a861b0c3214c43e2860721ae409475791011c8e0bac0c0812d02762e540488163177e068461fc019003a05325dfc4810b9642ec24e84a309863ebc39186990de617f42fc842d0b360a325cacc3f177e10b45ca4c3f82b232242168c45187e05b46214c89991233d40b68cc4920b00144824bcf979e0ef45e54e0d893a128c0f5913d1bf638327d7c5710ada3c061fb854b0cc13ba6298848f0e1e1b14347872304263786280856c9bb31a3410a4d5d8aca18d419386d5800a159431a85cb0daa22ec18c8de1182f14c40cd84cf1aba123c2cd8dd88dab00142b286350bba41344a38c170d7a25b436a8966982f17748268905928e116c4b346d58a56105c2e583a706a206fc835813d0e1a1b5437383c9086e024407a8168845f00141178905049e305c4568d77861e3ba483b4c178aca18d4193824f061e305c82686bd0bba24bc17188ad0336133c6cd90831a4d305e0f9890f0a621af449784cf06a241ac38786c50d1e1c8c8bd85710782374c8408dc2845f159431a8d77182e0c2c30c861b190e172c00288bb049e08ba6b2c2a302c508be11781951ac9305e6bb85650c6a001460b85db190e22ec89f896c9aef159431a80050bba0c9c60b4d659aca0cd44b686b5093a1bcc6bb4e1b89ce13d260bcc87209a251c60b8de18d7a25b26dbcd55192135de26190b48443396c38082210ada06ac7d74d558c0a1be437f872f1d76141417b4d478b96426267fc39906b9324622d8cfe98b7324462d8db6990f093c6284c1f87ba0e3c1ea4a93861e07cc5494c178b960d448b0906920d52ee60a680e302d52c7e04c8097014d2a4e20b814308b60e9c87f8e0487770eec2b74693a0821a4c24e47039dd20bca368c6b106691a4e1cd835c8ca745ec24fc09108471014819421f899e) (q (ReplayFast.packedGroup 6 0x179c2fd4781882e39da3a5cc5d19f9184602c802287730ee43a586108ef73e04381c74d0d731bcc3df449f8a763e0412181f11bb21d3a15dce2120ed001635c87810e06150c206800505760c442e88f810e8e388424f88910aba07cc177859b0ef5359e2fb84290919127e0fa83110a763e04121874f0d1a127a381c0050efe0aea35cc00505760c442e88bd30c221d1c71087030d7241dc47446b9800a1e0438189970ba20aec1888bd30c221d1c710874f1dce359c2ae8efd125235b44f885df03e6174418886110e8e38843a686f30e9e1a34177859b22d207cc29c831108161ae26b6cec90986131c4824d678ba20c4430887530c8a2f62381c0050ba20aec1888bd30e0533d626d9036988b11ec7ea46b98a7e162424ec6b909392c6e26389a28beb1b8c2e885ff08f23b241a8872f0bea10ca3bdc7530c8a1d343798335188a17e236ac3110da90aee3c080050ba22c6c15d89670ef60c747c087530c8a150c5ec85b31ff205642114bd99f32224224fc49f04291dee2e885ff1252179c5ec88e905c60c6c131877b18a71d347c04bd98ba20c747c0874d0ea61bcc322892912ce150c2068c53189e3f2c2ae833085772c6c5ec8781082e001422e85d11f021d34371854320e60d2c15d843297b32c6c002845d0ba22f6418e861119ea3fe42e8845d0c221d4c322874d0de6359a111c2431d2a3fb41114d67866a090c3df888a9abb05ec19b4d1f8cca1b6a67ac7470dea04f45744bd98f0200142a18bd9063a174422e86110e8e1bd41718d99163a18246d182f919ea157429383a51c0d33d617183311b452f66002845d06420c746df80050ba211743c0831d0c221d1c37a8321168209cc20b85431cb2182409e82ff08ae0cc41d28e9a96371e040028bd3163633d45ec89470ba2232c18d86110ea6191419a82410486347c43c4bd999ea2c6c002878117a6174429c860d0ea619145ec896711d20c6c6ae4d5f825a3ab26aec3350482090c4488d1f8aba16cc0fc832b1ff208e40ac90c117be082469b4cf59636001467a8947064216cc43c831d048617447818f8099eb00142e88bd30a7218343a9864516362f644b383210b662244644c31d1f312f6600285d117a6322258dcbd9000a2f4c2e885ff063a18443a687470ea61a8437a8645066e2c6c4cb890f1196179c2e182630a060adc0b68a92963700142e886110e8e1bd41718b1b0e1224a258dc0050ba218443a685ff19ea23a458d85c299eb00143e1c5d10f861842662d13d0935322e121887897b300145e985d117b2259c4a38c898a721f0c3064c538a36144c627d0b5066a311626182410b112f6600285d117a62f6430887530c8a0c84139915d1cb205240a58337066a05ec6cc8e971e3e026c8238bd7041234c2621ce5f1ef52f6618e800497a7118422e8996977f3ad483b4b958abe12e22cfc5050b3e0bba4acc38b12b12ba622e8fd0952711748c14959816e197247ac2731eb122360f890928bdf17bc7f447c38e8e1bd438447818c160012279ceb51f010ee618884f3077213e488744f3862217442f3826b1cce0ee4353910f0de613cc21085fa8eff0c442e8845d0e07184438187468e970c441dc47039c421bd418887028e531534726470b8ae21d1a1dcc7530c8a1d1c710874d0d42179c1358fa307720cda381c45d1c551b562f3874a8d2f090c432466f848622322e1c5e70b850f1e1d383c68b87098c6a3422382de11442838222895b153426485e30959159e15b82b904da00e474f81b683ef07dc7c042f3804e00ac21b429f8db61b041aa427d8bc617e20fbc7530c8a0c7483c41bf8f7e256207bc4050b85020613d81f6803b050c6488ec11ff500661a885d508f20e9c22d852f1dce1b4c2848ec90ace0f12002c01d01021524002801901ee0b640df863304fa41da040c005003203dc04081bf053e35da0edc5df1ec1020614f8005003203dc337863518a224e40f981db003a10342e582f3141202042e1869713f90bce31a82f30afe0a7c002801901ee076c00e8543081a177c24e819513fa07cc70286a90d1a0844048903285e727f4002801901ee007431a840d03e6150c337855d0b12130c0ed814305e61a9c37986cb821e27aa34bc6a91c09170e29b8ee70d1a170c10a834b01220f72337c29f000a006407b81db13fa050c45181f50e050a7e0ed801d0c6a001400c80f713fa07cc14f8143082e0bcc355864308a50a7e4fe840d0286150c1208243114615742c481f3053e0bca2e1c53709190a7e35386f30986172c2e1829f1411170e35386f30d523b9c2e58537091a10a42fe44919dfa3e2485a43b982da0ada117d08506b50076002801901ee0074365822f1aee06fa117c633061e314449b8271134e177430383270d7a189c503850d06a208bc3948258845f281c6b3902f2102170c6b885f10da90076002801901ee08bc0df86cb0c661dfc4d38607230e124450385db0a8a27ec4d38491140e172c20b845b0e16130c1dc85e3003a28321dcc30d04ca17e4337873921ae1a5c1dc81951dfd1c2e18682650c0a40dc24e8a0d032a11ec2f18f9d1dfd124629e830d0b96066c1a88eff0e1612423bfc30d04ca181449b82e30bce1dec3538efc8ef7172c34c86f31a8e0a342fd842d163508be002801901ee08bc3658633064e269c8c386bd061e281c1a887298e52) (ReplayFast.packedGroup 6 0x17844f090990c5944c61878e12a1331ae43ad4f998eba1d6c77386f31f3141c62f09158a0d324bc177896c92df159431a495b9386131c4e443c98832050c22c4205840a0f224a7c94f12de256c7fa4f998bc23e624adc75b0de61efc4ad50678e12421c7874e019c023fd282cc0cd04bd40ae042814c9fef0e7c8984fc38b9a17e27c3c59321693de62a085431289376e2e5852d08ba3e1c0874a53818640ac5294dcb873200cc01e80c31d9d192e0c2864a96533d742638f788ef7173434c86f31c6646648cf47418b86235a07fc12501ae03fa2ffc5431f85170e2488ff70b8617fc19288ba8bff170c7fb82b105c612442ff84c304c60c2c2e585e7064a1dec71986950d3a1d046b6800516522c948c886508ef706540cd8e6d12d917fe24883251bb625b40028f408b8700147fb82b105c6372c3bd8b250bfe0c2c2e588df0b86314a80ec45d1b751dee2e5877a9f073e0c39c4dcb800a3fdc15882e311f64074131830b0b962ca45928dcb1bb21a54146842d1b75407620b89fc9fef001415882e31b3a0c647fb88fb05620b8c002831d1b393fde15882e31fee4074474845b000a36ea80ec2b105c6001418c8d9c9fef172c2f3901d000a3fdc714899d08f2265c30184170b1f0c642c7501d9fee232a7fdc3ad23293fde0028e7c8e37101c2ad871a9d6307e47584fe7a2c63b847bd4fe1832a130c736449d8a7e419c26d849c9e27150c78946d581aa193a248c4911b1a0bbc7f38884892312442e384f389e63bf2248cd8d0daa40742484fcf874e142236ac6d51b1a0bbc24885c913a6271c19386331c5119de0e786769f5f120484c4e998c123a6273bc53f1ced3c3e2ea8fce8bd317a482c4f078ba23fea764c5431e0d3afe2ea8ec884f709ec8af4d898a6e3f82249c039092531462e49070881f074c20744919b1a362475f86d518a212442ae85411e1d3afe31986d49b130bbc4e94d55a0d23d72632c1230c9d1b561778d8d190e2742258c5430b0a12c42c546a787ee0f6234fc9d908b62632302c4c9098e23b22cfc32723450ee62a28d7085e310a463242ef85de0c3c17885cb1b1a0ee44fe42ef9b1a001436a82ed0562150430f85dd05c63fda0fac6a503ea0bba178c4170b96179c13586050b3e1a7c35982b7066e05b46aa82f10d4e1cbc28184588dab1b546c485cb1f5e36344fe46d58daa36346c48c87142136266c48d8d000a0ac475f8f41064e321c4f791a111c9362620b8d8d000a172c2f3826b05623afc185859f0d3e1acc39c82b7066e1efc6b6817b088205b423b8d89080a263a75fc6230bba0b8c1878d9c9b1b363475f51af9dc218326c6cd8d0eb146b62a086330c4946ae186828aa3530cfc1af4fdd8d4a3a2c7ee51a7821a26ca8d2c55b07e939de2ac8e76876b156c1da4fdd9fba116284ed09d119d468e2ee8622a3431724135819b20ee0c4c8aa86a6a33f173485a50a38b92428a8cec6f30b450ace2a1840d07420e6415990ae998b1564662519b821a27628a2c5c90a6a123a709cf2f1c2645128cbcebb0ec21aac3218419221618a211dc55d04753e46292823a81ff3e4407f4677830a19dc0ce51938a8218cc7825191884236ea8c7c0bd0c9146360719192a317156425e43b1812e0ec41ec517f8a8e3a248bf8022a3071324255517f86b20f4a349c53f0bbe1a4a7d4c5e708863ea27ccc5cb1f31433e00890cea0cf1564833517d8b960d4484d51579de61bac7f651558d320a2a87fc5591eed433e02d8104a17707a47234cc58a7e136c6625005a00a1d3284ed06f1c89331666284bc9f0f3e1c39c50678a7e419a820c1f3062e410475a82eea137133c84e906a9e93172c7a441cb83c2072a393c7271c3f387c75b4ad78b96105456b5099890613945c54b958be22e5284ac26503e6066c17a90cf051d42162ac85f11eed401e2ab81f5200d420639786f908a141fe71087048c4317741938620a0df1d643529076a0cf136c2c3444b8b96112c2fd449b8a7e126a82fcdff1c42426a82ec2d30356131c39a50598aa612ba7bbc5e50886105437586f308763ddc0875041862e407a819c16502d601fc0a6502f834245f48bf4ffb88c23ce27fbc32d1b4d3fb63ad87149fd303147af46878c561a1a7cac5e11f291a4e6b886929d2300c401782ac99133a446444fe7848631427f1c5571ee93a1e74387088d0739143aa86829fb7050c7ed84529fbf07a47cb4c6998d237e42178dee9fab156c7e1c4070b11141630085049f5f0c441dc46d58b961b52737c5311cdd167e30286a50b3d3e8e2ab86289f3b37fc7224f99899e41ac21485f69f2b0c6439e46898632453412186889ec3093c8314f5b82863e2a2cbc5e10c02165a2d1c6a71eb5141628285a30e5e3aec7adc75b2135165e132830d1eb2351c282c5050b2d3d663ad8ff49e030c842d94e998aba3a6277fc53b1dd30c747ba4ec183ba095a74fc2591b1d3a6e2a48e949d2f1bcc0874e95864a18922cfc59f0e5939de26d85888dab105c22e86d49ceb150c20390329ccf30b465181711a1939361cb83649c57005c034809a982305c46084dd99bb235b2711c3250b6538361278d769bb31cdc6e5c5e720fd36e6138810305be0aa256bc5e515ae043a6dbc249231936ce1cc83649b1b1a9477e4d89882e36da6b8c0330062128a60bc319182d1a4e8cd86929adb))) (q (q (ReplayFast.packedGroup 6 0x37c14985c5086614cc1ad881c8867101c20b8e3d0a4a146c2a180df053217742d485a7000a42bc2c581eb13d6110c2f2810f0e6e1ba421d836707ea089c529435b8e9e3b9c660848c85e7150c1e942a18c623afa06fc2930542171414c86e509720d6c111828301be3cd44da40df88be134c26884171e0e1ab43a686e305e6205c06f435b89a6131c26882831346211c42289cd01bf0d4420b845b0a663c1c33b874f0e9a3b9c36986e30bea35141ad84370866037c05b81251e4912e614984c7053227dc25c82a104461b9414c82930d5a276a25cc299137d0a8625c8293099e0a642638a0d0abe27a44e886e513f6117415044b98dca310c26182990bbe17142d285430ab23bac20684b9215e16240ee8a51000a0f740648257063a3e0481b874d0ea624643798645189d310e14984c7053227342678a0d0986001438d4ae98bca3da2381c97505de24e2372c5a50bba0a4c14c84cf1422130c2638a0f0ab2274c00290af13521c0c4f584430bca1b924fac0c304563b02381c45b13f9088e14c82930bba088c4c189a9128e14cc188910f0e06263a111c2990bba26a414c822317a6260a111c2990b8a260c5748997082e3e043a787471cb61bd47e689f50892088c43c4ae98532265c09e829913060a4c62189f585322ba44c1469f8bc21a7a356c4430d59207622e8f7a8d5b0d447838f7310391a7e89d90a28c633b847834451842e02d4109444b8dea3df21fec5e122d10a6635683fd08960a647fa87591d163f4409e88f50a3617748c8869f0e123f347fc841708a213fc1d285070eb61bcc3ae8e5b0526102c8cc887720ba3ae44d0809d098e18c2356c69f08960ff48c886ad053217742e28ff5082e1d6c3ac86e31d161c2422889451ef20e9420683d306963eec4ae469fa3221ab414985dd0b8a359c7fa829908960ff48c885dd0eb23a2c7e8813d0c6a0c847e685b31e463a7a225d1910d5a0a4c2ee85c50d3e359c4fa8ff50eb6112c379844913f245844934d6792e2133c83849f58d3e464414985dd1eb23d84505469fa3220a4c2ee8ff50eb61bcc34f8f5d13e91a7e2ee91911fea1d6c14c85a521fe2762225c5dd05264644447916513f10ff68c88299052617747cc869f13f2464414982991f32177434f884b109e1ab44b8915f0bc2171422d89a5064216cc44f85571fb214dc0f8875d0eb618d479182591dce396c3798eb90896359c04f840509a2134c1fe8d868d3f1784316919105320a4c2ee85c50b4a1d743ad8ee7234e3ddc1db845b13ea43fc34f4f778b8a0a4c14c91910eb61d7477391a71eee17742d29199134243fc4c651a78de6178426391a69eef3fd42ee91910d5a0a4c14c8f990bc217142d2875b2362131c7bb51b18eb61bcc3ae8ee7234f14dc6b3515f8532457c22d919105321774493915713b1457e14982991f3246442ee915f0c3a455c4f3515f853246442ee915f121a455c4c6515fa2be466620685430bbe16a42d38d6908460eb483981f9163e29448d2516b827a3f328afd1910d5a177448191910d5a177414c915712b93e667cc8e449f8b14cc2f084c71d1a1d743ad8ee70de6359c7e34f599d1a3d643ad46ad8bc20a4c1878fc5061e36342ee86ad1c26249a7acc6f31eba0a4a356c5e122d60a647ac915f0bba178418786ad13b145ae1878f590de6154c2f085dd0b8a384c8cc916b13e946662ab888ea2bf110c8af516986223f1214cd19105313f167e28f1085330a642ee89530bba0c3c70989bc9d0b153c742505d8bc217142d29168853317748c885e1052617142d28ff50eba1d6c72d87130d421bcc8cc89170532220c8b289cf20ba272c8b4c641035645a4775505d8bba0a4c14c888322ca273c2f084c70aae11e429b82e503e20e9475c809d0ab6102c3184299852617742d685a50b661124195829920ba272a8ccc5dd0bc20a4c2e285a522c242d44e78f5d0986272c77581ab234e0ae28c8cff50eb218fc4924f77929e25c42ac8f7712b942661888f109d7b3af424642058a0e0812834c45d1c0e190c2c84f858bd63e8a112c62f0c5a14041124f0f898213aa75ec34b1d91397e2f58dfc886f105c1a8845b086d38f62d485a71ad108be1a8822f1e1d353e0d580829a2f17ac4984c4388ba310a492c5c51f010a4e2ef82930b8a4264492887f191332247c049258526177c4e385df21320a4c492894d062214ec88787471bfe1d244d649258bc224942ef9099052617142249191138124962ef82931226177c14990990b8a271c306cf850e290a4e30687471bfe3fd4149460d8b8a3e0484c4449865616cc14c844889ef0e540f384ee854317142d28d171eee13dc3a6860c8527177c14990692132177c4f8845d000a0c8475e42938bbe38f4002909905260cbc18e82a08cef32442d5ce5f1e0d0a8619089f108ba3752149c5df124a38f400284a52132086c0e1832b12da0c4415082830b5616a42d385a505320a4c69986771aa10a861418d9d1a9e0a8433b8d2e889316b42d284489c7b177c84c80051c7a25b4190831d1b8138f600290990622370414c8da6924b42648cc85df2132249422e89f0924b177c71e85c50bbe280c2f190991e7624943a651a3807600e42f451a18a863a628ccc5df0b8a178449885e113da46462a98efea2bf171449251598182029a84cc5df0bba28242ef85dd138a) (ReplayFast.packedGroup 6 0x120424381a315b2083c1908b46811f31ec047849f1406313c24084831b5617d4121889d112d17d628a84810a1a120c2438b09143607b475b85f509d60e541cd83a1004a02cc56e8ac306f20e7c57d8af9160200e40e7858b15fa0cf40938649000a0efc7a3489d8a6e228c44e831d15e135566aa916298f716c42df832b18f63fe424f8c4f0a3e12047e58c131e12394c3ce885b107220a43f1819b1e192bc61ad910e811f023c7fc85b302ae054c24f8a030a3a12042868483157a286452c81ed09d60e6c1d0839f15620f5c8638ab5143b0efc4c1461194322a9c1048aa2811f127c28f85bf011e0c1c0a4814b0b6e18446d58a19155a082c55346118292052c2db849f189e16fc2d48b0515e23aac50e8e308b6f121c24280610c21023e24f8c4f0a3e16fc19085b702a60c241608af100c2016404745b7893e0c8450190d11579023e2d885bd0b7e16dc2d4815d011e0304578cdab21663aaa50ec481090600c4609805f2235127e5788f251ef238f450185bf090216a47bd82ab143a02440ac849e99e3178c678449f86160ca47fc8f97093e282477d88a2893f38542e9874f093e3b9c6c488969f2f23bc47d88690b9e127a50ecf791e4a28727bdce3d14ef058450e4a3594ee28d40b88a909e4b280c6278b230afe2c9a727c1dd0e2d2bc67bc8483090e2bc479281dd038e393c7bd81531ff13dee2df85a9065205741554e4f989e2bc479284870e56393c7bc8a030a3e16fc2d482a721220a9418e8b470afe2d2a152c481054a23ea792caf1019a280c79282571ef216fc57885b105a6280c7928f7b0b662c3c18e8f83861e25d27bdc0cd0b7e16a40ae82ab209e0ca2792c1eb16452bc62368c4f0a1a3c1250ecaf1158a082450e42a592ea0a947924f799406120424385f516453c8655e8eab8a2a14342c384750b112dce286851516e5280e5018f2109023aac5934f2194063dec5934b5b8986143428a8f7b0b0d280e2618c4f0a2a14342418b5b0b0e3de45014b738b0e12047554b5b9efa280c62784c30a1a14542c28d6715b6122c5b38aef872e4312501cc4f0986143428a8f7d0b0a12042418a0307222dcc2548aef057e2d6a1c8c5b10b7e16dc24185a907223c827bec4811d563dee2418f79800a3dde26389cc9ee73c0c7884f6998260c1a395c5b10b7e120c24382d50e56403a7acd0cd15453c961898ac89dd708245164eb3a35e1232740c50d0b52187a627cc4f09023acc00289c7189e3acc0028e81090614ac2e4824f139a15342f190969d7b297c2178af89d7314342d4815f0c4d3a7e74f8c4e9d6f078438b44e98902120c036806b09d13ad600289d29d673a047d74eab800a271a74fcb8b1d03133c72ec48109064612720c5b10b7e08b411582d29c7b43ec5544d678902121c8924d45957a43cc5534c4f9a8a33dc2408a070906313c5064d458902120c2724cf7800a2742675c51d09021434242839707b20d8a001c003225d330607490f8989f131c5c54c4380e204525d5c39f0ced08f62ae823c960b03346d54ad799d633dc1048baa94a714ec8874a0fa00a18524f2c3110c25268e14b82e092bf30ec65a81711a3124962ad8043007a0eb4755488b8bc6397242cc19b1a5d211e02d805f089d0f7e2ad851107be1612422c1f11d7108c61188088902f0ea422c473581c23eda1e7c3ad079e2c12398c0c901a24122323c7310c8e4532392c3ad080a0fd2388c5eb232d140622f8f3885ef10648cb8fdd05ee1d6428086288dd33a3438887348dcb1a642d146cb882a17ac28246ad8a6245c233bc483090213aa1e3c53908be0f1a318c52d0c1d17d60f381a28bbf09fc0fd83088bbb025c15682a903ca3e5a2e2cc9f02e230aa27bcc1b02e2323a25ccdff0dea10648858eb68893186c7cd856c887b01fc0114433812e00c401782aa8587025c0328031005e018c8ba42999c82130427b84ba8527309c64d81711a0d088e48f82ef12b9061e39c863f2131037e18b87251d6a3c4204bc299012e17744e9818712aa0c5c2e280df086626fc14982990bba025c4e98eb31e21061e2e2829901be025c2ee89d3044627440c3898305260c8416188850a663e0418e849f0e9e02447738ebc886707cc0f88955110a0c84161c5b3123209467c190b484470a642ee809713a617140fb41878532025c4da85dd13a6061c3a386f51e6626fa0c3c2990bba025c49289d2812f1774219829905860a6421985dd13fa037c2e280970bce17dc39b86e91f5227aa04bc299086617744fe84171e320a4c1118a110a56216406f84790b8a24e44f585e5021e2b5c8be909b0e7e1cdc4d4834b069e3b9c38987010dd20eb42029073091e10f47b483dd0a16061c0848367012e02640cc83f5163e37ec507854d1d0215b412884928867249411180df0e9a1bcc08784b90bbe179c2cc843301be1d34379810f0e8e1bd431885f50aa213fc33b845705322794490888b028611244af46778532276a318c0df215117d614c845d13b5177e06f85c50b4f2bfc3a644b9853227a2219c29306b71d343798f5c844710cc1ad80df05320a4c5e98f7b0e9e1d3477386f31d7e088c7ae89a28867177414c829301be0d6c4d48ebf1dce1cfc365435b81be0a6414985dd0b8a0d6c4fe853308661234773873f021e276a219ce3d0a4a150c1a5919486b7101c71e85250a86)) (q (ReplayFast.packedGroup 6 0x288c0728ab11ace0ffc56540e589d229145a78abb02de2a140728a9881af13a452280d702b22a640af816f1561035e2438481224a2b2c27481e906f20b6c33180f50a2a147c2df85a9165e0ab414388ad00fe2a6406b80fb024604745588a85160a0abc11f48ad8a3a14341e985f289d307a48068b4e893f120424381a287ff127c51182db09d2195c0a98a9916c60ffc89944e996be02c405b8a4509d2288a16dc2db06f3077c15f8b4e85b72b8c56d8a85023a22b4013803906f2192416d8a75144602d40598af91fbe2ac253ac02d15c62b6c542811d115a009c01c83790c9203d42de85bf169e2aec57c80b9015e2ac4522803d00fa054486f437986f22b145018a7516c92b16240848315892b6e16d90a6958b446c77a42db85b628761608b4e915b07440e98af9115a2d9216dcae30072009c2d885bf150a0b6c08e8abb15f2074450e8ac5148a05c45584a1d958a2ac405c864907d22d7c1f88a1c958b119c2358b6116be0e248c74abb83d22aec8068a44957705c45588aa188da2d9a53bc039006e2b8c1628a8494eb0e041f18b5c943b0df45ae493396c211cc5b348ad8902120c8758b6690d308b480c479f880a0a8a274c51d0a1a0f4c15142ed815a02e451e425194ea05b40b78a32812b15b473d8630811f1e7c047848104a224bc550893910d2130c176830b1e221d3c7739163032a02542df85a909d236244568a77055513a62bf84e890d3023c24182511266120449784c7012a2c8a128c2510f3f025459347418906121c0ee81c884a30014128824115420bb4185848113a63dcc4e34251811e21a450e879f065a0bb412883210e81287655084c3143a2aec31a4a7594f205cc51b42519542025424084870506094450481a714e909461288aa1143a025431a8b2315772d6c5b94a1d8a2a14342c38e9e84a3130c2e98250912f00bc2438485010a038c011479f8a2a147c11c879f16b121a650e82ed15760c842408897012a121c0d38a7510d12aee50e8aa11146120444b85cf09e621ca550c095162a0bb40478f6689d313a48c4479f8906121c0f081c885db0bb404a8b0e85db025424082ed1542004402d8cbd0f3e041487b4aa185da0c643ce830f158622ea176c5a9012a16fc1538481090e0bb4219c05d03450bb62df851f143a0bb4183808f090616a404a82a71c5a145418788731ace3b6a176c08f090616a404a85bf054e38b415484330a2a147c28680e31cfe021455d8aa105da189c196823f11452a8604a85bf086616a415480e31cfe023c24182a71c5a2a8255dc0950b7e10cc2d482a901c639fc0478483054e38b41888aa1810a023c28a851f182621cc196823e94eb066c5624a1d84360254047833116291c0e38189d293471204242819706c516de2db8ab2812b0254047903f2189227644e838d07162dd244ecabb170116de55284a915790d6e1db836285c30e1c1c68b6083bf120c24390c281ff2d742458acc812b02547be80ff012a2b6c53a808f0a2a14342c384f50266227424084831eee271a07fcadb14ea023c28a850d0276077c09d85150a1a03fa0efc4f50b0d025656d8a75011e14542868b8b012a04ec07fc4f508de162204ac08f01fe405c04a40ff95b629d40f48b0901fe2d1c1998f2081ff29d40ef8aed007207a458481e515b207345b28b81070a00ac24082e114e610bc4e3819b049a082407f8a2d02b22a82170c1e91612079456c81611dd5025657a8a75011e0d6c09989a305c22d1c01784870902068c04a8075063a217204ac1010b6e025450e435b94ea121c24081a315ea2e045c58b6514e610bc59b89d306160d6a57aca75171618cc56dc4870902392457a850d0b52189c31a8ada966f2d1c2df85a9055a4044539842f11ad2bd656d8635011e0c9c1714af19eb22af256dca7509022e2c5b38adb091639745034add9d7a2c02564ca07033623e2561c51f0b7e3da253ac483011e07b4240901709d5286e6c4907f20ed023e0478c4f0c66286a510c3a10be9286e740808e940707b45d545f583d619da24fc20f165d0ffe51183c116bd0a9655382071559023e1528eb5011e280c5c5408f854a023c24f8c4f0902120c24381ed21a213ac5d583a107fe449487585bf0b5238bc23b43ff83da2eac28a850d1d6a162a152c49f1406313c152848109060ffc0f68bab159e0c7453a85150a1a0d6c2c543ff8a2a14342fa81e907fd17d656785f4854b0a9450d830b14060d6c5c54a1b940617d2152c49f03da023c2408483054a0c2c2758bab07420d6c0af847686b71204241800506b50a9624f8a03189e07b428a85bf0902143424184870b5243445d582ad032a44942c58005138e35544e6408f893e1204243808f054a0b740d1849f011e0a9416e8a030a3a1204286848314362b3c50e84eb17560e6c1eb8ac312ea26a41878a21165e0efc59b4ac38902120c18e8ac91442082457a8a75a1d62d2a50eca2d15b2083c5a34a1b893e023c1528a030b7e16a41568a1b08ca120c2d48a1d1f7a2e2a50ec48109060e6488d8b8a9437286c67590c494370c2c24084831436001475a835b938e27341ad8f109437023c152849f05ba280c50d8bab1715286e28e850d07ae2df45178b67143a22768648a74854b127c5018e5321a20ca415285f5863a2d1a047c49f1406023c03684810906409488d8a2d00d6) (ReplayFast.packedGroup 6 0x2dd421c8b7501a22de41e1842912ed0bb60ef80ab016e0e441f88a4883bf077c5128133143211ac1f88a27016228520efca17026628640ef843905d9077e068833d03be289c0998a190092034451586f105db119c51441df826611ac50c4133826602cc0568a1507d24372099c0bb02660bb41ad80a910d22d4a099c463005a0fa424382ed090244940568a39072204cc523839f149e0134525836d1476077c51f436d81a20cf424591150d9219e433e910306ae0a0c2178e55146104ce0568a47081202b451980d1067a0bb41cf8a4f091601340548481090615f4525843906da277440686c9095219f451d83570e820774217872b00ea04cc518457d815a034424582ed01521204241857d147612a44168ecf147d15f602087411d9e1caa17bc5ed04d60bda1cfc39f112d0bb605c82ed01760fa457e40038cae198c00180928ad30df4751416587023a8a068c0d12242059224fc481090e43648928ac085b7030c16d44938aca097a237c439225a2a221fec4810906133c264882c82cb03442408485058e0344577816486ef049c08f8a8a852f10e4405416581a2059445641c7807600e457241998e2e2dba0b2c29702ca03442378493007a4314038806d006615a424f84810a1a121c24283630762008c0cc83fd038e023c746875b0de60ddc3df8f5d13c10dde2a985e30b960ddc7e284810a763dd41858317158625821bbc5e3126200120e3c4810906071c4f6837714010ff64d182ea86ef105c22e8719011d071e2868515090616a42be83770b123cf406b8dab201a0bac0478ac1200204044a781c707fa2d4c5aa884116d915f62e584cf20e200121bbc50d05d60b6431a4199890a03442408363076e0a5c28a850d090616a41bb87f70fea27040cc87f91392162479e8dab13964034175808f20020ff44a74199913a2e045bd8ad9024e02ec82a81990c990dde24280d109020d8c1db889d052e120c2be87f10fda0ddc4e187f917022dec09380bb20aa1bbc326844d1582077c25a43778c2212042d48f3d138a023c18e855306ed184624085a90a6214ec4e18f3d138915f62e485371651124e0bd847682cb0a5c0bd849302ca11da2b4c0732189124e45680d086b702ec87a42d78a3a14541fa41c7804e00a452e4165852e0344019850d007a11bc862806d00e2071c2be83b105ae3304053817b02ca14542df850d06b61ccc19285890c690d6e591817b02ca0c2c240848306b61fe428a850d022e023c720858912a2384c4dd435b822e3904249835b1639124e8748b75160229bc5b580bb03b215a40138e1086b710b453142d7807a0344019850d0afa0ec473f80d30b7e16a42438481218a01cc0d182ab19d611bc44e85bd01e6056458f90f705ae0d6c5c08b8514e612d488242d78a2a14342c4822d1629071e068803d218a01cc019851d09021434242836307b205842498ac31caa071c58a8e550b6216fc16b832c838f16c42df8483090e071c0e4823505a912d65c090fd16e10a5e511846d052d124e2df8481090e16a415390c500e6068a1adc48321da131c26788f0852f24cc0688481090a28dc1638aef157a291455181d7005200f40198ab5071628748908ab7052e2a9c6a280bd06b6412c53c80e11cfe01f4308440f850639521adc0bd0db61204242835b08050a5e5548a1d007a12142438033156a0a5c05b8a1900fa008c0708a7922422adc5228aa301ae2a940c280c3157a0e2c0f48e47071e2acc21c840e852f291455180d7154a06140618a1d22422adc1578abd156a0e2c0eb8029007a00cc2438485052e286403e802301c229e4090849305622aa409984f4852f2a9401c8a91157a2ad41c58aa303ae00a4240848500f20a5c3248657096a0d8a14bd121156e04845548a791caa0a5c1078aac943b2af455a838b14b2287450c80b714d229dc0928aa91b962ada53bca451546035c5528039157a075c0148481090a192432b8a7715220d6c8994a77818629d616d8aae94d328745228610943b296450e812514d1287655a8a1d017a2a9c872822d155d2876242848106c62af45228aa303ae00a455a838b143a193436d83b722422ae452c838b0902120c55b842d0ff2100a50ec48100762872534d121156d29165548481090e3922511cabf01a2288c8628a4521ae2c9a522d0c500e614742df84810a1a121c24285a906c60f640d18e2e94472bbc06845f58a2a1204286848309ca17d42c546a38a6e0c5c3514a1d94a22aca499c0d115de034404e88ad8a2a147423783f48dab047436a48978902120c2c08f1c83bf0b140ef471796fe10e4546457d890212141b144e98a66173c747446f8902294221ec46d16f90b862e785331d6504ae0958f6a81cb00fc07480e481a32a8455880d114d20b848968a8487ff26540a1894486f300f47e042e181a229a40b6817115322914157c03d112d03962438485005a10f206bc1dd04561c5a068cb1716ce034457c82af156202e409180e501ae120c2be846f16ca2d845b181d905c210b436a864f150a034c0968a1d02250abe06882ae85b708b47af40d181ae07a4068825f0b062d9a072c03914ee077c57140d781ae2be416d8ab1066603945978a230a3a14341e9815905462a640b78a4485b7035c157caf905b6198c0728a2302a22a645b190211265039624084870412392456540d781ae))))) (q (q (q (ReplayFast.packedGroup 6 0x2c33c87850ed20c7c2f08fe2801718441db85ab00120b0c14287690fde1a8c3d8400980ae002c004800d0d2519e62e987848c2316ac2db8f090f8d16de3fd85ab8b5616da2fec2850eca165c3b145ab8b560a1401680331d921d9c783874d0de61efc3b645b7850a1dcc2d5ce6b1f1915b62d587088a3f11743e143d786a211841eb44a3849e3b4489a448d806200cc2a384a2886b153c2b644278a9e3a0a1ebcfb31dc2383a1b6c0370da90a161b6828505cf171c7c087471bfe3fd2142c36d05ce00bc01682850f760c3c7fa87590ec21a943228f8b066e04f40bd8162850b0b9c142879705870c84080428585ce0b0c3ed87fd00c600bc019806505060bac1eb8c611b5e109c592828487af3c2431a428586da17842e58601006210c42178e090e721cb41428d2c85cf0b0c1eb82e722a60b0c1eb806500c60b9c14182eb033600c421a83191a4d10d60178031006634ac6248d2d08620c943d842e786da17842e482e702021e0c8ad8f090f210f6e09e816885cf17241b685e107b61e0c19187af1b1a1e84316875b0de617e47ae82e687b71524016803307b50f5e0ef82c30fa20f5c0cb878a87af077c1b687ef0b961804031802f00660194141859706320bac3da8325161a364c62b85b3085e109c6ec87a485cf130c81b87d485870f5c16181df06da018c030806500ce0b9c2f08ef910350b9e161835100ca018c21a82e900c20b9c12f802d006200cc6958bcb04123562173c2c3086a0d44032806305d200cc3198dae858710d40ef836d00c600b4018803300ca1fbc3d18d8d0f620b0c3c282e703362ebc69583c31a5910d621a81df0fde388c09887b122a61e1221ac1df06da04c471185b7086a1c2437c86e30df63b9c20b85cb06da1784300847906a214d48338f49091a10dc39784c3050a147a2dbc7870b2e1eca28fd0370f1910d63da85970f150f5e3fe83d70886204a1ebc3d70a3e1ff42e583b706da180402b800b0012003441184170e12116c3c086f90c8620d4371875f086a3914426869319ea1e5c41f828518890f5e3fe83d70586019403182e7005e00cc033844f18b5147e3fe85b7006200cc28f802f006217f41e18c4d085e35022fec02f006200cc69d8c4a8b6f00bc016803100662e4c5d8843117650b0e13982c28afb066c7f341c39ff209e40e185f10e89147e28f8d3d077e118c69f451f806200cc1e183c108c634e21edc3ad07b5121629c8f4a820304048ae436d88120db41bc832710b62004242845d10511216031802f0066019c2278c6886f31024032806310020bac017803318c236bc2188dba86db10241b683790f8204043ce830d00c601941758d9c8813001440043e79bda319c2188c6887af1ea417787ba87731ed40ef87ba873f1e940ef87a887231d3480f436d80c60194400836d0b66388c190885b000a0bac80e882886db20043d5836d0b850de63d5880105de1f021b6c7ab0586124413987c086b73cac2fe42a586a2383a0efc5db077104c61938101812e09c474840ff871e46a2054c09b02c5013609980d10b7a16fc24084870b52077c0268a7902b605440af8a8d14aa03cc540843106f228cc05780a914fa2a3c8928a7b1c5e122c87040a9809a02c40578a89073e29f2026c1df026602a4026815b01fe040455a80b1146e21a455741018266077c026815b01fe05545488251090e120489280d10696056c1cf8af10b7e055428f8161060e2ab428685a90c4e120c06b837907ce16dc080894f11d60c5450040ff83be0134099815b02c212042438aa7015e28dc1bc8101034e0a94551404d83be04cc068804d02a2056452c8ab9086203fc55380af017a28dc1f48ab481ff04cc5568a5901a20d2c2df8481090e16a4892836d15460ab41eb8a36809b077c09985bd0b7e03cc1bc84850b7a16fc079804d03be03fc0588471026103fe2df851f02be0c1c1bc8481090e28c407f9125147a11c487140ff81a20de4526843102be290c75c85bf0b5238bc1ad8a38809b077c068851f0b7e120424385a9009a44941b684090afa057c75c8e2f060e03fc5258a31148628e4217835b850e22c418b88d481ff16fc0ef804d06da10242be815f0b52121c24091251c5e03440588131073e03fc5c08a6f15a22cf45bf848b050e432a098c173153503fe2438481224a03441c8839f01fe29c452e8a6b14e610a409840ff81a20d2c240842f06b62dc45998acd01fe43821adc0d506b515f6099848584a22a42204c48709024494068834b0b5204cc2df815102b22adc52c8aa3146e2ab4156842f07af0a1c05888cf156a0e7c578436d83be04cc05485bd0b7e0de4079815114e90136099804d154e2adc52c80af017a035451b8ab507ce2acc1adc43906d901360ef85bd0b7e05440798379009a0f5c525843906b50f5e05880af15fa2c041c8843915f50d6e51e8a470722438a026c04d06b602bc51880d506da292a1bcc02d090e12141bc436d809a03442178e3686b703441a58b0114be2b74176c0d51c6d077e0ef82ed08c602dc0998ab508e62df2176c1df02660bb41ad83d708120db42358a78881311ac55b43d781a20d2c28e850d07b50db605a80ab0266012402680d10902120c2358a37154e2acc1cf80d7067a10e42db83711312277436383510dda11321adc2ed03be02dc068834b0a3a14341eb8a8916d2) (q (ReplayFast.packedGroup 6 0x1f0c2db8c06847308e46bc451d99c205b4656407f80fe026a1e9c50d0a3a0f4a079c5bf0b7a03ca434c399068101be039806e80db01b4034844e80df01bc227485b8f8631c211cc239185906460ee8190853b133c2648998801f0a74007814c90b30ecc1fa48558aca181426788ea8ffb13242678a008e831d0405c87fc8e831ff405e80b51751083600d820c81e703cc3a0484d9b2a0ccc6ad4841806e2102409c0b910251fde40980bd0fed022e0458022908300ec01c8c80907f33e460c8171191920e667c816d191920d66178d0f02e2329240bc0bb102d20a6007809a8ffb1ff405980bb17791ff65d180b719e502ae3fe8c0101562e8a411ccbf181205cc63e481b986a05c46574817815a30d2409cad314c23052400c1e303d20aaa065c39701951ff605980ad171d12de0c0818300e9025629685c70129032e06584b68a43143c29083d88b733c442e785b88ff736741998d068fef02bc60247f580860e3c03a47f182e231ba3f7c0af016a2e3214bc037052d12de00784b68fdb05b464a4165807605920e2c23503891f8e2a18ffa8d5f1abc0ec81d11a991abe6a181d31ac101de03b86ae8fb70a1c69446e3a0760aea1adc5c706360d6c88746c18d821b8c5f383bd17c51b8e1df83c11bdd1b066f48be5078637d217bccb5086232aa098c131176a1b8a161c14305ed033e09b80cf058500061de8383016e0fec36d86d90d82195c000911e8fab005c05347d18de63f0a3e3c0971f1d07265fb8cb702e231aa0c8c19103911f0e0838c0702da05c45fe47c19a6a2f741048d748f77126484147b9875a157c1fa41e18082078403a47b5831e069a2eac5d50bb223ba3bec77d0201019e46b806712a91ece0158029004a2ec215ac5ed05691ec611983e10a4d19a604b8273064619a23d7c5e11f851c2e38589e48f57076440547a98c663f5a3d2c5c915fd188e31186250b5a400a1ddc54f03e6093c187862b0d0e402c38f83ba8d97176413286ca8f47136c24d47a18aa6153c7df479d8be239823cbc025016a3a8a3c8c52f0e020eec28444fb89fe13ec84046afa2720efc357478d84e20a9a3c5c1e3054d1a1e0f9854f049e1a1c8bd478782060aaa3c2ce6107e90ebe3018fce86930ebc1a44783804a00ac5e54569864215a23c0cf9120451df634d8ee71c1d1de61478f0b042d1dce0908125188100260048cc08ee30024609476d80122b0a1dac00907691da6004917e8ecf0024761476580123b3a3b1c0091d4d1d560048f1e876700241d9474580123a223a0c0091cfd1cce0048e388e5f002471a40238012008a03ac00900e90a5e09082968c231cbc3088d85077e35fa308c3c30c211cbe5e08bbd077a2eea38cc3bf173d1b8e5ed82091a6515a60048ac30e3113e601d8568800702cc001420589f2081215bc5e7056d148e29186e28e5b182475846fd8b961bf221bc5d5086d08be29a822e8d470c4c35145558a6a155207dc11d01f500ce04b80328e570c7452941c38656070a09cc1cf0271107620e88168e43025c6dc4719812e247238bc09720c90a9e04b82a6855b025c15642a9812e0aa2371c5131ec91b5604b8e2e8d9309948d546a38bae4252349c5cd182d19e62989092868f17341a340198c060062330d0ef01a103ee06a80fa8ad302ec2b445fd996a05cc61d45b782de2fc22d5ce450eaa41aa2c0c3250d791286285851107e9125621880d5023a415a246c54505b1102619186bc87b7049c2fd43b997360f04653439f8e12421c75f43798e363c540f584070a860eb473a83d301920d2c0688e9904ad0d5e1f983ef0a4d0aae04b82aa858700247fb42bb867a0dec1ab4285867a10c4894425d826a1252046c009011a16042734239843a354a0fac5311119019e8a989c680cb0aec34a4063a06e3dda030c263020100ce1918e1c80630cac2ae81f9047100b62e8845d1e8a2a4a005c31d0a763c0c8874009858600b412e809700160a1401880330efa1f041888061076e090c1bc88390012128442a84c30aa219e485587210b2a07d2030c00b050a1df412e809700c6018403280670fc61234769824306f3002c16187c1005a0c447b942c385860972016c02d0016216a12ec00b06f1077e37985cd0cc104c66b98bc5041e3492080c5d71fa500b6005840903be0a14031803100ca167c175802d0ee221643b1402d850a3bb403280630b3e0bac794400b8d26002c08085b70059040600585ab0d2609747ca81010f21002e34981df04ba002c8b2813107723e54080878a826309748b2869303be002c6c690e7073e04c43c5410186460402017cd1d041e2eda016c5e10b560974017802d0f721e4413285fd1f460c2c3ac86a507b63b1a349c00b0b56213412e82490bc2002c2d5884d04ba155c8b28f951f4620d43cb875d012e1c0433cc031006635c4250852922cd18461e08d7c8bfb099480345ab84ba002c2d585e10bfa1e5c080830b0e7917f61428eed232516de19381008b573e5412ec25d0202002c1428779064e0976142876306320a1412e877300161de40ef8771006616ac3b486331b8a0d4473e87668b570a140058779064a0a142fe876884bb0a143b48565050a1d8c005877903be1dc4030802f006200cc032825d0336093c6908c470862348a005c00b00af14b42a7800d8b8e1784774400b8b6e184429c85ab050a) (ReplayFast.packedGroup 6 0x12040e3833d01ca11bc35d8a7d04323842004c0d106960f4c03b848109062a9c0798009157a2ad41de90d4801303cc286851515f2162403b800905090b5e1de8b74850b2a9c068828516ea29bc5b58a8b077a1252142c0d106960f4c240828505ae0b6c5a880e515050a166b2825081e72b6403b8af90aca2bd40688481090643ac52380f31566296455a8285077a0dc633e86d9080503ce03b800901e50bb65ba8b01077a0ccc4c0897b09d225f212ac0d10056113440586ed0d8e071c19e86f106e22bf410cc1d10dd1002628a8487043203a40048858843303441a583d302c60a8c16b40f389862a9c53c80d106960f4c04784810bc203cc09e877105ae18b404e902b0ebe034c3388179038e03945ba8a6f077a0862072c43901c9071e068834b07a6120c5b48129a0360ef44be40f382c603cc03e825080ef2be42058ab901a20d2c1e9807720a201c40948af7224e2a32094cab90cc20fc452681711ed62a3203bcab916fe049c068813315ea2be4015834b0a2a14345b7807705da04a439a82b1038e2e142c483a304aa359c7278ad50c962baa0e3c481090643ac5838b1d159e436c0e38b4085db2a340b68a9f055f0abc16b40e582da25dc4d689b308aa26aa03bc0d116de0cf45bc834b07a62dfc1c28a71085e0bb4330800901ca293403b8a2a8cc32ae454f8d6502de2932176cb7f01a210bc1c28a8d03320bb21e8c48109060f443fc866108c211744c84abf81a20d2c77a8abd17022dec5b8813308520ef419e83530cfa1b6455f4af98c6a2bd257bc16d02e22a7c1578a4c95eb11dc205895a95c7120c24084e501a22dfc5c28a71085e1fe24adc0d117122b8c4ad4af1807a010c16b4aef8cee010c01f848109062044419883d098e12d2576c0170be52b3e0f68ace95b70aa456d495b9f5e1fe624084830ff21204241895a95cb0ef45be4ae388522e0a56fc429052d2a9e55380d095bb2c8c0e98ade95b71e045a541c7840e2b5201dc03b01ae071a553c429086229ba523c133156a02f4553480d81a212043e687e906a220323c0c31d16710dde1bb8780807700ec01a8a4695b303441c1838516e929e687490f08f032adc0908a788ac7158c3c04ad38952203a33bc05f00ba19da531d08f14c528de51b91a4959b0fbc2ad83e915ee162a540ca8112a5287650e8acd180605cc63b4acd82de05b45f646bb86fa0dbc35d840089ef13dc67d4a638b1a410c2c54a6194c629846814acb8bc2422c2fd429f87060a7c201416583a60592104cd371af208245ef4ac58a263bda0e5c58b0b1a15640e5489d913a3412561c027004a2e5a560ca75071637da55fc3fb07122afa531c12714c52afe1c1838b1bd528c62f68edd1c4d1f6e00288d68f6b1f6c62c418f8f6a063c518487183ce0682177c88310d60bbc43848938992133c4494abb8712202a34bc24f0d2d2ac60cd8537042d2abe2f0826520be40e2556c5cd1ad928fe20c8a3e9553106437b4aa5800a26fa551c1f1075d0dd60028884838317c45ca808306ea07020d9c1b31bf92a8612181f104252a66206854307b12a4e2988245042b07c410a46a78a8218cc30f456fa0fa15bc04883a50d4d2a463198cf68ffb088c4d942ab84e20aaa1e8c7fd07a12a166c688aa9503363448b4a7b8c861d447f7460f8a76183a04ac4c9012929de31f872a84af07e412b45198162414a0c9c1fb04fe064a288c5110a3216121efc3df2349173e2e78f3a915307940d0473389c6138403a4397872e22a2073c73301cd18962a08624942f150c50b4a75871a0e246f94a7384e20aa2535c5130a361622534c36506c601cc8844a63824231da530c11f192d297e6fc8cb5087237c216ac5af0b760b5252ec127023e32c252ac0d518c9173e2e885cf0ba6233a524c5e1211617e2522c5c90bf1290e26388c4947f153c70f845893630eec4d84a3d820a1d52318c5d10c6128ee18789529473363417789d0946f144428c858a84eb156c20382751e2928d6494849112cd28ce0ec81d503a2346a518c5472179289e06883c3077a289a2fac5150a1a17d42c24a258bc209948ce8e08944704ec756408b987e0834074808a943b31b45fc81711971286629d8f50873b3434651816d19ad0e1e1d0839d0b1909de068838706f62dc213acaf707e907060e0802284ab094c12a807483ff09d413b81ff07691d0e3a190690eb213fc3174a17a07a162250ac5431fa9283e1e08be08b7314cc2dc43bb8a5e0eea142c37b0509002601e80088443154411044498bb61122500c5d3141d1d9e292876693db30ec68c816f19c927966088c8493bb253c262896a938312546c049a3974e082467449998696034411b8233079524ce7388e79086924765e783c1078636a2475d141066122b613a82a68f0b1ee43c2489d8246317a3c2c3ad207a1e141ee41f5832a07d23d8c7b101111fbe05a80b71b0d02ae3f780aa8b8b1714685489781fe44741fa4839815a02cc5c8481b90363452409c11d193509461288a348fdf02e43f747f790261fda32dc59f0cb604123f8c839112e05bc3f8489797f605b45f745fd8bfa33923fdc7fb1ac522366878f6f19b108c61f7823090b705bc61748239046216c5ff817118e5216e0b7816d17e907260e4885b02de05b45f5485b980205cc63a483998f230140b98cba8f8720e466345b790b6))) (q (q (ReplayFast.packedGroup 6 0x22f47a085a511863fd4222875b14863a5a222cff521fe1d6a20dc21f0bd60c34132905f0d62168c37986990d961f2403885cd1f86039430c8447088a141419a828d0172075c20d864e87a7087c2f58ff50eb61bcc1e984cd115d0f4e1e98e08899b025c24686a707a6250434f8942843f11bc4c6898f099a18cc4c5854f1c8a1d7438084e9117e123410f898689d311bc4c684cd0c66262c4c78e450eb61bcc34c85e10b9a3f0c7b084c3130e39b42c081950d9224f2266c4e9099a11bc4c6859f1c460c9445f8581120e18944c3913f131513a6237898d127a167c45f8f4122a6261a266c875099a22fc7ca898e899b11bc2cf898c88df263c237893d062211bc49e8e13130911be18e85e10b8e11bc29d8eff1d1e155c4c481c310e911be48385ed08dd12d62e9860c893f37fc38a446f92ee24c44c240eb823203ac23740838be2020a245c8c3077623ba243c96d116a17342a78aca889319e40ca84488907120c26384cf1131120e449889489031014289842320e60264528852285a716b4169447590f2232c8a6899c88e7025c533446f8e6a429c15444558a7e1ccc2c2443d863623020fbc5c703ed0ad60e982b487ff179c7f543fd8e12190c3af8e4487eb093c337403b8bb2098c20b803b1d0d0f4e49d844312790f467688e4487973e7438f40098012399213ac00904e907fe00481fe8117002404543b5801244aa1d1c0090f6108c6004823086ef00241e5435780120d5a1b8c0090e590d4e00491a085db00241da42d780123a62157c0091ad1012e004804a852b002414a429f80123b92044c00901110a760048526852f15c44aa42858a9e154c505427786221c2a128c0090ab6144c292825084ab144c28d858484a32b341fa42198bf21eac2fd41c78bc613342fc4199921636344a1418f922a28e44a84187a06e253a099c005136904a62f085f881e717842d34077870601da072c30d155d03462d6818e811f0fdc5604071861a2892026c30f0d0d00ee27e84fa80570dfc14b40098012119c01d802b011d00ee00480d10a2a14340268071007601c4026800901a214342d480f3025203942148aa7145205740a783c30c4e1db410c40e5809a0024068818701c904a62618009030201342df84810906121c75c815b02be0f445538eab224a1b5475690f711a2131c46740f380e203440798b81085204a451683c302660134240897b0a1a16a435382d912fe1a4c45e412980e203440798b810852002475c8133077a11ac5bd40f380e2013400480d10902120c2d484e50d4e04a40cc81c702ba053c3b680f30852086654e8b3d07fe0c4422e893e838f01c42d4848309021394353812903322a9c0994199801203440c3c3c3144e11d45174133809a16c42de8481090625f44bd89810bc6172467888bd0ad224ec0c385f8825301c402680090b52120c24084e50d4e03442df815b02a2057c553876d01e60ef4094847514062b6a094c43d001103ce49d898112f20c440a18a9680ef0efc05b91391dae100a038c00908da2e22026c00901a20d2c1e9847508e210344ad403b88e611c401d858515ca01da01dc48309021394004847308e20e842fa4009801200ec231802b8cee010c01f80d1090216a4079802b081a01c440684b50fe611841a886a7106d00ae07986770086010401f8aef093e0ff413b804d01a200ac5c08a8f15be2dc2079c6770086010401f8483170a2bac5b7819915a5023e068834b07a619dc0218277007e0134020802b101a066403883bd093e2dd45b48adf151101c6021803f0cee203425a804109061f5c072844314ad00ee578800980123a0423480091d021194068834b07a600240478483090216a435384e50a1a189c01d807117022dec21483bd12fe25ec2e4907080e303441a583d30ff201c421482d6807703441a583d3090612042728b79170a2b8c03883bf02c228aa004c03b08c6002203bcfaf00e3120c240829d1336131c4cf403b80e21454286800908ca161401d80d106960f4c1e88fae80e3002428a84810a1a120c51084e508ca162a01dc00908ca2e22004caf9081601dc57c808f01a20d2c28a850d07a600248288071072a162401d81c701e62adc55e8ab5085204ca079c0d101e610a409441c7a0a201c48934129951605c40b68b5514960b6c54e40f386ce03441a583d301e6039451383bd02aa2a6c893816d151103ce068834b07a6120c0948b7a8077143428a9051072a1624068834b07a62a9c1f880f300762af455a8133877a0392079d05100e23dac6218aed02c500ee068834b07a600ec07283bd14d90396240848321a900ee5478171149d0026068834b07a601dc57a8af90aca1454240850d001203942c48d6700762adc55e8ab51eb210a41de897a80772be4004850d0a2a2bd42b2807701ca16240688d67026600ec2148b7517022dac56883bd067a122c14f403b95ea2be42b280770012039428685150b1244b409980d106960e8c56c8377157e26bc157803b151605b454e40d7877a100a01dc03b01a200ac12880d7018642ec56e8ee308de2da2072cad901a2120424190eb148e039455b8ab3156a10a419e83bd06e20d4a072c4c301a203cc214912d01c903ce5808333167a2b3c58c40e586ee2b6404780e501a20d2c1e9848109060bb2072c08f150e291c12a8a4701a20d2c1e9808f0056) (ReplayFast.packedGroup 6 0x10c020803d0482158c1f6810f07f608743b543fb807a00fc5f98439186d0fb6124876e87ab204440489251ce61f321dfc2e906f63a341c7ca770eb10d56492882b06aa2062174c2e9071d0d5679b87e685d318cc232805b0086010402e83bf06aa462c26d82e9098615fc0218041002a00f401f805f124a46942b1835f074a0cc42d48d9f1b42368c2d18ca108520ef43e543bf908624942e3881f101e3cd43eb438f8086010401e805d00be0e3c1df87b90abe20ac40c87e720f612f42778f370f5a21742c084910f890efe3058043008200f402e805f0bc20efc42884a10abe0b6483d84c1097a13bc31687930f4e169435e83d50eb50efe021803d0f720efa1eac30b0ef50efe722875d0e02010c020855f097a130c1df81f50fbd0efe297824f08690e3e021803d107a128442485e11c8a1d6c379838f0c16210a1c7c38f05b23f0c3c7438f80260174319883d099e20b42a285db091a40ba1c0c62b0e3e109a1bdc00510090d5602180410ab241ea19ec167231a05aa165c259230e000a15dc1971161094639a8168839f181c3f182af080e294412841a59e66117c53d41a38e921d6431f910e809b153c298824f03e618ac187804d0e3e15ba0d0c5cd06320a320b2cd0f10b633620abc1f109d1044e719869918a503ee0748f9281970384089407f807e01fc61580cb01f6055c5f440fb808630cc01f8bf501aa30ec4238c3908720dfc88240cb808630cc03f8c2b02a62ffc01f8bf502ba2fa461d846b08ce30d461c837d0872441a03fc31d00fe302407d815b17d200fc5fa81650b3e30ec0a880431866016c02c805d00be20a41db84951862032c18787bd11ea095c56281f91e46000a0b2c07f181203ec0ad8be90616309c02d80590026017402f88a91052302c73e8287063a1e6a07dc0fb1722309c0b2829b041e302a0b2d0cf01f72e441858c27008630cc0208c0f00b6004c5f4820f1816059407d8cbd034a38a461e84a90eae12fc3c7831b108503ee00a805f06c22fa401f8bf5050603ec33386dd0082303c1078c0b023a01fc6048043186601741658489093230f40e984a907021e5c26c8003030b159482c4165807e2fd45c8820f1816010c619805900260174618837b067a0594141809701f6199c10586c30346000c244835504be0efc3d1849b1ca230d20b2c20f181632f4618803f17ea047406a8043186612241c786e301f901fe009805d02ca06840b2803f17ea047c0218c330082303c02d805d0052073c0c28c3107da433c5f4807f0cce032c27c8c34830b0fb40c28be902ca433a0c2c03f17ea010c619805b00b2017402f8829076e06120b2c043186600fc5fa805b00b2017402f83d517d2059441c8817019620a41db8c31030b125461d4165850600fc5fa83d517d203ec33386c3004e047c0218c330082303c00a8165187a0614605902d18620fec244838f05750fee0098432830b0a0c01f8bf507aa2fa407d86670cf6009c08f804318660104607805b00ba0b2c0e78185041e067427c8ea31722122461a837b1c4a30c21eacc270536302c1ea83ed841e2e421eac03f02f6055441141a18342302a0abc15710450e3e2188c3a80ff0a1c07d403980723d3a001cd7b000632348138d628007000c235807f1b1e119c6c5838f18aa361c1c48cc702b62f143f78079078219721c7cd8f0b7e01fc66380dd08d6361c2338d8b071238dc21c8d8307e205cc60c407f80fe053c62a407f9b1e11ac6c3838f1832176408e80d500fd0e3e2ec846b1b0e05445e2814f0fde315408e80d5071e360c1be8d8f07820fec68f80fc871f05441f684971b020e3c23583d5227917660a78c551b1e16fe21684671b15125e0a78c5508d6361c0a88bc50002363a03fc07f048b3ff424b407f82a22f12001ccf900fe358c0bd85bf0f86000c07181570467411c09840039b1e000c03f8bc502f616fc3e1883f0bea32341f48d870bce176401b82450782414a001c1cd0006363a0e2c2bf0389000e2df8c8d18aa01fc5e28d6302f620fc1f48d870bce17641e08003085a362c11980fb0506398a119c6670d9a0fea001c3c100061b641fd407f8b7e32340bd883f1af61f0c58580bf222243940aa83f10466363c62a8d8300fe0edc1bb89c08beb009c0128c5502aa2f122f3c37d07e2360a2dfc5bf1ac5176605d83e91b0d16fe8138d7a848b047c0918c8d225a31520f6c1ed0e5d08860f88245044116f62db82fb1a110a5e14b89be896b233425a89108b630c240a990908b5320dc3ff8827073e1f7a2d3c7e7100a20ac1cf883a8b47202440c90690fd115c601f88228ad3032484f4527885a113228dcced181a05c463f451587b60cda289c7bf0a1b404c7fa44138bc241dc7c48fc2842714ec3078413042513f65df872a89f70c4431844e98a62093c224c68d0e02112204ac54d01290f4e18c833483832e5402181c083eb07d42c0821f0bd60f4c738875b0de61d743808427099e1efc4bd444591d60c121e9c1f5043e0f4c20dc32523590f4e2f5862d0eb61bcc3df897e83eb0f4c20d81f5088a15043198620888b44c44c9441b87a6087c2f58e710ec2191426641f5843e106c22281f5118d1336187907883eb17ac738875b0de61d743468d8d114a133426184c9099e231446190370d7a39b442f830b03e9133608788bc888b106c10f86330d4e)) (q (ReplayFast.packedGroup 6 0x122403280f512aa235c18a853304ca175c0a18f5081eb235c00c80f5123200cc4e9831f0336175c08940f58066274c07a89d1031613144e681c3226e22120c5c9d3063e066c2eb818a81eb00cc4e9831f0336175c07a84c30317458c362874d0c1d03d601989d3063e066c30485d7142a0abc12081ef0425019e1d483ab0c6d01961ad89d280c706ec0c5401985c200642eb848900c6019c07a87e50fc2251c29b819b04ca0c4c0f984d1042e3c6c22881d9040203e4032828e842f0c4c132819b0bae4554345420183e60c4c0cd85370c9a19641009151042d06ee25381ba840305a4049414783e60c4c132819b0a6e175c3518779028e024a0b4c31300f20eac10040f58912018c03380190336419a031c063003203d44d483251306170c48785b30d1221e207ac0190632066c4c182e10986175c244845d1f661d3c3a6868d0d3211d4719890f206e2c6a031c2e1098600642eb80f50066274c0cd831f08be3ecc3a7874d0d1a1a648a68e33110a018c48c40f58032175c1eb819b054a0c642aa822f0e1a1c3c09e80910dce1a3c34e8437229a38cc07a816911463fe449c4169864a05a2170c0190d260064170835d078a274c22f857c878b0b84244835b8066019a170c39f0032175c1e289a908ba14cc170831b0c2a1d3450086f30b363f0a170c01913521174299835b085e0b821e2c9a70a822a4474a8a1b128d081636784008033232c29a88d708b60d441d384790e120e7c83386fb0c86130c3698751078a0fdc10283af0032152c47c841b103a23ea20dca910a8216121f6c69312e5080e34989fa8403105c0f982650d460bd435486ab1dce190c707843108ad01361a58e0e806701343d4803313a200cc026800b0bc23fd4204875913863a2c23c8537032e0d741d382e5110207e447a813d07d90136019841b13a2234c2f085cd1fea1d6c34c86f30b0217e44e184c706323e544e480611102070c48a4033806601342c089c7119e3e548a7887f1c46244a026c033001610244e3804d074e26b451f813d0cd100ce2958201091e025c191904d130617242678033228a1b1477387230e7e42846db90b5139a22140e1891880670804005848f064609cc04b904d1306159423c84a10cd2133c1d3824f0c060654101820f054e00cc3568155020615342a889cd110a070c70d907517851286267824f0a560cd435b87011bc245ba247c69311ad10d61d683708403002c2e4804d099e14ac23c854f1c8a1d747738701075e123c10084348937172c2e685c9119d125e0fe814b060912561d68e3f053911be066918108ed118e26384c912d11156439886f0a2621b21dfc565077d09ee15f878c808309ec02044339772059a209c9410b2e230a203c59712c50fee46989c322a625421f6cfa708b10f564e48ef913e504160828168876b09c404b912d076a0b2415443d18b8624a21dfc24f05d90aee349894c809b0d741df83d10a92013415d4105830204121e8ce450ec219142e690710992130c1ae83d107aa40dc2a4804d1f2a21b21eac015229e23f21e8c4cd129d0efe2c0824f0a921f1c1d99063119d0ece18c83d082af0c2c0ab43a382fa0cea1c7c0c507450d764c1897703ea0d744c043818a9e0e021b0c31703e6084a193c9bf06c2002e4df838f064e2334005894b0bc2454c2e6841306f63f844db400b801623341d9887d1f2a26fa005c9bf00160ecc43e87a9081226ec8b289b6801726f41d9887d0486002a1b0c36113790ece1d9838f871e26f435e89b7235a26ec7b089be87670c2c1928321137a23342e9853b0766070c4dc8e8f137d0ece19289bd064212d44df438f93560d744df437b84ca0c3437286c886c326ac1aec38f0e910bb612c800284930924001400f801e1152067c00f019d0ba6007873283ff003c0ff408b801e022a063c00f096d0236007808c80ff003c2584075801e0bb202fc00f0ed10176007876680b7003c3b24059801e031a021c00f16ed01060078762807f003c1d9403d801e1d12011c00f0045004e03a800f801e004c2348360802b152402640118abe41ea007c37b002611ac234805b00b2017402f800f00220ba400a8809102a117c2374015802611a423580410022118c2f5801500be0d74021803d007e01fc689862d02e21d646598cab1d1610a41df87eb08be1f2a008c05b00b20044192859f1d3628f21bdc01308d6004c01e803f08d2257a020c37b00810d86235803d0ae10106009805b0022005402e805f100a01042cf8f41020a0d84175905b18b50106009846310ba201417487e708c2010440c42e9880a004a020c043007e297a009c01305d2010402c805d04be0d52020c0590086010401e805d04be000c12185630eed0d56127800285d30ba40098355007a010c1ef84c3124a21747a085a685d3004c2b28925007a010c1ef84c305d23fd43ac8e8b077e0f543e58e730fd50f563ad86f3021e0f521dfc7df104e1c243ff42e9807a010c1ef855b0942010402e805f1e8213ac26085a50c3d004e1df83ed05d20dec74687591d161d6c379846d00b6010c01e803f00ba12840098851104e20548d283a50a4a42dc09e81430f7a23d41758a1c80270b64252801300ba18cc7ae88330a8a176c81743ed80ba0ba4252837b00be15942768e8d0eb61bcc3ae87010e2611948c184ad09920fb4298872887db) (ReplayFast.packedGroup 6 0x2e18786351522002c709851313ad002e1878e130015085e22f827684270c7451d41e78642053c0f3420199fa332c0b78c1c83fb332c8448cfc80d301a476f41ef800a0d720f6c45d06b9079e13985dc83b3439411382af0545071684e894c8377130c2648186837306e449581bb125d06e649781c50372244c0cb890907fa248a0e2cff50ec21914453824f07a506e60dc892c8377178449181bb125a24c448941bb9246150431989130b3e3a540e788a711fe007448441b99246244c68b891a836f0c240ac8300833b15cc2bb829c826f14f417240c5818a04dc1c38273081616340ce91470551067609a844e826f04dc06282730816047c0ce8e4b201a04d40db82cf234906de09a91490a2106760368256831b09cc08f80c3201a095c725413784e60aa4156811f018a448c2d9856902d503162058476811318241f080c505ae022203ac60900ea04960fe8022823f07a43c5411d83c6403208dc2dd05be004a07dc9fb00c6281a073cd2d050e3662070c46108be0c9a06ec85521a5035e07d873502d503565408702819b033463440d3918e034c19288af190e22941df88cb0702130c26490371189034e4638e291186133c24d83bf00920c3c4578e23114a232c2a79178819f00644ce40cd885a0bc2065c3b501d502ce18e804881633e7c85b40ad8b221d0c321835d1e5a14e42c985991f8d024e1948781009102262ad808880f70c44112405387e6014a02cc5cd1c6501562e4888a80a7030c11840518f6a3642027c5a505a501260278dd10126327c02484391b8e032c0278dd10126327c02484391b8e02c402980498166013c02480511ba101260278dd10126327c0598c6301aa2d3471b8389070a0e341bf80491b9a37146eb8dc7079a0f946e08d9d071e033c2e24053809e37440498c9f0166318c06a80370872371c03d8053222e0152029c093193e02cc63180d5023a01ec07e86670d9a013c6e884391b8e02b46858d9d00a6073409b80591bae076426b8d73019a1fd42358dc51b9a035c6ea4059826e024c64f80b318c6035408e80cf072a37341f8805918562f6c1228dd4815b05ec0278dd10126327c21c8dc707e2171203dc04f1ba202cc028c07b18c5013e2338d0b015a024c64f80b318c600dc2e2816d19aa370416d80031baa03740288a550862013c6e2405188ce024c0698dcd0b8a0df402840dd83a207546a88d9d038a34ca069c09307d21712059c0b301a611ac6e640d381a6119c05940d381a637441c48bdb016e37541e080dd1cae335206ec14f0165034e0ad80b38126327c68580b30126038c0aa85c51b820b6c1198d9c816705b466a40ad8176373405980ad17b61e7c61540b181620152065c3f11855024e6ce90271b8101ee2168dd480ab0f8c6e6405187e2371a027c3991ea63672024c37f070a371c19f8dc4808f1e7488c404583ce12646b5902c804b076405c836c803f007c2348b48803f007c59d84651691007e00f80491555007e59a8389004a29940228a7f004e007c02786df02e229040288046804b2cd40228a7f02da2a5459f8155004a287a028c04514fe10e41f88b30804b02ec1c4802507822c0c027c04514fe00dc00f816d02e22a545208b2b05b62bcc05c805503a207640ea8b0d15c22d14563818d057e08d47b6404988da2d22022c045214e2c32023c527167d011658682c11655010e0f58042803f11fc23d804f003e2aac091811f14ca2c3453f804505620b1472a8ae120520142022c01f1556047c53f812314ca046c065401f803e011407d8a7f023a053c5324045952a0114532811d14fe049459d801f1f41011600f8049008e011423f847d02b62cfc50f80790e6a29fc09080dd167618dc32a8093078211c459a405188fe11e4028401f8092013c23f847b0562007c59d81250242299453f8b0d029e038416282c9152a2b840dc867f0cae01ea028c2830536014203dca1302b62cfc50f80790126447c1db83c1165a2cd41cb8294803f0ac40238045009e11fc23e847b003e29fc08e8a6501a62b840dc867f029e01ea069cb0d057e2caa03dca9501ba18e403c815b143d01460ce8ac6803f0ac40238045009e11fc23e847b003e290485680d301d22a5403d8639161a19fc16281b915c1007e06090ad00a2013c08d847f08fa11ec00f87d504362c3416282c915c206dc34286bf06de2cc41c981ed01cd062e400825e82d308ac7b1414789860dca032c065138d051625482b8822705fc2b340f997422e440b88bac81ef0c6c7e18f2b1c15018e244801900ca018c2a1840d075a108c8398a51234a4394002840d0a860eb48d2855b1e0a1c6c13a89f504a60e6c2d78f0e81eb18cc0e7406380c6019400282ca80c703dc031801900ca001474d406381ea018c1f640f781ea018c03280f712ea11744b984cf0af900b67fc85b3027a0c2c01640f781ea0194349841708f2180c508845d1f6615f4263874d141a0d1c0e1893681eb03d403188bb00ca006447c84cf075a0dc42a488fb1bb6237a07ac06511f200141df406380ca0064031824f0032019403184890baa07cc18784cf1c0a03dc3544063891217541db88f91592215c42985370d22286c32381f3061a099420b84790c06092c126877d02020d3c1a6869b0d2a08043468e210ca203e45588efd05ea051c0b481450cb21a04031863a80cb)))) (q (q (q (ReplayFast.packedGroup 6 0x34e031811280f326c44a4405581b2002c2cf8055064a3a6c8d6832700f2238447480d30d06239203cc31900910156005859f00f203640c781570a82066402a88b30bc23e54822819708a90156005859f01b2063c0cc8157235a0c2c24d83270a8201e42f08597037e015439c87370d4a37fc112405580aa17dc47184c3211906fe005859f01b2063c0cc83270b2e110c46c419991d2454c4b34157831e06640c78f6102ad065e2ae8ea480f3102c005859f07ee03640df89fb13de14dc03c819712c501e61fb80d9001601e20dfc00b07ee036429880790016167c1fb80d9031e418411988e8836b04d432d419991d2259c8a589fa832f41848a988e4831f091447040798b3e01e44f8820311d101e6192859f009201e40c7831911c9063e2a783cb0ad5055e19380fb080e2392090c91d068a36b200ac24f20c60052089c96d11de383450340dd8016167a06cc00b1e81020e12c83f50005007e12c8248801718cc005801f19ed01860028954803f007c005800512aa093c1878d770fb6065c246835d0942271a00fc00b000a00ca005c061064a018406c800b0c66007c04b904d010619b406e85c90bc218741988ff520da31441c684d31fea1d6c350861d0cd2178408981f51df200ca089c21b094a04f42f0882113ae043425984470225037635e899b0bc227bc77c89c28107020c00f80d90bc240543198097209a267c31983d4810718cc030801f0cd204f404b904d0d7a03644ff899b1d1a1d6474589ef1922270a00fc6330d7a036400585e10c020b8c00f80dd010613940ab83191b32366c30e8263031e20c441789ff0aa63a34265910d159628c43ad824d024204343798d470431063e131831901b217843008633202a163c3be84251391055e476901511e103762e485cd11d9020e319800b05c6020c06e83190662364206ec2590d2e055a041c63301b21af400f800b00c2178430381f90ac2187404185ad0c2e0c1c14e813d074a00cc06e88e50c5a105c37b40dd8bc2180418c82631a8e3fb200fc479003e0c6447640838c66002c06c80610c3a413417180330106110483640838d7a178430080dd118e266c18c80830b1d037635e8ff520da1d742218ee711ba0a944ef40839b3210846cb406181b2020c00585e10c0218cc48080dd08f21724030819905c622dc7d5858f06321df46cc8425031d066631980d90016018404b904d0332020c4b185e11df2063a030c0830c66002c06c890101ba186c16c830b116e018424f869481bb020c319800b01b224044b485450bb61af418580dd116e1dec7f640dd810618cc06c848d12d10366041800b0c66036489a84a31ec21d6c18586f30d7a03740df894c81bb037410d84a3049e44d43b086450676153c3ae87011cde02ec29885e11266132426a84d706161af43ad86a11ec2453c0da81970066455c4ea83fd03e906d60be830b0d7a1e242b3810d11b50376127825901ba0b8c0abc3311aad0376198866c81b3093c0058e4520c61d840dc86450d7a0c2c19a4083801612440f980830a9e093c72290630eba06e412986bc8107124400586330c39002e00580d90c6603740ab85e108aa3e547d18641116e06ac246896918a2130c2638083129d002e06e86330015055e06e86330016036406e863302ae17847fa848d12d231440c3c4c3098e061a0abc21b0442154c06c80dd0562178431981571d1a0c642e6875d0eb61d643b08acb0e261a6437986a50c8a468c7e181c720ee145419b83350986118c26587b7017239b4324863d032a4304331866b0cea0a2c148826704d206d489785e9085a40d46a98d4b204e320a110c0d901ba18cc0ab800b0bc2253c81b84c3033714347e14157801622da06cc0dd0c66055c71185e1044209ec4328775063217342c088950c5a41140cd8e0104621d743ad84d309a202e477386990de6383c14881011c1203642178c6484f708842f08f951f4619043ad86f3064a23c40d586bd11da020c2618a44844309e42f084090f8e0c8c336850b0a52152411084791fea1d7462884c304f6267c3d0889903e20ebc4f9427b8be212ec14c827a844322544ff86410be206ac14c84c1097645b4153415781ba1784319847b0aa6388c0ab84090f8e14a42a486290eba0a6c628822111290a6e23d84a5098e120c110c99b154627ba0abc5810aa617840ab86290eb61bcc7e18f5d11d9055e25284831f2a181206ec0dd0d7a0c9406e86bd0a62093c2a785e11c8a24cc3ae84c30992094c0ab81f30377061c22a40dd8bc2037426784270f4a1c8a06ec29b01ba025c298824f0a9e17841548e4512661d743b084c90e02191473783f7099a1a3429889410376253c82684550be20c2c1108a93012240f2154c3bb0a62093c2f08933098613240dd894f08aa17c46a786408537037404b8531049e153c2f08323209a391483189330eba1d6c3b084d709aa1c0437986451cde0cec05d80330b961efc1ed829b07fa275214dc7cf0fa6414a06ec24f0c6603747b083b3002903761278e2320c614c412785e1052a218c32089330356130c04180dc852b093c1d942878d26133c1c088b0802b22d400a848a84ef06ec22a42538a620c2c22442518696107a122c961064e165c4f84233a296259a118ced10c5901e618586bd0632238426788e480ef01e403b422f9c3e0f2206bc0d704a1) (ReplayFast.packedGroup 6 0x5e405783e304b2330a03cc36105a610642f582b305960d941438143028204fc1538ff905760e6c2ab862d0c821d743b081ab1cb619144228173013e10fc750836706fe004414c81af06d606c431b807886c30b4c2f586eb0eb618b2159c2a905a6455c0e2405b881a11dc159805a86a743940b3431ba17e3b1218bc26707960c7a188cc21192a05c4680421d8bd60d3200cc9db0032278a0e8c2bb1cbe0b4a057c1d1015e08747aa403d807a0d4a150cff9054d008e0c9802282cb20d48898164851736841c48d9e84d709ac1f2408384fe020a13eccd3193a05cc614426b87720f0c1de8b9c81571d041f480aa8443288c23b41e7862e28620bac3210091051e68087ed1999040604081e71f9903160e983e2812b05f40848174811b3c1c28083268107170414083490045020619080c480b31c04346824f0a0e13fc1d5917b1cde2564741404b927e0d74110845d015a251a01fc3b100bd0076552805912ce0074494826b054a4104193401d8096016401f8241048622442ae80830b0e007429f89f1098e0202041c2a50e561d3437985c7007e090c448804b098602044f88cf504fa27da040c2a500b2259c188804b0b720d2c3f18081132d00fe04189f7009601644b3803f11d2025c15285c70e56178c1b0874d032a1bcc7ae85f9028e27c2041c2a50b8e012c02c896703e60a9429d8311007e23a404b860f0e9e1a3424e8f7313e1012e152805912ce27ec19385d1000a020c279824f1252000c04a89f7206e0234152805912ce0c444fd8327000a020c2e884f3125202544fb8dfb049e13ec3a7868d03e645ec04881012092148481e804b07b90256152805912ce27ec188824f012904060488327054a0e544cb8bd30d822e1c89e87911bf615344fb4059854a0c7401f88e906420162040c2a1064d01665528048807f0fb43a38e21007e41dc4b3403f854a0c6c1f6874d0d321d3c346803f1252098c080805913e100fe1f6874d0d321d3c3468081112245344f8803f01072a9404140818b660c8447483ed0e9e1a342d981c313ee0c84474828b054a0c2c040869907220c9a145c2a519e227c2040c5b3064223a402cc03f054a0c6c4fd824f031e02541df89f70386020201fc2a5063614fc39587530c8a0164040803f17b1020614183d1064d00fe29f82d71ff202040a4803e80b30a94395874d0de614ec18d85d3050606548608059051624a42cd8fc309862a84448855d05ae3bbc1f08aa50b090fb670a82a487cf098c14640dd81ba0b721f2ccad0e3232a2176c39b05d90f8e01a851887b70cb41a9833081ab0c3c191400b801603521eac00b1db10a16005828485df002c17743d380161ff21e6c00b1d690f2e0058a84878b002c38143bb801627721dac00b1f05088e00582228767002c8cd43af80162b9a1cdc00b1e450e5e0058f16872b002c78c438f80161e521c2c00b0f310e06005882486cb002c4254363801628221adc00b0fb90d460058902869f002c493434d8016247a1a3c00b111d0d16005889a8653002c433432580162222191c00b12b90c7e00588b8862b002c4b2431380162762183c00b11ed0bd600589d285e3002c44142e5801621aa170c00b12710b7600589ea85b3002c4ba42d38016279a165c00b12690b260058a048577002c44f42b9801626a2154c00b14210a9e0058970854b002c4fe429b801627e214cc00b14150a1e005884e84f7002c1944269801622aa133c00b11f5094e00588e684a3002c479424980162692122c00b10ed08ce0058994845f002c486422580162322110c00b1289086600589a08427002c3ec4203801627820fac00b12d5073e0058916838f002c4e241c58016273a0dfc00b139506f600589b28373002c46a41b58016254a0ccc2810045065e0058780831f002c31a4157a04e44b453940e781ce317a098c1d30a3504962de8e668227002c4b740f58016084a049c00b01250376005810d127103662f68fea81a70cc41b8832c819b177c092830880cb002c0324079874618f2032c565043618d41df405588f6154c1d74033837a00fa00ec891120a28d200acdbb1b6a0f045ea400b803a002c00a8e7d03ea005400580d901ba46b473e803300aa1b046d9836514d211dc03990590261015602a83a7002a002c06c80dd235a39f400e80d302b6060c0a8809b0c46006c1b1846700ca03342a78079045e0a1c4a640d3802a00cc06e800b08ee034c81280c90ff5034e0058e7d036a1d5200ac015001600cc069847708820c94185801d01ba01542f0862d1c261d6c3798e0903ea3be4458401581b203d4128800b0066034c23b8441064a007406e80d9022616ac00a84870b2e0712089c01d0bc2002c01980d308ee1104192830b01ba01547fa875b0de6384c70488b681a705ec1858e010039019679f83fa803b037402a80d90016018c4778319003a0c94024401d80aa037406c800b00c625b44778065003a034c0e780ce8067015406e815700c6036408980330016170c0dc83251c4646b416541578016015408980331d36178477c81f48227102c06e800b01b201542028e4d0226055c22d818f1bdd055e1fb8113019e055c4a18597118d063e0898351031e03ec0cb88ec82af055c06741978b2e25a20c7c45b049e000c7578dba82af4184209411386ba01941fd83bb057622c2066c0cd07cd)) (q (ReplayFast.packedGroup 6 0x4008825b07d2065c2d9800103f2008c1808b4305c6004416d8083005e008403e402f85320a8a010c19703f2008c1808235168616cc171800100220b6c041802f0326008411b80ab035a0d5a055c0b708ca29840d4908300e60734164835f07e20a8c42080ab0f060e0c42640b7823a03c40d690828107065c2d982e30002044c3fd402f832e07e40118301046e2d0c2d982e30002004416d8149007a0a8c1f48083005e082c1038bae8107069c43881ad021101f6677820b1749008e0cb8b430b660b8c00080110296170417e814100fa065c5a185b305c600040fc80230106324c029c20f00a5020e1f4833d08ed01f60898da68047444415183f106ee0d22008c5b31cb238ec0b382a3133201f40414001832e16cc17180011cb238ec2368011045a2d0c151899901a21022008c1970b6639641408104800311b40cb85b305c6053c0a88ac30256065c0a4814b030203040088c9b18c200dc409818500e607342358bd51b7600546da8001016e36bc829838b06fa36f46d887bb03c20cfc011418597aa061410580028813000c1038d2e87b306bc1ec43839c223b8c1c483831bcd0f860d783e0880f444c23b4045808a0aaa200c3ad183e1e121fdcd1102e230c21fac95f1ed627b21f9d031001d095e398825684b3056c078424984b2092400943ed84f61d520ffc5f302c502260ff808887cb047c0c243e39a0a0ccc68443e186ee3aa21edc1ef009102ce08980b2877f0cbc19682cd047505ce6478cc902e6306a17bc27b086502be049824f077e000c1ed832b1ff205240a983e103d20bdc0b280ae87c3067c08a83df85a208ac41a43db849e000c0cf8f57077e0c2c6d38335045a3b5435a86b30d62309c66886a10c7e37fc0b9872b1c8a099c1ff82e087ab3a14317405f807e22b402f43d1a1ca1c921e5c1af0869010e24b90bf00860a0402f40438a8e0ec485f83030292017a008c043002106660cc8010847708ec008403d807a004202dc05b00210bce179801087870f6c008408181020042080c10100210bb62b282ec803f159400f41d983b200420cec19d002101d603a801081130224008425584aa00420c5c565031502be2b280ae87734214008439b9d3a0042007c00f00210e4654c8010870f298c00841cb83960042076c0ed00210de6288801085d30ba40084373a34a00421b8ca1700210dae5358010809b013400843699d960042056c0ad00210d961c3801086c32854008431b8fc60042183c5650e0d0bde2b2917285af0de400840318062004211ec23d00210b4e1b9801085971c6c00842c98bfe004215dcf1300210ace73b8010855f3314008407f80fe0042154c2d700210a9e73a80108543159470d41db83b6004214dd0af00210a661578010850f3bc400840a381460042142cf05002109fe777801084eb138c008425f89c2004212cc4df0021092626e8010842b15fc008420f8af600420ffc5790021074e2bb801083a315d400841c58aba00420d8c55b002106be2a18010835b14fc008419f8aca139a0c7c58300210626206801082b7102c008411d8b160042084c589002103f62c2801081e31634008404382120b8c0c7840b1b6a024c0cc856507f21b6432b80f100862f52078c30b01e2082c1078c27000634bc08e831a80871b6c33282a3184e06240c0815102b6010c6688c61022e04fc0b9881305ee03f20c4c40b03110426171818f021206661bc8092831f102c6da8dbb076e00541de8daf05460624021c40b0302060c2ad800f008603fc51b418988ee3e8414940438ab6003c02180ff07bd05de44b8f4306bd055e2e685c70651050613f819881070fc4041413786320ca2085c31d04a5007e10d801e821310f4119404d875a0132075c15701d503ee5e983d4819303246d540b18b3a166409b40af88de097a01dc45b007502b62dd81fe813f09e42d8404d8a8609d2008c011009a274203cc3b708be02b201fc547033e00fa033c4051f623f2c85f814b00be1202026c04d00230b9c008404d93d200444fd85d1063a3ee44d3804d01f6151c47c877f12e6117429d8fb30e9e10d4211868d1142461c0488214809b00444fd877f12e60c74002817480230aa4008813d009a0a9c169829b0e223e2a026c29b00ce0b4c008813d05660b2c15485eb0c5a1d6474590b7074e092420283a509721c1419585b320020dc40ac83070a8e0f7402682c880cf063c176401185520a6c16985eb05660b2c03c809f00ce0d9c00881ab0c5a02bc554406780f20b4c15982cb01621d6474590b7074e02bc0d58067002102be28382d300f21c44057839b03a102c67f882d280cf0d8416984190bd610ec21f81090216041c03c871105660b2c1b28287049210140bb83f90dae02c40338f7f216d019e1b282870a0e019c0d6818905761cec15040b1871217ac1f18b6d028202c433984ff1e6105de1f887f108da338a04fc29b00f20d8416984190bd60d941438299050a3a34393875d0eb21d7c3898e8b0ce242dc04a83a70492101404f843b095612bc0e9838d028233747308cdb085207120a0c3e316da05da04fc29b00f20b4c14c8e8d0eb23a2c85b83a70756107438885eb015e0aec04f8640815f0acc1658ff91eb60a9a04fc2d306d23a343af867106ca0aec0d781b1015e390c04f817f02ed02be124840505a602541598365050e) (ReplayFast.packedGroup 6 0x1ec03682e7000a171c18e872b0e9a1d1c3a986f31c4219147ad806104e6396448c813d216a322419a84c306ea09040e282c9090a001a03ec299000d01ee173801c80db0b9c185832100da01be2e3860f0e8e01847108f5a80db0074190830b0b8e183c3a38dff1c421d2403d895680d7171c0798e0a80cb3fd4007405b8f1a0584155400f85ea0b7402d82a500060f340ad81b108ee06040c1800f06c63dc400383ad00fd017e2f6821c809b0ebc20b81bc80971c5c02f4035806e00d40bc4045857e08ea01fc465009601bc001815b007e06c41d0839306ca0de452d403f889e04d4001804b007e0eb41e18045063500fe227812f026a000c0ad81b108ce012c003803f009a0a8c40d895f077a0fec655404d8006012c0358db3068206b4069403f82c600fc0b582fb00c9012e233800302b601b4037804b010211940b2807d1bca0fbc1f880851ebe0134003809b141e377a026c00302b606c415d804d07b20b5c165819906360f7c2dd8159041a0b1c24c8472810301b40979113022a44b422780170732000c18d80a8807f0f7401f407d88ca2232032c06f073209746d98cff018e0e1c00d820d03fd016e02d806b00de0e64063844108ca0192035c399089e04bc03780c704ba000c0ad806d0362012c02288691b6633fc89e8465070e006c1b980a7201a0f7a022c04b08ca000c1658045033101960018065078a0b8404085c280b7000c02584410636016c032c5cb0bc214342fd405b879a03ec6dd404b88ca012a02cc5130625015e287851701f9012e001813b08ce451c036905b059e113c07883790732016c00386c10546408c6d5403f8d82001a016c34f07660364129401f863e384c129400d8512165414840038006093c016854f022639143ae87610e021914737803f07ee11da001c24f03ee0034016854f02260bb4001801f033e0c2c2d9862f1f4213d43b08645007e012c0008292809707dc08982ed001a007c18585b31f42093c001819f001a09cc016854f0c5e1d743808e6f07ee093c001818d07ca047c18383f5080203e4024c3c1000d00fe0bd833a803f05d4024400d805a012c00f800d00f20ff40da401f80ae0c52006c02d0a62153c006802d00b2153c1ea862f0eba1c0473783f70ec21914003824f066a00b4025824f0616065c01f801f02260a84001401f8226007c13b403f82f61c5c819806b007e019422a406b82f60cb439a8c5d205607f202cc02d0a9e18bc3b08645049e0cea01fc71709861e3481b803f0775012e2a7824f0c560c3c368402d805a01ac02c802d063a14b403e86130e8e0a5c016831d0a5a01f4309804b003901f6016807d08ba007203ec07d005a093c18e895503e600740a18f5b01be1aa44e3868d0a8e194a03ec02d00d6001c02c802d063a14b400e82170a3e255202cc321016500b603582f5000a01f41fb808308ee093c0018059005a0c84139811f00da124a02cc06b05ea0014127800300fa0fdc02c832104e6063408f83070801016617a83b705b20ed400e81f3082e050c02c408385ea00141aa818300d6020c1e2827107ca05740c54083864209cc1f2407d80fa020c17a82dd082a007403582f5000a0bb478082d9076a050c0f980599eb6380c02c86a8810701f400382f5000a037404190091f42101423b4083880a32ba03ec2dd05ea007438486b90df101ae035831d02260122035c2f5000a020c024404b8e8e1bd43a7831d0ada016470340419ff216cc0a98d18805b0b7416c8007054a0e9c1e486ff1d763d6a003c02d000e0ae2016c007132e07b4003804100960c74016807d000e07bc18e8049815e0122016c007132e021c18e8fff005a01aa043c04100960c74003807d86420f6a035c7530c8a001c7e488ca805b001c29d806b02f601f40678007038a010402581f90c1206b414e83a506ba170c016890e80fb0104025800703de0202035c31d000e322c7818ffe8083001c2e3831d03e6183c3a38e211c0a265a003c2e7000e3fd43ac80410465001e10f807d044a0c6400385eb0461001e03e806b000e08bc13c835b042609041268243049609140fc85b303860cac7fc8031036e054c10c81ab2182268c0be86e902b63ed43e0407d843e001c1178f01048a3e143ae8e5b0eb6155c0358e6906ba1bcc3758ae9021e0ee4254821880d7001c11782130a9e39143ae87611cb61c04322824f052a0894780824507460f54737871d108a0e2c06240418d4a3d6c0254007843e0ac40358e270eb61a847f982250ebe19c43758759021a17b4119841905863e9421f804b06ce01047e68507074a140c1d583a9027a385c04a872702f205fc04e800702b60dca003c37f0bda0d6c109835d085645dc136826f0c7618dc003865f0c7a1afc050824703660dba035c4ff04660b0c025871500830ac43ad87590d423a2c7f990b722d60892011c31d00460c640dc845b0449008e18c810a804300040cb8b430042052c0a48f631ebe3fa4035802300fa044c0558331010e070415981d303520102055c00100423d7c8128f63032e004464940878002027418e8083072e021c1a28f9504a1021e746875d1cb60c74422813681070c7418c826680fb00040108f5f204a3d8c0cb80110ff5008e00080211ebe40947b1819700220bfc6494021800243940cb8167002342e48ac8087088900065a181970b66))) (q (q (ReplayFast.packedGroup 6 0x45c08c83e11c55010660d8cc9065a39640b9816f05023e4c67d403f8006071476a832d1b32365417f803f0082054412d84f68083000c6cc80d7178e13dc1e0846d0536001a01fc00316220714116802f059201245e3403b850609ea016c31d003d00a6001815a8033000c0368099075a056c0d8807f007e060423b400b80060064003800b09860a0c0cc801f0bca38543e8874c8033002c26180190ba600a428081df0e9900a600580190a72007418e81a28033002c261800f0bd6066a005c0190052003c005800700be0d34189800f007606f2005c00300160b5c1e9402980320a0c0168028806b065c13d8d908053000c00382e3035e41cc3dd8199042a00d40018007075a0f0c0ad8d9f1aae34a41fc802903aa1b6c377846d0006056c1d683c31b3e33f42328da105162db4093844d08ba201a01ac003000e0b8c1d683c31b4500b600c84c3063a14e4887806b0e9a1bcc8cf89208033130c01680030986006410a81eb050600d400182830332011a01ac00302b6007403189e3007e097c0638476805b003c7fa90130f5d0066001815b050600b402080190566000c00c827504be007c0e9860902b606c426181330bc203dc003806d20e610d424a80991cc2148a00cc283003e130c01a83ad0506171c003808d0e9a1bcc3d78018806b000c0e9801f0c120aa40ce8481000e006407080348083000c26182d7050a001c0d6805b000606b416b800702b6038401f847702f600640208034805b0a0c016809280b706f4101839f062500b62618283032e007c0168132808f171c003808d0e9a1bcc3d740358b9e1d1c6ff8fd90e9221ec43083d7110d00b62e3812914921ce427890a4804b0b9c00fc011004a007c1298007001e178477c81b8803f000c007801f0632178400580111fea1d6c3af82311c021a6437986710482092c0068e09005a16cc7fc832b006208f409e81592182022401a8b6d0f8100b60078f95064a144c17840258006003c2f0800b003e0f2c0d78609002218b43ae8e5b004a0ca42ab8641108a090c0d5809d036201b483982990e4a11b404c83cf03f60fac0238075042a09240a4811103910096001800f0bc218b43ad86f30016007c1e580110f5e00941858021098601b404c8003035e06c483983610e4a3b0402340258006003c2f087af098608c41208360801b009c014800c803f000c0078011003e0c5418f85e1004a18b4118875b04821bcc3d784c3005a012e1b08006805b003c2f08ef9036900960088196803f00440cb800f0022007c007830d04ca17842e680e500e2165c82f850506f61a543588737051a0cd43d780db017207541c68c651c260e02005c011004a003c18b802d0e2a1d6c3798aad0016110c111402d801e0d448378ff4804b016c0078061002201943ad86a1005a01943ac8e8b000e0e9c384800f00ca1d6c3b086450eb23a2c37986eb0d421784012838f070a09a419481f900de012c83685930b2a11640b682b6809707e40378067066a092c04082b70b2a42d41c6804a810305fc0be810d02da202c22c838d1f0d019e0bf817d03f20b8c185800100ce11a404182b70bde0202041c5a104c2021c22c4081800605ec083817113ca3174188821504522aec0988c2480df0cdc19d806780060c2c00082e30482081c199823b218211b4673404ba16a0cd402585150496202c0868419087e05142b34025801e178437983190f5e382419b8335071a073c2e686a10d320ffc01283e680c3000c03081890022016c00782e300ca1d6c3ac87610d321a84379864500ce0d1c19882e51626367c0ab85e1233e0ffc5568263063206848bb8389056a012c1b6406780060f2a030c003035e004402d84350651016e007801105c6086c19885e10e7a0c2c010846d1f5a1d2a025c17f049a0ce2008c06100220c9c02c800e80230044030806700ca1d6474586a50096001c1d3845b010609cc19085b31cb204f402684588097000c032815b035e41cc03684350102012c3ad87590dd61a94037404b80060d640ed8099012206bc1d8811b00ca016c025875d032a40b4185868d06c209041084081800606bc21a800f0bc218b43ad87590dd61a94037808101073d6c0da4081801e1784316875b0de6020470987bf01a9020619181f5030e043a037c00b07a63d6c779835080cf000c0ad81b10022018404b8055035e0ec4839806d00ce02b40378a5107a101be0018099035e003c04b835900de03bc17481030f0e0ab416f830b05de178439e406f800615a4816810880cf000c0368099035e056c1d880970c120c8403382990902076c02591010236448c05140558006003c1ca8007074e116c17885e10aae3e8c29e864103e21d7402a8509035606fc23c82af038d019e1908273001e0c0c09e814900ca019c3ac80071d160e9c22d845901620bc2008c0610102020c19080650eb23a2c7e8813d1f9a3ec47fc80eb00de00441a94087827a3962041c003001e105c7ed85e11df2112c00386e102b60eb4179834b0dfa0c8a040c061001e02040da80f51c250206030800f1fea1d6474582730642020472c813d009a114a040c00f1fea1d6474583210c121d7472d8f010e420bc402680cb0aae2114229809d027a01be23685b680c30b9c03d8061063a01ba036c003054d018618e872b00c2090c781406180c23c041ba40618006) (ReplayFast.packedGroup 6 0x9400240098002002400380190022009446b4009863a01e40d289b480030c64001800d0002002c00482cb000d0026120800901c2003c2f08230801b000c000800b04b100060068009003e01ec22f800700060a0c13d800107961824005829906c201b417c81fb04ae3b1406481dd009e0b4c240400d803e000400685b300f6002422e82e70ba63224442400d8026007c006800908ba25542e982650286079a006ce150e8e37fc000800b002a086c00640159c2a1d1c7108f2f22861152009c07b003d003627e8e8d03750026001815b00060034009800900020af4160800b01e20dac00b8371000e0054184813d004100560018013001a0a0c004800b06d6000416082c5073609ec0cb8014802f000c009800d0506002409682eb03ca000416082c500160dac1cd82b121ca08e46bc8de31bba354c69b838b017a04e41028684802700241418e550052004c6d14015a122009a009c003001600340788013003e0c746cc40138006002c00680f106d600240098015077e000416681950d5e0c2c17d801b0fee22740b1809108ca012c00f80210ba63ffc29c874f0e9a1d1c36986990dea37fc00b85d300160f1c796856d027e023c2cc85a10c5a0a3c401864e8037000c005800d0045005600082cd001600540018022802b000c0058001050600540b580bf21ca444401882c907d90056001800b06d600ec30482fb005e058a009c00d0506039c009827b00063414073800d00120004166803105f6058c872801a8027000c0058022801b00240068dbb002a004c185817b0482007c7498ffe8027002400a800d050600ac01680e708da004a016c40f001100ae001818f1b75009e1978dbe8043007c2e985391e721d1c37a8ecd002f3f9400e4015801200346828009002a005c006801b984605bc66740178006002400680170036101c10781d100122c84045401b80060a0c0c78092802f00040048015000603a40ad84071ed6083c1a182a9006609fa00ac00300120054042802901d2101c0a6860900a500560018009002a08b400082831ff22d5c13d81d902cd005606190e51ebe44b40b1400d8506357a004c003002a0034004800105063ab481281811cce0afc6d5827f00550056006800900520a0c00a827b032e07a48068dbe802b000c0618dab044e07a480680010506182404f805304410036001815b0006002c078800d002a11b4733401580060004004800d00160dac00a80f1065e11b40168124802b000c0228368801b000c005802901e21194001800900520a0c00a90251ebe002c1b0800701e2007c2e98f390e9a1a640d88109035a42c41518001001a0cac104400d8006002c141827b032e40ac6988dcf001a35bc64e8dd317ae372407181d714ea1dcc01b80b51dc500560018009050600a400581b1021206b485883610546435c812802702ee1ecc05380170036001c078801f0ba63ce43a98645000209ac308801504f609e406682bf1466008456b816d08ca0fc428e8a5d1c32337a010c30b1ab900560108014804f000c014800b06c20a8c078800105063fe4052827b08da10ca00ac0031b862f5c66980771b910026001800b00120964001815b0006000400a80c30012002c02b837903b20f644fa800705a208b4806807303620a1c0bb81208013000c00a8001006a009c10781d1053e0b441ce82d50456002201ac03508da326201ac003001600541b082a3006a11b400a808500020a0c17b832b1b4500d6001800b06c2005415180850506456417b803505f6368a01ac28300423662013c2db02d20b4200ac0150506009c015c27b032e3422013c125005a257a00ac46b08da000c00a80270016095401581530bf900ae000828301ce053c13e9141032d009e1418013800606040c181e300260fcc79340158006002c00a846b004711b407840158b6e399c208828307c60bec13d40018506008c0158001004e125c01c803d002a0edc171803f0546026c01a80690e9500fe17180d70e96368c01083c1178d005601e83b70056008c013849700520a0c171818308da026c00a403d800600ac0118027217e0004014800b000e01741c8803d08da054412a8444807b000c00380270056008c85f805d07220a0c0148043034e0b8c6c88051004205541004039804600a414182e31b3d00d68728200804f0004011802905060b8c0058da31b3e00f40018d9f1b4a0e2c6d18007035e01b404c815902c2057c6658c5919fa009c09180bb08061b6c3328039204235246d08ec108ca072a000c003004600ac304802905060b8c0fc8001006a368c6cf807d007b0edc1e0803f17910006001802b03f20714011802905060b8c005830b060a3d3485f8497000205242da814106d208fc01e85f30322001c090833f01d900fe151815902be080201ac00303f20c1485f84971b3236540a4803d000e0f045e382a30be60da2015c02305060b8c01a402386620a0c171802b004600b46dd402380060a0c0158197038a002c011829b063a0182011c283004500ae00181c500520a0c171800b007e0104116823501e20b2408486af08da119400382a3035a007c09081630e8203fc52987350e9a051c64c8699078211840068bd1179a00ac5cc40418006002c14182e3005200fc0e2804100760be4304804708da057c14d8015000d011e014828305c6287439a81630006)) (q (ReplayFast.packedGroup 1 0xc002800f0bc2007c00c8007074e01343168ef90eb206e40de8e8b012e3cb41e48459036a04f402a8ff90201001600480050ada001a002c0090032) (ReplayFast.packedGroup 0 0x801d064e016403d80018002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27102 : (runProg 6 (evenMask 217) (s27102,get4 s27102 0) p27102).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4591 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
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
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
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
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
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
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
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
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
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
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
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
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 45] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  intro h15 h22 h28 h31 h32 h60 h64 h78 h86 h96 h103 h106 h110 h111 h112 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u39 := (R u103 Z1977 103)
  have u47 := (R u111 Z2401 111)
  have u109 := (R u112 (R u111 (R u103 Z2429 103) 111) 112)
  have u107 := (R u112 (R u111 (R u103 Z2432 103) 111) 112)
  have u127 := (R u112 (R u111 (R u103 Z2435 103) 111) 112)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s27102 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4586 u106 106) u127 127),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u22 Z1077 22),Z5855,(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨(R (R Z2055 u39 39) u48 48),Z6934,(R (R Z2055 u39 39) u48 48),(R (R Z2055 u39 39) u48 48)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u65 Z207 65),(R Z5273 u106 106),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u121 Z1280 121),Z6194,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7220,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3501⟩,⟨⟨(R u78 Z472 78),Z5427,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1495,Z6474,Z1495,Z1495⟩,⟨(R u53 Z2729 53),(R Z7438 u28 28),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3756⟩,⟨⟨(R u112 (R u78 Z797 78) 112),(R Z5670 u106 106),(R u112 (R u78 Z797 78) 112),(R u112 (R u78 Z797 78) 112)⟩,⟨(R u4 Z1828 4),Z6682,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2904,(R Z7666 u64 64),Z2904,Z2904⟩,(R Z4252 u127 127)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4633 u109 109),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1151 u31 31),Z5990,(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨Z2137,(R Z6986 u28 28),Z2137,Z2137⟩,Z3206⟩,⟨⟨(R Z304 u39 39),(R Z5309 u127 127),(R Z304 u39 39),(R Z304 u39 39)⟩,⟨Z1332,Z6286,Z1332,Z1332⟩,⟨Z2610,(R Z7257 u31 31),Z2610,Z2610⟩,Z3575⟩,⟨⟨(R u4 Z555 4),(R (R Z5480 u107 107) u127 127),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u78 Z1532 78),(R (R Z6520 u28 28) u110 110),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u117 Z2749 117),Z7504,(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3827⟩,⟨⟨(R Z911 u86 86),Z5700,(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u68 Z1864 68),(R Z6763 u64 64),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u57 Z2928 57),(R (R Z7700 u28 28) u31 31),(R u57 Z2928 57),(R u57 Z2928 57)⟩,Z4322⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4703,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1182,Z6061,Z1182,Z1182⟩,⟨Z2242,(R Z7049 u110 110),Z2242,Z2242⟩,Z3335⟩,⟨⟨(R u68 Z365 68),(R Z5355 u109 109),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1373,Z6350,Z1373,Z1373⟩,⟨Z2665,Z7333,Z2665,Z2665⟩,Z3635⟩,⟨⟨(R u15 Z614 15),Z5526,(R u15 Z614 15),(R u15 Z614 15)⟩,⟨(R u65 Z1692 65),(R Z6554 u110 110),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u117 Z2781 117),(R Z7557 u110 110),(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3864⟩,⟨⟨Z958,(R Z5774 u106 106),Z958,Z958⟩,⟨Z1939,(R Z6825 u110 110),Z1939,Z1939⟩,⟨(R u121 Z2944 121),(R (R Z7740 u31 31) u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩,(R Z4418 u127 127)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z5199 u107 107),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1235,Z6124,Z1235,Z1235⟩,⟨Z2365,(R (R Z7127 u28 28) u64 64),Z2365,Z2365⟩,Z3412⟩,⟨⟨(R u65 Z415 65),(R Z5391 u109 109),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1441 u96 96),Z6409,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2704,(R Z7384 u110 110),Z2704,Z2704⟩,Z3707⟩,⟨⟨(R u78 Z695 78),(R Z5560 u109 109),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R Z1762 u106 106),Z6610,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u117 Z2845 117),(R Z7641 u28 28),(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z3886⟩,⟨⟨(R u68 Z1006 68),(R Z5805 u107 107),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u103 Z2007 103),(R (R Z6855 u31 31) u64 64),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u60 (R u57 Z3000 57) 60),(R (R Z7787 u31 31) u110 110),(R u60 (R u57 Z3000 57) 60),(R u60 (R u57 Z3000 57) 60)⟩,(R Z4509 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4592 u107 107) u109 109),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u22 Z1088 22),(R Z5862 u127 127),(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨(R u112 (R u103 Z2061 103) 112),(R Z6945 u64 64),(R u112 (R u103 Z2061 103) 112),(R u112 (R u103 Z2061 103) 112)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u65 Z214 65),(R Z5283 u107 107),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R Z1309 u28 28),Z6210,(R Z1309 u28 28),(R Z1309 u28 28)⟩,⟨Z2560,Z7233,Z2560,Z2560⟩,Z3528⟩,⟨⟨(R u15 Z500 15),Z5448,(R u15 Z500 15),(R u15 Z500 15)⟩,⟨Z1499,Z6486,Z1499,Z1499⟩,⟨(R u53 Z2736 53),(R Z7449 u110 110),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3778⟩,⟨⟨(R u1 Z825 1),(R Z5675 u107 107),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u4 Z1836 4),(R (R Z6698 u64 64) u110 110),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2908,(R Z7678 u110 110),Z2908,Z2908⟩,Z4289⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4646 u109 109) u127 127),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1160,Z6010,Z1160,Z1160⟩,⟨Z2147,(R Z6997 u110 110),Z2147,Z2147⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨Z334,Z5323,Z334,Z334⟩,⟨Z1337,(R Z6306 u28 28),Z1337,Z1337⟩,⟨Z2623,(R Z7268 u110 110),Z2623,Z2623⟩,Z3594⟩,⟨⟨(R u68 Z574 68),(R (R Z5487 u109 109) u127 127),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R Z1548 u86 86) u96 96),(R (R Z6531 u28 28) u64 64),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨Z2753,(R (R Z7513 u28 28) u31 31),Z2753,Z2753⟩,Z3832⟩,⟨⟨(R Z916 u86 86),(R Z5707 u127 127),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R u53 Z1888 53),Z6787,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u121 Z2932 121),(R Z7706 u28 28),(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z4362⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4708 u127 127),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u32 Z1191 32),Z6078,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u60 Z2256 60),(R Z7084 u28 28),(R u60 Z2256 60),(R u60 Z2256 60)⟩,Z3351⟩,⟨⟨(R u68 Z372 68),Z5361,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1377,Z6362,Z1377,Z1377⟩,⟨(R u60 Z2671 60),(R Z7343 u28 28),(R u60 Z2671 60),(R u60 Z2671 60)⟩,Z3644⟩,⟨⟨(R u78 Z631 78),(R (R Z5542 u106 106) u107 107),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1706,(R Z6565 u64 64),Z1706,Z1706⟩,⟨(R u117 Z2787 117),(R (R Z7579 u28 28) u31 31),(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3874⟩,⟨⟨Z967,(R Z5779 u106 106),Z967,Z967⟩,⟨Z1949,(R (R Z6830 u28 28) u31 31),Z1949,Z1949⟩,⟨(R u60 (R u57 Z2948 57) 60),(R Z7755 u110 110),(R u60 (R u57 Z2948 57) 60),(R u60 (R u57 Z2948 57) 60)⟩,(R Z4475 u106 106)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z5207 u127 127),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u57 Z1245 57),Z6138,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u112 (R u111 Z2488 111) 112),(R (R Z7169 u64 64) u110 110),(R u112 (R u111 Z2488 111) 112),(R u112 (R u111 Z2488 111) 112)⟩,Z3420⟩,⟨⟨(R u65 Z424 65),(R (R Z5396 u109 109) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1445 u96 96) u124 124),Z6432,(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨Z2715,(R Z7402 u31 31),Z2715,Z2715⟩,Z3716⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z5573,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1773,Z6630,Z1773,Z1773⟩,⟨Z2878,Z7645,Z2878,Z2878⟩,(R Z4214 u106 106)⟩,⟨⟨(R u68 Z1013 68),(R (R Z5813 u107 107) u127 127),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u111 (R u103 Z2012 103) 111),(R Z6900 u64 64),(R u111 (R u103 Z2012 103) 111),(R u111 (R u103 Z2012 103) 111)⟩,⟨(R u57 Z3010 57),(R Z7807 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩,(R (R Z4556 u106 106) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4608 u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u22 Z1097 22),(R Z5871 u127 127),(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨(R u112 Z2073 112),(R Z6971 u28 28),(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R Z3181 u64 64)⟩,⟨⟨Z228,(R (R Z5291 u109 109) u127 127),Z228,Z228⟩,⟨(R Z1314 u28 28),Z6234,(R Z1314 u28 28),(R Z1314 u28 28)⟩,⟨Z2585,(R (R Z7239 u28 28) u31 31),Z2585,Z2585⟩,Z3536⟩,⟨⟨Z522,(R (R Z5465 u106 106) u109 109),Z522,Z522⟩,⟨(R u32 Z1504 32),(R Z6496 u28 28),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u117 Z2740 117),(R Z7467 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3787⟩,⟨⟨(R u65 Z851 65),(R Z5681 u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u68 Z1851 68),(R Z6730 u64 64),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u57 Z2914 57),(R (R Z7688 u28 28) u31 31),(R u57 Z2914 57),(R u57 Z2914 57)⟩,Z4298⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4679,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1165,Z6030,Z1165,Z1165⟩,⟨Z2154,(R Z7015 u64 64),Z2154,Z2154⟩,(R (R Z3237 u31 31) u47 47)⟩,⟨⟨(R u4 Z341 4),(R Z5330 u106 106),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1341,Z6318,Z1341,Z1341⟩,⟨Z2647,(R Z7283 u110 110),Z2647,Z2647⟩,Z3614⟩,⟨⟨(R u68 Z583 68),Z5499,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R (R (R Z1604 u79 79) u96 96) u127 127),Z6541,(R (R (R Z1604 u79 79) u96 96) u127 127),(R (R (R Z1604 u79 79) u96 96) u127 127)⟩,⟨(R u53 (R u22 Z2757 22) 53),(R Z7527 u110 110),(R u53 (R u22 Z2757 22) 53),(R u53 (R u22 Z2757 22) 53)⟩,Z3840⟩,⟨⟨Z930,(R (R Z5757 u106 106) u107 107),Z930,Z930⟩,⟨(R u117 Z1907 117),Z6798,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u121 Z2936 121),(R (R Z7717 u28 28) u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩,(R Z4382 u106 106)⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4716,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u22 Z1198 22),(R Z6098 u64 64),(R u22 Z1198 22),(R u22 Z1198 22)⟩,⟨(R Z2316 u47 47),Z7108,(R Z2316 u47 47),(R Z2316 u47 47)⟩,Z3357⟩,⟨⟨(R u68 Z379 68),(R Z5377 u106 106),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1388,Z6382,Z1388,Z1388⟩,⟨(R u60 Z2680 60),(R (R Z7352 u28 28) u64 64),(R u60 Z2680 60),(R u60 Z2680 60)⟩,Z3671⟩,⟨⟨(R u78 Z680 78),(R Z5547 u106 106),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1729,(R Z6574 u31 31),Z1729,Z1729⟩,⟨(R u53 Z2810 53),(R Z7596 u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3878⟩,⟨⟨(R u4 Z976 4),(R (R Z5785 u106 106) u127 127),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1969,(R Z6834 u28 28),Z1969,Z1969⟩,⟨(R u57 Z2952 57),(R Z7762 u64 64),(R u57 Z2952 57),(R u57 Z2952 57)⟩,Z4490⟩⟩,⟨⟨⟨(R u68 Z172 68),Z5233,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u121 Z1265 121),(R Z6154 u110 110),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u112 Z2498 112),(R Z7184 u110 110),(R u112 Z2498 112),(R u112 Z2498 112)⟩,Z3465⟩,⟨⟨(R u65 Z431 65),Z5408,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1470 u31 31),(R Z6450 u28 28),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u53 Z2721 53),Z7424,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3729⟩,⟨⟨(R u15 Z710 15),Z5582,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1789,Z6646,Z1789,Z1789⟩,⟨(R Z2885 u64 64),Z7650,(R Z2885 u64 64),(R Z2885 u64 64)⟩,Z4230⟩,⟨⟨(R u53 (R u22 Z1027 22) 53),(R (R Z5827 u109 109) u127 127),(R u53 (R u22 Z1027 22) 53),(R u53 (R u22 Z1027 22) 53)⟩,⟨(R u111 (R u103 Z2021 103) 111),(R Z6913 u110 110),(R u111 (R u103 Z2021 103) 111),(R u111 (R u103 Z2021 103) 111)⟩,⟨(R u121 Z3040 121),(R (R Z7829 u64 64) u110 110),(R u121 Z3040 121),(R u121 Z3040 121)⟩,(R Z4567 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4620 u107 107) u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u22 Z1102 22),Z5970,(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨(R u57 Z2095 57),(R Z6981 u64 64),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3197⟩,⟨⟨(R u78 Z269 78),Z5303,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1327,Z6262,Z1327,Z1327⟩,⟨Z2602,(R (R Z7244 u28 28) u110 110),Z2602,Z2602⟩,Z3566⟩,⟨⟨(R (R Z545 u79 79) u107 107),(R (R Z5472 u106 106) u127 127),(R (R Z545 u79 79) u107 107),(R (R Z545 u79 79) u107 107)⟩,⟨(R u32 (R u22 Z1511 22) 32),(R Z6514 u28 28),(R u32 (R u22 Z1511 22) 32),(R u32 (R u22 Z1511 22) 32)⟩,⟨(R u117 Z2744 117),(R (R Z7485 u64 64) u110 110),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3803⟩,⟨⟨(R u22 Z877 22),Z5693,(R u22 Z877 22),(R u22 Z877 22)⟩,⟨(R u68 Z1859 68),(R Z6753 u28 28),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u57 Z2921 57),(R (R Z7693 u28 28) u110 110),(R u57 Z2921 57),(R u57 Z2921 57)⟩,Z4307⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4690 u127 127),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1177,Z6046,Z1177,Z1177⟩,⟨Z2198,(R Z7030 u64 64),Z2198,Z2198⟩,Z3319⟩,⟨⟨(R u4 Z351 4),Z5338,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R (R Z1366 u28 28) u31 31),(R Z6334 u110 110),(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨Z2660,(R Z7296 u28 28),Z2660,Z2660⟩,Z3619⟩,⟨⟨(R u68 Z590 68),(R Z5508 u127 127),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R u32 (R Z1630 u31 31) 32) u64 64),Z6548,(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R u32 (R Z1630 u31 31) 32) u64 64)⟩,⟨(R u53 Z2761 53),Z7540,(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3859⟩,⟨⟨Z941,(R (R Z5763 u106 106) u109 109),Z941,Z941⟩,⟨Z1926,Z6819,Z1926,Z1926⟩,⟨(R u121 Z2940 121),(R (R Z7728 u28 28) u110 110),(R u121 Z2940 121),(R u121 Z2940 121)⟩,Z4406⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4729 u127 127),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R (R Z1230 u86 86) u96 96),Z6110,(R (R Z1230 u86 86) u96 96),(R (R Z1230 u86 86) u96 96)⟩,⟨(R Z2321 u47 47),(R (R Z7119 u28 28) u31 31),(R Z2321 u47 47),(R Z2321 u47 47)⟩,Z3375⟩,⟨⟨(R u1 Z395 1),(R (R Z5382 u107 107) u109 109),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1392,Z6394,Z1392,Z1392⟩,⟨Z2689,(R (R Z7369 u31 31) u64 64),Z2689,Z2689⟩,Z3690⟩,⟨⟨(R u78 Z686 78),(R Z5553 u107 107),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1744,(R Z6594 u31 31),Z1744,Z1744⟩,⟨(R u117 Z2833 117),(R Z7635 u28 28),(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3882⟩,⟨⟨(R u4 Z989 4),(R (R Z5794 u107 107) u109 109),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z1974 u110 110),Z6846,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u57 Z2956 57),(R Z7769 u31 31),(R u57 Z2956 57),(R u57 Z2956 57)⟩,Z4505⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z5257 u127 127),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u121 Z1274 121),Z6174,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7196,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3489⟩,⟨⟨Z456,(R Z5414 u127 127),Z456,Z456⟩,⟨Z1475,Z6462,Z1475,Z1475⟩,⟨(R u53 Z2725 53),(R Z7433 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3737⟩,⟨⟨(R (R (R u15 Z731 15) u31 31) u47 47),(R (R Z5664 u106 106) u109 109),(R (R (R u15 Z731 15) u31 31) u47 47),(R (R (R u15 Z731 15) u31 31) u47 47)⟩,⟨Z1818,(R Z6658 u110 110),Z1818,Z1818⟩,⟨Z2899,(R (R Z7656 u31 31) u110 110),Z2899,Z2899⟩,Z4246⟩,⟨⟨(R u117 Z1064 117),(R Z5833 u109 109),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R (R Z2051 u39 39) u48 48),(R Z6921 u28 28),(R (R Z2051 u39 39) u48 48),(R (R Z2051 u39 39) u48 48)⟩,⟨(R (R u60 (R Z3074 u28 28) 60) u64 64),(R (R Z7845 u64 64) u110 110),(R (R u60 (R Z3074 u28 28) 60) u64 64),(R (R u60 (R Z3074 u28 28) 60) u64 64)⟩,(R Z4572 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4587 u106 106) u127 127),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u22 Z1081 22),(R Z5856 u127 127),(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨(R Z2056 u48 48),(R Z6935 u28 28),(R Z2056 u48 48),(R Z2056 u48 48)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u65 Z208 65),(R Z5275 u106 106),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1288,(R Z6198 u31 31),Z1288,Z1288⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7223 u110 110),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3505⟩,⟨⟨(R u78 Z478 78),Z5429,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1496,Z6476,Z1496,Z1496⟩,⟨(R u53 Z2731 53),(R Z7439 u28 28),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3763⟩,⟨⟨(R u112 (R u78 Z799 78) 112),(R (R Z5671 u106 106) u127 127),(R u112 (R u78 Z799 78) 112),(R u112 (R u78 Z799 78) 112)⟩,⟨(R u4 Z1831 4),(R Z6686 u64 64),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2905,(R Z7672 u64 64),Z2905,Z2905⟩,Z4266⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4642 u109 109),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1153 u31 31),Z5998,(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2140,(R (R Z6988 u28 28) u110 110),Z2140,Z2140⟩,(R Z3207 u110 110)⟩,⟨⟨(R u103 Z317 103),(R Z5312 u127 127),(R u103 Z317 103),(R u103 Z317 103)⟩,⟨Z1334,Z6294,Z1334,Z1334⟩,⟨Z2611,(R (R Z7261 u31 31) u110 110),Z2611,Z2611⟩,Z3589⟩,⟨⟨(R u4 Z557 4),(R Z5482 u109 109),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1533,(R Z6526 u28 28),Z1533,Z1533⟩,⟨(R u117 Z2750 117),(R Z7508 u110 110),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3828⟩,⟨⟨(R Z913 u86 86),(R Z5701 u127 127),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1865,Z6781,Z1865,Z1865⟩,⟨(R u57 Z2929 57),(R (R (R Z7701 u28 28) u31 31) u110 110),(R u57 Z2929 57),(R u57 Z2929 57)⟩,(R Z4330 u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4704,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u32 (R u22 Z1184 22) 32),Z6062,(R u32 (R u22 Z1184 22) 32),(R u32 (R u22 Z1184 22) 32)⟩,⟨(R u60 Z2245 60),Z7056,(R u60 Z2245 60),(R u60 Z2245 60)⟩,Z3337⟩,⟨⟨(R u68 Z366 68),Z5357,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1374,Z6354,Z1374,Z1374⟩,⟨Z2666,Z7337,Z2666,Z2666⟩,Z3637⟩,⟨⟨(R u15 Z615 15),Z5528,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u65 Z1694 65),(R Z6556 u110 110),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u117 Z2782 117),(R Z7567 u28 28),(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3866⟩,⟨⟨Z961,(R Z5775 u106 106),Z961,Z961⟩,⟨Z1942,Z6827,Z1942,Z1942⟩,⟨(R u121 Z2945 121),(R Z7744 u110 110),(R u121 Z2945 121),(R u121 Z2945 121)⟩,(R Z4419 u127 127)⟩⟩,⟨⟨⟨(R u68 Z165 68),Z5202,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u57 Z1239 57),(R Z6126 u28 28),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u112 (R u111 Z2485 111) 112),(R Z7136 u64 64),(R u112 (R u111 Z2485 111) 112),(R u112 (R u111 Z2485 111) 112)⟩,Z3413⟩,⟨⟨(R u65 Z418 65),(R Z5392 u109 109),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1442 u96 96) u124 124),Z6418,(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨Z2705,(R Z7387 u64 64),Z2705,Z2705⟩,Z3710⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R Z5562 u109 109),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R Z1763 u106 106),(R Z6614 u110 110),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u117 (R u103 Z2848 103) 117),(R (R Z7642 u28 28) u64 64),(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩,Z4190⟩,⟨⟨(R u68 Z1008 68),(R (R Z5806 u107 107) u127 127),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u111 (R u103 Z2008 103) 111),(R Z6862 u64 64),(R u111 (R u103 Z2008 103) 111),(R u111 (R u103 Z2008 103) 111)⟩,⟨(R u60 (R u57 Z3001 57) 60),(R (R Z7792 u31 31) u110 110),(R u60 (R u57 Z3001 57) 60),(R u60 (R u57 Z3001 57) 60)⟩,(R Z4510 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4599 u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u22 Z1090 22),Z5864,(R u22 Z1090 22),(R u22 Z1090 22)⟩,⟨(R u112 (R u103 Z2064 103) 112),(R Z6958 u64 64),(R u112 (R u103 Z2064 103) 112),(R u112 (R u103 Z2064 103) 112)⟩,Z3158⟩,⟨⟨(R u65 Z218 65),(R (R Z5284 u107 107) u127 127),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R Z1310 u28 28),Z6214,(R Z1310 u28 28),(R Z1310 u28 28)⟩,⟨Z2576,(R Z7234 u110 110),Z2576,Z2576⟩,Z3530⟩,⟨⟨(R u15 Z506 15),Z5450,(R u15 Z506 15),(R u15 Z506 15)⟩,⟨Z1500,(R Z6492 u64 64),Z1500,Z1500⟩,⟨(R u117 Z2737 117),(R Z7452 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3780⟩,⟨⟨Z833,(R Z5676 u107 107),Z833,Z833⟩,⟨(R u4 Z1837 4),(R Z6710 u64 64),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2909,(R Z7681 u64 64),Z2909,Z2909⟩,Z4290⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4648 u109 109) u127 127),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1161,(R Z6014 u110 110),Z1161,Z1161⟩,⟨Z2148,(R Z7000 u64 64),Z2148,Z2148⟩,(R (R Z3233 u31 31) u64 64)⟩,⟨⟨(R u4 Z335 4),Z5325,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1338,Z6309,Z1338,Z1338⟩,⟨Z2634,(R Z7271 u64 64),Z2634,Z2634⟩,Z3595⟩,⟨⟨(R u68 Z577 68),Z5495,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1590,(R Z6533 u31 31),Z1590,Z1590⟩,⟨(R u53 Z2754 53),(R Z7514 u28 28),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3833⟩,⟨⟨Z917,(R (R (R Z5753 u106 106) u107 107) u109 109),Z917,Z917⟩,⟨(R u53 Z1891 53),(R Z6789 u110 110),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u121 Z2933 121),(R Z7707 u28 28),(R u121 Z2933 121),(R u121 Z2933 121)⟩,(R Z4366 u127 127)⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4713,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u32 (R u22 Z1193 22) 32),Z6082,(R u32 (R u22 Z1193 22) 32),(R u32 (R u22 Z1193 22) 32)⟩,⟨(R u60 Z2258 60),Z7087,(R u60 Z2258 60),(R u60 Z2258 60)⟩,Z3352⟩,⟨⟨(R u68 Z373 68),(R Z5362 u127 127),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1381,Z6370,Z1381,Z1381⟩,⟨(R u60 Z2674 60),(R (R Z7344 u28 28) u31 31),(R u60 Z2674 60),(R u60 Z2674 60)⟩,Z3645⟩,⟨⟨(R u78 Z633 78),(R (R Z5543 u106 106) u109 109),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1712,(R Z6566 u64 64),Z1712,Z1712⟩,⟨Z2806,(R (R Z7584 u28 28) u110 110),Z2806,Z2806⟩,Z3875⟩,⟨⟨Z968,(R Z5781 u106 106),Z968,Z968⟩,⟨Z1957,(R Z6831 u28 28),Z1957,Z1957⟩,⟨(R u60 (R u57 Z2949 57) 60),Z7757,(R u60 (R u57 Z2949 57) 60),(R u60 (R u57 Z2949 57) 60)⟩,(R Z4476 u106 106)⟩⟩,⟨⟨⟨(R u68 Z169 68),Z5220,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u57 Z1248 57),Z6142,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u112 (R u111 Z2489 111) 112),Z7176,(R u112 (R u111 Z2489 111) 112),(R u112 (R u111 Z2489 111) 112)⟩,Z3422⟩,⟨⟨(R u65 Z427 65),Z5403,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z6434 u110 110),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R Z2716 u124 124),(R Z7407 u110 110),(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3719⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z5575,(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨Z1779,Z6634,Z1779,Z1779⟩,⟨(R Z2880 u64 64),Z7646,(R Z2880 u64 64),(R Z2880 u64 64)⟩,(R Z4216 u106 106)⟩,⟨⟨(R u68 Z1015 68),(R (R Z5816 u107 107) u127 127),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u111 (R u103 Z2014 103) 111),Z6905,(R u111 (R u103 Z2014 103) 111),(R u111 (R u103 Z2014 103) 111)⟩,⟨(R u57 Z3011 57),Z7810,(R u57 Z3011 57),(R u57 Z3011 57)⟩,(R (R Z4560 u106 106) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4614 u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u22 Z1098 22),Z5914,(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨(R u112 Z2076 112),Z6972,(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R Z3182 u64 64)⟩,⟨⟨(R Z250 u14 14),Z5298,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1316,(R Z6249 u28 28),Z1316,Z1316⟩,⟨Z2598,(R Z7240 u28 28),Z2598,Z2598⟩,Z3540⟩,⟨⟨(R Z540 u79 79),(R Z5467 u106 106),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u22 Z1505 22),(R (R Z6497 u28 28) u31 31),(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R u117 Z2741 117),(R Z7473 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3789⟩,⟨⟨Z859,(R Z5683 u109 109),Z859,Z859⟩,⟨(R u68 Z1853 68),Z6734,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u57 Z2917 57),(R Z7689 u28 28),(R u57 Z2917 57),(R u57 Z2917 57)⟩,Z4300⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4680,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1169,Z6034,Z1169,Z1169⟩,⟨Z2157,(R Z7021 u64 64),Z2157,Z2157⟩,(R u112 Z3304 112)⟩,⟨⟨(R u4 Z345 4),(R Z5332 u109 109),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1355,Z6322,Z1355,Z1355⟩,⟨Z2648,(R Z7286 u64 64),Z2648,Z2648⟩,Z3615⟩,⟨⟨(R u68 Z586 68),(R Z5502 u127 127),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u32 Z1620 32),Z6542,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u53 Z2758 53),(R Z7530 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3841⟩,⟨⟨Z935,(R (R Z5759 u106 106) u107 107),Z935,Z935⟩,⟨(R u117 (R u103 Z1909 103) 117),(R Z6802 u110 110),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u121 Z2937 121),(R (R Z7719 u28 28) u110 110),(R u121 Z2937 121),(R u121 Z2937 121)⟩,(R Z4390 u109 109)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4717 u127 127),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1215,(R Z6100 u64 64),Z1215,Z1215⟩,⟨(R Z2318 u47 47),(R Z7114 u110 110),(R Z2318 u47 47),(R Z2318 u47 47)⟩,Z3359⟩,⟨⟨Z387,(R Z5378 u106 106),Z387,Z387⟩,⟨Z1389,Z6384,Z1389,Z1389⟩,⟨(R u60 Z2681 60),(R Z7358 u110 110),(R u60 Z2681 60),(R u60 Z2681 60)⟩,Z3675⟩,⟨⟨(R u78 Z681 78),(R Z5549 u106 106),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1734,(R Z6578 u31 31),Z1734,Z1734⟩,⟨(R u53 Z2817 53),(R (R Z7601 u31 31) u110 110),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3879⟩,⟨⟨(R u4 Z980 4),(R (R Z5788 u106 106) u127 127),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1971 u110 110),(R (R Z6835 u28 28) u110 110),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u57 Z2953 57),(R Z7764 u110 110),(R u57 Z2953 57),(R u57 Z2953 57)⟩,Z4491⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z5234 u127 127),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u121 Z1268 121),Z6162,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u112 Z2499 112),(R Z7187 u64 64),(R u112 Z2499 112),(R u112 Z2499 112)⟩,Z3467⟩,⟨⟨Z436,Z5410,Z436,Z436⟩,⟨(R Z1471 u31 31),Z6453,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u53 Z2722 53),Z7428,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3732⟩,⟨⟨(R u15 Z716 15),(R Z5583 u127 127),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R Z1790 u39 39),(R Z6650 u64 64),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2890,(R Z7651 u64 64),Z2890,Z2890⟩,Z4238⟩,⟨⟨(R u53 (R u22 Z1032 22) 53),(R Z5828 u109 109),(R u53 (R u22 Z1032 22) 53),(R u53 (R u22 Z1032 22) 53)⟩,⟨(R u111 (R u103 Z2023 103) 111),Z6915,(R u111 (R u103 Z2023 103) 111),(R u111 (R u103 Z2023 103) 111)⟩,⟨(R (R (R Z3050 u107 107) u124 124) u127 127),(R Z7838 u110 110),(R (R (R Z3050 u107 107) u124 124) u127 127),(R (R (R Z3050 u107 107) u124 124) u127 127)⟩,(R Z4568 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4626 u109 109),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1129,Z5982,Z1129,Z1129⟩,⟨(R u57 Z2099 57),(R Z6982 u28 28),(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3199⟩,⟨⟨(R Z277 u86 86),Z5305,(R Z277 u86 86),(R Z277 u86 86)⟩,⟨Z1328,Z6270,Z1328,Z1328⟩,⟨Z2607,(R (R Z7247 u28 28) u64 64),Z2607,Z2607⟩,Z3568⟩,⟨⟨Z546,(R Z5475 u107 107),Z546,Z546⟩,⟨(R u32 Z1513 32),(R (R Z6517 u28 28) u110 110),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u117 Z2745 117),Z7499,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3806⟩,⟨⟨(R u22 Z882 22),Z5694,(R u22 Z882 22),(R u22 Z882 22)⟩,⟨(R u68 Z1860 68),Z6756,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u57 Z2922 57),(R Z7695 u28 28),(R u57 Z2922 57),(R u57 Z2922 57)⟩,Z4308⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4692 u127 127),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1178,Z6050,Z1178,Z1178⟩,⟨(R Z2210 u47 47),(R (R Z7033 u64 64) u110 110),(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z3321⟩,⟨⟨(R u4 Z352 4),(R Z5339 u127 127),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1368,(R Z6336 u110 110),Z1368,Z1368⟩,⟨Z2661,Z7301,Z2661,Z2661⟩,Z3620⟩,⟨⟨(R u68 Z592 68),(R Z5522 u106 106),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64),Z6549,(R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64),(R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64)⟩,⟨(R u53 (R u22 Z2762 22) 53),Z7541,(R u53 (R u22 Z2762 22) 53),(R u53 (R u22 Z2762 22) 53)⟩,Z3860⟩,⟨⟨Z942,(R (R Z5764 u106 106) u109 109),Z942,Z942⟩,⟨Z1928,Z6821,Z1928,Z1928⟩,⟨(R u121 Z2941 121),(R (R (R Z7729 u28 28) u64 64) u110 110),(R u121 Z2941 121),(R u121 Z2941 121)⟩,Z4414⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4730 u127 127),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R (R Z1232 u86 86) u96 96),Z6112,(R (R Z1232 u86 86) u96 96),(R (R Z1232 u86 86) u96 96)⟩,⟨Z2353,(R Z7120 u28 28),Z2353,Z2353⟩,Z3376⟩,⟨⟨(R u1 Z396 1),(R Z5384 u107 107),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1393,(R Z6398 u64 64),Z1393,Z1393⟩,⟨Z2693,Z7371,Z2693,Z2693⟩,Z3691⟩,⟨⟨(R u78 Z689 78),(R Z5554 u107 107),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1750,(R (R Z6598 u31 31) u64 64),Z1750,Z1750⟩,⟨(R u117 (R u103 Z2835 103) 117),(R Z7637 u28 28),(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩,Z3883⟩,⟨⟨(R u68 Z999 68),(R (R (R Z5795 u107 107) u109 109) u127 127),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z1975 u110 110),(R Z6847 u64 64),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z2977 121),(R Z7771 u31 31),(R u121 Z2977 121),(R u121 Z2977 121)⟩,Z4506⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R Z5268 u106 106) u107 107),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u121 Z1276 121),Z6178,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7198 u110 110),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3493⟩,⟨⟨(R Z461 u14 14),(R Z5417 u127 127),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1476,Z6466,Z1476,Z1476⟩,⟨(R u53 Z2726 53),(R Z7434 u28 28),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3738⟩,⟨⟨Z758,(R Z5666 u106 106),Z758,Z758⟩,⟨(R u4 Z1822 4),Z6666,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2900,(R (R Z7659 u31 31) u64 64),Z2900,Z2900⟩,(R Z4249 u127 127)⟩,⟨⟨(R u117 Z1067 117),(R (R Z5834 u109 109) u127 127),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R (R Z2052 u39 39) u48 48),Z6926,(R (R Z2052 u39 39) u48 48),(R (R Z2052 u39 39) u48 48)⟩,(R (R u60 (R Z3075 u28 28) 60) u64 64),(R Z4574 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4588 u106 106) u127 127),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u22 Z1082 22),Z5858,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R u112 (R u103 Z2058 103) 112),Z6940,(R u112 (R u103 Z2058 103) 112),(R u112 (R u103 Z2058 103) 112)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u65 Z212 65),(R (R Z5276 u106 106) u127 127),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1296,Z6202,Z1296,Z1296⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7227 u28 28),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3506⟩,⟨⟨(R Z490 u106 106),(R Z5430 u127 127),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1497,(R Z6477 u110 110),Z1497,Z1497⟩,⟨(R u53 Z2732 53),(R (R Z7440 u28 28) u110 110),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3775⟩,⟨⟨(R u1 Z814 1),(R (R Z5672 u107 107) u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1833 4),(R Z6694 u110 110),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2906,(R Z7674 u110 110),Z2906,Z2906⟩,(R Z4274 u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4643 u109 109),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1157,Z6002,Z1157,Z1157⟩,⟨Z2141,(R Z6990 u28 28),Z2141,Z2141⟩,(R Z3208 u110 110)⟩,⟨⟨(R u103 Z323 103),Z5315,(R u103 Z323 103),(R u103 Z323 103)⟩,⟨Z1335,Z6298,Z1335,Z1335⟩,⟨Z2613,(R (R Z7264 u31 31) u64 64),Z2613,Z2613⟩,Z3591⟩,⟨⟨(R u4 Z561 4),(R Z5484 u109 109),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u78 Z1536 78),(R (R Z6529 u28 28) u64 64),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u117 Z2751 117),(R Z7511 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3829⟩,⟨⟨Z914,Z5703,Z914,Z914⟩,⟨Z1871,(R Z6782 u28 28),Z1871,Z1871⟩,⟨(R u121 Z2930 121),(R (R Z7703 u28 28) u31 31),(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z4346⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4705 u127 127),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u22 Z1186 22),Z6070,(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨(R u60 Z2250 60),Z7070,(R u60 Z2250 60),(R u60 Z2250 60)⟩,Z3339⟩,⟨⟨(R u68 Z367 68),Z5358,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1375,(R Z6358 u28 28),Z1375,Z1375⟩,⟨Z2667,Z7338,Z2667,Z2667⟩,Z3641⟩,⟨⟨Z618,Z5530,Z618,Z618⟩,⟨(R u65 Z1700 65),Z6561,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u117 Z2784 117),Z7568,(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3868⟩,⟨⟨Z964,(R Z5777 u106 106),Z964,Z964⟩,⟨Z1945,(R Z6828 u64 64),Z1945,Z1945⟩,⟨Z2946,(R Z7747 u64 64),Z2946,Z2946⟩,(R Z4420 u127 127)⟩⟩,⟨⟨⟨(R u68 Z166 68),Z5204,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u57 Z1242 57),Z6129,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u112 (R u111 Z2486 111) 112),(R Z7151 u64 64),(R u112 (R u111 Z2486 111) 112),(R u112 (R u111 Z2486 111) 112)⟩,Z3415⟩,⟨⟨(R u65 Z421 65),(R Z5393 u109 109),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1443 u96 96) u124 124),Z6422,(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨(R Z2713 u124 124),(R (R Z7394 u64 64) u110 110),(R Z2713 u124 124),(R Z2713 u124 124)⟩,Z3712⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R Z5564 u109 109),(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨(R Z1764 u106 106),Z6622,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2859,(R Z7643 u31 31),Z2859,Z2859⟩,Z4198⟩,⟨⟨(R u68 Z1010 68),(R (R Z5810 u107 107) u127 127),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u103 Z2009 103),(R Z6873 u64 64),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u60 (R u57 Z3002 57) 60),(R (R (R Z7793 u31 31) u64 64) u110 110),(R u60 (R u57 Z3002 57) 60),(R u60 (R u57 Z3002 57) 60)⟩,(R Z4511 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4600 u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u22 Z1091 22),(R Z5865 u127 127),(R u22 Z1091 22),(R u22 Z1091 22)⟩,⟨(R u112 Z2070 112),(R Z6960 u28 28),(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u65 Z219 65),(R Z5288 u109 109),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R Z1311 u28 28),(R Z6218 u110 110),(R Z1311 u28 28),(R Z1311 u28 28)⟩,⟨Z2581,(R Z7237 u64 64),Z2581,Z2581⟩,Z3531⟩,⟨⟨(R u15 Z512 15),Z5452,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R u32 Z1501 32),(R Z6493 u28 28),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u117 Z2738 117),(R (R Z7457 u31 31) u110 110),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3782⟩,⟨⟨(R u65 Z840 65),(R Z5678 u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1838 4),Z6716,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2910,(R Z7683 u110 110),Z2910,Z2910⟩,Z4294⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4676,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1163,Z6022,Z1163,Z1163⟩,⟨Z2149,(R (R Z7005 u31 31) u110 110),Z2149,Z2149⟩,(R (R (R Z3234 u31 31) u47 47) u64 64)⟩,⟨⟨(R u4 Z339 4),(R Z5326 u127 127),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1339,Z6310,Z1339,Z1339⟩,⟨Z2635,(R Z7279 u110 110),Z2635,Z2635⟩,Z3596⟩,⟨⟨(R u68 Z580 68),Z5497,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R (R Z1602 u79 79) u96 96) u127 127),Z6537,(R (R (R Z1602 u79 79) u96 96) u127 127),(R (R (R Z1602 u79 79) u96 96) u127 127)⟩,⟨(R u53 Z2755 53),(R (R Z7518 u28 28) u110 110),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3835⟩,⟨⟨Z918,(R (R Z5755 u106 106) u107 107),Z918,Z918⟩,⟨(R u117 (R u103 Z1900 103) 117),(R Z6792 u64 64),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u121 Z2934 121),(R (R Z7708 u28 28) u110 110),(R u121 Z2934 121),(R u121 Z2934 121)⟩,(R Z4368 u127 127)⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4714,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u32 (R u22 Z1196 22) 32),(R Z6086 u110 110),(R u32 (R u22 Z1196 22) 32),(R u32 (R u22 Z1196 22) 32)⟩,⟨(R Z2264 u48 48),(R Z7091 u110 110),(R Z2264 u48 48),(R Z2264 u48 48)⟩,Z3353⟩,⟨⟨(R u68 Z377 68),(R (R Z5374 u106 106) u109 109),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1384,Z6374,Z1384,Z1384⟩,⟨(R u60 Z2675 60),(R Z7347 u28 28),(R u60 Z2675 60),(R u60 Z2675 60)⟩,Z3647⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R Z5545 u106 106),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨Z1720,(R Z6568 u64 64),Z1720,Z1720⟩,⟨(R u53 Z2807 53),(R Z7586 u28 28),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3876⟩,⟨⟨Z970,(R (R Z5782 u106 106) u127 127),Z970,Z970⟩,⟨Z1962,(R Z6832 u28 28),Z1962,Z1962⟩,⟨(R u60 (R u57 Z2950 57) 60),(R Z7758 u64 64),(R u60 (R u57 Z2950 57) 60),(R u60 (R u57 Z2950 57) 60)⟩,(R Z4480 u107 107)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z5225 u106 106),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u57 Z1250 57),Z6144,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u112 (R u111 Z2490 111) 112),(R Z7177 u28 28),(R u112 (R u111 Z2490 111) 112),(R u112 (R u111 Z2490 111) 112)⟩,Z3424⟩,⟨⟨(R u65 Z428 65),Z5404,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1447,Z6442,Z1447,Z1447⟩,⟨(R Z2717 u124 124),(R Z7412 u28 28),(R Z2717 u124 124),(R Z2717 u124 124)⟩,Z3725⟩,⟨⟨(R u15 Z706 15),(R Z5576 u127 127),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R Z1787 u39 39),Z6636,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R Z2881 u64 64),Z7647,(R Z2881 u64 64),(R Z2881 u64 64)⟩,(R Z4218 u107 107)⟩,⟨⟨(R u68 Z1016 68),(R Z5823 u109 109),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u103 Z2016 103),(R Z6906 u28 28),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u57 Z3012 57),(R Z7811 u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩,(R Z4565 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4616 u107 107),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u22 Z1100 22),Z5954,(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨(R u57 Z2086 57),Z6976,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3183⟩,⟨⟨(R u78 Z256 78),Z5299,(R u78 Z256 78),(R u78 Z256 78)⟩,⟨Z1317,Z6253,Z1317,Z1317⟩,⟨Z2600,(R Z7242 u28 28),Z2600,Z2600⟩,Z3563⟩,⟨⟨(R (R Z541 u79 79) u107 107),(R Z5469 u106 106),(R (R Z541 u79 79) u107 107),(R (R Z541 u79 79) u107 107)⟩,⟨Z1507,(R (R Z6498 u28 28) u31 31),Z1507,Z1507⟩,⟨(R u117 Z2742 117),(R Z7478 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3797⟩,⟨⟨Z864,(R Z5685 u109 109),Z864,Z864⟩,⟨(R u68 Z1854 68),Z6736,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u57 Z2918 57),(R Z7691 u28 28),(R u57 Z2918 57),(R u57 Z2918 57)⟩,Z4305⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4686,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1172,Z6038,Z1172,Z1172⟩,⟨Z2159,(R Z7026 u64 64),Z2159,Z2159⟩,(R (R (R Z3312 u96 96) u124 124) u127 127)⟩,⟨⟨(R u4 Z346 4),Z5334,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R (R Z1363 u28 28) u31 31),Z6326,(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨Z2649,(R (R Z7289 u64 64) u110 110),Z2649,Z2649⟩,Z3616⟩,⟨⟨(R u68 Z587 68),Z5504,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),Z6545,(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64)⟩,⟨(R u53 Z2759 53),(R Z7533 u31 31),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3854⟩,⟨⟨Z938,(R (R (R Z5760 u106 106) u107 107) u127 127),Z938,Z938⟩,⟨(R u117 (R u103 Z1913 103) 117),(R Z6805 u64 64),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u121 Z2938 121),(R (R Z7722 u28 28) u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩,Z4398⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4718 u127 127),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1218,Z6102,Z1218,Z1218⟩,⟨(R Z2319 u47 47),(R Z7117 u64 64),(R Z2319 u47 47),(R Z2319 u47 47)⟩,Z3372⟩,⟨⟨(R u1 Z389 1),(R Z5380 u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1390,(R Z6386 u110 110),Z1390,Z1390⟩,⟨(R u60 Z2683 60),(R Z7361 u64 64),(R u60 Z2683 60),(R u60 Z2683 60)⟩,Z3677⟩,⟨⟨(R u78 Z683 78),(R (R Z5550 u106 106) u127 127),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1735,(R Z6582 u31 31),Z1735,Z1735⟩,⟨(R u53 Z2819 53),(R Z7633 u28 28),(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3880⟩,⟨⟨(R u4 Z982 4),(R (R Z5790 u107 107) u109 109),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1972 u110 110),(R (R Z6838 u28 28) u64 64),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u57 Z2954 57),(R (R Z7765 u64 64) u110 110),(R u57 Z2954 57),(R u57 Z2954 57)⟩,Z4494⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z5249 u107 107),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u121 Z1270 121),(R Z6166 u64 64),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u112 Z2500 112),Z7190,(R u112 Z2500 112),(R u112 Z2500 112)⟩,Z3477⟩,⟨⟨Z440,(R Z5411 u127 127),Z440,Z440⟩,⟨Z1472,Z6454,Z1472,Z1472⟩,⟨(R u53 Z2723 53),Z7429,(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3733⟩,⟨⟨(R (R (R u15 Z728 15) u31 31) u47 47),(R Z5586 u127 127),(R (R (R u15 Z728 15) u31 31) u47 47),(R (R (R u15 Z728 15) u31 31) u47 47)⟩,⟨(R u103 Z1803 103),Z6654,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2894,(R Z7654 u31 31),Z2894,Z2894⟩,Z4239⟩,⟨⟨(R u53 Z1038 53),(R Z5830 u109 109),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u103 Z2026 103),(R Z6916 u64 64),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u60 Z3060 60),(R (R Z7839 u64 64) u110 110),(R u60 Z3060 60),(R u60 Z3060 60)⟩,(R Z4569 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4628 u109 109),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1135,(R Z5986 u28 28),Z1135,Z1135⟩,⟨(R u57 Z2100 57),(R (R Z6983 u28 28) u31 31),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3202⟩,⟨⟨Z281,(R Z5306 u127 127),Z281,Z281⟩,⟨Z1329,Z6274,Z1329,Z1329⟩,⟨Z2608,(R Z7253 u110 110),Z2608,Z2608⟩,Z3570⟩,⟨⟨(R u4 Z548 4),(R Z5477 u107 107),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u32 (R u22 Z1515 22) 32),(R (R Z6518 u28 28) u110 110),(R u32 (R u22 Z1515 22) 32),(R u32 (R u22 Z1515 22) 32)⟩,⟨(R u117 Z2747 117),(R Z7501 u28 28),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3823⟩,⟨⟨Z888,(R Z5697 u127 127),Z888,Z888⟩,⟨(R u68 Z1862 68),Z6758,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u57 Z2926 57),(R (R Z7696 u28 28) u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩,(R Z4310 u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4696,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1179,Z6054,Z1179,Z1179⟩,⟨(R Z2212 u47 47),(R Z7036 u64 64),(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3327⟩,⟨⟨(R u4 Z353 4),(R Z5353 u106 106),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1370,Z6342,Z1370,Z1370⟩,⟨Z2662,(R Z7303 u110 110),Z2662,Z2662⟩,Z3632⟩,⟨⟨Z599,(R Z5523 u107 107),Z599,Z599⟩,⟨(R u1 Z1663 1),Z6550,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 (R u22 Z2763 22) 53),(R Z7542 u110 110),(R u53 (R u22 Z2763 22) 53),(R u53 (R u22 Z2763 22) 53)⟩,Z3861⟩,⟨⟨Z954,(R (R Z5766 u106 106) u109 109),Z954,Z954⟩,⟨Z1935,Z6823,Z1935,Z1935⟩,⟨(R u121 Z2942 121),(R (R Z7732 u28 28) u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩,Z4416⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4732 u127 127),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R Z1233 u96 96),Z6114,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2354,(R Z7123 u28 28),Z2354,Z2354⟩,Z3380⟩,⟨⟨(R u1 Z398 1),(R Z5386 u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1422,Z6402,Z1422,Z1422⟩,⟨Z2698,Z7377,Z2698,Z2698⟩,Z3692⟩,⟨⟨(R u78 Z690 78),(R Z5557 u107 107),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R Z1760 u106 106),Z6602,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u117 Z2836 117),(R Z7638 u28 28),(R u117 Z2836 117),(R u117 Z2836 117)⟩,Z3884⟩,⟨⟨(R u68 Z1002 68),(R Z5802 u107 107),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z1976 u110 110),(R Z6850 u31 31),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u121 Z2979 121),(R (R Z7783 u31 31) u110 110),(R u121 Z2979 121),(R u121 Z2979 121)⟩,Z4507⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z5269 u106 106) u109 109),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u121 Z1277 121),Z6186,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7201 u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3498⟩,⟨⟨(R Z462 u14 14),(R Z5421 u106 106),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1485,Z6470,Z1485,Z1485⟩,⟨(R u53 Z2727 53),(R (R Z7435 u28 28) u31 31),(R u53 Z2727 53),(R u53 Z2727 53)⟩,Z3739⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R Z5667 u106 106),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R u4 Z1825 4),(R Z6670 u64 64),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2902,Z7661,Z2902,Z2902⟩,(R Z4250 u127 127)⟩,⟨⟨(R u117 Z1069 117),(R (R Z5837 u109 109) u127 127),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z2053 u39 39),(R Z6928 u110 110),(R Z2053 u39 39),(R Z2053 u39 39)⟩,(R (R u60 (R Z3078 u28 28) 60) u64 64),(R Z4582 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4591 u107 107) u109 109),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u22 Z1087 22),(R Z5859 u127 127),(R u22 Z1087 22),(R u22 Z1087 22)⟩,⟨(R u103 Z2059 103),(R Z6942 u110 110),(R u103 Z2059 103),(R u103 Z2059 103)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u65 Z213 65),(R Z5279 u107 107),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1305,Z6206,Z1305,Z1305⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7228,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3527⟩,⟨⟨Z493,(R Z5445 u107 107),Z493,Z493⟩,⟨Z1498,(R Z6478 u110 110),Z1498,Z1498⟩,⟨(R u53 Z2735 53),(R (R Z7443 u28 28) u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3776⟩,⟨⟨(R u1 Z819 1),(R Z5674 u107 107),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u4 Z1834 4),(R (R Z6697 u64 64) u110 110),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2907,(R Z7677 u64 64),Z2907,Z2907⟩,(R Z4282 u109 109)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4644 u109 109),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1158,Z6006,Z1158,Z1158⟩,⟨Z2145,(R (R Z6991 u28 28) u64 64),Z2145,Z2145⟩,(R Z3209 u110 110)⟩,⟨⟨(R Z328 u79 79),Z5321,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1336,Z6302,Z1336,Z1336⟩,⟨Z2622,Z7266,Z2622,Z2622⟩,Z3593⟩,⟨⟨(R u4 Z564 4),(R Z5486 u109 109),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u78 Z1545 78),(R (R Z6530 u28 28) u64 64),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u117 Z2752 117),(R Z7512 u28 28),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3830⟩,⟨⟨(R Z915 u86 86),(R Z5704 u127 127),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u53 Z1879 53),(R Z6784 u31 31),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u121 Z2931 121),(R (R (R Z7704 u28 28) u31 31) u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z4356⟩⟩,⟨⟨⟨(R u4 Z149 4),(R Z4707 u127 127),(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1189,Z6074,Z1189,Z1189⟩,⟨(R u60 Z2252 60),Z7083,(R u60 Z2252 60),(R u60 Z2252 60)⟩,Z3341⟩,⟨⟨(R u68 Z371 68),Z5359,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1376,Z6361,Z1376,Z1376⟩,⟨(R u60 Z2668 60),(R Z7342 u64 64),(R u60 Z2668 60),(R u60 Z2668 60)⟩,Z3642⟩,⟨⟨Z619,(R Z5531 u127 127),Z619,Z619⟩,⟨(R u65 Z1703 65),Z6562,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u117 Z2785 117),(R Z7574 u110 110),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3873⟩,⟨⟨Z966,(R (R Z5778 u106 106) u127 127),Z966,Z966⟩,⟨Z1948,(R Z6829 u28 28),Z1948,Z1948⟩,⟨(R u60 (R u57 Z2947 57) 60),(R Z7753 u64 64),(R u60 (R u57 Z2947 57) 60),(R u60 (R u57 Z2947 57) 60)⟩,(R Z4474 u106 106)⟩⟩,⟨⟨⟨(R u68 Z167 68),Z5206,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u57 Z1244 57),Z6132,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u112 (R u111 Z2487 111) 112),(R Z7166 u64 64),(R u112 (R u111 Z2487 111) 112),(R u112 (R u111 Z2487 111) 112)⟩,Z3417⟩,⟨⟨(R u65 Z422 65),(R Z5395 u109 109),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1444 u124 124),Z6430,(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨(R Z2714 u124 124),(R Z7400 u28 28),(R Z2714 u124 124),(R Z2714 u124 124)⟩,Z3713⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R (R Z5565 u109 109) u127 127),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1765,(R Z6626 u64 64),Z1765,Z1765⟩,⟨Z2865,Z7644,Z2865,Z2865⟩,Z4206⟩,⟨⟨(R u68 Z1012 68),(R Z5812 u107 107),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u103 Z2010 103),(R (R Z6880 u64 64) u110 110),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u60 (R u57 Z3003 57) 60),Z7798,(R u60 (R u57 Z3003 57) 60),(R u60 (R u57 Z3003 57) 60)⟩,(R Z4512 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4604 u107 107),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u22 Z1093 22),(R Z5868 u127 127),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z2072,(R Z6970 u64 64),Z2072,Z2072⟩,(R Z3180 u64 64)⟩,⟨⟨Z225,(R Z5290 u109 109),Z225,Z225⟩,⟨Z1313,Z6226,Z1313,Z1313⟩,⟨Z2582,(R Z7238 u28 28),Z2582,Z2582⟩,Z3534⟩,⟨⟨Z517,(R Z5453 u127 127),Z517,Z517⟩,⟨(R u32 (R u22 Z1502 22) 32),(R Z6494 u28 28),(R u32 (R u22 Z1502 22) 32),(R u32 (R u22 Z1502 22) 32)⟩,⟨(R u117 Z2739 117),(R (R Z7460 u31 31) u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3783⟩,⟨⟨(R u65 Z845 65),(R (R Z5679 u107 107) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1848 68),Z6719,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2911,(R (R Z7684 u64 64) u110 110),Z2911,Z2911⟩,Z4296⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4677,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1164,(R Z6026 u64 64),Z1164,Z1164⟩,⟨Z2151,(R (R Z7008 u31 31) u64 64),Z2151,Z2151⟩,(R (R (R Z3235 u31 31) u47 47) u64 64)⟩,⟨⟨(R u4 Z340 4),Z5328,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1340,(R Z6314 u31 31),Z1340,Z1340⟩,⟨Z2639,(R Z7282 u64 64),Z2639,Z2639⟩,Z3613⟩,⟨⟨(R u68 Z581 68),(R Z5498 u127 127),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R (R Z1603 u79 79) u96 96) u127 127),Z6538,(R (R (R Z1603 u79 79) u96 96) u127 127),(R (R (R Z1603 u79 79) u96 96) u127 127)⟩,⟨(R u53 Z2756 53),(R (R Z7521 u28 28) u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3837⟩,⟨⟨Z924,(R (R Z5756 u106 106) u107 107),Z924,Z924⟩,⟨(R u117 Z1903 117),(R Z6795 u28 28),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u121 Z2935 121),(R (R Z7711 u28 28) u64 64),(R u121 Z2935 121),(R u121 Z2935 121)⟩,Z4374⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4715,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u32 (R u22 Z1197 22) 32),Z6094,(R u32 (R u22 Z1197 22) 32),(R u32 (R u22 Z1197 22) 32)⟩,⟨(R (R (R Z2292 u106 106) u107 107) u124 124),(R Z7107 u28 28),(R (R (R Z2292 u106 106) u107 107) u124 124),(R (R (R Z2292 u106 106) u107 107) u124 124)⟩,Z3355⟩,⟨⟨(R u68 Z378 68),(R Z5376 u106 106),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1387,Z6380,Z1387,Z1387⟩,⟨(R u60 Z2677 60),(R (R Z7349 u28 28) u110 110),(R u60 Z2677 60),(R u60 Z2677 60)⟩,Z3651⟩,⟨⟨(R u78 Z679 78),(R Z5546 u106 106),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1726,(R Z6570 u31 31),Z1726,Z1726⟩,⟨(R u53 Z2808 53),(R (R Z7587 u28 28) u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3877⟩,⟨⟨(R u4 Z973 4),(R Z5784 u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1963,(R Z6833 u28 28),Z1963,Z1963⟩,⟨(R u57 Z2951 57),(R Z7759 u110 110),(R u57 Z2951 57),(R u57 Z2951 57)⟩,Z4489⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z5226 u107 107),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u57 Z1251 57),Z6150,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u112 Z2497 112),Z7182,(R u112 Z2497 112),(R u112 Z2497 112)⟩,Z3427⟩,⟨⟨(R u65 Z430 65),(R Z5407 u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1469 u31 31),(R Z6446 u64 64),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R Z2718 u124 124),(R Z7423 u28 28),(R Z2718 u124 124),(R Z2718 u124 124)⟩,Z3727⟩,⟨⟨(R u15 Z707 15),(R Z5580 u127 127),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R Z1788 u39 39),(R Z6638 u110 110),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R Z2883 u64 64),(R Z7648 u110 110),(R Z2883 u64 64),(R Z2883 u64 64)⟩,(R Z4220 u107 107)⟩,⟨⟨Z1023,(R Z5824 u109 109),Z1023,Z1023⟩,⟨(R u111 (R u103 Z2018 103) 111),Z6911,(R u111 (R u103 Z2018 103) 111),(R u111 (R u103 Z2018 103) 111)⟩,⟨(R u57 Z3015 57),(R (R Z7814 u64 64) u110 110),(R u57 Z3015 57),(R u57 Z3015 57)⟩,(R Z4566 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4619 u107 107) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u22 Z1101 22),Z5962,(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨(R u57 Z2089 57),(R Z6978 u110 110),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3195⟩,⟨⟨(R u78 Z263 78),(R Z5302 u127 127),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1326,Z6254,Z1326,Z1326⟩,⟨Z2601,(R Z7243 u28 28),Z2601,Z2601⟩,Z3564⟩,⟨⟨(R (R Z544 u79 79) u107 107),(R Z5471 u106 106),(R (R Z544 u79 79) u107 107),(R (R Z544 u79 79) u107 107)⟩,⟨(R u22 Z1509 22),(R Z6502 u28 28),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u117 Z2743 117),(R Z7482 u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3801⟩,⟨⟨(R u22 Z875 22),(R (R Z5686 u109 109) u127 127),(R u22 Z875 22),(R u22 Z875 22)⟩,⟨(R u68 Z1857 68),(R Z6737 u28 28),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u57 Z2920 57),(R Z7692 u28 28),(R u57 Z2920 57),(R u57 Z2920 57)⟩,Z4306⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4688,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1175,Z6042,Z1175,Z1175⟩,⟨Z2161,Z7029,Z2161,Z2161⟩,Z3317⟩,⟨⟨(R u4 Z347 4),Z5336,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R (R Z1364 u28 28) u31 31),Z6330,(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨Z2659,Z7295,Z2659,Z2659⟩,Z3617⟩,⟨⟨(R u68 Z589 68),(R Z5505 u127 127),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R u32 (R (R Z1629 u28 28) u31 31) 32) u64 64),Z6546,(R (R u32 (R (R Z1629 u28 28) u31 31) 32) u64 64),(R (R u32 (R (R Z1629 u28 28) u31 31) 32) u64 64)⟩,⟨(R u53 (R u22 Z2760 22) 53),(R (R Z7535 u31 31) u110 110),(R u53 (R u22 Z2760 22) 53),(R u53 (R u22 Z2760 22) 53)⟩,Z3858⟩,⟨⟨Z940,(R (R Z5762 u106 106) u109 109),Z940,Z940⟩,⟨Z1924,(R Z6818 u28 28),Z1924,Z1924⟩,⟨(R u121 Z2939 121),(R (R Z7723 u28 28) u110 110),(R u121 Z2939 121),(R u121 Z2939 121)⟩,Z4405⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4719 u127 127),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R (R Z1229 u86 86) u96 96),Z6104,(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨Z2320,(R Z7118 u28 28),Z2320,Z2320⟩,Z3373⟩,⟨⟨(R u1 Z392 1),(R (R Z5381 u106 106) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1391,(R Z6388 u110 110),Z1391,Z1391⟩,⟨(R u60 Z2684 60),(R (R Z7366 u31 31) u110 110),(R u60 Z2684 60),(R u60 Z2684 60)⟩,Z3689⟩,⟨⟨(R u78 Z684 78),(R (R Z5551 u107 107) u109 109),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1736,(R (R Z6588 u31 31) u110 110),Z1736,Z1736⟩,⟨(R u53 Z2821 53),(R (R Z7634 u28 28) u31 31),(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3881⟩,⟨⟨(R u4 Z986 4),(R (R Z5792 u107 107) u109 109),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1973,(R Z6844 u110 110),Z1973,Z1973⟩,⟨(R u57 Z2955 57),(R Z7768 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩,Z4496⟩⟩,⟨⟨⟨(R u1 Z176 1),Z5256,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u121 Z1271 121),Z6170,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u112 (R Z2506 u110 110) 112),(R Z7191 u28 28),(R u112 (R Z2506 u110 110) 112),(R u112 (R Z2506 u110 110) 112)⟩,Z3488⟩,⟨⟨Z450,Z5413,Z450,Z450⟩,⟨(R Z1473 u31 31),Z6456,(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨(R u53 Z2724 53),(R Z7430 u110 110),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3735⟩,⟨⟨(R (R (R u15 Z729 15) u31 31) u47 47),(R (R Z5663 u106 106) u107 107),(R (R (R u15 Z729 15) u31 31) u47 47),(R (R (R u15 Z729 15) u31 31) u47 47)⟩,⟨(R Z1815 u107 107),Z6656,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2896,(R Z7655 u31 31),Z2896,Z2896⟩,Z4240⟩,⟨⟨(R u117 Z1062 117),(R (R Z5831 u109 109) u127 127),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2030,Z6920,Z2030,Z2030⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z7844 u110 110),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩,(R Z4571 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4632 u109 109),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1148,Z5989,Z1148,Z1148⟩,⟨(R (R (R Z2131 u106 106) u107 107) u109 109),(R Z6984 u28 28),(R (R (R Z2131 u106 106) u107 107) u109 109),(R (R (R Z2131 u106 106) u107 107) u109 109)⟩,(R Z3205 u110 110)⟩,⟨⟨(R u15 Z289 15),Z5308,(R u15 Z289 15),(R u15 Z289 15)⟩,⟨Z1330,(R Z6278 u110 110),Z1330,Z1330⟩,⟨Z2609,(R Z7256 u64 64),Z2609,Z2609⟩,Z3574⟩,⟨⟨(R u4 Z551 4),(R Z5479 u107 107),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u22 Z1518 22),(R (R Z6519 u28 28) u110 110),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u117 Z2748 117),Z7502,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3826⟩,⟨⟨Z899,Z5698,Z899,Z899⟩,⟨(R u68 Z1863 68),(R Z6760 u110 110),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u57 Z2927 57),(R (R Z7699 u28 28) u31 31),(R u57 Z2927 57),(R u57 Z2927 57)⟩,(R Z4312 u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4702,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1181,(R Z6058 u28 28),Z1181,Z1181⟩,⟨(R Z2215 u47 47),Z7041,(R Z2215 u47 47),(R Z2215 u47 47)⟩,Z3331⟩,⟨⟨(R u68 Z361 68),(R Z5354 u107 107),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1372,(R Z6346 u64 64),Z1372,Z1372⟩,⟨Z2663,(R Z7306 u64 64),Z2663,Z2663⟩,Z3633⟩,⟨⟨(R u15 Z612 15),(R Z5524 u109 109),(R u15 Z612 15),(R u15 Z612 15)⟩,⟨(R u65 Z1689 65),(R Z6553 u110 110),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u117 Z2780 117),(R Z7553 u110 110),(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3862⟩,⟨⟨Z956,(R (R (R Z5767 u106 106) u109 109) u127 127),Z956,Z956⟩,⟨Z1937,Z6824,Z1937,Z1937⟩,⟨(R u121 Z2943 121),(R (R Z7737 u31 31) u110 110),(R u121 Z2943 121),(R u121 Z2943 121)⟩,(R Z4417 u127 127)⟩⟩,⟨⟨⟨(R u68 Z163 68),Z5196,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R (R Z1234 u86 86) u96 96),Z6122,(R (R Z1234 u86 86) u96 96),(R (R Z1234 u86 86) u96 96)⟩,⟨Z2356,(R (R Z7124 u28 28) u110 110),Z2356,Z2356⟩,Z3385⟩,⟨⟨(R u1 Z404 1),(R (R Z5389 u107 107) u127 127),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1423,(R Z6406 u28 28),Z1423,Z1423⟩,⟨Z2699,(R Z7379 u110 110),Z2699,Z2699⟩,Z3696⟩,⟨⟨(R u78 Z692 78),(R (R Z5558 u107 107) u127 127),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1761,Z6606,Z1761,Z1761⟩,⟨(R u117 (R u103 Z2844 103) 117),(R (R Z7639 u28 28) u110 110),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩,Z3885⟩,⟨⟨(R u68 Z1004 68),(R Z5803 u107 107),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u111 (R u103 Z2005 103) 111),(R (R Z6852 u31 31) u110 110),(R u111 (R u103 Z2005 103) 111),(R u111 (R u103 Z2005 103) 111)⟩,⟨(R u121 Z2981 121),(R (R Z7786 u31 31) u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩,Z4508⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z5271 u106 106),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u121 Z1279 121),Z6193,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7216 u28 28),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3500⟩,⟨⟨Z464,Z5425,Z464,Z464⟩,⟨Z1487,Z6472,Z1487,Z1487⟩,⟨(R u53 Z2728 53),(R Z7436 u28 28),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3741⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R Z5668 u106 106),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R u4 Z1827 4),(R Z6674 u110 110),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2903,(R Z7663 u110 110),Z2903,Z2903⟩,(R Z4251 u127 127)⟩,⟨⟨(R Z1070 u86 86),Z5853,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R (R Z2054 u39 39) u48 48),(R Z6931 u64 64),(R (R Z2054 u39 39) u48 48),(R (R Z2054 u39 39) u48 48)⟩,(R u57 (R u53 Z3110 53) 57),(R Z4584 u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27102 ok27102)
