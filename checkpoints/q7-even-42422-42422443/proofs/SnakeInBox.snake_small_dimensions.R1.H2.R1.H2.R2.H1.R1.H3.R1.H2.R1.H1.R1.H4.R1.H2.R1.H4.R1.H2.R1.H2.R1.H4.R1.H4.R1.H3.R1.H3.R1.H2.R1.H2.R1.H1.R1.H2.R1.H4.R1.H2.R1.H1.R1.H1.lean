import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1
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
private def s33211 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3227943) (lf 90117) (lf 90117)) (node (lf 10805829785) (lf 139648580960334) (lf 10805829785) (lf 10805829785)) (node (lf 1441185969645944864) (lf 1022408385615937568) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 57731273498665) (lf 990910675612794906) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1646737) (lf 3408225) (lf 1646737) (lf 1646737)) (node (lf 1400875) (lf 8855446060660679245876) (lf 1400875) (lf 1400875)) (node (lf 1495254455082893324) (lf 140754334220348) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 8523735087) (lf 1044956070835716132) (lf 8523735087) (lf 8523735087))) (node (node (lf 14161207443) (lf 102263641554990) (lf 14161207443) (lf 14161207443)) (node (lf 93091568025198314593337364) (lf 138553095569484) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6510288921) (lf 7305793435686459179020) (lf 6510288921) (lf 6510288921)) (node (lf 8523800631) (lf 1153043562746331192) (lf 8523800631) (lf 8523800631))) (node (node (lf 102815008776339) (lf 1026943869403299936) (lf 102815008776339) (lf 102815008776339)) (node (lf 1531963) (lf 1022398488668962828) (lf 1531963) (lf 1531963)) (node (lf 53332690018337) (lf 8560027921910960783380) (lf 53332690018337) (lf 53332690018337)) (lf 9445881521099197104318))) (node (node (node (lf 1204359) (lf 3473719) (lf 1204359) (lf 1204359)) (node (lf 55528894308389) (lf 138553901432934) (lf 55528894308389) (lf 55528894308389)) (node (lf 125907571876035) (lf 1022420480512458788) (lf 125907571876035) (lf 125907571876035)) (node (lf 16175145129) (lf 8191147090228696973344) (lf 16175145129) (lf 16175145129))) (node (node (lf 13624270987) (lf 3309929) (lf 13624270987) (lf 13624270987)) (node (lf 11879620749) (lf 9371909859828724056118) (lf 11879620749) (lf 11879620749)) (node (lf 712787) (lf 124809335324742) (lf 712787) (lf 712787)) (node (lf 141303419363505) (lf 1153025969352065062) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 84023517546404981246148614) (lf 1026919680013271092) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9002857885867424759972) (lf 1144034160575987790) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122610379350227) (lf 6493974567954688507918) (lf 122610379350227) (lf 122610379350227)) (node (lf 17249001657) (lf 1153040264479834172) (lf 17249001657) (lf 17249001657))) (node (node (lf 14832328845) (lf 1080990361923141637) (lf 14832328845) (lf 14832328845)) (node (lf 9224227824150620029082) (lf 1022439170599796748) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 141302345474265) (lf 990899680093700116) (lf 141302345474265) (lf 141302345474265)) (lf 3326211))) (node (node (node (lf 1220741) (lf 3547567) (lf 1220741) (lf 1220741)) (node (lf 56628540203047) (lf 117653516156974) (lf 56628540203047) (lf 56628540203047)) (node (lf 963880284776317062) (lf 1022435873809694758) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1941731) (lf 1153024869437767712) (lf 1941731) (lf 1941731))) (node (node (lf 711647915559436422) (lf 3539315) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 34637904994319) (lf 1035930175722340410) (lf 34637904994319) (lf 34637904994319)) (node (lf 52232775721031) (lf 5903597691702104670220) (lf 52232775721031) (lf 52232775721031)) (node (lf 811059) (lf 7969840213335401267248) (lf 811059) (lf 811059))) (node (node (lf 2214797335) (lf 1008908580172857402) (lf 2214797335) (lf 2214797335)) (node (lf 105015777091751) (lf 8486529212276024311894) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101305051) (lf 1153022669206519822) (lf 15101305051) (lf 15101305051)) (node (lf 1153056760913395896) (lf 1153049060707205182) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 990895282450497676) (lf 100066161770542) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 4228341815) (lf 1022405086275698708) (lf 4228341815) (lf 4228341815)) (node (lf 1876069) (lf 990888685111476246) (lf 1876069) (lf 1876069)) (lf 3260685))) (node (node (node (lf 598033) (lf 3473749) (lf 598033) (lf 598033)) (node (lf 3288670245) (lf 138553900974126) (lf 3288670245) (lf 3288670245)) (node (lf 1646789) (lf 1022424879901212728) (lf 1646789) (lf 1646789)) (node (lf 7315693645) (lf 7231871364596804927524) (lf 7315693645) (lf 7315693645))) (node (node (lf 10805715085) (lf 10604306478) (lf 10805715085) (lf 10805715085)) (node (lf 12282405043) (lf 9371981919621785370682) (lf 12282405043) (lf 12282405043)) (node (lf 122609976631495) (lf 6125057699778824273932) (lf 122609976631495) (lf 122609976631495)) (node (lf 1859763) (lf 1044956071641022512) (lf 1859763) (lf 1859763))) (node (node (lf 12416458905) (lf 16912072709) (lf 12416458905) (lf 12416458905)) (node (lf 9076653869361651826838) (lf 8855473106447699329120) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 140202833862875) (lf 6789077440436839301140) (lf 140202833862875) (lf 140202833862875)) (node (lf 9445872513899808129212) (lf 1153049061244076102) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 122606218076303) (lf 102265185206330) (lf 122606218076303) (lf 122606218076303)) (node (lf 1144019321196298398) (lf 1022407285433204758) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 65427989127207) (lf 1044956069896192022) (lf 65427989127207) (lf 65427989127207)) (lf 3293463)))) (node (node (node (node (lf 548871) (lf 3359023) (lf 548871) (lf 548871)) (node (lf 15100813457) (lf 138552827691094) (lf 15100813457) (lf 15100813457)) (node (lf 13356277955) (lf 1022420480244023328) (lf 13356277955) (lf 13356277955)) (node (lf 13282160193960214593576) (lf 1153043560733065242) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 7379454317793767374980) (lf 3514795) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 3959775243) (lf 9371972909123995729972) (lf 3959775243) (lf 3959775243)) (node (lf 52232104501263) (lf 1022439173955239998) (lf 52232104501263) (lf 52232104501263)) (node (lf 17114718439) (lf 990888686185218086) (lf 17114718439) (lf 17114718439))) (node (node (lf 1220629) (lf 119855827861550) (lf 1220629) (lf 1220629)) (node (lf 101716973740181) (lf 138553766740044) (lf 101716973740181) (lf 101716973740181)) (node (lf 123709622509721) (lf 8560262104693537964044) (lf 123709622509721) (lf 123709622509721)) (node (lf 2089207) (lf 990896384243122236) (lf 2089207) (lf 2089207))) (node (node (lf 120409073901723) (lf 138553498574944) (lf 120409073901723) (lf 120409073901723)) (node (lf 34638576115739) (lf 1022407284762116108) (lf 34638576115739) (lf 34638576115739)) (node (lf 193520556818464) (lf 1153018271562596372) (lf 193520556818464) (lf 193520556818464)) (lf 141304359002337))) (node (node (node (lf 1335435) (lf 3309881) (lf 1335435) (lf 1335435)) (node (lf 10773348927599102173188) (lf 138550545121326) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 125357748953220) (lf 1022435873675477028) (lf 125357748953220) (lf 125357748953220)) (node (lf 1007725) (lf 7010591498306157215776) (lf 1007725) (lf 1007725))) (node (node (lf 1155085) (lf 3506539) (lf 1155085) (lf 1155085)) (node (lf 15906250893) (lf 9371954895824997842998) (lf 15906250893) (lf 15906250893)) (node (lf 14698602707) (lf 140754334302278) (lf 14698602707) (lf 14698602707)) (node (lf 132507057856689) (lf 140752253665318) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 118208171548823) (lf 138550545121285) (lf 118208171548823) (lf 118208171548823)) (node (lf 9002857885867424645268) (lf 1035953265466703950) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 121510733439131) (lf 990879888481452046) (lf 121510733439131) (lf 121510733439131)) (node (lf 17248985321) (lf 1153049060572987452) (lf 17248985321) (lf 17248985321))) (node (node (lf 14832378005) (lf 1144040757645852677) (lf 14832378005) (lf 14832378005)) (node (lf 1548349) (lf 1022405085873045518) (lf 1548349) (lf 1548349)) (node (lf 141302345474209) (lf 140752253517844) (lf 141302345474209) (lf 141302345474209)) (lf 3514795))) (node (node (node (lf 188423) (lf 3342663) (lf 188423) (lf 188423)) (node (lf 127005875314855) (lf 131948912164910) (lf 127005875314855) (lf 127005875314855)) (node (lf 1035945575395639430) (lf 1022418282294476848) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1958115) (lf 990896382364074016) (lf 1958115) (lf 1958115))) (node (node (lf 86871016292486) (lf 3219847) (lf 86871016292486) (lf 86871016292486)) (node (lf 91277957943849737030778894) (lf 8855401027962940342330) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 52232641372183) (lf 5903624713299868942348) (lf 52232641372183) (lf 52232641372183)) (node (lf 2056437) (lf 1153024870511509552) (lf 2056437) (lf 2056437))) (node (node (lf 3825410069) (lf 1144016568994218042) (lf 3825410069) (lf 3825410069)) (node (lf 135802102669479) (lf 1135039061854912598) (lf 135802102669479) (lf 135802102669479)) (node (lf 1826911) (lf 990896381156114446) (lf 1826911) (lf 1826911)) (node (lf 1040507) (lf 1153040265016705092) (lf 1040507) (lf 1040507))) (node (node (lf 105014166282395) (lf 126454441230382) (lf 105014166282395) (lf 105014166282395)) (node (lf 8523341879) (lf 1022420479438716948) (lf 8523341879) (lf 8523341879)) (node (lf 107598678076773038304280644) (lf 7305757412386998288406) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3244303))) (node (node (node (lf 79791760605869320014184452) (lf 3178841) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 7046832169) (lf 1135007173735530548) (lf 7046832169) (lf 7046832169)) (node (lf 1908937) (lf 140752723574840) (lf 1908937) (lf 1908937)) (node (lf 16980484325) (lf 1153018272636338212) (lf 16980484325) (lf 16980484325))) (node (node (lf 1319057) (lf 10604306510) (lf 1319057) (lf 1319057)) (node (lf 12550856883) (lf 117653516173388) (lf 12550856883) (lf 12550856883)) (node (lf 122609976533143) (lf 6936768482219049484300) (lf 122609976533143) (lf 122609976533143)) (node (lf 958565) (lf 7010609525898806263864) (lf 958565) (lf 958565))) (node (node (lf 1269787) (lf 1026938371845161046) (lf 1269787) (lf 1269787)) (node (lf 3825655849) (lf 9372026976508780085344) (lf 3825655849) (lf 3825655849)) (node (lf 140202833862815) (lf 6789122476433113088020) (lf 140202833862815) (lf 140202833862815)) (node (lf 14093884496544902529118) (lf 140752388325470) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 122608365592727) (lf 1035930179480633402) (lf 122608365592727) (lf 122608365592727)) (node (lf 4228358193) (lf 1022424877619511318) (lf 4228358193) (lf 4228358193)) (node (lf 108203214782563297027211302) (lf 990879889286758426) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3244315)))) (node (node (node (node (lf 286739) (lf 3522863) (lf 286739) (lf 286739)) (node (lf 11208532131) (lf 1144034162723766362) (lf 11208532131) (lf 11208532131)) (node (lf 14161600707) (lf 1022425977802244128) (lf 14161600707) (lf 14161600707)) (node (lf 132506789404873) (lf 6936723457217891975200) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 5033271307) (lf 3457381) (lf 5033271307) (lf 5033271307)) (node (lf 12550758563) (lf 8486340043499488362550) (lf 12550758563) (lf 12550758563)) (node (lf 16175079569) (lf 1022425980218163268) (lf 16175079569) (lf 16175079569)) (node (lf 13577312605488510992432) (lf 7010591501604692099110) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10268876947) (lf 131950321729582) (lf 10268876947) (lf 10268876947)) (node (lf 103916265447589) (lf 1144046255204073548) (lf 103916265447589) (lf 103916265447589)) (node (lf 15101272217) (lf 7231790287708884205582) (lf 15101272217) (lf 15101272217)) (node (lf 17114783975) (lf 990899682778054716) (lf 17114783975) (lf 17114783975))) (node (node (lf 10805797013) (lf 1035953267547095140) (lf 10805797013) (lf 10805797013)) (node (lf 94905178124558541550600218) (lf 1022418279878557708) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 123710025212065) (lf 7231970434992514236436) (lf 123710025212065) (lf 123710025212065)) (lf 17249050865))) (node (node (node (lf 1597603) (lf 3473723) (lf 1597603) (lf 1597603)) (node (lf 12148088997) (lf 1144014369366392878) (lf 12148088997) (lf 12148088997)) (node (lf 56630151012419) (lf 140754334023716) (lf 56630151012419) (lf 56630151012419)) (node (lf 1007727) (lf 1153022670414479392) (lf 1007727) (lf 1007727))) (node (node (lf 1207006482650996740) (lf 3441009) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 1062952877965000868) (lf 1135033562149208118) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 14698569875) (lf 140752723837016) (lf 14698569875) (lf 14698569875)) (node (lf 141303419314353) (lf 7231952435987167510576) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 118209782145171) (lf 1035927978779656246) (lf 118209782145171) (lf 118209782145171)) (node (lf 31339772698647) (lf 138554572144718) (lf 31339772698647) (lf 31339772698647)) (node (lf 122610245001371) (lf 990883187016384526) (lf 122610245001371) (lf 122610245001371)) (node (lf 16443580601) (lf 1153029269497610302) (lf 16443580601) (lf 16443580601))) (node (node (lf 12684796045) (lf 138554572316784) (lf 12684796045) (lf 12684796045)) (node (lf 1548475) (lf 1022418280012775438) (lf 1548475) (lf 1548475)) (node (lf 17248821409) (lf 6936696430122569564182) (lf 17248821409) (lf 17248821409)) (lf 3211529))) (node (node (node (lf 1237127) (lf 3490125) (lf 1237127) (lf 1237127)) (node (lf 8486322021408760414342) (lf 1144031961552699438) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7047028807) (lf 1022435874480783408) (lf 7047028807) (lf 7047028807)) (node (lf 1859787) (lf 7969876233336327274528) (lf 1859787) (lf 1859787))) (node (node (lf 3288473615) (lf 3408255) (lf 3288473615) (lf 3288473615)) (node (lf 11216124826914795094032) (lf 8486511182484352008250) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 122610110882003) (lf 7231817308207136849932) (lf 122610110882003) (lf 122610110882003)) (node (lf 2056439) (lf 990899681972748336) (lf 2056439) (lf 2056439))) (node (node (lf 5973155865) (lf 16912056325) (lf 5973155865) (lf 5973155865)) (node (lf 100617327796375) (lf 1135030266030194778) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332690001999) (lf 1153029266276384782) (lf 53332690001999) (lf 53332690001999)) (node (lf 2089211) (lf 1153043563551637572) (lf 2089211) (lf 2089211))) (node (node (lf 122606352326807) (lf 963869286907691060) (lf 122606352326807) (lf 122606352326807)) (node (lf 69823216705583) (lf 1022435872601735188) (lf 69823216705583) (lf 69823216705583)) (node (lf 107598678076771388835266596) (lf 1153024868766679062) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3195157))) (node (node (node (lf 1384583) (lf 3359067) (lf 1384583) (lf 1384583)) (node (lf 12416524455) (lf 963869282075770932) (lf 12416524455) (lf 12416524455)) (node (lf 6107537483) (lf 1022424880169648188) (lf 6107537483) (lf 6107537483)) (node (lf 7584211047) (lf 1153022670682914852) (lf 7584211047) (lf 7584211047))) (node (node (lf 1812111379) (lf 131951999623280) (lf 1812111379) (lf 1812111379)) (node (lf 12550824083) (lf 981902372551442508) (lf 12550824083) (lf 12550824083)) (node (lf 8191327264458147414166) (lf 8560117989505461846028) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2007269) (lf 7231979461982978293816) (lf 2007269) (lf 2007269))) (node (node (lf 10671579275) (lf 138552827101189) (lf 10671579275) (lf 10671579275)) (node (lf 101717107974313) (lf 1135039062794436708) (lf 101717107974313) (lf 101717107974313)) (node (lf 140202699579551) (lf 7969714097152671875092) (lf 140202699579551) (lf 140202699579551)) (lf 115457101795695841518534718)) (node (node (lf 8191210140627843104918) (lf 117658348077132) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4228259873) (lf 1022439171270885398) (lf 4228259873) (lf 4228259873)) (node (lf 135805189808295) (lf 8191183115727181119514) (lf 135805189808295) (lf 135805189808295)) (lf 3244321)))) (node (node (node (node (lf 1204357) (lf 3424565) (lf 1204357) (lf 1204357)) (node (lf 12013887651) (lf 138553498779744) (lf 12013887651) (lf 12013887651)) (node (lf 6778560579) (lf 140752723378208) (lf 6778560579) (lf 6778560579)) (node (lf 16175145189) (lf 6936768493214165762080) (lf 16175145189) (lf 16175145189))) (node (node (lf 11476770955) (lf 3424615) (lf 11476770955) (lf 11476770955)) (node (lf 11879669901) (lf 138550679535670) (lf 11879669901) (lf 11879669901)) (node (lf 16107962512) (lf 1044959921273897028) (lf 16107962512) (lf 16107962512)) (node (lf 141303419363561) (lf 990895283255083046) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1237015) (lf 139647037456430) (lf 1237015) (lf 1237015)) (node (lf 134702591025301) (lf 138552827101262) (lf 134702591025301) (lf 134702591025301)) (node (lf 12765696389844703002650) (lf 7305586271203111387150) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 16577781943) (lf 8191246184813662093372) (lf 16577781943) (lf 16577781943))) (node (node (lf 10403094669) (lf 138553767026788) (lf 10403094669) (lf 10403094669)) (node (lf 103916399648923) (lf 882782501033508876) (lf 103916399648923) (lf 103916399648923)) (node (lf 17248821471) (lf 7231979442191768993812) (lf 17248821471) (lf 17248821471)) (lf 1157564759124345056))) (node (node (node (lf 172037) (lf 3375425) (lf 172037) (lf 172037)) (node (lf 1368103) (lf 1008908577555300398) (lf 1368103) (lf 1368103)) (node (lf 98531217821732469624815622) (lf 1130506871703568422) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 811051) (lf 7969840204539308245024) (lf 811051) (lf 811051))) (node (node (lf 9961448974183116652550) (lf 3391859) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1062952877964951692) (lf 963872580610654266) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 1531287650886631492) (lf 17181728988) (lf 1531287650886631492) (lf 1531287650886631492)) (node (lf 958563) (lf 1153022671488221232) (lf 958563) (lf 958563))) (node (node (lf 7896026202252887867526) (lf 1144014369970962486) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 93696104730988573316399126) (lf 9371927891819419615318) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9224371956933029609626) (lf 990888684574605326) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 17248755897) (lf 1153040264614051902) (lf 17248755897) (lf 17248755897))) (node (node (lf 846764701211852940) (lf 139654889193477) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 16980091061) (lf 1022439170734014478) (lf 16980091061) (lf 16980091061)) (node (lf 1876195) (lf 1153009475603660822) (lf 1876195) (lf 1876195)) (lf 3326217))) (node (node (node (lf 204807) (lf 3457359) (lf 204807) (lf 204807)) (node (lf 2751782949) (lf 1144037459110920238) (lf 2751782949) (lf 2751782949)) (node (lf 13490512069) (lf 140752723509296) (lf 13490512069) (lf 13490512069)) (node (lf 9224444023323630321834) (lf 999920074293493792) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 9731956877) (lf 3539327) (lf 9731956877) (lf 9731956877)) (node (lf 1466419) (lf 8486529196882861523002) (lf 1466419) (lf 1466419)) (node (lf 135804653084887) (lf 7231844329804901122060) (lf 135804653084887) (lf 135804653084887)) (node (lf 2056419) (lf 1153030368069730352) (lf 2056419) (lf 2056419))) (node (node (lf 14563877015) (lf 123154362794062) (lf 14563877015) (lf 14563877015)) (node (lf 7010591510958326464662) (lf 1135039062123348058) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 69825364451415) (lf 140752253468686) (lf 69825364451415) (lf 69825364451415)) (node (lf 139104664395965) (lf 1153040265150922822) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 87421577519247) (lf 1144013272002838580) (lf 87421577519247) (lf 87421577519247)) (node (lf 140200551866527) (lf 1044916485665652756) (lf 140200551866527) (lf 140200551866527)) (node (lf 9003074085041039229092) (lf 7969885235038023893014) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3162391))) (node (node (node (lf 1384581) (lf 3490139) (lf 1384581) (lf 1384581)) (node (lf 15637749925) (lf 1144013269854961716) (lf 15637749925) (lf 15637749925)) (node (lf 119860392116362) (lf 124809335242812) (lf 119860392116362) (lf 119860392116362)) (node (lf 8523735143) (lf 7305793448880598712356) (lf 8523735143) (lf 8523735143))) (node (node (lf 12013707411) (lf 16912728199) (lf 12013707411) (lf 12013707411)) (node (lf 33538930286613) (lf 1080981565829988428) (lf 33538930286613) (lf 33538930286613)) (node (lf 9076798001593970114710) (lf 1153024868095590412) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16443547829) (lf 1153029269094957112) (lf 16443547829) (lf 16443547829))) (node (node (lf 14698111123) (lf 1035947767908483077) (lf 14698111123) (lf 14698111123)) (node (lf 12416639129) (lf 1144052859253276774) (lf 12416639129) (lf 12416639129)) (node (lf 1144037465621479582) (lf 6125057704176870785044) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 140203773386943)) (node (node (lf 1318945) (lf 119857371365454) (lf 1318945) (lf 1318945)) (node (lf 3825606689) (lf 1022405086678351898) (lf 3825606689) (lf 3825606689)) (node (lf 9076870067985174806694) (lf 1153025968546758682) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3227941))))) (node (node (node (node (node (lf 90119) (lf 3260711) (lf 90119) (lf 90119)) (node (lf 10805829777) (lf 981902377114878038) (lf 10805829777) (lf 10805829777)) (node (lf 1441185969377509408) (lf 1022413883174158368) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 13282160193960349040680) (lf 1153040262198132762) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 1384601) (lf 3440993) (lf 1384601) (lf 1384601)) (node (lf 3959808043) (lf 1135030263480057908) (lf 3959808043) (lf 3959808043)) (node (lf 12249124496039062568972) (lf 1022424880303865918) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7449731119) (lf 6789194543922755797030) (lf 7449731119) (lf 7449731119))) (node (node (lf 12013756563) (lf 8926101550) (lf 12013756563) (lf 12013756563)) (node (lf 93091568007182266614972436) (lf 1080987063388209228) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 12691792317210438467608) (lf 990899679556829196) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 7986798679) (lf 1153049060304551992) (lf 7986798679) (lf 7986798679))) (node (node (lf 120407194820755) (lf 1035951066443415557) (lf 120407194820755) (lf 120407194820755)) (node (lf 34638710399003) (lf 1022399588180606988) (lf 34638710399003) (lf 34638710399003)) (node (lf 193520556818520) (lf 1153012774004375572) (lf 193520556818520) (lf 193520556818520)) (lf 9408965512754617893054))) (node (node (node (lf 1335431) (lf 3522871) (lf 1335431) (lf 1335431)) (node (lf 10773132748219717271556) (lf 138554572521584) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 109964384813188) (lf 1022421580024102948) (lf 109964384813188) (lf 109964384813188)) (node (lf 8855486620552901755048) (lf 8560081971703559094304) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 11476885643) (lf 3359083) (lf 11476885643) (lf 11476885643)) (node (lf 15906250917) (lf 1135026965079343158) (lf 15906250917) (lf 15906250917)) (node (lf 745555) (lf 1022439174492110918) (lf 745555) (lf 745555)) (node (lf 16175194289) (lf 7305793449980110340134) (lf 16175194289) (lf 16175194289))) (node (node (lf 100615582834835) (lf 1026919677798285319) (lf 100615582834835) (lf 100615582834835)) (node (lf 9002857885867424759956) (lf 1080987063388209230) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122610379350219) (lf 6936696425724523053070) (lf 122610379350219) (lf 122610379350219)) (node (lf 16577798361) (lf 999920076172542012) (lf 16577798361) (lf 16577798361))) (node (node (lf 14832607387) (lf 138553900974085) (lf 14832607387) (lf 14832607387)) (node (lf 9224227824150619963546) (lf 1044959917515800588) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 123709890961569) (lf 8560172037099036901396) (lf 123709890961569) (lf 123709890961569)) (lf 3416479))) (node (node (node (lf 1351813) (lf 3162439) (lf 1351813) (lf 1351813)) (node (lf 88858040197222780681601030) (lf 16912056366) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1035937878814244998) (lf 1044959919260631078) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 2056429) (lf 7231979448788838760480) (lf 2056429) (lf 2056429))) (node (node (lf 711647915559436422) (lf 3252619) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 34637770711055) (lf 1080966172667134010) (lf 34637770711055) (lf 34637770711055)) (node (lf 65427317923927) (lf 6493893502061884063756) (lf 65427317923927) (lf 65427317923927)) (node (lf 679987) (lf 990895283926171696) (lf 679987) (lf 679987))) (node (node (lf 3825410071) (lf 138550947823621) (lf 3825410071) (lf 3825410071)) (node (lf 105015777091735) (lf 1135032464785047638) (lf 105015777091735) (lf 105015777091735)) (node (lf 16980353243) (lf 7010609502809062080526) (lf 16980353243) (lf 16980353243)) (node (lf 1108019664322756792) (lf 990900782826569796) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 990895282853150860) (lf 102265185058862) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 4228341807) (lf 1022407285298987028) (lf 4228341807) (lf 4228341807)) (node (lf 59930430971941) (lf 1153018271696814102) (lf 59930430971941) (lf 59930430971941)) (lf 3293453))) (node (node (node (lf 335897) (lf 3359063) (lf 335897) (lf 335897)) (node (lf 3825541157) (lf 138554572144686) (lf 3825541157) (lf 3825541157)) (node (lf 14564270277) (lf 1022425979412856888) (lf 14564270277) (lf 14564270277)) (node (lf 16175177957) (lf 7305658340891777351716) (lf 16175177957) (lf 16175177957))) (node (node (lf 11879456909) (lf 98966650806324) (lf 11879456909) (lf 11879456909)) (node (lf 12550840499) (lf 1135039059975864378) (lf 12550840499) (lf 12550840499)) (node (lf 122609976631447) (lf 7231862344203410636812) (lf 122609976631447) (lf 122609976631447)) (node (lf 1728691) (lf 140752253747248) (lf 1728691) (lf 1728691))) (node (node (lf 14563942553) (lf 16912523342) (lf 14563942553) (lf 14563942553)) (node (lf 9076653868811560468630) (lf 1135033564967780448) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123710025195679) (lf 7969669061156398088212) (lf 123710025195679) (lf 123710025195679)) (node (lf 9335178535360133824700) (lf 999920078051590232) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 122608365592731) (lf 963872585442574394) (lf 122608365592731) (lf 122608365592731)) (node (lf 139650796044446) (lf 1022408384944848918) (lf 139650796044446) (lf 139650796044446)) (node (lf 57731273252903) (lf 140752253534230) (lf 57731273252903) (lf 57731273252903)) (lf 3326231)))) (node (node (node (node (lf 155659) (lf 3408175) (lf 155659) (lf 155659)) (node (lf 1008894837821472912) (lf 1144031963700510806) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 13624713411) (lf 1130506871300915232) (lf 13624713411) (lf 13624713411)) (node (lf 132506789404901) (lf 6493992592248802672672) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1138699) (lf 3375461) (lf 1138699) (lf 1138699)) (node (lf 1400995) (lf 1135033562014990388) (lf 1400995) (lf 1400995)) (node (lf 12322920488879339946054) (lf 1044959920871243838) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 1974385) (lf 8191147093527231856678) (lf 1974385) (lf 1974385))) (node (node (lf 3556941843) (lf 123154362794030) (lf 3556941843) (lf 3556941843)) (node (lf 103915996995749) (lf 138553900974156) (lf 103915996995749) (lf 103915996995749)) (node (lf 14564384969) (lf 1153040261258608652) (lf 14564384969) (lf 14564384969)) (node (lf 2023655) (lf 8191210156016643063868) (lf 2023655) (lf 2023655))) (node (node (lf 120409073868947) (lf 138553498591328) (lf 120409073868947) (lf 120409073868947)) (node (lf 94902964506261946789871642) (lf 738667312957390860) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 123710025212121) (lf 7010591491709087449108) (lf 123710025212121) (lf 123710025212121)) (lf 17249067249))) (node (node (node (lf 1597579) (lf 3359035) (lf 1597579) (lf 1597579)) (node (lf 12148056227) (lf 837769590141796398) (lf 12148056227) (lf 12148056227)) (node (lf 1630279) (lf 124809335046180) (lf 1630279) (lf 1630279)) (node (lf 893003) (lf 7969822190140798730272) (lf 893003) (lf 893003))) (node (node (lf 1206973497100812292) (lf 3285391) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 12684927117) (lf 8486529194683838267446) (lf 12684927117) (lf 12684927117)) (node (lf 14430134467) (lf 124809335472216) (lf 14430134467) (lf 14430134467)) (node (lf 17248952557) (lf 1153049059096592422) (lf 17248952557) (lf 17248952557))) (node (node (lf 118209782161559) (lf 138550545784884) (lf 118209782161559) (lf 118209782161559)) (node (lf 1499191) (lf 138553766740046) (lf 1499191) (lf 1499191)) (node (lf 121510733373595) (lf 1153009475066789902) (lf 121510733373595) (lf 121510733373595)) (node (lf 17248985305) (lf 990899682912272446) (lf 17248985305) (lf 17248985305))) (node (node (lf 12684894349) (lf 1144040758115811430) (lf 12684894349) (lf 12684894349)) (node (lf 4094124085) (lf 1022407284896333838) (lf 4094124085) (lf 4094124085)) (node (lf 17248821465) (lf 1153043560330412052) (lf 17248821465) (lf 17248821465)) (lf 3547567))) (node (node (node (lf 319495) (lf 3375437) (lf 319495) (lf 319495)) (node (lf 127005875298467) (lf 16912072750) (lf 127005875298467) (lf 127005875298467)) (node (lf 1646665) (lf 1022420481317765168) (lf 1646665) (lf 1646665)) (node (lf 2056431) (lf 8191210140623480274976) (lf 2056431) (lf 2056431))) (node (node (lf 1187857) (lf 3416479) (lf 1187857) (lf 1187857)) (node (lf 1450033) (lf 1135024766324490298) (lf 1450033) (lf 1450033)) (node (lf 103367511432038939215151174) (lf 7231790286609372577804) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2007267) (lf 990896383437815856) (lf 2007267) (lf 2007267))) (node (node (lf 5972893717) (lf 117656804573260) (lf 5972893717) (lf 5972893717)) (node (lf 135802102669463) (lf 1144052858179534934) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332690034775) (lf 8191210130727875624974) (lf 53332690034775) (lf 53332690034775)) (node (lf 1007707) (lf 999920076709412932) (lf 1007707) (lf 1007707))) (node (node (lf 122606352326811) (lf 16912728110) (lf 122606352326811) (lf 122606352326811)) (node (lf 8523341871) (lf 1022421578950361108) (lf 8523341871) (lf 8523341871)) (node (lf 107598678076773038304280612) (lf 7969840199041750106134) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3260687))) (node (node (node (lf 1106053) (lf 3227993) (lf 1106053) (lf 1106053)) (node (lf 7046897705) (lf 7896044232040197341236) (lf 7046897705) (lf 7046897705)) (node (lf 15638143177) (lf 140754334187576) (lf 15638143177) (lf 15638143177)) (node (lf 1941733) (lf 7010591500505180471332) (lf 1941733) (lf 1941733))) (node (node (lf 1450129) (lf 117658348478550) (lf 1450129) (lf 1450129)) (node (lf 12282388643) (lf 123151745400908) (lf 12282388643) (lf 12282388643)) (node (lf 135804653068439) (lf 990888684440387596) (lf 135804653068439) (lf 135804653068439)) (node (lf 7852564533) (lf 990895284463042616) (lf 7852564533) (lf 7852564533))) (node (node (lf 1270046982567772170) (lf 1035945568885194757) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 3825639465) (lf 1144052858850623584) (lf 3825639465) (lf 3825639465)) (node (lf 140202699612375) (lf 6936696429023057936404) (lf 140202699612375) (lf 140202699612375)) (node (lf 14093884496544902529086) (lf 140753059414120) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 122608365592719) (lf 1080966175754420282) (lf 122608365592719) (lf 122608365592719)) (node (lf 4228358177) (lf 1022425977131155478) (lf 4228358177) (lf 4228358177)) (node (lf 131407277777063) (lf 1153009475872096282) (lf 131407277777063) (lf 131407277777063)) (lf 3277083)))) (node (node (node (node (lf 548899) (lf 3309873) (lf 548899) (lf 548899)) (node (lf 12013838499) (lf 1026943870946803808) (lf 12013838499) (lf 12013838499)) (node (lf 14161633475) (lf 1022435873407041568) (lf 14161633475) (lf 14161633475)) (node (lf 132506789404841) (lf 7010510433512864399392) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1812062219) (lf 3506533) (lf 1812062219) (lf 1812062219)) (node (lf 12550758539) (lf 1135009372893036598) (lf 12550758539) (lf 12550758539)) (node (lf 16107962568) (lf 1022435875822960708) (lf 16107962568) (lf 16107962568)) (node (lf 1657386792662171696) (lf 8560118003799113007142) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 12147925139) (lf 16911810565) (lf 12147925139) (lf 12147925139)) (node (lf 103916265447573) (lf 139654889193548) (lf 103916265447573) (lf 103916265447573)) (node (lf 1008925627905540248) (lf 8559955861018387841038) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 17114783959) (lf 1153029269363392572) (lf 17114783959) (lf 17114783959))) (node (node (lf 10805797005) (lf 1035953267681312868) (lf 10805797005) (lf 10805797005)) (node (lf 94905178124557991190806554) (lf 1022420478901846028) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 15101321433) (lf 990895282047123476) (lf 15101321433) (lf 15101321433)) (lf 17249050849))) (node (node (node (lf 7158066364012550996100) (lf 3506491) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15369314469) (lf 102259682132014) (lf 15369314469) (lf 15369314469)) (node (lf 56630687948871) (lf 1022413883576811558) (lf 56630687948871) (lf 56630687948871)) (node (lf 909387) (lf 7010609512704666730528) (lf 909387) (lf 909387))) (node (node (lf 1155211) (lf 3457393) (lf 1155211) (lf 1155211)) (node (lf 1062946280492531852) (lf 1135039059707428918) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 981902380672499858) (lf 140754334449752) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16175145137) (lf 990893084902883376) (lf 16175145137) (lf 16175145137))) (node (node (lf 118209782210711) (lf 1035927978913873974) (lf 118209782210711) (lf 118209782210711)) (node (lf 34638307581975) (lf 139654889193550) (lf 34638307581975) (lf 34638307581975)) (node (lf 120410684874907) (lf 8191102044336818536462) (lf 120410684874907) (lf 120410684874907)) (node (lf 16443449529) (lf 990900782423916606) (lf 16443449529) (lf 16443449529))) (node (node (lf 14832279693) (lf 138554572144647) (lf 14832279693) (lf 14832279693)) (node (lf 16980091067) (lf 1022424877082640398) (lf 16980091067) (lf 16980091067)) (node (lf 9445746397716005191840) (lf 7010483406417541988374) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3227913))) (node (node (node (lf 1368199) (lf 3359055) (lf 1368199) (lf 1368199)) (node (lf 1035927981128999046) (lf 138553095569454) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 5973286981) (lf 124809335144496) (lf 5973286981) (lf 5973286981)) (node (lf 1859755) (lf 990899680899006496) (lf 1859755) (lf 1859755))) (node (node (lf 2214731789) (lf 3441023) (lf 2214731789) (lf 2214731789)) (node (lf 16174686377) (lf 8855446063959214129210) (lf 16174686377) (lf 16174686377)) (node (lf 119311441748167) (lf 6493974566855176880140) (lf 119311441748167) (lf 119311441748167)) (node (lf 2023651) (lf 1153029268558086192) (lf 2023651) (lf 2023651))) (node (node (lf 10268893333) (lf 16912523340) (lf 10268893333) (lf 10268893333)) (node (lf 105015642742935) (lf 9371954915616207143002) (lf 105015642742935) (lf 105015642742935)) (node (lf 69825498701911) (lf 1153030365788028942) (lf 69825498701911) (lf 69825498701911)) (node (lf 2056411) (lf 1153049061109858372) (lf 2056411) (lf 2056411))) (node (node (lf 105014166282383) (lf 1008905283181477940) (lf 105014166282383) (lf 105014166282383)) (node (lf 69823216672815) (lf 124809334915092) (lf 69823216672815) (lf 69823216672815)) (node (lf 134705812644005) (lf 990896381692985366) (lf 134705812644005) (lf 134705812644005)) (lf 3227925))) (node (node (node (lf 1646727) (lf 3391835) (lf 1646727) (lf 1646727)) (node (lf 15637749927) (lf 138550545317940) (lf 15637749927) (lf 15637749927)) (node (lf 6107553867) (lf 882808889312575548) (lf 6107553867) (lf 6107553867)) (node (lf 8523751535) (lf 7010609514903689986084) (lf 8523751535) (lf 8523751535))) (node (node (lf 1812127763) (lf 131951999639664) (lf 1812127763) (lf 1812127763)) (node (lf 6863008549520194945170) (lf 1008923970718318668) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 9076798002144061571222) (lf 1153022669072302092) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2007221) (lf 990896383974686776) (lf 2007221) (lf 2007221))) (node (node (lf 12550660251) (lf 138552827486294) (lf 12550660251) (lf 12550660251)) (node (lf 101717107974297) (lf 9372026978707803340900) (lf 101717107974297) (lf 101717107974297)) (node (lf 1144037465621479638) (lf 990879888884105236) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 141304358953151)) (node (node (lf 8191210140627843104910) (lf 123155906297932) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 4094107697) (lf 1044959918186889238) (lf 4094107697) (lf 4094107697)) (node (lf 9076870068535266394310) (lf 7010609509406131847194) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3277089)))) (node (node (node (node (lf 1335429) (lf 3473717) (lf 1335429) (lf 1335429)) (node (lf 8338730055520019054755) (lf 1144037461258649696) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 55530505183301) (lf 140754333990944) (lf 55530505183301) (lf 55530505183301)) (node (lf 15638241481) (lf 7010555469509138186272) (lf 15638241481) (lf 15638241481))) (node (node (lf 13624254603) (lf 3457383) (lf 13624254603) (lf 13624254603)) (node (lf 12684976293) (lf 138550679552054) (lf 12684976293) (lf 12684976293)) (node (lf 131956429357200) (lf 140752723673156) (lf 131956429357200) (lf 131956429357200)) (node (lf 16175194345) (lf 1153024869840420902) (lf 16175194345) (lf 16175194345))) (node (node (lf 47832447000599) (lf 819754097153851444) (lf 47832447000599) (lf 47832447000599)) (node (lf 103915996881045) (lf 1144031961552699470) (lf 103915996881045) (lf 103915996881045)) (node (lf 12765696389844702937114) (lf 1153003977508569102) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 16577650871) (lf 1153030368875036732) (lf 16577650871) (lf 16577650871))) (node (node (lf 12684845205) (lf 1144039658604183652) (lf 12684845205) (lf 12684845205)) (node (lf 105015911276699) (lf 1022425976460066828) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101321377) (lf 990896381558767636) (lf 15101321377) (lf 15101321377)) (lf 3162371))) (node (node (node (lf 303109) (lf 3408193) (lf 303109) (lf 303109)) (node (lf 30239724216359) (lf 1035930175722176558) (lf 30239724216359) (lf 30239724216359)) (node (lf 98531217821735768226848774) (lf 1022421580158320678) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 614443) (lf 990895282852429856) (lf 614443) (lf 614443))) (node (node (lf 9961593089371192508422) (lf 3424627) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 26941189349391) (lf 1035930175722324026) (lf 26941189349391) (lf 26941189349391)) (node (lf 12544308436063285182484) (lf 17181925596) (lf 12544308436063285182484) (lf 12544308436063285182484)) (node (lf 974947) (lf 7010609521500759752752) (lf 974947) (lf 974947))) (node (node (lf 7896026205551489900678) (lf 102263641718842) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 105015777091763) (lf 8486511197877514797142) (lf 105015777091763) (lf 105015777091763)) (node (lf 9224362949183415074970) (lf 8191147080333092323342) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 15638143161) (lf 999920076306759742) (lf 15638143161) (lf 15638143161))) (node (node (lf 990879889287708812) (lf 139654889250942) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 16980091061) (lf 1044959917650018318) (lf 16980091061) (lf 16980091061)) (node (lf 1892579) (lf 7305658333195195957270) (lf 1892579) (lf 1892579)) (lf 3178765))) (node (node (node (lf 335877) (lf 3490127) (lf 335877) (lf 335877)) (node (lf 3288670247) (lf 1035953265466703918) (lf 3288670247) (lf 3288670247)) (node (lf 1646791) (lf 140749300523056) (lf 1646791) (lf 1646791)) (node (lf 1941613) (lf 1044956070567280672) (lf 1941613) (lf 1941613))) (node (node (lf 10805715087) (lf 126452897726469) (lf 10805715087) (lf 10805715087)) (node (lf 3691421747) (lf 1135032462905999418) (lf 3691421747) (lf 3691421747)) (node (lf 122610110881943) (lf 990879888347234316) (lf 122610110881943) (lf 122610110881943)) (node (lf 2056403) (lf 990910677089189936) (lf 2056403) (lf 2056403))) (node (node (lf 10805780629) (lf 126450682937349) (lf 10805780629) (lf 10805780629)) (node (lf 9076653869361651925158) (lf 1144052858447970394) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 69825364451407) (lf 1153043559927758862) (lf 69825364451407) (lf 69825364451407)) (node (lf 9445872513900345131228) (lf 1044956073117417542) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 105014032031895) (lf 837769596852715574) (lf 105014032031895) (lf 105014032031895)) (node (lf 140200551833759) (lf 140752723279892) (lf 140200551833759) (lf 140200551833759)) (node (lf 9003056068993060733092) (lf 990900779739562006) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3211543))) (node (node (node (lf 1646725) (lf 3539291) (lf 1646725) (lf 1646725)) (node (lf 12416589993) (lf 1135024765921837108) (lf 12416589993) (lf 12416589993)) (node (lf 1495254455082893380) (lf 1044959920737026108) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 7449927759) (lf 8560172045895129923620) (lf 7449927759) (lf 7449927759))) (node (node (lf 14161191059) (lf 98964972404782) (lf 14161191059) (lf 14161191059)) (node (lf 31339638464533) (lf 138552827101260) (lf 31339638464533) (lf 31339638464533)) (node (lf 1777753) (lf 7231979437793722482700) (lf 1777753) (lf 1777753)) (node (lf 2023543) (lf 999920075904106552) (lf 2023543) (lf 2023543))) (node (node (lf 12550627467) (lf 138553095569413) (lf 12550627467) (lf 12550627467)) (node (lf 12416622761) (lf 1144052859924365424) (lf 12416622761) (lf 12416622761)) (node (lf 1144037465621446814) (lf 7010501419716539875348) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 9445881521099734106334)) (node (node (lf 6509830169) (lf 123155906297934) (lf 6509830169) (lf 6509830169)) (node (lf 11806195463340117327904) (lf 1022420479841370138) (lf 11806195463340117327904) (lf 11806195463340117327904)) (node (lf 1908841) (lf 990899680496353306) (lf 1908841) (lf 1908841)) (lf 3260709))))) (node (node (node (node (node (lf 155655) (lf 3309863) (lf 155655) (lf 155655)) (node (lf 15100813471) (lf 1008923974879150166) (lf 15100813471) (lf 15100813471)) (node (lf 1597507) (lf 1130500274231050272) (lf 1597507) (lf 1597507)) (node (lf 13282128667113555558440) (lf 999920073890840602) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1646745) (lf 3473761) (lf 1646745) (lf 1646745)) (node (lf 3154468875) (lf 9371954894725486215220) (lf 3154468875) (lf 3154468875)) (node (lf 1495254455082844172) (lf 1022435875420307518) (lf 1495254455082844172) (lf 1495254455082844172)) (node (lf 16175194343) (lf 6936768496512700645414) (lf 16175194343) (lf 16175194343))) (node (node (lf 14161240211) (lf 9060335662) (lf 14161240211) (lf 14161240211)) (node (lf 103916265447603) (lf 138553498271820) (lf 103916265447603) (lf 103916265447603)) (node (lf 123709622509769) (lf 1153029266142167052) (lf 123709622509769) (lf 123709622509769)) (node (lf 7986798647) (lf 7305766440476973973564) (lf 7986798647) (lf 7986798647))) (node (node (lf 102815008776331) (lf 1080987064797626464) (lf 102815008776331) (lf 102815008776331)) (node (lf 33539064487979) (lf 1022401787203895308) (lf 33539064487979) (lf 33539064487979)) (node (lf 1585320401457315872) (lf 6936768486617095995412) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 17249067261))) (node (node (node (lf 1597575) (lf 3178809) (lf 1597575) (lf 1597575)) (node (lf 10773348921001831055364) (lf 139654889455742) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1026930679425286276) (lf 1022424878559035428) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 909421) (lf 1153018272367902752) (lf 909421) (lf 909421))) (node (node (lf 13624369291) (lf 3391851) (lf 13624369291) (lf 13624369291)) (node (lf 12685025421) (lf 8855446061760190873654) (lf 12685025421) (lf 12685025421)) (node (lf 679955) (lf 1044959921408114758) (lf 679955) (lf 679955)) (node (lf 141303419347177) (lf 1153029267886997542) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 118207768879251) (lf 1035926877187244037) (lf 118207768879251) (lf 118207768879251)) (node (lf 9002839869819446395028) (lf 138553498271822) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122610379350171) (lf 7010483402019495477262) (lf 122610379350171) (lf 122610379350171)) (node (lf 16577798329) (lf 140752253845564) (lf 16577798329) (lf 16577798329))) (node (node (lf 10805747853) (lf 138553901228134) (lf 10805747853) (lf 10805747853)) (node (lf 9224218816401005428890) (lf 140754333827084) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 17248821469) (lf 1153029266679037972) (lf 17248821469) (lf 17248821469)) (lf 3449251))) (node (node (node (lf 1613957) (lf 3260743) (lf 1613957) (lf 1613957)) (node (lf 88859811084653856798556166) (lf 139646433067054) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8486466154191170060422) (lf 140752723427366) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1941707) (lf 7305766425083811184672) (lf 1941707) (lf 1941707))) (node (node (lf 79174434898054) (lf 3449251) (lf 79174434898054) (lf 79174434898054)) (node (lf 91277957943850287122169894) (lf 138550947987514) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 52232775720983) (lf 7231763265011608305676) (lf 52232775720983) (lf 52232775720983)) (node (lf 111830139851395718072385586) (lf 8191201142220318539824) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5972893719) (lf 138550948438074) (lf 5972893719) (lf 5972893719)) (node (lf 135802505339063) (lf 1135033564296691798) (lf 135802505339063) (lf 135802505339063)) (node (lf 16980386013) (lf 990895281644470286) (lf 16980386013) (lf 16980386013)) (node (lf 1153056760108089528) (lf 1153030369411907652) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 88521357615255) (lf 117658348077102) (lf 88521357615255) (lf 88521357615255)) (node (lf 8523341883) (lf 1022413882368851988) (lf 8523341883) (lf 8523341883)) (node (lf 57731139018789) (lf 7969822184643240591382) (lf 57731139018789) (lf 57731139018789)) (lf 3162383))) (node (node (node (lf 598041) (lf 3424599) (lf 598041) (lf 598041)) (node (lf 7046766629) (lf 139654889193518) (lf 7046766629) (lf 7046766629)) (node (lf 15638012101) (lf 124809335210040) (lf 15638012101) (lf 15638012101)) (node (lf 16980517101) (lf 6936768495413189017636) (lf 16980517101) (lf 16980517101))) (node (node (lf 1187981) (lf 102265185689658) (lf 1187981) (lf 1187981)) (node (lf 12148170915) (lf 9372026955618059157562) (lf 12148170915) (lf 12148170915)) (node (lf 118211661586583) (lf 7305649320498383061004) (lf 118211661586583) (lf 118211661586583)) (node (lf 9224480056518695862450) (lf 1153043562209460272) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14564139161) (lf 16912539726) (lf 14564139161) (lf 14564139161)) (node (lf 1515577) (lf 9371981940512506298464) (lf 1515577) (lf 1515577)) (node (lf 140202833862871) (lf 1153003977911222292) (lf 140202833862871) (lf 140202833862871)) (node (lf 2089087) (lf 140752254074968) (lf 2089087) (lf 2089087))) (node (node (lf 105014031999119) (lf 1008908581716361274) (lf 105014031999119) (lf 105014031999119)) (node (lf 139650796011678) (lf 1022413882503069718) (lf 139650796011678) (lf 139650796011678)) (node (lf 108203214782563847118798918) (lf 1153043560464629782) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3162395)))) (node (node (node (node (lf 286731) (lf 3440943) (lf 286731) (lf 286731)) (node (lf 1335331) (lf 1008926173902405722) (lf 1335331) (lf 1335331)) (node (lf 14161584323) (lf 1130507970812559392) (lf 14161584323) (lf 14161584323)) (node (lf 15638257893) (lf 7231862355198526914592) (lf 15638257893) (lf 15638257893))) (node (node (lf 1006739467) (lf 3391845) (lf 1006739467) (lf 1006739467)) (node (lf 1532075) (lf 1135039059573211188) (lf 1532075) (lf 1532075)) (node (lf 12322920488879339945998) (lf 140752723623998) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1657386792662171752) (lf 8560081975002093977638) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 3556974613) (lf 125353251864622) (lf 3556974613) (lf 3556974613)) (node (lf 103915996995733) (lf 1144040757645852748) (lf 103915996995733) (lf 103915996995733)) (node (lf 14564384921) (lf 1153043559793541132) (lf 14564384921) (lf 14564384921)) (node (lf 2023639) (lf 8560145037491505184828) (lf 2023639) (lf 2023639))) (node (node (lf 120409073868939) (lf 1144037459715145824) (lf 120409073868939) (lf 120409073868939)) (node (lf 94905178124558541550665770) (lf 1022408384273760268) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 15101321437) (lf 1153022669609173012) (lf 15101321437) (lf 15101321437)) (lf 17249067233))) (node (node (node (lf 1335443) (lf 3391803) (lf 1335443) (lf 1335443)) (node (lf 15369281699) (lf 1008906378532012078) (lf 15369281699) (lf 15369281699)) (node (lf 47834058006599) (lf 1044959919126413348) (lf 47834058006599) (lf 47834058006599)) (node (lf 892971) (lf 990893083829141536) (lf 892971) (lf 892971))) (node (node (lf 9887797105876965343236) (lf 3375473) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 15906349221) (lf 1135032462637563958) (lf 15906349221) (lf 15906349221)) (node (lf 14430134419) (lf 1022439175700070488) (lf 14430134419) (lf 14430134419)) (node (lf 16175177905) (lf 6936804530807277813808) (lf 16175177905) (lf 16175177905))) (node (node (lf 100615985488019) (lf 138550545801268) (lf 100615985488019) (lf 100615985488019)) (node (lf 31339772796951) (lf 1144039658134208590) (lf 31339772796951) (lf 31339772796951)) (node (lf 122610245066955) (lf 1153011674090078222) (lf 122610245066955) (lf 122610245066955)) (node (lf 17248985273) (lf 8191237178713918963774) (lf 17248985273) (lf 17248985273))) (node (node (lf 14832377997) (lf 1144040758250029158) (lf 14832377997) (lf 14832377997)) (node (lf 12685107381) (lf 1022408384407977998) (lf 12685107381) (lf 12685107381)) (node (lf 15101272225) (lf 6493974572352735019030) (lf 15101272225) (lf 15101272225)) (lf 3383707))) (node (node (node (lf 581639) (lf 3440973) (lf 581639) (lf 581639)) (node (lf 819747502366670982) (lf 1035945568885194798) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 4899528773) (lf 1130506872374657072) (lf 4899528773) (lf 4899528773)) (node (lf 1958091) (lf 8560145022098342395936) (lf 1958091) (lf 1958091))) (node (node (lf 1140973581) (lf 3359103) (lf 1140973581) (lf 1140973581)) (node (lf 3288719401) (lf 8486484160886587736122) (lf 3288719401) (lf 3288719401)) (node (lf 103367511432038939215151126) (lf 8559955859918876213260) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007251) (lf 8191210149419573297200) (lf 2007251) (lf 2007251))) (node (node (lf 3825475609) (lf 123154362794060) (lf 3825475609) (lf 3825475609)) (node (lf 105015642841255) (lf 8412724223781565628506) (lf 105015642841255) (lf 105015642841255)) (node (lf 53332690034767) (lf 1153025967741452302) (lf 53332690034767) (lf 53332690034767)) (node (lf 1007675) (lf 1044956072983199812) (lf 1007675) (lf 1007675))) (node (node (lf 88521357582479) (lf 139648580960302) (lf 88521357582479) (lf 88521357582479)) (node (lf 34638576148527) (lf 1022424877485293588) (lf 34638576148527) (lf 34638576148527)) (node (lf 107598382910851810972958756) (lf 990895282181341206) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (lf 3326223))) (node (node (node (lf 1187975) (lf 3277145) (lf 1187975) (lf 1187975)) (node (lf 11342766245) (lf 8264979113515059462196) (lf 11342766245) (lf 11342766245)) (node (lf 1663051) (lf 1022421581634715708) (lf 1663051) (lf 1663051)) (node (lf 2072813) (lf 990893084097576996) (lf 2072813) (lf 2072813))) (node (node (lf 1204243) (lf 119857371734106) (lf 1204243) (lf 1204243)) (node (lf 12282388627) (lf 16912072780) (lf 12282388627) (lf 12282388627)) (node (lf 135804116066455) (lf 1153018271025725452) (lf 135804116066455) (lf 135804116066455)) (node (lf 958517) (lf 8191201146618365050936) (lf 958517) (lf 958517))) (node (node (lf 1270064574753816586) (lf 1080981567239487574) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 3825639449) (lf 1135033565236215908) (lf 3825639449) (lf 3825639449)) (node (lf 122610245099679) (lf 7010483405318030360596) (lf 122610245099679) (lf 122610245099679)) (lf 14093884496544902398014)) (node (node (lf 7010483411371519295630) (lf 138550948642874) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 4228325425) (lf 1022435872735952918) (lf 4228325425) (lf 4228325425)) (node (lf 135805324288167) (lf 6936768489915630878746) (lf 135805324288167) (lf 135805324288167)) (lf 3178785)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375413) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11476983971) (lf 1035951070201561184) (lf 11476983971) (lf 11476983971)) (node (lf 8338874188302428700867) (lf 124809335013408) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15638257865) (lf 1153012774809681952) (lf 15638257865) (lf 15638257865))) (node (node (lf 9597722763) (lf 3359079) (lf 9597722763) (lf 9597722763)) (node (lf 11879669925) (lf 9371783759039157452854) (lf 11879669925) (lf 11879669925)) (node (lf 15034024080) (lf 124809335308356) (lf 15034024080) (lf 15034024080)) (node (lf 1657386792662138928) (lf 1153022670817132582) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 12147957909) (lf 16912523310) (lf 12147957909) (lf 12147957909)) (node (lf 101716973625493) (lf 981902372551442510) (lf 101716973625493) (lf 101716973625493)) (node (lf 1794139) (lf 1153002877996924942) (lf 1794139) (lf 1794139)) (node (lf 17114783927) (lf 7969885255928744820796) (lf 17114783927) (lf 17114783927))) (node (node (lf 12684894363) (lf 138553766739973) (lf 12684894363) (lf 12684894363)) (node (lf 105016045559987) (lf 1022421578413490188) (lf 105016045559987) (lf 105016045559987)) (node (lf 141302345490649) (lf 8560136008302017871892) (lf 141302345490649) (lf 141302345490649)) (lf 141304224686305))) (node (node (node (lf 1089541) (lf 3522875) (lf 1089541) (lf 1089541)) (node (lf 15369412773) (lf 102259816349742) (lf 15369412773) (lf 15369412773)) (node (lf 98530627489893313900199942) (lf 1022418281623388198) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 909355) (lf 7231970441589584003104) (lf 909355) (lf 909355))) (node (node (lf 1187981) (lf 3482023) (lf 1187981) (lf 1187981)) (node (lf 1062952877965000844) (lf 9372026953419035902006) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 5570600981) (lf 124809469722718) (lf 5570600981) (lf 5570600981)) (node (lf 17248952497) (lf 8191183127821809025072) (lf 17248952497) (lf 17248952497))) (node (node (lf 6715326495144419672198) (lf 138550679355397) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 93696104730989123407855654) (lf 8265123247394833252438) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9224371956933029675210) (lf 1153012773601722382) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 17248887001) (lf 1153030369009254462) (lf 17248887001) (lf 17248887001))) (node (node (lf 14832607381) (lf 1144046255673950320) (lf 14832607381) (lf 14832607381)) (node (lf 16980091067) (lf 1022425976594284558) (lf 16980091067) (lf 16980091067)) (node (lf 827491) (lf 7969714098252183502870) (lf 827491) (lf 827491)) (lf 3260681))) (node (node (node (lf 1630343) (lf 3408207) (lf 1630343) (lf 1630343)) (node (lf 1035927981061849222) (lf 1080987063388209198) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7047028805) (lf 1044959919931719728) (lf 7047028805) (lf 7047028805)) (node (lf 2056363) (lf 990900780410650656) (lf 2056363) (lf 2056363))) (node (node (lf 3288473613) (lf 3473791) (lf 3288473613) (lf 3288473613)) (node (lf 16174686353) (lf 1135030263882711098) (lf 16174686353) (lf 16174686353)) (node (lf 119311441748119) (lf 6936696424625011425292) (lf 119311441748119) (lf 119311441748119)) (node (lf 2023635) (lf 990900781484392496) (lf 2023635) (lf 2023635))) (node (node (lf 10805780631) (lf 16912539724) (lf 10805780631) (lf 10805780631)) (node (lf 135802505322647) (lf 1135032465053483098) (lf 135802505322647) (lf 135802505322647)) (node (lf 69825498701903) (lf 1153040261392826382) (lf 69825498701903) (lf 69825498701903)) (node (lf 2056379) (lf 990910678565584966) (lf 2056379) (lf 2056379))) (node (node (lf 122606352326799) (lf 1035926880945750068) (lf 122606352326799) (lf 122606352326799)) (node (lf 105015911309471) (lf 1022439171136667668) (lf 105015911309471) (lf 105015911309471)) (node (lf 128108474179749) (lf 1153025968278323222) (lf 128108474179749) (lf 128108474179749)) (lf 3277077))) (node (node (node (lf 1187973) (lf 3440987) (lf 1187973) (lf 1187973)) (node (lf 11879653541) (lf 1144013269854945332) (lf 11879653541) (lf 11879653541)) (node (lf 14698504387) (lf 1130512370738184252) (lf 14698504387) (lf 14698504387)) (node (lf 7584211023) (lf 1153024869706203172) (lf 7584211023) (lf 7584211023))) (node (node (lf 10134659219) (lf 16912728069) (lf 10134659219) (lf 10134659219)) (node (lf 1482805) (lf 1026938369496236108) (lf 1482805) (lf 1482805)) (node (lf 9076770979996205891734) (lf 7010609501709550452748) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16980549861) (lf 1153025970560024632) (lf 16980549861) (lf 16980549861))) (node (node (lf 14698143899) (lf 138552827502678) (lf 14698143899) (lf 14698143899)) (node (lf 12416639157) (lf 1144052859119059044) (lf 12416639157) (lf 12416639157)) (node (lf 1008928926708973726) (lf 8560009907512451268628) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 141304358756543)) (node (node (lf 8191210140627843072142) (lf 16912728140) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 4094107681) (lf 140752723296278) (lf 4094107681) (lf 4094107681)) (node (lf 9076870068535266394278) (lf 1153024869035114522) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3178789)))) (node (node (node (node (lf 1597573) (lf 3408183) (lf 1597573) (lf 1597573)) (node (lf 1351717) (lf 1035953269224816740) (lf 1351717) (lf 1351717)) (node (lf 6778593349) (lf 1022408385884373028) (lf 6778593349) (lf 6778593349)) (node (lf 15638241449) (lf 7969786161343779700768) (lf 15638241449) (lf 15638241449))) (node (node (lf 10403045515) (lf 3539303) (lf 10403045515) (lf 10403045515)) (node (lf 12684976269) (lf 8486466144289054965814) (lf 12684976269) (lf 12684976269)) (node (lf 131956429357200) (lf 140754334285892) (lf 131956429357200) (lf 131956429357200)) (node (lf 132507192074417) (lf 990896382766727206) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10256632912558071889926) (lf 963869285364187188) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 134702322458773) (lf 1008926169741606990) (lf 134702322458773) (lf 134702322458773)) (node (lf 12765696388194831515674) (lf 1153006176531857422) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 17249001705) (lf 990910677894496316) (lf 17249001705) (lf 17249001705))) (node (node (lf 14832328853) (lf 1144039658134208519) (lf 14832328853) (lf 14832328853)) (node (lf 105015911211163) (lf 1022435872064864268) (lf 105015911211163) (lf 105015911211163)) (node (lf 141302345490593) (lf 8560145015501272629268) (lf 141302345490593) (lf 141302345490593)) (lf 3227907))) (node (node (node (lf 565253) (lf 3473729) (lf 565253) (lf 565253)) (node (lf 30239724199971) (lf 138550947823662) (lf 30239724199971) (lf 30239724199971)) (node (lf 118210990497987) (lf 1022424878693253158) (lf 118210990497987) (lf 118210990497987)) (node (lf 109412288176133264657432618) (lf 8191201133424225517600) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 9961593105863934074886) (lf 3473779) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 34637904994343) (lf 138550947971130) (lf 34637904994343) (lf 34637904994343)) (node (lf 1531287650483863572) (lf 140753059471464) (lf 1531287650483863572) (lf 1531287650483863572)) (node (lf 974931) (lf 7231970450385677025328) (lf 974931) (lf 974931))) (node (node (lf 1253401) (lf 963872583899070522) (lf 1253401) (lf 1253401)) (node (lf 101717107957927) (lf 1135030265761759318) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956382669815962) (lf 1153018271159943182) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1153056760913527000) (lf 140752253861950) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 990895282853200020) (lf 139654889193479) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 2072765) (lf 140752723230734) (lf 2072765) (lf 2072765)) (node (lf 1859779) (lf 1153012774138593302) (lf 1859779) (lf 1859779)) (lf 3195149))) (node (node (node (lf 204817) (lf 3375445) (lf 204817) (lf 204817)) (node (lf 3825541159) (lf 138553766740014) (lf 3825541159) (lf 3825541159)) (node (lf 14564270279) (lf 140754334122032) (lf 14564270279) (lf 14564270279)) (node (lf 7584194661) (lf 140752253616160) (lf 7584194661) (lf 7584194661))) (node (node (lf 11879456911) (lf 16912539653) (lf 11879456911) (lf 11879456911)) (node (lf 3959857203) (lf 8855473085556978401338) (lf 3959857203) (lf 3959857203)) (node (lf 119311441649815) (lf 8560009903114404757516) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056371) (lf 1153040263674527792) (lf 2056371) (lf 2056371))) (node (node (lf 12416393365) (lf 131950321729614) (lf 12416393365) (lf 12416393365)) (node (lf 9076653869361651925142) (lf 1135032465456136288) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 69825364418639) (lf 1153049057485979662) (lf 69825364418639) (lf 69825364418639)) (node (lf 9445872513900345131196) (lf 140752253927494) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 122606218076311) (lf 138550680207414) (lf 122606218076311) (lf 122606218076311)) (node (lf 105015844192414) (lf 140754333892628) (lf 105015844192414) (lf 105015844192414)) (node (lf 9003074083391570215076) (lf 1153040261929697302) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3227927))) (node (node (node (lf 1253521) (lf 3318163) (lf 1253521) (lf 1253521)) (node (lf 15637815465) (lf 9371909858729212428340) (lf 15637815465) (lf 15637815465)) (node (lf 1495237412451287052) (lf 1130531062436134972) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 7449927727) (lf 1153029267752779812) (lf 7449927727) (lf 7449927727))) (node (node (lf 10403111059) (lf 100064618266670) (lf 10403111059) (lf 10403111059)) (node (lf 33538661720085) (lf 1144031961552699468) (lf 33538661720085) (lf 33538661720085)) (node (lf 6510288983) (lf 990896381021896716) (lf 6510288983) (lf 6510288983)) (node (lf 8523800679) (lf 1044956072177893432) (lf 8523800679) (lf 8523800679))) (node (node (lf 14698111115) (lf 138553095921754) (lf 14698111115) (lf 14698111115)) (node (lf 12416622745) (lf 17181925475) (lf 12416622745) (lf 12416622745)) (node (lf 1144036915530088606) (lf 7231862348601457147924) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 9445881521099734106302)) (node (node (lf 6509830161) (lf 131951999451214) (lf 6509830161) (lf 6509830161)) (node (lf 1441185969646010416) (lf 1022424877887946778) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 62129454243941) (lf 1153029267081691162) (lf 62129454243941) (lf 62129454243941)) (lf 3309861))))) (node (node (node (node (node (lf 286727) (lf 3326247) (lf 286727) (lf 286727)) (node (lf 15100813465) (lf 1080981568917209174) (lf 15100813465) (lf 15100813465)) (node (lf 4765294659) (lf 1022418281220735008) (lf 4765294659) (lf 4765294659)) (node (lf 13282160193960348811304) (lf 140752253567002) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 1646761) (lf 3490145) (lf 1646761) (lf 1646761)) (node (lf 3959775267) (lf 1135032462503346228) (lf 3959775267) (lf 3959775267)) (node (lf 43435743043599) (lf 138003474792510) (lf 43435743043599) (lf 43435743043599)) (node (lf 17114734831) (lf 7010555472807673069606) (lf 17114734831) (lf 17114734831))) (node (node (lf 7748434236364146507923) (lf 117656804573230) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101716973740197) (lf 1144037459110920268) (lf 101716973740197) (lf 101716973740197)) (node (lf 15101272279) (lf 7969885229540465754124) (lf 15101272279) (lf 15101272279)) (node (lf 7986667575) (lf 7969849227131725791292) (lf 7986667575) (lf 7986667575))) (node (node (lf 120407194820747) (lf 1080987064931844192) (lf 120407194820747) (lf 120407194820747)) (node (lf 33539064487963) (lf 1022405085738827788) (lf 33539064487963) (lf 33539064487963)) (node (lf 1585320401457315872) (lf 990888684977258516) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 141304359002353))) (node (node (node (lf 1204363) (lf 3277113) (lf 1204363) (lf 1204363)) (node (lf 88255274414891845003001860) (lf 963869282075574318) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 125357547602052) (lf 1022425978070679588) (lf 125357547602052) (lf 125357547602052)) (node (lf 893027) (lf 6936804522011184791584) (lf 893027) (lf 893027))) (node (node (lf 7453250302387237781643) (lf 3457387) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 15906349233) (lf 1135030263614275638) (lf 15906349233) (lf 15906349233)) (node (lf 6107619411) (lf 140752723689542) (lf 6107619411) (lf 6107619411)) (node (lf 16175177961) (lf 999920074696146982) (lf 16175177961) (lf 16175177961))) (node (node (lf 100615985504407) (lf 1035926879268028468) (lf 100615985504407) (lf 100615985504407)) (node (lf 9002857884217955877012) (lf 1144037459110920270) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 121510733439179) (lf 7231844330904412749838) (lf 121510733439179) (lf 121510733439179)) (node (lf 16577667257) (lf 1153043563014766652) (lf 16577667257) (lf 16577667257))) (node (node (lf 12684894357) (lf 138553901244518) (lf 12684894357) (lf 12684894357)) (node (lf 9224227823600260169882) (lf 1022399588314824718) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101304993) (lf 999920073488187412) (lf 15101304993) (lf 15101304993)) (lf 3482023))) (node (node (node (lf 122887) (lf 3293511) (lf 122887) (lf 122887)) (node (lf 88859811120685952419553286) (lf 123151745400878) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1035945575462789254) (lf 140754334040102) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1941675) (lf 7969849211738563002400) (lf 1941675) (lf 1941675))) (node (node (lf 86871083442310) (lf 3187075) (lf 86871083442310) (lf 86871083442310)) (node (lf 91277957943850287122169870) (lf 8486466146488078221370) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 48934106488855) (lf 1152999579327774732) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023669) (lf 8560136023695180660784) (lf 2023669) (lf 2023669))) (node (node (lf 2214797333) (lf 138550948454458) (lf 2214797333) (lf 2214797333)) (node (lf 101717107859607) (lf 9371981935014948159574) (lf 101717107859607) (lf 101717107859607)) (node (lf 138553499295962) (lf 1153024868229808142) (lf 138553499295962) (lf 138553499295962)) (node (lf 1153055660596461752) (lf 990910678431367236) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 88521357615247) (lf 123155906297902) (lf 88521357615247) (lf 88521357615247)) (node (lf 4228309039) (lf 1022418280415428628) (lf 4228309039) (lf 4228309039)) (node (lf 59930162274341) (lf 7010609507207108591638) (lf 59930162274341) (lf 59930162274341)) (lf 3211535))) (node (node (node (lf 598057) (lf 3473751) (lf 598057) (lf 598057)) (node (lf 3825606697) (lf 8486322028001467220020) (lf 3825606697) (lf 3825606697)) (node (lf 1777865) (lf 1044959920468590648) (lf 1777865) (lf 1777865)) (node (lf 1974509) (lf 990888686051000356) (lf 1974509) (lf 1974509))) (node (node (lf 11879587985) (lf 10604306508) (lf 11879587985) (lf 11879587985)) (node (lf 12148170899) (lf 1144052856300486714) (lf 12148170899) (lf 12148170899)) (node (lf 135804653068487) (lf 8560027917512914272268) (lf 135804653068487) (lf 135804653068487)) (node (lf 2007157) (lf 1153049059767681072) (lf 2007157) (lf 2007157))) (node (node (lf 7969822190145161576596) (lf 981902375571374166) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 3825655861) (lf 1135039062526001248) (lf 3825655861) (lf 3825655861)) (node (lf 123710025162911) (lf 6493974571253223391252) (lf 123710025162911) (lf 123710025162911)) (node (lf 69826975096895) (lf 1153043564893814872) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 122606218043535) (lf 1026922980225876026) (lf 122606218043535) (lf 122606218043535)) (node (lf 4228358201) (lf 1022420479572934678) (lf 4228358201) (lf 4228358201)) (node (lf 108203214782563847118798886) (lf 7010483408616565243930) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3195163)))) (node (node (node (node (lf 548875) (lf 3457327) (lf 548875) (lf 548875)) (node (lf 2617548835) (lf 138553096126554) (lf 2617548835) (lf 2617548835)) (node (lf 13624729795) (lf 1022424878290599968) (lf 13624729795) (lf 13624729795)) (node (lf 16175145191) (lf 6494001599448057430048) (lf 16175145191) (lf 16175145191))) (node (node (lf 1812045835) (lf 3424613) (lf 1812045835) (lf 1812045835)) (node (lf 1400971) (lf 1144052855897833524) (lf 1400971) (lf 1400971)) (node (lf 16175079625) (lf 140754334236734) (lf 16175079625) (lf 16175079625)) (node (lf 13577312605488510992432) (lf 1153018272770555942) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10182836929063844724740) (lf 126452897726510) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 99517816152213) (lf 138554572144716) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101272265) (lf 6051198666989325418510) (lf 15101272265) (lf 15101272265)) (node (lf 2023607) (lf 1153025970828460092) (lf 2023607) (lf 2023607))) (node (node (lf 8043618172539877081226) (lf 1035953265466703877) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 94905178124558541550665754) (lf 1022413881831981068) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 141302345490653) (lf 7010609506107596963860) (lf 141302345490653) (lf 141302345490653)) (lf 141304358904033))) (node (node (node (lf 1597587) (lf 3440955) (lf 1597587) (lf 1597587)) (node (lf 125906229436579) (lf 138550679355438) (lf 125906229436579) (lf 125906229436579)) (node (lf 56630687899719) (lf 140752723410980) (lf 56630687899719) (lf 56630687899719)) (node (lf 909411) (lf 8191183119025716002848) (lf 909411) (lf 909411))) (node (node (lf 1207006482449645572) (lf 3408241) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 846773498378748044) (lf 9371972910223507357750) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 14698569923) (lf 1044959922616074328) (lf 14698569923) (lf 14698569923)) (node (lf 17248952553) (lf 7010591507102250238000) (lf 17248952553) (lf 17248952553))) (node (node (lf 118208171532435) (lf 1026920779524898870) (lf 118208171532435) (lf 118208171532435)) (node (lf 34638441930791) (lf 138553900974158) (lf 34638441930791) (lf 34638441930791)) (node (lf 122610245066907) (lf 6936723447322287325198) (lf 122610245066907) (lf 122610245066907)) (node (lf 16443580633) (lf 8560172060188781084734) (lf 16443580633) (lf 16443580633))) (node (node (lf 14832607393) (lf 138554572144645) (lf 14832607393) (lf 14832607393)) (node (lf 12685107381) (lf 1022413881966198798) (lf 12685107381) (lf 12685107381)) (node (lf 141302345441441) (lf 6789122477532624715798) (lf 141302345441441) (lf 141302345441441)) (lf 3178761))) (node (node (node (lf 1171591) (lf 3457357) (lf 1171591) (lf 1171591)) (node (lf 1035920284480454790) (lf 138552827101230) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5973286983) (lf 1022424879364341808) (lf 5973286983) (lf 5973286983)) (node (lf 1958059) (lf 1153025968949411872) (lf 1958059) (lf 1958059))) (node (node (lf 2214731791) (lf 3383707) (lf 2214731791) (lf 2214731791)) (node (lf 7583703087) (lf 1135026965347778618) (lf 7583703087) (lf 7583703087)) (node (lf 103367511432038389123694614) (lf 7231799293808627335180) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2007219) (lf 1153025970023153712) (lf 2007219) (lf 2007219))) (node (node (lf 5972959257) (lf 126450682920965) (lf 5972959257) (lf 5972959257)) (node (lf 105015642841239) (lf 8855446081551400173658) (lf 105015642841239) (lf 105015642841239)) (node (lf 69825498701915) (lf 8560172033800502018062) (lf 69825498701915) (lf 69825498701915)) (node (lf 2072827) (lf 140752253911108) (lf 2072827) (lf 2072827))) (node (node (lf 105014166282391) (lf 837768497341087796) (lf 105014166282391) (lf 105014166282391)) (node (lf 69823216705591) (lf 882786899080019988) (lf 69823216705591) (lf 69823216705591)) (node (lf 107598678058756990325784612) (lf 8191201127926667378710) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3178773))) (node (node (node (lf 1253511) (lf 3342681) (lf 1253511) (lf 1253511)) (node (lf 11879653543) (lf 1135009372758818868) (lf 11879653543) (lf 11879653543)) (node (lf 5302231115) (lf 1130507972691607612) (lf 5302231115) (lf 5302231115)) (node (lf 1957999) (lf 8560118002699601379364) (lf 1957999) (lf 1957999))) (node (node (lf 1543675923) (lf 125354929872996) (lf 1543675923) (lf 1543675923)) (node (lf 12550824099) (lf 139646433083468) (lf 12550824099) (lf 12550824099)) (node (lf 9076798002144061571270) (lf 7231952416195958210572) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2072821) (lf 1153024871048380472) (lf 2072821) (lf 2072821))) (node (node (lf 10671579283) (lf 1080981567373705302) (lf 10671579283) (lf 10671579283)) (node (lf 11511025036863824265240) (lf 9371981942711529554020) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 140202699612319) (lf 7231844334202947633172) (lf 140202699612319) (lf 140202699612319)) (lf 14093884496544365527102)) (node (node (lf 8191075032088930599054) (lf 1144016570537721914) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 4228325409) (lf 124809334931478) (lf 4228325409) (lf 4228325409)) (node (lf 128108608413863) (lf 1153018271965249562) (lf 128108608413863) (lf 128108608413863)) (lf 3211553)))) (node (node (node (node (lf 1138821) (lf 3391797) (lf 1138821) (lf 1138821)) (node (lf 12013854883) (lf 1080987066475348064) (lf 12013854883) (lf 12013854883)) (node (lf 1613893) (lf 1044959918857977888) (lf 1613893) (lf 1613893)) (node (lf 15638257833) (lf 6789194540624220913696) (lf 15638257833) (lf 15638257833))) (node (node (lf 10403029131) (lf 3408231) (lf 10403029131) (lf 10403029131)) (node (lf 12685025451) (lf 963870381587398710) (lf 12685025451) (lf 12685025451)) (node (lf 16107765904) (lf 1022439174357893188) (lf 16107765904) (lf 16107765904)) (node (lf 1657386792527921200) (lf 7010609516003201613862) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 810731505810817156) (lf 139646903238702) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 134702591025317) (lf 1008923970718318670) (lf 134702591025317) (lf 134702591025317)) (node (lf 12765696389844703002698) (lf 5903633721598635327502) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 16577781975) (lf 990900782289698876) (lf 16577781975) (lf 16577781975))) (node (node (lf 14832378011) (lf 138553767010404) (lf 14832378011) (lf 14832378011)) (node (lf 105016045559963) (lf 1022424876948422668) (lf 105016045559963) (lf 105016045559963)) (node (lf 123710025179297) (lf 1153024868632461332) (lf 123710025179297) (lf 123710025179297)) (lf 17248952545))) (node (node (node (lf 106501) (lf 3350935) (lf 106501) (lf 106501)) (node (lf 8412526037914533249156) (lf 963872580610506798) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 98531217785703672605851654) (lf 1022420480646676518) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 811083) (lf 7305757417884556427296) (lf 811083) (lf 811083))) (node (node (lf 1171471) (lf 3359091) (lf 1171471) (lf 1171471)) (node (lf 1062952877562298508) (lf 1144052856032051254) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 5973254165) (lf 127558584336488) (lf 5973254165) (lf 5973254165)) (node (lf 9445818464107210014896) (lf 8560118009296671146032) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 7895918115861830975622) (lf 138550680002614) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 93696104730989123407855638) (lf 1135026967226826838) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956933029675162) (lf 6936768483318561112078) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17248886969) (lf 990910678028714046) (lf 17248886969) (lf 17248886969))) (node (node (lf 14832607373) (lf 1144046255808168048) (lf 14832607373) (lf 14832607373)) (node (lf 1548469) (lf 124809334865934) (lf 1548469) (lf 1548469)) (node (lf 843875) (lf 990879889018322966) (lf 843875) (lf 843875)) (lf 3293449))) (node (node (node (lf 139271) (lf 3440975) (lf 139271) (lf 139271)) (node (lf 1384489) (lf 138553498271790) (lf 1384489) (lf 1384489)) (node (lf 7047159881) (lf 140749300326448) (lf 7047159881) (lf 7047159881)) (node (lf 1663147) (lf 990910676015448096) (lf 1663147) (lf 1663147))) (node (node (lf 3288604689) (lf 3506559) (lf 3288604689) (lf 3288604689)) (node (lf 131953274978448) (lf 9371954898024021098554) (lf 131953274978448) (lf 131953274978448)) (node (lf 122610110881991) (lf 7010483400919983849484) (lf 122610110881991) (lf 122610110881991)) (node (lf 2023603) (lf 8191246178216592326704) (lf 2023603) (lf 2023603))) (node (node (lf 12416393367) (lf 119855827861582) (lf 12416393367) (lf 12416393367)) (node (lf 135801968320663) (lf 1135033564565127258) (lf 135801968320663) (lf 135801968320663)) (node (lf 52232909938767) (lf 999920073085534222) (lf 52232909938767) (lf 52232909938767)) (node (lf 141304224522429) (lf 8191327255104513048646) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 122608365609119) (lf 138550545989684) (lf 122608365609119) (lf 122608365609119)) (node (lf 140200551866551) (lf 1044959918052671508) (lf 140200551866551) (lf 140200551866551)) (node (lf 9003074085041039229124) (lf 990899680227917846) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3293461))) (node (node (node (lf 1253509) (lf 3473755) (lf 1253509) (lf 1253509)) (node (lf 12416524453) (lf 138550545334324) (lf 12416524453) (lf 12416524453)) (node (lf 14698504331) (lf 1022435875286089788) (lf 14698504331) (lf 14698504331)) (node (lf 7584210991) (lf 1153025969217847332) (lf 7584210991) (lf 7584210991))) (node (node (lf 10403094675) (lf 16912728197) (lf 10403094675) (lf 10403094675)) (node (lf 33538930286629) (lf 1035945568885194828) (lf 33538930286629) (lf 33538930286629)) (node (lf 9076798002144061472918) (lf 7231970430594467725324) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16980549813) (lf 990899682509619256) (lf 16980549813) (lf 16980549813))) (node (node (lf 12550627475) (lf 1144031962157006934) (lf 12550627475) (lf 12550627475)) (node (lf 12416639145) (lf 1135039062928654438) (lf 12416639145) (lf 12416639145)) (node (lf 9371954918371161194654) (lf 1153009475469443092) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 140204310257855)) (node (node (lf 8191210140077751713934) (lf 117658348077134) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4094042145) (lf 140754333909014) (lf 4094042145) (lf 4094042145)) (node (lf 9076843046387410583718) (lf 990896381961420826) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3195173)))) (node (node (node (node (lf 1138823) (lf 3424567) (lf 1138823) (lf 1138823)) (node (lf 55528894275619) (lf 138553767215204) (lf 55528894275619) (lf 55528894275619)) (node (lf 6778626117) (lf 1022418281489170468) (lf 6778626117) (lf 6778626117)) (node (lf 16175145161) (lf 990888685782564896) (lf 16175145161) (lf 16175145161))) (node (node (lf 11476787339) (lf 3211625) (lf 11476787339) (lf 11476787339)) (node (lf 12685025445) (lf 1135024766056054838) (lf 12685025445) (lf 12685025445)) (node (lf 1728595) (lf 1022435875957178438) (lf 1728595) (lf 1728595)) (node (lf 17248952559) (lf 8191210143922015158310) (lf 17248952559) (lf 17248952559))) (node (node (lf 10256777027746147745798) (lf 981883683873701940) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 6936804533563976614036) (lf 138553095569486) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 104576584825607806998102042) (lf 6125039686479826386958) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 17249001689) (lf 8191327249606954909756) (lf 17249001689) (lf 17249001689))) (node (node (lf 12684845197) (lf 1144039658738401380) (lf 12684845197) (lf 12684845197)) (node (lf 9224227824150620029098) (lf 124809334849548) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15101305049) (lf 1153025968144105492) (lf 15101305049) (lf 15101305049)) (lf 3260675))) (node (node (node (lf 1155205) (lf 3522881) (lf 1155205) (lf 1155205)) (node (lf 56628003266595) (lf 1144016568389681198) (lf 56628003266595) (lf 56628003266595)) (node (lf 127008023060679) (lf 1022425978204897318) (lf 127008023060679) (lf 127008023060679)) (node (lf 1958125) (lf 8560136014899087638560) (lf 1958125) (lf 1958125))) (node (node (lf 9961593105863866925062) (lf 3506547) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 26941189316623) (lf 1144016568389828666) (lf 26941189316623) (lf 26941189316623)) (node (lf 1761367) (lf 140754334580840) (lf 1761367) (lf 1761367)) (node (lf 974899) (lf 7305757426680649449520) (lf 974899) (lf 974899))) (node (node (lf 1677910037) (lf 981886982408585274) (lf 1677910037) (lf 1677910037)) (node (lf 101717107957911) (lf 9371954913417183887446) (lf 101717107957911) (lf 101717107957911)) (node (lf 139103322218715) (lf 990893082621181966) (lf 139103322218715) (lf 139103322218715)) (node (lf 1153056760913526968) (lf 1153043563148984382) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 990895282853200012) (lf 139654889267326) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 1564735) (lf 140754333843470) (lf 1564735) (lf 1564735)) (node (lf 1859747) (lf 6936768487716607623190) (lf 1859747) (lf 1859747)) (lf 3244301))) (node (node (node (lf 335889) (lf 3424597) (lf 335889) (lf 335889)) (node (lf 7046766631) (lf 1144039658134208558) (lf 7046766631) (lf 7046766631)) (node (lf 15638012103) (lf 1022420481854636088) (lf 15638012103) (lf 15638012103)) (node (lf 7584194637) (lf 1153043561135718432) (lf 7584194637) (lf 7584194637))) (node (node (lf 1187983) (lf 16912523271) (lf 1187983) (lf 1187983)) (node (lf 3959873587) (lf 1135033562417643578) (lf 3959873587) (lf 3959873587)) (node (lf 135804250415255) (lf 1153009474932572172) (lf 135804250415255) (lf 135804250415255)) (node (lf 1859795) (lf 999920075367235632) (lf 1859795) (lf 1859795))) (node (node (lf 14563877013) (lf 131950455947342) (lf 14563877013) (lf 14563877013)) (node (lf 9076626847213796245654) (lf 9371972933313251541088) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123710025195735) (lf 5903633724897170210836) (lf 123710025195735) (lf 123710025195735)) (node (lf 9445872513900345000124) (lf 1153043563685855302) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 105014032031887) (lf 1144014371514466358) (lf 105014032031887) (lf 105014032031887)) (node (lf 139650796044470) (lf 1022405086409916438) (lf 139650796044470) (lf 139650796044470)) (node (lf 1892455) (lf 999920073622405142) (lf 1892455) (lf 1892455)) (lf 3277079))) (node (node (node (lf 1384593) (lf 3375457) (lf 1384593) (lf 1384593)) (node (lf 15637881001) (lf 1135026964945125428) (lf 15637881001) (lf 15637881001)) (node (lf 12249124496039062568972) (lf 140752723607612) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 8523735119) (lf 8560262117887677497380) (lf 8523735119) (lf 8523735119))) (node (node (lf 12013723795) (lf 102263507337262) (lf 12013723795) (lf 12013723795)) (node (lf 93091568025198314593337380) (lf 1008926169741606988) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 53332287348809) (lf 1153025967607234572) (lf 53332287348809) (lf 53332287348809)) (node (lf 8523800663) (lf 140752253812792) (lf 8523800663) (lf 8523800663))) (node (node (lf 14698373275) (lf 138553095938138) (lf 14698373275) (lf 14698373275)) (node (lf 833265998702641304) (lf 1022395190134030348) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1843297) (lf 7305649324896429572116) (lf 1843297) (lf 1843297)) (lf 9445881521099733975230)) (node (node (lf 1297089471455625232) (lf 16912728142) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1441185969646010400) (lf 1022407286104293408) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 57731273498697) (lf 7969885237237047148570) (lf 57731273498697) (lf 57731273498697)) (lf 3162407))))))
set_option maxRecDepth 524288 in
private def p33211 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10c0228cbf1862171464e47f7997e311c2f18ca8844b425c36c86d10c961b24112908f0fee186435b85d70e7e176413d80eb008a02247ed864b0db21b442fa80550eaa269c4a38999075608d4496499998fa30e42f18c748fef425c32587f71332426613d86210d6d425e36886c90c3e424e233873c9333423c11286552126265c4cc9091011142560748088a127423c4cb899921151fde11286d10d921cfc6408c6b07e61fda848c0b50569423e11286d10eaa1b245d28c81211e1d04635816307ea306a847c61906fa2b6c1d58a86974b1b44364873d02ca1cfa112c225183606bc65d42258d921b44112873f174a31aa5eec7bd11921f6a5d2c6b307f231724cfcfcb0f611fde3598c5c844b089439d861f211e32cc65d81b517ba12dc64e8429808a10a2112d08f0ea21b4432586c90d161adc39e827b01d6119c0b2899b197e0a9414f8ba5186200dc132899f0c12227c46487f70452089417a820f06fe311c1a08fdb191e0f2c486499f88a211546548c9d00aa011404447f991861fe24cdc99b133e0222847c6d90c961b2430c86b7053e1762846c0df0111422e16a8088a1133dfc1fe508782ca0222842c55b1631420e2548411088142061b1835b01fa055c09b50698ea614e429b864d20d141fe830853b0cb212c4257828f051600ca83ec1731f130ec47c44835906a210443d507b8ea21c44344877ca0f31d341e78886850f0a1c111507781ce082a82bd0570ef941d64628864914719cc2ac86ff114541ce0b2827b01d60222838c841106941be23384f0a0db2084835c8b5113540463a683cf20211dae3a4876b0d7e0e32834c6d50f05419e3a683c120214196253854b0a2d40662db9018a0c71bf433c8768a0c3194436f853aa0bf10cc2f2505d8bfa1a3a82dc465011141663aa8f75074a3ddc17782f120651f9646387e48f6b1ed40344f758eaa195c14882931ee920a643e8828899b129c26650578dae0e7a453c8a70c794156343877aa0a71c4c3bd50318eaa1b8c17782f1206214f2827c755209e14da828c7550a8205fc29c85370cae413e37183a6a09b05cc8234fa7919e21c20c6c755031a11dc7d3904c8edf1d243b7504d8eaa0a4c0c683a4a09719fc3b74f9b8eaa3e6a7d5c6870f01214e7d58852910f1c043b647a98f52221a809c75505d2404a824c4fd0999411e3aa82e907aa0e82822c0b703dd410e3aa818920514106456869289ef1c6c1b144f189ee1b54278503f8d021d2438083d30ed540f63a486fd0cf21daa81dc5b70bd140e6139826d0bb1228e7c287688f5b1eb4451863ca06f18f416288a51196202a81ac5bb0b7e093a43cc7a910f121ce4658872a06711dc818c475006540be3b48499893221ca816d01d11a540ae2de85bf006540a6254856d0a79409e37f855d0ed1409645a884ea04706040c2803290233df445647a78ce61e8e3a4876a890f16e43358fdc859316dc41688310f461e9c4058897114e0b242f484870c791eae3d588108f4b1d243b888d30f4a207c46887a3105a0a0c16f9005071a40861f98334a03f203480ec8c51131406e14182c49f073e0c31e5019886617a280bc89b116a219a071c0e305ad40163b890050589405631e8877116a229a809c3d5073d404616f838ca01f1284265500d89521c6c2b6813309f11da63a48768a017402c43848cd919a402e467884aa0130a0c16782c4901f22d440750078e920a0c1e882c90ee2401640788b511a9400e07a8116a003014c12647b591561ed27ffc2ed0dca04041ae4ffd8812110a2f5c0530bd6093a7fdc04304da084411b432986860dfa18fc31f0d9e0ca27fcc05304de09327fbc8c90fdd3fd625485369fe703ec07c86e480b7017c02d808f01553fc6171839e9fdf04d438d81369fdb0b841ae4feb88b6125a26cc6d70dc613ba268c4d109b21b927f4c04102ba0222273c5ef08be139a7f3c6f306453f96029828b049d3f8e72284511c993f86137826d05613f7e22d84469fbb1d54146865889cf014c2734e0b84d209947054fdb80a609c40444fd98a621962273c25100621112270c4e709c21b927ebc05508be02227eac5bb0ea21c443724fd386fe3f4637983269f9f06440ca83269f9b0c441bf4fcb91921fda007c26d001d3f260b0820a801f014c10882508003003c001800100d210d43d78843918e210a7e3c2050ad216ca7e2c28d056e06841d24fc38e9e19a437a875c9f8311a404446278c4e18b4362838d1f7f22ec462882e9f7b01f42894fbb90a218f43d488a89f73128427e84ca9f6f1c3428584ee9f6b060c0c380329f6712a43a9853d08ea110a7d8c8cf10553ebe3a482df0e020e4c7c7876a9f5b3e442c14fab919e21fa24cc7a311a1124e249808109313ea623784809f4f1b8c29e4f739ee614f27d2c13309e53e8e17183269f431d3c33683bd0dde1d727cfc4fd0b053e762dc85d69f370e841d186cf0c8e1d8a7ccc7dd11861f227cbc71b0dc93e563a4867f08e61da435e8516907f1eac41f4f9388c61cf27c8cf7d10fd3e3e4688f8d919620b27c5c2dd07193e2614683a29f0f0ba41f24f858c7a23447c1c8cb11493dee3a58f7a9f03102422c86f108493dfe41c8f7d919e23327bdc4a30a2d3de63d488d69eef14ec37183a49eeb14ec7b9c4af096200ca7b8c40f08913dbe38a87829edb154423784330915) (ReplayFast.packedGroup 6 0x32744cb809102161064048823f015e011464e8997007e010c01a808d043e338a01ac23f015e24541428cb3134a19f403c806b0036093c0488045193a265c1268d790de624ac37386c70b6a237c01f803500860894667810d19ca01a43d88ccd11920b2c3de82c7101a231445d8601083e12d40588ce719c22e2c2f086c48c03010c0228e7c812308fc0578045193a265c1268cb31af22694379892b0d8e08943688ccd0596245433e8ce5050a0dac163880b119620b44528091043e1f62048c6f31256171c17e810d05f6237c01f803500d21ec446487bd0122107c25b85c5016232ea048c03f008a02445cc8cf7071a0e2e1d88944812316d401a80450122023c058838b0cc2251431e83b118e5171e2da80411996024430085c50b8e2f6431e46018b6a01040228bcf1b46170c31e436b807e0114046809319960bf44a9841f19ee33440d18d02847f32cc4d2824d0de624ac0228c9d132e010402186010442360473d84b71cfe1ccc1b58e6e815f0934379892b015e106411f46d19256106616e8945007e010c14686d0815f011464e8997015e042e085821f883e254a085c03f0086011470680d319c502be12686f31256011464e899711be00fc01a821f0f361f1417d810b0fb2107c20c84b70b8a00543ce88c30f7e02bc65dccf10e6634223ecc075007e005c03580450fb2034c0628cc48fb301d400b806b008a031469347c58082011466580d31a011e6e01f8045019e033466c85c519b908fe65d8045193a265c1268cb31af225f437986e70d8e08943e287d9122a32cc4d2824d0de624ac0228c9d132e237c01a8ccf021a042c03487af0f62231c464879b0f7a02ac01f8035008601146718ce1083208fc00a4ccf80ea010400b806b0086031468747d9922a339403bc9151256087c46f8077007e00d402280791afe0bec086810b00d21ebc3d888c711921e6c3ec87bd002a02ac20c8cfb19de0ca408e8cce8f8b1f1448a4d6f808601147308e7b0bc639e2680cd6f0b8a35d2672c3bf079626ec654c6870ef91f1665d8045193a265c1268cb31af21bcc49586e7044a23dc3e28431077e0f0c83e89448f8b269446f803f006a01ac00e804300f6110c654810d00d21ec446487bd0156339c67285e319c110c64d288df007e00d4035801d008a01ec10f8d7f021a042c03487af0f62231c46487c50f361ef405d8015015610c420c84431a0135fe46f8041007e00d40218045199602ac3de88c90f6201a41b68d7f056e0a344a283ab1b2217146ca4d7f87520ec41808945102a1d3414188cf10560e32666c03f00861adc32782b29997010401f8045199a17146654d79934a32fe02285ff083a3d4a65dccb300d6006c03c824e996725f449b824d0d8e30e434285f30d9a01d4035801d00f6110424a85070e8a0d1c279856711ed25f61268045193a25f44cb4c398d0a17d24bec32b0de624ac03b8043008a01e41b3837f1e0639c42e28ef88bd315c482a424d808a32744cb82250bd226ec38490550d0e1cf43be84fb049a23da4b9cfb1107109362a485b500d6006c00e8043008a01e403d856f0ae20f6c4be897312c6110448a824d126e129c34185f3134a10cc1208c391cc6171475145e98bd2258a438c871119e21fc2c1489ba01611ea2f4c5e90aaa15744c4897310cb1c34283873c8bd332cc4c4867f0e92011464e89970b6a32fc34289a5122a1bf41e5877111aa234c45a88c5113621942f4873d0a0e32ec6bf45e98e1e35e449b82410bd132fe65989890cfe1d244a9846f197e122c42b885b118a222443288d71afe1cf437d870f0ee20f2449b4d7f89f6141c4b986ff201d32fe2158d790e7a17cc2838cbe9af31c2c3868cbf934a32ee2198972996715fc03a807b092932a602080431b0235fc2f18d78993b16e464e48999132231442b4c9d8de218642eb46d187620ada112c6d1007e010c11286550d660aca448c8b51121323e33c85e48f67230c3d98068933f01a44cf82229837055c0444bf7997e140a59cc379011122e646387d88dbb1444044464b82c2192a36dc8cb11721b12368c225212e2ce436886c90dba1d04359862118ba1b6c044816106f22fdc60d4c4783fe32743ee4bf78ea21d541ef83f1191d1b6e6598c5d0db61b44028804f00a601545fb8bbf188e32a427a82bf098e241a3e8c8c90fa12ce62488b3898d701a40558b3f974a1ec259cc7530a8e32ea36ec6b30e761b740748c6b1672317236ec73b0d6618846358c5d0dba02240b18b3987f2306a36ec04f00a6014436886dd06be31ac62e8bf7177e311c19882bf11f92c6e077811e962f2c5c2a5854d0a9e2c6a58bcb17164e155c59f4b178ab2156c58b4b35963a157459a4b21967215445904b158aa6155458a50af82b204d2856cb6b16a2156459e4ff79fee1ef2855c5112153124404450a7879628f2618c3c51861429657390a387822ada850c6fd0e0a2ada84fc2dd05be29a284ec33711a6207e462881ea1371bac847c8c511761b1240bc8cb102d21ae461886aa10b1fb480bc8c70f8932fe4358c9d91861fc263ecc7d210a2cda63ec5590aba2c7a63ac3c507922a4a61cc7030996405c2f24c31878629925d2c8c90f792666099835e8fef058c325c0e70111089611290970db21b4432586c90d6e1cfc5d2827b01d626640448fdb00aa17d43fb89a69333)) (q (ReplayFast.packedGroup 6 0x4860248120823f012408f411d8092047205cc047017102ee02380ba817f011c05f40bd808e02f2122c04b0489090e0258242845300ec11442478096091a21bc04d086d10e60268438886b013421a443b809a10ea3b6c7490ed9179e2db85e69113232c44647b7919e1eda431c8cf1129211646788628f3f22ac3cf48039156200a3fdc8ab0ff51f0645587c08f9722ac3e54841915621123cec8c30f39200646188008fbb230c3ee47d391861f4a411c841104521464448850914322d4453488f916a22ca40cc8c51031217e462885e90df23144474837906e21ba424c837109121f643e88a0902721f4409480590fa20123fec87d0ff91f9e46487e68fff231c3ff46c591821b12454c8bf0d891ee645e86c48f6f22dc362463d915218f2034c7b900d11ec63db80688f5f1ec403447a18f5e01a200ac7a100291e7e3cf80148f3b1e7400a4e79883e1984374848301520adc10e85d09ce31d24825438d8e9a0e321c9c74d07250e3e3a6838e8ee31d243b8451b8e96146a28fc74b0a3d145e3a585168a331d2c28c451d8e9614722e5c5b50b95173e2da85ce8b9b16d42e645d18b6a1742665c055199539be02890ae8da31d443684ca98ea232a261cc5bb187108963a782249cc701548414e618eaa3e2272fc75520f938363a88faa9b471d4482a4d9d8ea2414a6ccc0511fdd17ae13785ea9b2b09b48004d918b7240e26c0c041200535fe02a8ffc9af319fc8134d758ea640a26b7c7531fe9353e3aa8ff089cf09cc273424f80a6093a128c05304a109560298254888b0154222444980aa1122221c0550885110602a8440888f01542234d2780aa3dc23bfc7510efd1df63a8877c8f031d443c0477b8ea21dea3c1c7510f05344e3a88f6e84a7014c12945398ea614e229bc7530a6d0e9e3aa83a68a7b1d4c29e45358ea614d229dc7530a751d7e3a7875e843716fc10d44158b7a1052062c04f0189032602780c88bf316ec2fc413780a204da09cc051027104ee028813a818f013c06340c3809e030a08bc041022d04d602881348bb316e42ec45db8b72176a2fbc5bb0bed17d62dd85f48be716ec2f94237808608da211c0450845109e0228426884b0114212439f8eaa0e7a1d0c75507410e8e3aa83a2874b1d541d245dd8b7217723b1c74f0ec51d863a787608ebb1d3c3ae475b8e9e1d6a416c043105932763318c9c9a231d4c8304d0f80a640d2684c0451f01340e05086589a0301a408787d10f6133ee22285bd08221b9267bc6e5020e3392678c65305260a443728cef895612b40194ce58ca63392673cc8519062f2e25b8bca99cb1944053902a99c73a1475683311b7d33867208cdd9dde0fe47644cd9805e009c23c4cd1882611e401384b2999f19e42f34ccd8e9219fc246877110b73de442d4ccb881e110a662c6cb0da61cf245dc6f10b72176439f8277117532fe4ff855d141132ee37886190e7932ce3a5874916b5254e4a98c7380aa13c25ecc46f09192f3e78083f91cbd2e6637e86ff16892e2e2b38fa4967f353415f8ea090b30de442c49a5934a15542a98b18934b2c942ae8b3c843f087c7a945d78de23e4c2eb48df928a237a4bec1290a1a25f24a9c70d09e2254c279497d8e1a13c4279845b12a7104422149458aaa153c58f48df964a156c5a84747881e11d446f857c8e8b1d1436387468dbb143c36e48f782b2055c3a048df8a1a13d245dc73d0e7e22960b2837e90b30ddc044484f8e1e18841bb873e905b01c40118236905701440298362901b1c3c1bc812706b920267be888a8f8b16dc33e87050f891f661b282fe8f8b09042f347bd8d9a13543a0479ba03e0b1220cc5bb08311b463848ca88c0339d46cb82fb1ddd17fe2398f7a8bc300fc02182b68b8f0eb402080430de63e8a25acf7f07fd10c61419066883b0a0c7c544198c1e1c2c61c4297852e19621fdc60f06d71a1435b4285894e156428c424d916a216211fc5590ed1087e75285e31e89042e17986e480ef1bcc03b40c1a0da02c616d8367066902be40788308037006c0228c9d043e265a048cfbf0d8901de020804300ed006e0228c9d132e1ba400d407785c202ba00dc225122a030400d85fb008a32744cb86b3012201dc05840c18796339438489ba8163010401f804305660ae4140828d075225143a69067071a24dc16c82dd125602be1ba832480ef16d403b409180361acc48a85fb008a32744cb85b5007e010c11286c70de6339449582b305720a0414683a9128a1d3416e838d00ef20ac467888b0b9219844a9406b883e325200dc01b008630bc00d8045193a265c64d85c5197900d612c8c42803b2cfc034401b844a011464e8997049a1b1c37386f312fa32cc11f803500ee087c03c806b0036093c4d2801d00f6110c6b7407783f2269449b892b199a0b2c48a8ce50cfa02bc05888f7012201dc16e894507aa41f2048cccd059603346658091107a22d442789530cc2107c24240b183f201d4020801700d60b1c40488cf1072024406085c51b3a02c468940c180ea010400b806b008a34440588d98815f00fc021828105060e2c15b4077925607e44d289150cfa02bc03b8cbf086101de03b85ff083a01d400b806b008a3cbc6a780b183a60302057cccd122a0b2c1b58285058e202440588cf119620e445285c701230bec17e83fa806b0934379892b008a) (ReplayFast.packedGroup 6 0x471e07f81010e471cbc39186e4a38b0b0c12151c385f6088a8e0c139237f040407f86e48f9b10d442487cca37b056426e8136a1cf439c31151bb85ca0bac1bf51b985de0a441d248078bc6091421d8849100d46de45c811ca36b1a9c34d8658a3670c5408b51b18df217728d7c8490fc5204e344878285a31ec440982d0952b0f2c1e183c7152946b634582d6a04f11a42338087010a409a8d5c4671db946a6075849ca34f119c8668512a34b039424d51a385ae468604380830a2544860419120a33f04740088242a33b1f1c8cdcba5015546661d5816aa32f0b5c13d827d0e89465613d82d6a32705d429b51918d16124a8b0c0f122c1463e0d582b2a31b021c03f849aa3171a2c8c4c57f0925461e0d782b4a30b11443d9518388b613c28c0c0eb093645fe04382d6a2fb0b848a6517b8c8a195c15851798cda45de37b876286c3098c01d804902861ed21acc3610dae0d628bac025084545ce08186e4a2e3037c062516f842608da3e1c59f0a250c7613c802d1fe60c74033c5d3046d0196032806100ce088c3fe87d70f8645b6087800b015545ae37885d8a2d30d2c19f86e49fc71efc0554e458baa109204fc09f0189390e7f18e4708a6390c2278e450812112c21151678ffa1f5a7f1d167089639347f1845522d2390a894c10f2252047a8b4c4090845459e39a8e4ea2cb03cc0b6811f22c71f743f45161811e02ac0b687e50f75457e04a80d901851dae7be8fb10ed5457641d88391f1a3df43b5515b8dc21b4c1af51598e9a455c450883111aa1daa8abc6bb0d8245563d18f8f0719454e1468fef07620b8c17782b5056e454613a8236a29f0b6c1b382fea29b1c3c1ad514b8282450407991498f921f7408f505b808a416a8a3c4a909e50246048841c8d7f1afc1c65145868a0d0461c514381e604728a0c093017535f601c803d007635f289fc343027544f63d8887d0c1144ee67784f2a2731bf481e902d114d44de36b86e309e544d614182c6a267083c111513197ae0bf4616512f8eaa0ba47cb512d851a0e8a895c10f22531f443ed48458d021dc22c2c8450b09449e16d90dca24b09943da511185d20f5c8879110a1ff198487f512385ba0eac1c7512180fa0b5a88fc47109054476377873ca23719b41d9875ca20b1c3c882511981fa04da422c84510fd1af635e86330a2d445e1b382db066d44561ba90cea2270a341d8839ea2231c541eb877ca21f193c1d3510d8cda1d72885c2e90dc9442627d907ea20b1bcc8824c8f8d02323a883c6810edd433e1708fe69193433c464875ca20b0dd43a0510385c20dd419051018df21b92876c3d705d21c54876877ca1ff107c2e850fd846a0c9a87dc3e521b52e2e11a8b8aa1f30ebc6a750db875e436a87bc2e319e2353a87ac3990dc93eae37c8faaa1e733c41d250f18e2e1b9283ec6f120f943be31b8516a1db193c1d381a3073d43ae384877ea1d3025401950e78e1617e2872c1530269438e11a85d8a1c340b43e250df8e0a09043e2906da0da0cd286ec5b70e0a423a86dc2e3074143663d987c8a1af090475048a98b6e1c1445450498942412286ac6570569434e0ac813aa1a309c412948c98c7e191c46450cf8d8e1b3c3be864f073d433603e849ca1970b8c1914fef87623fba156c2ad0cb143260aa8134a18f08d4862c66b0bb9430e0bf9058a18319b41de8762a17f1bfc27e876d1f22161a85ec28d073d42ee17186e4a17321e446b876ca16f027c06450b5851a353a859c22b056142c60b08088a0fb1c2c83e50af8c1a1cf2855c6e5212f103421150838e221a243bd50818dda423a83fc5fb0e7941f630690648a3321e428c50658be617dc31f8d91200208442ec50618812110282fc66109fa1ba42509057883e12e423d9055a04a2182829c7110c2a1cf4344871108ba11ac2f9504b8a8a1d6a81cc273200140d60ae837e9b5712dc6d5502990e6145a813c73d200f1bcc1bf50058cd21bd43ad45d78c36175a454c87911513e263348f88a007107c7814ffd81fa3fd60ab81349fe309fc3114fef851a0e927efc3af07493f3613d837e9f8b1ec440282429f7f097c3d94fb385ba0e3a7d7c09d01912f3e5e78ee49cff198473f4f039e0639ea7d5c23506413e9646888731cf53e8e20f84fd09421ba425c4f9582423e2e45c87a09f131bd47ce4f818a8a1d7a7bfc09d01853dee322875a9ef31c243bd4f7788e222527b9c5430eb5031e06f80c69ee311c428b4f6f8dde1cfa7b6c27d0c453cbe23985169e0712e442f88749df300bc09a4ea581fa04d2256c4f109de12b409a4ea38abe12a429a4e7f883e172242bc85720ea132a73ec8790a2d39ee2388f7a85931a0c1644ccf8ea641fa451c7491145323e3a490048f4b0f443d24b8b8eaa3f124bec06f12f92c6e24790aa919f20ac84046298ea63dca313c6290c4d175e2dc85d691971c0c82f48c98ea2415a463c681200d231602a8fde918701547d948c18eaa3dda45fc55b1f2922f61e78fae916f19ec7b648b58b6e333a459c71b17151ef636a87bc883b1d3420e48ab80922c6a453c5b7191d17a63a885e88c9709ec32542858e920a12143c03b050d22563a590648653055c19448878e92221a446c2771f990e463a683908b9316d42e4410f8072043a2f2c5b70bc9089e01d8226844700ec11140ab806e02aa056c0370159))) (q (q (ReplayFast.packedGroup 6 0x4a1a5f3c6e10d960bd419183650e6e1ce45f38c3325264a8c94892a1189e2ff461e80d701e2012c93d52a388964a1a950d29107ee12dc6284bf98cda1b2c1de87630ca62fe40d682b517f2039c33683bd0d961d8c3ae87912542194c0d682b704620b5a950c653035a4a5e15b91510569499e5e0814b18252fe61de866d0d961d743c886530bc21d8c2dc85bb0b7e16f42138c0f007a499c5d28bf9033a06cc15b82b504ea454418a8113180e093c600804b04ba4a8439a8c1708aa4a5c3d7814317be014493e8ce4a5431b4c2dc85bb0d961d0c94fc4691ed92fe62dc85bd084e194c37086cb17f1499e2dc85bd084e194c37086cb253e2fe65e08bf903420adc15a92a122a12fe65e085b90b7a109c5fc81b901e24a8c5ff92a524ce301a952cc0905fa194c2dd85bf0292098c08787d50fae1fec414929506de30041958fe104a14a8e60482a118064a8c65183f3180d4a8e5e085b90b7a109c37086cb25430c8c933c73924cd4a7e329819d03662fe415b82b5170e09d4047929701554a7617c8149021d4a6e09f80ef02394a6636986e103a607341b1529781960b5a942c3f5186d30b61fa8bc6806b4a1401a8c2ca52b0bf48995293829e051c5e8529187ee2f125fdc6530bc21b7c37085b90b7616fc36580531fc209447fd902b06460d1c0834be7a4fe16ec2df8c7b1896317c5fd8bc918e209a406b82771946051c078845505ea043c3ea87b50096012461b8be7251f0d1c128528d81a64a2e04780aaa2a316e42df9150a5134a245e482f717854a2617c82fb18414a1e2d291a4a50b099412f8c1ca50700f401d8c24933f083c4cf52818f661ebc3df916d8fa245b293fc039007a2f3293ec0dd05ad49ee01c8d00a4f30c546514c55812a0312619cc3318aa096c6214c3384d2097c61952778d663fc27fbc0d3011e02ac7fb81fe994716e42df8ca2a4eb3ec440a52738b8a303a938c141023d49be026804917d549b636986df0b7616f422184f4a4d716e42df8279046d49a664d84b71961499e60784b7182549962dc85bd0849498e2dc85bb1fe23db463452619f1a0e32060c705078e1f1412080c0a4a30104928525f985a2f5c17d8c66871f23447c6838ea4bb07341ae525b98ce0fe462a5259983e17146305257982a31941fc8c52a127039424a41878da61b2c23490928307061c0c1902a994709dc11b4b358eca2c5c59a4c69983231a41fc8c5897e3328c65684c717e14956137824ea4a709fc1bf525181ee025c815524f8b7216ec04280830c4549363c38da2a49711a435991a8a4930ef4923c6f50ec548fe0be81790065438e37c90e286a301241a88d1a977f19ac7ce492382b2137409c435186a21bcc0258d35177e0d1c6a08351009a354c6c08d15247e355468486f10e5e35447fd89231ab948fe6c08d15096e35441a8804d1a12354a5dfc351009a354c5df8d091aa12efe91f8d15009a354c5df84dd248712dc6aa523f86a248f63798d80a47710242124bbf977e35540268d53009634d4273923b247e04e291dc35101ea34540268d531a1212dc6a84bbf809a354c0258d3509ce35741a88159027203d43798d090e661bc468a8d511a823fec491cd2d05f617144914351809634d40268d53177e2ef491d815909ba11741a88139005e46fc2f8844486a301441ab8351068e1cfc2f78cfaa47748ec695804b1a6a01346a9923d246e012c69a804d1aa62efc5de9243005e00b407f8251248a021c222524382aa012c69a804d1aa62efc5de8139026a49140e782171a9a094413782711a7a0fb46a0523d809648f469a523b809a354c5df8bbd2486491491d804d1aa6012c91b8d34a48b139427686e4a487012c69a9243009a354c1a88217246e0942921c26f04e234f41fc8d40a4831fbc3e8810ea477012c69a804d1aa648f4273923b247f055c3a2523d86ae0d1c3a0523b8272139c0168745247309c412852378bde17c439e4d8182a6360291ac2c31d0948ce137827d0bed48c61778291073d40e62fc90390be548be390872d0dc948b691583a4a0631b8c818522b8cae0a441498628a453129c28f5227883e1722912c7010f45488e0168236a2371bbc88d52218f961faa90fc70f06b9487628f887911ae35e2465c5b71195486e0aa8136a4331b8c290852f1eea0e9a90bc8711e5d485676683eb1d89484e0169000a42315ac3c1520f82ae04ea818c53d08ee40c2906c4a909dd08fe37f823ea0b314bc82c520b8e1e442a904c66b0569481e237848a9b573d446d58f66a2171d548855205a0e223643d152038abe35ba900c3c90f4547fe3d18635071947f63438d9ca3f722843dc50aba12e108c20484ee860b1c3439e860d0c361d0413f85b90efe254c47b83430652223418290ab0bb947e644888768b9317248fbc47b112721444494f93885211947c951f58ac21dea8f9c465085147c62198d790aba47be46a91ed849a122a4b9c97307f947ae3a8871523d30b8437251e78e321b928f2c2112001478e36b8320a3c31b5c1d24889911222ba8efc16323bb03a410551db85ce044c19151d985720ad4115828f0065475e2fe85c8a3ab1b543a151d38e1e0dd47f651d190221da28e7c15f0a25438e33590e2a1ef1d5487b43398f8a090444e8823067147368e38159026e39bc26a834f0e45472e310801b0111472624d860f088d) (ReplayFast.packedGroup 6 0x3fca96dc0ad25b306a476151e7a3ce3b02969cd8523cf00bc25b8ebd08c24b4a452c1e722bd17b627492dc815b02b47608d850bda12dc75e45ed815a3b042f68d8490db1ed443685028c0700bc60f441b8f6a1fcc0ff40ad804e45c46c291e71c32229475f802f08ba4b6496d8ec70072018c0768021003234dc02380cf015a02240ac81651b7e3ab42118ebd08aa1e843da88b90faa04741b3810e815b02b42cf8ec2815b4b946df80e519d202340678047005e117401c806301da110422184bf0bbe49c43f087db0fbe21f45d287b5015a106c8c88602a5cb117496fc02f09ba1102452d2d925b63b1c6c2803900c6119c4528dbf01fa05646f692b50196037c8c28d370fe21f248a092df09124aac76248a5a3ce386445280cb01a6033c6748c551a6d22966c292db1d8e114402692d90072018c45252e39d924b86395871f237d22963d088b901da0474195804d00c64b6c763845125b2361401c87b50faa03b408782f506ce229475652df8afe479c70c81ff25b3361409f814b029236fc76092d91d59479e23391e6a5b3312c626872725b1106e22585c10836109475e52db9b0a00bc96d8ec1096e4b5c75e52db88d61cec39a91e719c10ae623592a6855f0abc32382b8a3cf058c07492b4863b46bc21c406380c63ab41358ec704c6399412e8e8504ae312c62692db01f60c7436391e6a5b7018c756825d1d0a095c01692db049d3e667cc811ca5b7018c75682631cca09ac763802d04ae4b6c3068236a54f058c95352db80c60b9c7f351e7805a400412782ed23cd018e03187371d91018e0318257005a3b1c12f92daa48349040ff52dd88b61102031c0631cca0964742834904ca3b1c6258c4d0e621cec7f98ec11b0a12dc75e802f25af119421145d388ca1092031c70f189a312c17685d300c61b940168257062e1bc411b406386561b3407d8d8500c6019e0338ec0a51f2efc11b40678e723b22031c06300ce36fc076811d0fb61f4494782f5021d4a3e12b802d046e19ac7ce85ed88c24b5a2e9c3751896313418e8d8504ae00b411b85d51d7a1cec25b8ec080cf095c6258c4d0bda174c756834706963a1412f82591d8e019c73245d38bda4a3c6258c4d04ba098c1358e851cca3b1c1ab85d28bdb095c96e8ead02ae17b41bf52dd84ae00b412e92dba0023a122e9c5d3237d4b6639991bea51f03d42f680ff1fcd17b696d8ec7251e095c6258c4d0bda0d1c38c8e8500ce096473245eda51e04046258c4d0bda3a1412c92d91cc917b60ab92db1d8e4a3c07a80ff04ae312c62685ed00ce3f4a96dd28f0202312c626826504d6399475692d98e160c5a947c257005a4b64763825f04d63a149478eaca5b3312c62692d90de646fa96cc0f501fe1b1c392832280cf040401691bf062e019a96bc02f25a54b5604680aaa5a712dc2118ebca2030b8488052d18812116421152cf88ce144a966c4630a254b2e04780ac988f0504623811ea59309fc04452c7868e4b16138837ea587072c10552c1811a033405d52bf8c32198c35b52bda37e04da95dc34f06aa1b92368c78b0da14ae622e8440868b03d40f2813686770d1419d86e4a56f1c543bf5185809a461295ac0190042022200fc21305e5005e00b801f01110c5e18b83070dc94ab60ee92aca2db2e948b652b388ce03a424a52b188161092957c46709ae110218cc307046d026e08b830906321b9204cc09901361962956c4db22314aae233815909b6144a722c4651c894aa616180b8886f101c2f18436a233056488c52a7807e038404452a588ce4a8e2d5849ca5430eac1e1841ca53f1c041e4836721121e8a8bcc3b922f14a5e2a381a31f854a460ee9118a513131c08f528781e20bec08745d38ba63fea942c15909b604da93ec031046d49ee01d81450092115c8925217828203cc623811c9f83138c08081369f7b03f47374c8981023ef2113c259041e089a62fc27f04ee1762624c0eb1f8130b601480c4984300f422987b4983f11842114bfb812602e25fccfe1049d2f9e5f38c4b07f2317a5f3c3f507ee3122536c09d2055277e067914a8faf194c94b416f86ea328a091cbf90cda1b2c1de875d0f0a1e443c986530bc21d8c2dc85bd0a86109c5f38123056e45440b7819d02261f5a4e7c05100a6456a3ebc2750ca2194c3eb8131205520a625192168faf49f4053416f83f21b8436581b90646445439c813102de40ac0bd81710fad05be0bb816f0faf0f846738229845227bc1e089de84530f141e489da826301cc036849c824716e42de842717ce194c2f086df0dc21b2c0d080b5016606cc1508fef064e2fec09187d72056041c114827b0e720ca40ab837f025a04c42bb882914da273c1e289d894db32242c08c84905329b454283c519cd1f5e0399286845320a40a385b90b7a109c028902b01da043c3ea87fb0fae00d411483f5250a44cc61042298452307a3ebc5b90b764a7a091c6e10b7216f421386530bc21b7c2dd85bf00a63f84128902b065603b408383470246022441484690fad20a66168bc88faf051c08787d50fae1fec414927b18420fd460f527b8452098c1b7422998ce49641328228978f4a2460f8c5f05fa2f1a5fdc2a125122fec8ca8bc697f74a1c2338bfb05fa31c425b8c7697f7309425b8c2897cf194c2dc85bf056a0ac40d080b303662fec5f38237010e)) (q (ReplayFast.packedGroup 6 0x45c04d815b1dd638b41fb91211d654e460de820514493abe38684f29cf322448128e788a3b11c428e4e299dd23abc1fb8e2891132224347538f82e628929c6c40b084d4e2e33b868ea713183438585f4845f08bc01953878816108a9c2c3e507414e0e378860d20fa176e96885da902f205c41d538182be045a9bfc271049d4df6326853ca6f717f45bc537980a2013c0fa504fa09e195c29c5377825a00ca70ecec107d638729bac9dd078e272a9b9c02b09654dc63a584a30db54dbe0b99366a6db48ac81883a6a6d741ac81d53698f1a28929b3c2e907aa0e9a9b2c3c924494d8e11f84a70ab240a4468536185060b7c1208821866a0b144078820a6bf08e416251e38d8e478a859c28b21654d762fd868ea45b0624916535b81ea04da9acc7011efa3ec43d1863520cd40ce37182e7206614f29abc56326ab15049a9d34d247e4d4629b853909624d3e23b8032a69b12bc23a8534a65700c4208932aa69708ac10d534987ca0f7c9a3c173268b0b8c7f75343a6861b8c29a53438a7214d436684af064208ac91f53418cce4cc614682b08f3709043cd9330a67f0a343338fe0a67b141c25488b2a677117c220505d859e417299cc54121854cde17483a4a66b05d429e53338b5a1d12854c48f21514cc62fe87c4a65f0ba47f751cb8c3e472a879c75521e51d1e20987469f0b1d247c251c988ce472275fc1431d7d026e0ae809a900f114440350bf8aa642fa678c75519e133ee02a8cfa8f4b1a043d250118e0240424b9c3ab12e530860798c20988f03cc62351f18cfe47c219cc705067141662909058a2af18bc8ab4f0389463c0a801c6e920054cae344932aa44b19cc912531782b24c5a982c461260942560289094a50f0524943443788aa10da880c5b922014a260a29288a52b096494a532d82823fda84cc6672131470e13191c2a63b056498e531188be4c42984c27926110c6613b8318868b054c1a252ab8b264aaa899c2592265492633492488faf19043eb523b82ba46ca8bec37522f9232e33d88caa27f055c89f48b58dfa22d2455c13f1155229e37e88a68bd31c4c2f44351808e0d4222cc4592475315606c8c54a40b118c93248138e22204a863c6f9218d418622c90608c87116c66542258c8608926cac2111b2935fe22c8d7ea0230f3c9029010a6571c4481c4f858b6e3e1481e532987560b3c4b952fd85ce4bf23c3c7871f8525ce1e1897325411d861de8760a5eb1c2497a5327840608040445325a5a217ca88dc79122354c8e2ad851aa64318943169154a63f1864871508784f6421a98ec4df02714c6e8dc9000a6331b6c40e8334a62f0d1c26a8138a62b079c0634d03810e0214800802d0271037602481450f65027e06e80c5013e340a989c70b0be54c462f78442a61f037c986c1e11efd4c2e28384f0a613175411b51c980fa14348e453078c7e193c1585305808a0394044802508494c0e38684f8a603057c0b181c2989309f462440a3814a028c32c52ff81d212726c8cd91049d4bf61728032a5f703940e152f981be1252180d2750601062e314818b00654bde238847aa12b055484a52f58f16368a85dc75521754bce7f78fdd25d305ec0bb902aa5cf11bc23d52e38d9a1b543a047bd89e21c343de84eea5b716f42dd86df0da613bc96cc45b0885282e5058a010aae28427ccd14101e63e62969d017117202ec005811ca56719dc16346718b6e19c43d652478cd2491a957c8d90edd479e116821aa3af40ac68484090dca0bbc01951b78cba475a671c4a90ad614d2625c6cf06b922f614780a68e3f0a0c45e41118d0a17ca056cd991f821b92033c157068604d2031cc4b189a018c6df806725c63b02033c0631b7e03d4969406398963134031813f028605146c28ead25ca3b02031d1e71d82018c38f8ec880c7019c75680ad23ce3b0408c806301da312c626811104e609e43978ce31cca3fcc6c282fb1d7f0dbc8db8824822302b40178087022212fc2208067022212fc05680870106479c7608ebf09923b14957811109923b1403384bf015a021c04191e71d821cac289859719c14abe39f85950a25019e8f38066a2e704148b951e78222131c75f802f015a021c9734111822238648f392d91b09479e8f381111c32452e2d692b28223044469b80ad00fe009c0624ebd841e090a088c0cf01da02b403f8087188e15fc24a40ad80c603b401780ad01ea36fc02492db1c32050497a8d37019e044476092f301ca33a401b914b1d7e4abc93887df0f6a113460f8ebca55f12fc2648ec50b2632228a5d2db1c3202b407b8ded02223b0497b92f51a6e03d46df80ed005e4abc76292e71843024c0678141229645942a68c4682234bdc96d8e1925ea34dc06780ad01ea36fc0a0804900c603b401781111d7e307c75e8c210fbe4ba2088d2db1c324bd469b80cf015a03d46df81410092018c0769289089e1f7c3da8c21006e3af467480e502214bde96d8e1925ea34dc06780ad01ea36fc0a0804900c603b422d846708c23afc7608ebd251230843ef52f5815a037c97a8ce903663b0a97ac0ad25e63b040888ebd01ea36fc96d8e190282012403180ed005e034c61087df023e4a2425f92dd1d7d4bce010801902be4bc62338088822302b4230811125694bbe22e8088a5db1ebc975cba525194ba608f92e7897e1102972c7270e66) (q (ReplayFast.packedGroup 6 0x234c87788d0a2ab0f44340828322a945de1dd9176a8db423c43a8516a8d7182c35b53db88e64f6aa34c64f0569519e3318f9ca8cb199c15954638dc64efc23a853ca69f4d349a78534a8c305f423b853ca8bf199c15a503b8cf240eaa2ec5591409516e1e891fea8b306f40e18097031d515e174945582fe3fbaa29c71b095204cc2b684f2a77f0bac9df4d6f82ea35baa24d449283605d4a265451819e07faa27c54322f15086a10941b072e51363269446a89706246b7544987ba50826b7c56d1add08be8d8822e86170c2c37254458a6a068c29e4f9b896a40f23afc17f0a863e6c9ca87750ebe1b343679444a88f12a42b5853ca88b05fc2a183a50cae14eaa21c04300820c9a37bc6f723d148463899210a6b7054c9ad5441879647fa7c2c6791f0950fe7d2876ca64b1a1499250378b6e19f41209036a05f40bc73d53258c164c947ce543d8cc2107c238924d2877152444dc89b1cf550e643c8e7aa85f50bc56a54379b523d9425b8f4ea86b4ffc7f754338ab617fa877d08f10e643ba362c7490d89508e1da904c8d831d347c686c0850b156485c8284a3ff1a043d14c398e3230e2523c681148d455e24c8f2e95af20bc56b46c58c721b14847907115af234c8ff46398c72455a51cd42315ae0f2c51c543183ea07c404e80c4948f19fc523542f87562a0aa16ca1b141a156c4fd542b9e423c4c25b8d96a853117c278542789e613c42558442a84b31540f75423878a0f0c52c53c18b6e11cc9e04d138ade344aa10c7130ad61dfa8bfc08122fd507e2b8877ea83b05fc7ba541b8ad63672a0cc71507b632a29c9c56f07b206249c946c18d821b6a689c3db1a25505e2308428a82b07b43ba81eea3f703bc09f91fa9f173e2c08f541382c6082a1b9c2e1022a0dcc19154118d1217ca9c5c2cf2715503e23184289f773eec973540d8ae21e0aa05c54d10e239ea8d8c04500861772117c22f236150260fc81b8a80f0f6472f54058a9a17fa801c4a32005500e0ae811693331c6c4cc54018c16438a0c0c6d305d20f549b381851056060481553ff82e60f9286dc17321b54ff606b8269083540ce81993fb8ca21b929fcc70d0de60b8c6788fdea0670b9481953f7876e3eaa9fad2fd0dc94fce0a78ff69c5b128471646c18c721b041c653f1878627328a3c5070e1a451a9f7d3ef0b1e167471d53ef9c7a16a479153ed823208e41b153eb8aae17fa9f4c70f0de60dd43a151d58d9a47527efc2e31fbd4f9e20f92e6a7cb114c43653e3911e4f8616786770d254f7e9a490b4a0ab107c82a53dd8d9e1b5c3a153db8d0622829ecc05300aa17e29ebc6570565200e12188030fbd4f4e0bf9344a7a30ec499c53cf8422093a9a1c3af267149062a0817f2405421684281fea3f744ac08e501f81e2043a759c0f1028e49023cdc039007a12f2338c7970f1a19c43cd4e2d8b6e407a3cdc79316f519c63c986711c5a1e349e78a8f0f362c4a085c02f0062042a3cdc65f14ca0b3c33b92a11d6620c2338c78d27a61e6c2d485410a8a2d6c3c68b131c5a4f3c33893d091131ba432f88891cfd19c61db865f08e21d3414186770ce2197c23884a30b6a1ba420f8eb1202a1eb443081691096415625e911f021202a40dc479b8f261e6a758c41f08e2197c812847a8f371e3471693cf27a62c4c82a8b5b076e1bcc4df89bb14ca0f0c3cd836523b63ac49a1856314493ac623b847525fa00cc11583208f37299433b83b70f36438c11a860d22062de455b90a126c11e6e53283b7162626fc4dd8b75083e3ac4890879b06ea440c118822b05ae4d5c04083e308523bc23cdc67705062adc3cd8b790e1647ec5a585070952480c2af84f302ea05e409a51fb850619dc16f86e90b6a197c3a684a10e0e47ec2378b329d633b2c1ef93d706ea4e3475851038de6440a9ebc3b707be0f8c1ba856326854f56390809aa0ab4f4423883b70cbe1d34141867720aa19c65ba90e30bf618343478b790ce222b282ac74d0b6a1ba420f905520294f4e3c682cf27a141562518169144a08140df81bd0152042488f905509794f463c98a64a79f1e4c573439187860a0c1c853cd896e395a9e5c893223d4f264b98a64a78f05d42b18536a78b12a437253c38abe48329e0c67b0f59059e284816698bf0edc37c90c721c608d487e8fab18be119415780b51fd14efe1768032a77b1c642fb501f8e06423a2f3c2c5203e179a9a5c2e526954ed6251867705061d3432f851d202a1aec36093b4a7771a2438885f4a77303dc08b53b793ae4ca44e553b58e9a21d443d908f20e218e41c953b388c6108a9d8c0b3037d40562389014a6970a2c9a55373a6e6063a9d7c043007e0aba1c2c385211d4b5e41d83fca36346c496b85d8a203431c8719101081a4b5a9d6c65f0cba2c229d5c02f031d4ea68b9818ea1fb1be487e53a787ee0fa47245015a02a14729d2c199056d38b63cb878d1c594e8e0cc93a1862a0aba9cfc0fd00cd4e7655982cf145d4e6e51182cf13954e661749112a16b0eb485a53978cea1a4a915d22b20620e929cac5370a721b8c32b83a49d0f09047435393874e193c32b87830daa14f29c8ca2113ba09044e54e2d8b4a38b29c7c5b70e0a090498c4e2d8f264e3c7164eb3911e1a4a28ec4a30a3938b61d88793051a1d541d286d70dc21b8c17182f105d22a3c55b83672722) (ReplayFast.packedGroup 6 0x128437f86c4a9ff1bf43b854fd8daa14bc3bd422f895e12c4322822ea6d71c149b554fb9f1e507a840c4a3210112161e18ece88fb1214315847ca9f30f3c91254f7a0f6093aa7ac87911ae21ec83894dea9e717e42fa840f26750a461778291074d406633d9018a64711cc99150b9812e00ca28dd0b90a354f1634083cb0ee1368e3a993c498bf1bcc021804106492c860b98fde8e232c5c590422f88ee08ba2edc7110d1250442ed85f48f3b19ac62f478f8f1e368a02cc7d30f3a016408754db8b6a536aa78cfe104a553be025899e8d874df43c1451f8d86147a266c119099940e63429038a9db117c22148938cc2224c73f54eb8d6e03ac24a54e99da6171473445098ace1b343638509025213ca751c5411d454036a29900d08ba230aa73c3cb1395539624c9090991f0f446474a358cfe1a0451a54e388de525a647c283191d53861e48886a9bf0f1435f489391264f9a35fc76f0eda18d435f53eda7da133a7ddc41f1f75537614193daa3631e3c8d854db883e19847dd54d78942535a25ec4a3083e12f2895c0ef027e44aaa6cc55b1ce1535e27e84b8913711c4330841f11354f2e20f93cb21fd209e3fd882690cf219c267546f8e0251baa6ac6730edd53368bf80eb092d41562519054a5934b243c153a99a2615bc9be52c982ea4df2354c6a90cb146c634391f4a12319fc2ad8768a0e711cca6a4f9387b215a43bf4f7b8ad22a427a8c7650ce1175e37885d693d311bc82f45d78d0e1c242eb47898f1227a2570c45d08892b7e167939695b31c343a145d78cc6186495f8cbb0bae41cc39f4ad18cce4242566c0a327512b1e07e8ac1813a063a55dc46925911e2655d94cd15a22b7c3c48ac70f263dec566847129ae46c456c841f15c22b7ca668ad10f261bbc3c48ac70e123e4c56085571ea146c656f94cd15a21e4c8d854d7a99a2b443c48ac70ad22b865708ac129ab19fc9b14f7ba99a2b447bd8adea99b53345604f738cca1e443778f72a99b2aec3c48ac7299a2b347bb8fa710fe3e7aa66c789158e53342b78ae129a735e4a68c8d70f523e7e2a88f9ea99b1e2456385510afe13f42c1887f1efa35e457092f5092549362a8857f09fa3d8c802cc8929752a461ed92b6947715a497a48858f2e32ea42dc6650eb51e2656f86ef10b61e24568904b0cca401242dc7890f262b423c4cadf15825334386878915c2155442d84fb14762b3455d846f2916221443f824d1efa122c3b4842b0e0240345484a3b90b613ec5608adf0e1a1e2457094051f4e21fca45485b95822b7c386878915c2155442d84a9159a501443c88d71ce20f2c51d485b95822b7c386878915c21554a66885b249a2b3242dcac115be1e245708555299a15b4a2984ef15762a44215846f0e02122c42d8768a49b11cca02887710f2093446b87690e022a44099947f09e91e262b8924d0f11086610c82f2a94b0b6c37686daa4031c04900500595be151438687930dde141c802873d299e1d0256ec50729491e262b88add15a22b7c38987890ef618fc3a885070dde1d743a0873d060a533e2348ff095bb462c56e54cda99a2b7433b8a3aa99b28ec3408ae1299715c497a54c98e121e0a4cfc259133d467e3ee8801233d531e04680b8a98b04ec09a870d237d530e76e94c19b1212dc76954b187e23bd2a0ec6cf222523064608543283950d608b81b8a22750d4889548788e2228284cc2d321314f063a593c08def1d3c37b53c78a824f1aa0fc6ff290d43c63a990f0a1ff1ba487f503b8dfa40ea98bc713283d451e2af91468303194c0c04e7f8dd239fa080c101262d51d63c494748633084c18c48c18a860ed40bf83a50d9e52c446043058de20c128ebc05523ad52fe5278a610866292aa5ec66127cd4dae16f936b086151d62b0853f297a1d6ca3a86c70c9a47d2a5ec5610c7e19148fa86d50a693dee2a281750ac63deaa5dc467092952e63368760a8231c44a0854b7891227daa57c085295d176e6ca85daa36315148024ce39996338a334c669236152d6a0d864d0a86338aa59c07d09293eee2378fbaa96319143b154af80fa125aa56c09322c952ae3a887130dca13e426c8159237e04d27c4c4170bf63e228fec78f23f952a609f9128a80316d42db8b5528022d5a8fec56523f944a60779128a94f0a0c1c653978cbe4e5aa52c71309e2116ca1354a385124592a50c5431add527e40f8ad6a93b0eac17f549b8cbe1a4aa4cc5550b11525e2da8661292b1d343408283114151be16f874d0a9e128ca3754938aaa39c27d2cfa50ee1455ea44855b22ad524622b87b2a91f1e8c81e867f165d52362a78f70a91715542c154898cfe156c3b84f7b8a6e14e43668f7aa90f19fc2ae8770a90b1a04a4242a38c8a193435b4295852a0a8c32c54858cfe292a38bc3150385184607b9380887f184438b8685087e17caa41cd8103dd52062a08d6e8e3f1a0438f547f8856122a904c28d241151360a981388df35134a0d422f8df208ba878c5bb21e151d6a3a875aa8f70084a3d547d8cce1adaa35c68528d551ee0378116a8f309ec7f454778ce619fc59150659f3a4b4483250f1895243c2a3ac6cd0a69426613b930721314dae120882f103e0cd2433d36b10cd51ce0ab8138a8d7198ca35547188d21252a37d07921de234c317908e8ebf0ed43af48c9876a2322877c74b0ed2))))) (q (q (q (ReplayFast.packedGroup 6 0x544e1d58ae6aa2300fc059811320554cbe39c92f3896e32ba934d26917b5496e4e7925b02de0dd41b286530c820acc1658ae714ca25cc5474b398d6a190400d8b38a3970de439b91caa4b70ec432989cf0c8205bc15b49cf939e496a8c7c6530c820aca603c0b3056d273e2dd85bf180e49546038bf9139e1b4c32486510ca61b84320835b039e463c1f185e125e5463e5fc81cf032a4cbc1f14c07980e463ca76c6410ca60ac28c7cc07231d5286139824ea8eb01fc041820aa88703a48e54c07a40a4f2492d85ad180d4f2636986cb0e861abc3a0525ba40a01aca2186d30d964f2439f86b524b5510e60b93c98d661abc6344c078086119c4e786d30dc203a40b1808904da301c1ad5393876e0c8a631cc350bc6318a9c4c0430ca6190415a823101ca02228c7c6530c82463a845c04304ea422a9bdc5bb0b7a13742225377983a171461e52738b7616fc92a526388c2499292ec6b50035456e97483a49673061c075885880d717ec90286d30c92190436589bf137601ac35b884f0e7e061c0758b3897f316ec2df925522b501ae90285fb0f2e01ac54789bf13760edc5fc4c6da4e62ffa5fcd3e906ea1b2c36986e10b7616fc191832102be31b413a82a117f20b5412780f501120d6c285834527124d6a636c6e10d960c8c5f3925d23b606060d2819119c901ae2fd86530c820bd4035818119460ac435a9204830348143cb86cb0da61d0c35a89bb137e1b4c32986e10c82119c5f3816301d20224105818114ca2b9c1e183ab18da3f84603d4ed06bd01ae2dc82f5240a1e5c36585fb0da61b842df806b0e86301c11b8ffb010e020c1af851302662892603d263137626fc902937b180e0a940db81ab24ad301e36986530dc21904159937705a60d7c1f18c07025a0794672526385ea481436986e10b720d6c7fd926326ef194c32082b305a6343a931c6e10da60d744dd89bf0b7e16f451280b326ed01ae2dc8b750b7a4dec93181b71626109c035537b93760604512526385ea328c1b286530c822b9c15982cb2791493e9bd8b749a2316fc2de8d10a40b16e42dd924f299e493c93186d30d964e4c90286710e79481639c920519794e4e1bb86d30dc21b642dc85bb0d962dbc3388cbd198a143c2838cfb194e178c6878c44a4c751d493152c9978a12dc6275263a49e16e42dd94cf249e32f466285b9240a048c5ba520582de30bc2e292051935493e36986e10d964e4c927944325de1d04964846b06b60d7ca50926329db073c10554a18da61b2c3a0846b0b5a498aa3ac1230f31512e36986df0dc21b6436581cf039233daa21c5b90b7650c6040807f0c454e562dd85bd29d9344691f8d10a4bb058c06d86d30dc2082c0e9925ca7271b4c36581230e7e1d0c2d58798a713076c672535183620aca989c73f0e86141c3cc4c078da61b842dd85bf049e0d6ca8483e297f3194c32085bb0b7e2fe25f3cbe71812301c1f98c02a607192432886e10c824bca977c12322392fe65fc915aa5db30ac2e28c94a5bf303c5cb8bfd01a6051c9764a6d81fa29b2964c6d30b7216ec36582730e8211ac311511d8ce21e6287bc4670935423638d83d70efd40ee283911c9f6b191c32786b69f2f1bcca2190f68eff15943bf4f2f852606149b34ae588ce4232564d063205a40ea4b7c56712de037c0fa4ac38dfa455a4f5c3cb059e3b3a4dacee3136a3cf24dbc0310496110a4dac3f11cb9261e0b9896c930b19ac306916a92df159ca18496d87aa0ba414683a692930c4c1bf4941a77e3e5a45fc61f0c42022242dc947117e250403680730dde1e4c24b859f10b5248e0368073092d22fe49188bf12924bd42bf8130917f15fc03780730a26248c27d896d127e153c2c188bf127525b6491895f80aa0144254930292bb1c4c25489fc917f11cc02a8051110221fc4398f7d1e5e225445f849f127a252438984f8924701cc0368495127623942b485670ac6252449e9073127d23c69a68fb526a11d6630793128d87117496f89228a7f1c041e480b087671b0c47883b30eb214fc5a4855d166114fe1da817f0a924e5429f895d0aa625b44b7922a92bb26144c3922a87670ecc3accb7b136e26d446043b3895249042a489eb0312512c1d98555130a261c5b3870d0eb10ece0c4895d1662257c1d9922a93fb014402a84f893d7285c2aa89fc91e31b0c57288f115a6155456148f18d862b94561855d13d6520456446c38d8623c41ec8ac325922b4c2a88ac929422b8a964c6c311e20f64a3a8ae28bb71bc42ed50e5a71219ac3068d9522d5176e30685daa0a305d46ba48f193d6152447988f102fe0ec49154759a45640c43ac93fa8d871b0c872905102fe511a828c9fd259215248288a16a593154450350e593d61b0e2a486c30e124b22361c5490d861d9436a84a90efe2b2456185510ce22b4a361c18927261b5c37186c29bcb13042638de4913b0fdc1f88f0e912f03d4872482380aa4bba3d5c68305be0f0438382412a0a225c44e8f8d0f56208c2189021a042406aa23d4470c9a4842a87c1572521364e7888d93096e3c72a86c2db0dda542e1b39318aa130d6c0ed835ea1e340348788d7508ee518a45ad03d205a22d256bc81915ad541e2fd88caaa0b1c0c80c53f58de61d4c328847727e9540e0d48326a7f71d4c9fd853ca0671bcc3a984a90ad61c4c8199446aa03) (ReplayFast.packedGroup 6 0x60635a82d6827b326c41287f5027a05340a88143181e324c5f485af00a203d40c081cd20ed1fd63fa899f178a09740258c3505422e5c01b87af0f422e943ff8243001a02aa61ac04b184a4a0c1078fc4933f2f14412804104ba012c328865306560cc41978be91906014407a8897205630dc0f281db014e303c5d98bfd054205344cf8bfb250643625e2c5b90b76112c64d8bc5089632644a480eb0d6a4a8a4cfc0cf01a62ecc5cb81e5012a032c061482586ca0c8c412833117d22f3461282fb029249fc02587f51936267c614c5b90b76112c60b8bc51931305e225894908a24dec64843238dc21b2c14f832322a120965e6814904ba309410782fb04861ffc412836e97e703bc6804a2b85ea454461282fb18691fd612e8bf3184a083c60b8c4f18521fd460787ff1456090c5f48367186e03d407e8bcd17fa4a1c3ea87fb226530de1958331065e2fa46418155039e04d23facc29181e1fd45f98c25041e44cc8e18c3585ee2f340d38c7098530fd40698c71054a2e5a5f9cbf3189e305e06b80d507e6303c5cb8c07835631c25f9c3650dc21b2c14f82a122a231c45cb832307ea0f9c0668c0f1936320c5d9815b0b62074c83b4bc584fa1ac43114bc3828e043a5a3cc2704a23184588c3f9189d297e67d8c90945709741988242939b0f2451549ad8b7616fc1618255187926ae06780d7175d174e3298641180d0606020818081832f9407a8bc480d701ac06083c701820efc2e989cc80d701ac4d540c180d603044d5c123156d2676320944284a316ec2df826f04a1027602085bf0b7a027407b803292732f8c5f985e317d503060918a6500d616ec2df825501820f7c61d824102462de2060c6e11fde16ec2df806b04aa030449c8c3518760f941cb81c9186e0fd4600493980d616ec49c824113564ba24cdc7050cfa0f349b04757810a021c1bf46078dc2190436583bb2a0645da280cc111802178c60b42b7962232f2060c0c124ca1184060c9ad01820c4465140c1935a297c060806b0c9216e43208607056e227c13d86b70f222dd215bc99b0e72266c03585b90c0e267461380c1006a4a0c4d682b714be1a2c3388b5f12922d1c2808cab0eae2dd2280c4b70a022f4c89e81fd035e2f025a3c949179a324c0a58c95227a07f40d78c0e9293115422b8c928c0f266c2dd82b700d6309c9bb89ad1852227c5eb8b6f0bc6114452f868b0da61b7c39c867117862d9464984fd168e181c27a82f502ae0dfa44fc15d1291181e0358c2726ee030401a87390c0e2f0c44f8c251f9644ca614cc29056e01ac613937717ae2dbc060864114be192413d86b708a2012c01a9283135a1ce45e18bcd25da06dc0d181af25bd30a615b89ad036a4bb2613c5bb0b7e48e25ebc45b179316ec2de844296df32442e28c26933726b4060864114be192435b829f01d609ec03586d3204e16e46628165155e266a4d6c0c10da61b2c4d6873d16de49e452f86530c821ad41584b6f94be1e444d682b70dc216e43658b6f064e2f245ba8bc3184a2f3417e8a8e9787171461484b717852dbe52f86b516dd2dce5cb8b9d096e2e025b7c9ad00d6328c5e48aa107d24d2467349ad8e72059415b8a5f018201ac36986490c8216ec2df85bd0d961adc3ae902704f603ac12892b5002e006c0198823135a2c4662285e3194d0ade0608cbd0e72030464c806b195e2dcc588808518a22dcc0358b11010a0dfc03980c1195e326415b831516dd0ade035837f0ca61b843208fd32a220ada5b9c6530c8209dc13d82b1018232bc64c86530c8209ec13b82b3018212dc0d88bd69623030464c8caf14be01ac5888b7318a325245b74b7381823142588c5bb00d616fc12880c118862dcc5888c5182ba2dba588cb1106fd2dce03585bb12712c4632086530bc2022416a9389056124e649c89ad0482246252fca5f19460c540608b1119322f5c9978cbc9623048c58885b90b76493a588c5b9024631445b9841f162131de07592f098a3447464d4b6f896e2f5a52fd2ef14bd2abe65e8c9b0b8a30ba52fcc510b7601ac2df827b04a203042dc8cbd193630bc62285c516de2abc1208a5e98db31b460b4c51818216e465e8c9b185e31642e28b73059e297a060c5b90b760304a674c418ca6190415b4bc998ee31c425b8bc895434b2462849778ca61b848ad40c18b7216f430f87370182109413f84910b7601ac2df82510e764e544bb8fe924d125de03585bb00a224e44d6891924da09044bb8c4117c6131c61f4a518b7216ec2349276922f074c7e445d380d6194c37085bf0b7a245c5188919078228fc81183a681832a840608a590ba61cdc39d806b07ca31ec6468a509543174c39b873b00d62aa41f28c7b191a2a82060c5d30e6e1cec2dd806b0b7e09fc12885fb07be0f940608c45048231ec5a38c8d89fa32c263dc73b08d249b40f492da818301ac32985bb164203022e9c5d318f61cdc035865321f22a546464c7b8ba61cdc0358653146243e451f83c11919174e035827f06fe057439d87370b7a16e42e9926881832a145b28a5901822aa2035c12300d5273e1fb8c7080d726fc92d89cf240a190403580e5239501ae4e78375151e0de41bb816f24b601ac90286490b7219049288bd7226231ec15286b7260a1ce49798c98a4a3273c1ba8a8f137e496c03592510362194c3708c7b074a)) (q (ReplayFast.packedGroup 6 0x46462981a10366041a060cbe500421b8436586d30dbe22949fd804f007e025481580c10212006420b8aa118a6167c1b74be988a21ed201acc33054200d258acbe9162a49ba5f8c5b90b762fc25fec27f20b52fc69e486228b9301442e44019a4c600625c7c0d701a62e3a5f5c14f02822fb25f4c04d009630fa415c82b19412f368428bfa978f09fc7f44bb3879e01aa5cbc55528592d1e36986cb0e852cd62dc85bb0d663db258ac347184d20ae65584c717dd16861e8806a827b2c5459a40f797e203dc26084c517d503de64f84c917d9008602880fd0041019608f87e3106e140a00ccc9500ca00645e681a9181e03dc0a78c930b42326a07bc019179a06a460781b3172e06745fe928d174a1fbc06980650afe07fa032c019179a010403280f71056324c4fe8b4702a603d42748c91009a113c64a819d035206cc5fe8c0f172e33940a7803701a6079c94681350f7e1ecc64d813d18c249e41a3873700692d1e07b882b16731b4c36f8b1189ea116c9364ae181a6311a4fec6d30dbe273e028805509e926b6079811e905703dc03284db105523f60af92ce81ef00645e680f726b620ae5f48c9500322f340ce81a917fa273c60740f780ca00645e680410ca2194c07b805102a603d40e8929103d2079c8158c0f1906029c0d883eb18e103de5f480f713fa2ff207bc06500322f3402086d30dc203dc04e817103c640ac5d98c8300a620ac61e89ad066623f24fec019179a27f40d48c9494a3013c87449fd981e32544e7c14101e600645e681b5036631c45cb808f251a1efc3dd87dd0ff21f9408e816b06560eac1fa8b4718c230f493c91331849252635a91a88b9303d48154065992a00645e680650352303c64d873918c206d41fa8c7080cb172464b8019179a324c2c080648b9300645e685c9192606740d481b317fa303c9f98b96813b013c04e44498b7616f422445c980322f3436986df08ce057c28989fd00ca00645e681b3172e057c2338513097e06745fe804101a6311c5f480f51b023394572837b18c205347fb436f8246151a032c1a9181d00862df85bd007e42e200cc02102121b8436593930042318400c8c0f162201945fe80f1004231840a4836f021e1f543fd8109064630942dd85bf24aa44cc61e4019804231840a485bb0b7e172400c9255187917260328bfd01e20084630814906de043c3ea87c1189e172452f8b968b93313c0108c6103560fcc638436f80ca2ff40108c61027a052408480390b7216ec2df85bd05f60be46128c71064608dc93582ab189e021c64c8b9701aa4a2c3df91851291019601081090dc21b2c1b78065064a17243eb406580ca303c1b780210212194c3208323104f065415a45c980ca2b821b7c0650326303a032c02118c20524084806501ae034c0678c4f172e2ecc191803f033e013c9878a6d178e325c5f4836f225101960108c61029200e42dd85bf07ea0fe46388c4f053e067c92a8c25172e30f417d820f00ca53ba09ec5b90b76095c13582671932313c35984690c45025e33085c88043025c09e8c0f0042325462781a3139d04f601081971929025e010813d0fa2209c5cb803f012e0a840cf8c2518e20bf40c98c0f028e043c07680ef205601445f44827827a2e9459c882725aa2eca413cb39104e008409e8a51181e051c8b64a5194a21b4c3658161038e41dc2d68bc58b621cf259cc0eb0042034c0668c0f1766071c7bf4ae1832a303a413c2f51946309417e8c7115c20086413813d174a2ff40108b9701e21f4459c810e904f04f45d28bfd00422e5c52f8827189d2ce602e928a94bf03549454827904e303c17a80e902c22ff40108b97027a2e9413d837f251603345d9804f02462ce416b482797fa00845cb92eb027900865fe80f1004204f43e88a5f181e051c08782f5194630944138bc504c209946278a511931209e2dd85bd0896209c39d8c9908a225262218c90904f039401f8c931292209c2278c9902ae324413f8fd68043012c0108c271879297e52f8c0701e204f43e8810f05ea0bf46518c2494bf0584072803f027a3f2c0a5813f19262fa42338fdb212a30f413b8a5f18492f165fe80f1027a1f446078147021e0bd46518c2505fa31c45e282a5189d2f16607814717fa00e406b87b30f922f145d98bfb057e0b0461e8c830682309a5e2c039181e051c06b87b30fe200fc08486df0dc216fc2de804f012a00cc08388a5192e07fc2c08c930e72326a5e1c0f117852b860d18c9494bf06ac94a8c70945709c468747f58f6a1f7c94d413d8fb61fd409e8c268feb1fd45f480ef14561f6c233845b14be324a515c7f517d21f6c07786d30dc21b642dd86cb1456324c9368cfb14bf4a246484a2b8fea2fa43ed8165115612fc1b78c97133f164c289482788961b4c37086d90b761b2c649844f24da297a3ffc0cd298d1fd664d8c3d0fea313c12d8157009600e439b8c99182e1ffc3d780cb01ae03446078bb30b6220960e6820a8fff052c39c8c928feb326c13d8c3d009600e439b8c2919321ce412f8c9302961ebc065818086df12fc2dd85bd098a13246498ae1192104f61a3832b25362fa2010c04b009230f41a38be8803304f41b7832b06620cbc61b8be91906006401087f526060f723fac1cf039a320c4d68bb286df1fd4612820f04ba28ac1b7882704451fd613a8c9b01ce) (q (ReplayFast.packedGroup 6 0x11637787931f01010e32e83cb0d024174408903c8083010400d8075008601e402282d711f639a2022c01b13620b3c1914041803626c419182cf11f6006c4d8832300ea0104021804500f20b5c1e58d8900ee24ac17e82fb07fa181c41e8997111e1974a74868e80ef01d403c801b05ae0c8c4d889eb0eca01dc2e383de91f7006c4d883230eca01d403c82d70f320b3c47d80410b4a361a47dc01b13620c8c16787650f3201d403c82d7008a16ac47d84b70b4a3b4247fcbf703fd23ee2d28eda8bc30b748aa401b80360e2c9d7866724b90e2e33286ef11f5006e191868107520ef4333801b0f2e26241e5838b0506404449b80771256107483888d90ede15544b14323922a0c8c2f08a510cca1bcc47dc7910eb91786191891500ea01e41dc89328647245447d8a1d1222199419183a90bc20a341d588fe864728744888915064624340228a510f223c4c20f890294a30ef448a4a1d80ea01e434582d7122a26461de93ae927315fc24e493385ae4eba497c6ff125d1d6634287589263199c00d492f8aa61da2493c2410a7d1bd616d86f4924342243b7468f8ce61a3a21bc665086d246e2a794f52919181e02180450c0d23f6385860f0e79211e25b8f4a8ec301247ca46f58b6a426a334ce53279a35ca303c6f121891686219900e8a030234066919d298d10de3c88760868b1c6c37982e11b450c8e37a8668863b1514a5c42ed8f2640ea128d0011b2a0854159422785da041a02bc661244d00fe00a8057007e2f7c0d68bee8183006420b9268807f015c01f8015034a06cc60a403f80ae005401f81930342305201fc25100ae00fc00a805d0196006420b86df0dc2041c060831d17822ea407780d11806119c15089ab17ca2ffc6368c01064606dc60482fd021e459c1134323802a305218ec6df0dc2041c128805700ba058c0d681ab063a03442d684670a2612fc62982a117a631e45c78c2a863b06b40608bb684a3015c12881ad012b32ac04a8bd284a30054096cc13012a2f02060c03f0b7e16f45284095896e0062045c4171541015e00a86530c82015c06a808b1806461c629408b812a022c06589ab198a027613d8180812b26ac5a3808b8116015c06a80cd0196119c04a809d175e2f5c0b186d30dbe082c0ea831c813b015c06680cb0116025404e846717910276060812d24e609ec4d5846705ae1ad404e8344825b03044d58bf904a224e40968323068b2eec5da85e3175904b612886e10b72010c62f812d16de318c4908367125d04b63708c5f0082010c621925f18ce0cc448d40c19356119c37085b90b7649cc0608bf9025a0c8c02180411322317c498892724be006420b85c526ee49641988be08647013c4d584670da61b2c3fb873f0d6a463218ec4f90a2504b65fc80190b7216ec5d38bbb175a2ec41988933155624c42e287f704ea2eaa060c27b08ce0b5c35a8bbd013b058c105827b0c82013c94c908721160dfc303801a812b119c045805701aa00540658c0309361ad460c408b802a022c2d6859f1829022e36986df1622015c00a8449012a022c5ef85a717dd025660985a71955022e06a8015003216e42dd808b180630444d59273098e140457b841f1681022e2d885a71971015e00a8b8700ae006420b914b16e5015e00a8b8703522e7a00ac0610032034c06780c1012a2dfc4d5927317462e345eb8b9b080e178c00a8b83013a2e140798057011610e48d7927081172f5c5cd84bf0992131c5d08b9d0b2623f202bc09501a600545c18061019e2dfc0609273171a26ac5d18bd71736178c02b8019080e013c06586e10b761b2c5c0808b098e2e74233908706462e441928bf917120bec1988a66813b00645eb8b9b080e02749878b8117421324045c31d115500560698095018226ac5d180cf16fe49cc5c68bd71736178c02b804f14da005202bc0190b7216ec021808b1321005604a80d30182033c5bf9273171a26ac5d18bd71736178c02780190da61b7c32986e10b7216ec5c280150082054c02b8b93074a1e241c18b9503ca0d1498a84ef15ca09d450e808b8b8a2e2202bc09501a603040678b7f24e62e344d58ba317ae2e6c2f180190b7216ec14f8b890b8a015c0f28a1c80af1b4c32486530dc216e42dd8b95074e1e2450e81e70f06168452d401581a602545c280c1019e2dfc9398b8d13562e8c5eb8b9b0bc6013c06580190da6192432986e10b7216eca04829f1712171400a8991166a40ac5ca83a70f1228740f3812d0f062ecc5554015812a034c06080cf16fe49cc5c68b89041e00644d58ba30b8a2e040788bd71736178c203805700c200f42dc85bb011600543cf8a1d10921fac0f38437087205b42ab8ba08c0b131408f4095819e025430280c11356032c5a3827b03022ef2302c0cf012a2f5c5da8019018226ac5dd85b905422eac2e2803f019616ec2338605174e2f945d685e31326421c5fc8bb106622aaa302c4670032033c04a8bd7176a101c06089ab177616e41508bab0b8a00fc03080cb0da616ec0288159011209bc5d685e316521814849849725561e3c4238bb900d6157421c460580c2017c43e860497cb014c128908717f12e3e17e912896df006420b8b6f0bc64dda04ac0950196031259ac1e5018526ae2348b349007101c21a436f90060472060c0d70dbe1b844d58b8f009e025401f902b0182) (ReplayFast.packedGroup 6 0x1bf44b588d5204a17364a88037007a11bc32f847e879b117c4b08483007600f42e789af079a265432e85cd11163df443188cb12e2260c49a892513721bf44b543cd8906258422f85cf135e1bc44a7878d13721bf44ad897112d6235483588a7085625e41e6893492f323d42b38133261525ae9b29091126a25ec99e88f4929f173c4d788650e7a25c4384870f119626e449a901d11a64d922e7c8dd0f2e173c4ca86f10bae32ec43289b90e1e25c449a88cb079230022e7c7970b9e222c43188cb12e2219436688f51166260c49a445f91ea25ac4ca85fb12c2120c4bc888b10c6232c4b8870d0ace260c49a8133129e117c98549838f8a244a4bcc5fb0b9f00ec01e86e90b9d25ae2fd89610906186c30c89af079a24d43878925137223d44a7897112b7232c8168d78929f159c0999426924b1e347bd88f4879b1bc424188f5124a26e43c6870900ea1d044a1891306ca0b7c1e690de924b120c4b09365079244e4468842b086621cc4b8878712f6156c73d895091b73fcc9c048a386ca1d123c3c70d2785120e3c3848312f2268c2a1879b8cda2e0a3c3c3bd1345120e4a788db124a00dc01e84710f0e120c426885f09461bb43cd478791b6249445187891346197c33089a1131e49241de85450f0e260c4d484a30756246a46dc037007a253c23e89a30776236c4c792470a8a260c4258fa7280a256a46dc94f006e00ec5db48a393460ed433688db22f2228c4a78b8b0cc2263a46dc925129e268c25186ed0f3621848128037007a11c4241865f22362682451c9a3076a3af401b803d129e11c4241884b1f4e213442f88db1b0e147435c81691fbe0e2c3c28c93050226844d488a312d53af64d1894f006e00ec7e18bb7131d2e2e1718b8a9b0f128c3cd4d7381e605aa698c2c11759344619891fa9267055c0e78932803b035412d801d14bd340694a82fd0ff61f5408745c98e0610cc33d855708e6129c42b848a8037006c2e44ae580362b9267dc01b289525de00d897699ef006c68848bf803622fa678c01b206533be00d93f499cb006c99348238036208a4a0c01b1281333e00d936c9993006c87848f1803623c265ec01b2185175e00d85d6995f006c9a148c180362302653c01b2455326e00d93be9933006c9a74c978036518a64ac01b27a1324e00d93f89923006c9aa4c8d80364d4a641c01b26ad31ee00d933898ef006c9164c71803642a2636c01b2129319e00d92fc8317006c0c54c638036421a630c01b23ad317e00d923e9893006c62441838036060a628c01b2431313e00d9030988b006c82c4c43803643ca61fc01b227530f600d8cee986f006c6784c35803633da619c01b19c9216600d88588dbb006c36e47f780361fda325c01b0c952c6e00d8b1a9853006c7ba4c278036333a612c01b205518a600d86289837006c7ed4c1780363f5a019c01b0065022600d80889823006c33391d8832b064407486f3039206546088c170f164bd4384873f0e7a165c7e44c178392065488a83e49823006c37981c9222a304445f837d02c63f9c5d586d707c21e2c3a04c1183920e2c47c4c0f8d0e0f92604c0a508f1301ea828c01a05a507a5ffc25321a209cc3a24bf98b6a1bac16d86da97ef1a241274bf1803631da02cc03900b12f963a5908097c30b8c7cb4bcd807653ba388c57f0e212f2625f924c95bb159456e4bc18e9653725dec46917e12e5e3b28b96922f036c48b4bbb8c9a53ca5dcc56d201912f637484bc976f19849e54bb5879a4daa5d9c6f31f9d043e09f810e976303c494e4803889a200a5d7c2591d7901d63848074975b033c5fd477f8e261dfa1b9c6f306e52eae37990ca97531bcc85d4ba78de6476a5d1c6f323d50c86379832092bb15ac4ae46c98d921b2c36686c701350c163a8830497431d2c80a4b9f85ba52725cec74b27b52e6e3319324972b0edc9d14b9387924d625c8c79726652e3e28891c8900f097c40347a58e021e925c6c65f25cd09f600d846b04fa1fda087c0ef021d2e261a38ff4970b39041f78eee97071bbc3b148f3886e23ca470c3cb11c12e0602a805109522dfe38684f496e739ec8fc8e7e869f0d3c3724b6f83d204da192c6f306492cd604980cf0f9e1f4480b87e50fde45040b6854d03fd2ca63968721237d2c4606d8fc88277055c7e09169026a04ec27591be899b13ec266436b8c260daa508cb97285a15345084abb80362aea555c0cf17992a86138815d06120dfa536c277062a488c91d40ad83a202b252dc70f0e85294638d84ef09ea04cc2bc45e58bca226644c848a943b006c36a873d25c609fc8584a038aba280a4f5c7210e5a45ca4a4c467129126ee06992ca936300e401b8cc8932f11bc33a848a93230b0415f8e9c931334e469882bd1a91258e4b18e4f07da38c24b1c3f9296124de0ab9007298924ce1a183290de65312498c1db273d0c9e01d912485cf1bcc17383269257051408f4915803603ac62490870e7d2446331861922d5243616191c5001a02fa481c01b00a2306a47dc241059e3a3a03dcd210586383a03ac78d1f25006e03a807b0036125a303c1a31dc501e616e92a124ea527200dc079003626ec3c589308b8f1064307870f0f161b441a0873e80f301d403c83bd275e0e2c16b4323a97a402ca02407784825412020c5450f2652e200dc07500f2006c16b89910081)))) (q (q (ReplayFast.packedGroup 6 0xe64370864927f60e5ca6443998ea21b943b9839926fa53224c8c9911311347e15e82c11a3d0aa67fd835e85330a641548658a1b3190432982b4a1ab191486a4d698c7e51a2661ccc31ad10ab622e844685370a6c1564017a56a005c0c742f3a8220bcc26b8812a19b19149eb42bb85761402861c029219942ee947916f2185343e19e8d0f0dc934660268d189ad342ec6af81431ad1430601593aa869b0e6c37242f3a7763f5410b834d05e53a06860826304d63a02866c02d031d16f60838c24821716f40854dbb809236ea661c14719851dce3a88773072a1b92865c0b5011143160518032a18716fc3724a678bc6299a6ddc04d009636ea860ce6d04ca3bf268bc0491a2d09be029826f0111209606d81551049345e0238d16a17705240a3813f1b5d42e61c18ecea163014c04450a99c4a426e76483f51d71425613a827b063d4246379837b0e851a5e34b8d21019a334a7bac0cf188d35863878f74998705340a08d6081b3013c06c80888d2f034c0678cc28d2b081c10480888c4b1a5c3128694a1173ae471283ef1d9d33861658ce107ee0fcc7185085828e4212844c15721112b060f08ac0a1130d1c09c4d19808e3462660c0d101aa3302090c0ef0241421e1608500a10b052c09f8db49ac705040a78d6297d301345f44137a5c204da7cec66b1d6f1bc47ce4e9589ba05642894e93834a0ad21aac355263938be7178e2107e638f2746c6f3061e1b92499c1cf12661d543a883e09d073a34741826904b63a4a741ce8d1d06097c75b4e8d84ba09ac1338e8c9cd73a5412d8eb894fb0d0ca394a6b85f20bf47354a2794d629f41e88a26a103128c28c436f857e0dba1a7c4d5069d41760a0813f1acd01e63768078a0b31dec0eb877ca077098c1338e68a06714047d447ad85061eb27c4c46109391a3632f888f204a11ec7c4868c8baf1e2c2eb49258e162492818c5b3205b05840748abaa05716e4335865886171bcc1855023a1c240fa572c04f15c9406601c9280a02b0394807c461092917ae07586b308d2125a2eac2110bd611942ea92b1052940360779270a00f058c2894ff58a4a07b27f1c5591cf52a7638086fd0dfe2a727edd4171e253f5e7bc854912d53f4e33986ff1f491c462bf871095131ba43768a888b971ba42e54fcb8e1a3f2a7e7c1d903713f2ea14873c9f8b1c0419a4b978b3e52ea09ecb1702791c465cb854f13f104f609e871116a53f0646988a69f2f171422a913c9f2b0ed40224ee99ce63ba417d8d8e97cb2f9443a4f81894654327bac6f306ea1cfa7b7c3d7256d3db616e83ab07193d2e23a8cee9db70f5c3684ed7a3da21da75ec07d06fd361e40e91169af30b841ba8324999f333c80047ad8cee1eb2667c27104e61cfa61cc41f23ee43fa603c6ed05ba5402600c08521992ede2a9854f166d2e2e9f48a7e9593182ca334a498aa615645a8405996a23dc458240098516479a003c08f02d5001613d8277055d000e0048007000a000c02c8fe2946b033494549a9806e03543da4065828a01924d1c3c9096a53824d0c543218118be319862f28d92656079816c931f05fc667498380a60844646497b8b721bc437245198d7e153c28c497986ca08e4a8449718d7e153ca1c46bd8a9e1afc3b6876f10f21af24b5cb732212400a4b0c66b22d525461708320929f00e40a380d70f410dbe12d919f0f9202e4005800d06dd250e0af92cc926b033484287fe908b0f44422492984ea0c8231bc7010d7e21e42a787490946145c31986370ee2529446846bf8a9e235c35f876e91eb1c2c30686f10e7d1afe2a788d729aa1afc33f88f491bb116c97c46bf8d7e153c46b88dc8d7f1afc21b49258dde183c1fd93d91ede1cf423381651229244e38587590c1e10ac39e84fb09951afe2a788d70ede521448986bf0715244e46b854f29aa39c43b788f58d022922465c68114c51afe1d4854f11ae20cc35f876f146a15fc28a88ca91bb52143b748cb876a151a453c67929fd222e1de838a84db09b49e74613a58202348ce42498492184c61c488588d2127240dc3ad268a0a3417190fd0cd608d49d246db8e96521a2e7c70d0a0e22122e6c7090e81133e0728496897709dc1bf43038e1246c2020c0410605117e1e49156879b151421b430386060f344d787970906141c4b887030a1e23743338961088e10cc22f891309221b7416986b70d0e164c4a889b908de15741e58ccd1dae0afc603445f91ba188458d43cd8a0e25c427d8483079a21342e68960879b128401e803910de217c80e83cd09762654376892912c2541c87143cd8dd246da181c48312c2117c1e685cf12e2133c49a888b132a17f44d787970db6206c46a8303114e24a44dc86f311951b6e38186da91171bc444588a7137219c4465c7090e79229e1e4941e91171c0c46a86dba0d640641208912860700ec01c836705b61bb418144cf92c2120c1e685cf12e210cc381845f0b6e00ec38793e91252222c378873d0e861e341b289b90e9235e42ae88d311a22b2440c90750472128437684cf0db62e7c08c82d912860d8c1ea88f4911723744ca85fd135e1e5c431c74506f20ddc63845cf88be1c342e789af0f2e32ec3a28865132a0d9436686e70de624a44318935116623d2431c03b00720b6c181881b112243fc4a845cf88be120c4b085fd132a1bc4432878d1372) (ReplayFast.packedGroup 6 0xb24343878b0bd2506c1a78a0d0f161a1c95f8a13287a27ca1a7cf7305921e2c2f480a514310b260528f7323222b4c1a78785059252d45a742c9942e128c1d482c90dda0eec540434f814a46445b342c996461d342b88a91262e346452a8aa5077e2d84141843104820b7c382862705910c2e38684a90ad650843958396814b0ec41de830b0df23dcc38684a90ad64bd46b2864d2836484439580a51b460d3c0d184d309f11be61858f730df21a1c3c58667257e1adc2fd9187163e2d544498b00a30f27fc50f832313e91be6185861da322288a185d18709523dcc2b887510e1a142c6b781751aca06dc37c9447219a1cac39a861d0616368a8c3cf73232215c497a83b7230b2b8c5318b5916622a348b5d2a1106a50127c8cae314c62a345598b7706ce2ed27b9d16b09263dcc7c85109878a0f2c4e14f919f22442450c5177883e2d728b3d4bd16bd3e468b3910909f60ec44f689ff078a1554a458f911ce145ae8b583b52212283c884916b22ee28644ff940510f2539c35f5177876a28928b6c417193945ae8b59109077a286448dca0f0752128c4f6891b13e945ae1de9167a212289222fc70108bd22ee30c88baa2130ec41de84932212459c8b58b2507522c7c2518ac512362bb28b5d167075245ac5a8855b286653d456a516ba2ce0ea427d916b0aaa5014a0594f5157945ae2aa8583159e21fc1e28f7d1ce1459e5998b6b09f620a45ad51358786529a887c37b01114426386850b0ea612a42b68d6f02ea51140db8773193a43346788419118613e41858da30e461cac15150f58c1a3e72878c3c90c6d4386a7a8516a117156c5914f8f9f1e211282ac67f29b5264e57183cf15650ade15b89929acb12a4a224d638e1a143448a430b825e04cc1854b3f967e0af41608d349a3315c48414cfb9aea11dc062430b8616007a678c3b71ff520a62a6882899df05040798ce3823e4bac3ed461d8ae21c3425484f907b615c46ba88c30c3a191432b85db1aca4eea508c0f324e1134e269805507ba2806a308c96869f1c4c3a88159237e0d3c09a4711942250b43888a009993074c67d4cc38ada33222cbc5971a311e062b4878092670d0c49949258a9e5172001c0d30005199633289249407156c5014ac783b22b1a090c13f024131860a38d628f0f141c3c349498b562522176c70d05d918764ae8cf08467187411949418cc2415248ac4671229179633d85e485e71d5463040a589521c349a6895f0a6a33bc29b80a50ca21d4c28587350e561e648b98cc312820bcc67194aa9f27482ca6249db878e0f0c4ed4ddb809a376a6cec5711b393d86389940c9ea709e410d4e83a12e4b4427c4e1589123b624b1c963211535967fd82b29a73037c87b4cc38eaa43d24cac093132928ce5db8b5a92c3033c06b8d3890230f2c1e28a328eb71e9c408868e8dbb0f8c235d33707c908ce119896086df4744349430d8d1653341b7830d03661d441b787091c2a43847bc8649061a06c40d2864d0d1606640728539234e1b74670430d9c2a43847bc864f0c7e0dbc18681b505690c361b7830d21c238546618f78861b1d6c70a90e11ef219241b787510e1206fc31f90830d163594235872f061a236c18d9135092d35963ad8e1521c23de4324836f0ea21c240df863f0c9e1a2c878919111b64e0428786f1005a125c03f823705651d6e345875a99e703ac16b4cc3833635a2660c46b0a252fde56283ab14ed24d6377875c86df0dbc072868b126a143c24b49358d1643da413c1a319c11e061ec8f930f021b5c887436f9c2a43847bc836f0c7e193c34594cd05690dbe1db836e8d2f330434b475b8b5a469a1b7c36f0d1653321ccc59f09250dbe1b78e1521c2459c7bc864f0c7e0e621b7c93522ce385487090eb104e0dbc884873b1f5e1d6a49ac8271c2a4384875916706de442439d81df0eb746442bf8cc31cba3b8c1fc82cf19e624d46a0436fa2ce38548708f790c7e1d6c70a90e122ce3de4327863f06de0e660d182b486df43841b78398911b051c0a08d6487331a2c9cd8ee286df385487090eb22ce442484182ad104e4644345850f092e037c7bc864f0c7e070c159807f0732032c02085110afe1c24548888d1176330ca078e8317ee0dbc20d916b1ea611347b0516b88aa11447a24827a1c238548b38f790c9e18fc4135167a29606ec2cf9190911b3de4327863f1522223415951358bba50c2566c0af22690e6e372839b15990c3e187827922dd456e6338fd0869b1ddc1a64e158b26385289dc1650a2538c606780d3198d385634591a69b7314bc9b944b3a65612ca1b7ce251a5638c46dc836f1c291d6e377875d03461d6a718ce311b720cc470a46dd8e664b9404d88db09660dec01286dca2630d9c3e98bc2a24b449477351298d961b8436f8c349983035c66051259d1e178c76c511d81a20dba88dc2fd1cd142a61b389728ef31de432c4ce199c242a2186c15f276610a484b802f12f60c3408b50f18de60c4c39f4d8d859e4aca6bbcd7707f236324c8c0af2035185e30b8088931326444c490f11d9517be2f7835ea1bf050c86f510983b64462879c5250a8d376e0248dda87db0fb470c50f185863a222dec6e10dbe16f2874c0f5289943863c68c890d164a9286fc33106dd34660b192c297ef012468c477388c64e1a1ccc21117ed0a5e1538296872f)) (q (ReplayFast.packedGroup 6 0x23c0498cc69bd737ac2c08e089dfb03a47e44ef78c1e528275ac70f18c939b638787410d9e0d7a064c0c900564b7272ac3f707ea3ad2719cb830f31389e39887250dc9257627e8a7a87db257471983ed1c4d385e390872d02ae4af244ec89d1d920fac7674e01a7aa03e49174de98d6a1e626e2c995244245026dac4c1089e140a6d7c7450e821bc48f94d9d88d246926c1c429084e021c93e4d6388ae11447aa4151828a054269fc02d022d05460a88dae9a3305340a08dc499ef3d946f184c71eb933ae25384732439336e7ce82368ec71d8c79d4cb58e521c743724ca5953a1da263cc2eb0e1e25ea632c6f323d125de7a990e68ec73cdc2c08e488aef050c6da4519953a1db21c2c46108b6105202cc38512ee319428c83850d9619043b180588a330e144bb83850d9619043b18c6518f215dc2dd806b1732305428c83eb159e50fc55e4c6599ee0e124f3c673205d27866db8e55098e395a360c2dd07561b023cdc1750a750e163cd8384910b50c4442488193ce107c4f046f78e1e1bda1c2c38509250e6e4f683ab13ad0e161cd8cbd070908b61168910870b31941cd8175037e02d40de8881070a3c746528dcd167a2c142638f1720c23c4464e9176994b43a40a98d81117e4fa21c2c881285e2cf456a8b6b164a1bfc3a683c50cfe507c98f88d511a62d7458285b50dd211bc33084a1070a2282632c8811431314e1be910e986b3c7471d85811e452ede36686d50e792b0e45f873c95030214a59498d84d244f24c0c3df03d922061cd8cbd0cce0e6c3a988811e3a38ec2c08f231e4a1ad434f8ec307f20fc47758f090e5a1c841f181e3184e14b486a833b1e961d5c8494881873614545408881131a26740f181e903d606fc849845b1cba3d947038de31ab23d740fd8bb691032a041cd8753130223c40ba81bf037a14e4326888114ab3604a12498195020e6c5618531037e06f4296853108ea11dc3a9851518aa295472b8de91a5226040f483df1b6e0cac0a280f3132a458c08e4981a74e07b470f86b11301295634581fb03fa0fac1fa8a5503d20f7c3878c9b12f61b949c6872d0e520aa47368d3f1dfa3bdc01d804716c129569d38a551c912ede26394ac96c309947cb4ad382ea14e2561c39b0cce2b0c34f8c2695872a040ba839a95032a041f1898c95030f8c9d38a550d6a387a52ac3eb0d6a3b2a519c28b0065267672e8f650b023da24c6ce5d07d63cf24c0cd810de62602154d3dd0e1e4fa41544981a1d2257e8b48a5a92bb25741f483e71c2d257671483f31c35220633390b30456027c881934903e50e6e1cd87991cba1e644404955a2423f32440cf2507ee4604771439b87361b762b9813d1e450e6e3338881051a1d5409e85731cb23da41f583f707ea3cec76f8efb0d421cb43908fdd12aa1b746048413073525562b9813d1cb20fdc76f82d505a60fd477d828d202605cc59081bd0eae3fa24a6d34503c642d248dcf77112721e435f488191022b3c5658ae7157a11c49b186811479220602c85770a3222022bbcbb712362d2a28cccb30a322cdc5ad83ab078a1bfc53f88930eda1e6446984a128024c7c27e8b551ec63cdc374857703c6423c1c38e00912b1c3c65d45198a322d2c1e2897115f51466449879907561464547931f16ea13f48018b128a33129c1d583c50dfe1afc28c8879070e22547bb863321de29cc374931f1611246e2a58a32912739747b285810ae63da2440c5731e4501668568ad5167a2d445b584a70dfe0f143b688d110e6016243fc0df2975194634f86508df3345415f8d828d6f2b4c1e28b688ca31aac32c456ba186430407e90c489a7114422a8f42872b0e5470f80d519b50e5606b80d319d50a9e00c8455089a3292052c2a702460292153c395014a00642dc82a71302107c4a642a7814a15ac67b83950926142c28684d30e721e2c63283b10b760a9c62983f9229630522b5c0a50ca21b7c37086d90d961c3428581b5034606dc2a38d6509b64be461a43958a16029432886df0dc21b64365870d0ad60e546b284db0d6e06d40d181b725f223e461a46b799ee187603684948ad70ec424980a50ad618743c5891b00d515ae24994cb0ad5189e0798f8a8ad715ac2a480a500d616ec1d484fb0b06220443f8f8d1efa418ca6f87888c3b02942a38cb889a7134c052456b814a01ac2a388df1969134e3658d63014a124c32486410a1a1adc39d899d18d10e562b68d64869f15ac97a42c9a0e24aba052c3bd01490a9e1a78395078a1872052c2a713160b2426980a48c3b2d442518b6315862c92269c50d0a160c2a1cac85b06150d3e4c6830a854f0ec41de834f054e1e2c052850d0d0e36742858394854f0ef430e80a5069e0a9c2b887510e1a46441d483b709a61cac39a9185095225746d18d651ade05d4a308c970c9a06bc04f941509ba17cc7c844d38ae22a44a249184869f0ef41a7439782660f7a1a7c2c9014a1434285834f072b23e4185434f8a16143405282c9072a0d3c185885b078a25fc4b88954872b15b44af830a869f142c28680a5059226fc185c2d305aa0222164c0a50a1646a2052c70d1ee61d4405282c906161e2c65492f50bd20e5426886ef14310c2e16480a51ee646441858b4f09461d2c50b857107b2261c52a8813154a2d841e38705048216dca8683ad15010b260528f730e1a) (q (ReplayFast.packedGroup 6 0x2d82083c1070c3b01cc30e49698aea0f642b945d381d60272139c78b0925041e32986e1074e1dd4083834303d20f92083c6d30db22ce489481eb0af500d6329864103420ad2010c1e9227d006e370801b006a2d1c5de808304f200849dc819b0641008601a8b47177a09e44d5801b0ca6190408380210565041e01a8b47177a1b2c36987410b4a09cc12b857f007e2ce455f84490aee041a01ac01b006a066c93c81878332310201ac1870f2e174c01a41079826305201ac107006a070c1db82a78ca6190465182b2806b061c39b85991826006c2bf8019007a105c36986df0db216e42dd85bf0d96008401f8b3908922c5415380f712d209dc85d816f05ea48e401a87af10da1f445e8810f17d925a600d819f29d9061e32986d30d961cf44d58641030e041c0e18c1d0565061e36986cb0e7a09fc0c385b90b763fc42488903167226ac3208bd70036041c329819f056249ac629882b9056022a440c9cd19cd041e00d86d30d9606842d281a30e7a26ac86c408b803216e44a5841f12d1006e32986410116006c5a38bbd135609e49a894ec8037041c3cb801b0ba703ac8ca401b8116006c93c918e8037041c39b85a50b32022c93c857f0362174c00d8b3908920a9c4408beb02263092083c08b02ba1b4c2dc85bb0d961cf40c3827f1fe212446388bd71206041c440858d037e2916189947a9103013c4fe80f703de23aa083c6d30d961cf44d592790ca619040d882b081171b2c369808b0e82169404a408b8c92194c0458375020e06ec7ef858d0b4a3de45e541078116041c1db81bc820f194c7ef86490dc216340db85a51ef229147e8408b98261b7c00c857f007a1b4c37085b90c8216ec2df86cb194622040dd858d0a8a169439e8187135609fc7f8849117ae4b6c4818b15007e041c07b8c33009e472c91c808b27ca32c2619cc331eba23aa440cd370f2e38ac01391711a6e16940de85990f1a1e5c0728497010e0ec47ae88809c57039424b80730166309269bcca30da6194c32086cb0e7a26ac04a81b7056115de2bb8018990b49e46204beba4f23604329864117d649cc1584beb97be00fc01a8bea948b05bc5e5408b803229140454beb957e30525efcbeb17bd305600c803d0836305260ec3b724d52f2e03583df139a2f2a440c3e311022f2a609d29324cd220603580190b720f144404bcb80322f2c6424be38b621cf4818874097bf304c0a28bde957f012c0248be2948b098412d8c1c930331544c040dd88ae0372408c1e926b51aa64088a4507862afa34ec69d0d51276e27590e88ef31d4c7ec448793b639aa1cec755073a1de211bcd69055e435424382369a33116c84942978d420a5a64fc6cf177e0c622bbc44d08a6327a0a8c1511a3215dc7154a1d8e1a13c476584f300aa3f2c50e4d2f9a5e34da6afc25f17d106166af81c9030a48c41cf86d7187d357e27880551abd305e3de8c170e892cfe59f8ecf1d1e0b0c69e4f538e1a4b8c27a425584aa40021b5d471054509561b582549d53378c7548eff1dc63d4c6ac4f45889e114c7a24d5fa3c2357a779c41912a5357e2798ecb0dc6310a697c2bd1a5d31866308d5e9ca3115c22a8e508bdf17bc52d4c3f89e2015461f4ecb8d8e1b3427948479b4e211c7b14e9d9d9635247798dd31ea63a725e9cbd3096e32aa6dbcebd092d35c672b80651b6d357e8428d71028a357a75bc0ef0ec105460a781509b17143428580889af7183475b461787921c0484e92008c2b185430b4a6b94d635ec17b8d8a9a5f0b046974f1f82463c7a4e6c3c5139946be22d849aa3530f643684f1f851a19b46b490d50cb1373e78f84c71b9d34de91a8d369d7b01fc75e51a788b64bfa7aac5731ea941b616d836720d946967cf8853116d467e1ef8f3e8b431c0c2d050c38dc6127c219870320ea40748614eeb85be0cd2332c7910d0a19925f2cbe50bfd3a661e882c9294d37362fd873e9b9713042648dca9a8b35146e68eeb1d863d4c74c519da4a61cf28c6c5b705b609041b383c7263131de38386f4831306246278c7693cf1bfc2ac89e6a30f4f8c46a51858dfe0f148bb941e871f156c1c75177a05e23425d0c3c5180d25e69da86b917410e460b482cf07860e444188fb1101e20e4804897907f93eee2da8fba871f11cc1c7515985060f448ac51638dfe15647d250a398ea428a877c6f321dd443e17083249b1b0a0c1e18d8ca1df314c3a04f1982ae47024e6c3cb1399147e2508090871f53d428f838e81231d3416e86ed01213c56378873c9b933c6478a84c51b91439e1418f84930b08d44c24835906a4faa86fc40f18114316458938aa1874fb4a82506d8e0e09041e3906d2a0942b636b8740a11f1d5c3a250639e4237442628f26a05f12847cb501385be527c7e24f978dda1b027c8c36705b60f1c9c74f8f8e0e0b7c847441d87a23e3c20e4b3b8dfe2cea7b9c0c513010e3e1e2838f0edd3d760f9832903dd39565c28f0e9c5f395471741838dbe1b4c0c14f55827a3c9a10bc217199d060e370818327f53d4e06890de9d170b041618e8a9e871b5c39f4f23827a3da2776c6cd0daa1cfa72ace551dda0fe47624f1da5ea465a6b8cc61210a35c24edc25d04ce3a3a4e1ce31019a34aa4e0c9db13860f044e04c5198a214ea6dccc0123b904160828db89e2f4e9c76583eb1c3d3c4623093869c13) (ReplayFast.packedGroup 6 0x15144cb876526d2272c4ff90ed13da44145f789d7141220d495049978a8a288c3b2854526d22fb450489f513fe155c2ff8877204a0934a5e8ba9132d2fbe2b290830efe2b741a185cd0e8a1ef437894311fd52fb62b28713210652bc256c4ad08b64b6477c942697cf15142a08be7141d2fae5f58e7a97cf15145f389f50a8a1de451189cb1cf60f2c5f5c87911ae53525f3c54514492f8e3868c3d11690f4e1e98fa497bf19e47d24bdb894e455a5ebc3c50756301a5eacae119d9025637683c905b6128c04a8fa4872319dc1c84bd3a6ba1cf25e8cdc91b96373a5e5c0eb1e392ef652982cf16b12ea650f842b086641f451049f9940627e23bcc55b13fd005600a8778873b00541ce4ba3802a46d234ec0150d390a5e00a8296970f005478c4b61802a389a5a3c01525752ce600a8e16965300547464b15802a3ad255fc01519691bde00a86f68533005414c4651802a1942557c01518c92a8600a922e94570054700456b802a15aa500c0151f2527f600a92bc93d700548e0429b802a0a6a09bc015026d24ce00a89328bab00542ea48db802a236a49bc015126d04ee00a813a938700544f549ab802a2ca214ac0150529257e00a9168815b00540564345802a0d124a4c0151b45250600a94c481470054051409f802a027a45ac0151751026600a8098914700548b94317802a0c5a19dc0150675026e00a809a910b00549724881802a4912433c015237d20ae00a910a8faf00545d1475d802a482a391c015238d1b9600a91cc8dc3005439146df802a44ba36cc0151fe51b4e00a8ffe89c3005427044d1802a1342365c0151fb9196600a86588ca7005437246498e1a43ba24cc55b0bfe1264a6c45178d02128c3b788d511a2223c43985170c564f82320c55b29ca17fa318cc7529b22cc49b28a9a8c5f1f1412085fb11463f122dec5fb0b7910e620384388c2702dc6c6402b805600c423a8628869b00543a8834c8ba751049008a2e8b7f00544af45bd847222d22ddc9cd0ce116e636790ac8aef0054398813a84ab3fe412a449d8d024562224c6811d310c16628904e856f1b8c50042a78152270a0c3c0cd0c2500d633b80348037142c00d41838b5a477a0b7c33d154104b63748940824709c46874107814a0c1200ec037003903de0a788fe813b1914a7540958c6218ba045c70310cd00d61e1900880373b2c7e5401981d6119c6314015803201b4039801b002a16b424a401b8036022c00c401b8ca600540d781ad003600d400c864102621ad415a4035803200d4045c9fd00aa0144415401b802a00644fe805500a2166c00d40358da61b2c39e80150ca619040d781ad13560ad200dc0f70115006600c80951292005401a86410ca63a4c00c80950e6a00d400d80150b5a1b847f386530c82048c1584095806a006c00a801902c603a423380890c821b4c32986cb122a1cfc13c82b08037005400c816301d2119c04480350c82194c09640198b7216ec0838019012a2d1a00cc16f002a03a404e801b006a0064a76927917a505be00a86d30d961cf48168740820f006c00a86d30d96166c5f1401b802a00d43708107002a03a401a86530c82058400d8467011204b632582770561006e00a85a7003219243658efd032e06a40d68cc900364b6ca648183027a32b425b8bd48247006420b86d30dbe1b642dc86cb217643640599475034a064c61285bd025e4682083c1a9035a3f9c3eb406b94e6107c5434035802a00d40b180a50b5a4b3a00dc6d30db2006a01ac0150da61b2c0358743198a00d42d881ab09261ad48c7406b802a03a436986cb08d240b43a093c90b62127200dc1d503a244a200ac01500362524035401b803601ac36986cb13561cfa00dc06b002a1b4c365873902ca1cec13d801b24f203ac51589151046006420b85b90b762abc15b401b803601ac37081071fa20a840e1806b020e0bd400a873904f603ac23389030b3e44ec25f8bdb29522fd2083c06b002a006c39c873b22a21904365875d0032105c2dc8c7f17b630bc55782fd150d01ae00a806b00361ce45f3406b803601ac60c401b8036041c4a480148037006c00a81070e72495a083c01b1971029628380a48037005436986cb020e167c052801b135603ac39f86b52345006e00a859f014a048c39a801b2342006420b86d30dbe1b642dc86cb076e42ea091c10718d1006e32081b70035041e00a859f08ce029489d401b8ca60aca00ac01b002a2d1c2dd85b9012b4f24442403f8f824a3200ac01524f200fc0cd8186807f025409181bf012a005493c815d0626360408b8b3901da112458a81070e6e15dc5ef803f195630ac65b8bef19420c9c3ef92888247005408386530362039493c8641013a0ac2083ccb9012b00540da81b3190900d600c84170da61b7c36c85b90d9609dc18890ba802b025409681070ba600540d18034820f1b4c365873d135600540d1806b820e316200ac0950246006c00a81b900d626ac66282731bd101ae072801b054e09cc03586530dc20e9400c841729da05bc1ef8880854f1b2c369801b28e21cf2083c3f718fd005600d801513563314060c6b5092500560db8c130036030400a81b70da61b7c37086cb0a8e4fec1398106802b005460180d5170d041e3cc868b00d61cdc00c803d0b7616fc08382a706ea0c4491c83df139a308c6458c3b0096)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e342b490ea906b2a5c1e78afb0dde20d45388637109920d657d86ef106a21364d08af0906b51bc3748af521c6261452085fb20462bda406c2e1220a35844068cc086af0d5c4ed481d85ca2222354c35909032a542404691a0f607a484146798616199c14683b126820ad413c90ca890327342404631851e28ca03dcd1f00f518be9ad81b88c271e5c2cf88628bcb1b3c1ad45dda12e25ea28bca0b13f2282c501855913ed142633386ca88f7041c04b858d25e9025e2a28097144a15142a0809716b632cc08385090de62c4c3cb88fd1666145c73d93eb0a9211ec5a545178f2e1bcc47e8b7909462adc28b934715cd145e43a82df21ba1ba498f8b748a13151404b8a8f0dda15045ad84a3162632cc0838b330a12213443a93eb1696173ca5e8b748a131e5c5478ab7224e2de430784190e1623f43a292c5197614245ba8c77169511ee432849112fa22fa04bc545012e27742a2809707921c04083879708f6128c8ab80950de623f43bc8aed17be2cba04ac3c90ef2128c380915715da025453b447b812e15042a28a0e812f041c2a08545012e2a8c3cb8a9b0cfe156ca19887b10f241c446b847b0de623f455888a7077e436c63a447b953229a423d8517077e397a28bc79722c6229c54f8517156111ee54992a1145d025e04b84a30e02041c2a0854508f605cc2ee90db19260efca428c7d22ae3e9457645dd8a8a150408380971966128c38083c922ae29dc57686ed290a1e5c251870122ae3e945258c7d231a2cbc28bc8fd0c1e106428492c50e8911ee3cb84a30e0231d4601915715da145c53b86f311fa2cbc33c8fa508f631f228bc4a30e021bb404a86c10a9231f440e91170162123c08c82391de5025e08385410a8a025a267c1190c2d025e58084cf012e4d1c53f40979602133c3768b1f08de1e5c3808a530a2e4f1463e85cf16aa107c04b85fb283a219228bc2db07921c0446a88d320d6207c058862f047210645ab44cf8f2e0f246598acf099e29fc37988fd16ae0f7c5298bff21ad133e58f867f230a2cdc2e78b550cc23eec1418a5287a71c0434083d2890328c41e08a3e88f712442478648867308943869427095a055c3a287bd0c862e8a083c835008601d43c68f7a80eb15a42a0854500ea2a8c7a8908314a62ef45ab824117fe2f2c74740758a8a1d2c2b4878d0e1201d484190eb077e041c5598a6316622b8c5bb84a305be16dc3d582410e0a2d24a868add151a0464379907f0671041e2b4878d21062ffca6681071532290c47d8b0a820f01d42b4878d21063de43378bff299a1c243a5865f08f6041c9ce8a2f15362ac41418fbb27822ab445686f117a5041e3a5878d00ea15a484194cd17fe43ac1df8f790cde11c432f847b0e12041c1678283206e2cbc7dd8b6d0de21cf42fd8691115e315c7c1410788e215a43c68f790c7e533487590830e122984525870509021b9c37485cd0e7a297481385fb099e145c56e812f020e42ac0ed81b92476177228bca4b14c2293ca5f85570bc912068418a6105be11c42518f790c9e18fc3a590dd109a21d424094bd27d602a452e8a4f020e0ad223dca3d152623ec3c44043906a15042a28cb3132e11ec5ad8b59159e145c5ac8a53177a0a0c58083c50cbe19cc3188b370ace04cc278842b25a2010c5ab90f5163e3eec5aa40438086184c89c4631878a1bfc3d3875b11a217ec8178b8a8a2f15042a285171601184e2fd8f9d16a9145e5518bed16b511ee4cb88350a8a11ec5bd8b0f15c6145c1e286131692159c09984f114c64b4458784a3166250cc2ad915710ee226c35d86fd16e22f045bb865b1af5184e46591628a2f151423d84a3132e2dec55989930e02455c598447b88f6145c4cb8545106a128c3098abd14861aa41678bef15f6159c45981330d9a1b8c278842b0e1e18c458585ef06ca0dd44b98a728c631bf481e913911a217ec7cb93e914e5184e2a28835132e145c23d89e70cbe11c4387861318622fac2a4855b0c6222cc09986cd0dc613c4525849d21ce2fdc59783750bdd222611583208c63197c3398a4f059e0a0c24e8f8507562d1453d898527d22d0c2fd88888c2728f41e58beb0ab62b1223dc517132e15145738b130ce22994167867708e21c3c8828a8f25423ec423d45178a8a265c41a854119662fd463a83df0c622a6455e8a4329f21c7c28b88d502d21524407861303e518c62a285411966265c5fa8c750cbe18c45f588d50ab6223c9f08a4a98072b1422f8a9297eb2b9c5898ab7214a299414184710cbe19dc167903716f21c2c5998fbb17ce2dd24cbc5410a8a20d44cb8b5b16022fd44c38aa297eb2d645f6d36511aa223c32f93e114a5265e41a8545132e261c2518b7b1566117c5984997906a261c2a288350a8232cc5f684a302e6265c54c8a4307922fbc57d8a9926ca234c40f870119261c3453989270dea2c2c5f38b0897df156428b49978a8a20d45f68bef0a8a1504659817317ea0f2c5f5855b1536197c4cb4bf5894628bc9b288d30e02324c3868a290dda449c37a8a6117ce29725f7c4a313ce2a7c22f8b1897db19c45898bed169605cc649870d299a52bc1d8911319c21b3c8ce4bed94ca197c9f088af10e64fac599447b8cbe212c456847b0d22107c2fd8f1516e92f9e378860d0cd641925d4c2ef2225265e8c39364906b15042a28a0f17ce) (ReplayFast.packedGroup 6 0x407c74782f525891d1e0aa91dc87cf0cac76785051b12018432181c503a204cc6f78ee5256e03c404988651d920e0c1f3874702d63ae402f87e90fd60d1c40087cb1d1e243416190471472154451b4865835e3b8a3a3c38307ce05ac75c87eb068e1f2c9548e8e8c87055431bc06123b914160d48ee285fb135404d40619dc601842d38e24818709ac5f440618afe190c2b580611bde068467680d303fe1fbc5d286370c8601847d78dee80c3190c2b5857f1fee33b405a80b300c2030c69e40618c8615ac2bf8ff719da06cc6c480b501e206dc76481f900c2370c02880cf01263acc0ff82f905fa1fb475c8e690fca055c13b816b01120e0c767913f0686141423d464380c2370c2bf864303b237bc3a38d89028e21940db8ff719d921960308dc30c86079444e474780c2370c32181e5036a2272321c1f900c2370c02887470c8606d42c6859f03e611ec1a18ce08c8734f43a38def019e07e42bf8d89028e07fc3f69017228201846e180510b1a167c772847b2986122409986428e8f01846e181a303b62272030c7471dc6167c76e858d1dca131471281410afe213c6c480ef201a22e43f681ff00c20192427c19d03662f546f74787834237ba3a3c5a71dc5190e8308ed88c6f4b5469e4613a5a23b622e7c0cf0aef2b9469e456b98ba053c0a68141028e3b7475c8dc31b1214c644b80f526b60d2c19f86c909aa194a270c1a11dc5110e498889c8673343466f85811a1505de17881771fdd0bb670285991c0d059e1df8636825701cc8ba41258cc632743788797197622ec9d9884f004a2c6a04ac2050129025e0928095812e059c2b3855f05da283c2838797012e1d1438688650d9a273c247849110b2059c09585670de60bb404a89dc82cf141c3868797012e219436689cf0b66184c3c9412b8abe1524095809705da173c8fe8b5b16ea1384599412b8a0e1c343cb809710ca1b344e7874505da0494247849110b21e4c2b389f4824b141c3868797012e219436689cf0e8a04942838797012e1d140b08fb5091e12442cd8c1b0f0a106442c820506710496247864a812f0f3431088c90c3e183c8fe8797024a12442838695012e022442c812b02ce3d4c73681b5136e495467041258c42232430f86950f0e232c8fe870d0a0e1e5c11288e709220224877856b088615dc6c08125025616e4889945888871a6c35386b30c42187c044870d044a110c14686cb28be1d1c49a44438d66187c38690ef0c42183c298828f051642dc7f28c3d09ea110c01794591fd20e6c6a245318d4e1acc307822517460ac43218cd90a6248ec7a9456b8d361a9c359861f0e1a43bc31080890c1e08941d8856b1746190c47d874711de24d604c847891f71acc112857702560f844b1456b851e0a2c85b829d1fca30f41f188fb1b0215ac0dd48fb89ea110c86081bb1fd21aa474e48ef8e1a3d4c3a38bc7181206ea473c7970a0e187c310860f0b6631b44a948cb8ace232a3c3c61f0c1e1e1c6658ea291972324310860f12fa31c2464c5fb0b9e141c3c28b810a92159c47388ed16e623ba460c1611f9922ce0528ad8915f01840ff48a79cc614da28fc09301de1fb43f7901711721f943e88bfb115605ac08787070a3d22861c18d72913703cc199811c911315943c945e78cfa09042f348679a6a0cc468d486390ce39ba41ac50706191e4e23d85b28a63516429881bc8f2323dc4fe45d98db248ec2ec478580a231ca3b5d2d120de3a0a3afc3c3159a44d23a7c7851f410ed637787850e121d3c1da875f126a3f0c50689f30c7e3f5c509474f87b2232237bcfef1f0e398235ece3329711a366b09115220a187c8e7467582be09b46bc45ff8e1a25221ddc1b506490aee2b383bb0a9217fc2b3856d07762d3c1e2854929aa235433a8b4d163a51dc3a6888f049a409432e85b515fe11bc20f93970576228233ad4770bfe2c745a783c529aa23545a78b5115fe11bc34645ff878a51dc3b788d110e617fc73d8aea88ff21cca1942bb88fe0aec24644e18bfe402ca5e43bb8ae2159c1dd8a850a9215b45a98b2714b24a8441988790bfd0eee2b385710a9215b41dd8aa902662c9c5a9847306ea0b844cc8a5904722dac17083750de615243a786f709c2134424f8f530f222da401a902910150eee5a98b6b0ed62c9c23985ff10ee40941dd8b0707162da433a94bd0d791dae25182df06562c9c3a68a850dda0eac2ff8b0710ee21d4812881921ba453c5b2821d2706459a35ec68d16bd0e5e0f9839703dd196e2548f4b1ae911ae23583a28c6f05a484043b995f60ee43c98afb063a0ee2315c1dd23a50ee64f88af311122bf431583b9268e2ae2315cafb14e22bcc4f8862b1572218c57e83b9877220d2315c94b1182508c5788a97148222241e3863715f90ee657d8a410c562be41c5866511120ea457b8afd0dfa0ee42f08a708c571bbc167862b15fa1e1418691050b9a29c41b289728c570b3c38786ef0c562bcc3c9889b0cb6412a315c6ef0d7a1dac31589a115e2153c25190e08ed70f0c167867705061dac82046bd87860a0c1d58a7105c20dd4a2793f715e22bd435e85b50cba23545ce8ae891371bbc44d83a92219226e33b83c3050645743b583fd115a0d946e6938a911327c4431c86315f60e2c1de8afa90c7124c2b48205109a1e3497a83db15f20c3403a8fc6909b)) (q (ReplayFast.packedGroup 6 0x3b9467081ff0b023b741d18159065b0294289423d80be38946c48147203e0bd40b68dc3001e033c030823d03fe0a1c0f48ee50912160476c8edd08b63a52143c05f00fe3b3c4b182c302ae3a3c1a3837e847b017c712816902da370c05b87ef174a08f41df81f32556530c4738824847b017c3f78ba502da370c71280611d9e07a477284891db23464412416d9b1203c402f8e25028e00e40b4800f0126033c02380b718ae04640f683bf02da1fb43f787f3202e22e43f287d10176284405f816b0d061c1c28f82df04760a0c5d8882082db3624078805f1c4a051c0078093019e07fc00887c90fd202ec0b5816d047a1f6c3e8916b203d08f600782830d0605a405b805f023207b41df80f11c4a051c01c8093019e011c50880bf0e0e0b7c8548bc30faa08ec80d882110160fd4930423b897e08ec11e87b50f3e112c216840502df110476c401180be38946c4814700c21f4c3ee901f142202fc27e82f506ce12fc1958edd1d7205943ab8512801f05a402f8e25016e316c62b8bad0f921f1c3e987dd0fce004411c800f1b8607b40a08a11017e0efc383816f1b12407c7c0899482df05bc75c805f1c4a2eb43e38ba507ea3b24127903b1cd2003c6e187c90fba02fc1968a110e0e05a405b81ed077e07bc2a480f302821f9c04980cf008e2aac4ca816b06ce129c123424f85562092123c4bf0ff2018401d82870f660e3427f882f1dba41d44a184cb089a3b4a0b7c05f1c4a2eb43e487dd001e370c05f832b142212fc07981410022405c3e38ba5019e011c12186f3062a39a401d928b02021cec6768ee7119609943d041019dba4a2476c92371189003e008805f1c4a2eb480b87ed18ba003c12381e91dca093c75c816f02023b740a78332820303d4364810106aa194a127c05f049e3892199c58128a1091e007801100be05a405b81f312c60d5c07a8c5d048b05bc84484e3247a194a007c01100be38945d687c90fa636240a3901f05ea003c4b1820f82ae4b1a007c05f1c4a2eb46c481470f921f4c80f82f5002201fc1a983291d724a1c7348ffb11ea003a106c44f01ed074e19880be8023017c7128093175a004474781d31cd21f244008259041e0914382820d048e3ae4127c3f50c863b22123c05f1c4a024c5d680111d1e074c73487c91002096410782450e0a083419587f904860bd4899424382ba01fc1bf420d8f8e1f9c3e487d300be389462d8c571b12051c078901f250e05ac0b684a3075652941e092d683a7017c7128bad0f8e1f9c3e487d3012608740e98d89028e03c480f816b07560b74376836707820ff440b82fe83a7017c71281d3062a0c6c84d41d3865636046e183311d72057425d40119d1e017c7128bad0f9220043ee8baf1cd202fc6e1824703a6004407882431b120834243424780be38945d687c90fba02fc6e18801175e39a40a3814d1b123ae4106c3151b01074e02f8e25175a1f1c3f380930f9220047478baf1cd205b40b587dd017e370c5d287d302d202dc0e983bf03e615244b183ef113a0fac1c483111b02362480f84a30dda3b8c17f81b7102a33b47d38f711375074e02f8e25175a1f243ee80bf1b861f1c5d280cf1d9e074c75c83f51d92017c7128bad0f8e2e9477181b71049074e0f48ee500be389403f8061068628b42c08edd08ce240c94580e519d902fe0a0914280bf01746e181d31dca072c0ea81d71bde34f47678093049e3a3c199805f0f921f1c3ee87e72536362445081a71d91017e02e8dc303a63b940ea81cb1bde075c767820d049e3a3c02f8edd02c634f4161809300fe01845fd87ff017e032c67688231db2119c24d8433254e1064487405f866634f416184bf028a131c44d8ed90fc21f7c40287cb17f6017c12385df1189093e1278edd00a601fc2338ce4849f083425f805d1b86131c76c814503a63b940e58def03ae3b3c0ea8d3d00fe018422d80f303ae072c1279001065653dc08e83838fb61f9c2b985151329093e0188291088a41ec1258480841b01746e181d31dca072c6f780f307063b7449587df1082075469e8093009201fc282844b08d2118422d8ed31db200f420384390f3e177c892820d049d141607488c88707074c77281d71d9e075469e807f00c213ec0b1846701d202248588e8f0586242c483856d121220a448241d380fe074c76e81630aee074c76e805d1b8601fc1c184c91db2015422e8ce48707074c76e846700fe339402e8dc300aa3b6424483830fbe22ac2828d8887071f2c42092c1100623ec67641d383a637bc0c882011295074e02e8dc3098a03cc49587db174a1f9c4868ced0706074c4beca351a79252e0e48ecf038e34f402e8dc3098a13ec2a4807f01d20e8c04490b10f0a3a3c1618906926b37bc0ce8ee287073b3c02e8dc3011e22841c1490d835a3b8a47dc8e71da523be0528ce091cf018480a48cb9dce018422a90151da501fe03f80871193018424a47bb99da023c7348ec9251a1efc3dd87f90fca46648994865829e115c2c0841a904b4a346764643836a3b8a1f3c14f29210e8e2338461298501760aa806100ba073c8ee438390ca3b2202ec061104a34f42828d8902aa014476783e70c8607140e88def1dca03c4049820310ca3b241c1816b0fd21fac3e987cb17623ae402e84891db240b48d78e0d1f6a0e8c240405d8126450405f805d0586) (q (ReplayFast.packedGroup 6 0x1354557403f800e3b74007806108ce031c69e8093212602ac6764007807e001c05781f9008e239c0dc4047800e530201fc4e101f6001c05781f90386011c29280071b1202bc764803f02de446c0b6416f808e149400384fb00c200fc0b682f529864a5c6c1416d800e362405794a90886370a01fc00f00c212fc2ba4007926a3b8c05781f90366001c67080af2741001e0d98ced02da02bc00781f919c205bc6e180f303a60e04003803f0fd5074e0d98ec9001e0e6c7e18a6d055d05be07a806682db02bc44e40fb815e03de0fc8ce0815f011c77181b509f6003c03094c308c2505c2118025092632ec2eb870d0af501fe3e69140808f3b940078047097e130476c84c51b864d6c27d807e808f3b942c0800f008e3b6422780f700bf034c0678ced22be34f2023cee50b023b8c27d8061001e28142b58011008e370c272805f00ff4b44a61405f801e018462e8897036a067491e86df168e3b246f790b913c9011e42780ae80231f8c45c88370fda22bc281400f80c2003c69e88dd02da3b740238dc3001e34f40088def03c23b94262805f1c4a160403f8ced01a6083476c4011801e34f406f805f1c4a01fc67680d300222e940b68edd008e370c0a0804900c203cc46e8ed9089e131c9448ae10fbe160477281eb113a51c4773832701f50046008807f801e315469e40118fde017c7128ced01a600440b68edd00be38940238dc30282003c69e81ff12c616040f58ee48023017c7128ced01a61f6c3f7816d1dba011c6e18141001e34f403f81ff0b023b940f081eb1bde3b3c44e80bf011e0cac1e0889f1ae600443f4416d80be003c69e807f15ca057c0b28eb912c636240078d3d00c2077c0f58def1dca23740238dc300be389476c84c9115652a43ed82f905f62e9476480fb849e39a2023c00f1a7a01fc0238d8902a62b9476e80fb001e34f40f38ee500be38942c080471b12054c027807f01be0224225845b1db205ae26080f681f7017c71280471b12034c67681b31dc5011e02f8e250212011c0698ced11ce530c02f8e2500fe05642e74047808e003c69e805f1c4a051c0f38ee503ca01fc0ff89630b02055c5728edc808f017c71281470212003c69e81e71dca1fc443580471dba530c2c08db50c25011e0078d3d00fe0564572400f801e37bc303805f1c4a003c6f780fb03b6370c02380cf00c23b8c0ce81a11b1233b40468467048a44ec25f900d0203466c3ed40fb80be38940078def0c0e2272057c8ab1b11011e0078def00be389477180471dca078c0d1889c808f017c7128edd029e1604a2887ef174a003c6f78ee3019e068496a8cec801f03ec37982871b8603cc02f8e25028205a411e816d001e024c067804700fe018405787e90fd61f743e58a11017e02ec25f832b02d63ae40ae8315062639a401d823b1d1e4c6c129810107be414c289416b865612fc02f807f06ca0cc46708e8f06364004734803106c2112c216816e815f03ec17a8169016e017c14381ef0a92370c0798e25028208f41df816d0126033c023899502d614541c080af03fe074c4ef91411f3212fc38384a70f920cac16f87f907be1ddc1218eb919c20fd41b4831b048e39a2121c6f318ba1b6417a807f062a0c2473483330ca5074e02f8e25050e370c0a080cf015e07fc00780f3012605ac1418381132a145407d86f305ea05a405b81ef047a0efc0b68c5d0d06074c75c831506120c4c7348ec9070e090c19583df0eee15c436c865306aa28443838821179a1eec46584ff0e763b721aac07f0fc21ff4199d1331d1e12cc1294243862a39a418486f305ea370c0b4805f1c4a01fc05f87e10fb61ff45d2913325163a3c6768341130240041298571005a12cc7ea41d3801e1a0c07d82f5050e370c079805f047a0efc0b68e2506ca0fd4670831b20763afc14183311322419a057c00f050e370c079809302d60a0c07d805f1c4a050411e83bf02da033c02387ed0fe6405c45c80bb142202fc34182df015e1c1c3418eb910420c5411d803b1cd103ee00782430d06018402f8e25047a0a1c6e18169016e07bc07d833301e605041df816d0126033c03f90351d72074c4ca816b050602bc45c87ed03fe0d5c40582c5066209748b58ebe83a7017c712814100fe1fa43f587e70fba1fbc50881d303fe3a3c8008d95005a39a49c0836109fe3b72057c0bf05be074c1fa901b015e529a121c06100be389411e82871b8605a405b81ef01f60ccc2a480f302820efc0b6800f0126033c02389df22823e646e284a70f921f1c80b87070fba1f9c3f6816b03fe090c85482df1d72074c1fa83691d1e091c6ca8e6886670cac1ed8383017d03ee0b480b700be0a1c0f785491b8603cc7128141047a05b40078093019e12fc2b685711422311c4ef94ad0fb61f9c0b5838107be0d5407d84730d06017c62e838906662214477438990aa0d5e439940486ab017c0b694030c863382199c06128fe2942143c23d03d23b940b680f518ba36043798ee3036633b4143830914fa220470a8186850f05b477181b5048b017c670423d82da003c0b480b700be317476781f303da0b0c747896306ae03d4122416d801e024c02f8e251b12051c078816d1b8608f43e78b350fca3b940b581e9090908f60b68dc31b12017c7128147001e033c03f8061203e0bd411e9141050e405c0f483290fda) (ReplayFast.packedGroup 6 0x2ac969435585fa015402885ab09e20a144ba912322f22472142c6ff05090bf617e86710c390cce0cc945e85fb187417e833312450cc674d83311ddd0cce51d833283bf15040ef433391f20c761e6892285fb187418e89be85ef01b40398437092d04ae330812a854f01540288cf680eb0f6c03a42a592320f144804287837a0aac0dd4259840a23a2127c4a90ea61c344bd4247837e18440e140759f8e081403a42458de6319c32942439d8a3b042c08e18847b1c1416787c50bce407431690c4841b0eec19041e18dda38b20efc5610a7214dc32686d523e9074e0b7820d285d05be8c481e1075624b45fb839b14e605bc53d81d313d22a3c2eb8a8682df15b46b792f503be05ba11dd16f157d074e1d581d283c30e6c0f0942f158a2af411d8ae70ade4bd48c58ae28477155433f846f29a62b2c2b6823b214e39c211dc4a911aa235c12687a90916160c21584fb09b213bc36385fe841b0e6c0f0c5410752158c1028175037e29540de41df94ee2a3c33f8a6f078a02a45398541285e15543b788d5204a52f423e916d150d05be5398a6f14ee2a3c618867f02de50bc2aa81de82df05bc2a083a9037e08141cd41df8ede235446b824d0f522f641cd80b702ea522c2c4895d03f215b41cb41d3a9a629ea0cdce49032633f20b7c1750735056e5378a2914d229ec53b87ab1515050e33188ba8257128c2389056824305cc3c04101837a070407dc0e1041503de19f84f2817b218c26f90d2815f2864057888b142d02be50c80af0e9e286a057c0bd14321bbc05789e5078a19cc3d188d511a20ef44d0910d141a27cc2518beb124a3ac47cb85491426274c38680f3a18e438c2328735215502f650c80f314361bf450a8665142e02f437789a1141a27cca168bea81e71d3c50c40d98de61c243a886d125ea0f741ba82e11ac2441430f86e509a20d7c33a8512817b271c05783c313c902be05783b5143102be05e8a1713e61bdc0578877111e271c56f89fa817b0ec41c58a18815f05a40bf851d1419018607e90c880bf220427b402581ea04e498e82fc804700940118d47035e3562012c0231a8e02bc6a08d2b00be00945228d1480bf38c406b82a5000d00960288d1b01de00e40a08025065647ec08e82f500be1f7a012c039015e350402a8d5300a634d40288d1b00de01c41bf82f5021e52a43ea84c71abe355439d8d5c80470184695815b075202bc6a080551aa6014c69a80511a3601bc0118d151a0234b405e8025105a4c247e18d5d0bc612ec9de89a6804b009403984251a2a014468d80531a6a340469680af1a820c1c1d490fc817b01846958d512296490a030c0bd01b234b4416947b1a2a04ac6a880af1a8201847ce40d981b2345405e947a81b3014c69a80511a02346a05ec0531a6a014468d80d91a2a02f471880d7000e0a846808d2c817b0bd40288d1b01b2345408787d50fa200e40a080551aa6014c69a83511abe35740798d2d01ee1ebc02980bd1a6903de02a8d53004a113407d40f385ea014468d80d91a2a043c3ea87fb00a644cc69a40d981b2014c69a80af1a820c5469682f500a2346c0a080551aa6009460f8d51089a2f3206cce310366356202fc0511a3604fc0578d4100aa354c0298d350046357c6ae805f0e7609646aa8d2d096e05ba02fc0531a6a01546a980511a3604fc6af8d5d015e35041a887b5089e017a057c05300a2346c43380f7020202bc06c8d14815f0484663803700aa354c012807302b634ac15380af089a108c6a840af81ee014c0288d351a36050c05780f307ea34740cd8d4682b706a46ac4121834a06c40ad8d2a82030404696812105560a846a3816d87e6001a090c2f50046040469680f700a601444338d3504ba346c0a180551aa60d44663803702da345409082f90fbe351c14f800701aa26a45f4844d1aba05be9848d5082db0bd4a3d415b87ea351a080c2fb05ee34546a381b51ab103ee7228d5081ef01546a980511a36131c6aa807300de12fc264899f1ab503668958120817b095c12d800701d61acc16b40af84ba0cc43b04061896e017e39d8d5480bb0294644403f80963efa007d23d0371001e01f8edd00be003c6c480071c4a01746e1806111561f6c7718197174a1f443f381af035a37bc7648ced011e2ec44508eb91d9e245c4be400f80c2001c712800f02b6477202fc0071c4a03a402e8dc300c2131c76c845b092900fe0038e2502c6003c31b4007807e37bc00780071f5e34f2003c03f1bde001c76e800f03f2017c6e19119015e23ba02fc05f19da02340038edd007e37bc771819d1b12034c007856b00c203bc05e84bf0202047a05ec46703f244ec413405f80be3b8a055c71f0179017e3c3803f815602bc6e180f30092001c76e8165007e017c007856b00c21cec77388cb02de44ec25f8c47023e1f7c1938e6904ee036469e94ad1052277a057c0071dba003c62e816c815700fc77181b701ed00fe0038edd001e018462e8ced007e057c0238dc302de02ac289403f99da001c76e80fb1b8600fc23380071dba0184055913a807f3ae46c4805f01f6370c01f87bf015e1f7405f40fb82d2001c76e81f900c2056407d816f800e46aa0b6c1590e4e1ccc3c8894109aa257a07dc513014a06e2057d1310f7d02ae079800f0ad612fc671405f801e017a023c15f26b6225c07a8d811b32)))) (q (q (ReplayFast.packedGroup 6 0x119c3e141c586860d1c8be8d8080c307140304329891201fa191c4a9241a13d42b6813a83ef0db40fd83fe83e31c3498940a984f60ca202bd513151d010e02181f70dd61514251841f00ae02a425c84fb02560c8c2388045051a0ec40f88e7b0a9214740b48fef05d2130a2e1c2050bcd130e0228a2516d6081433885e683e3107c43b90251cf22e343338b7a8257011459940a987620a34022841f0cc211c425185fb0dd616d43a5886110ba22448128e791f4e43fc88f863f0cce147410e80a902d20abc7f791b905b21b5c17487b71ff217d45bc85fd0e0a2ad2021c04515ce1514021884b00ae1c7c2e285c325ed025602289bc808707dc2a28fa705ba1bac2da874b094639ec3db8043098604aa021c1f70a8a1bac09581f70a8a3e9c73d86eb008a152427d8a251696010c5b583231665010e1028095008619c40f8471f8a8a11c43308c388ddf0ec49a0405780ae15160228b1280af07dc375847100ad07de53a85450b822a2433089d903ee2a3a2a2ca75150a0c8c53c41f7883e11c42a28671040a50ec0f8c5b309f604aa06dc1f703e2036c06246e593da4edc511407780ee10cc44c45918952518400b458b8b22162a2bbc577010a13fa2c5c58b08f51b7e45b88530b051b260228a3c8d7b1b1c625466d8d16460225eceb110c212f21dec34112a101161de866d170601142a291908d6f03ac02846798db2228c0dc45438a9e39f435f4045877a011433c86bd11161d3c5b48543169e128c35b8987154a117c59146b7969e2c0c5b486b7211639ec43c88d729b22c8a35ec3bd008a19e40574695830219921a5c2e10de64d6c4fe834b1fcd19e644591888ceb0dc411889508ccb1c6c557465b8cfe01ba325c74920a9150e2a183bd0cda1af2324c6d9022d190e3858be68c6f151c7b4463180ea2132314c1750bbd18760ba8bb88c2b0ebc1e645c78eb21c2c30786f311fa1cfc26b91a119120df441142fd89220bf4a3e40d9a832171c06c461387ba1b42308c2dd078a0eac56b8b9e892f056424b4137814a056409b460785ba0eac22442458db2500a00bc0170489179e00b87928bbf005c32d45d7802e22222e7c0170c6116ae00b8be28b13005c33c4107802e041a23dc01708f5010e00b80428057005c0154019802e00622bcc0170c9115de00b90ee8ad7005c816451f802e185228dc0171b15062600b8188860b005c1824505802e51e227fc017158513de00b8c5280b3005c02c430b802e0c2a15bc017056d138600b915a89b3005c34a44cb802e263a24dc01717f9125e00b8bf0890f005c608427d802e09f2242c0171229119600b8aba888b005c5e34443802e22fa21cc0171e9510de00b8ce4845f005c117442d802e330a212c01711e10f3600b8cbc8777005c65743b5802e175a1d1c017194d0e5e00b8c9a8727005c64c4389802e325a1c3c01719290e0e00b8c9086df005c3ce4369802e32321b0c01719050d5600b8c7a863b005c638418b802e062a17ec01718c50ae600b82b885ef005c62f42a7802e3122152c01717c10a1600b8c4e84b3005c62241a3802e416a0cdc0171885060600b8c3c8263005c61b40cd802e2162055c0170fed022600b864a80e7005c6144071802e309a036c0170c51015600b8fe88067005c0194051802e0222027c67306dd008e0a0814f1bb9005e036801700e625d200bc0730c3a005c2b388f8802f013c30e8071004601b42bf801700aa014427885ad0b3e381c72e8f751bc501ce18e861c80e316ac2cc878480db187403882fd0156157430e806d019a167c7b4406d8c3a014400b804f026207bc0368073092e1e5447c413185fa02ac2ae861d0b5a16c4066c05500a23d9c6f28f5e8157187400b80ab04b2013c02881ef11d102ae30e80718b32164c2c682a680df3eb43b440538d020b141f98fc4802f014c05580170ac6033200bc053015616340b482fd002e23b40b9856712ae24fc4b383c529f60d5200bc0ab00de01b403880730262005c7ca88f88263014c055858d0b32078c0b9856705fa060417e83c51e7902ae0cd817302ea05a417e8131131625fc4a383c50d7e21e40554131826210dc0d1838a8337014c17e87650af203362a4816905fa14940bf88e5078a23e4066907111b2535447940cda246513c471405380de01b402a805100a607e40c88197050a03340e48183041613c42d882a711d5033602a804f00a2066c6cd8f3b1ba63ccc6a4808d019a03bc09f84c90912452405d428585fa23840b9876507960a920c0c93b20e624f2029c2fd00a6238402982fd0eca0604476817f05ee0f8c14242f780da01cc2a08494850b01540278f3b1e66352424488e88303014c0b482fd03024204057418180aa01440c0930b11d5060617e86ff094e455c474405385fa0154028937902ea05cc1df805310b624fc278893d0dfe129c8ab893a80a74de40ba816900a6068c0c08545071604c20c0c3bf05fa0154028897f06c2167c278828512e9014e02982f7106621e417e897f01574c8c4b24053a6f20efc17e806d00a6013c028807106aa02ac1b0838329720da47538ddf1aae39640a0911d03023b7a1b4c36905f90e0e17e870105be0e4c31d851b06d3156c2a7895886c30efc840898a86ab448c48f917912fd02ae2bf835505fa013c02880231cba3da46f180cf0ab605040ff87ed202e) (ReplayFast.packedGroup 6 0x160425f803f089e140c4348843100610d42028f128003137478d84d509be12fc0098e410172019c7928467008e04cc049800108a211347948f13085218641cc400182b2004c72080011e521cec1538cdc8003119c0268159007e004c7208c8100d23bbc01280191b2e001c134894f0002405c44e80bb03ca351a034c26b009a00fc0098e4100d20fe44248ec9087603ac13785e31d35011e0098e4109ba3c6c25f803f1902011c05e8fbd1cde37d40178723183e3ca478984510372101c8af85d500fe351a05ecc8109aa05640098e4108ce02f4777804709be137478d8665018e1cbc79483f91d92125c075826f246609d474d86010bc62752063c1590026390424284e8817b1ccc4af80bc80cf004c7208c81029a051c0338eef1b2e04cc29840b9990200e401d87851b2d019e0ac80131c8232040a681471dde00946cb403f801e3c9c01f8067018e04bc26e859f019e3c6c2448d4703b202e2097c013007e031c033800f0bce16cc083871b091e42aca1540cf807e031c033800f1e4e13742cf8f1b0912351c8af8faf0381031e0338013001e3c9c06380cf0bce16cc08385410a2e1c543c740cf807e004c0638067223217f2063c0670026003c79380c703b2351c2448f1b08b6111c06781278b3e3c92067c5e70b66041c09382490639031e0338013007e003c79380b90b3e50ac0dc906118aa3c6c2448d468173004c0de4067807e004c03381b9202a424c233942a80cf019c05c800f03b603f40ba8f551522383460081388173019c01f80131c82003c79380af0b023c842339093223206e2033c0131c82003c793806701723c842c080ae8173019c0078f2709ba3c6c24480c71a8d019e01f80131c82003c79381330172160479084672126019c7e78d46817304cc09480131c8200fc6cb81470072003c05c84dd00ce3c6c6a3809301be2b9469c81ff04ae110c3f98be91e5102e6386942b017211646bf8d09215d02e627784ab183d024e06980cf04ce33e201fc15301ea004c720800f1e4e32046c086f3007e3c8488290e90e1a1d0439e809b09ca3c6c0b580cb08c900fe6c0803f02a6004c0078f271902024c78d84891a8e07945728e5506e20092049c4dd25721b0c2088b14807f32049ad800f1e4e031c6a384891e36139401f4013802603a405c8f250352024a064cd81220a225a05cc5a71e4902ae0748093a01e50aa030d2d11e35004e31f8013025e060a009c46718da03240308df50c7e137c26e84bf02aa003c7938135039a073c6a38f0f00ce004c39a8d968027351c04980e908ce3c6c08480ab000e0b0406880b900261f2422887d31e5215ac13c8eef250e39d2055cf1b04f609f484a826f015648cc7778f291d3618041978a66802700e46a3809304ae013405d83290f92004c3d981491dde09fc13d82711e5234bc4038e9a819318fc099818280cf003c79384890d863c6a01fd35b0ed2225a007c00f03a2166c3a3400f9c821e0400780670afe4aac79084530192543c0108df51e1e09740ab814f06a2351c1f88ec904f6130c07582a712063c4c794803d038a2fec3e4803f07ce3a6c132834723ca39d20e2c2c304c63a6a064c71f01923bbc72080670afe4aac7908453029e003c3c0935b037222941a883f90c063b22064c0671e4a15fc00781dd0a4a15d2033c00f1c82019c78d80c92a1e00846fa8f0f055a11746a384eb028e365c0e290e889d72aac1618e9b068e1b0a156ce41001e0324a878df500423c3c3c08f21029e07fc3f6901704ba351c0498d3125523b2474d827b068e484c844425d83ce457c31740c980ce3c6c007825d03ce032212ec0671e360ab479085ed1c82003c3c0835104ba204472a42ad80ce3c6c0078159255a1b0c15692b9005e46f45b790470d223c3c2c98a3888bb11740f38441005e4a12274c3f9000d019e955806684c70d1c6814067801e3904790814f00ce054c9ad881121d24a440f38f0f1bea351c55582c31d360d1c5c240679e42113c720804d001e1e0412e8021285639043c08f21029e003ca878df503fe1fb480b8f0f00ce079c6a38d3109863b22033cc8100ce04ea12ed42b09d23bbc131825c89d33c846cb80391c82136e0a7841a801f136c2758777001e13a212ec25d1ce9180e7778d970072492c0758f2904d61ec443e942b282e3e242e0868b0c1113a66d7942a80cf1bc4a0b400f801e1ddc26d8e4109d2001c1f88f0f00ce180ca15400f801e13ac0998567204e424a007c77709b6390400781e91e1e0fc476484e9898650aa007ccf9190204ec00781570eee365c01c84db1e4213a478d844f1c82053c3c089311ffa4c3c78783471a8e3a6c04692a907e21f24764803f054e3ca23bbc4eb09c6320407a809b0eed1e1673a8b291b011e0606980cf19f222946a3477782a603d42718c810e3e04d43b4c6651b011c7e0f48e548bdb1c7c2f6445388a6115c227871f1e263ca478d845925b2492ca3584928ec310d4202c405183d05ae2c0844f02d51d3e08385b28bab033c133cc551a8d04767208eef029a00e43d787d10f4222e40ac8dd101de043c6e88e411dde05341b3811c84bb3bbc640825d04ce09ac74d8ec90baa3ca239ac1a91e491c7e22784531e361024789470589b24bfa055c275015518fe23385ad200d17f62cf81bc8b8b039402844c384f6118407589028973)) (q (ReplayFast.packedGroup 6 0x9e4234828d28be188c38580a30316041c2d98729031a1b8c1cf87371ad23fec11b897707ca0d7c440819da6b6070a0c7cda705f23bea0c6c2790eaa22d411d418b88d209e4382415d833a0162082c3f31e0103fe0c6818b0a524d3207cc5e701e3010402c40a38e12028a076c3152069028e6b4828d28be1dec3c68492808305fc2a3402382ba4ee2010c1f3015d005600a816100460104387802106f60c72020c797002a0584104802302aa00841bb831c804700542cd92f480431e5c00a81610412110c5db82050046025c7e684bb054624442d3859b282e14d428b8846802b1e5c248848f019a11ec01180210c42240c359869b0d4e179c1128015037606f404c83b1008228ec7b94041812e0104309857c80831e5c18183e5136900563cb8491091e033401087310d361a9c39285e709ee089404b80a311460104076818f020a00545b040ed82fe15f4654839d19a20d32020c7970922123c066847b0046008430c941701da179a010c491091e033401180210d4609f402040ed9476078c03081730901010623d94170f2e50da010c7970922123c06685e70a9211ec011809700424c3c02081e7241d01063cb804118c236a40768e571c3e396c13484b71ca603e462a839481db1e5c7b287970afe0bb407884b701da37847708f4d01ae4b4462384c71eb503b622b80ed1b823b4403292d1098e3b52076c26901ae03e47a740218f2e3ed40118491091e033423d8041004203b2020c039007a01046d092d10eb100863cb8491091e033423d85e70046025c2bf950f241e055c0108a3b183604e44c480ff074e12046cd8d491c9237dc79b814b155503b623d87971ed611ec076826904ca097c7338d951d1103b623d8c610f2e15fc076896101f211eca1b40f98d164b44a0b8ddb0b82358c89e40ed98c2395c68b8e1f1a52115c068886d13c24b4433440238f2e025c0ae82190922123c23284f7019a2edc23d85e704ea008c2be868704dd008e0ae87970432124424784f7022e03e407680270a0a0c7413b8911282e4ee423280cd08f6306c20c8041012e23147da90e904ae15fc51d80c503da0f7c1d281b10d2e3dac0118e5113c235c210cc1a702ba1e5c84c831c804736ec011821908ae136a10ccd071bb24cb46ff402388a2008c20d41798b6a1bac16d950a802b05e40bf821900290ab60f285ce852b0f8c90f427f87ea000213ac15d0a0a4ee413a427d922232743cb8225257e3c4414a4275854614ea137c30b28f909ae240919e846708cc7ce861b09b1099e10285670e9d098e2fc933b0be90976290806c847b3d147a4844d1eb1085e74f8ecd057e352a0f2c4af082907163678f4282d71d4c19141558de615da0a9c6cf042d05363a68f8e82931d4c2c8412f8e9a1eb2093c3c70479048e386876a823f1664139411d8702428a05cc7010171033e3aa8f1e818f1c2c2f740c38692048a05ec51b182d02ee36a90c281730f3c809401d8096007204ec64d013902b63aa8a00815705540564093837243cc0e1407f96ea010c5ad406994e62af420e8a4280c33cdc6cd84b71e55011e2dc86cf0dae09f439f403f94d63ba2009c6c70bc9004638680a50e81003e0dd8313037d0006000857f00223c840078013000215fc0088f21001e365ca1584b708c2405479284951fb603a47e190f30371004e793858101563902000c0111e4200fc78d844f001e365c00980011ba203bc032403f8022003c968942a8027004479080011ba2131c78d84bf001e4184a154011824e003c2338011002607e4017d0930371004e8a58e40802300440cb8f248023004425f80011ba2003c6cb80ef027e047c3ed8ba51c82004c67c80d325aa21fc6a3401383423c92008c013002203a42cb401188ce144c89d80111e5200962f58ce080233bbc7208093001e365c0008dd1009209ac012811d1e26114400840139e4a068467c8f27032e004c78d92d11e26068467c8e4101a6119c25c913b004a2e3c79440259dde003c6cb80011ba2012422a826b0239004e72080d300023744233800f1b2e03bc09f8039099249c43ef913b1dde338406185eb1e5100468308f1a801f1cd400880011ba239040078df5002615fc04992170656162c79240139c82004c0078df51e4a06cc67c8f21000237446408025097e131c78d88c508b61c2c220802f0822026c777874507f2492c7644025800233bc6e840139e4a057c25c8e41000237440ce8df5097e28443ed81b3174a4a3467c40119c8200046e88f27002215fc2c08f251e42119c0ce815f0a2637d425f8c211a8e037c5cb40119c82024c0008dd10022485c00940118022009425f8f27000237442648f1b008e39040a0809303fe1fcc0248061083600046e88049190200fc794826b064e3bbc73a8067910a48ea023c03d008d018601f8f2908aa011e9688f12807f0cac0008dd10e76139c1984025800237447208093188e004a008c00120c63c8472080011ba205040088a11002737d4007c19d1e49000600080131c82003c79380250b023c9479081590971009600080251e4205649678025024e3c82012c0131c82053c27d8001007e003c79380252856418478d844f098236d443488430ec1009687491051b0100066408001004a3c6c27684e5008e50ac6c080f50de6026c3a0404780c200960098e4100023c840a7800f1e4e) (q (ReplayFast.packedGroup 6 0x28ac4af82270b9d045e25885ce81331d4c66d90bb051614b43284021808a1ce43968721010a1e643a98461193a021c39b80210632336c85d9455005a0a2c08b81d30ca2149c6c940218ea61aac34f86b50042026401086b5055d0086230845b0d6a1c8439680210ea64334a32802705590086042808706fe020435a87390f2e1e2c0d5829d036e067c3778369056e30b410d8f5d068203843b1802081330264158828b22f60da40d0806c86670f8c7f6429586ea0a541db90ce8417104c258820a866315cc791429586ea03c414a832f06360dcc25c4295865e0c6c1b992cf06ea0cbc18d8ba706e61a343c5870f05c21bcc3a180590c3e1624221820324360a52197c375076e2542194c5650f1a0ca4283820507ba082450e83430f7a47f47f54329840a141c3c6856521061c4c7b7820709590c9e0228a22864701149c841df8f1a05fc0ef432189561b34278931115b10c3e0228a248603224ca0242f987560d9c1809066832b38741f881948467021c7ae421787da08cc10b83ef07f23aea0a5c1470296391a176caef07722c342a884fd0b0a1682171c52708710b0e79c8f3f0b02393a160c15913d5053625086e902990afe16f82410cfa408215cc3cd28aa05fc291828481b31bcc06c42a9878a0f2c3644259a406157c0818258809f1bfc2ae804e84fb1694003427b941e1de45124027805a009c451806c84f30d1413a41038dc60bac081839284eb52048a380970a82480ca578ea484df141c2b38eae84cf1c342ef425b8cfe0e3a12cc71b129105c60b893b0847711cc21985571dae48a210bc36507520fd41f6415d82ba085a11bd0d1043508ce1f68e2907d60fc47564231845e14e2070d10901c1087e1a2834a84333ddc2a58870841711dc01941ed86d614f203ac68b0f1a20d403a90ea83cf011455641cf8a0e099a0e4c6990d4a19620cdc13f007106561f48e3882bf1d5433282e3074a353c1de821b02f606020aece8b1a660af469d41318f161732020c04106fa04545d540f18de644143578a5a808301041bd82e304620c82020c15f05c61bcc3aa80410e1a04c40cd85ff0ca612ac07840f9a5f60142078c75502f603c423c8ba281e31c340e7873c80830e2c0af82e303924bd402082a70d6a0a349f48d4f074a065407c404183924bd418e838b02be0b8c0208375268e47740789384808307240af815d01ca01020aec2e31756072497a831d02be110c9f4934723ba05749c241cf88f219420e4c31d05c61bcc3aa81c504b2194c384894d0af507162b989690da1057e17186f30eaa4d1c0af8fe71fa2059400c8277063a4454393873b0e72194c7da8d4f074a303c1f28f7929fa13444b4415f82be1c3c38493de82bf057c37981c50d6a12120e2c2e31fde0a3419941a384f624a20ced0e30936431a01cc04900722fca0c8c21f0905063e134825b1d55061627d81048307128445b843309fa215a082c797002a1d1207bc5dd085103869f889ee819f1b8c07b40a389e22f446a18f05296e3c2a041d231046d019e8a580450106028c0e7810507b2019c14681850746081409e4067851a020c05181cf030a08140338105074618da033c0a30106073c082934507b20a341d28067034a0ba41d180cf268206446ca82050a8e1b746ef8da71df63a9c0c78d10819f08143cc4083851a04141d286cf00ce4d1436b82e901c2020c0b08fc924a6060c5e2408381064cc4335917b0dde04148dc828d074a0bc403380b30066011436786d70dc6028c1df80e1019e06743a185fb23e6105421591a7040e147c3389139144106762d79412819f060c2dc4083851a04141d282e9268a019c0c880cf020a4d1414683a505d2064403386cf0dae06740418163040e45bc3a186191b3906761468105074a0ba49a2819100ce1b3c36b86e301c2082c2d78743031a09e40d182328323058425d40cf8b72033c0e241058326019a051c0a300cd033e13c82b88147064c896406780ce05fc1d140678082019c0518511020a033c2d7818b82e606fa067c28d0082019c0518511020a413490482af03160672051c04103224c0403380a3051a517c0678191209a4824157818b0f3206760b983a503820c3c0e24191819e151a0c5d347097504162d1817702e64d1ca1a4067851a0abc067945f0146010403387110a0e145a033c39900cd03fe2d2879880cf019c07f87990b5e38ba07fc001020a001a033c7550306019c0e1404181460a34a2f80cf01fe01040c587450b621e620c5c2af24120a34a2f80ff0082062c07480a3000a0c640b0839f074a01440e484611b7205fc0c885b10a2e36aa0c5c0e9051a062c002831902c20e7c02889332305062e38691d50e8a13bc2d891a6808303fc051828d28be033c02091d50e8a062c38688b509e636043cc81070385062e07f8041051a1d14051945f019e1e6407f8041051a517c08382af24124f741d2817303160674154418b81fe0a3402093dd074a028c9ff839e80830a34a2f9209055e1d5418c83a50082062c4e1923b0385062e2d9849280830a3490482af06320e94a2f80cf020e010207fc28d28be124c157828d28be482413c84690c461c2c0c581070b66063437183a502e64824157827908d20a34a2f86230e164354051818b020e16cc0c686e3074a1cdc0f3822b01fe05ec2d585171c5d079e3aa9209055e) (ReplayFast.packedGroup 6 0x29ba209c045141d10460228ace880f011459b4405808a2d5a1fac04515190fbe0228aa687db011454143e7808a2d8a1f2c045145d0f360228a9a877b011455b43a7808a2b521cfc04516790e760228a20873301145924397808a295a1c9c045165d0e3e0228a4a871701145a24389808a2b9a1bfc04516f10de60228b4886e30114559436b808a2dc21b1c04516610d360228a62869701145bd4349808a2b8a19dc045163d0c160228b5a85ff01145ac42f1808a2dda176c04513650bae0228a688567011454742b1808a275a156c04514f50a760228a7e852f01142a34291808a2bb2125c045161d08de0228a42845b01144fa4229808a2c02113c0451531084e0228a7283eb011455e4193808a2c2a0aec04516a9047e0228a1e822f011452e40e3808a2caa070c045161103360228a8680f301145a14069808a2b6a00fc04516d9002600480e102ea1d4c39687390e6e038c55093c700d206bc00f828f22e203e419d807880d314ec23a8477072e03e200fc04500121cdc396872101c21ce407187531542007c333878b05b24f1c1d48365035e06dc0c985490ada148c08b8659043a19bc342815d00d202dc066811f0f122b2c55e8ac509fa1b7a08fc045023e06aca53882f10322a3c0e0c6ed05fd06ae0228a64823f112408f40cd8ea60efc24080798b7e0332034c1ab008a30c40348a8f00f229920d5c0450d922b9c1e58068832705d49e382b701f33af43ab8494803f01149e381750f324ea42b7875712aa511429b801f0c8a195c0db8c9f0565038e071854104e601140718527095e12c42e7875301f105760cc804515aa2a0c5d08b3c80d301145cc89a500d21e8c46a824d17b22b1458c8ba114ed047e02286c9149e01145eb8a2881c7047c25780090962173c371872d0e421d4c12280e102ea109407181bb0556086c1388c551eb9038e022811f001203840ba85390c9a109401484af0962173c25486e30e721c841b281f902c2081410180e31a261e6411680c502ba0d1c1a080da82bb011423683a91776086c693821d053e064c1df8a3902ba2624532415d808a06ac1df81c10aa613f40ae94bf1ead07061df8a270dda262430886c883570efc3b386ff0dfa057452641938326066452384b5207a2cec3d14199808a2daa0c9c1930332067c82f8bc91659067e0228b4a833306641ff8f9b107a1e245a09497149906662a986ff096a1db20c9c17d077242fc176417d808a2c1208fc045095e12c42e7875301c215bc2b1852d0ca21e62072c0d518d50386022875301c22a8416c800901460ea41b280e50216047c3c586e482d701144f6411f808a289402289ed0a921124044410b85d65114a3083690a560e22072c0450ea6038455082d90012028c1d480e5011227b451289dd0e02455200fc01f0845038608580e106f201f4042872d0e421d4c12284af01461ce4211811f0f1a1e2c49c80ae823f08a41f08060822f0a5ca32410b895e12c42e787530215038625784b10b9e1d4c070810b8a4e15041398101808a03e632880fe81c301142578009014612c42e7872d0e421d4c12284a90dc61ce41b280a701c603e41a0824b04da039407081010f2e1b92080c045015e1e642bd8763035641dca3240f98ea62ce4390836307c603963c6827281c712ec962821a814f12bc25885cf05ee082c1b48033016606ec053859d162101ce0398291060a0e9c23a8477019f0bc401940a387620022044c045139500862128537114e14e483486e32822195c1ed8236801300243c680210925007e3a984af02150026022872d0e421d4c122802101fe1e64004801f038206f42ce85370a720e0c37186450cae086c158827101c5007e022802101fe1e6407281d30ea61cb439c8175003e1d5c12c8b39011214bc19d80e11e110226040817508b60f8c0708f7f0145007e004801f03260224157401f808a008c01080ff0386011401080ff01ca074c3a987390332007c55084af0846364a00fc045004203fc00f81031b6d007e02280210b321e62004c04501ca00843a987210e5a1cdc13b80091146033c3cc80ff02fa04041098319193e007c1cb83690cd60de4210859d0bb203e2080c045001205d401080cf01fe1c843a9872d01ca074c55089490a5e260c08083e3119d040611483e11e11033e02287210ea61cb400488a301ca074c01087390e6e0d9408085290a4a2a8464f801f12be033c8308bd102ea05aa080c11f008a1ce400481750f1a03940e98efd186a02ba004c0210e421cb408b800903ea067c2b0856f037a058408041f58ea61b6491d419f808a1e642ce81bc8013011408b85390a6e082c10884b124761b8c07281d30e7200246c18d92822f008408b416b938a281c4f1932913a1045e2d2849281cb0f34022802101fe05fc1d18775225903367fa81f4818710f40b54099945606e2010c09900421e5c75e84948133008435a87530e421cb439c873706ee033407280990bfe05ac254833d083235fc64e90bb055d02660228021019a03a406f80e506f21e5c3c587530e5a1ce402c80990eba257c19d80c303a6106422380450f2e1e2c3a98739145606e4049817501c2028a04cc4b10a5250d2010c6b50f2e1e2c390872d0e6e021c2308c9d004202648bd872d0e4211843cb878b0e72116c0b580210ea61d5c2bd81750d561a7c32c81e5022e))))) (q (q (q (ReplayFast.packedGroup 6 0x52e10b800b07ee000411186f3060e052c0cd829987ee0c546c7814719ea035c006422384d21cdc786419b8e6e1ce478684571e0d052e637804d00963c1474b8881068e084491c85f1170d003601b82f501ca1ec480c800d0ffa363c11183151ce5002e70d8e4f042e1cdc72682690e72391c0048cd701aa00dc7218c0d000a0abc0a58db30092051407289a90016023c04687df1bce34944e1819b01062b043028e4a8337390c17a8315033635b20a5cd69055e085c002872d00121ce439b8721181a26ac0a58375062e24dc5c38f610956028c24380fe8297085c0028e1b1c9a09a466b80371c86020c1078e1300960a646b681b902962b1c072808d1a490a660ab8c0d0c9109e62cf847a83c31e5c77f800707f23974103820908862e420d1c52704f2011204dc7490aa607847e040778136139403b888f064e022433b949b045901de14c80af0f1a06844188089013601dc0b583dd09ca4a8400382b1224245fc17083b703461ada14cc57f0136124a13dc6e328a9036638387b881374bd4220829902d609ec209809b076a1e2c08f82c10562036421d82df0e9602bc2e384a3280a1ba4454839c8583110414c816b04f6104c04d80af280a21ec83892a101110a661608299056208b4379870904f6104c1da878b12d6047a160c54925e90a66376827b0826128c384874b0d0e1e2c76d808908763e441ce84190eb2054c33386cb21be3fba039c17f00e509ee116834f013602bc22e83b5023e27a4220409b8606104c1da92f5023e15241168b730136400a13ad165222d08c62b18231278d09ce3cb870f0249098e37880e70e82186425d422b82fe43ea06cc78b1db603620afc28d0eaa19940af822b0301091e14b824684bb0b54568425982fe1bda11dc6850e16183c3cb8105091e0bf439f421f8ea60dcc10f40758ad201d20a6c5b5029908be6bd906120f90216042807d0a1a15e2105c78d0342141c19485650e9d04963788225193a244430c8cbb08c61cfc0929097062d077e24981a1909a1b44193878d0efe0c3431881a10f1a1dfc18680eb232d06863c684e5000d06161d890b5000a020a09dc3c71d0d04861eb939882031cb409d40778f1a04841938077211a1dfc41a810080ef1e34090845d030a0f5c21d80890882077c20984730aae01dc1ce81a105620b6c38385db023e16d45f241a18d121c240ef87510de60ebc45a932b0966098c36c8d9505cd01de3418076830b1e3409087090882022434181df082641ec3be839d0c9e43e4158906d087644440b4823a82931b3c2dc873d1d7a1d5c9298445040e11ec0de41018f1a0ca42eb40fb8e5610b2073c74300121cf206dc25904e901061d7804081871bc430c8a5a813717ec0c24093852a12ea038cd3f0705016698382af213251f423485c4804f1d540b982c103dd00863a0856b0e79005e2c78297001301c439c872d0e420024010801704e60edc02c809b0bfe070c0de82e5016a0bdc06184f6802f00241db802700e200843a9872105c614845158093016a02cc27b8385002d009e038827300e2008400487210e720edc013934d02920162013c00900e21c84396875305c6009c1db80db062e14f40d084f3055d036e3a984af0b9e0402053c6a10531026e3a983130db2026c254805881470c4438b40718012028c39c802106ea11ec2cc807106260c545ca917b0a7101c62cc934d06d20edc0148070814700243cb837b19e501b62b184248063139c349402180120dec03687970042039c16b402180621c84004843904161914859806d0e4200240188439045e4e3401082e306ea1ce4189861507ba16ec030406d80423bf2018c0211dfa0024036803106fa0dec8dd859d0a7208ac5d94031801200c401481a9035e01c611584e080db0084004837d0ea61c8403685a901f641dc58881af032e0abc45e825d062d01b6010800906fa1c84036859d06d101b63a980fb20ee0edc1578315014e0c5a010c0210c8e193c32b828b00da01c40e5842480db008432b828f051605d403680090ade03fc3a987210a420c5c0d786b504f50086051852915a61c840048753014614a4212934d0052005c39b86450a66036c3c5822b004245fc1db90b281b7002439080a30a524d343a984250052005c299872d06ea0df41bd91bb12922e1c06d93d307bd14ae2d884f28a53002439085290a5a10e2294c5630ade12ec3a9865084f706b415740a380121c8417185a90ea61944249400981460022022c04504f503fe02280fe8a4f011465f41f1808a07c203fc04500fd024e02280928a4b01143724057808a015a0e9c04503a5056e022815a82df01140b7406b808a01aa28fc0450ba51416022948e8a070114618411d808a0472279c0451bd10e6e022839a89e30114a1744ef808a43ca276c045149113ae02294be89d30114a4244e7808a4eb2272c0452735137e022937489bb01145cc44db808a251226cc04511bd13560228cb289a301144d244c9808a427a261c04518f9130602290a0897701143cc44b5808a2d72258c045135d12b60228b74893701144dc4497808a2a4a242c0451545120e0228a9e88f301145294477808a2982232c045145111760228a0888a70114527444f808a2b12226c0451631110602289fe887b011453b443b808a277221ac04516cd108e0228b50884301145654415808a) (ReplayFast.packedGroup 6 0x35417f855907a6092a06ac0d1070e03441c083b306f21c1c1e4876d11ae1ea421a8f9f06c503461bc80d506960d2406b843501ba2354469906b20ea154c383832b09620bb48248fb9029a046c215836b20fa0d341788241191e1f1421788c701a2263206ec34b086a154c83c834881af092c06a8379064e0d2c06e8349079e1c1c06b83f501ca50fc17f40e5879e15040ba823106c60daca0f814d11a503762ae836281af0f3c4438707079e45da06ac32706c60d241bc84930ad21e34841834d0f560bc204cc09917fd022e219867b0115034e0ba81f2817f1bfc24140ad8a0e041a051c2b3053a3f4c109403d807a064204cd1a104a5023e8b881f2806f0ea444e8e4f006e023c0d0859b1e7e011426581d30346008a047c037011e0ea444e8efd1c9d00de003809919fe023c1d4889d1c9e016479c8161040600dc79f80a3039a071c6ea8df9098a051452f8bdd1359028e6a681870a02122459f8f3508b6306a01bccff006e016479c8161000e072c0ea81d11bf20d446a68e091baa14040a282cd167e03942258c1a81330ea444e8e4f035a3cf2047c16d1de9023636786d711b616e2041c453033e020c9a382ac8107120c38086810a3e234c40f8927071605cc3428fef0762142436b82ef17764cfc800407b8e1e004c1ac80110f210196378807e80c71b8c085405f8736000202cc5ad0c7e03a487b8739014a119c074816300a209dc00c805880b70dfc1de81ab13360e22026c5030d920f2c1c440398696005e1e5834c801b084c1d581f48017085c001800b002e0134032805f01060fa46d68d6720ba06e4031805b001a00e202dc003042e002c02d805f00f6020a006c003042e002c00b804d00be020c1f480070e7206546d68d6701de012482e806513620bd40dc81c300c609f400684fd1f15020e2a48001001238ec9f7829680bf085c001800b00ca017c0418e1904d2000439b8e3e8107085c001800b00ca017c02d807b87d2001c39b8e231c16097c6ca8e0e80cb01ec1f480070e6e1ce40328e2280f7000439b87391c7e019622b819480bf002c02689b1002e000c10b805f0792019466a8e191b6235ac71e80d5009203bc09f8f8b0002131439c8e3880cb26c41f480071b5a359c82e8e210e72002402480ef032a13143388f8b052e0e5202fc05b009a005c005800300ca017c0dc40659362335470c8db11ad60354024813f0fe9017e1f48dad1ace47ec21d83ab02e6125a02dc00b009a26c400b8003042e0cac0dc805b07d2001c6028dad1ace417439b87390012270c0778e23032a115c03d805f1c4213140328eb7072a15fc14b407b8e6e388c3968c0506ea382c12f8e0f067a3fec55090d51ad22efc815840d0b9d017e4d8805f00c7032c986869680bf36b4024905d0fea359a02dc32b1362335470c8db11ad6035409f80010e6e1ce471f819504d2115c75b84b7097e131c71a90611c6d01360058217009a0dd4387805f1816016c000405f842e000c005804d0e1e0dd41f48007180a016e3968244809b0abc13b80ec804701dc1874017804603f40058003002e0fa46698007042e055c390804d06ea04d409c81d9054a348428083c70786125a026c2170006005c1f480070012008c0058c05041e0134918872d02ae05cc0bd8b39030202b2026c3e919a62b1c690807b0a01008e0058003002e0fa46028007042e26ac0114017842e000c0058e190002335460589ab002e421c69181d900470abc0dc81572365005e00580031c32000410b87371c7e302c4d5872d02ae2ce44a08b89067e384402f82bd1c6e4ef42f189c88017000c1f883eb0016000410b801702ae1cdc763820f1d0a097c0258ce901a600dc62680630e720654432921502020774a1a401780060fac1f88001042e36fc39b8ec70e5a050400183eb07e233a4069800b002e07fc3f987f1006e31340318001042e17ec39c819501ba49ec12b825f1cca3a147fd821121aa35a4335902b177e4dfc12885cf08121c642f9401787d600041f88217002e1ce476040178afe0fac00083f1042e13ec1218ec309de37b439b8ec708ae050402480d3006e023c00b87c100b61ed200bc7df0fd602fc1e08d728017000c1f583f119d2034c01b8001042e1cdc39c80091d8e065422b814f001636fc00b857f052e3b0a00bc04905ea07fc20d87ef04ca1f44732810f062a3612005c00307d6000410b86f30e7206540a783f10e6e3b1c22b837b06ea1c8467480d3189a24dc5c384bf0016090c47f400b86ea1c843798b8703ba138c04c40038016085c001801707ee035c6378cf5000200dc011800501061ce4783814f0e421cdc004872d1e1a19e4134845701ca023c0468df31a862b044328f0a8047012c0248e97041e371a00bc003042e005c13e81bf0046070a00bc49300063aec0038f170d561a7c86a86cb03a60a5a006c18509e1000e0018217001a09f4026400d801a000c00382170e4212ec00b8d690f05005e0018ebb002e085a026c0a3055d005e00380171e2d00360018ebb000e085c0048797052e3c5a001c00b042e0fdc00080031b8e066c0a0804907ee000406b800d04460a62006ccf51ce60984006400380160fdc0008cf518de035c37982f5042e088c0a58e730336000c6c780f506121ce4783814f001a2f340268e971e0a2204844400381ae0bd40a380030019)) (q (ReplayFast.packedGroup 6 0x59e14690bd02ce0e920e0c1a3023e025c057841300460f144b8822c823f08b42098035023e05ac1748fef02d2022428e8877111e2b7c220411f8112008c1e28381045a197c2098471006a0a0c24e8f8507520e6c1ce9115130a042425e811e8347104c0d184710459068e22e841300464d8c3408088808b08e40c14035804610ec38080770792070411680350826145ca1f4035839a011408f843b006a070422e84a103460eec15841cd887600d4022811f0382117411684a1034608ac15841c18382025c1168035039a10ec115c023079201dc05789710456104a0e6c045023e00d421d802307920ac40d184a308264904057822d088219849f388cd2925068e01187010e922fe446881a2838310ec022811f00461c041e487a711aa409411694bd0881068e01183c90e0247fc044404583460a6401a881b056201dc21d802307921c045d4822d088219fc3d188d3103e14fc0e0835508260114a1f41c1804610ec38083c900ee19fc3d188d5049a00d40578555240e10ac88983230dae07320d1c0350876070440d822d00461c041e487a711b220fc15883670546068c20142a38cbe1c041e487a711aa223c33983f70d250706011843b0e020f243d388d3103200d440d82b105b60d9c33982990cd64a7c1659331043a070214cc3b1006b0a640d1802308761c041e482990f4e05ac46a880f05460e6c04480350646261408f865d27c50a8e03b80230e020f243d388d9107e234c33982df26420ff494f875b06ca0ac42fd86f321c607c408f814d08b90a6621d816b05be008c380829922aa022214cc43b02d60b7c03b83e100460f2414c82cb07e60a8c01b8fc502a6207c05788d32926110214cc16b0876008c1e4870101121a04a2d88d5101e406c11c8298854708e40d1829983060c8a05cc23901710a5614e83670909005e8d4801683c3078400b427384e6005a041c083002d029e05380168187030c00b40418082005a12ec25d002d08ee11d8016824b049400b420b8d16082a13ec295002d07160e2801681ff1a2c07f41c98392005a098c131002d005600a801683db07b400b4105820a005a06ec0dd002d09a644a801683e31a2c0f842658dde005a0aac155002d0986345852484bf171c00b42578a12005a04bc097002d095634582ba84a728ec00b42518d1652ba125c69d002d092612a8016848b1a2c4aa41118222005a121c8fd002d08c677b8016844b13fc00b41438286005a111d31f002d08461858016841f244c00b41ff8492005a0f2cac9002d077e151801683bb244400b409d813a005a0ecc43f002d0756221801683a31d6400b41cfa9d6005a0e6d039002d072e1da8016838f2e6c00b41c3a832005a0d1c68b09c9068618e801683374bd400b4195a28a005a0c8cc9d002d06363688016830f0fec00b41858bd2005a0c1c419002d0606112801682db182c00b41638c32005a0b0c68b0975057e307801682af1e2c00b41538f2e005a0a5c6b1002d051e3578016828b1ab400b41418d46005a09fc6a1002d04d6343801682431a1400b411b8cce005a087c663002d042e3108016820f187c00b41038d6a005a080c491002d03f6169801681eb397c1ec81ab07aa0f9438083bf051a03d40b98b211fde0e3c23282d90dae1b8c11b836701fa0e5c1c3809708f22f6c22940fd89d20e3c2aa94930c2e235446b8119049a1ea4903842b0eb213ac27a84fb0b0503d672f93470762005c07e867301ea0f541df8101097600041f28397244a235446b8237111e1ea4a4d83f729320e3a080c173002e03f433983d5077e0d541f2846508f2489416d836711a2185c4398fef023208dc371826f1fc6114a07ec0f50355033e17780ce81eb01dc1ec81de81e31d94a03802281df0b7417c40ed8e3a0632069c20501a503a61d6815e81cb025c0e740dd86ea03c206cc6d702a502b604b80ac81af0ec415c40d582060ada068c47503c902ee0d083db0f1a15a42e140538796014a055c3bf0d51022e2a886de80730b7c06c4017892602ac04582ff002e1e3401c834b069a441c46888731cf6092a00bc017039e0c9a055c08b05fe005c1b1855b0a9a0d2c105843481170c9c2499481002f005c0b4837906c602ac1a5855d011633ac17f408b811605fc00b40ab81a20dc4090808b86c6005c0b4837906920c9c04582ff0aae11cc914887510f621e483888d701560d2c05d83f525420d3205dc0d106e20f6c00b83790fae02ec178862b102502ae37f867f078a1dc2045c175002f03441b880170696022c21a81a107b60c9a045c08b05e20d8c1bc85510e06060c125408b81160bfc0688371002e0d2c3448d13064d022e19380d706920d8c1a6808b22d60fd2045c01706960d8c1a6868301ae0d2414183c301a20dc41ed83790a96129c38a87510de60b841ba91d322fa1b4c08c823901160bc440980ab01aa0b141ab880a81ab0b2c1db8216802f0d341b1867f06f2157437f80170ee20354a68843481ab035c1a4867f06f2157437f80170ee223447c692a107ea03549a5832706c20bfc7d2824a81af0c9c068896d06e1035611c832701a20dc41a680d512da0d2206ac3790aba1bfc33f877111aa203c80d82cb01a20dc433f83790aba1bfc3b888d11f1a4a841fa82e111aa0dbc1b594e30495034e2b180d281a3034419380d5280e0d2a06ac34d06f2) (q (ReplayFast.packedGroup 6 0x2c66f58e02811702bc8c84089930e013203ac57f200a067c095800d007213f44f48075011612b41bf816d0de2070201cc03f007215fc0d5816101d10196379806480eb003410c8304807300fc01c8677035500e601f8075033200e4009407d9f2e361a01cc03f071204741de800d015e0c14238874d0cbe06ac14182cf206e0dfc03e819f094e190c25685b50dd23ac401c4075807e0664009807500fb19c40724075807e00340cc8013015e0c1403a8169071206ac141865f0a0625e203ac03f0332004c0578305033e129c0d58389001a140c16780750b6a16dc35c86bb095a0dfc38c807d05661b04405860d203643d411c90610bed01f638c867116fa440203ac2cf050602bc1828471040a1d3432f8f830db618f4405883110c221dc42882c7254202dc15982e11cf615240f981ef06860edc9fb812d095900fe8c8803f061a02ea01fc20b2321005e237847106750036009800d0a8a005c1dc8571033600fc8c84017807e4644009800d0a8a01d400b81f480eb00342a28157052200342a281370452129c3a5803f0386089c1e087070336072c07082370f56064c0c1823902f2097c109403f801a151403a801280531b5c0448148804b0f2c07a400d80fa024c03e81f5001a08dc01f822707921c043b688d11f1a234c40f88d5101e009421887a5057e00a2006c00d02fa153c2a9820880fb084c11b8025007e089c1e4870123fe234c40f80b1124e00a611c8126804b003401f876502c2004c07f807d005207d411b9113059e4d1c36786d7000e091402380250e7d03fe01f82270ce60ea41db8213253e0b3c11b40e9859e19b4003403f802600fc109800d02fa261c0fa823705221554303403f801a0b840be83b7007e08a40b381f5078a1afc43c9433052100fe1db8765068a00fc9e9827d000200a40fa400d802600341dc80af0452156407481f50dfe076c11382370d02211446a88d311a2223c83a8f8d2542084c17083b706ea440c7d580ff059e00c207fc6f3094e03fc0a9820f04d903fe170870f06ea054c1af84cd220903a60ed8077044d003611b80e90426025c0ed8227002604cc2b3898703ea003499485e106ca1bf4283930b032644dc76580c681d30edc11b81db044e025c07481f505060f4410d82cf00521c6c3b2915d07fa0004200801306ca03fc0fc81330ace20742838171187d03a63b28987075e05ec074421b8cfe0a420edc013015e08a41e4870105225224468847f0521049e0c1819280530e0400680290436089c0ed89850326049c11b41db844e4d9446a888f09ce076a10dc029044e4d9446888d30e020b7c1c0800d0bf6438c07085b50dd205349b88209877208a438681f18c52004a014c381001a1bcc1d4876522060dd410e823509ce038410485fb27d235840f881610b2a0ee401486ff0452190414842098b9621bc45881dba71608da03ac07502d507362c6829682f705ec149846a83831c2c07341bf8e8207243a141bb826a055c3849058827312041ef82c281ab1954147828b0d29034e1ba86f314b603161ba82e104fa2074118899881870a8418f40af8ac600a203ec161000101c610485ad015d01b60148563002500a60618029005b52040094029870600a42a0802d002605d40f78c55018a06fc0dd807d076e01c2016c0130a8201b40e08029005a05648b8813901aa05d4069853914fa0d4c32b821b050e0734a4141c1802601b42d9802922e2034c00981db0a72195c29b86e300da00b453e878d03820d4c10d82871b02073618d881c83830e1c1ef41b9883e045a0d1c4fd089902ee05d801282d7094c0094137833615bc009411f83ea107c03440db87b6004a064ccfb03dd01560ba8012800b06e400280548187081400940af840e075408240a1814245c2049d347002502260bb938080f70efc72f84de80ef0a349b7801280c7074c000406182ea0a5a025c04b009236f202fc417032100fe1a28092806b0d1413e401382d60e0403b83e302d6017c15882dd007e0ea408f802300260d94004803500c602242248973015e1524165845d03be359201ac01306ca05ac1c0805f04c1004e02f82b1004605ac1e2803f006a004c03d80af08ba029406180db0de20182061c70f1dea1d0473b82fb0d7a03246cf406180f600fc01180af08ba029408f805f056205ac1e2803500ee036c0b080ff0d7a3a8c6c0938d00c102be02f82b100462f5c0b5407b80be0ac401f816b0046018c03d8745014a073203dc16b00be0ac4057802280c705ac01f805f0562008c1d4815f073a1bf42f080888027017c158803f023e1d4c01a870f00c633c41ad801300f60d64371916f01b604dc08585be80c700fc02f82b1023e1d4c01a870f00ee1bc40d180db04e6030c05281370af6018c1ae41a38de2008c0b583c5007e047c3a980350e1e23d403d81a30e7d017e1db803f82d60e0408f80350e1e01dc01f82b106ea087c199403f82d6008c17a805f078a00fa02fc16b0702047c004805e807f070417a816b0702047c01a8023073608ac90f914d1b02301c01f845d049e3fea115c16b07020bd41cd800100461b3c06d80af82a602bc04486070aaa110206dc07702d6047c011816101fe036c0e6cbd708b907060b5838100ee0f8a0d1c5bd073905ae0b5803528ae047e01a80230826068c08f8097015e07040b582e90762) (ReplayFast.packedGroup 6 0xc60078199072e0f2c3408067002e0a0c01883ef05be40fc808807b11aa234c1f3880f103e060c11c80528063003c141838103320f2c00b803509e200c41f688310bc21bf41f381d10732003c0cc800d25a20644a7184b480cf003c03483811472019c0098199072e01c41f3807707de01ee12082df0d020a0c81e901111aa234c407881f00a501de007819907ce0e5c1418381147240f44688f8d00620dd4170899904da0cba008c6f306ea358400880c480e3003c21180170026057c0cc84d9030608e43d283ef03b207fc21b839903a21a041c094d901d223541f6880f0de60dd49f4901b1166135c1658e2e80cf019c034c005074d019e00b806700d20e7c27683970dfe2114141841d11a20fb47c6906704fa0fba034c381002e13c413e839f09da0e5c1f787a50472060c12083e680cf003c0cc404f82da07948308110801f005c0ab800f030a004a012c0250025012e39c8018808f0334071806900f24614256403f9bfa36948b08d04803300fc00b81810e661c9c0b280590e76119c25c80190a26001c2bf81a106ee0dec13882771ed63d3c72e8b8711b6012c6be8455111a4ff2007c00f031900fe393801702ca118c2898125281d003e007801702d64012007c0170336004c0f181bb02ae00fc379870902d604dc0aa85cd01020734849800e807f005c0cd816b026e15d40f581e902ae036c09a803f0132011c0278731039a17ac754404f802e05ac06d804f200a04c2027c01702d603e2023d00501f21d1201fc017023600a60af81d108b6073a013c70b199e060a002c017076201dc002816b02a601c413c8041002605cc88980290379001607880770762005c0098e5f22261b8c023804f000a07140f4803f16fe009c0e6818a804f1b8c36b86cf051a05dc1d887550166033c179840f0322095c0df80a706324c1a002c01700ee004c8898047009e397c9a38173051a0ec412e80270eae001462a81ef1eba02a413b8264804f1b8c0138265007e4f740b180ec804f1b5c367828d0762097408d8755029604fc07e809f27ba146c013404f8762397c0eb852b00cd011e03b80132226397c9a383b1009e075c03388c1008d013e00b801302e6046c03b91130dae4d1c0a1915318aa03640c186e30d9e0a343aa804f03de071401f85b90e7a2dfc3ab83191996092c132404f851a0ec412e88f7044a00fe14b80e08073041c2878104802f005c009403187da3db41d34017802e00c49a38038806300fc00b918b033202bc18284a309aa0acc03f86ed00720acc4c380f50c860ef47c8837e802f462c0278017268e261c1f682eb015e0a74251845f0879005e027918b007e005c01883ed082a0ab405783c5053a15640514031802e045c8c58031078a01ec1cf819d23160e7c37f87a711aa223c08b800d272e05e203dc3c5015e01ec203800d0dfe1e9c46a889111a60edc32f875b0bf6438c0ae90ff029a0874881848480f7081405783c5076e19cc00689e700f61e8c0b884dd222a261408484bd00f101ee32f83b711aa234c4689025111e217c439868f0a3a17ec0b490e3025a01e2018c3a7084202bc0ce8410802f013c8c5807b002e10440128031089d005e8c5804f00f60f1400b829d087a00c62ad80c6802f0224102918b04aa094404580ad01ca1c341e2804f00f612fc3398117001a03cc018865f002e3b7c4568f7d26ca1e8c35d812f02fa05ea045c0eb0a0e1c341539091235902268c583c5009e01ec21184d9018d01ee05784a920a20fb43868438809f022c03d89870ce6045c8c5804f0822108c5eb82dd0756081420385670e3604cc2838479226e1d7c1c89044809f01ec4c3918b01d20224261804f17ae0b741d5844908a5013e8c5807b130e03a404484c30ce6045c210844f02ce11cc46a880f049a223c339804f23e21894245862d0f1217ec21586c9277a0f2c9af408980f6261c08b803f016e113c2ad8089018f2fac00640b789461bb433983c505ba0eac36286fd016e11dc0998567018d02de099871b0ace0814339875f016e07bc28391370721031e1c785072616156c89b8ecb018e0d9449040e985ea0e9c27884d905ba11241cb407b832619cc08b918b07de02bc24280ff00f600340748bea81ff0fbc057848505ea273424b83ab079a03fca6c855b08e6096c46a88d91242093441f836d091a2aac20041938ce6045c9b283c906ce4a7c46c883f08060a8c0064117822e0b3c8c5803f0176140c0d5839708ca19cc05786ed17ae0b741d5847908a6128c12a86c50e020f94099930b071e10ac2ad94d908e647ba08bc2cf231600fc0d58673022e234c9b280bb0a060e5c1f287a30dfe064a08bc2cf23160e5c08b82cf015e064c23c819d93ce00320c9c2cf02fb0b848c580bb08a60954099850706ea09bc1908998822f0edc9a382cf0596462c01f8117017606ac1cb83e507be114c16f8673040a085c1b284cf12dd05ee0748484822f4d1c16782cb231600fc1db80bb072e0f941ef8205029a002c10b8117016a0df40ce415d896a02bc0ae4179873202bc19d41718ce64d94242823f0905059e208823f084105862518542829318cc31d82dd07560f14164838c824f0fb429f83ee823b130c095819f0aae0c1207fc4c9075625cc8548449052a03a62ad83cc804b009415440e182e60ec40bb9347270206f205dc0f50d91)))) (q (q (ReplayFast.packedGroup 6 0x22447c6883f003a07ac1a88045005a1d145db8365068206541ff83fd09ba07f40fd82cb031e505c0ef88c50f3608f401e81b5036e0b4403786f9096e00fa016c017004617ec0af8e7f00590116005856d2009008600b870f0de2058c0298268803b013400694171e6201ac08f92a10371001e00b8031004600640b78001001615b40ba8549004203b43b6807700ce23646fc815b107e07dc003800f00d23cc4a07842923e6423a003c01703ba06440b182ab053e36548308f4119fe001c7508f3508a2007200cc0450032441403b4019802e002c02281e90ada006464480470e1e35840b181d5022a016a023c077008b005c011800b0ada097c26e854900622034076850511ae1ea402284fb00323bd41db827f0b0d011600b80230062002c2b6825f09ba2034076850511aa409479c81a304460034a698043a97a01e201ac025004500ce00b83b701aa0972016c01f00f2256c071402987aa004a013c017028d008e00b802d011a00a40118223000a009c0514005800a004c06b9050805b005c01680228053005c0118029005b048401690e48053005c04e8023005a02a40468223014601c4836808a804f01c401680a906ce026402b8bb48047005c01680a9004e01c40118005006a004c06b808b0242410c051808d20da0272011c017005a008c01380ed015201c41b380c700fe0024034802901b602340e8845900ee3bc2014c017005a009c038809901da015c0118153006201fc014809d0e1a031c02180a906ce1bac16d8095018a00cc252804501de3db4086882f1f62206440f8839229e3bac1ff8221047207f40c18337002615b40ba84a902323e2c22588c309f1011604c8283014500ce3a68bf90dea01f441d882f03ee3db4a519122805300b405480c70b6a1c1c25080910145008e016802700ae0264054807106ce01fc01480af004500a600b8067005a02a40468bb50145009e0138671018e1ba401680a90126026416f874d01da01dc0148033008a005c05183b70236031c2da802d01520abc15a8d950caa060c04680db048204ec74b83f326323a4424f8307154101160138671018100ce1db80b3001a107c0198045052e06b400480c3042d0116a0b8f2a8067005c08981b3034a00cc7848c871e563c5c20580a68053005c1db811b018242ca013c017005a024c1db86f30236009c9a5821529e2048411d8028804f005c0168077014602a407680270492435c046402f815a002a016c017001a00bc045802d013a011401891a5011a048401a8074808b01b4017402d802e00bc016801320a215b409981750c3a514c32b81ff03b210dc064805d04b900be0228017011200bc04e806509460e04023807100fe015c37682dd032207740b18417043a004c099800d024615247b88f0310ea13ec40c87d915b1011e009801706ea0b84017809d012e266406a811b076e09747f0851b01a501160098987013100be0178031097e03fc00b8671011209cc3878065001a25ac063402f811200bc00b84fd097e1b9c37480c70e1e022c02785c9011900be00b80890a9613f400690031e06017c06340218e0202fa00dc07b0f4a0114202400b801600c4010802f008e004c00b801b026604a403080fd02e64d1c07c87450f7a057c461829680c31c340408087204e02f2023c0210026011c0b980611e5e0f540474061808e00140098047268e05cc010802f001614540c480f9036e06d49718745266a492c0508697013e00c2023c0170016004c03080e902ea00c4010802f01c203f406e804700c6041c08594712126032c06f81ef1eba360404fc339000e02c48b08d7680c3005c0178031004203f406e80130016011c031947101be042c0308f5d179d018e0ef8062808f0084017801701ba004c005818101d605140a0809f0bd612543a280610465003e007804681ff003c08e4075801e01d2032c00f00c903f6007813881e7003c131404d801e0132041c00f010501fe007807e8087003c0214057801e015a055c00f015503c6007850281db003c24040e9801e04f2072c00f269103860078b1681b7003c26040d9801e15ea04ac00f0129031e00784ac818b003c24d40b7801e0f82056c00f0ae502a600783bc8147003c0d5409d801e067a04cc00f07110236007837e8117003c0954089801e0c12038c00f0565018e5db9335052d00be04580210026005c0c08175200a414428580a504ce12a404e86e10e760234017405ba19e0b848878cf106bd008604c80170026080410181d50112002c0cb81af229600841d08495052e116c7db805b101a018a02dc0170026080410181d50112002c0cb914b01321d140d7802107420a5c0f682cb092a116c7db81d106ca01c400784d100b502660058197035206bc04583a3013244540314099801e022c0058197035e0e8c1ef408b852e002a00dc01b1d96090c4a9400b8016004a010c6cf0dae0892005c00f002e00c4010808b2126125410180eb133a401402e818b048e00441ef800a8117003c00b810708b6119c5db8fb7066102267768059176d00866b791930d9a1b5401890050042267203bc00f07bd01c6007826a80d3107c0064067823607440c3845b15020842029c04b0e7d00c6007806700620e9c0cc83970796014c1f3903d11a6207c007817f033209644c3934507de09040934053802e048401ac0d704ad) (ReplayFast.packedGroup 5 0x220c2c1401f800e015400f8013208e005c0c8800d0046113421080f10075003e00b8055003e0644003802f00420364823800e8043005c02a801f032200bc1d1800e803f000400480070e1e007c01080f308c62a042894021a81e47cc9ee401f8ea6118407b40198ea60adc0158427006e25ea003c00d000e006401780430045001e13d80068033001c0008009006d001e00b801f000e00640c88417021e00bc0118031045e0034010851911aa4094126803f0cfe534c5ec847d08420ab43038500803f005c00380190322105c017802300624b440e88a9d002603d48ff88d310be00b2003c02301da0e041e580068033005c3a980010032057c0838abf003e03b400b83bf0ea605fc142807323e6148c0e48293019e111c068401f802e00043a98019157e0b64011815f0bf600bc018804102fe0a1400685490a3223544488e7f019a007c04d80788083008c017804100190066017802300320034021c0ed008300ec01fc44f089a2f5c21e403b8062534ca4988d5204a010a00cc01700020024011803102fe0034a2a828505de4f742a491a1002603d4800868103063294469885f003100be00b8041002e00043a98045162a00c4017800d0de6002401181470206505c80280e727ba1bec3858021007e1ba4330841f008e05d4026821d00760c948f1820d1d0243a40d381b1072a14ec7a68f471bf6375c0a88d2709a613f40248626809b174407688090a09011e4e080b701b23cb2022c017000200240a3900523a900fe018803f09fa01e201fc02303ce1c04071803d8cb600c201bc01702c6064425793b323a900be00b822280431344011401da8a605d407d40078176004a000c013006a00040038031003a00bc0108030805f005c011829d06760a5424294930e020b6c469881f066a08e40c18405124e11e2010c02302c211cc21e90f1079900764c380030046136c005802300230a7430384788017008c0b08499029210f2001c023089e0c042084001802e002c00e8021010a004c008870d0de60004112873d020e005c1db8211016a03940014001802e004c00e802100220214052850b0002084407280368043001c017401d802e004c02083bf01da0044406400b8026005c00586f3000e080c100802f0e1a089402c873e8017004c00b820304020752003c013002e002c2a48031004615b400380f5268e0f2c88388d310be00740c88021082e00b604194d329ae1bb421e401d8062008c00380f50796002c2a4910711a6217c2b6800d130e006600b802301063e8ca6980e2800f005c01880230032002c2b68007004200340b7800102ea152428a804d09d21dbc46a88d111b2)) (q (ReplayFast.packedGroup 4 0x8c00480030016524c468887309b25014242801b08f1002e00b802300620cec1e6946f0dd2088c0714009804600341e2800f00120034018802309b2002a007c02300121364008800d8062002401a80028013004c00384bf004600040188515001200740e981750ada4144076800d08da003c20a8497089e1c041b382db0aaa19fc01e8df11346185c666814f2959003e01180310992003c21e82eb0aaa1c045c98449199a4c844259032801f008c31c8031001e235446988d111b24094126881f1f1a20fc7d9838d0c5a18d414480190aaa2f647d494950a01006600384bf004600c41e681f70e0209d2007c017004600c4a49903d079a0e4c1b380b90305001e0068007004600c40078407004a25c2007c023000e00c400694d30676008c01880251235001e0008009004600c4003800d001e006400f88d3125e1a0407a8012803f0ba401180310aa61bfc387907520920464014835c803300bc006800f004600c4a69803e801f0004004800f006e007a007c0170062003c02a8001000e1c3c00487530046007c087819103ba1bc407981c718f2006441584fb0ee6118c2a4829b065a3644337815901561dbc46b87a92916113200fc07900aa001c011844d0076192c1e2828108424d9c009400f80461344006800f0062007c27e8fa310be) (q (ReplayFast.packedGroup 2 0x25c0008017000600e4002804b0b3e08440f04005802e0004082810103a9000e0008511002e00041038153012e0054082800500da17ac2c68002800b000400b8015020a17ac0f0400381fe2f3a000c007000a0024003870d03e200240038001004e000c9f480a50a1a142c019867500a1000e00b803101da) (ReplayFast.packedGroup 0 0x170002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33211 : (runProg 6 (evenMask 217) (s33211,get4 s33211 0) p33211).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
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
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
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
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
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
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5950 := (m.poolC false [63] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5975 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z5999 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 33] [60] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 51] [60] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6539 := (m.poolC false [29, 33] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h42 h46 h62 h64 h78 h86 h87 h96 h102 h103 h104 h106 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u22 := (R u86 Z1076 86)
  have u40 := (R u104 Z2030 104)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s33211 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3501,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u78 Z785 78),(R (R Z5011 u15 15) u103 103),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R (R u32 Z1630 32) u64 64),Z6298,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2670,(R Z7388 u46 46),Z2670,Z2670⟩⟩,⟨⟨(R u68 Z170 68),Z3759,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1023,Z5399,Z1023,Z1023⟩,⟨(R (R Z1948 u40 40) u46 46),(R Z6568 u64 64),(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨(R u53 Z2821 53),(R Z7562 u46 46),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4200 u87 87),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1311,(R (R Z5685 u62 62) u102 102),Z1311,Z1311⟩,⟨(R u42 Z2255 42),Z6856,(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨(R u57 Z3012 57),(R Z7731 u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z637,Z4652,Z637,Z637⟩,⟨Z1447,Z5958,Z1447,Z1447⟩,⟨Z2461,Z7093,Z2461,Z2461⟩,Z3261⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3577,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z879,(R (R Z5049 u15 15) u62 62),Z879,Z879⟩,⟨Z1741,Z6362,Z1741,Z1741⟩,⟨(R u124 Z2710 124),Z7431,(R u124 Z2710 124),(R u124 Z2710 124)⟩⟩,⟨⟨(R u65 Z214 65),Z3799,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u86 Z1114 86),Z5480,(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R u57 (R u42 Z2086 42) 57),(R Z6638 u46 46),(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨Z2894,(R Z7604 u64 64),Z2894,Z2894⟩⟩,⟨⟨Z517,Z4290,Z517,Z517⟩,⟨Z1336,(R Z5731 u103 103),Z1336,Z1336⟩,⟨Z2322,Z6934,Z2322,Z2322⟩,⟨(R u124 Z3085 124),(R Z7762 u64 64),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u78 Z687 78),Z4693,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1496,Z6018,Z1496,Z1496⟩,⟨Z2492,(R Z7148 u46 46),Z2492,Z2492⟩,Z3327⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3620,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z935,(R (R Z5249 u87 87) u102 102),Z935,Z935⟩,⟨(R Z1813 u103 103),Z6430,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u117 Z2738 117),(R Z7452 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R Z328 u87 87),Z3841,(R Z328 u87 87),(R Z328 u87 87)⟩,⟨Z1137,(R Z5537 u103 103),Z1137,Z1137⟩,⟨Z2194,Z6716,Z2194,Z2194⟩,⟨(R u57 Z2927 57),Z7647,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z551 4),Z4396,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1372,Z5802,Z1372,Z1372⟩,⟨(R u78 Z2378 78),(R Z6991 u64 64),(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨(R u124 Z3101 124),(R Z7796 u64 64),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u78 Z703 78),(R (R Z4922 u15 15) u87 87),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u32 Z1554 32),Z6110,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2560,(R Z7234 u46 46),Z2560,Z2560⟩,Z3376⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3712,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u4 Z982 4),(R (R Z5305 u62 62) u87 87),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u104 (R u68 Z1857 68) 104),Z6502,(R u104 (R u68 Z1857 68) 104),(R u104 (R u68 Z1857 68) 104)⟩,⟨(R u53 Z2759 53),Z7493,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4056 u15 15) u87 87),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u121 Z1265 121),Z5580,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2226,Z6793,Z2226,Z2226⟩,⟨(R u121 Z2943 121),(R Z7683 u46 46),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4545 u62 62) u103 103),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1392,Z5843,Z1392,Z1392⟩,⟨Z2430,Z7042,Z2430,Z2430⟩,⟨Z3208,(R Z7832 u64 64),Z3208,Z3208⟩⟩,⟨⟨Z746,(R (R Z4967 u15 15) u102 102),Z746,Z746⟩,⟨(R Z1602 u96 96),Z6178,(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨Z2622,(R Z7288 u46 46),Z2622,Z2622⟩,Z3428⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3536,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u78 Z799 78),(R (R Z5027 u15 15) u62 62),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u65 Z1689 65),Z6310,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2692 u60 60),(R Z7396 u64 64),(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨(R u68 Z174 68),Z3763,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u53 Z1043 53),Z5407,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1995,Z6590,Z1995,Z1995⟩,⟨(R u117 Z2843 117),(R Z7574 u46 46),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z440,(R Z4224 u87 87),Z440,Z440⟩,⟨Z1317,(R (R Z5696 u62 62) u102 102),Z1317,Z1317⟩,⟨Z2275,Z6876,Z2275,Z2275⟩,⟨(R u124 (R u121 Z3026 121) 124),(R Z7737 u46 46),(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨Z641,(R Z4666 u62 62),Z641,Z641⟩,⟨Z1459,Z5974,Z1459,Z1459⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),(R Z7117 u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,Z3293⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3586,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z890 u22 22),(R (R Z5206 u62 62) u87 87),(R Z890 u22 22),(R Z890 u22 22)⟩,⟨(R (R Z1764 u102 102) u106 106),Z6382,(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨(R u53 Z2723 53),Z7435,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨Z228,Z3808,Z228,Z228⟩,⟨(R u86 Z1118 86),Z5493,(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨(R u121 Z2121 121),(R Z6652 u64 64),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2898,(R (R Z7629 u46 46) u64 64),Z2898,Z2898⟩⟩,⟨⟨Z526,(R Z4305 u62 62),Z526,Z526⟩,⟨Z1340,(R Z5738 u103 103),Z1340,Z1340⟩,⟨Z2328,(R Z6942 u46 46),Z2328,Z2328⟩,⟨(R u124 Z3089 124),(R Z7768 u64 64),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u78 Z691 78),Z4705,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1500,Z6042,Z1500,Z1500⟩,⟨Z2496,(R (R Z7169 u46 46) u64 64),Z2496,Z2496⟩,Z3337⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3651,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z952,(R (R Z5264 u87 87) u103 103),Z952,Z952⟩,⟨(R Z1817 u103 103),Z6450,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u117 Z2742 117),(R Z7457 u46 46),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R (R Z333 u87 87) u103 103),Z3868,(R (R Z333 u87 87) u103 103),(R (R Z333 u87 87) u103 103)⟩,⟨Z1155,Z5555,Z1155,Z1155⟩,⟨Z2207,Z6733,Z2207,Z2207⟩,⟨(R u121 Z2931 121),(R Z7651 u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z560 4),Z4420,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1376,(R Z5812 u62 62),Z1376,Z1376⟩,⟨Z2401,(R Z7005 u46 46),Z2401,Z2401⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7811 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z734,(R (R Z4932 u15 15) u87 87),Z734,Z734⟩,⟨(R u32 Z1560 32),Z6130,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2581,Z7250,Z2581,Z2581⟩,Z3385⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3725,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u4 Z989 4),(R Z5325 u62 62),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u104 (R u68 Z1863 68) 104),(R Z6530 u64 64),(R u104 (R u68 Z1863 68) 104),(R u104 (R u68 Z1863 68) 104)⟩,⟨(R u117 Z2784 117),(R Z7511 u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u104 (R u68 Z378 68) 104),(R (R Z4080 u15 15) u103 103),(R u104 (R u68 Z378 68) 104),(R u104 (R u68 Z378 68) 104)⟩,⟨(R u121 Z1274 121),(R (R Z5654 u102 102) u103 103),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2233,Z6819,Z2233,Z2233⟩,⟨(R u57 (R u42 Z2954 42) 57),Z7688,(R u57 (R u42 Z2954 42) 57),(R u57 (R u42 Z2954 42) 57)⟩⟩,⟨⟨Z599,Z4600,Z599,Z599⟩,⟨(R u32 Z1399 32),Z5849,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2437,Z7071,Z2437,Z2437⟩,⟨(R Z3232 u64 64),(R (R Z7850 u46 46) u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z750,(R Z4974 u15 15),Z750,Z750⟩,⟨(R u32 Z1608 32),Z6202,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2639,(R Z7303 u46 46),Z2639,Z2639⟩,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3543,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z840 65),(R Z5035 u15 15),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1700 65),Z6322,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2698,Z7413,Z2698,Z2698⟩⟩,⟨⟨(R u1 Z182 1),Z3780,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R u117 Z1067 117),Z5426,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u104 Z2076 104),Z6602,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R Z2882 u40 40),Z7579,(R Z2882 u40 40),(R Z2882 u40 40)⟩⟩,⟨⟨(R u78 Z467 78),(R Z4238 u87 87),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1325,(R Z5704 u102 102),Z1325,Z1325⟩,⟨(R u124 Z2287 124),Z6893,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R u121 Z3036 121),(R Z7744 u46 46),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u78 Z679 78),Z4674,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1471,Z5986,Z1471,Z1471⟩,⟨Z2484,Z7129,Z2484,Z2484⟩,(R u124 Z3301 124)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3594,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u86 Z901 86),(R Z5221 u87 87),(R u86 Z901 86),(R u86 Z901 86)⟩,⟨Z1777,(R Z6400 u64 64),Z1777,Z1777⟩,⟨(R u53 Z2727 53),(R Z7443 u64 64),(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R (R Z254 u14 14) u22 22),Z3828,(R (R Z254 u14 14) u22 22),(R (R Z254 u14 14) u22 22)⟩,⟨(R u86 Z1124 86),(R Z5501 u62 62),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨(R u121 Z2128 121),(R Z6686 u64 64),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2903,Z7635,Z2903,Z2903⟩⟩,⟨⟨Z535,Z4350,Z535,Z535⟩,⟨Z1349,(R (R Z5748 u62 62) u103 103),Z1349,Z1349⟩,⟨Z2336,(R Z6967 u46 46),Z2336,Z2336⟩,⟨(R u124 Z3093 124),(R Z7775 u64 64),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u78 Z695 78),(R Z4714 u62 62),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u86 (R u78 Z1534 78) 86),Z6058,(R u86 (R u78 Z1534 78) 86),(R u86 (R u78 Z1534 78) 86)⟩,⟨(R u104 Z2500 104),Z7192,(R u104 Z2500 104),(R u104 Z2500 104)⟩,Z3352⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3677,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z967,(R Z5284 u87 87),Z967,Z967⟩,⟨(R u4 Z1828 4),Z6474,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2747 117),Z7463,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z340 4),Z3882,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1205 u22 22),Z5567,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2216,Z6771,Z2216,Z2216⟩,⟨(R u121 Z2935 121),(R Z7663 u46 46),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4505 u62 62) u102 102),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1381,(R Z5821 u62 62),Z1381,Z1381⟩,⟨Z2406,(R Z7015 u64 64),Z2406,Z2406⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7816 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z738,(R Z4943 u15 15),Z738,Z738⟩,⟨Z1568,Z6150,Z1568,Z1568⟩,⟨Z2585,(R Z7256 u64 64),Z2585,Z2585⟩,Z3413⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3733,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u68 Z1004 68),(R Z5354 u102 102),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u53 Z1879 53),Z6538,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2807 53),(R Z7521 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4106 u15 15),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1280 121),(R Z5672 u102 102),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2237,Z6837,Z2237,Z2237⟩,⟨(R u124 (R u121 Z2974 121) 124),Z7697,(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R u78 Z627 78),(R Z4613 u62 62),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1422,(R Z5858 u62 62),Z1422,Z1422⟩,⟨Z2446,Z7077,Z2446,Z2446⟩,Z3237⟩,⟨⟨Z754,(R (R Z4993 u15 15) u102 102),Z754,Z754⟩,⟨(R u32 Z1614 32),Z6222,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2659,Z7350,Z2659,Z2659⟩,Z3471⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3566,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z854 65),(R (R Z5040 u15 15) u62 62),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u42 Z1720 42),(R Z6346 u64 64),(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨(R u124 Z2703 124),Z7424,(R u124 Z2703 124),(R u124 Z2703 124)⟩⟩,⟨⟨(R u65 Z207 65),Z3787,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u86 Z1105 86),(R (R Z5452 u62 62) u102 102),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R u104 (R (R Z2080 u102 102) u103 103) 104),Z6622,(R u104 (R (R Z2080 u102 102) u103 103) 104),(R u104 (R (R Z2080 u102 102) u103 103) 104)⟩,⟨Z2890,(R Z7593 u46 46),Z2890,Z2890⟩⟩,⟨⟨Z493,(R Z4252 u87 87),Z493,Z493⟩,⟨Z1330,(R (R Z5723 u62 62) u103 103),Z1330,Z1330⟩,⟨(R Z2318 u46 46),Z6910,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u121 Z3040 121),Z7751,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4688 u62 62),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1479,Z5999,Z1479,Z1479⟩,⟨(R u104 Z2488 104),Z7137,(R u104 Z2488 104),(R u104 Z2488 104)⟩,(R Z3314 u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3614,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z917,(R Z5228 u87 87),Z917,Z917⟩,⟨Z1789,Z6412,Z1789,Z1789⟩,⟨(R u53 Z2732 53),Z7448,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R Z302 u15 15),Z3835,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R u86 Z1128 86),(R Z5523 u102 102),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨(R (R u42 Z2157 42) u46 46),(R (R Z6698 u46 46) u64 64),(R (R u42 Z2157 42) u46 46),(R (R u42 Z2157 42) u46 46)⟩,⟨(R u57 Z2916 57),(R Z7642 u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z543,Z4368,Z543,Z543⟩,⟨Z1367,Z5795,Z1367,Z1367⟩,⟨Z2345,(R Z6978 u46 46),Z2345,Z2345⟩,⟨(R u124 Z3097 124),(R Z7790 u64 64),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u78 Z699 78),(R Z4729 u62 62),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u86 Z1544 86),Z6090,(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7201 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3359⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3684,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u4 Z973 4),(R Z5297 u87 87),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1848 68),(R Z6490 u64 64),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2752 117),(R Z7483 u46 46),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z361 68),Z3886,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1235,Z5572,Z1235,Z1235⟩,⟨Z2221,Z6785,Z2221,Z2221⟩,⟨(R u121 Z2939 121),(R Z7672 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4528 u103 103),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1388,(R Z5833 u62 62),Z1388,Z1388⟩,⟨Z2413,(R (R Z7033 u46 46) u64 64),Z2413,Z2413⟩,⟨Z3203,(R Z7826 u64 64),Z3203,Z3203⟩⟩,⟨⟨Z742,(R Z4951 u15 15),Z742,Z742⟩,⟨Z1595,Z6163,Z1595,Z1595⟩,⟨Z2608,Z7273,Z2608,Z2608⟩,Z3422⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3739,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u68 Z1012 68),(R Z5372 u103 103),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R (R Z1919 u102 102) u103 103),(R Z6554 u46 46),(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨(R u53 Z2817 53),Z7539,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4116 u15 15) u62 62),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1300,(R Z5676 u102 102),Z1300,Z1300⟩,⟨Z2241,(R Z6847 u64 64),Z2241,Z2241⟩,⟨(R u121 Z2981 121),(R Z7711 u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u78 Z632 78),Z4629,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u124 Z1430 124),(R Z5868 u62 62),(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨(R Z2451 u103 103),Z7082,(R Z2451 u103 103),(R Z2451 u103 103)⟩,Z3257⟩,⟨⟨Z758,(R (R Z5004 u15 15) u103 103),Z758,Z758⟩,⟨(R u32 Z1623 32),Z6234,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2665,(R Z7369 u64 64),Z2665,Z2665⟩,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3503,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u78 Z786 78),(R Z5021 u15 15),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨(R (R u32 Z1631 32) u64 64),Z6302,(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨(R Z2688 u60 60),(R Z7391 u64 64),(R Z2688 u60 60),(R Z2688 u60 60)⟩⟩,⟨⟨(R u68 Z171 68),Z3760,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u53 Z1038 53),(R Z5401 u62 62),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z1949 u46 46),Z6570,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2822 53),Z7567,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4206 u87 87) u102 102),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1312,(R Z5689 u102 102),Z1312,Z1312⟩,⟨(R Z2267 u60 60),(R Z6859 u46 46),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u57 Z3013 57),(R Z7732 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z638,Z4653,Z638,Z638⟩,⟨Z1450,Z5962,Z1450,Z1450⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),(R Z7106 u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,Z3263⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3579,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z885 u22 22),(R (R Z5052 u15 15) u62 62),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R (R Z1760 u102 102) u106 106),Z6366,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2715,Z7432,Z2715,Z2715⟩⟩,⟨⟨(R u65 Z218 65),Z3801,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u86 Z1115 86),(R Z5486 u62 62),(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨(R u57 (R u42 Z2089 42) 57),Z6642,(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨(R u104 Z2895 104),Z7605,(R u104 Z2895 104),(R u104 Z2895 104)⟩⟩,⟨⟨Z522,Z4291,Z522,Z522⟩,⟨Z1337,(R Z5734 u103 103),Z1337,Z1337⟩,⟨Z2323,Z6936,Z2323,Z2323⟩,⟨(R u124 Z3086 124),(R Z7763 u46 46),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u78 Z688 78),(R Z4701 u62 62),(R u78 Z688 78),(R u78 Z688 78)⟩,⟨Z1497,Z6022,Z1497,Z1497⟩,⟨Z2493,Z7150,Z2493,Z2493⟩,Z3331⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3642,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z938,(R (R (R Z5256 u62 62) u87 87) u102 102),Z938,Z938⟩,⟨(R Z1814 u103 103),Z6442,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u117 Z2739 117),Z7453,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R Z329 u103 103),Z3854,(R Z329 u103 103),(R Z329 u103 103)⟩,⟨Z1146,(R Z5538 u103 103),Z1146,Z1146⟩,⟨Z2195,Z6719,Z2195,Z2195⟩,⟨(R u57 Z2928 57),(R Z7648 u46 46),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4413 u62 62),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1373,(R Z5805 u62 62),Z1373,Z1373⟩,⟨(R u78 Z2384 78),Z6992,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R u124 Z3102 124),(R Z7799 u46 46),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R u78 Z704 78),(R (R Z4923 u15 15) u87 87),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u32 Z1555 32),Z6114,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2573,(R Z7237 u64 64),Z2573,Z2573⟩,Z3378⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3716,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u4 Z984 4),(R (R Z5308 u62 62) u87 87),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1859 68),Z6506,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2780 117),Z7494,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4060 u15 15),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 Z1268 121),(R Z5582 u62 62),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2228,Z6798,Z2228,Z2228⟩,⟨(R u121 Z2944 121),(R (R Z7684 u46 46) u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4546 u62 62) u103 103),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1393,(R Z5845 u62 62),Z1393,Z1393⟩,⟨Z2431,Z7048,Z2431,Z2431⟩,⟨Z3209,(R Z7843 u46 46),Z3209,Z3209⟩⟩,⟨⟨Z747,(R Z4970 u15 15),Z747,Z747⟩,⟨(R (R Z1603 u87 87) u96 96),Z6182,(R (R Z1603 u87 87) u96 96),(R (R Z1603 u87 87) u96 96)⟩,⟨Z2623,(R (R Z7289 u46 46) u64 64),Z2623,Z2623⟩,Z3430⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3538,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z809 u96 96),(R Z5028 u15 15),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u65 Z1692 65),Z6312,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2693,Z7399,Z2693,Z2693⟩⟩,⟨⟨Z175,Z3775,Z175,Z175⟩,⟨(R u117 (R u86 Z1056 86) 117),(R Z5410 u62 62),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R Z1998 u40 40),Z6594,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2859,Z7575,Z2859,Z2859⟩⟩,⟨⟨(R u42 Z450 42),(R Z4228 u87 87),(R u42 Z450 42),(R u42 Z450 42)⟩,⟨Z1319,(R (R Z5700 u62 62) u102 102),Z1319,Z1319⟩,⟨(R u124 Z2276 124),(R Z6877 u64 64),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u124 (R u121 Z3027 121) 124),Z7738,(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨Z644,(R Z4668 u62 62),Z644,Z644⟩,⟨Z1468,Z5975,Z1468,Z1468⟩,⟨Z2481,Z7119,Z2481,Z2481⟩,(R u124 Z3295 124)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3589,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u86 Z895 86),(R Z5208 u87 87),(R u86 Z895 86),(R u86 Z895 86)⟩,⟨Z1765,(R Z6386 u46 46),Z1765,Z1765⟩,⟨(R u53 Z2724 53),Z7439,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R (R Z249 u14 14) u22 22),Z3823,(R (R Z249 u14 14) u22 22),(R (R Z249 u14 14) u22 22)⟩,⟨(R u86 Z1119 86),Z5494,(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R u121 Z2123 121),(R Z6674 u46 46),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u104 Z2899 104),(R Z7632 u64 64),(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨Z529,(R Z4306 u62 62),Z529,Z529⟩,⟨Z1341,(R (R Z5741 u62 62) u103 103),Z1341,Z1341⟩,⟨Z2330,(R Z6945 u64 64),Z2330,Z2330⟩,⟨(R u124 Z3090 124),(R Z7772 u46 46),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R u78 Z692 78),Z4706,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u32 Z1501 32),Z6046,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u104 Z2497 104),(R Z7171 u64 64),(R u104 Z2497 104),(R u104 Z2497 104)⟩,Z3339⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3671,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z958,(R (R (R Z5266 u62 62) u87 87) u103 103),Z958,Z958⟩,⟨Z1818,Z6454,Z1818,Z1818⟩,⟨(R u117 Z2743 117),Z7458,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z334,Z3875,Z334,Z334⟩,⟨Z1182,(R Z5557 u62 62),Z1182,Z1182⟩,⟨Z2210,Z6740,Z2210,Z2210⟩,⟨(R u121 Z2932 121),(R Z7656 u46 46),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4480 u102 102),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1377,(R Z5816 u62 62),Z1377,Z1377⟩,⟨Z2402,Z7006,Z2402,Z2402⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7812 u46 46),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z735,(R (R (R Z4935 u15 15) u62 62) u87 87),Z735,Z735⟩,⟨(R u32 Z1562 32),Z6134,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2582,Z7252,Z2582,Z2582⟩,Z3386⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3727,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u4 Z990 4),Z5331,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1864 68),(R Z6532 u64 64),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 (R u86 Z2786 86) 117),Z7513,(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨(R u104 (R u68 Z379 68) 104),(R Z4088 u15 15),(R u104 (R u68 Z379 68) 104),(R u104 (R u68 Z379 68) 104)⟩,⟨(R u121 Z1276 121),(R (R Z5656 u102 102) u103 103),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2234,(R Z6825 u46 46),Z2234,Z2234⟩,⟨(R u57 Z2955 57),(R Z7693 u46 46),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4601,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R u32 Z1405 32),(R Z5852 u62 62),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2439,Z7072,Z2439,Z2439⟩,⟨(R Z3233 u64 64),(R (R Z7851 u46 46) u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z751,(R Z4975 u15 15),Z751,Z751⟩,⟨(R u32 Z1609 32),Z6206,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2646,(R Z7306 u64 64),Z2646,Z2646⟩,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3550,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z845 65),(R Z5036 u15 15),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1703 65),Z6330,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2699,Z7414,Z2699,Z2699⟩⟩,⟨⟨(R u1 Z186 1),Z3782,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u117 Z1069 117),(R Z5429 u62 62),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u104 (R (R Z2077 u102 102) u103 103) 104),Z6610,(R u104 (R (R Z2077 u102 102) u103 103) 104),(R u104 (R (R Z2077 u102 102) u103 103) 104)⟩,⟨(R (R Z2883 u40 40) u64 64),Z7586,(R (R Z2883 u40 40) u64 64),(R (R Z2883 u40 40) u64 64)⟩⟩,⟨⟨(R u78 Z472 78),(R (R Z4245 u62 62) u87 87),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1326,(R (R Z5707 u62 62) u102 102),Z1326,Z1326⟩,⟨(R Z2290 u106 106),Z6899,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u121 Z3037 121),(R Z7747 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u78 Z680 78),Z4676,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1473,Z5990,Z1473,Z1473⟩,⟨(R u104 Z2485 104),(R Z7133 u46 46),(R u104 Z2485 104),(R u104 Z2485 104)⟩,(R u124 Z3302 124)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3595,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u86 Z903 86),(R (R Z5223 u87 87) u102 102),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨Z1782,Z6402,Z1782,Z1782⟩,⟨(R u53 Z2728 53),Z7444,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u86 (R u78 Z262 78) 86),Z3829,(R u86 (R u78 Z262 78) 86),(R u86 (R u78 Z262 78) 86)⟩,⟨(R u86 Z1125 86),(R Z5504 u62 62),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨(R Z2131 u106 106),(R Z6688 u64 64),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u104 Z2904 104),(R Z7639 u46 46),(R u104 Z2904 104),(R u104 Z2904 104)⟩⟩,⟨⟨Z538,Z4352,Z538,Z538⟩,⟨Z1358,(R (R Z5752 u62 62) u103 103),Z1358,Z1358⟩,⟨Z2339,Z6968,Z2339,Z2339⟩,⟨(R u124 Z3094 124),(R Z7778 u46 46),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u78 Z696 78),(R Z4715 u62 62),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u86 Z1535 86),Z6070,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2503,Z7193,Z2503,Z2503⟩,Z3353⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3680,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z968 u87 87),(R (R Z5290 u62 62) u87 87),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨(R u4 Z1833 4),(R Z6478 u46 46),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2748 117),(R Z7464 u46 46),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z345 4),Z3883,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u86 Z1221 86),Z5568,(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨Z2217,Z6781,Z2217,Z2217⟩,⟨(R u121 Z2936 121),(R Z7666 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4506 u62 62) u102 102),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1384,Z5822,Z1384,Z1384⟩,⟨Z2407,(R Z7021 u64 64),Z2407,Z2407⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7817 u64 64),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z739,(R Z4945 u15 15),Z739,Z739⟩,⟨Z1571,(R Z6154 u46 46),Z1571,Z1571⟩,⟨Z2601,(R Z7261 u46 46),Z2601,Z2601⟩,Z3415⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3735,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u68 Z1006 68),(R (R Z5361 u62 62) u102 102),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u53 Z1885 53),Z6539,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2808 53),Z7522,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4108 u15 15),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1282,(R Z5673 u102 102),Z1282,Z1282⟩,⟨Z2238,(R Z6838 u64 64),Z2238,Z2238⟩,⟨(R u124 (R u121 Z2976 121) 124),(R Z7701 u46 46),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R u78 Z628 78),(R Z4614 u62 62),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1423,Z5859,Z1423,Z1423⟩,⟨(R Z2448 u103 103),(R Z7078 u46 46),(R Z2448 u103 103),(R Z2448 u103 103)⟩,Z3244⟩,⟨⟨Z755,(R (R Z4995 u15 15) u102 102),Z755,Z755⟩,⟨(R u32 Z1617 32),Z6226,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2660,Z7353,Z2660,Z2660⟩,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3568,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z859,(R Z5041 u15 15),Z859,Z859⟩,⟨Z1724,(R Z6348 u64 64),Z1724,Z1724⟩,⟨(R u124 Z2706 124),Z7425,(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨(R u65 Z208 65),Z3789,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u86 Z1107 86),(R (R Z5462 u62 62) u103 103),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨(R u104 (R Z2081 u103 103) 104),(R Z6626 u64 64),(R u104 (R Z2081 u103 103) 104),(R u104 (R Z2081 u103 103) 104)⟩,⟨(R u104 Z2891 104),(R Z7596 u64 64),(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨Z503,Z4254,Z503,Z503⟩,⟨Z1331,(R Z5724 u103 103),Z1331,Z1331⟩,⟨(R Z2319 u46 46),(R Z6916 u64 64),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u121 Z3041 121),(R Z7753 u64 64),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u78 Z684 78),Z4690,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1485,Z6002,Z1485,Z1485⟩,⟨(R u104 Z2489 104),(R Z7141 u46 46),(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z3317⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3615,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z922,(R Z5230 u87 87),Z922,Z922⟩,⟨Z1790,Z6414,Z1790,Z1790⟩,⟨(R u53 Z2735 53),(R Z7449 u46 46),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R Z303 u15 15),Z3837,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1132,(R Z5527 u102 102),Z1132,Z1132⟩,⟨(R u42 Z2160 42),(R (R Z6700 u46 46) u64 64),(R u42 Z2160 42),(R u42 Z2160 42)⟩,⟨(R u57 Z2920 57),Z7643,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z544,(R Z4380 u103 103),Z544,Z544⟩,⟨Z1368,Z5797,Z1368,Z1368⟩,⟨Z2346,Z6979,Z2346,Z2346⟩,⟨(R u124 Z3098 124),(R Z7791 u46 46),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u78 Z700 78),(R Z4730 u62 62),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u78 Z1545 78),Z6094,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7220,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3372⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3686,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨(R u4 Z976 4),(R Z5298 u87 87),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u104 (R u68 Z1851 68) 104),(R Z6491 u64 64),(R u104 (R u68 Z1851 68) 104),(R u104 (R u68 Z1851 68) 104)⟩,⟨Z2753,(R Z7484 u46 46),Z2753,Z2753⟩⟩,⟨⟨(R u68 Z365 68),Z3954,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u57 Z1239 57),(R Z5575 u62 62),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2222,(R Z6789 u46 46),Z2222,Z2222⟩,⟨(R u121 Z2940 121),(R Z7678 u46 46),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4533 u103 103),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1389,(R Z5837 u62 62),Z1389,Z1389⟩,⟨Z2415,(R Z7035 u64 64),Z2415,Z2415⟩,⟨Z3205,(R Z7828 u46 46),Z3205,Z3205⟩⟩,⟨⟨Z743,(R Z4952 u15 15),Z743,Z743⟩,⟨Z1598,(R Z6166 u64 64),Z1598,Z1598⟩,⟨Z2610,(R Z7274 u46 46),Z2610,Z2610⟩,Z3424⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3741,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u68 Z1013 68),(R Z5388 u62 62),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R (R Z1945 u40 40) u46 46),Z6562,(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨(R u53 Z2818 53),Z7544,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4190 u87 87),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1302,(R (R Z5678 u62 62) u102 102),Z1302,Z1302⟩,⟨Z2242,Z6848,Z2242,Z2242⟩,⟨Z2999,(R Z7727 u46 46),Z2999,Z2999⟩⟩,⟨⟨(R u78 Z633 78),(R Z4641 u62 62),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u124 Z1435 124),(R Z5871 u62 62),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R Z2452 u103 103),Z7086,(R Z2452 u103 103),(R Z2452 u103 103)⟩,Z3258⟩,⟨⟨(R u32 Z777 32),(R (R Z5005 u15 15) u103 103),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u32 Z1627 32),Z6254,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2666,(R Z7373 u46 46),Z2666,Z2666⟩,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3505,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u78 Z788 78),(R Z5022 u15 15),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨Z1659,Z6304,Z1659,Z1659⟩,⟨(R Z2690 u60 60),(R Z7392 u46 46),(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨(R u68 Z172 68),Z3761,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u53 Z1039 53),Z5402,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R (R Z1950 u40 40) u46 46),Z6582,(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,⟨(R u117 Z2833 117),Z7568,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4212 u87 87) u103 103),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1315,(R (R Z5691 u62 62) u102 102),Z1315,Z1315⟩,⟨Z2273,(R Z6862 u64 64),Z2273,Z2273⟩,⟨(R u57 Z3014 57),Z7734,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z639,Z4658,Z639,Z639⟩,⟨Z1452,Z5966,Z1452,Z1452⟩,⟨(R (R Z2476 u40 40) u46 46),Z7108,(R (R Z2476 u40 40) u46 46),(R (R Z2476 u40 40) u46 46)⟩,(R u124 Z3291 124)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3581,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z887 u22 22),(R (R Z5056 u15 15) u62 62),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R Z1762 u106 106),Z6370,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u53 Z2721 53),(R Z7433 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z219 65),Z3803,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u86 Z1116 86),Z5490,(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨(R u57 (R u42 Z2093 42) 57),Z6646,(R u57 (R u42 Z2093 42) 57),(R u57 (R u42 Z2093 42) 57)⟩,⟨Z2896,(R Z7611 u64 64),Z2896,Z2896⟩⟩,⟨⟨Z523,Z4293,Z523,Z523⟩,⟨Z1338,(R (R Z5736 u62 62) u103 103),Z1338,Z1338⟩,⟨Z2325,Z6937,Z2325,Z2325⟩,⟨(R u124 Z3087 124),(R (R Z7765 u46 46) u64 64),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u78 Z689 78),(R Z4702 u62 62),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1498,(R Z6028 u64 64),Z1498,Z1498⟩,⟨(R u104 Z2494 104),(R Z7151 u64 64),(R u104 Z2494 104),(R u104 Z2494 104)⟩,Z3333⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3647,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z940,(R (R Z5257 u87 87) u102 102),Z940,Z940⟩,⟨Z1815,(R Z6446 u64 64),Z1815,Z1815⟩,⟨(R u117 Z2740 117),Z7454,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R (R Z330 u87 87) u103 103),Z3861,(R (R Z330 u87 87) u103 103),(R (R Z330 u87 87) u103 103)⟩,⟨Z1151,(R (R Z5540 u62 62) u103 103),Z1151,Z1151⟩,⟨Z2196,Z6723,Z2196,Z2196⟩,⟨(R u57 Z2929 57),Z7649,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4414 u62 62),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1374,(R Z5809 u62 62),Z1374,Z1374⟩,⟨(R u78 Z2390 78),(R Z6997 u46 46),(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨(R u124 Z3103 124),(R Z7802 u64 64),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨Z732,(R (R Z4928 u15 15) u87 87),Z732,Z732⟩,⟨(R u32 Z1557 32),Z6122,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2576,Z7243,Z2576,Z2576⟩,Z3382⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3719,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u4 Z986 4),(R (R Z5312 u62 62) u87 87),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1860 68),(R Z6518 u46 46),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2781 117),Z7502,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u104 (R u68 Z373 68) 104),(R Z4068 u15 15),(R u104 (R u68 Z373 68) 104),(R u104 (R u68 Z373 68) 104)⟩,⟨(R u121 Z1270 121),Z5583,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2230,Z6799,Z2230,Z2230⟩,⟨(R u121 Z2945 121),(R Z7686 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4548 u62 62) u103 103),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1394,Z5846,Z1394,Z1394⟩,⟨Z2433,(R Z7052 u64 64),Z2433,Z2433⟩,⟨Z3211,(R (R Z7845 u46 46) u64 64),Z3211,Z3211⟩⟩,⟨⟨Z748,(R Z4972 u15 15),Z748,Z748⟩,⟨(R (R Z1604 u87 87) u96 96),Z6186,(R (R Z1604 u87 87) u96 96),(R (R Z1604 u87 87) u96 96)⟩,⟨Z2634,(R Z7291 u64 64),Z2634,Z2634⟩,Z3441⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3539,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z811,(R Z5029 u15 15),Z811,Z811⟩,⟨(R u65 Z1694 65),Z6316,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u124 Z2694 124),Z7403,(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨(R u1 Z176 1),Z3776,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R Z5413 u62 62),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R Z2001 u40 40),(R Z6598 u64 64),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R (R Z2880 u40 40) u64 64),Z7576,(R (R Z2880 u40 40) u64 64),(R (R Z2880 u40 40) u64 64)⟩⟩,⟨⟨(R u42 Z456 42),(R Z4230 u87 87),(R u42 Z456 42),(R u42 Z456 42)⟩,⟨Z1320,(R Z5701 u102 102),Z1320,Z1320⟩,⟨(R u124 Z2278 124),(R Z6882 u64 64),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u124 (R u121 Z3028 121) 124),Z7739,(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨Z645,Z4672,Z645,Z645⟩,⟨Z1469,Z5978,Z1469,Z1469⟩,⟨(R u104 Z2482 104),(R Z7127 u64 64),(R u104 Z2482 104),(R u104 Z2482 104)⟩,(R u124 Z3296 124)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3591,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u86 Z897 86),(R Z5215 u87 87),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨Z1770,Z6394,Z1770,Z1770⟩,⟨(R u53 Z2725 53),(R Z7440 u46 46),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R Z250 u14 14),Z3826,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u86 Z1120 86),(R Z5497 u62 62),(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨(R u121 Z2125 121),Z6678,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u104 Z2901 104),Z7633,(R u104 Z2901 104),(R u104 Z2901 104)⟩⟩,⟨⟨Z531,(R Z4308 u62 62),Z531,Z531⟩,⟨Z1344,(R Z5742 u103 103),Z1344,Z1344⟩,⟨Z2332,(R Z6958 u64 64),Z2332,Z2332⟩,⟨(R u124 Z3091 124),Z7773,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u78 Z693 78),Z4708,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u86 Z1531 86),Z6050,(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R u104 Z2498 104),Z7190,(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3341⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3674,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z964 u87 87),(R Z5280 u87 87),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R u4 Z1822 4),Z6456,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2744 117),Z7459,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3880,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u32 Z1187 32),Z5561,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2212,Z6746,Z2212,Z2212⟩,⟨(R u121 Z2933 121),Z7657,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4488 u102 102),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1378,Z5817,Z1378,Z1378⟩,⟨Z2403,(R Z7008 u64 64),Z2403,Z2403⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7813 u46 46),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z736,(R (R Z4936 u15 15) u87 87),Z736,Z736⟩,⟨Z1564,Z6138,Z1564,Z1564⟩,⟨Z2583,(R Z7253 u46 46),Z2583,Z2583⟩,Z3390⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3729,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u68 Z999 68),Z5333,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1871,Z6534,Z1871,Z1871⟩,⟨(R u117 (R u86 Z2788 86) 117),(R Z7518 u46 46),(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨Z387,(R Z4092 u15 15),Z387,Z387⟩,⟨(R u121 Z1277 121),(R (R (R Z5661 u62 62) u102 102) u103 103),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2235,(R Z6828 u64 64),Z2235,Z2235⟩,⟨(R u57 (R u42 Z2956 42) 57),Z7694,(R u57 (R u42 Z2956 42) 57),(R u57 (R u42 Z2956 42) 57)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4606,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u32 Z1406 32),(R Z5855 u62 62),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2440,Z7073,Z2440,Z2440⟩,(R Z3234 u64 64)⟩,⟨⟨Z752,(R (R Z4977 u15 15) u62 62),Z752,Z752⟩,⟨(R u32 Z1611 32),Z6214,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2648,Z7333,Z2648,Z2648⟩,Z3469⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3563,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z849 65),(R Z5037 u15 15),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1706,(R Z6334 u46 46),Z1706,Z1706⟩,⟨(R u124 Z2700 124),(R Z7422 u64 64),(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨(R u65 Z202 65),Z3784,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u86 Z1103 86),Z5430,(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R u104 (R (R Z2078 u102 102) u103 103) 104),(R Z6614 u46 46),(R u104 (R (R Z2078 u102 102) u103 103) 104),(R u104 (R (R Z2078 u102 102) u103 103) 104)⟩,⟨(R (R Z2884 u40 40) u64 64),(R Z7587 u64 64),(R (R Z2884 u40 40) u64 64),(R (R Z2884 u40 40) u64 64)⟩⟩,⟨⟨(R u78 Z478 78),(R (R Z4246 u62 62) u87 87),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1328,(R Z5717 u103 103),Z1328,Z1328⟩,⟨Z2295,(R Z6900 u64 64),Z2295,Z2295⟩,⟨(R u121 Z3038 121),Z7749,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u78 Z681 78),(R Z4685 u62 62),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1474,Z5994,Z1474,Z1474⟩,⟨Z2486,Z7135,Z2486,Z2486⟩,Z3304⟩⟩,⟨⟨⟨Z35,Z3596,Z35,Z35⟩,⟨(R u86 Z908 86),(R (R Z5224 u87 87) u103 103),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨Z1787,Z6406,Z1787,Z1787⟩,⟨(R u53 Z2729 53),Z7445,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u86 (R u78 Z268 78) 86),Z3830,(R u86 (R u78 Z268 78) 86),(R u86 (R u78 Z268 78) 86)⟩,⟨(R u86 Z1126 86),Z5505,(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨(R u42 Z2145 42),(R Z6690 u46 46),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u104 Z2905 104),Z7640,(R u104 Z2905 104),(R u104 Z2905 104)⟩⟩,⟨⟨Z540,(R Z4361 u62 62),Z540,Z540⟩,⟨Z1363,Z5789,Z1363,Z1363⟩,⟨Z2342,(R Z6970 u64 64),Z2342,Z2342⟩,⟨(R u124 Z3095 124),(R Z7781 u64 64),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u78 Z697 78),Z4718,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R u78 Z1536 78),Z6074,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7197,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3355⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3682,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z969 u87 87),(R Z5294 u87 87),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u4 Z1834 4),Z6486,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2750 117),(R Z7470 u46 46),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z346 4),Z3884,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u86 Z1224 86),(R Z5570 u62 62),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨Z2219,Z6783,Z2219,Z2219⟩,⟨(R u121 Z2937 121),(R Z7669 u46 46),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4508 u62 62) u102 102),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1386,(R Z5826 u62 62),Z1386,Z1386⟩,⟨Z2409,(R Z7030 u64 64),Z2409,Z2409⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7823 u46 46),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z740,(R Z4947 u15 15),Z740,Z740⟩,⟨Z1591,Z6158,Z1591,Z1591⟩,⟨Z2602,(R Z7264 u64 64),Z2602,Z2602⟩,Z3417⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3737,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u68 Z1008 68),(R Z5362 u102 102),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 Z1914 117),Z6544,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2809 53),(R Z7530 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4113 u15 15) u62 62),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1288,(R Z5674 u102 102),Z1288,Z1288⟩,⟨Z2239,Z6839,Z2239,Z2239⟩,⟨(R u121 Z2977 121),(R Z7704 u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u78 Z629 78),(R Z4616 u62 62),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u124 Z1424 124),(R Z5862 u62 62),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R Z2449 u103 103),Z7080,(R Z2449 u103 103),(R Z2449 u103 103)⟩,Z3247⟩,⟨⟨Z756,(R (R (R Z5000 u15 15) u62 62) u102 102),Z756,Z756⟩,⟨(R u32 Z1618 32),(R Z6230 u64 64),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2661,(R Z7361 u64 64),Z2661,Z2661⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3574,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z864,(R Z5042 u15 15),Z864,Z864⟩,⟨(R u42 Z1726 42),Z6350,(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨(R u124 Z2707 124),Z7429,(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨(R u65 Z212 65),Z3792,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u86 Z1110 86),Z5476,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u104 (R Z2082 u102 102) 104),(R Z6628 u64 64),(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,⟨Z2892,(R Z7601 u46 46),Z2892,Z2892⟩⟩,⟨⟨(R Z514 u15 15),Z4280,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1334,(R Z5725 u103 103),Z1334,Z1334⟩,⟨(R Z2320 u46 46),(R Z6931 u64 64),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u124 Z3083 124),(R Z7759 u46 46),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u78 Z685 78),Z4691,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1487,Z6010,Z1487,Z1487⟩,⟨Z2490,Z7143,Z2490,Z2490⟩,Z3321⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3617,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z928,(R (R Z5233 u62 62) u87 87),Z928,Z928⟩,⟨Z1793,Z6418,Z1793,Z1793⟩,⟨(R u53 Z2736 53),Z7450,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R Z306 u15 15),Z3839,(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1134,(R (R Z5530 u62 62) u102 102),Z1134,Z1134⟩,⟨(R (R u42 Z2161 42) u46 46),(R Z6710 u64 64),(R (R u42 Z2161 42) u46 46),(R (R u42 Z2161 42) u46 46)⟩,⟨(R u57 Z2921 57),Z7644,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z546,Z4388,Z546,Z546⟩,⟨Z1369,(R Z5800 u62 62),Z1369,Z1369⟩,⟨Z2347,(R Z6981 u64 64),Z2347,Z2347⟩,⟨(R u124 Z3099 124),(R (R Z7793 u46 46) u64 64),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u78 Z701 78),(R Z4731 u62 62),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R u86 (R u78 Z1546 78) 86),(R Z6098 u64 64),(R u86 (R u78 Z1546 78) 86),(R u86 (R u78 Z1546 78) 86)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7226 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3373⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3707,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u4 Z978 4),(R (R Z5301 u62 62) u87 87),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1853 68),(R Z6492 u64 64),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2754 53),(R (R Z7485 u46 46) u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z366 68),(R Z3966 u62 62),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u57 Z1242 57),Z5577,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2224,Z6791,Z2224,Z2224⟩,⟨(R u121 Z2941 121),(R Z7681 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4538 u103 103),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1390,(R Z5841 u62 62),Z1390,Z1390⟩,⟨Z2418,(R Z7036 u64 64),Z2418,Z2418⟩,⟨Z3206,(R (R Z7829 u46 46) u64 64),Z3206,Z3206⟩⟩,⟨⟨Z744,(R (R Z4964 u15 15) u62 62),Z744,Z744⟩,⟨(R (R Z1600 u87 87) u96 96),(R Z6168 u64 64),(R (R Z1600 u87 87) u96 96),(R (R Z1600 u87 87) u96 96)⟩,⟨Z2611,(R Z7286 u64 64),Z2611,Z2611⟩,Z3425⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3756,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u68 Z1015 68),Z5389,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R (R Z1946 u40 40) u46 46),Z6564,(R (R Z1946 u40 40) u46 46),(R (R Z1946 u40 40) u46 46)⟩,⟨(R u53 Z2819 53),(R Z7545 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4196 u87 87),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1305,(R Z5679 u102 102),Z1305,Z1305⟩,⟨(R u42 Z2243 42),(R Z6852 u46 46),(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u57 Z3010 57),(R Z7728 u46 46),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u78 Z634 78),(R Z4642 u62 62),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u124 Z1436 124),(R Z5950 u64 64),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R Z2453 u103 103),Z7087,(R Z2453 u103 103),(R Z2453 u103 103)⟩,Z3259⟩,⟨⟨(R u32 Z778 32),(R (R Z5008 u15 15) u103 103),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R (R u32 Z1628 32) u64 64),Z6262,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2667,(R Z7376 u64 64),Z2667,Z2667⟩,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3506,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u78 Z797 78),(R Z5025 u15 15),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u1 Z1663 1),Z6306,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2691 u60 60),(R (R Z7394 u46 46) u64 64),(R Z2691 u60 60),(R Z2691 u60 60)⟩⟩,⟨⟨(R u68 Z173 68),Z3762,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u53 Z1041 53),(R Z5406 u62 62),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1990,(R Z6588 u46 46),Z1990,Z1990⟩,⟨(R u117 Z2834 117),Z7569,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z436,(R Z4220 u87 87),Z436,Z436⟩,⟨Z1316,(R Z5692 u102 102),Z1316,Z1316⟩,⟨(R u124 Z2274 124),Z6864,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u57 Z3015 57),Z7736,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z640,Z4660,Z640,Z640⟩,⟨Z1453,Z5970,Z1453,Z1453⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z7114 u46 46),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3292⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3585,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z888,(R Z5199 u87 87),Z888,Z888⟩,⟨(R (R Z1763 u102 102) u106 106),Z6374,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u53 Z2722 53),Z7434,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z225,Z3806,Z225,Z225⟩,⟨(R u86 Z1117 86),(R Z5492 u62 62),(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨(R u57 Z2095 57),(R Z6650 u64 64),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u104 Z2897 104),(R Z7627 u46 46),(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨Z525,Z4294,Z525,Z525⟩,⟨Z1339,(R Z5737 u103 103),Z1339,Z1339⟩,⟨Z2326,Z6938,Z2326,Z2326⟩,⟨(R u124 Z3088 124),(R Z7767 u64 64),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u78 Z690 78),(R Z4704 u62 62),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1499,Z6034,Z1499,Z1499⟩,⟨(R u104 Z2495 104),(R Z7167 u46 46),(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z3335⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3649,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z942,(R (R Z5261 u87 87) u103 103),Z942,Z942⟩,⟨(R Z1816 u103 103),(R Z6448 u64 64),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u117 Z2741 117),Z7456,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R (R Z332 u87 87) u103 103),Z3866,(R (R Z332 u87 87) u103 103),(R (R Z332 u87 87) u103 103)⟩,⟨Z1153,Z5554,Z1153,Z1153⟩,⟨Z2198,(R Z6730 u64 64),Z2198,Z2198⟩,⟨(R u121 Z2930 121),Z7650,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4416 u62 62),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1375,Z5810,Z1375,Z1375⟩,⟨(R (R Z2395 u102 102) u106 106),(R Z7000 u64 64),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u124 Z3104 124),(R Z7808 u46 46),(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨Z733,(R (R Z4930 u15 15) u87 87),Z733,Z733⟩,⟨(R u32 Z1558 32),Z6126,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2579,Z7248,Z2579,Z2579⟩,Z3384⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3721,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u4 Z987 4),Z5322,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u104 (R u68 Z1862 68) 104),Z6526,(R u104 (R u68 Z1862 68) 104),(R u104 (R u68 Z1862 68) 104)⟩,⟨(R u117 (R u86 Z2783 86) 117),(R Z7508 u46 46),(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4076 u15 15) u102 102),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u121 Z1271 121),(R Z5586 u62 62),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2232,Z6804,Z2232,Z2232⟩,⟨Z2946,(R Z7687 u64 64),Z2946,Z2946⟩⟩,⟨⟨Z595,Z4592,Z595,Z595⟩,⟨(R u32 Z1395 32),(R Z5848 u62 62),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2434,Z7070,Z2434,Z2434⟩,⟨Z3230,(R Z7847 u64 64),Z3230,Z3230⟩⟩,⟨⟨Z749,(R Z4973 u15 15),Z749,Z749⟩,⟨(R u32 Z1607 32),Z6194,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2635,Z7298,Z2635,Z2635⟩,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3540,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u1 Z814 1),(R (R Z5034 u15 15) u62 62),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1698 65),Z6318,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u124 Z2697 124),Z7411,(R u124 Z2697 124),(R u124 Z2697 124)⟩⟩,⟨⟨(R u1 Z180 1),Z3778,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R Z5417 u62 62),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R u104 Z2073 104),(R Z6600 u64 64),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R Z2881 u64 64),(R Z7577 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4236 u87 87),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1322,(R (R Z5703 u62 62) u102 102),Z1322,Z1322⟩,⟨(R u124 Z2285 124),Z6887,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u124 (R u121 Z3029 121) 124),(R Z7740 u64 64),(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩,⟨⟨Z651,Z4673,Z651,Z651⟩,⟨Z1470,Z5982,Z1470,Z1470⟩,⟨Z2483,Z7128,Z2483,Z2483⟩,Z3298⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3593,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z899,(R (R Z5220 u62 62) u87 87),Z899,Z899⟩,⟨Z1773,(R Z6398 u64 64),Z1773,Z1773⟩,⟨(R u53 Z2726 53),Z7441,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R (R Z253 u14 14) u22 22),Z3827,(R (R Z253 u14 14) u22 22),(R (R Z253 u14 14) u22 22)⟩,⟨(R u86 Z1123 86),Z5498,(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨(R u121 Z2126 121),Z6682,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u104 Z2902 104),Z7634,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨Z532,Z4346,Z532,Z532⟩,⟨Z1346,(R (R Z5745 u62 62) u103 103),Z1346,Z1346⟩,⟨Z2334,Z6961,Z2334,Z2334⟩,⟨(R u124 Z3092 124),Z7774,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u78 Z694 78),(R Z4713 u62 62),(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R u78 Z1532 78),Z6054,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2499,Z7191,Z2499,Z2499⟩,Z3351⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3675,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z966 u87 87),(R (R Z5283 u62 62) u87 87),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u4 Z1827 4),Z6462,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2745 117),(R Z7460 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z339 4),Z3881,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u32 Z1191 32),(R Z5564 u62 62),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2215,Z6756,Z2215,Z2215⟩,⟨(R u121 Z2934 121),(R Z7659 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4493 u102 102),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1379,Z5819,Z1379,Z1379⟩,⟨Z2404,Z7014,Z2404,Z2404⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7814 u46 46) u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z737,(R Z4938 u15 15),Z737,Z737⟩,⟨Z1566,Z6139,Z1566,Z1566⟩,⟨Z2584,Z7254,Z2584,Z2584⟩,Z3412⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3732,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u68 Z1002 68),(R Z5338 u62 62),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u53 Z1874 53),Z6536,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2806,Z7520,Z2806,Z2806⟩⟩,⟨⟨(R u1 Z389 1),(R Z4100 u15 15),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1279 121),(R (R Z5662 u102 102) u103 103),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2236,Z6831,Z2236,Z2236⟩,⟨(R u124 (R u121 Z2973 121) 124),(R Z7696 u64 64),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R u78 Z626 78),Z4608,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R Z1418 u60 60),Z5856,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2443,Z7074,Z2443,Z2443⟩,(R Z3235 u64 64)⟩,⟨⟨Z753,(R Z4978 u15 15),Z753,Z753⟩,⟨(R u32 Z1612 32),(R Z6218 u46 46),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2649,(R Z7342 u64 64),Z2649,Z2649⟩,Z3470⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3564,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z851 65),(R Z5038 u15 15),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1712,Z6342,Z1712,Z1712⟩,⟨(R u124 Z2701 124),Z7423,(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨(R u65 Z206 65),Z3786,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u86 Z1104 86),(R Z5445 u102 102),(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨(R u104 (R (R Z2079 u102 102) u103 103) 104),Z6618,(R u104 (R (R Z2079 u102 102) u103 103) 104),(R u104 (R (R Z2079 u102 102) u103 103) 104)⟩,⟨(R (R Z2885 u40 40) u64 64),Z7588,(R (R Z2885 u40 40) u64 64),(R (R Z2885 u40 40) u64 64)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4250 u87 87),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1329,(R Z5718 u103 103),Z1329,Z1329⟩,⟨(R Z2316 u46 46),Z6902,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u121 Z3039 121),(R Z7750 u46 46),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u78 Z682 78),(R Z4686 u62 62),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1476,Z5998,Z1476,Z1476⟩,⟨Z2487,(R Z7136 u64 64),Z2487,Z2487⟩,(R u124 Z3307 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3613,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z914,(R Z5226 u87 87),Z914,Z914⟩,⟨Z1788,Z6410,Z1788,Z1788⟩,⟨(R u53 Z2731 53),Z7446,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z281,Z3833,Z281,Z281⟩,⟨(R u86 Z1127 86),(R Z5508 u62 62),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨(R u42 Z2151 42),(R Z6694 u46 46),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨Z2907,Z7641,Z2907,Z2907⟩⟩,⟨⟨Z541,(R Z4362 u62 62),Z541,Z541⟩,⟨Z1364,(R Z5794 u62 62),Z1364,Z1364⟩,⟨Z2344,Z6972,Z2344,Z2344⟩,⟨(R u124 Z3096 124),(R Z7787 u46 46),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u78 Z698 78),Z4720,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u86 (R u78 Z1543 78) 86),(R Z6086 u46 46),(R u86 (R u78 Z1543 78) 86),(R u86 (R u78 Z1543 78) 86)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7198 u46 46),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3357⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3683,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z970,(R (R Z5296 u62 62) u87 87),Z970,Z970⟩,⟨(R u4 Z1838 4),(R Z6489 u64 64),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2751 117),(R Z7479 u46 46),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z351 4),Z3885,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R (R Z1233 u87 87) u96 96),Z5571,(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨Z2220,Z6784,Z2220,Z2220⟩,⟨(R u121 Z2938 121),Z7670,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4524 u103 103),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1387,(R Z5830 u62 62),Z1387,Z1387⟩,⟨Z2412,(R Z7031 u46 46),Z2412,Z2412⟩,⟨Z3200,Z7824,Z3200,Z3200⟩⟩,⟨⟨Z741,(R (R Z4950 u15 15) u62 62),Z741,Z741⟩,⟨Z1592,Z6162,Z1592,Z1592⟩,⟨Z2607,(R Z7268 u46 46),Z2607,Z2607⟩,Z3418⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3738,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u68 Z1010 68),(R (R Z5371 u62 62) u103 103),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1917 117),Z6550,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2810 53),(R Z7538 u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4114 u15 15) u62 62),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1299,(R Z5675 u102 102),Z1299,Z1299⟩,⟨Z2240,Z6840,Z2240,Z2240⟩,⟨(R u121 Z2979 121),(R Z7708 u46 46),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u78 Z631 78),Z4620,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u124 Z1429 124),(R Z5864 u62 62),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨Z2450,(R Z7081 u64 64),Z2450,Z2450⟩,Z3256⟩,⟨⟨Z757,(R (R Z5003 u15 15) u103 103),Z757,Z757⟩,⟨(R u32 Z1620 32),(R Z6232 u64 64),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2663,(R Z7366 u46 46),Z2663,Z2663⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3575,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z873,(R (R Z5045 u15 15) u62 62),Z873,Z873⟩,⟨(R u42 Z1729 42),Z6358,(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R u124 Z2709 124),(R Z7430 u46 46),(R u124 Z2709 124),(R u124 Z2709 124)⟩⟩,⟨⟨(R u65 Z213 65),Z3794,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u86 Z1113 86),(R Z5479 u62 62),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨Z2083,Z6634,Z2083,Z2083⟩,⟨(R u104 Z2893 104),Z7602,(R u104 Z2893 104),(R u104 Z2893 104)⟩⟩,⟨⟨(R Z515 u15 15),Z4284,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1335,(R (R Z5730 u62 62) u103 103),Z1335,Z1335⟩,⟨Z2321,Z6933,Z2321,Z2321⟩,⟨(R u124 Z3084 124),Z7760,(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R u78 Z686 78),Z4692,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1495,(R Z6014 u46 46),Z1495,Z1495⟩,⟨(R u104 Z2491 104),(R Z7144 u64 64),(R u104 Z2491 104),(R u104 Z2491 104)⟩,Z3323⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3619,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z930,(R Z5234 u87 87),Z930,Z930⟩,⟨Z1799,Z6422,Z1799,Z1799⟩,⟨(R u117 Z2737 117),Z7451,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R Z307 u15 15),Z3840,(R Z307 u15 15),(R Z307 u15 15)⟩,⟨Z1135,(R Z5531 u102 102),Z1135,Z1135⟩,⟨Z2189,(R Z6712 u64 64),Z2189,Z2189⟩,⟨(R u57 Z2922 57),Z7645,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4392,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1370,Z5801,Z1370,Z1370⟩,⟨Z2377,(R Z6988 u46 46),Z2377,Z2377⟩,⟨(R u124 Z3100 124),(R Z7795 u64 64),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R u78 Z702 78),(R Z4732 u62 62),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1553,(R Z6100 u64 64),Z1553,Z1553⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7228,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3375⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3710,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u4 Z980 4),(R Z5302 u87 87),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1854 68),Z6494,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2756 53),(R Z7487 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u104 (R u68 Z367 68) 104),(R Z3967 u62 62),(R u104 (R u68 Z367 68) 104),(R u104 (R u68 Z367 68) 104)⟩,⟨(R u57 Z1248 57),(R Z5579 u62 62),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2225,(R Z6792 u64 64),Z2225,Z2225⟩,⟨(R u121 Z2942 121),(R Z7682 u46 46),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4540 u103 103),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1391,Z5842,Z1391,Z1391⟩,⟨Z2428,Z7038,Z2428,Z2428⟩,⟨Z3207,(R Z7831 u64 64),Z3207,Z3207⟩⟩,⟨⟨Z745,(R Z4965 u15 15),Z745,Z745⟩,⟨(R (R Z1601 u87 87) u96 96),Z6174,(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨Z2613,(R Z7287 u46 46),Z2613,Z2613⟩,Z3427⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3758,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u68 Z1016 68),(R Z5395 u62 62),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z1947 u40 40),(R Z6566 u64 64),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u53 Z2820 53),Z7559,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4198 u87 87),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1310,(R Z5680 u102 102),Z1310,Z1310⟩,⟨Z2247,(R Z6855 u64 64),Z2247,Z2247⟩,⟨(R u57 Z3011 57),(R (R Z7729 u46 46) u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u78 Z635 78),(R Z4644 u62 62),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R Z1441 u96 96),Z5954,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2454,Z7088,Z2454,Z2454⟩,Z3260⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R (R (R Z5010 u15 15) u62 62) u103 103),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R (R u32 Z1629 32) u64 64),Z6294,(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨Z2669,Z7378,Z2669,Z2669⟩,Z3498⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33211 ok33211)
