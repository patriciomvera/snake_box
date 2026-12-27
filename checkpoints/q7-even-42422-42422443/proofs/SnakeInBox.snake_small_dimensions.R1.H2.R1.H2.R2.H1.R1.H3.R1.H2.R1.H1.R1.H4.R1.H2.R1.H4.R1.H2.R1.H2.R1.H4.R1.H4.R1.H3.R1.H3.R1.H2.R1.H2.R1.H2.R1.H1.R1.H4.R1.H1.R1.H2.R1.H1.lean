import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s40257 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3342663) (lf 14899429402) (lf 155655)) (node (lf 7046897705) (lf 1135030260326170720) (lf 7046897705) (lf 7046897705)) (node (lf 44535388921869) (lf 8486484170782192386124) (lf 44535388921869) (lf 44535388921869)) (node (lf 892971) (lf 1044959921408114758) (lf 892971) (lf 892971))) (node (node (lf 11476787339) (lf 3482023) (lf 14899511332) (lf 11476787339)) (node (lf 1450033) (lf 8264961094718503436332) (lf 1450033) (lf 1450033)) (node (lf 6107619411) (lf 8486511197877514797142) (lf 6107619411) (lf 6107619411)) (node (lf 13577312604388730732592) (lf 7674512145478718750734) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1237015) (lf 918833288956182580) (lf 14497054808) (lf 1237015)) (node (lf 105015777091735) (lf 8264961099116549947444) (lf 105015777091735) (lf 105015777091735)) (node (lf 1008925627905540248) (lf 9298240003512342544486) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 17114783975) (lf 5903633724897170210836) (lf 17114783975) (lf 17114783975))) (node (node (lf 1288047087359016974) (lf 112159246712908) (lf 1288047087359016974) (lf 1288047087359016974)) (node (lf 5167980613) (lf 8855355989767643299894) (lf 5167980613) (lf 5167980613)) (node (lf 1892579) (lf 1022408385615937568) (lf 1892579) (lf 1892579)) (node (lf 3211535) (lf 6789194535126662774806) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1597587) (lf 3424597) (lf 101165807632416) (lf 1597587)) (node (lf 11611234467) (lf 1144039658604183652) (lf 11611234467) (lf 11611234467)) (node (lf 130305886822541) (lf 8855473095452583051340) (lf 130305886822541) (lf 130305886822541)) (node (lf 1958059) (lf 1859676) (lf 1958059) (lf 1958059))) (node (node (lf 1171471) (lf 3539321) (lf 14899527718) (lf 1171471)) (node (lf 3691421747) (lf 9371864818334892130348) (lf 3691421747) (lf 3691421747)) (node (lf 5973254165) (lf 9372081014206750490710) (lf 5973254165) (lf 5973254165)) (node (lf 958547) (lf 7305604285601620901902) (lf 958547) (lf 958547))) (node (node (lf 1677910037) (lf 1135006071070359604) (lf 14497071192) (lf 1677910037)) (node (lf 1515577) (lf 9371864822732938641460) (lf 1515577) (lf 1515577)) (node (lf 1126021967331803290) (lf 124803965747212) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 2089211) (lf 7231862348601457147924) (lf 2089211) (lf 2089211))) (node (node (lf 3422871587) (lf 131950455947342) (lf 3422871587) (lf 3422871587)) (node (lf 47834057990211) (lf 8855401025763917086774) (lf 47834057990211) (lf 47834057990211)) (node (lf 9003074085041039229124) (lf 1022435873675477028) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3359011) (lf 12751912982) (lf 3359011) (lf 3359011)))) (node (node (node (lf 1171591) (lf 3539291) (lf 108862389141536) (lf 1171591)) (node (lf 97318390243469) (lf 1135039056419192944) (lf 97318390243469) (lf 97318390243469)) (node (lf 53331750412365) (lf 1026940568519524430) (lf 53331750412365) (lf 53331750412365)) (node (lf 8389500973) (lf 81373255860236) (lf 8389500973) (lf 8389500973))) (node (node (lf 5436219409) (lf 3539327) (lf 103366441795640) (lf 5436219409)) (node (lf 11363716797751741530132) (lf 8265123224305089069100) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 122610110882003) (lf 1080983765390327898) (lf 122610110882003) (lf 122610110882003)) (node (lf 2056419) (lf 90169483231246) (lf 2056419) (lf 2056419))) (node (node (lf 14563877013) (lf 1035927978913873974) (lf 972886377337913414) (lf 14563877013)) (node (lf 101717040758936) (lf 8265123228703135580212) (lf 101717040758936) (lf 101717040758936)) (node (lf 140202833862871) (lf 1022407285298987028) (lf 140202833862871) (lf 140202833862871)) (node (lf 210015244697710) (lf 7969876226739257507860) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 125906229502117) (lf 1080981567373705302) (lf 125906229502117) (lf 125906229502117)) (node (lf 5973286983) (lf 8855464076158700388406) (lf 5973286983) (lf 5973286983)) (node (lf 9076870068535266394278) (lf 16845766704) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3309873) (lf 10067083286) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1646737) (lf 3359079) (lf 7231952429390097743908) (lf 1646737)) (node (lf 12819243175) (lf 6715425585324827770924) (lf 12819243175) (lf 12819243175)) (node (lf 132505178579145) (lf 1080990361923141710) (lf 132505178579145) (lf 132505178579145)) (node (lf 8523735143) (lf 12751831052) (lf 8523735143) (lf 8523735143))) (node (node (lf 10134659219) (lf 1026915282100977708) (lf 118759604551736) (lf 10134659219)) (node (lf 6936804533563976614036) (lf 9298185928430976794668) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9076798002144061472918) (lf 9298240000213807661152) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 958517) (lf 999906878945787918) (lf 958517) (lf 958517))) (node (node (lf 12684894363) (lf 963882476215304199) (lf 14899937368) (lf 12684894363)) (node (lf 21475295280) (lf 9371972909123995729972) (lf 21475295280) (lf 21475295280)) (node (lf 1585320401054597152) (lf 972859989528608790) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3416479) (lf 7305604289999667413014) (lf 3416479) (lf 3416479))) (node (node (lf 127005875314855) (lf 119855693889626) (lf 127005875314855) (lf 127005875314855)) (node (lf 15638143177) (lf 1008918473160114252) (lf 15638143177) (lf 15638143177)) (node (lf 66528037642281) (lf 1859772) (lf 66528037642281) (lf 66528037642281)) (node (lf 3506491) (lf 101165404979226) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490125) (lf 8560027928508030550048) (lf 77978150488493595035746308)) (node (lf 15637749927) (lf 1144037459580928096) (lf 15637749927) (lf 15637749927)) (node (lf 51132727140365) (lf 9371927886321861476428) (lf 51132727140365) (lf 51132727140365)) (node (lf 811083) (lf 124808529150032) (lf 811083) (lf 811083))) (node (node (lf 7453250302387237781643) (lf 3391859) (lf 828753597075750950) (lf 7453250302387237781643)) (node (lf 7583703081) (lf 819749698234925100) (lf 7583703081) (lf 7583703081)) (node (lf 14430134467) (lf 9371954913417183887446) (lf 14430134467) (lf 14430134467)) (node (lf 132507057856721) (lf 5903633721598635327502) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 5838659603) (lf 963869285364187188) (lf 15570796648) (lf 5838659603)) (node (lf 105015642841255) (lf 819754096281436212) (lf 105015642841255) (lf 105015642841255)) (node (lf 123159866572952) (lf 9372081023002843512934) (lf 123159866572952) (lf 123159866572952)) (node (lf 16577781943) (lf 7969669061156398088212) (lf 16577781943) (lf 16577781943))) (node (node (lf 1318945) (lf 1135019265344110668) (lf 1318945) (lf 1318945)) (node (lf 112713432342723) (lf 963870381587415094) (lf 112713432342723) (lf 112713432342723)) (node (lf 59930430971941) (lf 1022424878290599968) (lf 59930430971941) (lf 59930430971941)) (node (lf 3227925) (lf 846777895082197014) (lf 3227925) (lf 3227925)))) (node (node (node (lf 172037) (lf 3408215) (lf 12617777184) (lf 172037)) (node (lf 1417261) (lf 1080990363466727526) (lf 1417261) (lf 1417261)) (node (lf 1062963875027697804) (lf 1080976068808933452) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2056363) (lf 15571116136) (lf 2056363) (lf 2056363))) (node (node (lf 9731956875) (lf 3391869) (lf 12617908272) (lf 9731956875)) (node (lf 417811) (lf 1026915279751987244) (lf 417811) (lf 417811)) (node (lf 12544308438262711205956) (lf 1008926171352268890) (lf 12544308438262711205956) (lf 12544308438262711205956)) (node (lf 974899) (lf 84671925010446) (lf 974899) (lf 974899))) (node (node (lf 2214797333) (lf 1144013269854748679) (lf 8560181070686570725444) (lf 2214797333)) (node (lf 3825639465) (lf 1026919677798498356) (lf 3825639465) (lf 3825639465)) (node (lf 53332555817037) (lf 1022405085873045518) (lf 53332555817037) (lf 53332555817037)) (node (lf 208915598835820) (lf 846777894947979284) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 1351717) (lf 138547525812302) (lf 1351717) (lf 1351717)) (node (lf 98530627489893313900199942) (lf 8412697182392592056374) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9003074083391570215076) (lf 1022413883576811558) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3309861) (lf 999906879482658838) (lf 3309861) (lf 3309861)))) (node (node (node (lf 79791760605869320014184452) (lf 3375457) (lf 972865486616985632) (lf 79791760605869320014184452)) (node (lf 130304007577741) (lf 1144046255204073479) (lf 130304007577741) (lf 130304007577741)) (node (lf 62127843434569) (lf 1135026961187029070) (lf 62127843434569) (lf 62127843434569)) (node (lf 16175177933) (lf 6493974566855176880140) (lf 16175177933) (lf 16175177933))) (node (node (lf 14026940559) (lf 810742494416699399) (lf 104465953423416) (lf 14026940559)) (node (lf 101716973740181) (lf 981879284820557868) (lf 101716973740181) (lf 101716973740181)) (node (lf 122610110881943) (lf 1144034160576233562) (lf 122610110881943) (lf 122610110881943)) (node (lf 1728691) (lf 96766553096206) (lf 1728691) (lf 1728691))) (node (node (lf 7969822190145161576596) (lf 1080963975187660854) (lf 13288308806) (lf 7969822190145161576596)) (node (lf 21072592922) (lf 981883682867068980) (lf 21072592922) (lf 21072592922)) (node (lf 139653010940122) (lf 1022425976996937748) (lf 139653010940122) (lf 139653010940122)) (node (lf 140204310257855) (lf 936830092528189460) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 8412526040113556504708) (lf 1135024762768031830) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5973352521) (lf 8855473083357955145782) (lf 5973352521) (lf 5973352521)) (node (lf 62129454243941) (lf 972878681226281016) (lf 62129454243941) (lf 62129454243941)) (node (lf 3473717) (lf 6493974574551758274586) (lf 3473717) (lf 3473717)))) (node (node (node (lf 7379454317793767374980) (lf 3506535) (lf 12617809956) (lf 7379454317793767374980)) (node (lf 16040583345) (lf 8043591158634331406380) (lf 16040583345) (lf 16040583345)) (node (lf 132506252353737) (lf 131949449314382) (lf 132506252353737) (lf 132506252353737)) (node (lf 17114734831) (lf 108861046964236) (lf 17114734831) (lf 17114734831))) (node (node (lf 10403111059) (lf 1080958477629521964) (lf 127555697705016) (lf 10403111059)) (node (lf 9002857884217955877012) (lf 9298194935630231552044) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8120901719) (lf 9372081019704308629600) (lf 8120901719) (lf 8120901719)) (node (lf 138554908639412) (lf 999913476015652878) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 10805747853) (lf 981896878013235276) (lf 15571075176) (lf 10805747853)) (node (lf 1597507) (lf 9371981916323250487348) (lf 1597507) (lf 1597507)) (node (lf 123710025113761) (lf 1044959918186889238) (lf 123710025113761) (lf 123710025113761)) (node (lf 3178761) (lf 84672461881366) (lf 3178761) (lf 3178761))) (node (node (lf 15503646887) (lf 1135026961791287386) (lf 15503646887) (lf 15503646887)) (node (lf 5302214723) (lf 1135019264605536332) (lf 5302214723) (lf 5302214723)) (node (lf 132506789404841) (lf 124809066823768) (lf 132506789404841) (lf 132506789404841)) (node (lf 3408193) (lf 122058542628890) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1138823) (lf 3457359) (lf 91270202834976) (lf 1138823)) (node (lf 12416589993) (lf 1080989263820882020) (lf 12416589993) (lf 12416589993)) (node (lf 100344827939109294114947084) (lf 1008918474770874444) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1958125) (lf 124809066020952) (lf 1958125) (lf 1958125))) (node (node (lf 81000834017446539126980612) (lf 3539315) (lf 12752044070) (lf 81000834017446539126980612)) (node (lf 11879686289) (lf 7896125292435443646508) (lf 11879686289) (lf 11879686289)) (node (lf 981902380672499858) (lf 1035945570093285462) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1085498367919587536) (lf 7305586271203111387150) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 118209782161559) (lf 1026919680013271092) (lf 972886383914582086) (lf 118209782161559)) (node (lf 135802505322647) (lf 7896125296833490157620) (lf 135802505322647) (lf 135802505322647)) (node (lf 1558296054712582170) (lf 1144052852273938552) (lf 1558296054712582170) (lf 1558296054712582170)) (node (lf 66527500640313) (lf 84672327663636) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 6509830161) (lf 1144026464598868044) (lf 6509830161) (lf 6509830161)) (node (lf 918844288368394372) (lf 1080963973643878454) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 107598678058756990325784612) (lf 124805307924512) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3162391) (lf 101165136543766) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1220741) (lf 3539287) (lf 122058542678048) (lf 1220741)) (node (lf 11068532859376786292772) (lf 1135033558256893959) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 44535523139599) (lf 1144026463994839116) (lf 44535523139599) (lf 44535523139599)) (node (lf 7584194661) (lf 7674485122781442850828) (lf 7584194661) (lf 7584194661))) (node (node (lf 2214731791) (lf 3506557) (lf 114361021104176) (lf 2214731791)) (node (lf 12282388643) (lf 1144008871808450604) (lf 12282388643) (lf 12282388643)) (node (lf 12544308438262711091220) (lf 8855464095949909688410) (lf 12544308438262711091220) (lf 12544308438262711091220)) (node (lf 2023669) (lf 855771899660337166) (lf 2023669) (lf 2023669))) (node (node (lf 5972959257) (lf 100064484245558) (lf 114362363281476) (lf 5972959257)) (node (lf 8120639513) (lf 1135006070466002996) (lf 8120639513) (lf 8120639513)) (node (lf 68725718605901) (lf 1022435872199081998) (lf 68725718605901) (lf 68725718605901)) (node (lf 1711436585663037532) (lf 101165002326036) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 88255274378863047984037892) (lf 1008923973201428566) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 963880284776317062) (lf 9298140897932261146678) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 108203214782563847118798918) (lf 1044959919260631078) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3309863) (lf 108861718052886) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1384583) (lf 3490145) (lf 122056528855072) (lf 1384583)) (node (lf 8707709976289488486564) (lf 139646433427461) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 62127843418185) (lf 123153356161102) (lf 62127843418185) (lf 62127843418185)) (node (lf 15906676909) (lf 738667310877016076) (lf 15906676909) (lf 15906676909))) (node (node (lf 11879587985) (lf 918828890909671468) (lf 107764488110136) (lf 11879587985)) (node (lf 134702859493557) (lf 8486511174787770613804) (lf 134702859493557) (lf 134702859493557)) (node (lf 118211661586583) (lf 1026943868396666976) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121131109) (lf 104466222268430) (lf 8121131109) (lf 8121131109))) (node (node (lf 745499) (lf 1135007169977434119) (lf 999917878491414608) (lf 745499)) (node (lf 12685058221) (lf 8486511179185817124916) (lf 12685058221) (lf 12685058221)) (node (lf 53332555800657) (lf 1044959918052671508) (lf 53332555800657) (lf 53332555800657)) (node (lf 1148555360443547838) (lf 9932865556) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 56628540137507) (lf 1144031962157006934) (lf 56628540137507) (lf 56628540137507)) (node (lf 14027399367) (lf 1080963974181027894) (lf 14027399367) (lf 14027399367)) (node (lf 62129454243881) (lf 12348842040) (lf 62129454243881) (lf 62129454243881)) (node (lf 3473719) (lf 7674566195271317061658) (lf 3473719) (lf 3473719)))) (node (node (node (lf 5033271307) (lf 3359083) (lf 882795693092667428) (lf 5033271307)) (node (lf 12819161231) (lf 8855247897879028072492) (lf 12819161231) (lf 12819161231)) (node (lf 1080978823225868432) (lf 139646433427534) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 2089199) (lf 122055186677772) (lf 2089199) (lf 2089199))) (node (node (lf 14161240211) (lf 1135001673023848492) (lf 1556668) (lf 14161240211)) (node (lf 31339772698647) (lf 9372026947921477763116) (lf 31339772698647) (lf 31339772698647)) (node (lf 8120967257) (lf 9371981942711529554020) (lf 8120967257) (lf 8120967257)) (node (lf 8121147479) (lf 999917874062229518) (lf 8121147479) (lf 8121147479))) (node (node (lf 87971266199692) (lf 1026932874287022156) (lf 87971266199692) (lf 87971266199692)) (node (lf 14161584323) (lf 1135006070466347060) (lf 14161584323) (lf 14161584323)) (node (lf 123709958062240) (lf 1022413882771505178) (lf 123709958062240) (lf 123709958062240)) (node (lf 3293449) (lf 7305631311597431685142) (lf 3293449) (lf 3293449))) (node (node (lf 3288670247) (lf 1144034161046044762) (lf 3288670247) (lf 3288670247)) (node (lf 13758980291) (lf 8412679180088710447180) (lf 13758980291) (lf 13758980291)) (node (lf 1080992019110461608) (lf 1859774) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3522881) (lf 107762474844186) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1204363) (lf 3244369) (lf 846777895753285664) (lf 1204363)) (node (lf 368683) (lf 125353386246244) (lf 368683) (lf 368683)) (node (lf 112713566560397) (lf 8855464088253328293964) (lf 112713566560397) (lf 112713566560397)) (node (lf 1941675) (lf 15235481688) (lf 1941675) (lf 1941675))) (node (node (lf 11611021453) (lf 3424633) (lf 114360350015526) (lf 11611021453)) (node (lf 132503030833321) (lf 8486421102795223040044) (lf 132503030833321) (lf 132503030833321)) (node (lf 5570600981) (lf 9298239994716249522262) (lf 5570600981) (lf 5570600981)) (node (lf 1085498367650955440) (lf 82472901722126) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 7896026202252887867526) (lf 1080962875676033076) (lf 122059750883408) (lf 7896026202252887867526)) (node (lf 9076653869361651925142) (lf 8486421107193269551156) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122610245066907) (lf 1022413881831981068) (lf 122610245066907) (lf 122610245066907)) (node (lf 113643491687329514818043960) (lf 999887088138846228) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 123156108083344) (lf 123154362794062) (lf 123156108083344) (lf 123156108083344)) (node (lf 1026932878649892996) (lf 8043744286519220420662) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 134705812644037) (lf 16845635616) (lf 134705812644037) (lf 134705812644037)) (node (lf 3359007) (lf 12617695254) (lf 3359007) (lf 3359007)))) (node (node (node (lf 122887) (lf 3391835) (lf 999906880153747488) (lf 122887)) (node (lf 103915728511147) (lf 1144040757645852679) (lf 103915728511147) (lf 103915728511147)) (node (lf 100949364581849158054887438) (lf 117655797940302) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 8389501029) (lf 6051198665889813790732) (lf 8389501029) (lf 8389501029))) (node (node (lf 3288473613) (lf 3408255) (lf 127555160834096) (lf 3288473613)) (node (lf 31339638579221) (lf 8855401020266358947884) (lf 31339638579221) (lf 31339638579221)) (node (lf 12618104419557713788998) (lf 8855473103149164445786) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2007219) (lf 720654011879129102) (lf 2007219) (lf 2007219))) (node (node (lf 12416393367) (lf 981884783385329718) (lf 13154091076) (lf 12416393367)) (node (lf 833265998702641304) (lf 8855401024664405458996) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 8389369933) (lf 16845488142) (lf 8389369933) (lf 8389369933)) (node (lf 139105000063164) (lf 972881983049498644) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 99517413499043) (lf 1026938371845161046) (lf 99517413499043) (lf 99517413499043)) (node (lf 1035945575395639430) (lf 1008906380142968886) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 128108608413863) (lf 1022435874480783408) (lf 128108608413863) (lf 128108608413863)) (node (lf 3457325) (lf 114359276273686) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1384581) (lf 3424613) (lf 127554087092256) (lf 1384581)) (node (lf 8707709976289488437388) (lf 1144052852273938437) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 101553901283135817486237712) (lf 1080989262411497550) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1957999) (lf 101164465455116) (lf 1957999) (lf 1957999))) (node (node (lf 1543675923) (lf 981879282806915079) (lf 999913478834225208) (lf 1543675923)) (node (lf 103915996881045) (lf 9371954890327439704108) (lf 103915996881045) (lf 103915996881045)) (node (lf 9076798002144061571270) (lf 1035951067651424352) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1024117) (lf 122058542530574) (lf 1024117) (lf 1024117))) (node (node (lf 14698111115) (lf 1144014369366392839) (lf 14899871824) (lf 14698111115)) (node (lf 138551150149804) (lf 9371954894725486215220) (lf 138551150149804) (lf 138551150149804)) (node (lf 1585320401323098192) (lf 1022408384944848918) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3195139) (lf 6789095455934860443670) (lf 3195139) (lf 3195139))) (node (node (lf 10847144912192706764806) (lf 1080983764853276677) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 14564270277) (lf 1144014369366933558) (lf 14564270277) (lf 14564270277)) (node (lf 62129454227529) (lf 118759873077336) (lf 62129454227529) (lf 62129454227529)) (node (lf 3359035) (lf 855780696558796826) (lf 3359035) (lf 3359035)))) (node (node (node (lf 10403029131) (lf 3375473) (lf 114360215797796) (lf 10403029131)) (node (lf 1071953479747289230) (lf 7527091331768779194412) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 1728595) (lf 981902374564741206) (lf 1728595) (lf 1728595)) (node (lf 13577312605488510992464) (lf 5534689832924518449166) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10182836929063844724740) (lf 1144008871808172039) (lf 13289095238) (lf 10182836929063844724740)) (node (lf 11437512780695877238806) (lf 7527091336166825705524) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 103972048137830297584074776) (lf 1135032458745413732) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 8523800631) (lf 1044957168870948878) (lf 8523800631) (lf 8523800631))) (node (node (lf 2214813719) (lf 1080976069815566412) (lf 2214813719) (lf 2214813719)) (node (lf 8338874188302428700867) (lf 7896125297933001785398) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 843875) (lf 1044959918455324698) (lf 843875) (lf 843875)) (node (lf 3244301) (lf 87970996813846) (lf 3244301) (lf 3244301))) (node (node (lf 3825541157) (lf 1035951068658057312) (lf 3825541157) (lf 3825541157)) (node (lf 14698504331) (lf 9298122895628379537484) (lf 14698504331) (lf 14698504331)) (node (lf 1080992018976014504) (lf 15235317828) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3342661) (lf 999917874867535898) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 548875) (lf 3375437) (lf 127553684439066) (lf 548875)) (node (lf 11342766245) (lf 1135030259721961479) (lf 11342766245) (lf 11342766245)) (node (lf 51132727140421) (lf 8855419052257054507084) (lf 51132727140421) (lf 51132727140421)) (node (lf 909411) (lf 15235334214) (lf 909411) (lf 909411))) (node (node (lf 13624270987) (lf 3506545) (lf 6789194543922755797030) (lf 13624270987)) (node (lf 3288703017) (lf 8412535047308448284716) (lf 3288703017) (lf 3288703017)) (node (lf 5839151171) (lf 8855446079352376918102) (lf 5839151171) (lf 5839151171)) (node (lf 132507192074449) (lf 666610816350584846) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 3691192343) (lf 918833289090400308) (lf 14899707996) (lf 3691192343)) (node (lf 135802505339063) (lf 8412535051706494795828) (lf 135802505339063) (lf 135802505339063)) (node (lf 123159866687640) (lf 9372026979807314968678) (lf 123159866687640) (lf 123159866687640)) (node (lf 17114783959) (lf 846759203250028564) (lf 17114783959) (lf 17114783959))) (node (node (lf 157232310468630) (lf 1135019264605519877) (lf 157232310468630) (lf 157232310468630)) (node (lf 6778593349) (lf 918834387595395126) (lf 6778593349) (lf 6778593349)) (node (lf 1859779) (lf 1022418281220735008) (lf 1859779) (lf 1859779)) (node (lf 3244303) (lf 855780696290361366) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1597603) (lf 3473749) (lf 104466222415904) (lf 1597603)) (node (lf 11611234443) (lf 1144039658134208519) (lf 11611234443) (lf 11611234443)) (node (lf 1062963875027697860) (lf 1035940072535146572) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1859787) (lf 2056284) (lf 1859787) (lf 1859787))) (node (node (lf 5301739535) (lf 3187075) (lf 8560118009296671146032) (lf 5301739535)) (node (lf 434227) (lf 963864884029276204) (lf 434227) (lf 434227)) (node (lf 6241689621) (lf 8412724223781565628506) (lf 6241689621) (lf 6241689621)) (node (lf 958515) (lf 7674539167076483022862) (lf 958515) (lf 958515))) (node (node (lf 2214797335) (lf 1135006071204577332) (lf 1556572) (lf 2214797335)) (node (lf 3825655861) (lf 963869282075787316) (lf 3825655861) (lf 3825655861)) (node (lf 1126020317460381850) (lf 124809469067276) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 2056411) (lf 738671708923527188) (lf 2056411) (lf 2056411))) (node (node (lf 87650737709102135901454371) (lf 8926462030) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 56630151012419) (lf 963870383869182006) (lf 56630151012419) (lf 56630151012419)) (node (lf 9003074085041039229092) (lf 124805576359972) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3178789) (lf 7674728322658879438870) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1237127) (lf 3195229) (lf 936836689597956128) (lf 1237127)) (node (lf 130304007577765) (lf 1135039056553410672) (lf 130304007577765) (lf 130304007577765)) (node (lf 62127843434573) (lf 1035947767908483150) (lf 62127843434573) (lf 62127843434573)) (node (lf 7315497005) (lf 7231799293808627335180) (lf 7315497005) (lf 7315497005))) (node (node (lf 9731956877) (lf 138547525812229) (lf 122058408656952) (lf 9731956877)) (node (lf 11363716796102272647188) (lf 8412697176895033917484) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 119311441748119) (lf 9298239996915272777818) (lf 119311441748119) (lf 119311441748119)) (node (lf 2056403) (lf 7305658328797149446158) (lf 2056403) (lf 2056403))) (node (node (lf 12416458905) (lf 1080963973643681797) (lf 999917877820325958) (lf 12416458905)) (node (lf 101716906541208) (lf 8412697181293080428596) (lf 101716906541208) (lf 101716906541208)) (node (lf 140202699612375) (lf 1022408384810631188) (lf 140202699612375) (lf 140202699612375)) (node (lf 25636626550) (lf 999906879348441108) (lf 25636626550) (lf 25636626550))) (node (node (lf 6641602578041397330052) (lf 117656670634070) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 7047028807) (lf 1026920778652483638) (lf 7047028807) (lf 7047028807)) (node (lf 8781695141208057757862) (lf 103366441852984) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3375413) (lf 1044957169407819798) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1384601) (lf 3408231) (lf 828752497564123172) (lf 1384601)) (node (lf 11879637135) (lf 7527082324569524437036) (lf 11879637135) (lf 11879637135)) (node (lf 132506252353741) (lf 126451891093582) (lf 132506252353741) (lf 132506252353741)) (node (lf 7449927759) (lf 7969876222341210996748) (lf 7449927759) (lf 7449927759))) (node (node (lf 10403094675) (lf 1035922481221517356) (lf 122058139467832) (lf 10403094675)) (node (lf 9002857885867424759972) (lf 9371972904725949218860) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9076798001593970114710) (lf 9372026976508780085344) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980549861) (lf 107761669537806) (lf 16980549861) (lf 16980549861))) (node (node (lf 10403094669) (lf 963882479503720524) (lf 127557845188696) (lf 10403094669)) (node (lf 21475295264) (lf 8855473082258443518004) (lf 21475295264) (lf 21475295264)) (node (lf 12986944727638820388896) (lf 1022435872735952918) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3514795) (lf 7674539171474529533974) (lf 3514795) (lf 3514795))) (node (node (lf 12282290339) (lf 119854821228551) (lf 12282290339) (lf 12282290339)) (node (lf 1663051) (lf 1026932871938031692) (lf 1663051) (lf 1663051)) (node (lf 108807456308923179341512744) (lf 2056380) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3522875) (lf 104466222366746) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1138821) (lf 3359055) (lf 90170691190816) (lf 1138821)) (node (lf 11879653541) (lf 1144037459110920199) (lf 11879653541) (lf 11879653541)) (node (lf 51132458639373) (lf 8412724216084984234060) (lf 51132458639373) (lf 51132458639373)) (node (lf 811051) (lf 1044959922079203408) (lf 811051) (lf 811051))) (node (node (lf 1155085) (lf 3424627) (lf 8560118003799113007142) (lf 1155085)) (node (lf 7583703057) (lf 9297978762848117375020) (lf 7583703057) (lf 7583703057)) (node (lf 14430134419) (lf 1026938370838528086) (lf 14430134419) (lf 14430134419)) (node (lf 132507057856689) (lf 6493929531958414721038) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 5838921751) (lf 981883683739484212) (lf 972885284402954308) (lf 5838921751)) (node (lf 105015642841239) (lf 9297978767246163886132) (lf 105015642841239) (lf 105015642841239)) (node (lf 1794139) (lf 1135039055815180400) (lf 1794139) (lf 1794139)) (node (lf 16577650871) (lf 999881590580625428) (lf 16577650871) (lf 16577650871))) (node (node (lf 270361) (lf 1144026463994478597) (lf 270361) (lf 270361)) (node (lf 125907571876035) (lf 981884780365332534) (lf 125907571876035) (lf 125907571876035)) (node (lf 57731139018789) (lf 1022425977802244128) (lf 57731139018789) (lf 57731139018789)) (node (lf 3277077) (lf 7674674279463350894614) (lf 3277077) (lf 3277077)))) (node (node (node (lf 303109) (lf 3424599) (lf 891817190561988640) (lf 303109)) (node (lf 26941055131685) (lf 126452897874022) (lf 26941055131685) (lf 26941055131685)) (node (lf 1062962225558880396) (lf 9298239989218691383372) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1663147) (lf 16846225512) (lf 1663147) (lf 1663147))) (node (node (lf 79174434898054) (lf 3416479) (lf 12752126000) (lf 79174434898054)) (node (lf 12282405043) (lf 1080958476085739564) (lf 12282405043) (lf 12282405043)) (node (lf 12544308438262711205908) (lf 9298167939321234718810) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 811059) (lf 6493974567954688507918) (lf 811059) (lf 811059))) (node (node (lf 3825410069) (lf 1144013270459334708) (lf 108864805060676) (lf 3825410069)) (node (lf 3825639449) (lf 1035926877187457076) (lf 3825639449) (lf 3825639449)) (node (lf 68725987057755) (lf 1022413881966198798) (lf 68725987057755) (lf 68725987057755)) (node (lf 208915598835804) (lf 7231952420594004721684) (lf 208915598835804) (lf 208915598835804))) (node (node (lf 55528894308389) (lf 139646433083399) (lf 55528894308389) (lf 55528894308389)) (node (lf 98531217785703672605851654) (lf 8486484158687564480566) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892455) (lf 1022424878693253158) (lf 1892455) (lf 1892455)) (node (lf 3162407) (lf 107762206408726) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1106053) (lf 3408225) (lf 999917875270189088) (lf 1106053)) (node (lf 103915460010125) (lf 1144046255808168048) (lf 103915460010125) (lf 103915460010125)) (node (lf 62128917192783) (lf 1144034160575987790) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175177901) (lf 7674566187574735667212) (lf 16175177901) (lf 16175177901))) (node (node (lf 10805715085) (lf 810742499986800684) (lf 12752191544) (lf 10805715085)) (node (lf 103915996995733) (lf 9298140892434703007788) (lf 103915996995733) (lf 103915996995733)) (node (lf 119311441649815) (lf 9372081016405773746266) (lf 119311441649815) (lf 119311441649815)) (node (lf 9224480056518695862450) (lf 846777894545326094) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1269787) (lf 100064484589622) (lf 14899789894) (lf 1269787)) (node (lf 21072527386) (lf 9298140896832749518900) (lf 21072527386) (lf 21072527386)) (node (lf 139653010940118) (lf 1022431474555158548) (lf 139653010940118) (lf 139653010940118)) (node (lf 140203773386943) (lf 114359142055956) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 8412526040113757855876) (lf 1135024762163740679) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 7047094345) (lf 1035927977907241014) (lf 7047094345) (lf 7047094345)) (node (lf 66527500755045) (lf 1022435875017654328) (lf 66527500755045) (lf 66527500755045)) (node (lf 3522869) (lf 855771900465643546) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1138699) (lf 3211625) (lf 12752027684) (lf 1138699)) (node (lf 16040468623) (lf 8264952087519248678956) (lf 16040468623) (lf 16040468623)) (node (lf 132506252353681) (lf 1135039055815114830) (lf 132506252353681) (lf 132506252353681)) (node (lf 1974511) (lf 114358605185036) (lf 1974511) (lf 1974511))) (node (node (lf 12013723795) (lf 94566926450732) (lf 118760008024152) (lf 12013723795)) (node (lf 9002857885867424645268) (lf 9371981911925203976236) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5973401625) (lf 8855473108646722584676) (lf 5973401625) (lf 5973401625)) (node (lf 2023543) (lf 8560226076996030562318) (lf 2023543) (lf 2023543))) (node (node (lf 12684894357) (lf 1008918473160097797) (lf 12684894357) (lf 12684894357)) (node (lf 4765294659) (lf 1080962874669400116) (lf 4765294659) (lf 4765294659)) (node (lf 123709622460577) (lf 15234940950) (lf 123709622460577) (lf 123709622460577)) (node (lf 3211529) (lf 6493974572352735019030) (lf 3211529) (lf 3211529))) (node (node (lf 8486322021408760414342) (lf 1135026961187028999) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 6107553867) (lf 1144026463994495052) (lf 6107553867) (lf 6107553867)) (node (lf 132506789388489) (lf 15235268700) (lf 132506789388489) (lf 132506789388489)) (node (lf 3440961) (lf 1044939577490210842) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1204359) (lf 3490127) (lf 7674638256163890004000) (lf 1204359)) (node (lf 15637815465) (lf 1080989263955099748) (lf 15637815465) (lf 15637815465)) (node (lf 100344827939107644646129676) (lf 9298167931624653324364) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1941731) (lf 124809469689944) (lf 1941731) (lf 1941731))) (node (node (lf 9887797121270329483268) (lf 3252619) (lf 999906880556400678) (lf 9887797121270329483268)) (node (lf 16174686381) (lf 8043699245025388494892) (lf 16174686381) (lf 16174686381)) (node (lf 6241853523) (lf 9298194958719975735382) (lf 6241853523) (lf 6241853523)) (node (lf 1085498367919587504) (lf 7674521152677973508110) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 118209782145171) (lf 1035926879268028468) (lf 122059079794758) (lf 118209782145171)) (node (lf 135801968320663) (lf 8043699249423435006004) (lf 135801968320663) (lf 135801968320663)) (node (lf 12765561280206010400794) (lf 1022395190134030348) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 13872496543863466164312) (lf 846764700808249364) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 794657) (lf 117656670355534) (lf 794657) (lf 794657)) (node (lf 8412634141899923931268) (lf 100063611830326) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 107598678076771388835266596) (lf 124809469231136) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3211543) (lf 104466222333974) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1351813) (lf 3227993) (lf 12751994912) (lf 1351813)) (node (lf 11068532859376786292748) (lf 1135033558995271782) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 44535523106831) (lf 9372081008709192351820) (lf 44535523106831) (lf 44535523106831)) (node (lf 8389533805) (lf 639588119074684940) (lf 8389533805) (lf 8389533805))) (node (node (lf 3288473615) (lf 3539325) (lf 118759067680816) (lf 3288473615)) (node (lf 12282388627) (lf 8043744281021662281772) (lf 12282388627) (lf 12282388627)) (node (lf 1761367) (lf 1026940569861783642) (lf 1761367) (lf 1761367)) (node (lf 2056437) (lf 7231844330904412749838) (lf 2056437) (lf 2056437))) (node (node (lf 5973155865) (lf 100064618463286) (lf 972885277826285636) (lf 5973155865)) (node (lf 94300641405253634983526424) (lf 1144013269854961716) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 6510321741) (lf 124804099964942) (lf 6510321741) (lf 6510321741)) (node (lf 139105000128748) (lf 104466222317588) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 88255274414891845003001860) (lf 1008923973335646294) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1035937878814244998) (lf 9371927874227233570870) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 108203214782563847118798886) (lf 15235072038) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3375405) (lf 936831192039817238) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1646727) (lf 3514795) (lf 10738171936) (lf 1646727)) (node (lf 8707655931444491223180) (lf 139646903238776) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 62128917192781) (lf 1135030259721961550) (lf 62128917192781) (lf 62128917192781)) (node (lf 16980484301) (lf 90169349013516) (lf 16980484301) (lf 16980484301))) (node (node (lf 14027071633) (lf 94567060324396) (lf 7674737348549831868472) (lf 14027071633)) (node (lf 101716973625493) (lf 8855446056262632734764) (lf 101716973625493) (lf 101716973625493)) (node (lf 122609976533143) (lf 9298185957018279116896) (lf 122609976533143) (lf 122609976533143)) (node (lf 991349) (lf 103363623223310) (lf 991349) (lf 991349))) (node (node (lf 6107127827) (lf 1135007170716205110) (lf 118761215164496) (lf 6107127827)) (node (lf 139100905971885) (lf 8855446060660679245876) (lf 139100905971885) (lf 139100905971885)) (node (lf 53332555800609) (lf 15234924564) (lf 53332555800609) (lf 53332555800609)) (node (lf 1148555359906676926) (lf 14899380244) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 10846928731713944436742) (lf 1008926172224684122) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 14564270279) (lf 9298239977124063477814) (lf 14564270279) (lf 14564270279)) (node (lf 66527500755017) (lf 15235219512) (lf 66527500755017) (lf 66527500755017)) (node (lf 3522871) (lf 720660608948895770) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1812062219) (lf 3391851) (lf 999906880422182948) (lf 1812062219)) (node (lf 16040583311) (lf 810742498980167724) (lf 16040583311) (lf 16040583311)) (node (lf 1080987069898653840) (lf 1144052852273938510) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 1974385) (lf 9395994636) (lf 1974385) (lf 1974385))) (node (node (lf 7748434236364146507923) (lf 1135001672419213319) (lf 107764756742212) (lf 7748434236364146507923)) (node (lf 11437233557518980268054) (lf 1135001672419835948) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 6510288921) (lf 1080989262948466788) (lf 6510288921) (lf 6510288921)) (node (lf 8121147447) (lf 118756785979406) (lf 8121147447) (lf 8121147447))) (node (node (lf 103364831690900) (lf 1035940073407561804) (lf 103364831690900) (lf 103364831690900)) (node (lf 13624729795) (lf 1144013269855305780) (lf 13624729795) (lf 13624729795)) (node (lf 123709957996704) (lf 1022431474957811738) (lf 123709957996704) (lf 123709957996704)) (node (lf 3326217) (lf 7674566193072293806102) (lf 3326217) (lf 3326217))) (node (node (lf 3825541159) (lf 1144034160575987719) (lf 3825541159) (lf 3825541159)) (node (lf 14698520779) (lf 8486466156383682871372) (lf 14698520779) (lf 14698520779)) (node (lf 8855486620552901755048) (lf 2056382) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3547567) (lf 108861986488346) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335435) (lf 3260753) (lf 7305739403486046912544) (lf 1335435)) (node (lf 352291) (lf 1135032459349426276) (lf 352291) (lf 352291)) (node (lf 130306155323589) (lf 1026932873280389196) (lf 130306155323589) (lf 130306155323589)) (node (lf 1958115) (lf 15235530844) (lf 1958115) (lf 1958115))) (node (node (lf 13758505101) (lf 3449251) (lf 118758396592166) (lf 13758505101)) (node (lf 132503030833297) (lf 8855355984270085161004) (lf 132503030833297) (lf 132503030833297)) (node (lf 6241853509) (lf 9372026971011221946454) (lf 6241853509) (lf 6241853509)) (node (lf 1085497268139327664) (lf 6493947546356924235790) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 963870386017198214) (lf 98964972961844) (lf 13960200272) (lf 963870386017198214)) (node (lf 9076626847213796245654) (lf 8855355988668131672116) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610245001371) (lf 124807321583628) (lf 122610245001371) (lf 122610245001371)) (node (lf 13872496543862660726840) (lf 87970862596116) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 2617548835) (lf 125353386082382) (lf 2617548835) (lf 2617548835)) (node (lf 1630279) (lf 8265105215404137693238) (lf 1630279) (lf 1630279)) (node (lf 134705812644005) (lf 1022408385884373028) (lf 134705812644005) (lf 134705812644005)) (node (lf 3408159) (lf 936853186164686870) (lf 3408159) (lf 3408159)))) (node (node (node (lf 188423) (lf 3440987) (lf 107762877497376) (lf 188423)) (node (lf 97318390292621) (lf 1144040758250029158) (lf 97318390292621) (lf 97318390292621)) (node (lf 12322920481182758551566) (lf 1135024762163740750) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 7315693645) (lf 7231790286609372577804) (lf 7315693645) (lf 7315693645))) (node (node (lf 5435957261) (lf 3441023) (lf 882808893406216248) (lf 5435957261)) (node (lf 29140480991253) (lf 963864886311043116) (lf 29140480991253) (lf 29140480991253)) (node (lf 12618104419557713788950) (lf 1035947769116541018) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2023651) (lf 999887087736193038) (lf 2023651) (lf 2023651))) (node (node (lf 14563877015) (lf 1008906381015384118) (lf 14899773508) (lf 14563877015)) (node (lf 101717040857256) (lf 963869284357554228) (lf 101717040857256) (lf 101717040857256)) (node (lf 12839492374438441861196) (lf 1022399588717477908) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 1139548161054703804) (lf 104463537504276) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 125905692565667) (lf 1035945570965700694) (lf 125905692565667) (lf 125905692565667)) (node (lf 1646665) (lf 9298167919530025418806) (lf 1646665) (lf 1646665)) (node (lf 131407143297191) (lf 124806381666352) (lf 131407143297191) (lf 131407143297191)) (node (lf 3506477) (lf 999917874599100438) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1646725) (lf 3457381) (lf 7231916400593078714404) (lf 1646725)) (node (lf 11879669927) (lf 1144052852743716988) (lf 11879669927) (lf 11879669927)) (node (lf 101553901350691461298454544) (lf 125352379449422) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7584211047) (lf 104466222252044) (lf 7584211047) (lf 7584211047))) (node (node (lf 1812111379) (lf 1026915279751708677) (lf 114361557975096) (lf 1812111379)) (node (lf 134702859460773) (lf 8486529189186280128556) (lf 134702859460773) (lf 134702859460773)) (node (lf 8191327264458147414166) (lf 9298194964217533874272) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8389566517) (lf 12751847438) (lf 8389566517) (lf 8389566517))) (node (node (lf 119857170497674) (lf 1144014369970962486) (lf 127557308317776) (lf 119857170497674)) (node (lf 17114325175) (lf 8486529193584326639668) (lf 17114325175) (lf 17114325175)) (node (lf 12986944727638820388896) (lf 1022418280549646358) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3227907) (lf 846761402407534614) (lf 3227907) (lf 3227907))) (node (node (lf 11342766243) (lf 1080983764853276679) (lf 11342766243) (lf 11342766243)) (node (lf 15638012101) (lf 9372080996614564446262) (lf 15638012101) (lf 15638012101)) (node (lf 66527500738633) (lf 15235252316) (lf 66527500738633) (lf 66527500738633)) (node (lf 3391803) (lf 96767358402586) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11476770955) (lf 3408241) (lf 972867685640241188) (lf 11476770955)) (node (lf 1071961176731369614) (lf 819749695416352812) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 712787) (lf 9298140915524447191126) (lf 712787) (lf 712787)) (node (lf 13577312605488510992432) (lf 5682263785514463297550) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 12147925139) (lf 1144008872412823596) (lf 114361826508880) (lf 12147925139)) (node (lf 105015777091763) (lf 819754093462863924) (lf 105015777091763) (lf 105015777091763)) (node (lf 123709622509769) (lf 1144039658134372452) (lf 123709622509769) (lf 123709622509769)) (node (lf 7986798679) (lf 14899331086) (lf 7986798679) (lf 7986798679))) (node (node (lf 2214813711) (lf 112158239719429) (lf 2214813711) (lf 2214813711)) (node (lf 1613893) (lf 8043699250522946633782) (lf 1613893) (lf 1613893)) (node (lf 811075) (lf 15234973722) (lf 811075) (lf 811075)) (node (lf 3260685) (lf 846766899965755414) (lf 3260685) (lf 3260685))) (node (node (lf 7046766629) (lf 123154228772960) (lf 7046766629) (lf 7046766629)) (node (lf 981896882577490058) (lf 9371909871923351961676) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 909421) (lf 1022435875957178438) (lf 909421) (lf 909421)) (node (lf 3162439) (lf 118757591285786) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 286739) (lf 3440973) (lf 6125057710773940551712) (lf 286739)) (node (lf 11879653543) (lf 1135030260460388448) (lf 11879653543) (lf 11879653543)) (node (lf 59928820162629) (lf 981896877006602316) (lf 59928820162629) (lf 59928820162629)) (node (lf 909387) (lf 16845946950) (lf 909387) (lf 909387))) (node (node (lf 11476885643) (lf 3539313) (lf 8560081975002093977638) (lf 11476885643)) (node (lf 3288702993) (lf 8486322023603420708908) (lf 3288702993) (lf 3288702993)) (node (lf 5839151123) (lf 1008923972329013334) (lf 5839151123) (lf 5839151123)) (node (lf 132507192074417) (lf 999880490666328078) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 5838675991) (lf 98964972617780) (lf 1540188) (lf 5838675991)) (node (lf 101717107859607) (lf 8486322028001467220020) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311374549144) (lf 1135033558257041510) (lf 119311374549144) (lf 119311374549144)) (node (lf 17114783927) (lf 7231799298206673846292) (lf 17114783927) (lf 17114783927))) (node (node (lf 157232310468622) (lf 1135019265209892940) (lf 157232310468622) (lf 157232310468622)) (node (lf 6778626117) (lf 9298077847537477845046) (lf 6778626117) (lf 6778626117)) (node (lf 1859747) (lf 124807187529760) (lf 1859747) (lf 1859747)) (node (lf 3178773) (lf 999895884366217238) (lf 3178773) (lf 3178773)))) (node (node (node (lf 7158066364012550996100) (lf 3490133) (lf 891816091050360864) (lf 7158066364012550996100)) (node (lf 1400995) (lf 1144039658738401380) (lf 1400995) (lf 1400995)) (node (lf 936861435992506508) (lf 9298194953222417596492) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1859755) (lf 1859806) (lf 1859755) (lf 1859755))) (node (node (lf 5301723147) (lf 3219847) (lf 101166881374256) (lf 5301723147)) (node (lf 450611) (lf 981879282807193644) (lf 450611) (lf 450611)) (node (lf 7852498965) (lf 8486511200076538052698) (lf 7852498965) (lf 7852498965)) (node (lf 974947) (lf 693632414114856974) (lf 974947) (lf 974947))) (node (node (lf 3825410071) (lf 1144013269854748677) (lf 1818814) (lf 3825410071)) (node (lf 66524279136309) (lf 981883680853704756) (lf 66524279136309) (lf 66524279136309)) (node (lf 9224371956382669815962) (lf 1022398488803180558) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2072701) (lf 91269397528596) (lf 2072701) (lf 2072701))) (node (node (lf 11208532131) (lf 9060679758) (lf 11208532131) (lf 11208532131)) (node (lf 56630687883331) (lf 9298122883533751631926) (lf 56630687883331) (lf 56630687883331)) (node (lf 8707908163813707907236) (lf 1044959919126413348) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3195173) (lf 7969876227838769135638) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1368199) (lf 3342685) (lf 999913477223612448) (lf 1368199)) (node (lf 103915728511117) (lf 1144046255204073477) (lf 103915728511117) (lf 103915728511117)) (node (lf 44535523155985) (lf 1080983764853276750) (lf 44535523155985) (lf 44535523155985)) (node (lf 16175177957) (lf 675616916093714444) (lf 16175177957) (lf 16175177957))) (node (node (lf 10805715087) (lf 810742494416699397) (lf 1044938479991849016) (lf 10805715087)) (node (lf 103916265447603) (lf 8486484153190006341676) (lf 103916265447603) (lf 103916265447603)) (node (lf 122610110881991) (lf 9372026973210245202010) (lf 122610110881991) (lf 122610110881991)) (node (lf 1859795) (lf 91268994875406) (lf 1859795) (lf 1859795))) (node (node (lf 14563942553) (lf 1080963975053443126) (lf 118760544075846) (lf 14563942553)) (node (lf 3422904347) (lf 8486484157588052852788) (lf 3422904347) (lf 3422904347)) (node (lf 123160269373654) (lf 1022418280415428628) (lf 123160269373654) (lf 123160269373654)) (node (lf 25636626542) (lf 107762072190996) (lf 25636626542) (lf 25636626542))) (node (node (lf 8412490009117514285188) (lf 117656804851798) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5436416069) (lf 9298185933928534933558) (lf 5436416069) (lf 5436416069)) (node (lf 9076870067985174806694) (lf 124807187726392) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3391797) (lf 14899396630) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1646745) (lf 3424615) (lf 101166076067876) (lf 1646745)) (node (lf 16040468647) (lf 810742496161595436) (lf 16040468647) (lf 16040468647)) (node (lf 123709085556881) (lf 1135033558256894030) (lf 123709085556881) (lf 123709085556881)) (node (lf 8523735119) (lf 999906878811570188) (lf 8523735119) (lf 8523735119))) (node (node (lf 12013707411) (lf 1035922481355735084) (lf 12348784696) (lf 12013707411)) (node (lf 9002857885867424759956) (lf 8855473077860397006892) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1777753) (lf 1135030259722158176) (lf 1777753) (lf 1777753)) (node (lf 16980549813) (lf 108861181181966) (lf 16980549813) (lf 16980549813))) (node (node (lf 12684845205) (lf 981896874993221637) (lf 1818716) (lf 12684845205)) (node (lf 21475229728) (lf 1035926878395613236) (lf 21475229728) (lf 21475229728)) (node (lf 123710025179345) (lf 124804636835862) (lf 123710025179345) (lf 123710025179345)) (node (lf 3547567) (lf 693636812161368086) (lf 3547567) (lf 3547567))) (node (node (lf 15503515811) (lf 119855828107354) (lf 15503515811) (lf 15503515811)) (node (lf 5302231115) (lf 1035940071326990412) (lf 5302231115) (lf 5302231115)) (node (lf 132506789404901) (lf 124807724646468) (lf 132506789404901) (lf 132506789404901)) (node (lf 3350935) (lf 103364428529690) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204357) (lf 3408207) (lf 7969741125347505913888) (lf 1204357)) (node (lf 12416524453) (lf 1144037459715145824) (lf 12416524453) (lf 12416524453)) (node (lf 100344827939109294114947140) (lf 8486511192379956658252) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 614443) (lf 15235416144) (lf 614443) (lf 614443))) (node (node (lf 9887652990688889487364) (lf 3473779) (lf 101166210285606) (lf 9887652990688889487364)) (node (lf 11216124826914660876304) (lf 9371765739143089799212) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 14698569923) (lf 9298185951520720978006) (lf 14698569923) (lf 14698569923)) (node (lf 132507057660081) (lf 855766402102116366) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 84023517546404981246148614) (lf 1008905281503756340) (lf 107764890959940) (lf 84023517546404981246148614)) (node (lf 100617327796375) (lf 9371765743541136310324) (lf 100617327796375) (lf 100617327796375)) (node (lf 1558296054712647754) (lf 1144046255204139120) (lf 1558296054712647754) (lf 1558296054712647754)) (node (lf 66528440295481) (lf 82473304375316) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 6509830169) (lf 1144026464464650316) (lf 6509830169) (lf 6509830169)) (node (lf 125907840311491) (lf 1008906378532208694) (lf 125907840311491) (lf 125907840311491)) (node (lf 107598678076773038304280644) (lf 1022431475360464928) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3293461) (lf 999900282412793878) (lf 3293461) (lf 3293461)))) (node (node (node (lf 565253) (lf 3473751) (lf 936853186835775520) (lf 565253)) (node (lf 24741897609229) (lf 1135033558256893957) (lf 24741897609229) (lf 24741897609229)) (node (lf 1062963875027648652) (lf 9372026965513663807564) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 9224444023323630321834) (lf 5903597691702104670220) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1187857) (lf 3441021) (lf 107763951239216) (lf 1187857)) (node (lf 12148170915) (lf 94566053691436) (lf 12148170915) (lf 12148170915)) (node (lf 12544308436063285182484) (lf 9371954915616207143002) (lf 12544308436063285182484) (lf 12544308436063285182484)) (node (lf 679987) (lf 6789122473134578204686) (lf 679987) (lf 679987))) (node (node (lf 5972893717) (lf 918834388467810358) (lf 7969930296323065118788) (lf 5972893717)) (node (lf 8120639541) (lf 1080962874132250676) (lf 8120639541) (lf 8120639541)) (node (lf 6241869901) (lf 1022425976594284558) (lf 6241869901) (lf 6241869901)) (node (lf 208915598770268) (lf 7969822183543728963604) (lf 208915598770268) (lf 208915598770268))) (node (node (lf 55528894341157) (lf 139647037456462) (lf 55528894341157) (lf 55528894341157)) (node (lf 98531217821732469624815622) (lf 8855419040162426601526) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 65427989127207) (lf 1022435873809694758) (lf 65427989127207) (lf 65427989127207)) (node (lf 3211559) (lf 891795195766030358) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1187975) (lf 3440993) (lf 8560262115688654241824) (lf 1187975)) (node (lf 130304812884109) (lf 138547391594616) (lf 130304812884109) (lf 130304812884109)) (node (lf 53331750412305) (lf 1026943867054456910) (lf 53331750412305) (lf 53331750412305)) (node (lf 16980484325) (lf 87970325725196) (lf 16980484325) (lf 16980484325))) (node (node (lf 11879456909) (lf 819749699107340332) (lf 7969876246530466807864) (lf 11879456909)) (node (lf 103916265447589) (lf 9371927868729675431980) (lf 103916265447589) (lf 103916265447589)) (node (lf 135804250415255) (lf 8486529217773582450784) (lf 135804250415255) (lf 135804250415255)) (node (lf 2007157) (lf 999900281875922958) (lf 2007157) (lf 2007157))) (node (node (lf 221203) (lf 1135007169977434117) (lf 127556637229126) (lf 221203)) (node (lf 172626681348122) (lf 9371927873127721943092) (lf 172626681348122) (lf 172626681348122)) (node (lf 139652943790294) (lf 1022435872601735188) (lf 139652943790294) (lf 139652943790294)) (node (lf 1148555360443678942) (lf 118757188632596) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1368103) (lf 1135024762902249558) (lf 1368103) (lf 1368103)) (node (lf 7047159881) (lf 9298194941127789690934) (lf 7047159881) (lf 7047159881)) (node (lf 66528037642343) (lf 101161714286648) (lf 66528037642343) (lf 66528037642343)) (node (lf 3408183) (lf 7231844337501482516506) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1006739467) (lf 3260777) (lf 7674728330355460833316) (lf 1006739467)) (node (lf 12819194023) (lf 8412526040109193527340) (lf 12819194023) (lf 12819194023)) (node (lf 1080987069898653896) (lf 1144046255204073550) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 17114718439) (lf 972854491500707852) (lf 17114718439) (lf 17114718439))) (node (node (lf 14161207443) (lf 94567060668460) (lf 12752224348) (lf 14161207443)) (node (lf 1499191) (lf 1080958476622889004) (lf 1499191) (lf 1499191)) (node (lf 66526963769431) (lf 1035953266674679908) (lf 66526963769431) (lf 66526963769431)) (node (lf 8523817079) (lf 114358739402766) (lf 8523817079) (lf 8523817079))) (node (node (lf 12684894349) (lf 1008918473160097799) (lf 12684894349) (lf 12684894349)) (node (lf 13356277955) (lf 9298239976024551850036) (lf 13356277955) (lf 13356277955)) (node (lf 123709958062288) (lf 16845553686) (lf 123709958062288) (lf 123709958062288)) (node (lf 3227913) (lf 855771900197208086) (lf 3227913) (lf 3227913))) (node (node (lf 1384489) (lf 1135026961925505114) (lf 1384489) (lf 1384489)) (node (lf 5302214667) (lf 8043744298613848326220) (lf 5302214667) (lf 5302214667)) (node (lf 132506789388457) (lf 127558584090728) (lf 132506789388457) (lf 132506789388457)) (node (lf 3473729) (lf 12751945754) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1335431) (lf 3178833) (lf 999895885037305888) (lf 1335431)) (node (lf 15637881001) (lf 125353252028516) (lf 15637881001) (lf 15637881001)) (node (lf 114912724082885) (lf 9371954907919625748556) (lf 114912724082885) (lf 114912724082885)) (node (lf 2056429) (lf 1044959922616074328) (lf 2056429) (lf 2056429))) (node (node (lf 11610988683) (lf 3375481) (lf 108862791794726) (lf 11610988683)) (node (lf 16174686377) (lf 8265060173910305767468) (lf 16174686377) (lf 16174686377)) (node (lf 5973368901) (lf 9371981935014948159574) (lf 5973368901) (lf 5973368901)) (node (lf 8892402629997261095088) (lf 675618015605342222) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 819738705199775878) (lf 1035926879402246196) (lf 13289111622) (lf 819738705199775878)) (node (lf 7010591510958326464662) (lf 8265060178308352278580) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1558295504352788506) (lf 1022398488668962828) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 13872496543863466164280) (lf 7305631310497920057364) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 15100813465) (lf 117656804573262) (lf 15100813465) (lf 15100813465)) (node (lf 1026930679425286276) (lf 1135007169977630774) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 130307766132933) (lf 1044959918857977888) (lf 130307766132933) (lf 130307766132933)) (node (lf 3227927) (lf 103364160094230) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1613957) (lf 3277145) (lf 7674728328156437577760) (lf 1613957)) (node (lf 11068532857727317475340) (lf 1144040757645852677) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 61028331806735) (lf 1008923970718318670) (lf 61028331806735) (lf 61028331806735)) (node (lf 7584194637) (lf 78074720927756) (lf 7584194637) (lf 7584194637))) (node (node (lf 5435957263) (lf 3359103) (lf 11811913776) (lf 5435957263)) (node (lf 819754100241744018) (lf 8265105209906579554348) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 48934106587159) (lf 9298185953719744233562) (lf 48934106587159) (lf 48934106587159)) (node (lf 2007267) (lf 7305631307199385174030) (lf 2007267) (lf 2007267))) (node (node (lf 10268893333) (lf 963870384741597238) (lf 118760409858116) (lf 10268893333)) (node (lf 101717107974313) (lf 8043744285419708792884) (lf 101717107974313) (lf 101717107974313)) (node (lf 8389402717) (lf 1044959917650018318) (lf 8389402717) (lf 8389402717)) (node (lf 1139548161054703804) (lf 12617678868) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 99517145063587) (lf 1026938371710943318) (lf 99517145063587) (lf 99517145063587)) (node (lf 8486466154191170060422) (lf 8412724203990356328502) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 108203214782563297027211302) (lf 16845684774) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3391789) (lf 999913476552523798) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1187973) (lf 3375461) (lf 1044957170078908448) (lf 1187973)) (node (lf 8707709976289488486540) (lf 139646433427463) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 62127843418129) (lf 1144037459110920270) (lf 62127843418129) (lf 62127843418129)) (node (lf 16980484269) (lf 7674638245168773726220) (lf 16980484269) (lf 16980484269))) (node (node (lf 14027202705) (lf 963864887317676076) (lf 891813887463702584) (lf 14027202705)) (node (lf 134702591025317) (lf 1008900882584829996) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804653068439) (lf 9371972933313251541088) (lf 135804653068439) (lf 135804653068439)) (node (lf 8121131061) (lf 122058408312846) (lf 8121131061) (lf 8121131061))) (node (node (lf 6107127819) (lf 1144014369366392837) (lf 122059750080592) (lf 6107127819)) (node (lf 16980091061) (lf 1008905280631341108) (lf 16980091061) (lf 16980091061)) (node (lf 53332555735073) (lf 16845537300) (lf 53332555735073) (lf 53332555735073)) (node (lf 9408965512754617893054) (lf 127553281785876) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10847144904496058220550) (lf 1008926172358901850) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 15638012103) (lf 9372026953419035902006) (lf 15638012103) (lf 15638012103)) (node (lf 66527500754985) (lf 15235268796) (lf 66527500754985) (lf 66527500754985)) (node (lf 3277113) (lf 999887088541499418) (lf 3277113) (lf 3277113)))) (node (node (node (lf 2885804043) (lf 3457387) (lf 108862657576996) (lf 2885804043)) (node (lf 855780697633505422) (lf 9297969755648862617644) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 1080987069898621072) (lf 8412697199984778100822) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 62129856913489) (lf 14899314700) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1220629) (lf 1135001673158066220) (lf 13154877508) (lf 1220629)) (node (lf 11437512781245968695334) (lf 1144008871808794668) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 8120901705) (lf 9298240002412830916708) (lf 8120901705) (lf 8120901705)) (node (lf 8523800679) (lf 122055320895502) (lf 8523800679) (lf 8523800679))) (node (node (lf 103364831690892) (lf 1035940073541779532) (lf 103364831690892) (lf 103364831690892)) (node (lf 14161600707) (lf 9372080995515052818484) (lf 14161600707) (lf 14161600707)) (node (lf 123709555343520) (lf 1022435873004388378) (lf 123709555343520) (lf 123709555343520)) (node (lf 3178765) (lf 720658409925640214) (lf 3178765) (lf 3178765))) (node (node (lf 7046766631) (lf 1144034161180262490) (lf 7046766631) (lf 7046766631)) (node (lf 13758980235) (lf 8855401037858544992332) (lf 13758980235) (lf 13758980235)) (node (lf 1049465172316979368) (lf 1022425980218163268) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3178821) (lf 8560226083593100328986) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1597579) (lf 3342673) (lf 7674674284960909033504) (lf 1597579)) (node (lf 352267) (lf 1135032459483644004) (lf 352267) (lf 352267)) (node (lf 114912724033677) (lf 9298185946023162839116) (lf 114912724033677) (lf 114912724033677)) (node (lf 2056431) (lf 127558583386204) (lf 2056431) (lf 2056431))) (node (node (lf 13758734477) (lf 3473785) (lf 122056931508262) (lf 13758734477)) (node (lf 1080961228892078224) (lf 918828890037256236) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 7852499033) (lf 1135024762164019286) (lf 7852499033) (lf 7852499033)) (node (lf 974965) (lf 855768601125404686) (lf 974965) (lf 974965))) (node (node (lf 963870385950048390) (lf 98964099989511) (lf 118760007237720) (lf 963870385950048390)) (node (lf 9076653869361651826838) (lf 918833288083767348) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1126021967331868874) (lf 1022424876948422668) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 13872496542763149099064) (lf 6493992585651732906004) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 2885984291) (lf 126452897726542) (lf 2885984291) (lf 2885984291)) (node (lf 47834058006599) (lf 8412679167994082541622) (lf 47834058006599) (lf 47834058006599)) (node (lf 128108474179749) (lf 124807187562532) (lf 128108474179749) (lf 128108474179749)) (node (lf 3490079) (lf 122058542596118) (lf 3490079) (lf 3490079)))) (node (node (node (lf 319495) (lf 3473755) (lf 891800693324169248) (lf 319495)) (node (lf 103915460059277) (lf 131950321795184) (lf 103915460059277) (lf 103915460059277)) (node (lf 12322920480632667160590) (lf 1144031961552699470) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 7315693613) (lf 7969660049559096819724) (lf 7315693613) (lf 7315693613))) (node (node (lf 3288604689) (lf 3473791) (lf 936852088934760504) (lf 3288604689)) (node (lf 31339638464533) (lf 9298122878036193493036) (lf 31339638464533) (lf 31339638464533)) (node (lf 103367511405016791359471638) (lf 9298194960918998990938) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2023635) (lf 87970459942926) (lf 2023635) (lf 2023635))) (node (node (lf 10805780629) (lf 1008906381149601846) (lf 127556503011396) (lf 10805780629)) (node (lf 101717040857240) (lf 9298122882434240004148) (lf 101717040857240) (lf 101717040857240)) (node (lf 123710025195735) (lf 1022401787740766228) (lf 123710025195735) (lf 123710025195735)) (node (lf 2089087) (lf 12751896596) (lf 2089087) (lf 2089087))) (node (node (lf 125906229436579) (lf 1035945571099918422) (lf 125906229436579) (lf 125906229436579)) (node (lf 4899528773) (lf 9371954895824997842998) (lf 4899528773) (lf 4899528773)) (node (lf 135805189808295) (lf 1044959919931719728) (lf 135805189808295) (lf 135805189808295)) (node (lf 3522861) (lf 118757322850326) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1253521) (lf 3506533) (lf 792723700545093668) (lf 1253521)) (node (lf 12819243179) (lf 1144052852273938439) (lf 12819243179) (lf 12819243179)) (node (lf 101553901350691461164236816) (lf 1135032458745249870) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 8523751535) (lf 103363489005580) (lf 8523751535) (lf 8523751535))) (node (node (lf 3422724115) (lf 1026915281966759980) (lf 972878680756518968) (lf 3422724115)) (node (lf 134702859460757) (lf 8855464070661142249516) (lf 134702859460757) (lf 134702859460757)) (node (lf 9076798002144061571222) (lf 9371981940512506298464) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 958565) (lf 7674728318260832927758) (lf 958565) (lf 958565))) (node (node (lf 10805797013) (lf 112159246368844) (lf 122060286951512) (lf 10805797013)) (node (lf 17047216310) (lf 8855464075059188760628) (lf 17047216310) (lf 17047216310)) (node (lf 1585320401323098144) (lf 1022425977131155478) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3260675) (lf 855768601662275606) (lf 3260675) (lf 3260675))) (node (node (lf 100616656707747) (lf 1080983766396960858) (lf 100616656707747) (lf 100616656707747)) (node (lf 14564335817) (lf 963882476215320652) (lf 14564335817) (lf 14564335817)) (node (lf 66527500738601) (lf 127558584074344) (lf 66527500738601) (lf 66527500738601)) (node (lf 3440955) (lf 846777895350632474) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13624254603) (lf 3441009) (lf 122056797290532) (lf 13624254603)) (node (lf 1071961176731336846) (lf 7896026213243641315372) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 745555) (lf 9371927891819419615318) (lf 745555) (lf 745555)) (node (lf 13577312605488510795824) (lf 5903624714399380570126) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 12147957909) (lf 819754097153851444) (lf 13960183888) (lf 12147957909)) (node (lf 101717107957911) (lf 7896026217641687826484) (lf 101717107957911) (lf 101717107957911)) (node (lf 123709622509721) (lf 9372081021903331885156) (lf 123709622509721) (lf 123709622509721)) (node (lf 7986798647) (lf 127552879132686) (lf 7986798647) (lf 7986798647))) (node (node (lf 2214780943) (lf 112159112495180) (lf 2214780943) (lf 2214780943)) (node (lf 5167947843) (lf 8265060179407863906358) (lf 5167947843) (lf 5167947843)) (node (lf 811043) (lf 16845586458) (lf 811043) (lf 811043)) (node (lf 3326221) (lf 7305658333195195957270) (lf 3326221) (lf 3326221))) (node (node (lf 3825606697) (lf 123154362990688) (lf 3825606697) (lf 3825606697)) (node (lf 1679437) (lf 8265123241897275113548) (lf 1679437) (lf 1679437)) (node (lf 893027) (lf 124807858061382) (lf 893027) (lf 893027)) (node (lf 3211591) (lf 122056126201882) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 548899) (lf 3457357) (lf 846766900636844064) (lf 548899)) (node (lf 12416524455) (lf 1144037459110920197) (lf 12416524455) (lf 12416524455)) (node (lf 44535388872717) (lf 9298140910026889052236) (lf 44535388872717) (lf 44535388872717)) (node (lf 909355) (lf 1022435876628267088) (lf 909355) (lf 909355))) (node (node (lf 13624369291) (lf 3359091) (lf 96768163708966) (lf 13624369291)) (node (lf 7583703085) (lf 8855256905078282829868) (lf 7583703085) (lf 7583703085)) (node (lf 14698602707) (lf 9298167937122211463254) (lf 14698602707) (lf 14698602707)) (node (lf 132507191877809) (lf 81373390077966) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 3691175955) (lf 98965106835508) (lf 1818812) (lf 3691175955)) (node (lf 135802102669463) (lf 8855256909476329340980) (lf 135802102669463) (lf 135802102669463)) (node (lf 1008925627905540248) (lf 1144040757646000230) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 16577781975) (lf 7674521155976508391444) (lf 16577781975) (lf 16577781975))) (node (node (lf 157232310435854) (lf 1135019264605519879) (lf 157232310435854) (lf 157232310435854)) (node (lf 97926681079912863791333380) (lf 9371864823832450269238) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876069) (lf 124807321747488) (lf 1876069) (lf 1876069)) (node (lf 3195157) (lf 96767089967126) (lf 3195157) (lf 3195157)))) (node (node (node (lf 106501) (lf 3359063) (lf 936852087324147744) (lf 106501)) (node (lf 1400971) (lf 1080990363332509798) (lf 1400971) (lf 1400971)) (node (lf 8707800064226900869260) (lf 9371981929517390020684) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2056395) (lf 2056414) (lf 2056395) (lf 2056395))) (node (node (lf 9961593089371192508422) (lf 3375485) (lf 104466222546992) (lf 9961593089371192508422)) (node (lf 417827) (lf 1008900880974069804) (lf 417827) (lf 417827)) (node (lf 7852302357) (lf 8855446081551400173658) (lf 7852302357) (lf 7852302357)) (node (lf 974931) (lf 999883789201260558) (lf 974931) (lf 974931))) (node (node (lf 5972893719) (lf 1144013270325116980) (lf 15570813032) (lf 5972893719)) (node (lf 8120639543) (lf 1008905279020580916) (lf 8120639543) (lf 8120639543)) (node (lf 6510321755) (lf 1022399588314824718) (lf 6510321755) (lf 6510321755)) (node (lf 1711436585663037532) (lf 96766955749396) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 8338730055520019054755) (lf 138547391594574) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 56630687948871) (lf 8265123229802647207990) (lf 56630687948871) (lf 56630687948871)) (node (lf 9003056068993060733092) (lf 15235055652) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3227941) (lf 882787996511272982) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1630343) (lf 3318163) (lf 114359947362336) (lf 1630343)) (node (lf 130304812916909) (lf 1144046255673950320) (lf 130304812916909) (lf 130304812916909)) (node (lf 53331750412361) (lf 119854821228622) (lf 53331750412361) (lf 53331750412361)) (node (lf 16980517101) (lf 82472767504396) (lf 16980517101) (lf 16980517101))) (node (node (lf 11879456911) (lf 810742499852582956) (lf 12617973816) (lf 11879456911)) (node (lf 101716973740197) (lf 8855419034664868462636) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804653084887) (lf 1135026961187274842) (lf 135804653084887) (lf 135804653084887)) (node (lf 1859763) (lf 999895883829346318) (lf 1859763) (lf 1859763))) (node (node (lf 14564139161) (lf 1080963973643681799) (lf 122059078991942) (lf 14564139161)) (node (lf 21072592938) (lf 8855419039062914973748) (lf 21072592938) (lf 21072592938)) (node (lf 1144037465621479638) (lf 124807187431444) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 210015244697710) (lf 108861583835156) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 8412526037914533249156) (lf 1135024762163740677) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7047028805) (lf 9371972910223507357750) (lf 7047028805) (lf 7047028805)) (node (lf 1908841) (lf 104465953480760) (lf 1908841) (lf 1908841)) (node (lf 3424565) (lf 127553416003606) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1646761) (lf 3457383) (lf 104466222448676) (lf 1646761)) (node (lf 12819243151) (lf 7896017206044386557996) (lf 12819243151) (lf 12819243151)) (node (lf 132505178579089) (lf 1144040757645852750) (lf 132505178579089) (lf 132505178579089)) (node (lf 16175194343) (lf 107761535320076) (lf 16175194343) (lf 16175194343))) (node (node (lf 14161191059) (lf 1080958477495304236) (lf 14899675192) (lf 14161191059)) (node (lf 9002839869819446395028) (lf 1035922480349102124) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6510288983) (lf 1144037459111116896) (lf 6510288983) (lf 6510288983)) (node (lf 16443547829) (lf 936826793993306126) (lf 16443547829) (lf 16443547829))) (node (node (lf 12684845197) (lf 981896874993221639) (lf 15570108508) (lf 12684845197)) (node (lf 175925618933792) (lf 9298194940028278063156) (lf 175925618933792) (lf 175925618933792)) (node (lf 123710025179297) (lf 124809469149206) (lf 123710025179297) (lf 123710025179297)) (node (lf 3383707) (lf 999883789738131478) (lf 3383707) (lf 3383707))) (node (node (lf 127005875298467) (lf 1135026961187028997) (lf 127005875298467) (lf 127005875298467)) (node (lf 6107537483) (lf 112158239735884) (lf 6107537483) (lf 6107537483)) (node (lf 132506789404873) (lf 118760007295064) (lf 132506789404873) (lf 132506789404873)) (node (lf 3375425) (lf 12617728026) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1597573) (lf 3440975) (lf 8560036935707285307424) (lf 1597573)) (node (lf 15637749925) (lf 1035953267681312868) (lf 15637749925) (lf 15637749925)) (node (lf 100344827885064449117683724) (lf 8855446073854818779212) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 13355938164704931299370) (lf 118753900331096) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 9887797105876965343236) (lf 3506547) (lf 12617826342) (lf 9887797105876965343236)) (node (lf 11879686313) (lf 918828887218683948) (lf 11879686313) (lf 11879686313)) (node (lf 14698569875) (lf 9371972927815693402198) (lf 14698569875) (lf 14698569875)) (node (lf 132506789224625) (lf 7231799294908138962958) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 100615582834835) (lf 1008905281637974068) (lf 13154893892) (lf 100615582834835)) (node (lf 105015642742935) (lf 918833285265195060) (lf 105015642742935) (lf 105015642742935)) (node (lf 1558296054712647706) (lf 9372081028500401651824) (lf 1558296054712647706) (lf 1558296054712647706)) (node (lf 66528440164409) (lf 5903651739295679725588) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 270353) (lf 1144026463994478599) (lf 270353) (lf 270353)) (node (lf 125907840344261) (lf 1026920777310126134) (lf 125907840344261) (lf 125907840344261)) (node (lf 107598678076773038304280612) (lf 1022435873407041568) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3326229) (lf 8560117995003019984918) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1155205) (lf 3490135) (lf 972881983854805024) (lf 1155205)) (node (lf 26941055082509) (lf 1135033558861054054) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535523139655) (lf 1135019264605880396) (lf 44535523139655) (lf 44535523139655)) (node (lf 1941613) (lf 6493893502061884063756) (lf 1941613) (lf 1941613))) (node (node (lf 1140973581) (lf 3473789) (lf 108863462883376) (lf 1140973581)) (node (lf 12148170899) (lf 1135001672419491884) (lf 12148170899) (lf 12148170899)) (node (lf 12544308438262308438036) (lf 8486529214475047567450) (lf 12544308438262308438036) (lf 12544308438262308438036)) (node (lf 13651122103079349665842) (lf 846764700405596174) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 3825475609) (lf 918834388602028086) (lf 8560226106682844512324) (lf 3825475609)) (node (lf 8120639529) (lf 98964100202548) (lf 8120639529) (lf 8120639529)) (node (lf 8389369947) (lf 1022431474152505358) (lf 8389369947) (lf 8389369947)) (node (lf 1711436585663037532) (lf 828743701471100948) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 88253503491431971867082756) (lf 981902375571374166) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 127008023044291) (lf 981884782378696758) (lf 127008023044291) (lf 127008023044291)) (node (lf 57731273252903) (lf 124805710577702) (lf 57731273252903) (lf 57731273252903)) (node (lf 3227943) (lf 999907978994302998) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1253511) (lf 3473761) (lf 118757993938976) (lf 1253511)) (node (lf 6936768500368374268044) (lf 138547525812344) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 62127843434513) (lf 1080987063388209230) (lf 62127843434513) (lf 62127843434513)) (node (lf 15906676941) (lf 7231862344203410636812) (lf 15906676941) (lf 15906676941))) (node (node (lf 14026940557) (lf 819749699241558060) (lf 882806688208945208) (lf 14026940557)) (node (lf 103916265447573) (lf 8412724198492798189612) (lf 103916265447573) (lf 103916265447573)) (node (lf 122609976631447) (lf 8855464099248444571744) (lf 122609976631447) (lf 122609976631447)) (node (lf 8389599349) (lf 101164599672846) (lf 8389599349) (lf 8389599349))) (node (node (lf 221195) (lf 1135007170581987382) (lf 972891874896052304) (lf 221195)) (node (lf 172626681348122) (lf 8412724202890844700724) (lf 172626681348122) (lf 172626681348122)) (node (lf 1843297) (lf 124804502618132) (lf 1843297) (lf 1843297)) (node (lf 1148555360443678910) (lf 122055723548692) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 56628540153895) (lf 1144031961552699399) (lf 56628540153895) (lf 56628540153895)) (node (lf 13490512069) (lf 9371981917422762115126) (lf 13490512069) (lf 13490512069)) (node (lf 62129454243913) (lf 124806918537272) (lf 62129454243913) (lf 62129454243913)) (node (lf 3424567) (lf 7305631313796454940698) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1812045835) (lf 3309929) (lf 7969876235535350530084) (lf 1812045835)) (node (lf 12819193999) (lf 8486313016404165951532) (lf 12819193999) (lf 12819193999)) (node (lf 1008921229187940496) (lf 138546787582030) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1958119) (lf 118756651761676) (lf 1958119) (lf 1958119))) (node (node (lf 12013756563) (lf 1135001672419213317) (lf 14899724476) (lf 12013756563)) (node (lf 31339772796967) (lf 9298239971626505338924) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510288969) (lf 9298194966416557129828) (lf 6510288969) (lf 6510288969)) (node (lf 8121147495) (lf 972855591012335630) (lf 8121147495) (lf 8121147495))) (node (node (lf 12684796045) (lf 1026932874152804428) (lf 12684796045) (lf 12684796045)) (node (lf 13624713411) (lf 9372026952319524274228) (lf 13624713411) (lf 13624713411)) (node (lf 1013431976446263456) (lf 1022405086678351898) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3260681) (lf 7231844335302459260950) (lf 3260681) (lf 3260681))) (node (node (lf 2751782949) (lf 1144034160575987717) (lf 2751782949) (lf 2751782949)) (node (lf 6107521035) (lf 8265105227498765598796) (lf 6107521035) (lf 6107521035)) (node (lf 1080992019110461640) (lf 1556579) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3506497) (lf 882790195534528538) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1597575) (lf 3211601) (lf 96767761055776) (lf 1597575)) (node (lf 1400875) (lf 125352379449351) (lf 1400875) (lf 1400875)) (node (lf 114912724082829) (lf 8486529206778466173004) (lf 114912724082829) (lf 114912724082829)) (node (lf 1941707) (lf 14496325720) (lf 1941707) (lf 1941707))) (node (node (lf 13758472331) (lf 3408249) (lf 999913477626265638) (lf 13758472331)) (node (lf 16174686353) (lf 8412634126500250615852) (lf 16174686353) (lf 16174686353)) (node (lf 5973368853) (lf 1080981566367072342) (lf 5973368853) (lf 5973368853)) (node (lf 1085498367919390896) (lf 999881590177972238) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 963853893275631750) (lf 1080962875541815348) (lf 972891881472720976) (lf 963853893275631750)) (node (lf 9076653869361651925158) (lf 8412634130898297126964) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610245066955) (lf 1022405085738827788) (lf 122610245066955) (lf 122610245066955)) (node (lf 13872496543863466033208) (lf 7674566191972782178324) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 15100813457) (lf 119855827861582) (lf 15100813457) (lf 15100813457)) (node (lf 1026932878448541828) (lf 1144014369366589494) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 130307766132901) (lf 15235022880) (lf 130307766132901) (lf 130307766132901)) (node (lf 3277079) (lf 122058408378390) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1105927) (lf 3359067) (lf 882793494069411872) (lf 1105927)) (node (lf 97318390292645) (lf 1144040758115811430) (lf 97318390292645) (lf 97318390292645)) (node (lf 12322920481182758551622) (lf 1080981565829988430) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 7584194605) (lf 5903624713299868942348) (lf 7584194605) (lf 7584194605))) (node (node (lf 2214731789) (lf 3383707) (lf 14899609648) (lf 2214731789)) (node (lf 1482805) (lf 8412679162496524402732) (lf 1482805) (lf 1482805)) (node (lf 48934106488855) (lf 9371972930014716657754) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007251) (lf 7674566188674247294990) (lf 2007251) (lf 2007251))) (node (node (lf 10805780631) (lf 963870384875814966) (lf 122058944774212) (lf 10805780631)) (node (lf 101717107974297) (lf 8265105214304626065460) (lf 101717107974297) (lf 101717107974297)) (node (lf 68725987057741) (lf 15234875406) (lf 68725987057741) (lf 68725987057741)) (node (lf 139105000128700) (lf 882809990501924884) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 125905424130211) (lf 1026938369496236039) (lf 125905424130211) (lf 125905424130211)) (node (lf 1035945575462789254) (lf 8855446061760190873654) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 135805324288167) (lf 124807187660848) (lf 135805324288167) (lf 135805324288167)) (node (lf 3440941) (lf 8560226081394077073430) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1253509) (lf 3391845) (lf 14899478560) (lf 1253509)) (node (lf 8707709974640019669132) (lf 139647037456504) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 101553310987325458780586000) (lf 1035953265466703950) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 15906480301) (lf 96766418878476) (lf 15906480301) (lf 15906480301))) (node (node (lf 7674638256168252850316) (lf 981879282806915077) (lf 108863999754296) (lf 7674638256168252850316)) (node (lf 134702591025301) (lf 9298167914032467279916) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804116066455) (lf 8855473106447699329120) (lf 135804116066455) (lf 135804116066455)) (node (lf 8389566565) (lf 12617629710) (lf 8389566565) (lf 8389566565))) (node (node (lf 14698111123) (lf 1144014369836744758) (lf 13959397456) (lf 14698111123)) (node (lf 16980091053) (lf 9298167918430513791028) (lf 16980091053) (lf 16980091053)) (node (lf 53332287299617) (lf 1022405086409916438) (lf 53332287299617) (lf 53332287299617)) (node (lf 3162371) (lf 6493947550754970746902) (lf 3162371) (lf 3162371))) (node (node (lf 88859811120682653817520134) (lf 1035947770123173978) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14027399365) (lf 1135007169977974838) (lf 14027399365) (lf 14027399365)) (node (lf 66528037642341) (lf 124807858847814) (lf 66528037642341) (lf 66528037642341)) (node (lf 3309881) (lf 87971265249306) (lf 3309881) (lf 3309881)))) (node (node (node (lf 9597722763) (lf 3285391) (lf 936838888621211684) (lf 9597722763)) (node (lf 1071961176731369638) (lf 9371756731943835041836) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 8855446076609772716176) (lf 8855419057754612645974) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 62129454063665) (lf 127552744914956) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3556974613) (lf 1144008872278605868) (lf 122059079778374) (lf 3556974613)) (node (lf 11437512781245968695318) (lf 9372080991117006307372) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 8120901657) (lf 9372026978707803340900) (lf 8120901657) (lf 8120901657)) (node (lf 8523800663) (lf 9530212366) (lf 8523800663) (lf 8523800663))) (node (node (lf 103364831641740) (lf 1080976069681348684) (lf 103364831641740) (lf 103364831641740)) (node (lf 14161633475) (lf 918834384776822838) (lf 14161633475) (lf 14161633475)) (node (lf 827491) (lf 124804905271322) (lf 827491) (lf 827491)) (node (lf 3195149) (lf 999887088273063958) (lf 3195149) (lf 3195149))) (node (node (lf 3288670245) (lf 1026943869403299936) (lf 3288670245) (lf 3288670245)) (node (lf 14698504387) (lf 963882478497087564) (lf 14698504387) (lf 14698504387)) (node (lf 1080992019110232232) (lf 124807723843652) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3195205) (lf 114359544709146) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1335443) (lf 3375445) (lf 999900283083882528) (lf 1335443)) (node (lf 1417387) (lf 1144039658134208517) (lf 1417387) (lf 1417387)) (node (lf 130306155323533) (lf 9371972922318135263308) (lf 130306155323533) (lf 130306155323533)) (node (lf 1958091) (lf 811100) (lf 1958091) (lf 1958091))) (node (node (lf 7527046280383705464964) (lf 3506553) (lf 11140825126) (lf 7527046280383705464964)) (node (lf 1466419) (lf 9298077842039919706156) (lf 1466419) (lf 1466419)) (node (lf 6241853461) (lf 1144031961552978006) (lf 6241853461) (lf 6241853461)) (node (lf 958563) (lf 7231817309306648477710) (lf 958563) (lf 958563))) (node (node (lf 1253401) (lf 98965107179572) (lf 122060287754328) (lf 1253401)) (node (lf 9076653868811560468630) (lf 9298077846437966217268) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1126021967331868826) (lf 1022435872064864268) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 2072827) (lf 6789140490831622602772) (lf 2072827) (lf 2072827))) (node (node (lf 3422855203) (lf 131950321729614) (lf 3422855203) (lf 3422855203)) (node (lf 56630151028807) (lf 8486466144289054965814) (lf 56630151028807) (lf 56630151028807)) (node (lf 134705543946405) (lf 1022425978070679588) (lf 134705543946405) (lf 134705543946405)) (node (lf 3522847) (lf 1044939577221775382) (lf 3522847) (lf 3522847)))) (node (node (node (lf 581639) (lf 3490139) (lf 999907979665391648) (lf 581639)) (node (lf 103915728511141) (lf 131950456012912) (lf 103915728511141) (lf 103915728511141)) (node (lf 1712209) (lf 1008926169741606990) (lf 1712209) (lf 1712209)) (node (lf 8389501005) (lf 999880490532110348) (lf 8389501005) (lf 8389501005))) (node (node (lf 5436088337) (lf 3506559) (lf 972880885953790008) (lf 5436088337)) (node (lf 11363716797751741530148) (lf 9371909854331165917228) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 12618104419007622332438) (lf 9371981937213971415130) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2023603) (lf 846766899428884494) (lf 2023603) (lf 2023603))) (node (node (lf 12416393365) (lf 1026920779524898870) (lf 114362497499206) (lf 12416393365)) (node (lf 833265998702641304) (lf 9371909858729212428340) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 140202833862875) (lf 1022405086275698708) (lf 140202833862875) (lf 140202833862875)) (node (lf 210015244697710) (lf 7305793440084505690132) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 99517413531813) (lf 1080981567239487574) (lf 99517413531813) (lf 99517413531813)) (node (lf 5436416071) (lf 8486529194683838267446) (lf 5436416071) (lf 5436416071)) (node (lf 9076870068535266394310) (lf 15235153968) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3244337) (lf 122055857766422) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1384593) (lf 3539301) (lf 96768029491236) (lf 1384593)) (node (lf 11879669903) (lf 1144052852877934716) (lf 11879669903) (lf 11879669903)) (node (lf 123709085556937) (lf 1144039658134208590) (lf 123709085556937) (lf 123709085556937)) (node (lf 7584211023) (lf 12617613324) (lf 7584211023) (lf 7584211023))) (node (node (lf 1812127763) (lf 1026915279751708679) (lf 999917876880801848) (lf 1812127763)) (node (lf 134702322458773) (lf 1026915281094344748) (lf 134702322458773) (lf 134702322458773)) (node (lf 9076770979996205891734) (lf 1080987063925211232) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7852564533) (lf 882783598464761870) (lf 7852564533) (lf 7852564533))) (node (node (lf 10805797005) (lf 963882476215304197) (lf 14496268376) (lf 10805797005)) (node (lf 3825606689) (lf 1026919679140855860) (lf 3825606689) (lf 3825606689)) (node (lf 1585320401323032608) (lf 1022431474689376278) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3293443) (lf 7231817313704694988822) (lf 3293443) (lf 3293443))) (node (node (lf 12282306727) (lf 119854821228549) (lf 12282306727) (lf 12282306727)) (node (lf 15638077641) (lf 981896874993238092) (lf 15638077641) (lf 15638077641)) (node (lf 66528037642313) (lf 1540195) (lf 66528037642313) (lf 66528037642313)) (node (lf 3473723) (lf 999900282681229338) (lf 3473723) (lf 3473723)))) (node (node (node (lf 10403045515) (lf 3457393) (lf 11006607396) (lf 10403045515)) (node (lf 1071961176328683662) (lf 8043600165833586163756) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 679955) (lf 8412724221582542372950) (lf 679955) (lf 679955)) (node (lf 13577312605488242360368) (lf 846758103335731214) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 810731505810817156) (lf 819754097288069172) (lf 122060287737944) (lf 810731505810817156)) (node (lf 105015777091751) (lf 8043600170231632674868) (lf 105015777091751) (lf 105015777091751)) (node (lf 123159866687688) (lf 1080990362460094566) (lf 123159866687688) (lf 123159866687688)) (node (lf 7986667575) (lf 5682272796012252938260) (lf 7986667575) (lf 7986667575))) (node (node (lf 1812127759) (lf 112158239719431) (lf 1812127759) (lf 1812127759)) (node (lf 6778560579) (lf 8412634131997808754742) (lf 6778560579) (lf 6778560579)) (node (lf 1876195) (lf 1022407286104293408) (lf 1876195) (lf 1876195)) (node (lf 3162383) (lf 91269531746326) (lf 3162383) (lf 3162383))) (node (node (lf 7046832169) (lf 1135030259721961477) (lf 7046832169) (lf 7046832169)) (node (lf 44535388921925) (lf 8412697194487219961932) (lf 44535388921925) (lf 44535388921925)) (node (lf 893003) (lf 124809469542470) (lf 893003) (lf 893003)) (node (lf 3227975) (lf 10335518746) (lf 3227975) (lf 3227975)))))))
set_option maxRecDepth 524288 in
private def p40257 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bdc59d8745116a490445b8b49114e14f4396853716a946ce8cc8a73254a2dcc95c91b3256e2d228d9c65723662c7295cd19914e64a945b98657163a14e432892b9169246ce8d98b2ea5732d7c58e891b091a0e5c1c2913890cf220443352a5a33229cc32b8b1d0c2a18443a686bd254a1c1458482a5251a2cec375865116be1b5c31786170e5e474c4538481116e2d243ec92b90a494a9630b86150a6214745a451998c5e4a9410c87d9116a4b1c5b99199068d4b1e10c86150c2248b4584870524c94b1645a87d925871d04960c6a9068d4afe45392bd916e22d439f52a5916e4a9295dc84b0ab94ae60a58348a56f185c30a851ca56b471c45352b3914e22dc3ec883723b705448bb83490c1a476a396c62f0e594ac6240850ca55f054428852ad80ce0a723b3c83703261d9c424855ea55722ac425476191521d844259278901722dc40552338af248ca940d2810e894aa60f48278a54f188c3628522a54b229c92742f982160be2951c3a70b61494e4289252a543031c055529f8be24a761088342a537134c18f529987b601a23b7c76f009121ce43988ab10191f5e42387d6a52f120425d52958b7217d2949c7670f654a46324869090eb21d4307528f8cd21d32914d2290e6d4a36381874ca5170e9c8a552898dee1d0a943c76111514a16221867ca507229c39452818cca2cba93ec65724f949fe3f38364a4fb027412a527b916e20da929c5110a1e181492952798326157a93bc6650e8949d63348752a4e70d94938c8a911561fa28efc6f90e85214645a88b90ece1d84453883923bd1d8e3b188508a0703a408e44ff89ce12ea270c4ff00ca140a26dc4e10d7a136a937c72724db48dc935c6f50cc21d02934c2130be916d62bc85b4a4cf18fc398c6d90e6149961ad874ea4c71d9c438860e907f1d8c41f51b38c7e14c49318727114e1d9c41b88b52365498e1f586650d3a1a8439f84730a1949864558838a4bf0fe41fb8024a4bb0fd41f88024a4b71cfc239c47310710dde043837701e2009292cc2870cf5495e2e485b2a4ab48d445d52538d4e1cfa928c5830b0a0092927c6d90e51493637b873e900f2204403524b8ca61ce2924c67b248f22a4455887aa48b45cc43c524187ce4902921c47d0a5a1432920c8b90ec220e445a8767114e14c439386a10a1948fe32e8740a47b0a1c33e523b8afe1b8c32685a2a47302741295237a43e22d291ac89b10c90cf619e860ea4670e9c2da523190ce2204416522f813a095a916c2a5068d48ae09d8114a4531adc28e522788f612e230ec61f0c3a1472912c837116e200a911c1470685488641b921f916e229a90ec0e101fd1dbe43b876ea4370acc36580ed063148661b683b2a42f00d403e8419013d0bae0198203034a071a170c2e10d720baa90ac4870a3d039607380e50d95484e08a870b022d48461558318a2df1c248b7520f87a211c2906c5690d2d482e26084c70d954826018813f00d1481e2dc83d523e916ee2c085bb0c5948160d281c503861b9c1725203834a07128ffc04723fd48062b2846ea3ff0dcc1d851f3a2da0edc807c3cf07a2108a804c21f23e54016802900f03de4022802c1f503f640128fac04523e947f6022820700d147ee338835ca3f3087c32b91f787e618b28fac1eb00460ed28f9c66f04f147c602383d500d147be82c8677208d47b60ae816105d147ae0b4816d05d11e9645287a4a3cf080c8f351e9828606628f3c045034a07aa3fdc8a30ff547962b8856d032a065c8f1c45f00d147863ec87e10ece1d8c453883f23bf143c28886a123bb17fc39751db8d5a144a8ecc71f0c9a1b8c39a47478df21d1a8ebc3df00d1475636c86f708f6474e8e7872f23a3229c3b387d9110e0d1c30586aea39f17f430086af068e4736445889b0fb9472e02e8500a39311ec27384b8a38f22dc3ec51c5854a1be41a791c3a3421d028e0c8b7109111ce3b088b888db11b40308472a37f11042af51918aee1b7c31e9190a37b0c8c1b151bb89ce15622d0c57f0b4146e638586caa36f06a41408230a36b1c8c1f98522a36719941f5873f0d4e14323f8c21906951cee39d8cfe8ecb1d943f851b182a20d3a8d7d173109146b60858182a3571cb48d4c601068d469e36d919d8c821ca23edd19d0ece229c8ca87db0ec2469645c91a38e861d1434e85fb0e5146561a486a32329468645c919f91561f6a8cec7d9116a466e1a491998d521d0a8c8c1ad0b2533ae45a8767112a0cb4630c4f10e2d1cee8c88d011a061bb43a188b50ece1f9c39d835516c6064c19683628e77340c376874311721d843ed91911a021c7c630814b06960d2410c82a315ca2d8c32a86e50e75318668186ed0e8622d43b38849232234047f3871f144e054465c8c610e76185c32686530a4633ac610848d072e14cc1c290f298c31c7c35b852307e613c46108c610a66465e2208558a32314d48c851958696464e3008728a323340c376918d231f229c3b388b50e854636367872aa3170f6c2fb5189906e20e43b38761114e22e48c3c727230b17ec39f51838c1e22e419ec8ab10e50cee19e806306754606367917f8c7e1ca28bec6d522f70cb438b517988fa14bc286517782a20d2a8bac7e722e722dc45a51718c821cb28b7c5810cde07a42e2516d86e60ee28b5c7050ea917c602e8063053917be2f780670be1) (q (ReplayFast.packedGroup 6 0x1dc645b8770834722dc0d14853916e2182413c8b7104d1e6645b8798801321dc004477b90ee1dea40dc87710d91ffe43b881a8eb7224c3ad47af91261eba3cac8930f291e2644987888fe7224c3ff47d38fe61f4a3e5c7f30f951ef63f987bc8f3f1fcc3cf482f90a620ba412c8531049202642988088f3b214c3ce4875910221d2437c88110fd216644d88988f8f226c3e3482191362082422c89b10b11f963f288448ff31f943fc481d8fca2072400c7e51001211e423886e8f83211c3e047b1908e1ec23d4c8470f511d6645287589087229442147f7914a1fda3abc8a30ead1eae45187aa8d5f224435747a1911e1aba3b9c88d0d5d1dc644386ae83471e840d140498ee601223b5c77100911da63b580488ebb1da402440098eba00223afc75f00111d6e3ad80088eb31d64004535b870a18ec36e84130116095c0d48592a6b323043a052578cb615e492b483982a20d24356834b0c1a1aa43038741117222ac41c85148b1f15dc2c745918aee16422c9c5770b254ce60239338a66f010499b4f178b063c5a915c04324554c1e3909306a543010495053038b024c0a993c649264d4ae602392b8a59b087c96652758e4249d2947c721251d4a36390928ca427010c909521d8062487290cc0472431140e0218502a4971c7c925524d8cca493290ac7232429480e1019202a40f082490341eb808a07aa1dac04707690ee602383b88767011c1d943b1808e0ec21dbc047076d45b6023916c8ea31c843a8474f8e421d3a3a9c7210ea51d36390874c8eab1c843aa516b8e4245aa0e2c0330389148639185208a3f1c8c28f45258e46149228ec7230a39148e39185228e6f1c7c39b41a78b0a069a1bcc58306f117162c085c4822f010c08b41198086046208ec0430239046e021811a81570104055409f805e027a07fc03101fd045602181148b4715fc2d145a78afe169a2e1c5810b8517062c085c08b7f16042df41c38066070a0e5c0330395071e01981c6839300cc0e44393806a0e4a1c8c03507210e5e01a8396872b00d41ca4399806a0e622d2c57f0b4916a62bf85a88e731c7c39c47358e3e1cd2399c71f0e654cee020933aa05700cc81553138c964c4a953c723254d4d5e0a891e122ed4d560c990328eaf1d5c00453538ace14029a8c35f20b14bde1df92f6a69f05ec764534d809203e43c3876aa6973bf40bd9002a6930ed42c183750d954d1e36593458912122c01240898c4a188c0449250a68740a4863835f21514d06010801907f54cfe0bb817300f2027a99ec6610b654cee0649336a6730dcc1d95337810602aa99ac25d04b60c5a999c041008a09e298cc63d035a08c2955c04709b54466873902d86be415a78bc3d307b20de278acf171cfa10cc78a502b80a200540e34fd39db2446421991129f9b40ac758843320593dbe0218045063d3ace7598f6f02fe3f327bacfd31eea05fc75c47e38fc61fcc98c5293a2e62152454d2ab11511f6694987d8a6631b5c31c857710aa1f0c45385930586128c397532f8dae4cb631c8728a6571f243dcc8810f714ca68348f35057a431a993c02f006a118c21653258326365a991c3eb22f14c862b38198a63f45d41b152c5847218b290fc729243e4b12408c88110214c76006800b0a36056a936d26d0e514c6e15182be856b0ad43655319918249aa98bc2bf10b7216c44087c8a62b08649165313805e00cc149821f04a54c46150832305e94c3e3108696a39b4734357530d86be4342985c1ef1b614bbe9778048a61301249778092a60f19a43a753058c42094a981c6670b814c068e387e6a5ff14cc8dd4837906e22dc424855890cb4894206480f90ca226c40752fd8326415a97dc88110b54be633085b08edb224c3b68048a5ef116c96ad2d500914b6602492d9035d4bd636b86390aee0b9c0d4858f0e524bce42c889b11591e4645187909c0b050c7024889915622243574787914a1e1a978c049011a4bbe3bb876aa5db14e45fe52eba5d6149c2968c12a5d732ac2998c06a5d311ac03452e785460a9458552e585ee22ec3e7c89b0f9d4b8e36f888b9136222c35747c591561f12419c89310651dfe451877ea5c31bec25c92310b614b7e2968c32a5bb205c3bbc8a50eed38ae0a28e0581a201a26dace2b1b6a16bc7024d7d813209526b6cd7d02f235b296dc04903624b663d2876aa5af012422e92d58eda224c40c47a791261e9a969ca21144a01a2968d17506c14b3e0a38068a59b0a4c335827aa597049409984baa59345e436c91dca58f0d2c9208514a573121c1ba83b0a56f4a9c291862d091e123411192a584420092941c0d30332019423a52418fc61fcc42051c18e421c04336874ea367157c438d1c1106d0be637f82f89057086410d81ae8e5b03440cc460f913620aa207c72d16e2194c58e840f07ca2cba207c72d16e2195453982190c9a2d7c2bb8653163a191c5b5862f165e197c221860f10e222dc42a880310f219f436e83850b2608bc20748738cbe110c3078873086d204e4298812a3331fcc3f1472da36646645398657163a192c9208b7325061cb445388b7106e4a945a483e7255d4a9658e853f16aa11b4597844122ad4a0e2988537169214fc5aa5241a33229cc3288b5f0dae192c5b5862f0cba490445ac73f116a22dc9415241a33229cc3258b6b0cba46cc32b8b1d0c5e) (ReplayFast.packedGroup 6 0x21a41c781a118c2019424384fb270e14742b6861707ae0f441ef85a10d624ada970c3d10ad921a65c88bad17922f449708ba110d24eb45e952e1975a06845e493a3278a2f52917c6d9271d0e3e0d08c61245e2eb49c3939b0c9e0e3c1f9851d08461adc1ef93dca45f2f245c88bb7034231849178ba1074e452c1e984e722c11fe63fc8048a45f06845e493a317aa49ac29388b924c24d8a0d0d36d18c20194970811b174206845e98bc91722198c5e893ad175a14fc5ea926b117a22ec4338859245d4eb61d386630df615e427588910b964e645e0539589d212e29b6cbb725c22e840d08bd318c22f245c883a717a213b4270894527ce45149d99394a5c32f249b693ac83434f949708ba117222f445e483a70df6250c4a384e908f6068425c8bad0c1e14fc45d924d17a94b869f28bc90a822f5493588b924c24b829f2d3ad27ca2e429f5c8910e264fa64298894a7cf019c032806123e20f848a253e597922e841d38bd1176e13b436786ef0a6a11ec25c882927c74a1c39553e190b2171c38953dfa09e410425b8f78a7bb193c1c785a0a77f0a8c3a0888911714ece1e793a18c9a4eca9bec38526bd4d5e943889698c32f245e886ef277e31849ab8321270e4e849d18bd524d622ec45c885924c24e645e986cf0e2e13945c893b1175a121c28e85710ada0fcc9be53b5828e14229cdcb81176e2e44236844122b131869ab8c6117922f449b68ba117220edc1d393d709d245129b6c5410a7a4ed2630d357176e4db45ea8bc924d622ec42c86f506422f449de8bc127361b3c63053bd8da2172c38a536da6da4ef29edc2150bed4aee9dd92baa6db2edc9ab832117922f443778543175a13c4369852726da1c5c42c883a90d3250c4a381a089d70fac240886310d24984409882f0a2a10f40bf84be83430e9c33183eb09021bec2bc86d922f220f441d881110ce183c445843d086e22442da84b901460f2c0fa81a109d64f663b587b103a54f5e0a38504a7ab1204274917927a712e4307883aa7a307d43b653cfa6fe1442826d1c31071403680685af2099446688c90b6a79b172c921c63b24854d7e296935f116d4f2e0e082e2a75322e493088b6a6af4ea49df935700c64e8427e8bd10bee4f269149168a78f3e8425b9120a7534efc9ab805d00c62f245c88bd10bee4f1c5d083b7074e435c8a68711228a051409d90411f6205f40bc93a8a78f2f242a0853d17aa2eb49e2d26b278722e493093b0a78308040f98886a77f4eb49decba1176e2f442768bc917220edc1d384e122894eee930928725914ee608687910eb94eb65db8bc917a24eb45db8bd524d622fc3b188bb10b21bbc27886d30e26172c5e0939b276f14d49b453b38dc616829d6d3a32707064c2a18bad09e2149c9c9936ca6af4d5c9c19357275a2f545e4926b270e4e645e993b3175a121c8b2851d07e614e45c053b3917249849d953ada7464e0a9abd357179215e49d6853d0a7e2e845ea8b91076e198493583a7117a435c433889117a21c442829144a45f4e645e88bc9178217bc36885cb245d4eb65e493ad276b2f5493588b924c22eb49d9cb9127630fac23e93af82a214529d6cbad26ae2f242bc854117220edc5d08663074e0fac37d848117a2435c0a88515107a20ec433860f11221c4425c53ab80fe4a829d4cee51fe64e9e03f80aaa74b185c399537d81a611c29abd35726f94e8e338928ca7432e445e48ba1076e4a2a9cfc52926e14e763388752a7372f4c9ccc6e3272f1934399539597a22f245e085ef0b96458a9c9c8710ab94e462c6938b8952209442e535797924e2c5ea854b0dea49ac45d885926ae2f4c5e88bb71792142427886d30e26171c2e58bc10dc619342d085a32432479c84d538f8a6e4e3631f8726a6af4d5c935538b97222edc5e4938b17420edc1d38bd10a0e13b48a2538b8a862f445d68bb70a1213c4293915ea7134884395538797a22f245e085ef0b9645a29c2c6cf27014e0e5d08bd10a0a13a48b053818c7e14c49b9937fa4421c9a9becbb717a214242789160a6f713c42938558a6af22e49309356a6f305ec2af53778ec615628ddc53523754dd63298732a6e71204298937187ce14329b7c61f0e994db62a18b9126c62eb29b5d27b10924da60c9855ca6cf082c0e55365842617ca9b1c47d26c30fac286535f8952208441d535d81d204529abcbd125c22edc28484f1267b14d48af53098da613c438952f987ce144297bc63f0a6e49ba970c53d17224c8c5d652b789b613642458114a54714f4932c4870a39490e1c2858ca45f1bec2d88713096e3f1a84dd09b0b5e4512914d0e70e224582902c36d076948062e58712a3e71d5c3ae4e0589d21c4a45bc3e7248522ae01f92f6914b009c98448a38e464ada439c3e510e5226e10c9356913315e4970489380664812448c6fb2545223e3919228911b011c8f948878af24cf2440c72124c921fe2bc92f890ef0844702482b805620aa436c657245d21861ee92008b1b15dc2c640f9805203e22d8c5790b6106c601581b0836700ac0d941af805606ba1c3c02d070d02460138090811b009c046408f804e023a049c0270125043601d810c814f00e405341d5807a07520ebc03d03ad074e01e81d283b300f40ec43ab807e0eaa1d6c03f07590ea601f83a88b6715e42d947b591561ed242bc8ab10ad))) (q (ReplayFast.packedGroup 6 0x1f9c8cf9173258553e636386bb063553dea7994f590ea1f7c45e92c2a9e71a9435594f18e8253be8d08346a9db082c0e35249a4921c9aa75c2a106460afaa25c52b289553a636c85350e554a6601a9298a9cf01dc04f54e58a6a14bc65254e3890e1372a70c8590e29537e417889ea9bb139c66854db8de61bc45d254d98ee22252a6bc2a523a55356979858ca9a704fc16783429abf00a4016802b1e4134be6c68d5f02fa34baa68c13f05d137ee6fd8dad0b5e3852a67c3010235533602f805d0685532e09c8340a993190492754c7a68a1372a62c6f524d6495443f54c380ca0d02902c3cf2409530642c88baa97f066c0d754bd84820712a5dc395084552e601a802f084d52de0c98745296b46bc2af54b3826e046a3c9c0f90f0e1e4a758c17f1d6152c63e382c0a95f11045fa47a18af21e82a56c47b28b152ae273855ca95318eca3754a785460d22a52c3e70825528e3768742a943042c37f9498a3c305448f0549f91020632a4ec0e9022d526e35386050a19526619182a105ed525e45f88b10e8a1d0c2fd869d0e4d52560a89194a927042c17b54918caa1cd2a47c6ed28c9466e420883f233222fc8cd548d87c217e2a45c1ad0dbe163aa44c2a11115521e306834ea90b0544a3354838db21caaa40c6e50e6922063828671110151fe377888aa8fb18041a6547b8c021cbaa3cc21f04a951de37386caa8eb087c3165473835a0afaa38c6390c822b72a37c3850b2551b60e082e8a8d72c6c2208b2ca8d30c9c38b546788fa143a9e5c6e7279551968c78726a8c71c1c36554618c9e517e37385a0a8bb01dc012545b8cca1d1aa2cc10b28af13a425d54558dfe1bcc64b545382160e9c25f5451826a0452a27c1c10b4551362bc86fd1115512e4288742a8931b6c395544790b21c5aa22c771114d510e15282f8a883019c0318508a87f1e8425d44ff88f613faa1ec6cf271d4a5e0859296a877042c37f9296a8730a941a451e1a3c20d22a1bc13b023550d63e586aea867052c3f854319172467c41c542f828a1424a16c061033150ae3068514a853050c1a0447780ba11daa13c14b0fb550964539423a2e649daa10c13702294e5623d9394a83f070432885a8a83b18fc9bf88b6a8370fcc5d054198caa505e1ab8734a82b21643ee541388f612a2a08c743235e1572a07c6d909ce5036395940b9152157215cc82110b2222c25582b90e2d502696a8458a80f4a1c39354058c721b5c39341a18a7245920c6c18d03424e5ca01c35d22492e465c888b6a8031bb45c0c47d17014ffe1f9851ca7f31b6437b84e727ef251c2ae53e186e20e429cbc701231319b43a6517b86ba4482675d28723392e8632b809d08512e4641f88bf0e852e0636c852f10d74eec8c4850d117221aa3f9c7f31031251e425884912874a1c8b9918690d7181439f4869873612e23fbc3850c761b7423d84a91046207c97d88270b1a12e40c8c5c7073616fa0c6c1a1172221a49f08bd50cca0644366818d17a61b945e88b070dda1cfc45d88590fee2edc29e8ba109d245ea3fbc6650dda33ac39f418d8b5606345db853d0d9a2e8492688bb10b2183c37b86b108f62f44274871327ee12e20c6c6cd0cca250c4a3853517a21bb439f88bb117222fc42c92870ec61c9c31c818c83232e449f08bd50cca2f44376873f117a5004434819117224f845ea866517a21bb439f88b9250e22ec42c860f104222f440881a10d9e1fdc9968bc08fef2f4429e8ba11722161c36785ab1286251c274847b0e261c5c25c84bb0b8e0f0c965820107360e8408485e310d6211c3c387f70ed6028c9fa86bd272e2e041f2844508754e5e2c38949128a0ff41f9864f070e148c2d085a3095a0e3407c91a702b2055c54381bb004906465c893e117aa19945e881a1176e152c383819117a64dd45c0939727f22f020c8c6650dda1cfc45f8763117621642d593ff1286251c2c3818d8d9e13c429a87130aba156438b818d0322111c100876b108e178aa00cbd326ea4e645c0873317820f9431d86550aee21d410c8a86a7ff2f0436b86390cca14d49fec72727f7229c8b98744a7f318ec22083e50a661b741c2840d100a200c422880b0b1a10dc9fbc5c707364fd633785bea7db209445853e190d2150c29f8ba1176e4fb45e884ed27c22f4c3728b0709c24fce19d93f1865a43829f0d3e110d14fbe15193c4a7db21a429f8bb70a862e845c88bd109da4f845e99375170211b422084e122a54f9e1b683b0a7cb14dc9c7844126ef4ddc45853e197a214fc5db8543174213b4270933ca78b1ca49e1d2b506914ece458876326d14eb631d84e70dba11ec299838509521034403882290d32e440d08bad07d621a45d0854d0e0219b49d68bd127662f4437886cd09021b949d886e3160e20ec5e085770546222a9d6c1a110d215343368701175a2e845c883eb17a24eb49d9d3b317a51e8641787a0a7671b3c37893d509d245e41cd883b27c216fa9d6cbd110d22e845d6939717824dd45c0939b8da21204274937ca70f19b438083d327070f842df536d8cda1c042e285bf041217e2970c1970ae921a64348b91175a15045ea866517a21bb49e1873e98c305e47d04bc9a08e41042198ebc90d32edc2a4854527062f421c7c8b10e4d06865c8838f034231845e4886917420e9c8a583d325c14ade2508f5290d3) (q (ReplayFast.packedGroup 6 0x57e61eb8392abef0bc46ab55f587ae0e52af9c8b92abf467c1a44de58afe160c24d83951bc954360a380690422083412954cb819e11ba709c7ab0eb937fe10681c69b7f365c6e9835f1b7d359e6ff8e13096e359aa3ec2930d25513e420919906914a5645788a710de471ca3e8678a4370f7c347920781aa11d250bc3570dc61cd24dbc15902ae009248ed31526020d922dec65d09af1bb43a0430d8dce513a08cc03b02323a62182c6110c3209ea08cc03d1d8a00fc772830d02320c1476784d70dce0dd4779891d07aa0f3c77e85bd1dc52476373803d1d8a00fc77287871dc626dc77e85bd923a3b0425082df1d0d135e01f8ee509ae0dd477944d7a43a3a1c01f8ee509423b8c1e7921d1d0e0c3401f8ee506da16f43c34119861a00fc772811909963bcc26b8a171d0e481c771836d0f0e1b9c2dec5990b7a3bf2903ca171d0e00fc7728119099648162508ef2a3eb034c2374a1789ae00fc772811909963bcc186803d1d8a487416f82d70dce3b0476787871dc6247477e89b784124a5248ec7110b16285a3c3c36d0729135e01f8ee50232132c77983cf1dc6126c77b4119807e3b9426b8ef30f0e01941e781191dc603842508e868f0f135c779803f1dca00f476292071dfa0474186802101c23a1c2de86e7072a128477145bd861a00f4762955f1d9e1c4448e84a1057a3b8c760859f0729135e01f8ee502760c4a186c03f1dca0c341bac13b09960c4e1e98504861b0dd475e8137007a3b1401f8ee51a7234dc18683130b7a543c08a4313807a3b1401f8ee51a7234dca108021003e03ac0f584d100ce0ed2186c3751d7a04dc01e8ec5007e3b9469c8d37061e0c4c18683052436134408b4375807a3b1401f8ee51a7234dc3c384d106ea135c1878eda89af00fc7728d370f0e34e401e8ec50b7a543c08e84d189a2135c3654787807a3b143c3830d136e532c76749b786be3b241308eda8f0f08141038ec906be3b3a2d3c78701f10dd6779803d1d8a00fc7728d391a6e4814771837523ce481c76085a71dfa162c4db84e9142d0dd61ba830f06260c1490d811686eb019403183b523ea0dd4189950ca43b04d490e55f1834a070aaf7c5a9041e1682af6c64f071a16a2abac65704ad211e36895748d0f1a34343862c8f1b211c3c655eb87e61482af4c4810a29579e8ef8327288f511c45d486b8a5613c495d469b8a5621aa34cc69b0c221a62af2c64908c61a42448c5791121578e09b8116abc321bc92c4837906e4d82aefc87126f557768ce924724b1576e9ab8712abb30a8437f8770a6f3112c1f5865f0c6614ac39388af114e22c4408927b0ec610ec9bc8510aa5307eca9447558a861d52aebc10b1f714fae32f85790b9a4faaaeac1390235574e457886f0cf1574627284dcab9f121c26c55cda50e1ca2ae5c3e5086d57262eb8712a56f44ec95b9160ab8f0dec2c655c5a2e649aaae1c53d242957062e4865b24b156fe29e93feab7b55cc38953e98e264fa42d855bb8e82181c1a355b98f8e216444582c1092e1c5aadbc85910f956d61438230ab670cb498d52598c6e4962ad8c60b068a2222ad7c66529ed56b6206843f0d2156ae2f295a98cce1a42ad3c66925195696a608740ab470cb41518889112e1c52a1ad4eb054250d2ad0d2fb1079567e404885cab3b14fc3a6559b841e072aaccc3db0731565e838849f20dd565632e94f6ab270e9c92688bd2b23204421b558f82a2529aac6c3a71131562e19393152b134c041b055878e421c14ac2c2ab0d95560e1438360ab0308641a3557f8b8e0a0433d52458cba1bb42eb92450e8155f62c9837b085555aeab588bcaaf714f426c557983821944128485790ae21eaa70d4e1117555de2eb858f2ae61c52abac5d70b1955ce42b8896aae30514ab7c0d3033155b615780fb05c955ae437867aaad3121c8da544f8ca2513a922d2450cf1559e29a87308e771cec66b5565aaca149c29a8acaaacb2b042978ad6aa1f03b407586ca885b04eca8744278c22187c2134425885a185c21255638b5e0752ab0c6510b45557e09c8207060a0cfaaaec02701761d72aadc6190c5610a2341c6890d0618b2aacc2d301fd555e1f085f52aae16a22cac3db0c921652aabc5f72aab19142fa55538dce16a2aa8c3d50b720ecaaa7c76b0f820a32a98d53125f954a601e802b033654a40ea87ab0f461d742ec81b0aa27544c3d15547aa8e17daaa6c0672985552e84d9162aa93019caa3c0630a01551600281d2aa8719c41338752aa8305140cc553f8ef2023aa98d3a30a9e54c4a16c145285a54caa98d53122b245842a89164aa7b0f541db553b8c22187c214553989e2139c55d55378cae51d2a9ac065033154ce0a28506aa63153ca97c673250554b68e387e706c554ae33b9168aa5300ac2e785c925b5549e033805f08e949263199248aa4b0f0c3b65523a37a49c4a90c6332a3f1b6c394551d85da042ca598fbcaa371c2433781e90b81546630b862b04a1545e32a9480aa2b105c20f862c863b07e4015803b024a1dba18ac31d0d7e0c523b9c8670ee516562ca8392aa271eac0ea54e78186539a3cac7950219544607786caaa1f132c08b550d861a1b2aa85c59d0729542604080aaaa0f1eac3d155058f521e32a81c7770f01540603680a6a9ff16641ca54fd80ee030c05552c3a2e6471c96154fb8fd2) (ReplayFast.packedGroup 6 0x5844ad957178c625c5cb8dc7d92e0d5c6695a922cae2f06b410c95b4ae2b1ca445391c70df248b430388b4ae27229c30396f2ae23087c325862cae1f05443a287430c0e181435392c6ae1b45bc3fe951aab7f121cadf570b8e721cdc30886b10e9d223e39c8617111d5c263de88b2a5d311a4974570785465602b82c3250de61c52b7ec6272df9593e09f964eabcf1bb4af352bb8a4e4aea9eac6f127a9503e29a940ea8b31bfca2c5349808e4d22439c63510e5470e37c91c2abdb0d44af654138db2504ab52c6ed2d49564e3329592aaaf0854aab554787c2551aa79c60329e552b637f94aca6bf11f49af537d8dba4df2449c20311255c0e32e8746ac83191cb7a556382565902a3bc57f28ed4ef60fa9562a77714bc9dd457d8dde4ef20d1c57d03455b961ec8504942f193c50b5681819a5b92b30c20f2d01071e10781c6a9030d54a40565b828a596ab25c1352cc156ae2b2964aa3eb15ac8fa54bf83de52fa423c631108d556609f95589123198c44855018c8a56aaa7fc3db29fd533e0579500a97b082ca5e54718272533a9e0c6f52781221e319947090ff1bd444347878dea21fa08cc03902310f3e1e78786ae030f64afe541f8dce507ab7fc3d1267148661e79218a40700cc90151c3a38648b28c1c579230649aab7ed511010e056ab7dc17d1d995b2e15796caadf31f8441f8512adef0c9c38a55b38daa56ca952c09d0afe0fcc451842b0c5a055c0ac838d254951e61499478adeb0d5c39c56f3a38e0d1a9eec5eb27b957b637381c110da57b41118221004a0abc07d82e8ade30d5c8ec56eface216fab76d241069953c62fd860129e15bae38485c4add30f84284529ba2de07a494d52cf84224b3ab73c393003a027ab72c20b04820a72b71c3df0d1e5b8610985f8ad230e44b488394adbf0f24060875cadbb0f7428256db8ca61cd2b40c3db2d015b6601d81270ed9517e0e1945f03895b5e03380610cd60a72001c003014d5b5606493a6838f16740e356d38c961a52b68d36d0bdd5b3e308862104a135261098d48ad9b021c042862cad970ab401256c980460712b63c0c908dd5b16324862cad871c0c98354138a72504ab60c3e508195afe27885350e2e1a9c25456bda48e19f2b5dc5830b021b1435d84d92d730f441d9427d8e4219c43a686bb0c5909d613e862104e95ade39b87390dca103ab5ac8c10e895ace45c919f28715ac62908523090e152a902cee3240a3a1ab57d2fb0b255ab691f91af0ac15aae06293a6ac6f58dca4e8522ad53121c2a1851ca7d71bec27493eaad4f1924109868f2532108ab52c6cf1169450e77891510866450ab51c6670b7d5a868b9924c91330e9c2e58898ad3f134c08b48358ede20d427c569d8eee59a2b4dc6450b455a6601083b0aa2303c4a88569788125a4e0369692ad2b018c02f8198ad2702bc04756918c9e168ab47c19b03a55a3601683c50edd5a2e1ee8068ad130f4c03456878ad20662b42c67308d94d4e1e98145098a4d4a977c06f01764bbcb365683819202aab23c1450a1109661f09646849f093c30c8258ac8f0514b2356818b3a17d2b3fc3d1076159f60a38340acf7051cb2e567987b60e52b3bc0c5015559d60a3967387c214123fec3d50761169e2d387fca8ef0aaca3b567186da0f3c1c8566f87b21402b36c0bb080e023ab35c0bb0812023ab34c06f011d599ea878116accb0c2c18886caacc70f4c1d8566181c2045a17dc30305f61b2ab2fc7050ea1597610a8342acb70f742b58506aa4b00fca925659801a004c03442d58016004403442c785aa0b1c36556578816023ab2ac05d00c214228fac3dd23e9594e1b78392aca308542fa564f81fe0b2416b86ca80f701ec03e862cac9b1324b24564b87ba04ec2648500aa170f6ca8555f1840657c2affc64b2bfd592609d949cac8f00bc0658068ac8b1b3c39452c384324b0aa8bc6f906464b443a052ed86a6545a975c371072d09ae13592eaa5bf4b7c66552eba5d614d4976426b8a5e4baa12fc25f04d618b2b21c0cf082e01f404f564181b60af407c45b987aa16e499c563f8b360baab1ec13b0992045ab1dc19b007a4f62b1cc06100be0e5401181c6ac6f133c0768116ac6b03a491551cb80c2472ab19c1ef033606cab18c215041a168ab17c47508de4f9e324842aa3af0f3c9f34d4981aa475a6a1cd430b5e3522b16c4b71ad136de6db835f1b8958ae021804529f120de23e8836ac5353446e254178caa1ad4a0b562780a6013c284562587ba1422b11c86f107936f62c08dbd070a30a4985c5c9184536f62eb85cb070a30826d2cdbd26163692b10c033005e095ab0fc06f011953b62bf858529d958760a08508a9a3351c15e8d9ca5b30ceca6883409b7b07ec0fa8d9a9b63066c96c4da99b5236f40f88db09b5307fc0fa8da8ac37352425b8d3aac3301940338342a48b18c4922561796ca2d7c2e48b6aac2b2d742e58b62ac270c9c5804dff8afe160410a85f500ca0d0a66bc57f0b0a37fa667cccf199a175c66b4ccf8b9617346675611a38e1f0a6c4c58b1b11583e09c960d8d761b142c085830766137ab05ce292c1338643888dd2ac0f0f842fa5605ac0a155c2aa8e10ac0b38242a98e06ac0715fc2c2820f038d4e4631d8385272158066fc84a11c3157fe14d8696abfb15fc2c18394abf7386470685571b2d)))) (q (q (ReplayFast.packedGroup 6 0x610e32785a0b08300a401684aeaf5317343778714aeff15fcbd4941f0ca219c410f977eb07f49ec45b583dab1e1f84c1dc83f276160e60508438b06f197c33d5835843245dabefc5792fbd60ce8e391b0b0631ec43af582f85625ceac16c15125f260ae92094a6856b008401182b4b053089c1128024b04f110cb605825854a4c5437f91cc8ceb0e1436e857707ce14b431a92fb100e21d492186750819608e1fc83f72d9600940dc82e2b0430aac17153dd8dce4f72c0fc4e9074e4442bcec1510fc220fcbce581d8c7a4bec3dc981b04660dec0458424b03718f42c65819a62a5054b7b581786a20274aad927cb02b05e417b5813ab3e093ac08c33701fa04440a4580f8c861b4c0d683852b66216c2c956318af2198c43a489391260b82a52c4870d9548263319262849f14b4a52409986a21b9ca0f830d038251b49e5963107b6093c04c9208b01b05e41b155ef80460e34af7580b85660092702c6d31c09602610c8231265656cabaad75524b1601ea8d8cbe889318c42bb865f07d619e42898449107a1dac97d88750f5220ac2c7576f8da65dbac01d261233e476aab9c6d330060b0424f84a32ae61c72c01c6d330055fc632f97f0b00b0b0438e84a12d81600e3e487cb25f62284423849b0e3960061c28846afff052cae157fd872a1092bfdc70903d20c6aba6d51b2e9a45babfcc65329015fdea8d8aeaa29f453c2038e6cafeb0dec07a84ae9c0b1bc470257f380c617e2abbc6370b1e217c42287bd10fa08c4303867aa62f18dc0d685d72aee163c3549316afe3110c33c48578cbe175c31883850886211c42b8678afdf087c93e5589ab125c1abf6d4e702e15faebee87dd0a265fa6304888aafcf17c485f57e582a25f02befc6fb11154c463ee9311245955d604e8f2f2ae95c8e1569722afb319b438085c0ab63038c07f5435afb20d8414582a30da65f7a988d7d906c20a2cbf086f305461b4c30595b10d5e50d43e688970f964c42bf1c0f705815f8615186d32fb250e41b087dd05165f7e3e387cf10b256cc988c2c101ee4c42beec83b1082222c8cc860b069d5f6e151832d0da61bccbec836302f20bdc3e687d3233e1f14450922d05821c5c24b95b0afb31bcc151832d0fd61fa4adc919f0c1648b2adcc6d32b714c4637996f72a524c42bebc3d907214be629692f8afab0decb9357d387d611ec0a892c689d70e9c2758890af9f57b4be74f8d8a7e5cba797c351032a03f4bc84f2b9f1a3cac79757d187d6144aabac6570c4254ecaba9621037e478ab91c2212e452476143891caf9f15fc328941f2efe5ea2be6c21908fa5f2e0a883eb258d5f26143958aaf8f0a1c1b257c5aa5a50e2be1c22503ca069ab7cc2192df15f0629692f92f7320ec420888b23325ee2bdfc841233250e2bded6fd2a2218b4113815aaf775d6c0ad57b98c1646c2ab9d573108d5ede0ad80e302ed5ed6338835b22d55e0e2bb82a52f055be623e81510a5a0f9cb7c9176af6707342e04401880219f2bd8c53f2bd55ebeaa997a70b455eb6a0f830d28ee0dc4bd354578de2515abd5c45f07295ea6a0f830d2f4f0f6c1c857a58042056abd1c17d06cd51b6373946caf43078ca63579983ca5e628fbc64923ed5e7e209822f06c15e76bc78c72af374cdc13c57818a5a5e02a44c6f329115e663839302af2f033404f579585c20b9410586e703895e4e2748ca0adf7190c43a50cd8372095a1b7c36f07f53e36797849f0946433276acf9702fa3b52796cf8d203d3cae795849b1e593e36b7d8f8caf2302740bb578f88fa0fac28a52858cbe4a12bc6c05f00ba0d02bc5c5cd0cf55d5ebab8b7106462f5ababc3272ead5e26685978799ea172c68057858bae341279cc4a31e71108620c84210c595e0636e83852f024be2abbc6312aed540ea8194ceaf071bcca6c925e9e533ca48605781ab42164abbfc36f0c595df6308977b8c3e108abbcc36f072d42fe10883409e533ca4251849f217642fcbbbc3d907295dd60bb80cd267d5dce0de8024aee30dbc1c8576f8de213a438b5763aec62dcc1918bd8aedb050407f576b808e0ebc012576980ce14129c1c50506264e0aba8c5cd2ea15d9e2e48d08aecb04ec08b50dd8b9a33c2867c66f03ca069cacd85c09e5f437479784a1219d5d8e196832716195d8606a829c84ff09dc950827eaebf18dc119575d884a10a401a925caeb70074248575988fa2222babc32d1615462e2d1918b0b515d56adb8712aea70d0417353eb8da64faaaf7c5a92bde070aba8d25924c621e2ba7c5d70c624bec3dc886f108e08cc2038680ae9b08541ea85f8ae97192c34b5749855606e4b9d574783d25c3418f831700425d1609c8116ae8707a4384951b062e171c1908714ae8315049d1573f8cd60a4c325869304a2171c0d49730ae7b1be48b991c70e82181c916573b844a078c0d35739aa3645bc1ea9737a57247fc2915735a65e229c8e391730dae18e49e2834b0d525cce3038740ae6318e436b858ea4bf175cb7b42af8d920abc92f8524ae5f5ca44db851f0a42123cb96c3f900495cae0f381a6ae5312341fb851cae4f0fcc04e865708555bde37996f6ae4b00cc02c803100ae0d0417057238372069a8f1c46523c55c861fb83f9136e009407d8172ae335c6439454e18bae53842de556b8cba18c42de85d72ad55c7e0d697072e3b) (q (ReplayFast.packedGroup 6 0x5c7c65157cd8cd224ec3248721110237a4b09833b1ba2374c36990c72f9a11f40a88fe102ca5b348728f3102b6128c24f802121a253648708bbb07b25f6e9cc8394af9b584c5a08ba70546614cbed87dd069137a63249481303e32ac62997cd15ad2b462a1928c927763641f986d32d522b44440893b2c2637a48ce4ad195a26362c6dc7050e9d4e26991852f2711636644098d0b1af274c4ea919d265e2b04af68ca2b0ab0cb423d86f12ede225c6f5d19f0546379621c888892770fccb5486490cd21c843698de52c2637a4997872b30e22a0449e893b254a2ed26f4c8ad30c62164bb78b9a9bcb0fccb5486490cd21c84382835b2972379444b919f250e5914300834b068e052c14f8f6f3195379627083f330aa47e45d08de908c237946f55855956a615453558d5b0c62e9ac69c47d0a5e535ac68c6d331a21cac2979871174d6346453986323b62e9ac66c4e921d52b461f996a90da66334568981f156a2a04c67c47b23a5607e1a897f295a30fccb5484e10c9219a4390870505560d6c7b7974729722234c65815902ae4944a9b8ab5154e607c56858cd8da6467445391c70c9219a439098cd30c624ec369919d114e471c10c9863069624f40a598cab19b0fcc32486690e421c14155835b1ede52e4c65814b02b2055c928862d042e0d2ac65c3f3236a4a9cc14c48d091e60a431654b980b600d401780552c5e52e2c64c85910421b4c2558717066203e2c63c6d330b960869209466b0074674393863f15295fce14997eeaf070404bc157eb87ae0e6297cc47d24c24a1c97c851323ba304abc1c32124214e4e293939328e95dfebf59438aeab149c9c9946695cb2b742e58ae4aea306240b856f1ad9a056aaefc44b2bbe51d298bc32d262d21b610f886caaef5ba41f097f2a9b30a9437994d928d151d62939362a6230aac07e833705c94a6e33685be981b1bc4a6c8e0492d7149c4b5936892db1954a0b947492d7600c425444997fa11f4988870508921b8c32697b506b65bc454a8637043225ac606977f2ea125ae10c82870c6e546c8b785c72ce216a40d498092b6a2c543db82ab10b24a6c7028bee889311f4988896b12da1c843698c0b0bae18c4338957709ee2f840a8865f276220f442092fb10de4664423867b294e126c144828b089155de60585d70da65e0c54a82872aee5d540d481ad181a2c54ba686e506aa6082bc1c6310bae11f43698655282e0d5c10f862d07c65e0c286883d10764bec41088590b1e12ac38e81a901ea0c8419682e116295e0e2eb92ed162a0a8c1969572aeff0fac5f053118da62df4be483272f064c4454a8c0b2efe2c52bf2c3d907315d5632d85cd0dde5d52bf0d7e52df22a02ba8c5790cb65d429c5c53309e21b4cc0085d727164bec353889d0e255f06bed97e0a86b1bcc0a897c0a62350d498857c188fa5f02bf2c47d0da60a9437997e4b17318d4c5c88b6a6d713c4293936b28cd5ebe01a80330b510d9e0c98366aee75dccbd7538b8da60e149c59800aeff1c84bbf48a191421d94c62c19306c5630e9b498c190e222dab09c32d2c2562fec1f8854a8d31bcca34537d88fa4df2c5ed619276962ee043934102b562e6b119284b16f06a416158b5891e46d2c59c463283562c6c3898afb0c61caaa2bc47b28ad62b615593ca81330a0404c571dae3a529ac55c46331531924c53c3f30851629645398a3a38e5c1ac50d83103a5627e389849b0b196276089848b01e5626e2f2951aa8ff15e4a3f51b7a36e168abfac4e91c0a51b6c3f84a883830704aa997f528d962661d191f2b12f4884a0258958a7214bc60457ab88525eac21551d3854a1bfc8e791d10e510abe15786230d950ca615286d9065120d61e6883487030e048e942af855a0abac49c1e9197d4f2e1a893caa5b75b2c36551d388a2103222ac6d908f65f7a21cc60b0d560d1a046c08d050e5c1c9428b32811b023415182a716660f9422a408d868e181c306821b08aa10e4046802900560b0a21cc60d0c0e00fc01c89ab088610e222ac92512522ccc22192850516624a194c47b23a5023696d836106ca19f422a83290656114404652db85120a2cc4984510cee490c96d832b011b1db43ae87790eae02341be8412a5b70d8c15f818b25b5624e206841106fa0234c48c7570ee9623e0d4828104a5623625f85b50202073418f58878796621ac45c52f28cd62262978510b10f02ecc27808e9f0705e47c1588587961db2c41c6b70a4562061c296c0a9271bfca49587f8b8e0dec2d0587d8646611ac3dc12b095561e63f89877a56a4672c3ac3e510e961ce0bf8ef4aa0b541407c5871b0e2618c3009644b0e31b6419386f3054a48b4c3187dd2c8a21648e784930e2d61be36c852f30bb617439551d38dfe474ac36c323058161ae3898495108d61a62e3951ab0cf011402385c4b0cb18ac129578b8cb65e2a959d2b30e51618e4598765114e471c45687cf302b0c9c37982a5287260541b158618db218ccc2fc72930bb229c8edd1c724f614bc8ed54d78de6535ac2dccf316d657b46145859a7124d8ac2bc3272edd6156196976eafa311f4be858538de6614aa0ec52f0db25072c29c2a12b716146bda8a88b09f4b7422b584d8cb61734c25c6ef0b656126a5694df2edd611e8ce92712b05611632885a49d8f05f4763445588aa02dc33e86050821) (ReplayFast.packedGroup 6 0x1bb43a188b9233e5f543399639262e5fe4bc8563987e6195cb93809d174252e41eb8475009a0a4410f825324fa0d44b1c838d037626dabeac6d312761c2c1848487260a1bb48da96bb2ff25f54adc8b52afab0c2424386d312761c2c98286ed236a1d0c45c919f2faa5fce1ab97f2afab5fe4be6c14b2f2356e4be656bb8e8622e4943919f02960fcc98b972717420f5cafe963f232a3382b1fc7230cd647e298bc7431172467c3f887db15ad4c169828ce32c7e33a432997f90e724e6498b8b58ac7f28248da815902ae2834928814b0e4618cc9e29645053e0a8c45788a70d962d6497d91c70dce1fc466a8ad92faa211aaf7c73927320d5c66a971f15b14c1639191b5029658fc5ac832d0546529c3ee87c7057e06a416080f5238e1f9c8cc88b30c9228240ac8157141a49441b1836103120a049828ce92bde2b641ab9790abdf2d64b8f8cd50cd61b8caf786caa60b28245068723233a4cbc56c8cd5013a4c14952563faff251dc6748cd5265e229c8e387f1303e2b62184c3092c7e5aecadc97f90ca64e6439c8b4f06ae55ac1438a6aa62f33541ab931715b158feb1f96bb2f420c22adcc6ed2b715f763ee98eeaf431bb436997a108fa5f7415198f1a9e61abc445919931df22ecadd57dd8e3e2d4c33581510e86466c28a88b907c6467c4b697cd8fe229aabd0c6ed168256e619682a32e2256e4a79c60b29e55c4645d94a2ad7758fc49d8cad12765aec5ac56f18fba529aaf7cb5914122834329871f0d721b1c15882b30e6a49741ab862d15b2089cb8f80252bde3352b5dc151294e1f8441f978f18a958febfc83098b720c229c4c6ed268f197445a45b9927616e46558ce918a64bd60a88f6fa3364ec22dcc6d30c6616e44e9c65d2d490c2649d830925e916e6656938918a90c262dc96bb127615247b783f50c46187c315862713a619243859125220e0d6404e82930d2e094c349933b04f20c24b1f81e3268d5aee49d85b90a9219ac7128e272e220d648835515a20243d4a00c4a11e694f7632088b48b7324ec2dc92f599c6329ca008ce0812301b405780909edf2834502940113a937ce33597109aab0f642844bb78d6e138a244c4dd09b612241d94a01a0a643941af90b48b7324ec4e98a010a920fd4311861f0c56189c32485b9066e2edc1808df305561c2c26e84db0916011c92e973b059a06f488083cf2de12ede155870b1ede09fc87881e305a24d1a2dcc6230c3e18ac32482ab0e162edc6aa96bb0d2e1a4c999933b2dd209e408880fd028a078c2dc951506ee138a6aac2ab176e0fd430f862b0c921c2c6aa869726664cec13c830f2f4135561558bb707ea0fc430f86490e160a5414b82610636010c089811124ba056c034973b08c24f7434896790b8e47c426c86b722c25bc416c8d5502a232ac97a8ca2ade3441424d90f4976f0fd430f862b0e163dbc13f831903c6044c92e4a019276152433589d30c922edc50083371be737cc2844a018cd61924155912514025aec34b869308c25ba4031811101fa0514bfd8dbf0bea1b9ca8a82e505ce059cb30842aaa2b05c47139514ad7719ac324870b052a0a5c130831b008604440348df3add211843484a018cd61c2c99a826d0d260c6c08896e893a72824500940113a5355678884a11fe12ede49d8bb70a9245825dbc93b176e19ac324870b0a9252e48738d550602137426d86c30d8a122c244900f0c5a0ecc11282272ed53556891849f1e7a0b3c8784bb7864219ac32482ab12761c2c5db85492d7637ccb788e23093e35540b28de2ade318b4b66826d02b603a418d4df38e160c646f981132de12ede38883210cd619241558549297244945db96bb1c4e18b2b5dc5830afe5aecb05967908452ede33586490e160894113933504da1a5c349831b08c2119c021811100d24d142f484d9073648645db81511ffe126c7f84bb7995a5314652493b976e2204c77893b2fba1384be68dc931ae505cc6a4dc9ac260cec369847b09d21bc4bb78dc9112e536444482a316015f7627096130676374487084e9166e2e6cbee8c8692772edc49d8b53065a63bc64198f131e7225cbb758f1927663bc64186f108f62edc5a986d31bd563bebe698ed87e65aa2c74c7030a861d42bf3c4e922012edebe68bb707e624ecb5488812fce5c9c5d083d72bfa6356390867123f15f9e27086d331ae11ec2748e1729b22a04bf3828721655f9e27085f12fce046c39698d504ce637e82798d99de605f47de58d797365f2455a58d589c2432c890832709d22e6a5dbd7cd07e624ec36997f92d523384641847b23a622045db57dd8de60a84a9095b911594dfe297937f26455f36c6c97cd31aa32ac44097dcb1ab194c39c939906ae637cc6e57cdaff263646558c53127633845028a010da605449d8883b108221648cc87f115ae57b4669925f11022eea6f3c6d331aa635a49dcde72f9a19a456884e1127663a427488810676584c87058eb88c20e52c74cc8727325904c704de7af9a19a456884e1127619243699481190e11ec27486f111022eec19382a502160bdc3e688891bce3724a388d60b1c32cdc63f971f1569637ec7098deb1cf216470258e58a8a4582c71c2192f9563860a8847d27625f2c42082192332529c53557dd82a211f43698c5317764b9c9d886f32fb9637e5938aa72e3e3132c6ecb411582))) (q (ReplayFast.packedGroup 6 0x2b4c31f9346956b1bb436984e12fce2ad2627c6ed0e46121c3858c4f0cba0a1cab593dd189a51dc5ab4c4f99c24f743328c4e98ff370c39e90f106ba370c37683090da631fc54a8ad70c7e22d43328aa698ff370c36983090dda42ec32190bd09c244042748c8719d649b44578c8125f6546cc4d85c7248631fa85ec6d306121bb485d86432b72112439184b3090e1c2c5a88c4d070a43d4b38959907320e5c87c910900c20eec1eb83d9003a0da401f85dd0b96027c87e9101075a397c27b87fb2ab9313666993dd0cca31325a8d47731362d5c9368b50a177304c6e6d3dd0cca2f826e1cdc325f2460c3388dcd0da60c24a26844921761384bf398d7190542ee8ec96a9291211b4bbc86e50676584c85d90c1080642f2a44c7350c2e5aa26e6c6d30612513422491d91b9a2b4415b84e11b926382a26ca9516fa5f24c0c958b181e171c14086470d254be66e1888123072b648c18b4116b1460e1848c15301e476466a4dcd8cd237326efc6e52b0d30d62218c349b87460c6ef86d31b8633a45de92e78a72618c9c64dc3a5ce0cecb098dc325f22b5c5ab8bbb2e0e614c3ee52f98da614e49c69863114e2c04c518a80a5cf4b9c27086d325f24402973c4490da61c0c243854325ce2b5c5dd82190de60c9c152922d0fba1f3c42c82f728d20404ae852e788921c8c36985390c7e4e34c3188af115a229c4598a8125f6201c8e3876504321fc41a3814b053e14941f186230d961b9c5da838525ce5e7ca3752f989d22e6cc318cea8eab1c0c3aa52e786420e143698845104251bc92181a90e220b8407a84b0a4b71384bf38c88a307377c22491830a7244128c1cce92f6a0d6c2a184e1319a321a6efc3090da630546098a95233a229c8e3931516fa112418497b506b6150c27098cd17dd329e3309182994b614c4564ca38cce329a5a0c6e50e6d168e92d88b6838319440e04449889256e42d18ca51946377c5a04ca399460d542d14e1f8b7a4a4cc004ca38892168c6518ca51bbf14b423e86ae9b9b476432394350e6a43d43728385169d329e2f296ef0b41328eadc8b410dca476439a8ca30c8e195465387191581371e15482a70eae1e8c0d74ca5ab720c2458a8355187f0c24adc8b150dca476439a8c0b0c8e19546078a950e330a1cab546af82a2466c28745a388920c2413586d30dda168c35786d306121bb43a1815125f222e2357ccab0c7e22d43328c3e8b470c243768c1317022ff2224c3091b8e112460a8cad0b460d54c168b588b470c2460a91d919aa0e142d187350dca2d641968dde8b47476466a864719c6175c884959921e911263578dc70e32168c4408ca5089214b4b09833b21c932961ab8e1e8e331abc1aa8dc68b471b4c1aa88810676584c2d1847d27321c6429690c9116e3734a44471986122c54605971f06ae2a522d1c64706aa2204b0986d3174e2d0437982a506ae637456086e3262a1f743e388592b660b040d485a30b8e179438c8ca5092e5132357cdc725ce1aba864c63b070a0f9c3348647116e20f497d88072192490a973c6e511024b9aa44c83b176a52245a75435ab320e641eb8690a5cf584c8bdc33b218d11261848449181d43262e395ac9bbf431c87a961907311abe6e387350c8e19544408e1f21920a94379847d0da6377c48786af0f9a1fa48cc9814a1930c24bf08b7c9c3f2e9c56097c9194d371e18486d304d6371c70f8cad30ba33a270fce1f11020c2436998d11776304c65592e72869387e184826b1c3e220436998d1177632ac37982a508fa222c1a887dd262a2b5a6f3cf5122be128489c4dc7861209ac882493b9176477a184d0c92c721bb41848de72c260cec49d86d31b8d43268bd8de7127657bc5ac4dc7abce1d0c45d835d1b8e432424997cd854a222a239c4732f1d58e66f383092b722c028bdc3091bce0cecb0998290da645ecb1c97ccb05312cc27484e121c15f3649d83090da65f345de517b9bce60a4adc917b16ae5e845a05829861224ec5de8ce92f4232b2bacc6650e8145ee1849759174d379e184893b1bce12cc27484e122f5379ebfc982906121b4c6f396398dda58e45cd8c872d770a94a789714ac731bb424391b502965aec3399639262d5d66376830917022eea6f3c93b2ff260a437683090da60d746f78de731a60a94bac88b90e85634ec688bba9bcf5fe41848de7195526c623d89b0b05324ec1848bbd0da65fe4be6d8b119d15e8636998d2a47b18dc91e4de5873645ba4d8d8f3121f467c6f2490da54e60a429145b98e124c0a2a3c161209d0c2618485b931de26c437685470e8622ec45c8859233e3814adc85c72a362d442e68b532f420fccadc890f121a194c38f866b319625b4be645b9b1de0c2449d85b8abdf194caf758efaff2151ac2ad04f1f7a05e47fd454792760c2427085472fab16e44d884e90a9645824d8d5b9166d16e63698c8930aa2d622a3c3092faa151c2dc95eb029626c255acc83190e2ad432e93dc93631bb42709161262e13a4ba489b113665cba2dcc3090b7133ae643919d156916e649d854a8a8f24ec2a385b919d6329c6708de982a21f6a675d81f0dda1b4c8b287432aca22e46758de8afab24ec18484e1191233a4274910112761b4c1a88ad9233a086445391c723b60d2c656979182964c161f996b086130c24243870b12761b4c8da814b260a) (q (ReplayFast.packedGroup 6 0x15cac66c6652c7163261cd8436b16b025c1fa8428b0ff193c92e987f004952b6a568c8eb15f1c1c26e587f871a108aaddc6d32b7532266448ad09c2f19143738e16adf7216436985772df561e60a59438b0d753c445a585d81ea0b82b7dd6fb1115518e2c09462af735ee4399585388f6222ac14c6f309d24a5abeac0132fa95dfe15281512efd60663258692a9970f7ca65580fa7120d1aaf7d31527134ad439752bf8cce4e228c3d5ef2761180e8c385fd0c064afc393580b8da60e1442358058c3e09e2c01c6b70c2e148a49dd4ad0c1e24eabd9c66d0e025ecac00c11d0a0662d2bfac7c7057d52e632494b8afcf199c61f57e1aed61712beac04f01fd0e262308389084551162bb9445280952c6a5888acaf83142426f5463890e518abdcc6b70a395e7e3589306aee708648e1419187ca19e40c88436981f0fac607573faa1e0472a3dd19f250e51ec1a35407a80e225ab9dd4fd2daa10a29c4c64527115cb60a591b499071c0433698670e460fcc32b9727283652e49528c82adf71b4c2eb986aaddf0864a6492b5068d211e2eb95bd108d58e610c93cd87ca5bea8e6c6d327991826152847d02a257bc28a860d0c1247348d851879112222c45c88ad230d57be15297b8981b1b4c23d8c0caba316042f78e28ab7711ecbfa55ad90b60b0aaaec2a3043206b41a69611058552263338709187d51de274847b0da6208442c84ad30fe3812a26c15f085109ee315827aa7bb471c42a53d59172467cb8353898bca1a4a9a3c66b0e461924c655317941645c26e4c1510a5e45dc3f09199107e22cc6e445a18c8a168297cc64b04a54b9e1c68378a4b75ca4b96851ca41345cc8e395baa3bb05641fc8524a183078c13f50bb8b9621fa6ecc579241116d633085b49b934774c444cd5987e20ea666cc3f115932962eb8ccc99070f5c8eb936c987f1bc4274847b0c1e216425c81911c09303e1d393d497370a8ca22951e96a34884c454b3782e605dc03c815a86fb304c629844319c10c2661f8b14811b02342708c0f2faa02342708c0f1102584c6e48b9b06fa0c245f78c0f166e2d441148cd52f82320a5a8c6d3190e2d448bf843919493356b20837c96a31b4c3ee919910b222ccbb7917f190d023697c808d181e584c224c33b06ba432a046c08d06fa0d5c2244b4f8562602a224c37d0caa1ce2046d0c10892335460786d3169e56e41518ce919c614e49c6863f115e22b445388b3278a4bec403881110de1f1c8e38765029a053c0464b4f96ae2d645a9863f2711112666a870b0892121c607837d0e461b4c325866b05261a5c349843f0b8e2d3c19695b9054633a429c938d0c7e22bc45688070f8e2164c028c54969f2d5c5ac8539271a18fc4578b5125f6490c5a74cd5981e0c2460a95b91629303e60792ed06f9303e607837d06a233546e6c35d21e133566078dcd09c20df41a886d319aa376488084e9190e62bc5cd4dd989c20c2436993470a72321c23d84e91bb253626e6cc0f156a112266ac3090da62df4c588c1299a761c43954c0f86fa4bb41be835111020c243698c0f09c2496c88086ed09d2321c5f785390c7e5192607c37d06a222042248723090e1c2ca3b86d306120df4607870b0892121c8788cd3070a43d4b38959907320f6426f83011b99334e3698cd319aa14e4a264c0f982a302c60986ed265e18e445a88af0cba4bec607909b843e5cfa6efd4171bbd373688091090e22431a6e1c62b07ee0fe4b1080249913187c6404c3f96a6110c5934bbd8e06150c9474ab5b1d247ec56847b3a5861eca504c6470e650df65048bbd156a0df41aa83092b72086458a8643189e2c9a5decab506fa0d54adc8a6a94132ad41be8355187e0c2456c8c1516b2603c9cc8cd486fb0df49738c3f0612370c61f837d06ba4b9c18486d3177a1bb45049122977b19045de82192e310df655a837d06b1282e95a87f0941314e46e68a94940f19949ee437d987e2824270837d190e33a423d84e90de2528c98b91211176183c42c84b9097638141cd817f22de3bcc66d827121350df65048c3f056e0c2436990bb3006522445688a7104245cc8e394a3141630545038c8904321fc41a3814d08f613a4378814f054e0df4c6450bb86121b4c29c8c15152a1bb485d4a09956a0d6461f86d31412052c98b8ad930f233a298bc6ed262d522654a8ad715b2513631f948e9b87304c6748c53189b08643218c4e9413112424382ab156a1c8c38592a70d960b746e182db187e5ac41fc83f728ee0c24b9d8a09294622f445c92fb250e313454a918115ad313637683090da642ec6269243233a171c2e5951b19b528265068a09004930fe4408c3f0892460c2708ab506b237249cc98e0987f220455a8355187e4b9e18486d3152a2b5c9738a80987f220497c8ab506aa30fa1bec78509520df43ab5347a89a2df270bd7af2ee530fe27083090da64d1c23d84e922be385c61f9825289b14e45dd534784322fbc6438b9b0c865c6297cc4492307150c9d1433da33e10e419e50c1889242f62a197b49b87044c0794ceb89c60f4c99c4c81890e150c2924c3f96fa2fbc23d9824956b370cadc8ab5187e2d045354c3f9b86086455a8c3f0c86313cadc8b2716822ad263fc03300620ba2627c66507ca53da55acdc30e7a112418486d32b7243c463f8ab506ba1bb46278a9515ae) (ReplayFast.packedGroup 6 0x1eacb6f4c5d8dce1b9462e8cfd191a22045e24c8d8dca1b9c2248cf898bb1b943738c5d196a4ebc67c4c5d8dce1b9467c86ed0e8622e48cf88bb10b2183c50d8a1d08922f1462e8c8d0a7a4854b97814b2e921fc45704c5d8dce1b9467c86b90d6211ec274945709725dbc0808c5d06420c6a62ec1e919de0e9c62e597388922f129d7c47d0dda317433283eb0e7e22e493093aead435a8444a597188922dfacb7c449178d65b624093aeb2d717342e48cf8b2d314fcc3c422d845a104acb3c44107ca4eb2a08c1932821568645b95a129516596a3a927b1092658e2939368830302840808180a7ef14d436c84f10dda4fdacb0d57523f1657e29f9164a37f064c8df544b865a494a6bec64b1af9494e98f94a290a3034414e438f90a2494ca258745107e1a742fd838eb2bb006408b595b80fe056acacc32d06c1655e2198fb8b2ab118c21259539df605f47e25951865a1b5438a594f89da45f297fc44125fd1c9e22586330ab222a4393594d8e8a4eec45c594b8cba1d12ca4c3f31901501e36986330a5e501c7024db183de36c2ca3d0b31e4e12848565945a076413c2508f1ab287033414e5941a4860e14c09593f957e56fc566593d8b8e169295fc48126c146de32292bf0bca46dac81c649320561dec3b9314aaf3087c14983512af157c61f38874a47748ecaf885c0b2771b3ca3488973273467c94391932459544e0f7951287130fc41c455d18afe5742a37c6dd28dd47e639191f8a3ef1c8c8fb54b9a64e52e2a31c72328c552a636e94a88b6b1bd42da517f8db245fa4b6c71f12d9490e36e9242ae570ac4b95548b8c7a522a9edc3e127b50ae636a82b8ac7700acb1d593780be17e2c9ac6490d2564ce31d94d6b26314fcc9787332f721ac430f959cb25f14fc3088617325b5674c95c6bd0a394a362a0928cb25314e419459278a5e14e460151f387ca110c32f843b086e028c05291f2adeb1954b7a577f88fa14bcbbf529b8e024a6ac92c46308521094a9d83f12cf25792c91c66b2bc964661f986532f71640e2318696b1ff192434896a70d2d62c62a0870323f561e623198d10ada0654c7f5871887e10a2c31c46331a215b4bbd8e2aabdf1904af758498a7e4ffabfac5fd2a3d5f260858fbaa3f71d348fd8750a2f701948bd57a18cd25792434c70110d24a6a5aec5cd0b962d72addc70119a956de1aa8b40897b00fc01d84bcab4f208442c95ba91432284a0255738c9a5ebaa6bc38529ad3d1624d8f448fb31f641a3555f80ba11ba450c5cb114153661f18dd8a9af1104b6054ad8a6630caa36c63124bf175cae495b7136145ee02e847099a718cc9e249b18cbe112c33c48a1a6ae4c2224bd46d2611112692f9919054a1bcc19389b1092e112448788a10da6618c66994ad18f5334e3698cd2921f1504ad348a188921b4c450808d295a22840469919054a1bcc19389b1092e1124323948127321cccb2086b1251e150459a8ab32e3e31d2224d25f0da662c48bd84490da6535c487517b8892646436998e93162332a224c497064e0bb432387330dca112224bd25f092e1b4c8bd94ad8a7e243e37982a5295a467c487943908f263d28bdd919064e125c8bd86d33162330c62494d90a82612463d54d9a72e32f49f593a318f5125e24b925ea50b18d494251878326158224bd18722f60c9c36998e90de60a9424b94d7136252b4c3c8ca0a9af1b4cc7482ed0a7a0d746508def08f613a4a6c5187a2f663a48c384971995461e8bd86d331d21bccbd08c7308fa461a8bdd17b24bf2284046517b8da60a9492f917b0a7e4e94aaf94aca2f764648bd54ad864e1fa444b836328d20624c81525fb1d20c9c36986f3054a26c4a6b939924be467c487943908f2052cae191b5191e326c61e885717f5497e19386d30fd220a444b836328d2062427285710a7a497ca5654d7864e63a4c8c82ed198a5f24ab98acd056e0cec1ab90c6a7874f0c3954497864e1b4c15282ed30e2535ca3d90e5220a225c24b833aaae72b349768b4c91430c9c4509916a4bf497c64d49b18da626c28bdc2ed064e45ec9cc82a506ae0d5419d90e52fea5f245618a690bae55cabfaccb1158e5fd45a3517b8e6e1b948bd5921a5e61c9ac8fc2932da564763238738a90f467c9309486b2370a4c34a59198de61b4c304547d8c9619aca3e591789e21b4ca345915af1a47a2c89c43f0d296446225867cb21f18d454f53cd8cca4f32c86c7230b0219bc8fc590b889630aaae3c6950846171cae34947928e15624a1c89712862252c84c43f0ab155fe186957f2af1521ea438514b0eb18fcc3a590788c65402c82c61f08555fd636882a5064a06b4b8397f50fb9640e2728570ae0b1b54b8255c98da257225f1c44b08a62f8ac80c453161d63fe282977b8c92118c1f083d92ef65792c7ec10b18f55c3e41c91a12e1d47ce1ce91f2b1f70c9c17b58f9843e19ac1498276b1ef173444855138336544c0d958e9ae7a0a9437983272fba1f3c17b87e706c605e4a1c91991182528a24bc6d328d2124c24b98e9059e3d42c3cd19f30f2570aaafc14b2abd63d60a5851eb1df13c404658e98da60c9ca34849321c94e9628f85210d6e4e92c70c14102e1637610f8278b1af090c0a38570848715c4b6e8572846f08dc121862cadbf19ec33c96df0e25634e071976c8b87199c2e158d188c6))))) (q (q (q (ReplayFast.packedGroup 6 0x1bdc5c048058ec206cc37286cd100a05447b78c6e900b18e49bf93bb18d222e4ca5476183661adc67a8805244a1d84b608c5130924e0c62356c18ec206cc91286392d8233d2c45c8a929555b060c98c690a6a559ca9888a711621d8ca558c390a86476c62356bb88f6139c9d655c1836618e4366937e8ec306cc91286390d9a4dfcae09225100a33d436686b70d6a1d840c68cc13092635466f8aed0a6a57ba3b0d5c1244a201467a86cd0d6e1d84b5d82a52d8232a4ba098cf18f15b0635b86b530926354b778ad4ad772ee4c248bae8ec306cc31c85350ec157064408cf4aa271724448476188961d84ab3543f8896559c45491baa75b0a9408586ff287d13ae37d84eaa44b1b949d69225198d4eb63728d0b100a33d435b984919ca31bca9881930896150c64e84e109ce454c941904ea44b1b946858cf50dca11f436686b10ce222043a68bd702a20a9430494870dfe212c64e854119ca31bc0c985270896157a402ccf503661b9435888051a1630bc31883850ce231bc22183e5275a331c29688b7244a609a9d6c74d0a86567464e93ad19c944be2e4912eaa0b4f74a37549581aa11c2402d495281a33d40d986e7100a14d4a828c05070a114c89c97eb22ad541629a940511621d8c457880725f6153c31c846d2a0a2f9c22591592376150c5fb5505870a114c92194d72262171c2e483cf2536318a402d495036618e467a9505182214e41c28c51304e197c22183e5100a200c422880b2486171c2e4951319b15416a068cf52a0a14e430e8c04aa0b33d4a4a940d036618e4a828c47180a197c22183e5070a5b044028803108a202c92185c70b9232eca89d8c92535541630e8cf4a92b50340d9863919ea30a46608539292a22bc4038c6929ae187466f54958a7250140d9540d83664e0e62e8151311533e629c9921248533d63728d111a1a06cc35b932f115e229c40391c723b6332467a8cf91862643457a972d0fe133e63188539070a609c6384cf59a1a1b9468881b3265e22bc43786e71a0e17bc2e495c122120d4457a4c5d8a5e625a0d9c1b30dce317467d8cf511022f0a62ec6e7036633e445c928718b933e693b8c5a98bb1b9c0d98c5d0d9a1ad4a64872b19f22b7a67ac1b318ba1b9c3668cf519f6483637c96ba99eb1b9c0d98c5d0d9a61dc56f82ed0d6a33d44538cf90652322c8ed8ab5196533e650c85350a7214bc6688c1b32c232ca67ac6e70366317436686b722fe53a43958c1b19a214bcc248cb298eb19ac8fb4a23b2721fa4c6241b398ba06cc67a808c83bf229c8b994a2836706cc376918f18ba06cc3768b810e86591445c85fb233e48320d9c1df03664e5c67c808d036614fc2a081df0cda31743738a23036633e4046853f0a82077c3368c5d0dce1ac429c852f17fe31d42748c3f115a53245618f2f06a24e0c8804a23944648160a88e13a8ce210441f919911625252511c6cd0d6231d461f88ad0e55287e319956686eb14d4163c193281906ce373996f0dce317435b81b30fd21f9c943917f183e0b1c0a591b523b632da163d287233e46520d9c6e703be06cc1768a1f144616ac62e86b903d245bc1e79505031e062c16397fb32e20dd4197835f1c260b741a8994715c6099c505817b2409384e847910103b213d470942c7856e1adc35a86b30d620b4416390692a26423acb8c2b7218e423416d951320c954163738c5d03be1b3435c836506c60a0419097fb2a0a45fc8ce8729183e2b8c317809d043e0d4412a55058dce31740ef951b0b8e45bc0f4866f14421adc35888ad114e21648ed8e05196e323c269811102264774bf08225305e06d413c82db23e203148144a0b941653220d9c6e718ba0adc87882d105b60b741a890cb20d63cf4571832f06625bbc15382a92a0a06cab90c68b0c5916d601f803d0b692d465a89566a7c74d5c8bf4c57813a195cc924c0f8cd2567230ec6b70d6214fc30e959c83bf5c844408c0f0cd6077a607cc5719f202343738cf119ee17bc2e693e315c60d4488441df98ae33e404686e719e25c8460781df15c64f8e62e864127c5077ec7c864b0526077c349869707be17d2b90cc0f18ae1b9ccb786b129b319c43a74c0f98ae33e40468c5d0dce1ac4a6c996f0ce262c4ace8449177e2ea45c78c0f1739536662e86e706b633c49f186330c7e1904cba8cf6a7c7317437386cd0d6e1ad439488a7238e476c65b93e315c608643f8814b0a46536462f53e3944a0d44cb091050a72307a62bccf9011a31743738c570cc249ac45c9287233e317436693e3241b3174a64917f0dda1b9c36686b7116a46543178633029665f4cb88bff12e225bc54b8c190a3e148cba483510cd60a4c9069720b2fb46d4561981f1961315e35b970f195e315c45c919f250e45fc8ca972d182d65861a8996098af1bb493587410cca315a9f1c52f27c565ee3a09979a46e53a2cbbc6490c962a5acbacc1f303e2b8acb9c4f12577064c95d57838992138267ccc5d19eb33d4458876309e24eda67acc5d0a6a1b343954c5d8dce1b9462e8cfd19f21ac467a55e787ba481a67ac6710e9e0d6ccb94c5d8dce1b9467c86ed18ba023427886cd2bce2f143a188bb117e21643b193090b8e546c67785cd19ea19ac67c808d0dda13c40c994110ac214cc21f929118394ebe36686b10c1e216425d97830e2d3236c2685cd03a6) (q (ReplayFast.packedGroup 6 0x311a357d21f068e199435686af188d111e16f8181036618e436686b7088e339cb8a926d2e6a2ee466c814b2a36171c67c91b51821111e16f81b30d6e111cb9a932f0296229c8b9851f0a7a4a2493b8c38888f1cfc33581810dce1ad435884471862192423183f32bca640c8fb84230426096c1e783db0b8a17d2223c1810e7e19ac16f81b30c721b3429c838519f21cbc2e388af100e111c3068219081a2bd421f991e888f1b340d9818105be18e467c85390e5e22bc45391c70b8e15dc9168bd92a36341c638866330e9060635881b305be426c0c0922519521b3435c932f115e22b4433860f088e150c6288c8508f6474c5dc835b2e8e336433183a70df66232223d09b03020b7c0d9932f114e471c9128ca90d6e5ed45dc98f52871060616f81b3265e22bc40392250c7214d40c08447180a535c623444785be06cc912818113be278c39f8669056e1b343248c47265e22cc3b2819306c60d940fe82810a6a22c43b188a7238e22bc97d855f058e10fc223844d09e61a543b4876f0b8e1e943ea9731066620ac916418185be06cc99788b30eca064c1b282810a6a229c8e388af100e1cfc33482b70d9a1ad435981810a861d544bd814b28720d2c3f8821730a247dc325862d257a0d6c5c1497ba65e22cc3b2819306c60d940fe82810a6a22c43b188af100e4bec33486393292320430b92bd12f625fc5f3855f058e10fc223844d09e61a543b4876f0b8e1e943ea973110565c6419952bd87c6185c31c838519f210342e3991283030b7c0d9932f11661d940c98363064222c43b18535295622bc40388a70c721cfc35b8181029646d45fb94d7187106063cc91c70d721ac4a1c87f117462aec1ad831903024b32912d40d05bd426e39f866905be1ac4ace909b244a311c556889b8a5e226a912c1b305be489493ec52f280a229c93d9322a44b1b340d9873f05be1ac4334959d21364894564509b8d9a06cc39f82df0d6219a4ace86e724fa0d4484d527d921e49f461c8c5727022f9a93ec63926fd489693e8c050a7257bc912527d843219a432484632bca1a5c2e38281303a1f7c98a922591022eba84dc64b213621144569225180a0274c9252258c7214e43974f6f88c615d216fc6e505be344439f86cd1ede331c9128ce5121e220464e8bd70c131bfc304522582a211f4293850f10821e7c8cc911117ae0d6c0c987f1030a2bcc05092cca22311f429381512f7e143a7b7c6e505be344439f86b1251e1b9416f8d11036615dc36686b90d6214fc2a18ce518de3274270847b09ce4eb45eb835b2e8e34140c983a7205e44441db880580c254d23c9c47b100912be23e83850a5a12ba1c4c0d902421e4a16fc6e518de0b7c39f838908c633947b788b9244a4984a3a8cc6a44b3dbc45c919f0e7e0b7c37286b70d6a58fcb9687f115e53dbe372927718dd0e2635b86e505be06cc39f864918de4bd4663972d0d6a58fc579863d0cd647dc11283f3149a293c36686b9268e26dc21483890136058c0b387f10fbe466497d88c12b8e516c14a979517ae200e19b806885bf1b9416f81b3185e200c637480589ce12a2401c63b0aee19941f2926310ea215445e924328b61d042e38bd70dea546c68247618cca0f94a7a42df8dca0b7c10c8af285bf0d4439f86e50526192c16f8cc70c02085c0d9825104aa06a4045876124fa30ba3b0c385302652a216fc6070c021b9439f81b30d6a1acc10c8af32c7e37cc1498c2f05be2f5c37c87612a3206a4a3792bd10a91d86372821906a22bca16fc6e504322bcc1a886e50e7e086457986b5149a293c3598df307ee0fe4ba48025036658fc6178c6f0526180435c951903520b7ca37885522e6493464e89b731391cfe3b081b30dca3dbc401922519ca201461785330e7e31ba402c6e5244a200c67288051ede1d840d986b718de18c48da814b24ee22f445c886f233e26c43f885c915e66434682596189ce3272b60c65d27f5201640187611ede19740d98631100a1b946638ca927f6559a401c80510061b9466392258ec23dbc32e92250365200e3b08f6f0cba06cc4019225a7f64cba405c65d0dee22d2401c7611ede48940d986310dca1b34401880b1a0a658464e86f7249a11ec45e88bb25f6183cb6084bf0972042c24d8bd730d21632b60c6e5249a22ec307847b0dee0e6ccb8849b2d8212eacb8c39b249a22f497d86cd036618c4358858d0b8e4fd2cb0c6e503661b9cadf853d254630bcbbc98c9870a44ea405c5c924d622f497d88672486224461795bf1939200e3b08f6f244a06cc372873f185e56fc64e924d117a219c40195131a09200e3b08f6f244a1b940d9873f185e56fc64e924d117a21bc97d847b07e6197431885770d9a1ac4401837b10160e6c9fa85c70cf2163c33d843f085e108c43a865704562bcab60c10b2d81202e3b0924d1176183c37b86e50dce1ae425f810102162f5cba697fa90071d8492688bd25f606cc7b786310dce1b34358858d0b8e4fd41e791388e7f1974318838508860f94c13880322e6202c935873f086e341437c839b2d8345bc5eb52258cba489445c928703661b949978c6ea44b06cc372926b0e7e1be437b8c6f18c62e4c61c95bf17ce45fc45792fb30d2490a7b7cc69244a229c8b98f6ea44b1b94685932f03653dbe93b876090cb18c4293838507ce22dc229886499eb) (ReplayFast.packedGroup 6 0x11fc6628c5d075d12c6258818103260232258c1b303020ebc2eb8109096211fc66286af0bbb229c93d8559a64631b2258c4b10b8e199caf244b188fe0ebc0d981810b96042465f852f312e4d8c633447f875e06040d985cb0bae042435b8bd51a0611fc23191b50296506c5058aea88ff06cc1d786390302172c0848bd519ba559c4588763115a2164410853531de3abc2eb8d030c9228d451c83f30bba176c15b86cd0ab210fc05f842306f65afc25484b1025e11fc9a64eaf8d6e46d40c081b30212172c5ea83af0c723abc66e98ef0a6a502cab34eaf830206cc2eb81090b962f54681864907e656fc231973b111a10a4633816702be3abc813843320492f5635885c727ea06040d985d702124a4c5ea52f38de24e525eac5c70892546c5ea52938dce0f3c1f9864908460ebc21f8463036618e40c0808d31de14d49bb9566a3e311245ed43af8d621b940d981810212172c68485d71a1e171c981844903d22f6a168c6e7036618e429c9405115e201cc4083fd070a0b4216bd37f18f90b4689c83cf072e0e648a4801d00c210cc0558ef68153335408480a917f606042248b8703661b9461986392a36171c70293572c8902a60848cd5030211245c381b30dca30cc31c898d1322591445788ad25f621641d781b30c72060436686b90d62546c2e3858d2e6206a4c1780a92ff60c8416882d728021c72054d51b0bd245bc1ea81e90cce044408980692fc20a5c054822704f10ebe0d981090dca335461986390302591445792fb23e230242248b87131a264437386b90d6e30b42eb9731035219bcba6916f2a3607a4c1797fb075e0f542698113004a17e411383f900be084c29293a704f147c666a81090dca30cc0d986af02a2229c93d929299ab06cc66a86390d6219b40c092f3011a4bd4ace866d23e22fb46669644a5eb503466a52f399aa14d40c084f103664af69d9909a99ab06043728449170a0d6c0c086e50d62335404698ef257a25ac60352bd8dca06043588449170a19b435c87552e8d335633691f117f256746038be919aa4ec2949c1092f1e2faa8f8c5410e9942ee04698ef26d116d62da926a8f0f172c3c3509db1d22e2a84bc38522fe4fb4a0950938b964fa26e3d2f322fd324e11a80b9046132362ee81f92e6128c68ac856b20ad279ec748b94938f2f34bf38ba493070dec211475fb1d22f4a2dad293239916460f498f889eb1bb495e42dfb13e5012084c1810dda06cc95e818131d20b7c046873d03661b94358971110b204241ae970f176208745d284e91c0a1cec2e5818d2fce2f3210ec53d2249042627a81810dda1b94b88860f021245bc1cd9395108a06cca8d85c70dce0f3c0f485ab10b263a415b86cd0d72528c38a871311720c841979261233e5fec51884d3043a16d42c8981b21260764a8394be8b6b16ac2bb802d06fe126c24a888b05520a9cb8789eb029e1d7c3d881d9213908761a583490c021834356858d0a2a00b41bf89eb043913d60c086ed0d6e1b9416f808d2e22183c084916f07364e5442281b32a36171c92181e910b263a436686b929461c5438988b906420cbc19884f5233e5fec2da8bf9321a46d4a198abc8b6b171cadf811109a62fa42da8631248a113c2c7963b214116d64c289871306011c2d58c2b0bd24ba48f880ad0ed61db43d8881903b2117484b41098212060437282df011a5c4442c86cd0dda06cc2e5871309ee139491a90bb0afa07cc33085b11c0a21148e685b50e8622e48cf88bd10de1b9c4e390bb0afa07cc33085cb0dda16c42da98e9056e20e44f38c49074608740a6814f191a0d1c15398a0991b16d433098e90dda180410c821b191a4bd210ec34b0fe208741a44a31907231ea4e3c39b036606042e586e5056e1b3435b8a2d17f2271c8da814b18760d2c3f8834907460876300821d1b8e163a516c6b70d6255ea084c1810dca0b7c04697110c1e21140d982b7145a04246124a2d8dca060437687431172467c41c8cbd0d6e0b7c046971110b206cc37386b52b7e46d4649814b09d238143f8873b2f0e58fc57441098dda1d0c45c919f107232f45198a2d146228bc31d9243295217740d4982f2e5e319429e8c4f1926087410d882b09d2515c23d84b902121e8c1d08756a5eb41346618c0718ae2b2a95ed18f265d1cee37685bd2982572216fc18105be477c45d8859322d0b7e16f88b9250e498445d88590302153c376873d036613c484d93092b92172c39d92bd2583149ca42473b8cde19ac39d52bd830206cc42c86ed2612172c2e386cd09e21c5cae486e50d624af4c338c3f0b7e5044299951b031a253c5d28bb1170a0ebc9a39799136d4af6190818109e2153c376873d0dca1ae435a86b10e762f3465e94110a6630948fb933532690b7ea51818185be06cc0c09225a65e277e4538447a38e45cc4bd4181888e060416f853513be2bd41a89104a13718e4ab34cf9ab3e535a4efc44705be06cc31c95670302111c453927b13be33e466449df93be229c8e3943299f351d463849df8302277c61886b72369277e22382df030214d40d9863922e222bc40394d718e108b6306822c8d5f14bca024447830206cc16f86390d9a111c357985f199125ee3a287430c0e4b02357c2df03664cbc35788a722e614bc39f46af85be06cc99788a7238e45cc31c86cd0d5e181c3a2473fa4ee))) (q (ReplayFast.packedGroup 6 0x1d74a5f8285046602dc1b242df85ae042416f865b0cc631b216fc6cd03660604456885905a222bc97d86390dde627c2c68713092a511427b8853011a15f416e83831c0a229c93d886f10ce0b5c08485b305de0b7c33c8559993656fc2ac8cc485bf060437782d1115e219c2d8839b0b6622b442c86cd0e2613940d992fb0afa3234b9888a70f32042435b86b12c7602d406080bf2492326c26f8101030d0b760d9863905a21b3445792fb0b1a0e0cb9888ad10b221bc43383af05ae04240c08c2d0152309c377865b24ae15f438996fb0cf619e417781ef09ee0304b1d42d785a206cc16e83af03660b7431c82d705a204240c086cd0152309c3778853011a200c42a8895114e0b7a429c6ef0a6a2282401c8530302042416b80a9184e1bbc40181b305ba18e4168889317f614f44298991131a5cbc9518beb07c6198c6ec85b304320734b918aa0912722445f5480385ba0b5c168810903666254a0288af114e4bec93d924318124c8c5f542dd85ae0b4408481b30dca30cc921885524f60b7445b8cca85bb0b5c372810903020b440d98c3324864bec44e8e0519421b3416e808d10061b9c1e797e51459200e0c086cd03660b4408486e505ae30cc16e808d24864bec44e8e05194214f4c64447fb17e490a16ed24325f62274278853326121a9c9c842d785a204240c081b30dca1b3435b82d70c560b74449837b05b631f452f8a5b08fe118423391b52c5e02740b1816715ee18f42248f110b1e2f6c0d482e1066a200a23fc89306f60b5c315847e98fb060416e889306f60b6cc77808d03660b5c31586490c7214d4ab388b10ec66424211489385a206040d986cd18fa0234449863929aa559a449c1090dca060463e889305ae0b440d986cd1e22606c10f8af69e2310fcc77808d10ba33763b191869127060463e98ef011a0b7416b862b0c421924168810903661b9c37286cd0d721adc358941b15ee606c42e92fb104a2274984871d0d4e1bbc19084ad1a1203d48da842908460f3c0b388930b8931f616e82d70c56188432482d1021206040d986e50d9a118cadf842918fa3284c818e050476227457b92fb303531f616881b30d9a18e42c68983908a22b499742dd85ae18ac310864905a204240c081b30dca1b344c18ccb13ea18e416e858d108a4bec456889d2ace38140468c7d08c65794214990301365a9c27e81951edd0b7608486e51306332c16b862b0c920b440c081b30d9a0dec66e8f1105b933761bd8ccb19ba4cbc4588763217618ac3248f1188c6108a4c1c2d70c561924168818103661b3481284631e22260c8134f1182121b947888c72a04f18e4a6a86aea04b02347a4d8ef12d53c4608486e503661b9c788863d18ae2bda788c62b1e2220f49d84f1188c6192416881b30d9a4bec4c1858c85af04240d98f491e220b5c9c18c4a85af06cc78886390d9a1b940c0810905a20b5c7a490250aee1b9c9bf84630c92315cc928acd29fa532410c8ed7115e43f4218843510e93c4636686e50366060408482d105ae3d2481286490dce31cc741883d1076216481384e51e223dbc0af99249e231b940848f4918e63a0c41e883b10b2409c66586cd0366060416882d7204a1b9c0a88fff09ca118c324849f324a15d40b48f10a04f4bec37281090d9a06cc0c082d10d6a1acc16b8f49204a296c52f84630c921ae470287130e3a328437786f3064234245ed86670c5a1a5c813858f03525cac92e81132ff5409e31e829315ed409604698ef05ba31cccb28cca9e931ad463a42ddb1de023431c95670a6a22bc45692fb10422164b9893090e3a06a4353832130ba12aa16bc6b518ea0b5a16dc64908c628e216bc6e502120b5c63982d1030206cc3668ccb08fa3a0c41e927b25f6212416e837b1e92118c16d4f49811a3abec77996285bb163430097ca85b71b9408482d718e63a0c41d885905ba0b6a741d3b119950b6e16b82d10212060437286cd1c0a1c4c16d8ca085bb13947b7816d08490b6e08486e514b6297c16e82db0c92060435c86b50d661bbc3798d0917b6199cb95862d24ba62746e3c16708490b5e36681b30302042416886490c724cbc45792fb0b1a0dec51a8463147233742a78673264e0b5c2114cdda65e22b442c88af25f618e4297989f06a21aa4b778acc85af06cc31c82d10d9a4cbc45792fb0b1a0dec21294fd115a216416e83fd0302337437982d699bb18e42c683832e6200ac389871509ee12846468f491d0600e405a92d685af187c0c082d103664cbc45688591c0a229c93d863905ba0b6c08486b90d621a9c3778bd530ce0b5c1f18b97187a312cb95851324ba052cc4e42d78d62187cc3386cd0d724d8c16b8bb32e5649740b3989c97ab319c9b18cbe94730fcc2114a35830206cc99798ef011a14d49d9447f8c92108a1d7cdc724850b460c081b30bae042451a83af08fe30b41688c6c946b06cc0c085cb021228d463383af036606042e5810908fe28d41688c26946b1b9c35886670b8e16fc1e7847f015206cc1d784b1870a14e489c447f83660ebc31c81810b96171c084847f096228d45ea8cbf0cce579404685351472559a62ec62b08452f5651a866b0302171c2588a35075e14bc0d986af147322c43b186492bca1a4404698ef087e158a51ac1b30302175c08483af08fe3314636852f26c606040d985d70212) (q (ReplayFast.packedGroup 6 0x64c9848897113e467c3b18a2da36a15840a5843f0fe2506c557496b85ae1b9462486b1000225ac336818101b606cc3668639187e28b24e3c08d1357333484d496b85ae1b946218c490302036c37886cd09d206cc2e58713112e4a1c99642d78302036c274847b0de200040d986cd0d6e1ac44d589c7011a0b5c84b8aef0c1e216425c87132b920e6c2e3929b184e25acbd08cb8984f303cc248c2095df26ac36681b30c7228b64568728938f13a442949ab8302036c27480010dca26ac516808d15de060404680db0966138461e80db0d9a06cc0c084e905ae12cc37286b10326413ca8e89c7109a309a61ec181011a064c06d818109661384274904f0002036c0c0808d09d211ec3788c27109a0d6c9d74c2781b61b340d9818109d20b5c35b92ff0ac202a421f864907e651348da4aef896613842a2819320965ed42598bb129665f22516c00113561b340d9818101b613a423d85770dca1ac46078a2d275a2ec2516c35b260d26ae36681b30302036c27482d708f61bc400086e50d6e1ac4516808d1356215cae480a9112a61244138cbd097251641cd916f176126ae2748cc3135614fc8c44a2d8d9a06cc0c080db09d20b5c25986f100021b9435b86b10a9e51b466189ab0cda30fc3ee884d25fe02a48da8c8302961fc457740a98dca02a461248998cc622624d5cd0105ae31aa4b5c00119aa3002449cecf1f2205f481040db81b6224c4d580010cd22b440c0890f011a63bc51681b30dca214c4b58bb09357000435880db112606040d986e50d9a28d499788a723b626ac607808d17d763bc1ba40db81b6224c0c08bd588920632516c4490301273e2248bd281b7036c0c081b31126000437289cf146a5d045164a3588922e92516d8ef011a18c44b58c4917621bcc92f49cf8dca036c4498001030206cc35886712b3a2b4404698ef1876536ca3640db800228d430e81810002036c51a88932e8226ae2248b9881b706cc35788ad10b222bc43781810bae18c415b86cd2dee26ac04689b101b526ae44980012e8257045c448a1807a36c2449c8810001214e29a92bc90070e0c2ed858c8e1f19a494840db8a4e13c423e882109520e0c255885926fa18e4357886b2776229c094884b10f649ec9bd94670a1a02fc06d860501f21e2c3ff84590bae19ec1af871c8ab3172c44844f78de60a94193980d31f50b761f5815105ba4f1224ac657247110c63f892b5265d0bbe98a930131890b76356851485af1bc41d3866321250b46060954e8457052cb9c41d789fa1532084c63b248614cc67c40058c9651e2000c10900021b940028ccb03660b5c68782d103021b34639865f10ae0fac61981d7107a3a0a0ebc6310aee4bec43788750b1e19ec33c8281045610fcc0b8af6800b06cc37282d70212000468782d10302001404698ef18e618c44d8844b19ba220a002c0050dca0b5c08480011a1e0b440c095bf194231cc378847b27d638146848895104e51649ca8de517b500160d986e505ae04240008d0f030230cc42b8c72800306cc99782d705a204240c088ad114e22c442c927b0ec6381416e800105de338cc7793b68003060400086a905ba0b4445688591c0a001432f81d70c0e06cc31c86cd301d0b7ea179058800b0b740d9863905a222bc97d8181115a2164702973110de229c08485770cf619e4140843f000a26c404682df0a5e10c4931822b302e64fa218c005036618e4457886f05a219e421f86cd25f616341bd82dd05be060445688590a5e26c40468e0502120f8c211865724b264fa16fc181115e21bc16881b30c7200144d8808d0cf619e406092fb2e6207dc00086f30d4e0b7c16e86cd0b1a0e0c1bd802b115a216470288a70f3249ec41081090aee0adc24a84f72d1a1d743b587970f561ea4401926307d610c442985590e1e12ac1af8185030e036c086455985a20b5c08486e70ab1214e0d9863905a219e421f81091472214c32b993e90a70b4492c45598ab22f52401c1f7045606740d745598cf607dc5d981d931265d3484444f7939e56fc9b189f2800b060400086a705ba0b4445688591c0a2084457886f25f604240d982b70d9a075c24a89ab0c7219ec33c80c12e6207dc2c6838300560ebc3b6881908ae13c4002449589ee61ec38e41d7821206042978535011a30f408495bf1895001631c867b0cf20304b9881f70b1a0e0c01583af2d1a1db43b5878b10321ea422b92590a6a06bc255800501f1000616e81b30c720b4436688af25f616341bf83832e6200ac0c088ad10b221bc45383af021215dc15b989f0e261c5498484f7092a3234a22819f0ab2075c924867901820004401871309ee63bc702889310a656fc4e74001ae62067c646802b00021dac3d49259035d224e38984f724f6214c99189f290a719e4060802b2dbe1dac3ab87a907da06bc11592629007115c4d592d483af22b442c82d103021b34b7b81d68ab3060445688590d9a0b4438998ef05ba3814453927b05ae0bba0ebc2d7115e4bec3dc88b30eca06cc31c82d10d9a16341c182df030222b442c87150e2613dcc4f8495288a181c0eb8321094263bc16e8e05114e49ec08482ef0cbe2e5c08486b90ab23254bfd81e92c963c922acd5bf0cbe18140848c4b02a2144a177c1090ab1075e0d982d12e62067c0c08c8d005618e415b803d05de075c3d687ab0f4a) (ReplayFast.packedGroup 6 0x33fc8b6851f17a20e9c28189fd82163eba4fdc53f0a3a228e35e887f8ce25672436c17b1db121a693b8c6890131b649439193250e2024a648aec90134a1c8cf880916d620be1518346901328fc51e95ed265e33ca3e2d26b24aa21fa373c7c72fb90ed61e883b48d43171c448449d8d461ca2209c6fb0dcd0dde36c971885ef1b649e242dd80021c8c31183f925b50abe0008723090e150c38182af1901094623d81818dee63c204cc09919ca5bd49cc8ad519a218f40c08c1104a25c1c0d6950484a302646728b5506aa5ada0c0c09919ca21b465496f515aa4e64668863d0ca6492cbfc83f326ea20245aa86b72e0e06b48da87df02ce4becabe409986ee06040a5809915aa1fc48cc88b310da32a4440867117722b44642810b0dfe1904128882f30ee1cc4350849c83731af428c874c813306e404c8b54837306040a5886d19520a8c1bb834911022ad43ee8bb9190a1f3c17b409998a227ec4fe886d195206040ab815924a21c8c16e8c11037237cc66f846d0132110cb548881190a140caeb8bb883730d44000861707ee370cc1196cb2e4606e4ba48868830321b465488a307e630440c08b550826285a0c0c8a303022b54b8387dd0f9e0a8c4368ca90c3e0ddc5688c8511022ee417bc10b0dfe0c8c17b418190da32a4451861f06ee2b4464281810db60a8c4368ca907e6187c315861702161bfc19182f70f9a4a1c3e2952129d6337c0d4829328fa094ca658696914721b46548251105e27f44fd852308f2121c6428be515aa2bbc5dc810b0dfe12fc1bb83290a72314460883a70cae336433688a297cb08a450bc6d9142e2b52577c88106ed285e1bb98770301260eb8391a1249921b6628983b04a12026a4086e116a91b9604b842a85bb0d440008251107e27f44fd96db2bda339466886390dae1b9465482dd18a11b96b93837b00020d44b6d8ce513f627f4af68cd10dae27ec4fe95ed19a24bb467283510c7221b40d489830b25104e1a8863f0a721b94209808b18a209444049827000a337a209c5390c7e09444048c27082525b62c0857f0be91b961bd8385283e33421bbc9fd13f60ddc31f86390c8230446688ad50dca57b45aa46e586ee18042fd8ce723862ee416b863919a2026466f82a30db663c437a989b19b10dde6738aef0132337c6738377042e183410c8ad50c960a4c37288a719ce45cc9358cd90cd609444098697087e5cf45dc916f03d20e6c13c983918a11b9610c8ad52a3e31f204ccce70c66197404c8ad509a308641bbd21f06ee1a8ca7743778e821a7490f409999ce02645aa86e52a41026667383771772197431989fd055625b4457886f09a2194418685c7013219ea268c63319ce19cc1bb8bb912da229c8b982ab000219741a88cd10dae22d46f18de124d61bdc66c8c852e9a45bc26897fa92db30f44fe89fb2bda45fc60843778cba1be43a088b9250e54845aa919f262a2b543198351117a21bc916932f042e55fc668425186ee3394458825119be1eee319924e86ef0ddc10c96f515a90dde1bb87e1068d0dde351825119be22c45f28ce7190633941bb87bb0c6e18c431a8ad519a2285c6084377854a2ee41518b5513fa27ec10c834515aa19c41ad8ddf06a625b4ba483771fc51eee458825119be1a8c6418ce505462d543dd92ed15a91eee458825119be1a8c6418ce505462d54000829f0fde1eec14395b506c206a4190835505c5320e3198728984f0f946284be58d52094466f88bf247d09466138ce517ca0d5c325885d043e0a4cbf98251182206a4a5491d919a1309e5f287e1116227f44fd8c27265e3344abc8b5505461b6ca8f834d0e5618fc0a58c11268e14bc6544c2797ca22c46138c7d96aa55e461ed32f19a1309e30088b12a3d2f9656a87e111625c1cac08b550d4646746728bcd8c8e5202577c66518a1127624e84ba86e717142e083730ff928b610a833e938f083c0e2496b9e0605f473f489f9da2408c0be8f9290d3081c96c485380020ba4172820d2851209e7cc817d1dad200e765817d1f111b9e33192328dcb48dc93b8c508b4f1c8ca5242d78d5a1a9c35081b3a9e261acb898728830322045dc40db800200cc01882e68153000402c80330062015cba94001856e1b340d9818101b61bc423d84e905ae000431c852f0d5e511445788ad114e4bec410860f10b249ec40184a909561c5c389837f01ba04ac2e5932308f612e42d383aa8003060406d84e908f61bc400081b30dce1b9436680a910a6171c2eb978710d2209c44a946911022f4a429c6e50302036c37886cd09d21c4c44a8827112e498416b8001252e0544bc78881172902a616b818101b613a423d81b30dca4e6c4298be9113202a2429c0010d621b34372818101b60b5c334928f260e214c274847b0de2640caf285c70e26225441384b90736220413085c508922f341d38b9490a7142c259854485af0b5c4b588530302036c27486f103661b94366889f138e18e484b8be50b961c4cae68896938f31945f485cb2b7a473244fc18101b613a4378800103661b94358866d19aa602c84b8c6b181e023429987f690a7060406d84e9000206cc37286b70d62612404688530cda227c0c98c3f0fba2134516489f8cda61244e348538302000435b9849011a036c27481b310a6036c0c080010d6e612404686e5036613a43788c650b96)))) (q (q (ReplayFast.packedGroup 6 0x37de9ee9706800b02240024ddd87c25ba4031896c9b8b0f846cd4ce78c36184c34986971b7e08546734d9b842625b204ac19319a9022630986b50e65001600280951c51001600280891e2215fc2c08585042a37fc2fa8ce707c2366ca5e86c70d6a47ac6e24d9b842a339c30d86130d2d00162c2857f0112366c19a8ddd038a0b340028f109bbb02246cd83351bba534c6f04ddd811202546ee85810d6a37dcaab8e289bef15fc2c083d92ca238a26eecdb71b6336c4afe4dc5abf615d466a4db7ac02354a6cdc089012a3c44312861319ae37fc85d83591bb902266cd8dbf01123782510c3e112d902267888293144258ac36386b506b2036c173816501f605bc73f80889b3728847888d9b0526378436386b506b236760b582e69b373c4430d86130d2e366c6ce8dab8ad238926cec6bb0c361894363831b026e066406282789b37186c2bf86130b021a5c34983df041217d2510cf111b3653b4b018a209b373c442bf85851b36082c14981c49b371b1c35a8d9b05ca0254312857f0c2616146ee8db7138d366e788861b0afe184c2c28de506a2271c3494a378ad655c217fcd9b0b1636aa04ac5c71e22288417f80950afe33ec2e3960b0afe025478885c705fe362409d8a371b3a0a5c9694d9d8c36184c1ee8690946f0a5478840959e2237c414a8581012a341c78885c705fe28dc6f8962b1b12367430d86130d223a0cb0480d5026a5a2a6cecde51bc1025617f8df11b12160451b962b0b8e3c4430d86c70c261ad4701809529da379410582e5026a4ba43484095812a367404a90dd05fe37c47018581146e58ac78886230d8e15fc30985830d6a0a4c1ac82e702de5eac6d18f25312902562c581a921ba0bfc6f885cb1c0616046c48a372c563c4431186c70afe184c2c186b5012a0a4c1ac82e702de3c94bd59895072e37da04ac1a90b0228dc31286c70afe184c35a82e31b8a33940d694d115ea038404a82569c07172c04c82ff1be236247018193026e365a701c72d264937c66f88f10946f28dc2e58a529be3171c510c6130c361a4a17fc5c70c263c4430d869305fe3c442e386130c361a446f08de51b4e162c6fc86c187ae57f217fcf110b8e184c30d86910afe160467886c11c0616bc6d982ff1be11b062bf8a251442035410886bb0d8e1b042c086b507a24b4c967960f269143762bf858119fa34242e58d109b131aec363831904c253e26bfcd891afd42ee1498252a12f5d9c67e46e58c46184c3724f258b0a160c7925089b2421632821c6130d6a05b439a4f118afe16042f78d0b9e22342a813cda71ba60af46a9500b8cb65772792c9b7254d3c462c08e291e06175c2e48d069e0715fc2c090dd19f53a0e36386b505ce15fc2c08e291b4e374c6a982bd19c939fe35d86c704ce098c18b4db784aa05a46db8d849bcb15fc2c2823f1bbf082c0e24dd9835a2bc2685c57f0b0217bc68547d984320a8c1af87d92631342e2bf8cf70b02342c6814dc39b46162c6fb4db18c4615fc309858307ae34362148396812b02549284d0b834233fe2e58e2899f35954679c3dd08e9339e1ef896c99cb2dcc5b085cb16d1338e30c86210d25337e2a0875099bb0f74974850899b3402c726822f202d3356046809899a31904b224ccda44253a2660d05322be155c8ab4cb98046079c1d94ca98aaa154c8a94c97b1de1c5a646d4b10e5d32165a791b898fb1ac435b899e98d328242384c51a2aa3bd42199146987b14c4614cef71f8205f48294c2791723046943917e97cb45648a584331df52f4624393fe97731c0c243899e8a03014c027850096d71bbc90044d78cca135a5aac66d0e02619a577c04f00a61412576d34b20b128fe0be903d147b10cc8214a1788663a524e9c63313a5267e021804709c5260e4d0899f004921a625b8fc48f070384a2844ff808e5a220d0c98309fe34340d0939919e631a443488bd0f06201c4fd924b185127ee29999329307342c4c188a722e613fc4348d0c930753a40d0478386ae0d5457693d516d513fe27f821915da182c0d08783198219c45688c9711022f44b5d86d90dc2285c68544ff8f0633043388ad1192e22045e8810b28aa48b40d087dd0c1e13fa09cc13929391e0e3c18c29116e49ec42481a10a4e260a3c1c7832ff22dac23e81a10a4e31a40a8982b26c1260e0d091bf18d11e0e0d08d0b0a2b14ac9024455832646f20d0c45501320684b878cc0800701243b688010f06000c1d544559a1a11544408bd088ab02640d08cc102a2343422a8541192e31a424083eb0a29115668689831a1602640d08cc102a250e43ee82a505da4e5cc58845519fd260e1768099034233040a891fb31621ac464b9375090230a41f38515af7e145222ac455192d2026298938c8343202468589fb1a1a068463486650a7a325c37b8741117a28f45b582a313062bb4a0c86cd04a128f697697f915da30a410c94f3279920264fd8d0d034231a429e8c970dee28f429c8c290cca1d0440488b8947b27ec68681a118d214f464b86650dee1d0445c92870db228fc51e91d50e5e45c415186390c7e616c5764ad5ae56166c2e041a195aa342c57795eb034230a2577cad51a1627eca138d0c95ab4e649d2991919e6052c614863b2dea56dc5768b6b035a5414a534a17a5da2daa4fdc9fb18d2187c29f959d23064e5c35e8705192e) (q (ReplayFast.packedGroup 6 0xbfe29a8726815b01dc03982ff015a355c0b48d65094634ea059c6ed0db2250c38a40ad85fe02b403b816902de3612056c2ff00ee01cc056815f1a7e128c6c840ad85fe01dc36286c701e60ed431286c50d8e03cc68982ff005e02b431190430a46345405a80b3188215ac1ee8d17102a335c66d817f1aed336e039837b0b02336c13586e524a2011c6a184a300e5345e0bf8d709a2b01cc1da8d25094634ca689cd4100e531060bf8d728c4b08246b743b5805e16142c18dbe85ff344c05c8d1905fe36e4039849b1b750bfe68b8d13015e01dc05682ff23d2310469442ff9a36205468c8d15076a345c68980af00ee02b42c08d891be2347431282ff1ac635a46ad8d591a3d18966968d8285ff36246f888151a2a0ed4312960b0afe16045e18bcb17460bfc6ba4d2d8b02363c6ca8db71a3f1c445e5462592aa36246f888151a2a0ed42c0960b17962e8c6fd84b71ace18946964d1d9b1237c46c08d1d0e59345635d86c51a2a137a68ecd891be22054032813d2c1a25541da8d1f1a3a01cc6b184a11a75347669880730afe347425098ef1aa2586c2c58c8a9a63372c1788dac9a3f01cc2bf85811a3a34c46fd8d1f1c2934c603984a131de586c5d14d1b9a32346a68fc58b177d34660568d172a8201dc6cb4d179a2601dc68b8d190ad615946c94d198176383268bcd1301761aec3628d1709be34647064d179a2602e405780771a2e346c6bd8d1f00e616046c78d311b7215a440a82631ace38446fd840b17e535ee039837b1a47188c309842a9a3f01cc24d8e209a37344c05d8e0700e6126c7044d178b02160c1dc4d1587a25832689cd1300e601dc68b837b1a46347c68d85671a29347e039837b028a345268dc0771a2e02b40cc4d139a4601dc68b813d015a01cc690849b2642347a312c041006201cc1bd86bb0c461b142b4962f1e4a0f746cf407780ee02dc31280b11a26099c68d4077816201dc69b4cd7808a37c49678d8885ff01cc1bd8cd70b5e0bfa03bc0772542189268cc5810b065ae240ac3df10290ea61b583a88c4b1894a7e8d189ad738946b5964d1af536a61e1876e80e737e4b8080729b4b15fc2c28da9297a36926cfc4df0a893676b4e87689b3719cc14e4d8b842a4a626c3c57f0b02175c2e68a0e8d83010c6ce40739bf21b040394d19817a02dc68c407380e606242ba80732c0a335269ecd3d1bf935d670a962d1c0131061338d8680e701cc6208df89a1b186c2bf86130b0217bc6cd8696988334dca7e8db080e737e430d86230d8e15fc30985810b0a160c35a807324323104afe83972cf25c0403383d71a963434bd595e51b3e2e840b681c505d25864b0596292c2d34366868df89a97382c2198e009883160490c8d8b086635d2039cdf90afe01cc62083cf1b1531066fc86c11bf239fc620816d1bad01ce6fc80731aea1b046a58d9f82d231026a5c6c11a965c04703849f1c11363609b8198902b15fc2c088149aeb1b046c648158d1e4d92039c0731b2201cc40a8df89a7b384425b8d64902b10fc40a8c409a1b2014afe481582da376a039c43f077e37e403988151882057c0b48d3d2bfa0f6424f8d749883188c2bf86130b06343240acd6f102a02d421f86230afe184c2c184291a2e0e4c0368409011e0f643be8d8f103a154422b481582ce3612039c0730a6a01cc2a886c50c46052c291857f0b0a20546208c49282e37d45528b25039206b4b808da0902b149c039c57f0b06367c1df80b500e6115c40a877f014d3c0e31c86d724d939fe2bf83ce9c070bc449b4de58dae18e48444de182a2301a6e9c6bb0d8a010c02384de9a57188c30986b51a55336ea728cdb0a4e32f2667cccf013134ae0b4816b085634aa6dfc04128b9333e2bf8581199d367607092509abb0384b1e4d2b8e6a09aa1dac5810b060ed2693c8970e2533fe0ff9524800f4ef42d7800707592f3e05680aa92b300f40fa876892ab1b1c35a8de505ca53b233dc1f305e2074a312c0b1017a34aa13bc5cb0b920682104c62502f205ec693413f8cf6491c64140058c261ad4399813f000a08244aa8de11b7e15fc5e386c70d6a2f6c13b85c71ba64cbc45792fb2e6206a46ce976292ab378410480050c261ad44aa873317b5255600282090b022f3c2bf8bc712aa33fc5ec49559e221a3c2e380050afe08245e386d70c7237946f8828112aa256409f8dd31b4e36cc9978e0d03f2066c45788b325f61d942c68365078a04bc05f93d8841300141048df11aba379409f86c70d6a374c6d9976305e20b9c3c18d6a9be316042c2820503d537b60a2872c9b0336046c14209800a37c41ae82089a1711245b946259aae05fc69442778c36184c3498d0a8413186c3128277041237b26eac219301d08262c08585041207aa6aecdd5000a0d726accd591ad216bc6ae4d81abee36026a1cd431aa137d62bf85832ff20e5a6dbcdb71b1504fe09f80052a9a57f26dbcd810b5e36526cfc3fd072d35066a08d4d094638426a0c4a10936353a66bcdf50b16367a09fccd71c06001430d86131cfe04fa68ecda10942350268acd1d1a3e128468a413f8d2642fc09f8db69cff051c66b8e03000a186c30990bf0d25335e73f8cd7059a3782741ce291bf2162c6d34e7f9c0615fc7148df91b4e162c7818cf69bb333dc6ec8b6e9c07160400282150afe530c2fa4dffa916) (ReplayFast.packedGroup 6 0x87c989865704a62904140804b1242507cab58a1a801b00140068a4d006200bc4a795b91242528c15588b91182036c8cf876506421fc41b1814b2ea1012e2c68a4c801b002c393804b00b2015c00682b7068606b40188033006a0cb469d404b801a25f402589e104320a8c1a397170fc20684993883f013251d44d1400d801a25f4bfc891a8097194c01780350095003636880050dda02a448098e9125a0aac3a180db11760c8442c87150afa0032054c63d0aee086405480050ca61bb401780350e8610ac45e83e310ea199448240a9800a242c05480db064223f2485d8e9053e0aac1a391991182135c49848fd8da20014376874329c222ec42c87150e2e15f42e398ef2a364c9c513472799ae002c4b787272ff22442393ccd7142a1636adc800480970fcc215400d8b8e546c4b9400b8016003466b804b127e2852025c00d000a00bc019804b12961634475821f26260684393865504a60d4c32e82812a2e246a2c6c04b001a0e1402c8057068200cc01a858d14a6246c0d690608b1b00c4019858c80970034002804b0892387c4a2404b870a016402b800d068200d4989804b00aa2332025c05900ae00341a080310066012c2c6c35505c1012e1c2805900ae0d0401a804b11fa015619390d0809700cc01a81ad148e4182006ccd7000a003463f80551216012c45b883b104220f497d847d0da600143768577070a18ecad091cd0b1a12bc44585c70576244a485d5b91215244ea8d891280ab335c50a891b13c256840d6800f988223aa006ccd7000a015c01a805b188231fc0068cd50a1214cc00798ef22660e14025d5b91221003e0198035142a23ac48d8385035a41c2006cc7f00b2015c02d8cd7001a003c025853d022e1414b8685f50686269c02a866b0c8e1a4c39986b10d72182618c8261063501561fe805500b611c430449a780b6015c2828d5693275c5c0d04609806200bc30489930816126c71e499380b6003c1d88055006200d402c8f411e7e3c1425b89928c1300bc01a84a3093e398c204912c8097335c02b80590686012c0188033006a41f47a7913721c60e1415e8910809700d402584ab894644ea025c031005e00d47a1840b1c7d002e0188035149a350c00584e91392269c025849b093e3d0a025c031006a3d3c2509136801734fc68f8a4d0da60ff4002804b001a002c007860913d211f445b852d26fa20ec41f8a1b104222fc25585bd1482385cc4d8921145e0aeca3f46099a86350402b805b006a182420591352276269c28246099a86015c02d8d3f149a1b4c6ac8d570a0a18244d386232206345c1ac4d59800a1bb40198035262629042de873b1176286c42c8651327a1c4a6abc031006a379a6a1c005149a1bb466a98ef0a6650440024d4180ae016c526802f1a821424c778e6e9a832934018802f006a350427489c9134e38fc2508e64934f001452686ed0a7a269c4f485a38cca168a6a0c05700b62934369802f006a35047318e6526be141429e89e89a83015c02d8031005e350429684a313d238f471f853d0a09350602b8055005e002c02d8e711cda14142b38565098a13244d380ab1c8a28fc7194d3f929e293269dcf1f20c2128c8314d1f80ae016c69d8d1f0a1234fa68fc033006a347c69fc031006634fc2058f23094241ea69fc031006600d4acb8f209a7700c40178033006a38e472784a31ca134ce01d93b89a63465c8d784d69a5b0c9c1b04d298c8a16a268fcd1f20e241f4203856520ed347e019803508161024839856520d934762bb92e294234c4c5084a5b82fe3dda40ac8152e49294e523891b0646252a523c327065a23f24f8cfcb1d623db24e1c6d9319d2636a27850e92af1b648e947678ece51d2493c6d90c664dfa47bc633287d129e32b8252800b129c4ab89c3124e0aac1aa8a5b0002001402a8031006a016452985390a5e26344f8835107e652e447b8609148e0a74143994694a7015c018803500b6388c8b28de724161412493c05900ae129c529892706860cb401880351e62434425190e49387129c4ab8815124e294c02b805906860cb48634935865a3caa304c05700b614149518508894f18243388057001a002c02d8881126a252c08a815b15a206e428289c3094e3354c9898491a522932253c10b006200d42738d611e123e9425396ba926b2204338800d0016056c5688d1d00b6015c338800d0016056c568850511020154017803509d224d40468d1f263a58bc2248425125a14cc8a791329a3f00c401a92b6926b220402b805900b614fc30e9397325e0d04bd785f5279118264408d1f126a252c04c974113861bfc3048a4d0db25dfc4f097b11a5364a44be460999ae64c450a89e10dba182249acd1f1102015c02d808d2e8214142248031006a24d42748d25a26a3d342518de69a3f015c02d854f0a12153c02b8055006200d40cc81933289347622489349a370e9c913494f8892253a49fc449127e335c4a74499912a12643b8495792ae112452949bf8c8237524ddc6d1212526d69ab871c932726ec4da899307fa00d423885f3137e110c8974d19a7c6381266dc2a30dc214e431f8cda9a2f1c2c00082ab0b4d345629c93169a270e148c84cdba7120d2266bc6e32ae531fe1aa88148fc71f8cb834c4186ae1c9a40ac001055631fa393c21f0caa5882312d6930866613a1dac193281d))) (q (ReplayFast.packedGroup 6 0x211a4d3c6df2ab9268e3228ca2933718dcada498586a255d24bec6ed29c125e631196fc92ef36f403949738a6a4fe24b7c635304d253e00283e1042638aa4a5c0d901f124fe1b89678923f4a1c8cf82a32352547a18bc6f7036503b618f831701da5d1248dc19306a5244e7e0817f1ded240e0bd8e948c9b05e47e044df8e0e619a218c5270a6a27b206dc04f008e010c02986b10d6e5f02018c031135a2834027804100a6295c06d8a5f0a1214d4c77891b12e6193477740db806226b450680db1496112c48d84310a662642218c91307e624fc329843081b700c4489864701b626441f9893f0863629cb58816723b1036e01889ad129e2832018ccd5123e00c4489801700a6137c22580db07e624fcb588431120625bc4a58395084614d43248a42929701044a5496f99aa247c26f89130062112c06d893f07e6005c029855524ee22e4943896f0c9252ea4b7ca43280a284a481c9730aaa240a218c14b02be506cc5386491486284c21888e89207011c02080431d1210cc7b840db99aa247c26f896f1206036c4b9c0470082010c50b8fac81b7112c06d8978920725bc66a891f09be112c4bc897301b7155406d85351311036e027804d008e01040288647290206641a1890313020cb406d4973809e0134020864d0332064c75c494b8c9a3ae226fc0530062005c4b98393123e137c66a891b24ee22fc3b1894b0936461a4a5c04f009a010c7d1817d129525ce26f891f123600c448980170086014c1f996b112e6128c1ca84251f46057c0be903492e7244c1f996b1002e014cbfe80470082010c0b1815f1e0e05f478a44df8062005c020805309be0e5476e44df9226010448f8ee90a96121c48d837b09be46d4212816309463a0226fc04119aa247c774854b12de19944899277117a22fc4088763087618341f196b109be052c8e244df808e121c021892f0e16137c272918692df335448f894f888214cc48d494b833240d24a2c6b10d6e137a48dc0410086246a48fc03119aa005c029899b123e26a449f895d072614cc027804d129606644a2494b870a266a4a2c041008640dc76f817d1f4d24fe489801700a60fcc32994ba923f247c45c92872135247e02391df24d626748b7893292373ecc773864d809e0134023891e806300c4326863f19aa14dc48d491f833228fa48dc9df0e61193601889130c9a25741f996b12836052c50588d28c9b33540188535009e01340cc80470082064c81e8a3d1d7100c666a8031126215fc48989a9009e013402380410332064c48d8fcd0a96345c1ae403180622694527891f0dc649dc45c919f2e0e50644764325853a4cca018ccd51226011c0218031120e589c17a84ed132a121c26f870b31d224ca17ac6ed088e22548be403199aa135c45d88590f9e1bb4489804f008e010c028864d12461b5449f84870062137c385870712a60cfc51983252e0a0a8438b82f50b5e434c2a890d4927f013c023804100a6152c4e6850709da450a326ccd51226135c45d88590dda19342e393088c9b476432686e3002a005c028805327425a441c881c30496629a498c64d290111161f28445014610ea490ce4308123e8a489c04100861524489892113aa2664496891b24ee22e493089311d2e05e4bc74931808e010c0be8faf08663ed2496c04f009a0662490c04f009a066449089970326246a490c1930a4e414248dc0470082411475d8433207d245e2a890449227152450689f5135a149c023804118a10c2e18586ca85cf00041734911899250da485d4cd0331220e06291e89027204c4414905a67602ac23a846f010219acb624901804e367247ec6310c662f12478c1412dc923ae0a08d5491cf0514471c5670a11203e030805f0bed10de2d8880f086d23760028d490d1e17c2468c193296a652a466d55b2a761094129859d2da5231e05b9668902b0f141e591288e4f00a40138e368323197c4378811088606422c8c8590f9e1bcc192970505ea171cbd9458d86b6164224cc3e50cbe10da1a9d707065a54b215dd03306be432a0efc00523c62e8206dd01d1d5a10cc80d40a98db214bc9e7405b803a0fd4c5a95f5085501662f3869080af0cb4874405587ce14a4957404b8dbe51ca01ac52d219100ce251905c806313948be400f85423472006d2d10e89002e32e9258800b003c002800b001a00be36781df2339003e005800d000a274c01780050016003436786ed006600d4473800f006223742d295530b8e179446388e3065a1c54ae288948063001400584f50019003e01788e7001600343228649001e23441d785c70b96238ca8d8449119900be005800d00ae00d402c805b2626012c01786570ca225dc00785f9070a0ebc2e58a272a360d0402a8944805f4c4c02580050016087c00686cf0dda00bc019805900b6094c1408031001e17e499788a7116645cc3b28d2d128a546c9358a268063015c0188033006a01642d2941f0b8e0d0c48b832d1e621c546e890d120ca0aec24c404b800a002c4e9800c801f284446e400d800a002c36c800d11d6467445394231345003600586d926260684319872926260684b60800480170034025800f0096002c00680a90b1a335c002802f006624444638901043e4c4c32b8253122e0a04ab540a980960034005881506a65fe4468404b801a002c002802f006600d4526898511e2) (q (ReplayFast.packedGroup 6 0x33ac6ab4add8c56188429f992c89f3049c25b84f884cb0804014812b2a49001e3d587fb000d08de06a868f07be11c20d2c1a504ca01141ed859d240608dc6a0965295b74abc0a8982a862f0a8c36d8316892f1b4c24b44bba5960d8c09181310975296e0bd8a5a959f3a6c7e4817d1ead2b0e23d86ff28a52ade2bc86fb09ce11ec554c3a7111220a49134a9782023dd40bc817d1d492a0e2208aaa9287114c4a14a6d8b3a566a18ac043008a0c5251ec151304246c24b9c6dd0dc22d824a1c443154d216e025885b232123867ed8ff70cee400a46fcf6702fa3a9a46dc6650e82493493586f9173d09be137933b0c591eb636d920c843b3bbc571821d159e1eb456e994b117249844b98ab711b62b8474a92c11585236e7778ae3043a2b3c3d68add110f652c45c9287143d1eb656f8eef15c608745678edf11721eb476e8ae08f5b191c7778ae3043a2b3c76f88c10eca064c1b1832d290229b221ec6ed32a1087610e8a6d1dde2b8cadc8ade843b10f410e8bcd15c1087621e821d1dde0d7456f82ab0cd6000457188e12e1e2b0c39187ad152e28f41f9942712191eb63678eef15c618fc8c0926d114e2b6c8b9946325122ada21ecadd087a22ec3d68ab715be21647778ae331d22a0c56e8eb91c091eb656e843d117621647778ae30f5a139456f86ed31d21b4c5418eb90e251eb67778ae315be63a4541870b15ba10f445e88110f5a2b0c29e95bf2b9e2a5c1cd849915511eb656e843d117249840a8978f155110f6777994b15c5087610e8ae11d623bbc57187ad0db22b7c376843c8f5b087457087ad0a5e2b0a3d6ceef15c6087457087ad11c21f6c0a595c3156e4a2445c92870db214e43948a971b0a221a1c7c151071d1eb610e8ae1159e180e29a9122887b36f416b86610c06250c56d829f2e85087675882ed1dde2b8c46d88df16820d5453682a32e1e2b0c10e8ab70dee5f743a1860f246a22f445c8811233e529c1a3814b029e0534303860d04365ce45548adb08260e9c44881f503a610f43d6817f0eb2120c25f421d9dde2b8c6f7970f043a2b0a6f7ceef15c62d041aa8a6d159e064c22387e71e212d067778ae316822a5c56f97f92b7229b25a0ceef15c62b7c3768b4115863bbc5c88ae296833c5456f86d31dde2b8c3768b41111e37bc536853d05461d0c55b985311753c5656f8eef15c62b3cc7785331a622aa2156c2ad03893c461b1832d15bd3c2642591be992f216464b4f07aa5a529a782cfb92966411a777c8811d633ac45414ee7854a510c0a88ee69dd33f14a3890e69dcf521c3e64edfa9462b7a76ed28729d125ce0c98edd12e62b8276ecedf1dba0d545364edf9dba2d045364edd8dee1d0c45d8859329e2b7a16ec3f705b93ae62e385cd2a362b6a454c55f11521cc2758c44915bd3a5674a88d1090e14cc54b91b52ff2052c5368ead9c8a652a74ac44b15513a26ac8883c9d035accb814e7f821622243e694989ce345f4a0a94a6992f1b4c64b48458da2211442c858f0e2a06a419082e29cdb63bcbaa4e65b1824dea200c65d04320a1c96187b329ee21e420042518dc20a8c128447780ca11da731c20f042a0b9a728d867145534761518d1c9c9f17942d04e45a342529a721c6dd0dc22d7a1b8c3710729039e29180e701fd38fe32386690d2138f601380b90edd38de98f91de90e715e41d388729c67385c3a18745107e526a715c2ab05c538960a0966e9c3f082c1714e17917e1f843a286070e861aa48d84e078d5a0d223d9c2190cba0a1c3d9975e9bf314bc1f580a92fa21804b764df58c221d3224bc4f1092d375e07e82e68b7301ec04f41e183c217a42dc45b78b6e479a3ecc6df035a1f6498d8dd5b1461f0a6e8c41d012e363a6e5ce471cde12dc7344dc9a2f615ba6dfc46b25c136f63a088b9233e4a1c39586a32355335e66b889093fb0e9c4fe4593805600a446288db0dbe0a8cad6802b005a1b7c2c94db988fa61026d8c2c3265608d2360c78b1295001600286c09b5b00147924cdd800a3372157c005055d367e0028f8c85bb001416e44ff800a13fa642c0051909367600298629b270014bf04d8f800a61fa5a7c005169d3626002925a921b00144864d85800a4d1a6c1c00531953606002976a9af70014bba4d77800a478a6b9c0052f9d35c6002972e9adf00149744d67800a57b26b1c0052d95358600292ce9ab7001495249b7800a26da6a4c0051a913566002950c9aaf0014a634d55800a4d126a1c005267d21de00288769a83001492e4d3f800a494269dc00523f934b600291e4804b00140124069800a01a268fc9ed139a26a42758a3299bf397c1179068810f021c1fd4cd7a4aa4932651c6c50d7a1b0c35b973e98ff180430393fc98a34fec641490b834a0904a5e945f0c8a5a0201ac6dd0069050e0a1890a914300ac4504c418c766202116c60104591bce37998fa97731b649bf4499888612621b9c61f06e512be36e84ae89d7198c2754a538c766502526c63b2f0125f6368897c948f00048f6494b8242252a1d4c3bd075129060f7968e947f1c0c66f4a3d8c8a65da517c2b33139289e000931094370004ab64a178002561a171c00105c50ba600082e885cb000417246e980021ba250ac54317711ace35986b50d6e1ac4b274a118c9264924f4c6d91b91278611290ce939312cca8e48478da2) (ReplayFast.packedGroup 6 0x5eea717c0bb018202d47174eed9e32411a104c20909c2159c2b28eed2c96050428283d91eca10927b4c0cd013a0a727afd6e508493bb610484e10ace159477694fd203619cc04e994301363d94b1e813b2cb20f847b44f578cee44c2787d70108413bbe2128653273210a41f883949ddb13842b381709cd322947344eb787e61512759ceb321713aae755828906be39648688f111fc13aae75590869d273a4c0b94eb3a10e16bc8574ea38cee449a749c171013a0d62490c6113209082610484e10ace05cc0ba964b124139de1209844924353f44904e319d6e38c40bd8f569c633a8c0bc8e9295db2f8c5764d799dda3fdc0bf8fb89227244c7ff4921904e3e8a11ccfeb11c205e47878a970cee3f1a104c6731242406c7e881410a0a40dc7c184e10a7e159c9c383e107b219c40b7964b0e42534c14e823f048e08e4c2296f506a25db400c93411c624a8431682091af138c66778e6718c23f0c1339521112622bc196886717ce2fdc60d951318453186630903292433f440a096731fa21384b258567028219cc7c188e11fd63a7c7b494fd1cd638c4013806f20360c4c28294d307760f6475981791ebe09c481a8eef1efa1de44809657124139ae72b8e770cee39aa630cc611fd93dd67ba8f269fa319cc7e884e12036159c0b8824532853f463398f8309c2159c81b901b0ce605c4a7e8f6907c23d7409d8e8a9ed33fac7988f690cee4d2a759ceb31fd53e7e2b395329f070f742b284770a0d3dd67aa86771e953dce0bd8eda9d673e0c7cf867722353a7e8ab90b50cee459a747ceb31d3e05ec0bc8e8e9ed742d479384a321593da69a788e09ecb53f4745cfa31d163aa40be8f6893e327c40b84f319fd623840bd8eec9d5700f471d8e57215a42947ed81f31e213a2e0bd81791d312b3e5678eab02f605e47454eab9d5605fc7b5464d8c9a414a75bcf731d6e05fc7e84eff9dfe42c273ecf1b06be3cc254bce7d1fb519363268ffe80073af4810904103fa000a481cf65152e240c7ba4feba3de405a7cfcfeb02f23e7a790c2b706b13be67908ef8a0bb01e404f4525a66e1492822c6130c46108a156c2e5055a0b822ddd29b0b76475c62e4d3f8d8e1b1469f503f84c20dca79fc03b1e7d40f61ec9770a037019c80d49f1a9fa27c281bc06100ba141281aceef1efa1db280ec3e10bee406e0318504a0275da4b3e4f65952e3d92803d72919d93f6612392c49faf08ec124862c9fab533450b978c9a4f1b544448d269f9b175c2e68c168b774e1c2dd43b787a60eda7e5c3d90725228615e88a09f930c8c5c945bb8e425f6494d91ff0b751c7632b84288e371c6c34e871c9f872d6c58e42d5acb20b540ad4fb58ce209e27d3cbbb08962e525aec61730c92d6e3398b5d0bae2d6a74ece9d01313c4e7d38f12848b05c412281729f6718cc31b990e9f1718ccae9952099df65acbc28cee9d8700fc01e80391d85392e00d8f8a9c7700a401680271c7538c67188e4a9e7f00fc79f4f839f063f627c7c6730612112cc804f818a86056a7afcf5f024604bc7c086771f1d38c605e8e309c9738c406080b91c9538e6014802b004e38e2676c01d2f492056b0980988bbf0efc40a45d98bb2177c2e78cec9f17007c0ad4c5d8c3231727afc123025e3e2a69fc0f31a7d0ad62c182b49d3f3a7c0be8f5e9efb00ec7be4faf82f23fa27d6d6cd00493df601f803d1ef93dee7bd8f889f4f406415e90069f4b08fc1ac4f7b857a3dea780c0c51b193a3680b8ec902fa3e1a73ed01702f23e1a73dcedb206605f47d04e799cf239ea652c0bb015e3bb25f1c67317c6329404c4e498ce25ef23bdc7850f161dfc3bd8e49299d39e673e817b02f239e273ecf0102fe39f24f8c9f11d19395672a915b078644fa72ac3cb077e4532105c20b04220b82724c4432d2538c671880b7017e3952718ce490176404a716ce311f4a02ec05a8e2c9f4b392c0578eb69c6302dc05f80b11c61001e1e180069f473f5c75e817f1ef13e3652d8e7a9e333bb40be8fb89e173c64742cf0b1d09030e02080c300d132962e68ca497c73a742eb8be29eef082c10882e68d0306540cb80688cff1a042fd867e827f18cc367813e8c2b185431384289edb4cbc36b94d49ec70a049a14f0f9fee411c0bc8fb89dff436c1af90469cf739ec787817d1dfd3d762fb8b5500d13d5e0be8f629e9f07dc4524f438bae17245734f41910250da79fc0391d213c9606c810c9e473f1c0be8efc9e4305f47e14f0b82fa3c2a6d4c03f1b513c7e0a2966e9e2b42746234f11878a4bba185c30b02293bbe7778f1103fe07c48454f119dde420c0fa90a29ddf07cc10081fd21093b7e84681f121493b76316851b2f793aee2678ca2800700e421983bf00053ae610098849d6313b4a1d4e9d83423a5e229844b17cd26d6367832d136a5912746cf5d1f9605f474e49f193e205ec0bc8e8c8617130c1854a5b9d4a296c0bc8e969d4b3f5452d8eba8cab1a2c32a829c9ccf3a947588e730806399a758c407081244e2753cec91fb605fc7c34ea5a26239ac20591569d373b2421990ae9d2b38d42198e689bdf3a1c2198f469aaf3f042518faa99bf337c8544a3d8a4e28f2177c32705dd33ae331958c973f12049e992be893b0864320849d068d2d060a8927b238e50ac8bb4ae380021604384958495c315fc328862c95bf)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe3e295838e880318d42004f2582423c92791c3f125cd3b5609b872c855f28541574c69a6ea31a26adc6511ab5233632888cc886f198c21b4901816e2402312c0bb0c49323636d8c8c921b1c8c4864d838e46360a6c9c7071b253b1e77b905302f63ffa759d0111efe05f47624ea39d46446a4eac5491c4d10c62188a050a5e2752735c0d308e92ede3588bb697bf3d4c5ef90e685770aec8554df5a27a3d5c8564cf3a66e14825efc2bd21012b869cc83d91dde5f9213dc27b121923867e2900102fe3bea148c449151908267e68208851f0a4414780688bbf18c431b821c88cb119482b427d84fa414a2ecd35121d1119680081791f8909f6726840b207508269858c1a8007000c13e84e10282090c13e81691e62000c10486732a8609f40ae81410a0a0f64b6e901b272e0edcb25885111025bd48fd86bd0a3e399c5f2891317be14bc5f44209800609f40a084e1048609f40b4820915c209f2104c4e104fa0504001820902d2090a104c4e1000609f40a0824304fa050428283d90ce6000c9cb901d2dba13841db815d02d6592c20f82090a3e148435e936e883f1cdc39c86b11be90826470854f272e08249ce82711d3e399c6f0916922b219dc2978eb31801082674f8e6b11c201bc1044417885618ac0d38d408603034c2b58cf284fb3d0418084650bbe000c2ec841704fa15ca20bc5d90602119433995491ed109f620b841f273a097413e45d9800611942ef8f2288cb17641ee80030602177c232867329fa11c420e8ec68bb3000c18085df272e19cc2b995492a8e08e4bda81670bb13b1e76381671daa415a763c9031f1a3a162518e8e8bbf0c0433985df013a3b1c80d88508bbf177c74282111dd72204a144e858602032c00193970ce6177c9ed95410ad622868ac952b216d177e33980030602032c0b6954102be3b1cb40856b272e0edcaa1901b32862204b7a91fb17ca1af428f82e112264ca45988b0f0a622c922ecd67d268511968e580cf0ae50c06232813b104e0c02232c4651e7e19cc001939706024074270901b206e15cc14e8881273a0974130865723f6099c13e86b1082a4dd4c218673053a08a412198d7272e05dc7978fa51dd6415c7be85d9031e22842518e8488cb3cfc001830109c205c42b98465274e635c2ef902d1e593cfe1808f31828a596c7af4ef98db635aa775cef920a90c061808eeb00063c8e33984e10ae63c3e1ee94949d873d0c10e43018ce60c041ee903708e13aae10f8fb486033d0400193970ce640747758301206e4e9c11c43019dd6000c9cb8673076e3c3c09d9649286e5b94b2f83011c760c3c761901d1fd63dd40948eab1e613c3e00193970ce640747e88eeb8006139433981452cb6406c282831307b23b1c4288881273a099cb7a8e6717ca2fa45f3993b16ed3b1eb2d867300064e5c80e81450a0a0f6411dce9f1eea08ec7b584a30cee44f274ac881296539de05c80bb216139267758fb702fe3fd2450d0e520fe3d4484f812b1141263623e898c9c5f3e8c84a4d6b8c665af464145dfa02a3b1c7c2423b9e96455c2519130841335e47358e2f0812023c3be881d0bbe2f9422b40038412000c0b1823b00062b860a088278a0a5b7474a474b87ba109211dc2090006058c104964d0006050418984e1206e4e9c3398f8302ba14141ec83e10a9e406c81a86731fa23bb414e822904c208ea124c7210e965ef211dc5df1e7e38b4733823b0316092471a8ec5114a07d4791424982fa391c3128fb0847738b47268ebd0c4a410203cc8272051000e00194fd0ce6082403c83e11f3e000c390901b206e59d480e91c10cda1c040b3823b013a0a741248f631ed5092678791d704da171211dc67300f24074380866d2382406ca4690370412000c390905d049208ec81f8ae0849301e4b3a82090006059c1f08f9f268501e6001867300f2406cca1820909c215942b3964d1fa101e603c809d000501e6104800300f209242ddd037013d092600182092c9a138429f85670aca5bd47e887210b761d2c72486e904921d24104814b0e4235aa724c23b15c240f473b45bb9c921382001c2091fc2000c10486730b76401480e87010cda160439084250b32475c7ae4599884a193c2cc98a72f7916ee2dd90058aca13822ddc209000616ec21284e10a7e33b4bbb4e9587b210922ddc00307fa0824b26864f09c2406c81b854f0a7e159c2b285bb084a10a444683d90a0a051c73d874912f2392c2cf90611c72047c79f8e2d0ce639547e888931dda0a7411490051e46080475c88a510323a52802ce4d200a2292830c88103d53a5674a84569a6f3c8c82c4003841219cc270853f19da598c00193991eba3f8469b4f5d87c25b4269bc2092c9a19cc7c184e10ace000c0bb8357203640dc830400389c2159c104853f19da598c3398f832c9a40d43a4874b203640dcbeb93a71c7634dc1f085f71eba59d42d585c5023e098471688931dda3a341af80029a6f082427086731f0640dc9d3901b0ace05dcb268d3706a2418614e8fd09a6f1384104853f19da59343398f83206a40dc9d385670e9605dc043814b0e420d647e88d371fb140d627082091c923f8681b93a69c93159c72482089fa33fac7918e8d0cee3bb2724d64d1cf535ae7248d379a6e35ac0be8d969f8702c405b8e349f470bc47d84f7d9dc605f47d54f198a32) (q (ReplayFast.packedGroup 6 0x42168428aff064e2d224f3c6f713cd426e37d86f11a0d425636786db1675003e37f800e8853118c3248428a1270cec8659085865a4212846c2930cd6640a4f3c6f913cd422e2eb821c97332e642248c78a1133d0c664508596920c8c5d75083988e42062248b8a9ea72a74c748a78895745942558f52a0f7565433e808b07c661c283bc26104265f6251aca351939079611281e4a0e70aac1734cef99de5e22838c44916f12e5e367871293cf1bb45d1442f8d9e10ba43ac6631a0d1ec658598e916e116c64f38c6e896b19946de444f98e211245cb442f854a12d4c9d413f8af218cc36785cd0dde320c09f88af115a219c4378859309a16c433c97a90e2607c41cf844f085e04cc3b588750f62086c22481d29a4f0a8c69344b5a3a664e425a87cd0de5164636a95a28af70a842c844838af6120c44541918c6a0642828c47b20a110de1d38436a0db0e7cc4c5065839a6372831d32f0e52190410e50618b9a04fa13ac1cd014209d23b9c47b0ee52e6e36d8b9aa0ab1b3caed918ca0a31b846f5504b8dfe5f3281fc66b05265d2a81ed5f30e8940d636c88b4a05b0fcc9f350278c2e187c3484ea39d4642aa7b3cf6720613cb62788c38862b0c54796501d83e607f484340af9f8602bc75e50158d1a3a82808c0011f465cfa802c4f132c13c660788f18a00307f40ff90c49feb14cc7f4c4e71fd13fae032805d08e93fa62788bf69fc313c42738b3a85a70b4c1a14fd18bda17ac0344fcf8bb60e0c32a4fcd87ae5dc276cced91fd205fc7ce4fc78a6a14cc4c44fc585560b927dbd3992fd53ebeb41801d2cfd3d9e7db8faf1ecd3efe30c86210d293ede0bc8f9c95a73b647ce817d2061250e54a894315a53ce679c910a9f5b457c7e084b72291251e36c89469f4b0184c9b4fa3800256127c6c53529593e16067905c9f071af418d49478dda13c44a3425f8c82097a0f2c1e504f13dfe2998c2e9efb30bcc748b849ee31b3ca4741db844a076a7b6c61904f13da637695a50e293d9636887149a632c742e58b189953388470c85531b2d245e48b8ca8998314cc2788d308aa315446604f5d9eba4592268c64109a13d8e1128c749ec322e424ed19f250e1272654cca920a13d7e032955e995345542ab915c8aa332a48278551208d245e7af891720953d7e2a9855522a13d7682b855322c13d5e30b861f0d2d3a0e29a85331855369e039837b1b4e36cc8138e832c653d0e2248bb29e83149c2998c049a1b186c3098d0d0d213cfe039837b013a348a482c0c912093cc6334974a9dff051c94e4ea59f7e61cc7fe4e559f623f1c2d78f7e9c73452c8b485af214138de7258ced01d23eb2716c6652d4938061f083dd0d29371e1ee96c69adb0f841ee869883b7076c13c474b87b21d2a666c073078e0ef47004caf864e0cb457d4c55a3e23442600c66111692f8e8cc96b497a3064c2654aed85aa3a2a4eac295052e01a214cc299053601a24c6c193088e49fa436c527131920de1a88ac68d4b18fc29b8441115116960c985350aba1d8ca4b446798020e1465744278c92119c04d84270d2d167e29388368b333334a3a44cb864638da12fc639043908e6332864304325c1c3b091990d4a4d62003c0070c46184c752807306f6108c2bf85810ce638345f195d0800f001c11c867306ae3cc2063c0c7266e097a263ceff08510c2e4368fe8849335b46cc400784921c8c11c8ded000e13242a1828f2756146c73d835d04d2345c7ec8358851f3a2c1338c60800f3a940038249090e08e46f691dd24ca4a8430b903d19f2010c26684cb05ba2f9414781671cce3ad45f0428f847237b467c84cb099a449477a813b0086456411c8ded051e0d641f0823f0b4a2bb2124c0070472092426484c70a9209ac6f686710e9e099c6144249800e09ac8b24007847237b47528007090e63b41f98bd12836148c26483592756345c1ae8e7a800f08e46f68ea509660c2c26484c7098a152439086710e9e099c13081191d163acc0b381651b8e33b471683d92eee193c2cc82491caa34dc000859f03ea0d642848e390452047c3ae9529000e41d2185cded27463ad44ea91252746099c67c84cd0276132c1858be50d9a315404b8c529e6317c4b2a92ad0a113bfe1f897fc9deb09a413085c49d6b45948ac855520ad3a9633995e704713a8612e82690c593a468288fbf02fa3bd2147c28f06b137d676d8fa102fe3fb21d6c7fb0759296e52d8eb51ee205fc7e74a5b94b63a840be8f6094b705ec0bc8e9091bf296c46f8ea4931b05444c64c51811231447104239847202242bf85810ce63884ae88ccf0a6a33ba67cd95320ad08e611c84c9027633e4b7488a099f308e409d9624847350bc11c83e11bea3cc467c86732caa5ba40318141028e17dc7a18eff02e22804339826b0e46121c8c193a71d3a39ec449832d06ba2b8c7c7423999f208e4b2a8f3e9beb3cc467c8673273255dc11c81651eea4e64bf28e9f094637d2798d42f0ce63cc41f08cf92dd255dc03181410bee1c1c7a08f4382ce3d927a0d53b0c2a16640b84f3199f23cc4b2a842507b214240a081711e7f4e9c7e84f3182ce08e2796cb4f063133e63398cf88617543c1854c519b5a09aa04bc65d18a1016e04b805a81db1b240764625877e18924ddc6ef1375296e0a58a5a8cab18e47b644f9842619521e0c3c109f1) (ReplayFast.packedGroup 6 0x1a1a3fdc0052a1d1fe600295368eaf001450b40e5800a039239ac005241518b6002862c8d97001436546e583c235ba363d4df30ad1b165619231112116062c081a08d77186431086908d6b047408d801900ba02aa311cd05074e327230dc66b323d184e4e781a08bab1bbc19785d50e2916162818e7a8b0739e42508e8e8b033314c748bac8aff22045c543a5874a1d5a063c005018d154e19381a08a3b0c3cc6e45098db2025a185c30b20611406bc98d1089ff0014b32835c88cf0f5495c4089878a0222203d0c921b90f1e1e59102875b1c8c6ad40af811602ba076c6bd01d90dbe03e836e83cb19bc0f243058aca371a13dc4151f9907ae182827a823f267c56f407780523c42039c54f1cd900b61ee8c68800b0014029804f005a14246a24005800a01cc1bd86230c261ad40168077078e0eb439a904302d610ac08f81ea875b00141d68145005a58946d943c7800a0eb40a2802d2dd10eb603b8d4d1b5a01dc016800500e60dec6954077805a01dc1d68005028a186c30985090e5a38021d6cddd1c3a333c002814500e60dec2bf850907ba41147048e1112ee114c2208c58815b04dcab74077800a35d40b58dda805b0014039861b0c2601dc710802d1a89022620380bb2cda4b7422e4077800a01cc1bd8dab208900b62b5802d0d2238346e2402d8b0215fc2f780050ad60f84686400580e60dec2bf85810b0a001403b8051008a011c4b6802d1b2236dc6ca89f9141e35fc0e29417146614dc79f8974805b01dc4b6804f00a2014c002807306f615fc30985810b0a02244fb802d0aa602b479f945f0a1225b4023804500e615fc2c08da11bf60ea62c58a0e815b00b403b8581000a15fc04489f70a66160a016c077000a255401684b30a01022603b896d008601046b4402d92da011c6668043015a011401b8073005a35946d78dfd1c3a048c0fa836b0b5e0eb43ae4077800a01cc1bd851d011241141ee961d011201cc1bd86e50a3a41141ee8d2300ee0014284813b1a7e059c6a341eb8946354208fc46719a901de6c880770a3a0014039837b09c25954a2084b31442335408f806909fe0f746fe8e091c3600fc1b597831aca048c1d4904503d50ea601f80731c3a0f1c016837b0882101c1d48d210ff61d740ff81fb1b4a36ec4858da283d701cc70e8d9100ee0dec30985851c2207ac8c3945e83d701cc1e3802d06f6370c6d1838703f61fe208fc073144238741e3802d0b02161408f8141028e04ec6a78dcf1aca03641008d3305da0bc40f58dae88cf14cc039857f0b02149c35d8dad08cd1aee6d68f408a3b00146548cd481133144002c6bb0d8a0014044851d0aca1b1a28ec0730afe1ad44aa895908c6147429c8385141228724acc95512da011c02280730d76186c5148d971b0e126c6fd8e5092ab374c4b68047008a010c2c08e1d1b5e37f469e915c811300144b6861b0c261a4404446c7933e2bba2c1c57f0b0226044ba85cb12e11476023896d1ba626e40228581130225d42748dfa81130014039837b208a010c0208e21011238442018d2e81130104023807306f641144b68e0b1a6a100c6a5895c800b02246738db31a8a388400286130c361a4c8cb83dd13aa1aec3638141027625543048df112b1001631186130b02160c28e900f0a3a159435d807306f61b142518d5302825b7427186e5000914762b286230d8a14746774dc59c225742673c5810afe17bc6a28dc519cd38462c0857f0412306413b8c2088cf119c2e58bfe9b6736cc30d86130d223884039837b208a36b4677ccef2ba136ce6a2861b0afe184c2c08dc50d2e17ba6d3c171048a46a26b4cd6902fa34d2677c57f0b0233bc4bb85390a5e2ffa6cbc073093638526bac073232638426a2c0731c323882514cdd312da011c021857f0b0227045098a2904ee35d24acc073005a365c7148db31b4e01dc6a283c70f4a25628d4c0192f2d465e06a83dd1ac138362018e0c9a8f01cc2518d46a32712846a74e19893638626a6cd4d00e54636201992718553516094812f1a894626029804d08dd353624d84a31a9926e6039857f12c60e144dc51878c36184cc8d5171859a094a8b4c6470e6945762d789bc93ef02644fb85cb13f125b6029805112d9455679684411fd10a461488af49f2719a47c951518e0a484269dc4331a75453e3429720a03b191432485952bf21a62796c4e71e593b7e80e8edea28f1524ab4854aa2873c340be8e86a0335e7c50447f3877e0eac3f9845a9c63240c74784031c61200e40190189fc7620c3994f938d32555434b4ed19da23e4c0bf8fe2a26f3df46195133b1d640b2897c007000544b6385831aa01f403c1d951298dda569438b4fc99f92454a867d76100ce52527e1cfc3015e39327e4c67722c5106630c930e86df10641b7424d847a09343164cafa19e32bc7e450a1a1422d22885c0d91a65440e33b845ca1ff29cc2248a60906b07fc41a46f98df24b943a350d584423552184d0d50611438e270904e9f2f43fc25b8f96a1bb2bf41938b3aa1ab153c7c7946aa1a758540d050cf995e2cba735c3d71cd54326191832d174543160d6863d046939c60a58e709a371bec68d50bb86465f12851d0a317ba114c61b50a3889652ba582c449160942862248afea13f11245d5509d8882642a69dc3bf28110c7e36795da86330c7c18c96191a75))) (q (ReplayFast.packedGroup 6 0x8a44a58ae11e41373601480271e4e058c72b4dc787920efc1e290b3215e42b46e1c4c523ad0bf685b82fd1b8613542678dc10d663c9c3c18c51243937161388ede9b870bf4859964b060e3c9a488d69721691ace8598307893e42d217ec12f05fa42dc855964d2c7a13244888fdb00420064187817b210e3b7c764803d29fa02acb318e57019242bc85883bf1202102485a42fda15651c426490b6825f3704098812f024604a485990a51f0e3c9c3c180e12c960c1c17e86b309861b2a6ddc52d0a7232d26dbc4090c49155e2ab90de9b670624776855731b136be24f8e6e9a17342c5864bf7887e46ea5e8cbd117ee09dc37b8c2f32f21d0a5e8cdaf17a222e45c1919f1b6627dc58e9707123e2a74b7a8c2e9b673014a188dae97a3477c45c919f262a2a74176873d1b662f4458e4db386a237326d7d27717cd36b63208bb89b5719ac6b789d50d2d35ce4e284eb13c934c623595fe98331bfc73f4c03999660b45ba4bfba43a2eb40b84bf980863a2a5fac4eb12812fce47298e313ad2fc61438ec297df3b141788e9897db139c6704bdd8ff648aa2e9c53f19da15041d8439f873e174ca624b79aede5304a514b41ab660d8432b809d043e623a118c641233a5c24118431f863e334258cc04325552c462008b18952b471c0a88e0716812a469918bb9108218048cc922c92ff18d4bf84961a3b2524410e49318cb64182422c287108a29e42248a9c908b0a1c25e8881154112f6143865d097a04fc4228a63054624c40a5903c92635c3c54995c3152a064ca258a9c8df30a8c32e83232e7a3a0437c87e73019211614384bd027e21144fb970f152521161438f52897b0a1c37b84b30cba09dc54f8fb3206909de4b08355027e1bdc25e827725da5204498862f0c8e1d0c54d8219183222ec45c919f068e0a7c42281a084ef258413b8bcd2e1e300a13bc96125da520449886110c2e191c54d813f0dee30643a188bb1172467c3f8814b0a461af40d08277187e308225eca9112c204fc23d92ed126212f48458a9c897b1bdc91f88c10eca22e48cf88bb0c1e22f443787b9050e2c641b0897f0e2212f2548c13f0dee48fc45d8859117a21bc4b0800b25da381454e4961827e25845488b1b16222c7258cc65d0c6e08643d982870fe2266c1b0867d06ca07e41e5812f12012c4637b923f11762164c748af91c0a171c2e6951b16312a464b0813f163a28249cc86b1162e528c4b188bb1a62639a4b1d4a32fce22ea4b0c251027f04fc5fc8bf72b6e2c44b7a939915225c7c5f8495f910236aa09fcbf712be04fc34e8bfb06ae591445688a711661f3c8e38765302a2de43ab97b508f214fc5a08bec92bf04fc31c86330c822fc45fa9579152104fe5fb8bef17ea2f7432f8b1105461a745fd835712c2258c4af813f2a422fcc45688a70f8e471cad994a70af60d1c0d4815116f2085cb958d9f17d92fbe5888d7315222f7410c86410db61a745fd8bef0e0a5c645bc4d7396222fdc6b9869d17f61b6c3828b7928fa171cc9c88972e0935ce5ee8b1117df1a745fd83570546303c5f681511bf11a765f78bf51ae61a7404b4d7397de2fd432e863320692fbe5f789630cd65c3c5f687230fb6052c5ee973924ee19945f988b909a23c0c48f8a9117e22c4410f8d7297df2de4172c6d9241903ae08e80eb05c913de223891f114e46921abcbef06ae13dc5fd819317ee56dc9fb8bf889ef0d5c27b8bf906aa43c41ad8daba0e22fda27bc35717de13dc548821903262fdc1778cd116f2229c459875706b6471c3b2917706c62fb4190848f22a23fa427095e30a6a412227bc6710e42258c1a8821f21e235cc1ad8bf116f218e436b82a532724f143e687e909ee2fda1abcbef06ae2c445fc8193123e1fa41b1832d17ed369632e82870c6e086496194fb10f25f1c2aa867c86af2c445f78bf71b4a2fec6d5835712362a426d5d0f106b641c26d2cbef17ee3fa417a4da3b29645d46d0c1932f8d28f610c82a31479365e37694a31b2b53049844d918cce179491d47738af21bec3b988909b0f12045a04d7f81ca03ca6bac2a30db652c4a904d6988922c1a6b2d70d19e1356e58b840116c1354ea2394a29a9f0bec19d45538aa6063244ec5d7050e57246a7889d0c0e57826a8c32d2251353eae4974f1139211e1bd8846883746741439272882b106c20a862c9a9b106413c4d4bac9233e26a3c3a7173d35165d88449198d34fe56f869685cb1e0caea82e49a7b19147e886909a1b19146864d358c7e18e45ff4d2f92b24cec96641c186a20702363c6c7305134ae9dd88968153054436c82a30e5e02a4453860d3065348e31a864315e134867cb90f69a2f1bec21b4d0d842e18b2372c48708d21c2cae784dd076604443724cefadaa33e2139c27304dd1a0eb6a949d19f10016002868299cf00148a7424d800a0932667c005202933360029664995300148084c85800a3d8a63ac00518e931a60028fd698a300147d14bad800a38da56fc0051d4128a60029666944300147ec4a17800a3f52507c0051db909be002826e834b00140d245b9800a16e2210c00508412416002890493ef001468b49cf800a32122d3c0050b4d26e600297bc933f0014b1f4977800a47e24b8c00531a925b600291f692b300146f9407b800a01ea4aac0052a210bee00282fa92170014b274687800a) (q (ReplayFast.packedGroup 6 0x14402985ab0bea1a6472a82812f45003637683a30d9e3da42e38699050200321d1c047008a28747b2857d0b8e170c5194387a4ee22f44338387149e1a8436983a28d4354045198645008a010c1908327065a254c49182ab225a36d435089cc870f540493b88b9250e0e1c51586cf07460c841938cd1065a250447298ad12290e8e32286651ed2171c3358690870f0e1c1cfd27711724a1c81f94c911d90e1e322927711724a1c45d8859117a219c36783870cca3da42e38db4870f4f041cf86f50c8a54042c38041015e010c6da85c719ae53145cb87c508660e8c0998fb932a20bc452090792cc244c43c887f522fe0e1a3c8c7910f5655140864a41ac66541c5204db5808e011434c8db5204e2b7a6e2d0db0866435a469c9a51352528c45c928719a240fc469495b8892256a6e0c6ed282136a614099589b2b16f43768d949b1b0e5449a4d398c223db2699c9e50a7a2712690c60f25e5002e9618879001530465258bef94be249c4fa4bdd874e28ca4c0c0470086121cadf84e3130263a4385892e979f193cc534b71808e011433396ea94b7011c020804314b52d9633284d096bf197cc884b4982ea634c0bb4b3b8bca5f62597c3270646103a58ec36124e24602588c0cf013d2c263a686b126e92bbea748cd495c320bc9168332952f00046b186ca94e7195c316822321a925b629f85210a3e187c35e959c9223058469048d18ce214fc391959d0ea61ac435e87051a9e5d5c87348398cd225b2419c441296d1f9629b91bf1822212a21dc65f07ca110c21d47a3a84a4e3a3b0c72307e6195c56f97ee881f1f945b896f514e608642078b4908fa5f2c597440f8fca2dc420787330ec22dcc4688e4316be15dc30e918301322cecb5d88328ec323445af87a3163a18ec2bb87e516e25bd453982190ec22cba3d1c7a30fca2dc49ba96f50d6e29cc41c87f12e5a2d22468c7e527322dc23f2c7e530de2d244688b73122214f459d8b2f0dee19942688dbd14e61f94c378b490a1214e40d098b316392446c378b490fb645940a595eb0a722c72468c7e530de2d2429f91832e524e5c59d83b9165e4a2c5b247e581321f940a587db16e623448cc88b329d11f9604c87e516e6111c45394e88fcb02640c9986f169232243f248d1a87220ce4408b08903b1f7c45e897a8fcb503c59d47a3a33223049404795a05e4a0c88b478f8cba18dc143821925861ecc43c907a8f031fc48d092768efb40e4770817d1f511ace8cf95808bc3114c46844cda0663dcc7f64457819606621e0c3271dd10ef65ee84cd286d0e262a18002860719745889258824b03a4a1041198aea15cc39a9674815f3b5c057816b1d0e3bdc77d892d0ace127c77940af808602bc767804f009a01440298e8b19f239ec16a8519068202bc767804f00a234e41818c510685037e3398850815f01140218e9917de178408c80af07123a1a057c6b31c6a009c2f080471dca005c3be80af01be0f0c1de8efd1dc6542cb3c8ec10b0e115a06fc5e1008a010c7628e99024a0f0406f8ea902ca3b5a3bec16b1dad1ace0b78ed68233005402882b70d663b040e1811904963b5a08cc051056e00543598ec103861784022804317de3b140f98e99024a011c77281191c6a009c3be8e871e4a1e5c76b823f00fe02e471e8da9077a3bf40e38ee28efb0adcbea46b380860af47438ed702d619ee0b28e8a8bc3010c74c80471dca12dc77984b315dd115e0228ec50336010c74c8bef08ae3a1cbea82b72c661e8c3d5867a88af0af41c4c3891e490f060f982f11a650bf61e481330ed504be01e93d080ff0f04097807f202e115c17e8ea709a70314252c13d0331115e793807f202e0bf41e08ea7018a04bcaa086b2878342d403f901702ba3c9c097849f285e42ca183c0cb2a810b2e16586ca85fb04dc0978f011b1a0184ab790b105fa3b240658e57299e04bc6c680cb1cae04dcab790b11e023b243c0877712210bf674d90b72d3e134cb4c412f825e1e541e08f87060e3c9cb25830705fa3c9a1e0c12f094a1f9479383c11cee2b821e0c54f094a2a5c85a878f21661f94793849b215a42c41e4813d1fb6115c8578bcf02d2395c013806f0c4a023c76487790efa010406288332db220741e081ed08ba178494c90b8979f10245704457a16a1e3c85987e51e4e126c856845723ad2b860b48e56952f057479387e5a16a127c3cad0b30f1f159c85b44a58ad242da22bd0b305fb370403f9017027a0bf47c380e10f06484c90e8c51099e42da17ec07f202e05747ed90b50966040409380df1d4e42dc855854105fa59dca7e90b100d6395c73b8409011e0d743bc82ed0f290bf62b4812fa02e01fe6e28e5715c2062417e8a971d1a3e1c85b96d52162371c03f8bcf007642ac097845701c6059485a84090f1e038caac84a48f1f2294aac8cde88af42d40c482fd152e3a3422b805f274d129682f81ef04e2421a22bc2fd1f0e3c9c0c98dc51cae2b8419081891d1a42dc54b96d52162371c03f8bcf02f210241b087e924c24a1c24f84a52166115c4a582b72445115e3c5878f0ffe1f9422b845d2f1e320c29d4dc585fa0624a7e8e8c95c3062417e8a9726862b840b38e5695c30bf47c390b703123a3454b8dcd268642ac0b28f27216a5b548588dc700fe2f3c01d812f011610246e283070ede2294859878b1ed6) (ReplayFast.packedGroup 6 0xc2024c04700863eb200ac015001a295c4fa8a0d087e63bc2cf89ac80630104006804f008655bc6144015941a0034026805308ea11bc00a991922ca14d452f4015a60a152c39183f312b223ec63a866b009e01343248a0d002a01040218199032639ec814825d06ba059c34989f7205a071c66c400d809200c40068049025e027c059819b132207bc0238041135a2f942e184430a7a44fc06c89d083370124006812f013e0104057832503362572192c00d009204bc059809f184e652a0f7c991283a27d204fc09f016601040578047008a0e1cb7a89890c6a07bc1409009146626a49358443117a44fc43785ab2fe107be32e804713524a1443c91730e8e49ac4a9916f1465027e059804d0022005c0288053053a027c192807f050e12f447a93990726399a097c00d009202cc026801700a2014c097839f053a01fc14381ef2fb623d21cfc00d009202cc0978387008202bcb7a941b13da26a42e1927702fe11ca1c3c3252dea297a097c00d009202cc392812f135a0c94a0d8bee864b0134028829d11f60906143807e83df0134028842518ba5df404e83248337170c0bf87da825f003402485090165036626f84b70ace454a059c0b31486011c00a804100a202bcadb96f52732246447481c3142606b483a907908662682059c9a11496068426b88b9233e4a1c2e18041015e05fc8ca4049801a0e8c024804f009a004c0088041008606644d08cf91d163e040018551133101261d180130022005400b8983009201d6ba0800280932d544ce8017002a00440098983134a173402880530bee011c0228049132a150471c4049808e0114021914d2a9612dc72a400d801a1a7c03a80492d8649d40cd80b3260e1c14339804f008e011401b8041008602bc7d0911b2122445405a83bf073e116479e8819005203640908789025e1db407c912703e60adc51690ca8337013c029853f132a26944cc850709da4482059c3fd2d860e1c4ca40498d3e26b434f800d0ce6011c00b80410086014c0578fa1223644541df80491e7a0e7c1fe819b0722443a024c049056e003488d8047222a0efc02080af016a010c7d080750d3e19cc4a5878b0ffe116c1d584588093003488d8047222a0efc02080af016a011484880431f4201d434f8673006e005402880492a025f5479e8029024202cc22c8d3b102e07c40f7877700fe41acb4981c304823982059c047222a0efc02080af016a19cc059881908b60eae29b9122816718fc0218fa1024200a40229091006e1e243b6812f129607cc36d8539016649bc515439f816a116440b877702fe5a4c7f681631cc1012600b8053205641ac0248395221d0126022909103de00ac0239115008202bc0218fa1006e0dac02497d51e79066e201912280930efc05a81211156012469d86d910024bdc1d540758d3e0034339804f008e011401b8013002e01040218053015e26a43239481073e4e6407f902b072a357c7d0911b2122445479e906b221e02d41df80d90242066c0f7836b00921da469d875910020ffc1c2840500ea0eac6538a248b87010405780470086170a34fc00d008e010428880ae8b87655c7d84511a23610cc88a43a98a622354af78936873f4e64028805316aa17d471f42f198fa1412006c05100a600341cf82f116aa0ea44d48e3f273217d21d4c00d073e0bc41d1c041008e0e8c5f242f194be0bc44d643a3808202bc027804d008e010c028805309be066429f82d51af210cc7d8817f1fe50e7e006839f135a295c020804509be0624335903f1a9a23ec140927319a10e7e1cf8a1500a2014c5aa8f93075226544d2804f008e010402183a312661c14607872d0a0e26646d993de8753013c023804117ca14fc39684de873f01440298b551f26013c1cf890f0e5a0ea426fc041008e2f2405780431dda05f42198fb0875326944cb997313310e7e1d4839f134a0e8c44089328747013c021805105da0c9c08583411f210e7e1d4839f0e1e171c5aa83a31ae628aa1d1cb550b8e0e8c4408bf512710e8e02080af009e011c02882ed06820e8a1d4c041015e013c0238051138a26544408341126e0e8e1938dc4873f01440298b551f261c8402080af008e0114008801700860fec1cf89c5132a257c4d789bd0d9e0f9431f8531101222bc453963124f6085c2888ce702fe39521cfcb55008e010c1c3895d12ea0e9c7d8810b110224ba1c3c011002e0fec5aa804700860e1c4cb89d7074e3ec4085888112710e1e3348b550e424e149c09373134a28ac34f86d7107a198cc3a8d0d14310036006864729020bc419fc9a52b72241a178c64729024e640298017072a004c02780ff008202bc02382f1086637bc89584a322910bc619f801700a60e54815913105e241e219fc041015e013c023805100a62dc433384df067e14146e286a122a50bc6023913f008202bc022805100a617d48ad85ab0751003602080af008a010c028805311a649dc45e88b910ce0e1c006839f0b8628743c384331f724264178895316e217d41d18a328f0f011c02280431c5e1e1c4a98b711465170e94385c28d43011c0228043227e3ee484c84b71c05170e367903f20c516ae21985af21310e8e2e587870866456a1cfc39f149d003693b88c10eca22ec42c8665008202bc027804700a2371400683a314562dc41a043a3808202bc02380450086)))) (q (q (ReplayFast.packedGroup 6 0xeb600686e4875700347e843a9801a2eb21d1c00d13a90a66006829883d700340f5439f801a5d721c3c00d082d0dde0068680868300346e8433f801a362a0efc00d03bd0c96006894e85e3003446e42dd801a337216ac00d1b3d096600682dc848f00344e74241801a36720f7c00d31fd07460068d8e839f00345a741c7801a36220cdc00d121906660068d84825f00346c14107801a35da081c00d1309036e0068d7081b300346b740b3801a359a057c00d1ac5028e0068d60813f00341d64069801a0962029c00d136d01460068d48809f00346ac404d801a3552023c00d10ed010e0068d40808300346964025801a0092019c00d00d1005e2ab90d88027112c45440118cd218b2006c0a3006600440208043002600344e6804d1226027c29785392bd6066a006c033002200340208043025e010400680330022011c02184db0ad6237a009c0af0146014c0278505138a004c00b80512b6e4e6407f80b3121102be00680af0c8e0662057c033001a011c021873302062512051c033002200340208043025e0044020804311be00cc006856b008e010c06c9160809b00cc0088106808b194c3c7403380220104021892d1d15005664b88ba80230054006804d00a6004423a821f052619ac9994011806602bc329814b014600440e39199118200540278047008a005c021805100a60d0c9cc873324960e5435886b901b6059c490833f0b8a0c6c46d40af802a462400640a3814656dc019c011029600cc00a87db140a23d43f88da52332290c460926b14662dc452798e912a5028e0e8801500664bb450283510082010c4968fc708621d8473d4015815e00540514199809a014c3298470802b003400a804d00a615c40b0991d249611c2051c0af01460034020804303322c642b58cf88333052c0cc8010833700444b489810d39028e00886f7015e052c00680410086028c0e889a92eb222e48cf94a70fe2248c47a835103362b4c51b81ce8337004437b89a92eb222f440886650e7a003421f804706ba1d848b789890336572a0e8d4270021073e023804322263e7425b911e838f529c3f888ca815f052c00880a30a1614f40e395b7015e2424adc8d32815f00342b280a3029614f40e395b72732005c02983950ad2004c02780ff008e010402180af27be05f46ab8f0c838f00342b2856900221cf402380410086066473d80af27be0d740be916f1f621f6c0cdcbdd135106663ed89cc813f26bc29789cc80935d5c297908480674594006804f009a5a1c02080431851005602681030059004600a80330092027c02780130022010c028819b038e220419c819911a2254c49189ed06465d040ad89cd02a2042c7ac4199809222040cc89492e82270421781a08333027c024819b038e0d64006843f1102014402783393162066402280411d5506665aa80430502091c11f8199039e26f448a832302163e420e7cb5500a2196c8308d6b0d9a1b5c8c58a18838f0d44440804d00a20a740e38a43048223d20e3c04d00a20a740e3894911d24c548cc88b319a206820e3c045008218cc03f82871f6a233c10b83768337066c04f888112a61124527419b801a01244408b55087e5d040cd8003008202bc02380450086423c87c8f99220212dc4de89370cb616bc0bf82a5252a1eea0cdc0130022010c4a489c10336042c0ad89dd02a23d6a0cdc53f220d06664a4894111fe196c77c4049921e0034231801700a601240cc853f033615ac0b0815d072254520cdc04f0d05066602480a3802600440ad4049921e0034231809f0082010c08388df0ad625b4947870500a2013c1a08b550e42004400b83fb12b2028c02492291a3d028e4f289a50146638c47640498d9e01244d783a912bd01262178049125e14c449c4107801a15a4083412f8ad23a2a083c04117f1028e4f284811389027e028804f2b6e0d0c04f800d009a0114021805308e24dd435886b90636040c051856923f5040e02780530aca0bc2051cb552dea027c029800d009a11c49ba80450d62014402795b70686010c35c831b2732005c1ca801301fe0a742f9993100a2013c029804d05aa0d0c022804100863cac8428caf14b6160c567847d17e60d7c806409fb2624e645aa8721001a004400b805100a6118c334864720320fec31685f5199e338a019c00d009e004c00b805100a6027cadb93992dea24ac07f8395144a40ac47d81ad0066028c52b83432dba24d2019c8fb009a0144525829d050e416c0198f1c8147013c022804300a2282452b83430d7244b44ad409f801a0054081856514be028c08389910a72027c02489d0820f0104057800d002a040c2b28a5f0146011c0218463135a304429e89d11d164f7c0a5817d1f62282c1d388fb321a28ea081c0a30082010c67c40a3802a00342b5856916322744023804301460366434914a81670d0c6c640a3802a00342b4856b22c1027e02080430a7a30f44fa40378ec6156a018c5352281005600a803116aa0104057804f009a011c02280370086335404f89a9118628cc05180a5110206644a981931d663de482081d1039e040c083906c813f0034026805308ea19a42378b550e4201449cc901914122c242fa80db326a3adc66740318082013c026804300a2014c0188a1503322bb2018cb55006227e40238043136626641d38fb10216220449e40318a6a) (q (ReplayFast.packedGroup 6 0x4d47f3831d0ace13246ae963d1e6a04ac9a990f9007e56ac87e80bf00ee0c1c72f40bfa18e07cc0fe8201017e423c854910904c643d203bc0771e3e43d2182d64b060a1e0a09ac37f2c9a057409a437fa0520c74b268fe701c2431c0bd8ed721e2099c0fcc35f00fd038607081f8863b0384b25813483f351c487840bfa18e07e405f4115822a3cd205fc0bf20d1038607084c9026b3cd48808115893e4412058c0b70162397ca7e8ed681c304d407084cf1bc60454182c47324390696138908e817f431c6f181f303fa080484790a9034a4422015c3d9017e0c7401540bfa76a159487e83cb077e442487c84c52ce900ae7cc83050966051c79a802b07b20dfc1c19029017e0f540f681f7006642a4066817687ab3e64090910b05da01e4bc693a68707051c471437f828e0f644718172863b0f64b2684c91f3e05cc26488f0860b0f6418281410a090c161ec8f9f205202fc9eb8f350352431c994831d0d8102fe05f80b7016243f472f8ed7083a0c12175c597138d098e17580e101c6098c1308df485d70c941bd9514857f19cca934285980a14bc61742838a5a14e465e424f8ce611da11ec20f0b3a5b24a8542358c4208f42dc41a5aa1600840d241fb8ad224120f7cf77053907a62e3969a8123540c04841dd8cba197c63941c98b9210da0cec4ed222d054e7238e3502fa393207bc5290b5d03ceca89357230102a667d93991a21023e0ce80a902a603dc28581dd011e161c231864908465df40798f57204e084c120835903923dbc0ebc1692a290726324977b03ae0ffa079c3f10c92016c2319375249608b47ab86b70d7205b40b781670426566c2ba977b2c0e0e8cbe1813b01e60092047c58702a603dc054819d03ba026c1bd83cf242e023c231924b02da15d4bbd808b039207a468541c98c92161c0e4829103d319ac8b795e524d2640a0e4c71f2322217c3de90c5042e19ac316408f8b0e25cc1fe81c90a5e2dd452c8a5d15ee023c68841c983922dd45998dad14ed0726231847d0b0e25cc0e484a909ca3dbc0ca866b03dd0776054815301ee161c50841d9813a63e417581a28393208c41092fb115a4644a028af683470a4c10f92f882a7068c0a881528347149c66a41538a16152423e858712e6519c93d81a303b25bd466a8e4b039241f40ee81ad15ea63bc0a941dda6d62dca0ecd467107e22c4357940518e60fac56d41a38a1615247fe4153865a1f0c40f88952b6612a42c5871a811f06b431e808f301103de0ce847d0b0e02a40ec80f702a60a1c57b865300b629dc15185870aee4dd457a82910d621ae42eb8c0d0b222afc3778aeb0cde07a4ba689e12ff6044c6c94153833a11f40a98a7704325f2c59941558fce36820a9c0a9033a03dc0a9847d0b0e15dc57a82910bae16443778aeb2a3645bc03f83d52dc1054e054819d2e2e03de2c3897307fa2dbc5788dd91492291431e808f30120682047cdff04320a8c23e857705060a140fd885b00960e0c1bf87c90f86023c3dc91c70ee203dc8629315069a05540ee81530ef21ebc0d1875a83f70a14141863d06565c1c04787df07065aba0ecc52f0b0e25cc31c92b2833b161c4b9819d0c72617a0ced6f516ea0544bce94a6815308d40fd819d0dbe142c0ec85890152229c12796f51866625439741d9815208d40ce885529520764b7a8c3283b30a8c99840a9833a08d4c1f850b2dea30cc31c98950151068e0ec81a2846b07ec0ce86df049e263c4c58aa10c7a06b4151821908fe08d498c8c9303fe023c07b8dd5058508d615181ad08fa1b7c3db87c71a3a0afc3868c30811f08640d6863d0eda1de4047971b046907662d681d8811f0774047415584320a8c0d6863d0dbe269c6d88155011d11fe2ed8c3083bb01bc1f781dc849f60b40ce41fb88fe093c0ce863103f630cc257c52f015107eeb7a81fa881b149c958424f88fe067436f824f186614bc31c840d18621cbc19688ad191a21643549950881b0674619852f0c7210342508de4881b26d4618424f985a59040fdcdff15410676590863b0a5a0e141f38925125215dc45b847f26fa568441e883b107e171c0fd83cd100e2084458840d049e12bc21f80bb025a1da43d2819d2be219d432c8b6f045a1abe3578b74845b191c348419d833a08b40d745139bee344a0eec47d04320a8c4d3834d0fbe1f8497d883f2322128c28941a783ba069a13cd82f03c64d9c13c4759adea2b22373cbe32e0d003624391dd00191b9659b895502e51b5e25984ed0326413ca1b8f788d67191c133826f0d2d1a8636784ed27c91a7e27685a48d3b14ac964468399463a2a340ca1f0a6a622a32dc47b0af21bec55445f7844243322f9cb5b081d170ebdb81748b5f114c93c887100a916aea3a962316bd167e5ea81a08b070134239455b9ebe55ba18cc6b10d720c622abc5270a662c4a00bc017203d141e8df8c70837f0cd40df8e2a802b1bb400a94a289bf10fc34c44738e163142072c0e501fd11a68bd857488b7064c6d0841b0fd21a8c35941ab8d9e116a02cc66708d20162005c65d001504c636886ed05460cb4a2582f52e3e482423981310fce22540d5836132a202f42ed954e897b086411844b783260d8c48f87e888e70a8c373931a88b70c9c511443180861fe2006c00d152d105e0068a72880b00345fd43ff801a36aa1fdc00d1a79) (ReplayFast.packedGroup 6 0x11ca165c00105950b1600082c50d95133e5af8cff13610e3eacd93670d250d9e10e808f15990d4e071890a85bf114c541425f8052442a02bc0571782025c5e2864704be2e74b7a821d09a62f1c4878bbd176a52045d48a3d1605025e1b38ba9012e2ed416f83671752025c5da825f173a2f0c3678193071e08748318353114e2c0c8e39433055d0e3e02b8bc106ce2ea404b8bb50326267c5bf86a5171d0d9e12f8b9d00ae2f040a884d3178e243c5da852b1c25025e12f8b9d00ae2f044878097178d0b7e1c78bc684bf097c0c9825f05be503c5e242df9786097c02b8bc109da191c2a784b3290213845e193f31605097e5da84d3178e097c5e29931175211ec5c796f531c6087212fcbc300ae2f042698bc70cd2097c5d4959d0d7a61245bf8d190b8e51f410e8d15029625b212fc52f09d21bc402b8bc109a62f1c3348b8f1a8e4c8cadd8bbe80af133c5e3858700ae2f1447e82df04be2ed216fc2df173a015c2b142df80ae2f145e186cf0b0e133c5e385410a8615545da40579786161c2678bc70b162ed402b8b9d0a862ea4aef8b8e80af162c5da82df16fe2f0c2678bc700ae1c043368c3f0fd65bd4bfc821d16060a1c19683668b170b7c5bf8bc30b0e133c5e385412ff22e740018b03067613a49f842df899e2f1c02b87010cda161c16f8bb50a7e15045d48b9d171e0f9c0c8883d32d90b7e16f8bc28ac7064c3408bc480af2efc3398bc30bde173402b42dfadea158a02bcbc300ae162c5da98ef03260b7c8b1458b8b0e133c5e3853f0a8256dc5d48b9d280e2f1212fc53f04bd161e5e18587178a1b3c2678bc70ce64e5c5df85ef0b9a402c10e80570b130d4403b405797862c0c19d80568b0f2f0c2678bc70ce64e5cadb8bbf0bde2c0c19d85cd00ad158e10e81930a9e246c6d08b030fde5fe43b18b7f31de114c29985628aab2e3c9bc8ba88a23000c2b844cf8a22133cb7a97f9043a10045bf45118a2223043b288b9250e2c0ca908bc52dea2f0c10e832d2b05133e2678bc48a23528c5e144d39786134c5c78ba90dda199482644d3812e2f14adb95b91605133e319809704bf2ea45dc8b8e812f509c1c78bb50db2570c5c78b9d0cca1bdc12f88b5012e18fc5e098b316fd097e12f88b4871f0e3c5bf86d9099d0e3e2a7873d071e2ea4a139304899f1e8c5c744a5974202745ae447f8aea0b8e2a88cd48407081c10182e288ef084470f4437866a0cdc019433f861a0cfca0f44178dea1a6a1ffc65307e66474c5581671fc50f563398fea8797390415e8e52878f33140478cf6878b0cb459943bb865a1bb45928b91161d0e0e5189165231a44ea1bfd16522c2126c89d43798be6434a18ecc2904ce448a183c2e105d20aacb3e40118e420042100c2011bcd0b269cc8b172b6e103c37682c916262c3c33287411172467cb7a827714c650ccae142c9ab6e5bd4531863d04322c3c1f595ae84af192c12b4299887e564a131c5770af2305a11ad0eb093e3cca100c49f1e8907ee2888eda83e75f5c1c883d70ad907c614c981883db120477341ebb1de4e4a0ecd41d18610696a51873e827b05e4a2b413586b201da095c5c50ffa1702093cf310a99048eacc97eb0d31047e2468378801b1c8c0064119b03e076208ad93111a1041630c823481c31b445b540d38d86105a061c6d31c850136026811e817f44ccc5440bb8e4607aa058ccfd011e332a028c32500a215b203cd0cb22421c4489340778056440405b8114805702fc06990290162153c03b8f99016e3cd40908029007601e40bc8fe721e2441c05d826721fa01fc88280e1020a0d7c3b6876f218e20643c584a3028e252c87a82b707b200acb3d9069221208341e380c30812397a082c0d3205201dc7cc81791fce02ec87e9107077e0f1487c8dc321e903860f881a481a704d405fc0bf012a40a205fc0b71e6a441425190f507b2591a05dc0772daa01e205bc0b7017643f4069813d2d0e441a05dc0b700ee3e640918fe7017603140bf8ed6817702ec76b81231fce01dc0bf8f98817702fc0918fe7087e046405b91070ace05a47128e5f21ea1094733806f01760f14b36813f0eee02dc2b381691cbe009c09e80771f3200ec082876903da1cb4441803300fe0f8480040bf81c244041e48e5f0176441420481231fce59a403b8f990076009c09387790eda3f9c03b8f9902fe3b5c878826704e202fc03f4119823243d4095910109364412095c12b09f6018425280b6825702dc4739106823302dc08c812b026b159c883412b91d6046608c91068247057405b4119816e05747f380e11cbe009c03b8f992202049c01d817f1dae43c4091812b0ad2046487e82670ef202ec138807f017e1db2095c4d3016d048e6f183bb079207ec87e411980de15a487e966b220903860b480b780ee3e6481480e10232440403b8f992052048c01d80e3220a058c72f80b700f243c4b6a826721fa01fc1e4840906be431caac906919be3d3a08cd02900ee3e64070811921ea0f6409a81410a0a441c07180770a7a656c03c4119a05201dc7cc812b220e04d42b290fd220a100c1e29029016201dc7cc81230076378c72f81751692038c000807921e2099c03f835f218e0b2408c95592212337c0ff88a4826b33540a09029220a1554b1290fc8257058c070c1791fcd02fe0f8908e80ef441c1bf80e1218e))) (q (ReplayFast.packedGroup 6 0x9dc13e92450b2509f631e8b4c822f5bd408b95b700c64e6413b827d05932d345669717198909f69cc80632b6e09dcb7a8117087e164c098d24513b627640988b4684ef19d45a141ad878e06b45a34117a732118cbf580630ce6647413b856b2b6e5bd40b5816d1c76045c10081ca84ef56dc9cc846300c619cc2b884e52dea072c11cc965022d072e0f081cb196e2d342898acc83c3103c56485131965072e17a8a69189a2c9208bcbff18122c4c4b381311809018e9cc95b72dea045c3238a0900c64e94b9497b90c3e0e3c05496d5092615c46a581a787f218ac35c852509fa03640f096ff176e044c0d38024815315cc2b68f57204e051402840638a7a045cc8e864701520b24b7a834b2b6e4e6438f827704725fac235856908d209f42ce81650a364e9c2dd806308163b8c0be910f1f562b7c09c930d00fd018e0a981390d36396403181cb079516ee614813921ca448c1af8ccf00fd16762b48647323a11a4adb8fe302e24cec90e8e8a88d3059cb218fe2847314f41a582770c8e5bd49cc871f047215d4bf290370cd616e47334239b23a191c0b0816d08d23f8a08bc0a9022e124c29e85690471124e9d28161111d08e611c824382c201da11cc34b04ee4e642eb816d04721ccc30b852325d6399a11cc6b708d2148a08bc0a927320d2cb7a84930472570c0b8827729fa045c2ba97e51c625d9400c85ba822f124c0b894fd2b860d2cb7a8b1122f6006408b8e8a84734e64054834b2dea0b2424982430a7a08e40a58eac84f3019c02f8470847309dc0a582792fd63e1413e82a3207a199455582390fb2316213cc5752fca40dc6a181671ccd090e24993992dea0b24adb85710486018c0a381cb17bd090e2b980db27325bd4adb824325461494315861f267609e2249c493274a05944474493ab6e48749cc834b0a7a09dc1ff95b10bae039c0b7846926763a2a234d7791ccd0ffe0a08468859356dc20796f5069656dc9cc82c909260ffc50486b10d72167410e85b514de258c53389e10a7a036a2ced3992b6e0d2cb7a82c909260ffc2ce8a090d62191c2248c4d15f616d45958667071e60bc06d853d12c62c8a2cecc4d1651124e249819f2ad61aba1ffd5b706965bd41648a71189a2cb21a5c3ff2dea194cc8c83f31fc65cec0a5924b2b7e56dc9cc871f02ce629c2b4834b00fe17c456f96371cf50d2e1a5840f294622e48cf84930fe229c2249c287033d0d2e75681adab720682054c34b274a570c2ce83fd2b6e4e64b7a89730e4a1c7c2e48fe30c3e0fdcbbc8493071e06b45b08c5f191e02a4151996f09d2196c6b241ad835a29dc5588abf05222bd415184e90cb65c3457541ad870a0ff40d694a910ba209436086430a26103a360c513167d190e23d84e920de12b481b856701ea16e40b841ad835a2ccc59f840f1a1611ec27488992e1a2da2249d5c312e6348c36083850c8644e436486c30d4e11ec249889d193d1b26558885715e917261a595c30b3a56dc9cc96f512e6185c31786470a4611e436085770c861b0c53b8ab1157e0a8c60c8a8d0b925ce457545c98b921dca361d5c30aee144c10c8b33167e21ccc128b692e722c32360cb61043a33dc62f8c8f04320f9432f8873067a33c43e697392942015a321caf10a262dba2ebc73730061ce21a5c59d2dea56dc9cc8725029605640ab834b043a175c054434ba7320d2c53b829115ea529c3ef92fb248647342efc5c72fed0d2e28982191a160d2c3ef92fb2486171ca8d8ce48baf4e64adb8b61054656043ee860f0fbe65bcb8e81a90c86086462f83e52c6233c4c17916f073636049798c8e8b3b56dc9cc87250b3a2d8460f86532b7e0fcc0548c8f1fc61bc42748e708b3b56dc9cc859d1642492c32995bf07e6103c59f8fe30de213a40b38a110856211c5b7459d8b3a175cb8f8c308baf4e64925865307e63f8c0b38a1108560dec8c8885f0f96264c0d695b28b3b5bd455086532b7e0fcc57a8abf1fc61bc423d814b1a3a5bc22c9c40f034232ccb8b8ac88b1f50d41cc96d702450bf619e887a838f062c1958362835f570c29e81c70b39067e10e85df0da2175c2c985bd2ad6491439d897d117a22e41458289065a4bec8cf88c90b1e0bf43d4882b035e067c1a346af808a356a34dd49d0d03592c0b8457b8cea1d64b7a832d1582064ca258363159a1fac42c857d158a15ec4408a7e8ceb32cc22495b900ae220465b463dae2e2b3231dc2152cf918e6037808888333d5c20c8647002118c637d8d468c331b849df45f793ee1492288c6f109025fa4cb644db89b614fc28842b18d7a61220e3c6c9056203bc0e345f38f422b0a2edc2a509020544a43879b235917165ec8af530ee3442292c53d156a500a062c0c52d5614922d7caf5064e2a322d6c16121dd136e29e84db0ae616b4ae18161005616ba26dc5ad0ce614f4adf85c5032e15ac90784da8b8b4a8c99d853d0b5a33e22d7c53d2e52121cc5784db2d7215b22d6c6730a7a56fcae181252c6a37249ae45a7a4ee31122cec70b0b4d165e36791cf23a259122c8c7032e5200321cfc351037e3cbc32b809d020e17dc1cf456382a2361c45396450c02158a2c5c5d326d9161e78c87568ac717fc963455581662d1a1b7c3eb074e3a24af4417b9d9a05ec80f424d86de09322a0c1a108922a1a12ac6210c2245c412a44d38986) (q (ReplayFast.packedGroup 6 0x4e64366803717ce2a741ab8c1b05462adc23d85771bfe308c60c85c72a362e0a01bc099006e2aec10e9967155900de04c85330a265c1c62d8c8b0fc21104a6e8036833b042432396f52b6e00b40ce8bbd19aa4e64c8e858f09c23f840c980e921c5067608495b7081e5bd40ce820114ee29946608a628403103c0c9802d04022c846cb8447131a63bc2e388490502137c2b04201881e00b41008b330dda0b26c778533282108062078193005a110462698ef0ac2213c40389fb27322d820ced6f505910426adb96f506120424016846d05924e6488d819306ba411cb4a820110a217e403f915b2a360de45f8807503410426184802d08da5bd4adb8109034201d45a98a7103260bbc0c690bd06b6411c59c942d0339042618495b7005a042410c82870c6e0d2c04c8075164e2c5432f928507ca0bf21a5c637050e064c1308da1123a0a8c3f6840f10de5e2c5af867f165661a457d4109a73256dcb7a821d0212103c532885714c50426b7a834b00ea2ab454e86710212171c76187012a36064454487ed165e6312084d6f5155a042410e434b805a026403a8a6a861356dc016830900ea3a7216fc94305be2a3c2258a9a867b086432f844b050e48f431b887b110a467c3da833d0eca1fc41a3975f07ca0fa41f6836505520a9cc4888c685eb01d457a42c9805a026403a8b2716b22c546268a6a856b150c2c8429d8326176a13ec667006617a40f8427b8db64e3c459876511621d8c8df8455172503fe229819301fd09de75c953e808b5bd410e802d1b4610040228c0a84c356049808da084730c8cac4422d8e0e3642104c05b004908160168cd480eb00b403a8cd4840300b440240ff8a5246cc9cf4075805a63bc03a80ff056e00b40a198bd0676064c1ad902e81ff064c196802d204250bcc7790e080eb5bd40c98075065a00b448d836305221facc77885922fa1c6c37785de81cb05447834075865a00b400a404b80ea09dc6ff85c701ca012ca8d888119761f8c664404b854642145d7804b2c224c52072c0752e3e09da06ad8071e8501d6016857a80c70a8c59794a100961124645402d80c6220401680750b3d033e0a096dc805b03540678063273256dcb7a99310e3e191cc8e890f0cd2282480c846308d6048c358802d0b724a3c2b486b3080a19ec08b40d5819e018cadb96f532621c7c06a80e50c8e19a4504901908c61ac42dc928f0ad2101456f98bb051d03960319399019e5b8c14080752b6e5bd40d0929f2ec22204102818d0aa65f64874958b15c9033e06780e500c64e6438f8647323a243c3348a09203208b4358821301fe09841b98d3e81ff17d4b0383db0aea03a60b58116819f01d4067806281cb01d40318419019f0684224949e80eb4e64adb96f50472033c0ca856901ca05ac0b480ff249600841cb8e6700ea211403f4075819e03940b5924b040208e42b480632b6e05a49cc819501fe00841cb8e67027e065c03a801901560574b8587392dea3a54339854f053a13e40339077076208246e58e49229a189477e40e58472033c2b4819701ca1ac403a80630ce64e64b7a871f01d20a7433894d900ce097408b839908423bba074c075022e018c03f939900ea033c11c85690ce60f3c0748e9f1eea09e624f8fc881d30f6cb6840cf80c6080433996f504f6033c2f8827c819f018c03a82010aea09ec06795b7243a4e64c98807f04f2194c02d82b502e203a40ad42b5883a045a13ec8810235033e02e80cf0d3509ee03a80630aea08e433993992dea09ec03080d501923e9403f8e8b1a6e162c5f8427b80ea018c2ba80e50d6219ccb7a871f04fa01fc86786532496536456f827b022e0594147427d80ea018c2ba82390ce64e64b7a993104f2492c22f82b502ca33b42e9858b072a5b445f89167227a128c7aa427980ea15d433995b722f609e4238834304f90ad603a85752732194c02d96831d1509f603a80630aea4e64b7a83d107be4a6c15a40e580c601d49cc95b70e3e4dd439b827d01c90ad65f885d881cb19cc072811725d60e5c44082b481cb05ac1ff80e484fb4dd403182392b6e64c4382874904fa424c850427d80c656dc382833b273219cc38085ef040201d413e8407195e0b248b3916309d614b42748c2285934e64b7a820917e262e213ec6730bde43a4872852d041108e603a8063083e15c42b6816b04724dd47db81168473018c35886710e990806ba0806280eb01d4031402d8aca018cb6e903722f600b4358928e83c330e42248b888397211454d408fa2ca4564201913a80c7072c03195b727325bd42858367011e086423e97cb18bd072eb878062835b5fac08bc2011a49018e9cc80632dea56dc0d68277022e103c56481e11bfe171cc91411780c65bd4adb939904ee072c0d680c30c8e045c37695b9047209f444a917324ee2c9213ec0e10e262d142e395a88473018cadb96f5273209dc0e581ad2b7229a4c8e86730aee045c2728575031205b45089253103a0eecc66823883972d34566971f199106b613b82c904ee164c0d6819f8e32067a098c66b1a7d045eb7a95b700c64e6408b846304fa06b208bd39900c604c4adb991d0ce608e40e58a090d6e045cbf585690aca1c7c13b83852076080418281651f5605e47f841e183c23012098d5b7087e018c9cc827d198a32c409881a084fb56dc21f80632732) (ReplayFast.packedGroup 6 0x2a1a018c09714fe00c4544409794fa2a240048a8b09da4aea018c00914fa13b4545803114f214dc9d9943c806329ec01880090cd229f4545870102b226ac04b415980121c0441c866914fa2a2c2f28b3b04b630fc7df884d17ed00c60048a7d15162a243508a790c9213b42a78a85111a0e9c270803082ab002429a8a8a826b002450f8a8a817f002454588f714f5013644080b50cd6192409a80bf013a5c9c81f947d0526068c9f3846107ea0fc40aa81cf041e00cc08885490e16087c0ac804f2ff644b40f1804c82b31c2c24496832551055644080b502a902fe44080b5017e05562a580b509c20dfa09ac297084d02fe44080b50cd6192408f89f700021c2c2a4913b1c4e459424d847313724584261942f08c902d63358649211a118cc819955084662d414a82410c4e0fc405280b5039e047c0008735017d047e0048134816b19acc8182970c92118c21180a5266e243c1f895e50b8e3174c5a82db211a153c339835d01fe09fc0e69551223644540fd910f1db61f141b580b50fe502962319955014a02fe2ba816d03ad02963359903052e19242318423014a4cdc16d80bf052a090462e98b52bca65548468069023e1d24a1b80090846189c62e815500020d640154155941e3a2a08fc66b260e470413f86b10b6e16a4b0340a585b619ac05240ff80120a442278c551b5a422205fc66b32060a5412088810a990296c8182950a9a090203ac66b0746076a022c5250a7a4854b9484870e1656fc3918075008a136426e83ad2ce20c142b781612a29011600484fb09fa4a8c30f85f70a7a011403b81f106b101d600485252b7e17dc29e9215254606bc06d86e900ee0d640b08167037615c42b98f0f16b90116004852525465ca40d780a90dd2166c0d383ac806f419c853822f1cb500d60ae8522805b1fecbb240158012042c5ed4009802a00dcb7a8009005a5fe466a8035081e2b2455683eb0a4e2b6a01ad6f5001200b403a8f4914d1005600a80372dea00d454e8a9b00ea2f345314035808a00dcb7a8009005a33540528bcd017e2b2401a9399043902fe29996f5001200b403a98ef318629a2052c015006e5bd4004802d158e068416f8e64802b005403a80372dea00241028ac9155a018e293844b0ecd005603180372dea00240168a6914d611f400a80ff14c50056b7a803700c600b4535800914d20054aef8a6480c7000401b96f500125fe41aa948112c218bc10280632716219456440638ce600dcb7a80091526072c2d58a8e808b00b466a804500c600dcb7a8e17107e1d8ca3a8aad005a3aba031c045006e5bd4004802d15822b2403a86ed14d25fe41648a9280970cacbf14045806e5bd402282f514ed011600496f5159a00b456c852708fa5fe4550937124f621247578af4806f018cbfc804b081e011401b404b805a335401b802d1e9100de0168cd500c60024bfc8037009601d45a693991686002403a802d31de428405280bf0cca2c9205fc00900ea2d1437692c3112a61a498440a581c21984961889480970024052840e806f5fe400480bf081e00dc02540bfaff2002403a811e80c700b466a80632b6e02fa086c661188502fe00480bf0aae04345a6811f91024282086c40f005a63bc6e040bf801202969cc804a80c701140318355000200b466a80a522d200fc0d040a5805a4092031c02d19aa3d242074045805a28f466a403f952a055201dc4ed28d2537c75840378dc64dd200ad7f9081d003e01f803b097d00260168cd5006e0024c7695b70326003c7f098ed07e6194c01684e12496151c7f1400f806e0024c7683f30ca65bd4adb8075002a2ab455d82a3008a20e43348a092032085c92593991fc60e3c35c86cd04da20bc23d8ab702ce087405f8157070e1f740078ae706da5bac544404580ea00dc00496f52b6e0054556819331da0fcc329802d0342112c0018671033654e40a5879521760d6c544401580ea63b41f986532dea0a8cb8382610fbe1f740d092fb0f8e1f3c41c86691412406492593991fc60e3c35c826d02ce018c0ab838706f646444408056801300dc016930502965bd4adb811f00ea00245938a6b0f022d62004c11f00ea5bd4adb8159033a00245389399033e0112004c19d2b6e01d4b7a8037005a4c140a5819314ca0564a5188bf0f3a06140528449118a060c01d88b9233e31d4642821701b6014c1a7854b06d20aa415384b300121e5c00a8331021906760ac94a31172467c01b802d28664c120acc19300ea00dc016930502960fcc32996f52b6e29dc4948b33124a0bbc19e87f1161a2dbc3f087630f3a32140c280db00a6152c28c98ef033a1584791916f086a10cc5b089bb16d1047e0168099032656dc2078037260a0fcc32996f502b22bd452a8c7114a20cf4c5181a110aa321406d80530a9614640ce811f1e460dec8c88cfa833b0db4262842b02be058cca24159805a02640c995b7081e00dc982815902ae194cb7a819d155a132c3c786e7172606843308c8518c6036c8b78d810a95067601695b7081e00dc982814b0213391493b4037adea56dc084819d006e00b403a80990402064c17e85333146212418491bf2956141c61c822d0dce1984631430980ea00b404c82fd040214cc42a88491a2646fc62d42fd95ea2a7455686650a6620ca100cbd1186100de01680750132064cb7a8bbd1412))))) (q (q (q (ReplayFast.packedGroup 6 0x2b3419586db13de27cc664832d2c8a22b445987c70eca56cc16081a9034602746048b1d06c602f40fb8129051a553c3df87a71f9e06c2253c4a7035220bc3ee87c72b663322253c315159a0cac36d882f2332471c45987e72a42331439484a70c7e18ac6048ba108c62bba253c32b062a2b3436d87290c7e302404e8cc91b52129a18ad8a5234e0caa150c2a130d9076666481d906fd0086010801902260c5200ac01506d502de0b580b6897f12fc60a8539076116761f081470065164e15283588b23059c44f458f8db2418a12cc51704b1002600485c480930024024438380120e0a2c5c00925bd077600481dc81630024058428380120a0a2bdc0090c250a1600482848aef00245f64557801236ea2a9c0091805151e00485b08a6f00246a2452b80121d7a294c0090c45140600485008a0f002489b44f98012427227ac009146913ae0048f7c89bf002480244d98012425a265c00918a913160048e82898700247bf44bf80123e321bec00906f912b60048e92894300247d3449780123782249c00931f91226004975684d70024135447180125592236c00913d511ae0048cfc88d300244a8446580122532230c009130d113e0048bb0888f00245d244358012272a213c0091875108e0048b30883f00245794419801230ba206c00918dd102e0048c9c880b002467043f5801232aa1f6c00914050fa600489fe87bf002466343d1801231ea1e5c00919790f1e0048b6c877700245dd43b780122d5a1d8c00919d10eb60048b94872b00245ed438f8012321a1c3c0091a090e160048bd686ff002468843798012304a1bac00918a50db60048c6486d700246504369801234221b3c00919310d660048bd286af00246354355801231ca1a9c00918650d3e0048d0e8697002457b4347801223ca19ec00911dd0cc60048c488657002466543298012330a18dc0091a010c260048358860b002458542fd80122dd217ac00916790bbe0048b4a85bf002453a42c980122d9a15cc00917d10a5e0048c2a85230024603427f80122e12136c009163d09860048c2484b7002454f424180122b2a117c009157908b60048aae841f002456b420580122ba2101c009196907c60048c1c83c3002437440b981724bc20edc1db03c2443424f8f3683c3128424d8f3a83b73ce488e4155846a43b2052c1550012243c33481db0a7214bc1428c793206579405285c723ae311c3628cbb0e023bd48e041db8652243c63c890f05da2a440f04155854a243c33487210db2055460786eb0e02076c4df81f10c7e080c55d8c9128fa40fc149895928f6603c2e3933b10c6181c83285b28407243c0aa8c0f0e02076c19441f1865204fa0edc53f05da14e44b69729027e308c5f38503077227f20e5c2a3117622e444592872fe906060cf86e108f6060437882a3239e072a0e7c7530ea2187cc9541cb8546547c5cd88a70c165bca0c0c1cb19aa067c23d86e10302073c29f939723a611ec2598bcb0af21bec5cd863f0c662e0cc3c81a0839f073c5d7852f2906229c93d9323172506060cf82a308f61b840ed818117b1076e0cf81cf88f61b848e941cb833e11ec37081cb23a653a445688210dc214d43c9837b11621d8c45391c724f60a8c1a396ef0c1a00c42068baf2e4e2e0c97f8b928397067c29a94e9115a11ec259854f09c2139c3788e0f0571067e00481cf081e112457e819f1616023427486d306e9067e207844915f6072c0cf81db039e2bf40f882032142303c29f8701160a0edc9454203801213a4585938524fa14bc3188af900ae641c58241f18012103c0e5819f039e112457e84e91616458429f915f0a5e42820edc009081e073c2248afd09d22c2c0e5819f160e000c31981db16022bec5dc91610a7e42820edc009161623dc57d41cf8012103c0e78cd508922c2c0ebc53531de1b4c16341cf881e072cc58819e8397002420786ed0da663a43d881cb170242842928b010a6a51944a3863f0c8210fc57c941b21fd072e004840f0f6263a457e89d31ad21a7c66a8cf521424a2401788b921fe4a1c8bf98b315f1067e2248b0c806b0aac4fb833504063f14b25831b0d7a11dc101805f033a00d4315861f2f35067623b934282b31c14607415595ba20e209ac3512fdd02fe0ba81771e320d4a04bd6d52d5615d2018c155150e00c409a8a8c8063002405f8a7d012e00c45408155150e2a242748a8b0a7229e42978a7f05b60dec23d86d925122de445d832d065e20843078859095a515c9798e0512960f0c3c584f5103629ec68d85e282ab002454586d9017e29f4319880b00122a2c04b852f14fe14e453c803115022a344519848826b002404b8031150202fc54585390a5e29e4cb48a7e817f0024545809700622a04292852f14fd025e04b8a8d017e199453d40bf8012025c54680bf14fa1bdc6de8a8a817f00c4540852514fe002404b8a8d329a2a2a04bc0311502025ccaf8a7e812f002454598c7151100c60048a7b012e00c45458193017e29fcc7686a514f102fe0048a8b0a9e4eec4258eaf1511025e004815515162a3427b8a610002025c53f854f14f649dc45d88b9104221648cf9287280a04d410e8a870c8a1b649178c7f14f24c140a5834f0d5a1aa424b8a88812f00245468a8b012e229c9dd9567117217ec3a2409780122a2c29591731c6500c653e8031017e) (q (ReplayFast.packedGroup 6 0x15a412485391542118c57886330cbe19f433c81ff05160404153811702ca0874c2a42a7a3ae10749ef8dcb031622941e683c32289040655f810128ae2bd2124cad90aca2afc8af821d89d22bd20e8c0c1014a009401c8abf156211ec03b88ad0c1e208445788670db207442ba84e51a362bac124915709520dec1538aa1088612c45789501043909260528025007222b43078abf156222bc4338077018207442ba84e51a362bac36c853915420924153c42502ce53f48da97390d0509263078abf1562139468d8aeb10b2475c57a946922de00c20e8cab1157e065c0ca816b02c205b42b3811723ae074429c8aa1236a629cc55953b0d7a193c578821d127e544c2df8aea83a3455c7d6914905b210cc77b40c1814a009401c80770e46459429c8aa127fe57ac35b86bd02c215cc2b890572daa00b4ca94039914e45cc0529277251200e45538045154500e6459876511621d8c453879922e622b441086d9032614d42d2994b03a20d8c1b284f309de1d0c06081fd0d4e0a34c2087bf0072553a0e8c1930a6a157a052c0a503a2013412488a722e649dc5524249814a074402686d9241a00c416b88d711b2061c8bf858f0f761ca45498ac70c5e17ec56486ed2b72165c3a08a69053e0aa415388bb11720004307919f232a052c0a7824915664bcca2b948928ee252c56283a50f090926000807703ca3dbcc6884c904921cd20f2c463032e06540b6953b07f507460528de903ee229c93d93231561061e052818715b237a45604187814a064c238818711b2235c0268887292e1694a7484f309de1d8c459855f0eca0d8c1b281fd05a1061e0e888b9032653a443588a724f645e4302874515e902960f280a4824b03040e8884b0abe0f24092879f0db253a4a0e8599115a116441088191b721db401cd6d90072061a052c0a519aa064c16a886b15590b562cc80a483cb02940f2888130c215020f2c90f014a079455186d90a5e4e0454784630e1e2ab42e384e90de241520f2c0a5177218044f441b9916623048d14125908222cc34e40c585aa5122052c3af004b009485e81b90db214d4a9c82c6804b06e41f592fd07d606e42a780a5090e1c0c8ee80c5242a055c0929007004a538c27183d31bda07941d940a5831200c40dc940f01490fae1f58189006206e4a078543014a06e21f5c1b9032614d482940a58356029216ac8b30eca11520dcc67119aa0b5429f896d251a008cbda93970296140c0dc803107724ffc1f5813f085e2a721f5d7b5006218fca1c9199116659140d98aad13fa2b9a1d7c88100621124564429b853635f21c0d41d00990c560598657013a016c2e140d38916010c06942eb8d320bac34b42f18c6a0e0216cd95d01550b060b4816d1f89092e23d86f70c3107de29794828367102c0d980a5193e13440528c9f0cca30e20d9c40b03ee103c0d981a12a42229c8b991c7014a25ec64f41b3814a327c205840f212a06cc9128c8a8367029464f840b0f5a2e8c15181b30dea626c64841f78b122aea052c0a5013222045d182a503ee052c20586d90a6a4f0a052c881174607dc0a5840b2872466445980a508161eec0d041f7881601dc0fb8351157622045d18233854a5bba0fbc40f081607dc63c896d013212dc440840683ef103c151840b0a5e47820f4c1a1002718cc00941d1a4c24a1c34e41a383a25364440939d147e07a46df81a301564e9c00c81f7023a15a463041f791020744a6c81e91b7e19c40d180ab003a53f489091230aea06541fd8a1109360e5c88741e991024e7451f8567286e40dc0f493a718c107a6a6c888103450746a6c86eb11024e7429f91c1147e068c2cf8003012e074429b81511fd907460e88b990db2420c23d81e9175e32ec15285f283d34fac84f41d182a214bc7ff41cf849605c20d1ca3f0346448c0d781cf0d7e05840ae885300920cec86541cf8a7e073a0d8d6ab27560aea0d7c5850999068e26694b31be904ce50b934282530cb487340e190de1ee4143860d0c0a0fac1f7975f247a621c92c40d5835e149205ed8b503a101368448129017a2d3403b8351159a0384140866b199204cc34980d50c8a32dc2e5804c826702f45a6832b00ee0d445668cc919a222b442c86cf01c20a0415581290b8e013465b989b197e1bbc389871509ca0c841af81332cc20b9c0b7816b19b104ce03b8129017a2d340008d2905b2045a026c32b025219541bd804d075e3022070c1b1197e02f45a682ab199204a405e8b4d00020cac3678cd10dde12f445681a910b20384190857d0e2a07a465b40e186561b3c66888ad10b2175410c8641115e1ee411992fb097a06a43778077025202f45a6800113e60b9c07e816b02ca068cb4d8cb70b9647342be80e11f9e416480181331201068e1958cd1115a216445786cf00fe04a42e381a326122e5c65b8cad09ca36fc1d541b186563324367812904320cac32080bd169a000403f919d115e1ee48db8cb72a36068e97d82190452171c1789243303a3022094c32b017a2d3466286330db21eec03b88af06a221bc5669877050e2ecc0948cbf2a36171cc1b8c4a82530cac05e8b4d198a01dc1a88acd050e24c466440bd86561b6c25386010c0e02f46629521115a22cc42c876519920cb4bd480d50b8e26d47c58363096e139421f81890aea32b205ec673094e086c30082a3062a) (ReplayFast.packedGroup 6 0x4240c682071ec21d0a0c6c103031a07fc0fd81f102121b6418b92890fb622e40a5928722fe1ca4b9c85ff0b122cb458d8b630532506a081c1ff03f607c466a8109043a14e409f822b007225dc081820c845707fc0fd81f102122d9461b421d83fe07ec08482118db2277c395418d83fe06340fd82e50211083627b8b38840f00e408441ff99aa068c1ad859e83f704240fd81ff198907ee0f88c9b040e340c37d81fb08f604242c48039034213a424e882909720e9c636420783f6042410385890071081e0f88c9b08f6042436c91d3141608ac0c641fb96de07c464d81fb0de206820fdc10903e2326c23d82a30b2e06820f8ccd5021207c40fd82070bee56fc5b78c2d22fe229c8e397ff294d081e0fd81f1198a04240ffc5dd03ed07ee0848cd50db201146f481fb1172467c94394c929061ca49978039324e1804658882f0aa907ee02285a683eb054425782a30c0217fc1a69241311107c6ba08cd483cb195c38e8e6b085504260f2834f02125c3c19441e5910215ea084c1e503e20d3c1ab81f5029607ec4fb8109078d07ee0fa814b03e20d3c1ab8665031a5acc3a341f583ca07d429e81f1260a07c41a781e503ea0d5c332853d080a13e426294b683eb07c41a781f503ca48540a581e513ee0f1c0f8834f02120d5a0fac52b034107c68c181e583ca0d640f88881069d07c61ab83670cca1bdc3a088bb0c1e07c497981a083e307941ac836707360e9c8b7831a83cb0bb40f881e5069d07c60d0893b06cd07960f283670aee0684202818d02161b5ca1689c883cb068c0c68367021607943a483c1034107961b3818d03ca21fc19441e58902042c2c98151290e1f3437981a08147118c2ba977b0145076e37686f7036505f6789880312d60af47bd817d1d7d05568a18f1a828b4f1c88a40d1893e4482061c6f10dfe2e0a034c45308960ae202fce7b2c9a1332027c4212f2d011e8708f4d228a09948b1402b8056011c0a2804f06a24a72027c047028a076c0238351008e087c023820d285e0554034820702da05ac2b584a503ca017c03380d1009e18bc32898dd01860074b3b40c38ad60e4c73386990476030c616829724da30820f2c05f00ce079402340d180d2011c068806700be081c1a8833b0e1217040f2c6110c4205b402741db86a20d0a034c047285e15ac1f08325042a59ec31d80690b3a0b345ae82552bfe1c7440785f90e12194412986292f5905560aa942f034602dc39080470ace3bac108820d2d9e1d3435886bf0d7a0ba46a7415581a250bc0339741028a1412068d42f008e0ddc1a89618808f50bc023820d028a05541bb83d903e1011ea1780d109f6011c0cb8437023d011ea1784fb008e15ac292863b03b60794ba0835c83cb068c75191230af614bc2c040d183ca034405183d9285e02dc0f8c567095507960f881e5066a047a0f2d42f03ca35b41bb41e5a85e07c405b814506860c1c2b3856b031207d41f083d902da1d2cc1780db03c907d61bb942e83e3051480941e591420e0a0edc63b0d3107667f28f9502fe3b4a0e9c1f1057209842ac841882ab0834169414f8e1216fa076c4df19a900261bf80770db203b40d0814f06a200e40048219233a5bbc50589e9115e1aac0a5804d033217dc6389739186221d4b1c414f81da0684335837f081e047c846903f0c9630c40ec853919b61c8c891814b04de055476340ed86fe1b643dd88af115a229c43391c723b610e402681db081e0a8ca53882f0296053c10d95c301da31c40d9835d08f657640e941db86fe1eec45787b900ee0d442fb8039001208645058287308e106c4cd814b00fe0c840c481a9051e592c83941d3ae7229545288d072136104c44897df090607d40e9848530610556ae181b302aa0d74b9c8d07213615e420782a306fe1b6423d91cf17350746315980482ab065c0ca81550ad6159c0f280db01aa14942fb801b003e0c6421681d082ab0dfc36c81552b8606cc0ff856903f659dca7e801d01da01dc0cb8195031205ac1a881db0072106c0d098a90cd60fec1cb41fb98e215a429e8155043a05ac0ed91d703f5087687682352c963b420aac16102ba05520ffc0db0ada007caf181ff0b5a3b620ffc0db003e578c0cb8faf122233ca0f2c1950ad6159c18980db0036074663896771fa503b61bf81d1081e570c0d98c7106fe247c3e6886329422f64b9c8d07074e104c0e680ed0a4645b488a41d18c060262080ccd1007103e6143823881bb0ac4ace40c18882454a052c61f0c561c2c27184dd09f64ce465c8ad48073029401287230db200e4a74917f0b1e320c06080dd15b22a8457898ab00ee53f40b381e5236a3dbc74586b70d7a00b206ec0a5007253a48bf86d90182320c06e8a9b027e1bdc944847b153a22ec49d84e90c1e00c425c948915320e9c54740dda84e00e405294e90db2030464180dd03322ae206ec0a5236a11e435b80390b1e1b6439485fb234623043b288bb0c1e22e42fe862f19064cbc37b84bb1112066442c860f155606845bc84e91c0a0cbca3b92f31aa2346c06e80f9073a1e342f140c1808a335201cc0a5004a22c445987630eca00e406081930a6a52ac55f8193014a009403b830906c627dc2d740c1807202940128ad900ee03042fb8308818300e4052802515b201dc47c88ad0c1e22bc4378abf156203040e8843f0aca))) (q (ReplayFast.packedGroup 6 0xb9c14f8d39069207343ee87e118521f3c41f828505f21b4c2888b7a82b3288418482b1000226e2099c0dd018203bc1ac801719da598c2b2814b03461d2414b87210636107410a821d095609bc7e58f1900020a5c10e826f25360c6c1ac87210eae1b2c14f8e6701e304fc131834908f6030c3ef87dd10ce222c36c81d281df037406081a30e92005c3908167166e1b9407780f1000253f40d181670aca0d64b24874902663bfc3048049100504ce00b816706b20a5c1c981270266417206ec16500ed03061ac8017062215c4a1b80c101ba038ccad8cf881bb0c442b880c106b250dc0d188df0282099c067c3ef0a0903061ac83110ae250dc1a181a30e42030446f8267094a0c94bf640c186220d642b8943719de15ca00bc297002e03741ac853f02b203042b8903712da50dcb9481f30ae64e9c0678f0b0efa128c74840c1852e005cace86bd0d7e1ac40ac896d02ba0584429853f03461c840248d4f2185005e0608243002e03042a184af052e11fcb6a817b31b606ba0bdc4af002e030423f80770a86146414b87210e9205eca4e8503195233347af8309013e07820bdc0c1095e11fcb6a807702ca05566148155093e637a097c4df1e5a1f947f440c1802e150c14b872101821d3cc6d86bd025e52cc6fa83bd0a4504be66a829731b6005c2a1817b0d6a3182060c12f002e150c66a80c10a6a064ca4188b10ec6157c8aa855c8183066400b8749095e005c2a180ed02fe438466a87210a46457c12c83bd098605ec196855b084603041364199802e150c25782970a2e22040cd826f25d606640c4855b061603b427a913522be454c4e4840304fd0c2e66a933d19aa3cb43528fe88333005c4408ebb095e33542a198551fea1932097c297025d05fe4408199090a6454bc6950902fd06662578cd52f1a55348f4846f0aa105fe66a817b82f63a2a097c28d025d05ee0bd80170a8622040cc8f5f023505ee2578550802f5ed414b84b102fe0c2c66a84af0e420fe41578c8100920cec30b8fdf002e09cc0bd43f9896205fcaf58cd5095e0fe446f811b1ebe245a1fcc4b102fe335425785212676245a185c75522d63d9c35a830a82ff12c4257851f0a4257ac90a848f07f2578c66a96771d4a3fd47fc8fbb02fe3bc2258c24319aa3d74257c29715a21382255c4ab061235ea255ca2118d205da254c3091a85129e0b882452f2d0ef630b80c709490c4638282e884fb04ec000827d077a0c4451444a5a676102a24dc7011de911de23b80de81273f0c049815284fb000426983bc80b30a4c02c827c875f0ebc10a84051f0912261548272880f3e247ee817f1d9509ee28d832483cb08a408f41cbaee60eea0c6c6f70a6a0634cbd4181873e0d4450d4049830232bc24486d9009261648424181965e072c244819f065a060415184072dde62c401288150a6a09ec4b88b828397072c196819e83970794bb18489195e072c93b99790131072e20784890a4a101c4f3847b039649320f2d0852ec637a424440a38ce60792017c0a3005d0bae175802e83d319cc0f4429b853600ba03ac075005d05660ac802e816b02d4017448b8c3600ba13ec27d005d02a6054802e834f069c01743ff8ce60ffa242c839005d0046008802e84af095c0174123824600ba241c6bb005d049e093802e88eb62ac01741ef8ce607ba238d955005d016602c802e823304640174463b16600ba22cd489005d1156698802e826304c401743fb87f600ba220cd2f005d10e681f802e885310a4017442da03a00ba002c005005d10ae33990a288435a8c017441da04e00ba1d5c3ab005d104e642802e88173d5c017437d8ce60df2202d819005d0e8e1d1802e87df35b401743ebae9600ba180c67306010f4e3399494879b19cc90343c99b7e00ba1e3ce4f005d0f0e466802e8783163401742dd85ba00ba1d9c5a1005d0ebec9a802e874b51f401742db85b600ba1cecc57005d0e4ec81802e87073dbc017436faaf200ba1b3d923005d0d66487802e86af61e4017434f942200ba1a6d8f9005d0d0ec68802e833306640174335934600ba197d89b005d0ca6c0f802e864b2564017431babca00ba06cc0d9005d0c66343802e862f16540174307a59a00ba174d28f005d0b662f2802e85af17b401742d58bd600ba169c5e9005d0b462f3802e859b1a3c01742bd8d1a00ba158c68b005d0aa6344802e854f1a1401742998cd600ba14bc669005d0a56333802e8527192c017428d8c9200ba137c645005d0996339847484bf19cc2f84255852600ba124c463005d08ee33985ee84730a5401742358d2e00ba115c695005d0896349802e843b1a4401742158d3200ba106c6db30f9072e36d81ca80971b8402541218242097a092c225024901d60338074840f198c1b741ff8a36021a0fed8950b1500863858020820b18a408241fb8dee426a0f8c2150b39068628e835c824b006c86040bd8c9e06f405e410983fa1dac0fe87c10fae2b8410c828c805f042401785350db21cac45887630326157401784f10341040e29a86d90e5622c43b181930aba13cc2af88b30eca0d941b181fd024900be01781f1020607fc0fd8109040e0c5c5a3420783fe04240fd8cf503e100be0ff81fb03e21bdc081810903422e04017883700ed07c60ff81f1020607ec0848de918ed06362fd9464820707fc0fd81030dee) (q (ReplayFast.packedGroup 6 0x1cc28788410f3e46640c2983506b60284183841e806f01cc1c2402199aa004401285150042075c5d7402183261d5c23c80510db22bbc29a88ad114e22c44598821238e1d8c3b2984106c60d945f585350a2a064c62389e3058e157c27984ef089a0422008ccd5004a01ac0088021032600dc20781eb084500de0c980e52b1e0cb43f0983b081900860c982970e420cc422782ef07be0d6c48d832d04820d8c149825507820d3422087ed04560f2c0e688670b8e198cc254011832601ac14b80250e421454043870506b65ed42a28089064200840088037065a247c7a08c471e12301201bcb250d4a2c4a008d7b50a8a0a5c1ad81250e0a1c841468085008600440c38309044e408cb3b8f812d2a3b440e181111daa115c01b4089824a14540c984b706c62c943f486a5093a2c4c0428186810f145402484b715fd01ae012801900d6064c440833b00924084a9790db08961284cb98b8a80d722041dd8b8d124e2e9a012c025012a335400b8077225e047ca98854300d625c4097406ba09e54bc0a1915328364384035832d1d2d009600b809519aa54c41c48543004a137c827952f22a622042504025802e01dc22d83510049021612a821f0882046421880d3092a122c2cd89550566044c6bf406b887e506c7c7406392da14fc0b0857080ab09acb42915680a3006401f805500a2018c042888100d502163368701276220ec61f808880c700fc02a806300a2054400c8085010e13a4044c88109e9021e00191611ff633b404b83b91de645142199153110215a428198de810b0544001836d084e01ac23e85790b9a1bec2748d2722c23fec2c3842280d711241d6406380aa00fc076800331c901460288055807e61bc02a8881003211243678b9927d62eac380866d187e22b46414055803261bc224857e807f5d0401f9025003100fe01f8051910214da01fc019089215fc00c86d32e8263bc17f8cd4803300fc00c97410131006600c80510032311c29a8019032607a201fc055007e06cc00c807706a2103c48f87cd110252845d74055836600fc00c80771b0e0d444539521081d00fe00c803f007101460a8863316a100fe00c889b159200644408233175d006602a866d07be0064946805080330f7c01f8055003206cc33687010e421fe44408373070a07340f6403f881a0f7c02a841f0432018c01f809880c719b494697d3036501561ef805500c6107cba0821903665f4c206406380aa00641ef840d0e4219c4ba088810ff206cc294916d070a05447f9810b0a063ec202ac3df00a30264031840c803310641ef801900a20e1a00cc40d07be054420c8443040e19c40d9928d003101461f387010cda10340c8883d00aa65b404c928d0365006607b8098800b00140cb8359003205a40ca8017052e014403d888100d501ee12483fb069d01ae03e813f050a112423d8b7b0ac609fa028c005032e0d6400c815d02d605a4b2581950346153c14b8e5d22ca15a41fd90fb069e0764b3b826700a201ac09180891fdd01460d18e5d0a9e0a5c2b483fb069e43ec31c90f30246099c0ec4019910200140ca8297032e01442b483fb0346006413385670e920d6485f94b3087208e403d808502da244c0d1843904ce0a5c1fd90bf047202141848001002e0d64390834f022e475c975849b0d960a7c03e813f01860a14078847b0b2e125a042c2ad0092101a03dc00500a215a421c8197032a006485f829707f6005c6768e4b02c2377c170808480a300640028197032a0d6400b829705d20c4402886bf0d7a42fc18d8239074603642b680a907f63c5c03d816110a602160248f2880f715b40ca83130346099ca598ea500f601f629c852d0a6d01ee142844917ca2dda00cc005032a006414b839300f608941378123022d01ee14b8393000a065c0ca83ab2b32006408b401d85a60b44019401986b228dcb398214800b0304002808502e253f40b981a30e920d6400b82970e4201ec18d8019048a033418484a7020a16e4000801d00fa0c641378575005a3f2c4818e851cf1006618d8215080a2c44184801d003212446548e8a80f70304002808502e605c4a7e81a306b2005c14b8721009e0e4c03d845507d609344308e8b28e2037203dc721052e068c0608005010a013c0b894fd02e61d241ac8309000201ec02e8a291d1501ee00083930b720aa42ba802d1d15013e0b88245056203342dc807b04ba013c05a4085800a0d64b258e8b010a068c1ac872104ce12242ba8141019d021600281a301821d241ac8017052e1c8404294fd04ce05d410a840506120b2cb4180fb2eb502161ac964b1d1600160608017000a058c04385750e420e0c67681ff034605942e1808506320d643a48721017e4d0a002c0c1002e33b41ac80870aea00141c181ff03461d2414b872101ae00044dc86e5057a10b478c82c501bb65140fc8f2a81af12ac1d78405061205da002c0c10e42005c0438575070633b40ff8005010a035c1928b1081af068c06087490e42005c14b80870aea0aa44dc838319da07fc002808502b6038c000817719da07fc1928308810f005c0d180c10e920a5c390856501de04cc06b8e67010d035e67694ff062e26e2043c13301ba0304077817706b2005c67685652c92392c0d18749052e1c842388087027e0564093823505d60c240a5800112aa656c06b81f120e6) (ReplayFast.packedGroup 6 0xed460a40138db2004c002801704d61cac456885919aa0084c8b81031809004e01082ed002662c44e1813e8027008415286330026052c17b40138126008417680130032322409f401988f600d2009c019032614d400940938032249c5fe844b00a90066049802105da018cc58813f085e0062049c02117c206ac5f3408982163e6a03cc0791bd201e427b8089037246644bd88b9250e127499780390126007c589836f17fd024e3dd80788113022403c84f7012e2c52044c099012604fc04489f719aa09ac03c86d913ee0aac00091651c4611cc39a847922be63bc602841718450266049813f19aa025c03c8535110e0224385873d000227dc19a82010dda3dc45c08d34812f01e429a84f7081e2c3c37684b4812701e436c818d19a90226044807901261eb4c74840e8127022457c84f700f1022603b807906a202241728030811302241198078811301e45b28b7680f301e42754087ad0a018488d40798e7a01e41bc8201010e56e41364087810e02242c4825a811301e41bc89f7027e1064a5188c10eca22e48cf88bb0c1e22f443787b909da1bb4230958106061ab425c845904c20e9c15c407980f2007c04340798832022409f85bd1176183c39e82b900f24bca044c045010f0a440a8919b27620ae2042c5732c9a15d2034c629044608842c1406180d20df2012c02531da33540308017000610fc01280770aa205b42128bcf100a0dc2030c025236a090c0304067ad2a037a030c43f002e000c171403586f2255c5be4025802e00d424382b50a863e3c28f86e102960094229844b057218cc9f74035802e00d41be86d900c211ec8e9801080c330d409f4035802e000c229844b08560ae4273847b143e14d436c8e0f115a412c00840259f1e0a8c1be86e119a5007e00f801b0a7a1c8c0028085006a592c033800100c2146427f802480cf006c29e80352c9602141e48067000a01d42544035810a15d4033801b0e4600147458e7b04f60d7408f808702ca03f401a80d8810f019c0aa808580ce011c00d853d0e46142c2a784e50aca40dc04281db1d1630a477687431176183c043827b20b9021e745814b1f86054c204813f244e0efc22e88170eee210c0498a0b0a75019e00f801b0a7a019c2b29037010e02149d3828e80cf007c39183bd012e0c940334087803e006ca7e853d203640dc1f793a731c200ca042c13b0a0a58dc1f0841c80f30e6c09f8507074e45bc1304075853209540d0830680e7127c150406f89a200e2023c047074a006c08f801f00ce146400280470012000429e872300de592409c84ff00f101be00d811f003e019c28c8005008e0024000872300de025c73d98df1a6e0d7438882fb112501be023801f00ce052c002804f003614f42b29037042a4e9c82e831d1dda054c2048a0b06a5019e08f8723000a01847458c6129ce0ef41ae817502e2148c13882ab059e3e0a030c001003614f439180052c9605c4a7e84cd06ba09f46668299061e15d428b819b057a34e202fd0531d8e3ffc0bc94e70d023f02027c0390695011e023802300c2006c39182b1018e017c15383e10aca14f428281410262146c0274061803614f4023967507c21594011807f053208d413783990a0a05045008e7d094643440fc903a808f008c00d853d0e4600142ba82cd055201fc0238061209e0d7c870912128e209ccc6f40618a0214e461884e9027d011e03f905306be448c872827328e230a2021c81312fd008e1218022804b448c0688f3c8047006c2b380250046010a012c01b0ace0094021c0e900ed009600d802507b614f48eb801f0ace15a4391854f00ee019c030816b02da010c6cd822906a2194411f9619018e011c7a891571ffe39cc77b90e520fe1decab14047808e36bc7204047994a01ccb0f806f008e1de2039cff31d5236dc7fb406f994a01bcb0f87750efe127c7438f471e9610cc05340439eea3a7c13c807e80474f84bb88522803f007c00d8569032e065414c83fa803f02dc011801f004b5de49758522803f007c00d4023803605742b38117003600940b0815d0ad2010c011837707320b5c10a820b023d008e01180670716071408f8161055a291c15594288087006c2b48438804b006c0af8569004a0e441ed839700c20194241821507f6014c0b096d70376095a012c01b02ba007e2b381168037009400f80db003659dc0ca8073008615b2039c073004a007c8fa80a904861482039c025003e11d40af95ea808701d406c4025803e018c06d801b2cee5ca40cb8025060244941ae982f03c601cc2fb9749036a06f4b868d9b04762282012d125003e018c06d801b2cee0d74c1781e300e65d240da804301be05740124073823e01dc11f81610049010e06d801f00c60d74c17856d032a06d40214063800a5d04001806300ed010e0de8107035900de7bb8e630429007e00f80d52e524a8c06d85730ae213f40f08037034e06dc16e4037803e15c495180db0a4a0354adf81e1090e02942b983dd26760f4c892830f03a1007e06d801b003e00dc02180ab00c20324282856e80d70d7426d80048087007c67c403781b6006c02e80ab19f1007e06d801f2eca15c2012c1d10a41008603b8011004201440024021800a187403180d5000500460128021002222042274011804233540c98011004a054401b875708f2054402881930a4e)))) (q (q (ReplayFast.packedGroup 6 0x8e2c48028802b008404a891c8007000c014801500ee0d4401c94c911661d946d08cd4802b00a42c480030c6600f4398801500720a1c2a7807f04be008c01a804c807b00540018039050e14bc03f804d04be008e1f98045003658dc143807f0db2282c20d814b03120a3a00ac003001a14e40018039001a005401180451416052c02f40158702000e00a8003001a110c1aa40038082005421f803d0ae60ff4001834b050e01fc12f85750a9e01dc01f804d07e60114b1b828f02ce209a01fc21908fa054401f40038082005421f802906a2000ca0d8314808300a4020805500050106001803d032e005421f802907fa132c1558053004a506c020405388ee05ac0f7403d876200542258354802b00a400a83b1032600f4001805500a6411c8198d992436097413490592a361054a3084d880ab01fc14381350695014e033872d008f0d44513403d802a0ec40c9835d223654bc81940158996000c0148015008a013423e854f07fa011c012c70b008a0004012839f12f203ec517401580520dac01e800d002a01041f9802503ba0d541bf834b247a004c690887c80830034014836b08f6153c026804706a206040df83150056153402040478696054410c803fb06a4b1c07087de802b00f40068015007e6004a5994370a9a15c201fc35d1f4100f61fe8002805300fc01082a5008e18cc02986db2a42247c1919523041a4fbcb8c88ad0f9a1fa46ba818b031e05e401c82170c0e086c3e3836100520bcca4c931b05020a2401e86fd035254a40ea84951f161eac00684510eb9014e01082ed033d011e01f802105da000c023819f004203e4191867100a6064cc6290bb01ca1fac0a587cf2942015411799490481015619198c50fde1d8c3f587c7032625dc198844b0dc249e4039856080a719c4107805312ee0fd2029d83d06e9011e08a8050807f00fc319804700a624a449286d9023e0794641986f115e0134403881110de01145998b3f08f601541fe844307ca14e421d92850046414c20882f100da0a240c580b880ab2ccc32f8b3f190622cc3b288ad0c1e22bc43781e5125218cc006941b2e4e0274c86843f23ae2da46b586790df60e9c2e885cf051612ec7344053807e18cc36d952105464f14453814b02a2471c0269581105e00e43038047007e014c006802300aa016ca7e85391d8d016e023802302e248741ff828f16ba039a02ad521115a1f1c36d81a9058603d40e7817280a7006ca9088ad0f8e1b6ca0d9727236a10fc22f85690d6e3e2c1b884ad0b8e03d4c5b9560807f000c17e803f0296529c3ee91c70f8e1f9c1bf811f065a2d0201fc03f008e000c17e8355307a0134022801b283615942b484ad243a1404c2a404780ee047c02382fd00060ec41518053260a21b40264053832605940b08f1b20a6128c24f85272076413c02683d92caa0994a0d4047808e003436c8c83114e471c0298b5903ea529cbc8804c80a71b6464188b10ec622bc437811f001a027432b863303ca01dc0c9805528365c9c21f83d700a60dc402d83cf236a5a0c0b281611f863af478d87271c9a41042b0812d01225a4c267877880ab14540264053813a195ca0d9727013e10fc1c686210cb235ac14082530376036c0299146808f18cc29c8cd50326114c454403f83ca0d2a01dc0310892107a01ac8a724f622bca0e80e122f100961a88a27037e077a001c00d004a114c2a780032d0a12fc8ab40258006077400183b1001a0094022832b006a07f445b883d100e20441aa844312de310424c837b08d60e6c8b783690af258e41a5941f0aa500d600184ca804b000c012835d001a000c012836b072a0a9401d832b07ce0544240996d290e21043e69199006900ee0018025007e1f443ef803a807f00541ca801b001a0d54221803f06d6204424c843b07360e9c05083690cde011cb258503023a369c05d4047801a0d54221801b0112010e2b28144807f15a4a598f9a8077000c01ac39506d61bfc00a9499262a0bf41a5835101d63e82012c00306d6003401283690df60d541f284430026126443981c91a2e203410c846b0b8e0d2c186905105f90096001800d22de0e6ca8d85c706aa010c24c401387360e9c8b783688007220401a9685006a00ec0098025000603b48a9403b806a004c01d83f5089e0f44249803f049e046c27380031f7900fe1fa800d08a6000c8a984e707a100ee009803b006a003407b838e807700d400882a5001a0f9c0a8944f32d900d6440803500c614da01ac15100420a94a2788b70019004e0098063007d00661f283e70661004e9d1854300c20152006c013003200d403c835300220bb420c832700c25a14006833b21b500d6009807906a6006400880170522125ca1c87e1107e09aca33400d8026006403c8353006a04fc381806100aa150c0069007055d00d603c801306a6006401a837900220a74148802505da042c0c984b32d0a3c1201ac01300320de403c8353002e0a4400884191d6200ec19388310d461f4ca494019802601e41a980630522008417698b1027e1b1c20c4013802601e4618801916420cb425b8c15006a04fc022986f181100d6009807918620064590832d123e63ca00cc01300f200642c48aa08033004c03c8c3108922e1c3678219093a467441488a7238e45dc3f88c0913ee04fc00c8047027a106a00cc01300f2) (q (ReplayFast.packedGroup 6 0xfc2bc83a70cc6010c97996391059008601080110e461c2401a8c51091a5c3201ac03500aa00ec018800b0a26003201ac003065d00460088020801700840058011808a001a005c00300420fcc00893ff051a46d4b9d815700ae118c12484751472058c0b3815f0aea002cb1e8fc500ea00c4536817c8023000c010848700c20104246848f0d7a11e435b8043007a004401f8ceb1132171c02a83b30826000c06d834108ea015a008c003051a0a5409581e700220822010c043006a0084033806d001a1b4c23e88b72df2018c41d804f055620840e04067807a4ec4c1e88410062466405998350075008603e8cd50042010401a847d00aa019c03f800d0102000cb7c8151009e29341a880690352095a040c055006a11f403e8cd500fe00340458a530b8e172ca8d803e80ff000c1ce803b31c600f201bc003055613f427d8437006600dc0b78169033901f62a7800680eb000c1b340218006008466a84b300ea01e6024835680eb12cc03080430de200d4006806d26fa015401e80030c622e7c01f839b052a0b640a740218a9e008202cd4fd0b21001600292f28027004c003401580060052009c00300260034059839c802701d40ca8003032e01640098283002614e41fe852d00fa01b41ef82ab0b6a155c19f93ca80eb0d440098073001a000c03e8a27037e036421c407386a20c52009c0070026000c00f40138006118a002c0050025013e002804e80e300141e24009800a0022026c005009901be00280fe80db00140fe4067800a02c2031c0050aa50186002850080bf00140fd405b800a132a02bc0050a950156002846a80a7001464a4051800a2cfa025c00518cd0126002854c808700141bf4041800a0daa01fc00506d100f60028354807700141a54035800a0caa018c00505f900be0028b32805700146474027800a317a011d6d70439001e00280210046152c00389f706ba009c0158243000a152cb588df509aa0962015c0050e46000cb5583bd2d61009e00280230a96008400389f706ba4d5466a4007804e001c01087230006047c01583bd064900ae002800300ea3a2a013c02300421c8c001851b064a047a003c243000a008400193050ab601dc0b696b1000e0fdcbd3841c804700840118243242a00140118021048650bc982802719a900a6002835c804f04bc8b04021804e00142a49125000a15240158e27000600a4146802f0c3e00c401088e08063000c0568ed5046900be001828d1c4e04c401080ad11c100ae00285491c4e000cb3b8081053244940418029051a18b2014c0050a92389c001800d0ab64564015802904ce129409840298052115c0af813711c100ae002855b001a1524001826f052600ac22b80cb011e0194b73402ba2b20034014ce7508124592013c0050a92008e97e8cd48043000c14c828d19aa0ea403b816119f209cc75a4017a4ce48849b8401185b20f1c8eb8420800b000c00b80230042001400882ed222214da011c003000a3352010c003000a335400180170042008cc378c468043000c00281d70041008e3678003000a2faa010c003002e14d400286d90042064c06295ef0d4a103c0c3801586520032003c425000d003e36981db1aa6000c02483270002113c223852d273622dc02b883b04de569a005c003028e00acb3a84e1206e5b740028215005e007c2a68572800f399c0064003800e142400140078006003c00380150e7a0d74011800d0016506cb9383d7004e0fcc04e8029057e0f541e680a306720aea014c0450036600437c91d70aca051417a402787e6652c45c919f0e7a0c14a53814b2ad21484b9b93053002010c2234023801e001c001873d06ba652c46087651172467c45d87cf117a21bc40883fd0c6a008c013830508ca11a422383ad038e4a1424c8c4f294e0a241d0821b029a47ca013c6f905ea108c942843b28860a0413a4023802a001c001873d06ba01140434007800e00560138003001e0bbcadc83de800f000c00a994b11821d9445f879d1172467c45d87c7117a21bc40884b305da003c0228077000e008c0c9836306ca0c841458289005255a40a5816502c2060c73e904f09de0482014c00d0a661782011c045096619740468023076e0fa41f68375294e0d14025814b2ad20034030968512fe1114942883522a5009eb878002804720bc1db4015801e000c00a85c700461734adc951b0591005600a8023881e09440d940158b7a22ec42c843d1c0a0bd2007c5890017000c32e806f0006002c00a8045001e08bc011865d0e8a22f443394f3004e092c16f4027845a1c8c013820522de546c2338ae2804f63dc20f400f8cba1d1446087651172467c45d860f117a21bc3dc958106061ab4354800f0869008e001865d0e8a23043b288b9233e22f443787b900465dcc2348302804700c4c74841e802b0054001865d0046368c01d40238396083a00ac003023e0adc005865d05da27dc3a288bd117223043dc886f233e1d9400a8193041e0fb418140158cba1d1446087651176183c1b2836305160a241438347067a083c11786f709ce11ec8e484bb2d5a0efc3b786770faa3654199400b8006002c01c970f0481002e32e82870c6e134400592c30f66100410c87e710f2009cb87959506ca0d8491e846d00e2062c0c782768007000c00a806300a10056001802105da005401180390075) (ReplayFast.packedGroup 5 0x24015840f0dda1b6427280270c7e460429c88a720aa45cc2e3803a805f001c2b291648057000c0038009032a00ac20780310706003401786ed231e4602017c0070012000c0158031032a0e0c006863f003e01345dc802e80771bb4a8d84d7001230045954031800e0024001802b081e001437681950706003400f802d8846168c177402b800e009c0ca80fd066e052408782ab1bae60445138065005601242b8402b8006001c00f847505b6092405e816706e246d2013c007032a00ac07e803b0006001c0168005032a009c1c18537001a151c9d49276805b001c0018195004e00ac07e802d0062004c01c864100760e0c0068531006a38b478a403b8006001c022801f08ea01acc00805913e100c6003802b004e0654108802d805a01dc1a8806e805b001c0018383003d00ae004819e804f001c0ca813b028e00a463081b11cf5008e003800300460f6c05a4023800e000c124828d0046085200ec00700060a3412498b5000210a4212861507e21074054840b015e0f6c1098377070605c439a88f0802f001c0af808500b10046003800304920a34098400b800e000c391804508ea46d40b7816d0d7a27c401683828013000c00482b7074a047a004c007002e002400380170016011427b8010802f171c00b8005087a22548b994a30009005e2e380170dda10f444b8895250e45cc8c29644802f001c0058045009a171c00b8d2b32a1005e003800b008a013436a85c7002e003435386ef0a5e000c00382490b8e1cac45788a725f649ec286936107c6012c5d082d90072522c01340178a6203cc35380168017001c001800b0b8e007400f846305b606cc1bd803b000a040432a88ad0056216416c843d0062654200ec00700160adc00e81950092597409481b2803b012415b8003000e0d0c00e400b8006001c15b84b30082007c024800b003b15cc11b85712cf64462005c007000612cc020801f0092003415b8195032e597400e90e72a7a017c196914b001614a4206400b8db618fc9c0800b0099010615b8041023d010e0018079000d01060038003049212cc5d0941b009202a201dd4a3298210f2019c03b037e00ca01fd3a9004100f65c8800c8077000c1a88069053500d60268ac916ca311a018c6ef00a5008600294a324ee1032008d70f07bd002e45a86650219001602d8011008211ec01e803500aa001401f804300c22262002c0030e120a5401a80550dba0084008804108f600f4005800d0086018437887f7002600c46f58829000900d600180210022010401e804300c21b4c01a832f007d00d623d8ceb0cb6171c151830d0061008600880410016003401e803b0042))) (q (ReplayFast.packedGroup 4 0x14dc004800305de001400d8c4d04820a4c1a8801300d24d6c019820305aa0c32007c003004e01340ed87431176183c00a83d107be010c274800d001e11641e58d1b066100560018009004e01340ed874311724a1c45d860f0db246748bf8039002a103c59a8b25033e13a422c8d1b1689009e013800503b6010c01e402780865074006401b804e00c4006801b005e00140158331189a0902015c007005613f40178031001a00140ed8b90804f001c0048031001a006c01584fd005e00140ed8027008e00b2018c007003606540188073000e000c0158147004e0504018907300ea08f405a4031800e002401780750b8e001401584fd081e0bd421196a11c09006e0018007003600aa017c003000e00ac017801b80361594391819500ba007c03b828d316a11d41f980ab02ce0044266402f800e000c015814709fa139401380310556289c6eb8351035200e401d81db00821b3c080831f114e171c8b98367001a14e4017821505025ccc1184041800e00ec0188027144e0d4401584fd036633d401a403bb0de0132018c009000e00ac27e84e5081e1b64018804d00a21bc40fb88ad114e216493d8717264601c2018c009000e00ac20784e50dda00c4006803b00720c7c2e380748077001c0018031001a09241468065013a131c12a83c28063) (q (ReplayFast.packedGroup 3 0x45cc0d2400f80760012004c00f000a01dc0048351005200e4891852f009a1b6401a90810dda281a004c009033e003e00180070492003c00d8077002600540cb816d2a7601ea00ac007000609241a1857509920a3c14c83928027001c001828d049262d40b08167068615d421484250c2a13041f8841d29fe091a002c009000e003c009800d004222e48cf80150662108c0028025306a08b2002c5470009005600a8021117249849d88536802b00240038013001a003c01088b9233e49849d882ef004a0054a198240802b001c00180250046092400e809b006e10dc16083828027003c00c8021117a4bec403803f0662) (ReplayFast.packedGroup 1 0x140048001000e000c00f83f308ea0924391801100ee005c00540098006001c002801f0492506c08f4005800a002400685390c7e003c6f48731114e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40257 : (runProg 6 (evenMask 217) (s40257,get4 s40257 0) p40257).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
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
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z727 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4479 := (m.poolC true [37, 42] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4483 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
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
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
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
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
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
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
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
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h29 h30 h32 h42 h47 h64 h78 h87 h93 h96 h103 h106 h110 h124 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u23 := (R u87 Z1129 87)
  have u31 := (R u32 (R u29 (R u15 Z1556 15) 29) 32)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u57 (R u53 (R u29 Z3123 29) 53) 57)
  have good : Claims4 f s40257 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3651,(R (R (R Z7396 u47 47) u64 64) u128 128),(R u1 Z9 1)⟩,⟨(R u4 Z990 4),Z4666,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1928,Z5682,Z1928,Z1928⟩,⟨(R u53 Z2725 53),Z6646,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z213 65),Z3830,(R (R (R Z7565 u47 47) u64 64) u128 128),(R u65 Z213 65)⟩,⟨Z1182,Z5095,Z1182,Z1182⟩,⟨(R u57 Z2095 57),Z5797,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z2885 u64 64),Z6895,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z493,Z4266,(R (R (R Z7762 u30 30) u64 64) u128 128),Z493⟩,⟨Z1373,Z5320,Z1373,Z1373⟩,⟨(R Z2290 u106 106),Z5864,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u121 Z3036 121),Z7038,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R (R u15 Z727 15) u47 47),(R Z4504 u124 124),(R (R u15 Z727 15) u47 47),(R (R u15 Z727 15) u47 47)⟩,⟨(R u42 Z1723 42),Z5450,(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6298,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3384,Z7227,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3710,(R (R Z7443 u64 64) u128 128),(R u65 Z32 65)⟩,⟨(R u117 Z1056 117),Z4690,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1969,Z5698,Z1969,Z1969⟩,⟨(R u117 Z2745 117),(R (R (R Z6698 u64 64) u110 110) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z281,Z3864,(R (R (R Z7631 u47 47) u64 64) u128 128),Z281⟩,⟨(R u57 Z1239 57),Z5137,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u42 Z2151 42),Z5816,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u57 Z2917 57),Z6925,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4306,(R (R (R Z7790 u31 31) u64 64) u128 128),(R u4 Z548 4)⟩,⟨Z1394,Z5362,Z1394,Z1394⟩,⟨(R Z2345 u110 110),(R Z6014 u110 110),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7087,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u1 Z825 1),(R Z4540 u103 103),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1776,Z5477,Z1776,Z1776⟩,⟨Z2607,Z6382,Z2607,Z2607⟩,⟨Z3477,(R (R (R Z7264 u31 31) u64 64) u128 128),Z3477,Z3477⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3741,(R (R Z7473 u64 64) u128 128),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1114,Z4714,Z1114,Z1114⟩,⟨Z2032,(R Z5726 u103 103),Z2032,Z2032⟩,⟨(R u53 Z2762 53),(R (R Z6747 u64 64) u128 128),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3886,(R (R Z7693 u30 30) u110 110),(R u4 Z353 4)⟩,⟨(R Z1311 u30 30),Z5165,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2216,(R Z5832 u124 124),Z2216,Z2216⟩,⟨(R u121 Z2939 121),(R (R Z6958 u64 64) u128 128),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4352,(R Z7823 u110 110),(R u68 Z587 68)⟩,⟨(R (R Z1445 u96 96) u124 124),Z5390,(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨Z2433,Z6114,Z2433,Z2433⟩,⟨(R (R (R Z3233 u31 31) u61 61) u64 64),Z7147,(R (R (R Z3233 u31 31) u61 61) u64 64),(R (R (R Z3233 u31 31) u61 61) u64 64)⟩⟩,⟨⟨Z908,Z4608,Z908,Z908⟩,⟨(R u4 Z1827 4),Z5495,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2661,(R (R Z6492 u64 64) u128 128),Z2661,Z2661⟩,⟨Z3550,(R (R (R Z7289 u64 64) u110 110) u128 128),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3784,Z7514,(R u68 Z170 68)⟩,⟨(R u87 Z1160 87),Z5073,(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨Z2068,(R Z5743 u103 103),Z2068,Z2068⟩,⟨(R u53 Z2817 53),(R (R (R Z6855 u31 31) u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z415 65),Z4168,(R (R Z7726 u64 64) u128 128),(R u65 Z415 65)⟩,⟨Z1335,Z5181,Z1335,Z1335⟩,⟨Z2240,Z5848,Z2240,Z2240⟩,⟨(R u57 (R u42 Z2956 42) 57),(R Z7013 u47 47),(R u57 (R u42 Z2956 42) 57),(R u57 (R u42 Z2956 42) 57)⟩⟩,⟨⟨(R u78 Z681 78),Z4479,(R (R (R Z7847 u47 47) u64 64) u128 128),(R u78 Z681 78)⟩,⟨(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64),Z5407,(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64)⟩,⟨(R (R Z2479 u47 47) u64 64),Z6213,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3331,Z7181,Z3331,Z3331⟩⟩,⟨⟨Z952,(R Z4638 u124 124),Z952,Z952⟩,⟨(R u68 Z1864 68),(R Z5656 u103 103),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2684,(R (R (R Z6566 u30 30) u64 64) u128 128),Z2684,Z2684⟩,⟨Z3595,(R (R Z7352 u64 64) u128 128),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3677,Z7409,(R u1 Z18 1)⟩,⟨(R u68 Z1006 68),Z4670,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1939,Z5686,Z1939,Z1939⟩,⟨(R u53 Z2731 53),(R Z6658 u110 110),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z225,Z3835,(R Z7584 u110 110),Z225⟩,⟨(R u32 Z1200 32),(R Z5099 u124 124),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u121 Z2123 121),Z5801,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2897,Z6902,Z2897,Z2897⟩⟩,⟨⟨(R u15 Z506 15),Z4280,(R (R (R Z7768 u30 30) u64 64) u128 128),(R u15 Z506 15)⟩,⟨Z1378,(R Z5324 u124 124),Z1378,Z1378⟩,⟨(R (R Z2294 u106 106) u124 124),Z5868,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨(R u121 Z3040 121),Z7048,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨Z758,Z4508,Z758,Z758⟩,⟨Z1739,(R Z5455 u103 103),Z1739,Z1739⟩,⟨Z2573,Z6318,Z2573,Z2573⟩,⟨Z3415,(R Z7238 u30 30),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3718,(R (R (R Z7452 u30 30) u64 64) u128 128),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1076,Z4696,Z1076,Z1076⟩,⟨(R Z1974 u110 110),(R Z5702 u124 124),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u117 Z2750 117),(R (R Z6710 u64 64) u128 128),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u87 Z310 87),Z3874,(R (R (R Z7651 u30 30) u64 64) u128 128),(R u87 Z310 87)⟩,⟨(R u57 (R u29 Z1254 29) 57),(R Z5142 u103 103),(R u57 (R u29 Z1254 29) 57),(R u57 (R u29 Z1254 29) 57)⟩,⟨(R u42 Z2157 42),(R Z5820 u124 124),(R u42 Z2157 42),(R u42 Z2157 42)⟩,⟨(R u57 Z2922 57),(R (R Z6931 u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z557 4),Z4311,Z7801,(R u4 Z557 4)⟩,⟨(R u32 Z1405 32),(R Z5367 u103 103),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2350,Z6042,Z2350,Z2350⟩,⟨(R (R (R Z3180 u30 30) u61 61) u64 64),(R Z7118 u30 30),(R (R (R Z3180 u30 30) u61 61) u64 64),(R (R (R Z3180 u30 30) u61 61) u64 64)⟩⟩,⟨⟨Z864,(R Z4548 u103 103),Z864,Z864⟩,⟨Z1787,Z5482,Z1787,Z1787⟩,⟨Z2611,Z6402,Z2611,Z2611⟩,⟨Z3495,(R Z7269 u47 47),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3758,(R Z7479 u110 110),(R u4 Z158 4)⟩,⟨Z1118,Z4719,Z1118,Z1118⟩,⟨Z2036,(R Z5730 u103 103),Z2036,Z2036⟩,⟨(R u117 Z2782 117),Z6781,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u68 Z367 68),Z4127,(R (R Z7701 u31 31) u110 110),(R u68 Z367 68)⟩,⟨Z1317,(R Z5169 u124 124),Z1317,Z1317⟩,⟨Z2222,(R Z5836 u124 124),Z2222,Z2222⟩,⟨(R u121 Z2944 121),(R (R Z6981 u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z595,Z4356,(R (R (R Z7829 u64 64) u110 110) u128 128),Z595⟩,⟨(R (R (R (R u29 Z1470 29) u30 30) u31 31) u61 61),(R Z5394 u124 124),(R (R (R (R u29 Z1470 29) u30 30) u31 31) u61 61),(R (R (R (R u29 Z1470 29) u30 30) u31 31) u61 61)⟩,⟨(R (R Z2451 u79 79) u103 103),Z6142,(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,⟨Z3256,(R Z7159 u110 110),Z3256,Z3256⟩⟩,⟨⟨Z915,Z4614,Z915,Z915⟩,⟨(R u4 Z1836 4),Z5499,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2667,Z6513,Z2667,Z2667⟩,⟨Z3568,Z7295,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3791,(R (R (R Z7530 u30 30) u64 64) u128 128),(R u68 Z174 68)⟩,⟨(R u87 Z1164 87),Z5080,(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨Z2073,(R (R Z5747 u103 103) u124 124),Z2073,Z2073⟩,⟨(R u117 Z2834 117),(R (R Z6868 u64 64) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u65 Z424 65),Z4176,(R (R Z7732 u64 64) u128 128),(R u65 Z424 65)⟩,⟨Z1339,Z5185,Z1339,Z1339⟩,⟨(R u42 Z2245 42),Z5852,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R (R Z2998 u106 106) u124 124),(R Z7024 u47 47),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R u78 Z689 78),Z4484,(R (R (R Z7852 u47 47) u64 64) u128 128),(R u78 Z689 78)⟩,⟨Z1659,Z5411,Z1659,Z1659⟩,⟨Z2489,Z6226,Z2489,Z2489⟩,⟨Z3351,(R (R Z7187 u64 64) u128 128),Z3351,Z3351⟩⟩,⟨⟨(R u87 Z961 87),Z4642,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R u53 Z1883 53),(R Z5661 u103 103),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨Z2699,(R Z6582 u31 31),Z2699,Z2699⟩,⟨Z3615,(R (R Z7367 u31 31) u47 47),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3684,(R (R Z7422 u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R u68 Z1013 68),Z4678,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1948,(R Z5690 u124 124),Z1948,Z1948⟩,⟨(R u117 Z2737 117),(R Z6674 u110 110),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z251,Z3841,(R (R (R Z7604 u31 31) u64 64) u128 128),Z251⟩,⟨(R u87 Z1211 87),Z5129,(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨(R Z2131 u106 106),(R Z5808 u124 124),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z2906 u128 128),Z6910,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨Z529,Z4290,(R Z7777 u31 31),Z529⟩,⟨Z1386,Z5354,Z1386,Z1386⟩,⟨(R (R Z2319 u47 47) u61 61),(R Z5872 u124 124),(R (R Z2319 u47 47) u61 61),(R (R Z2319 u47 47) u61 61)⟩,⟨Z3072,(R (R Z7067 u64 64) u128 128),Z3072,Z3072⟩⟩,⟨⟨(R u15 Z767 15),Z4512,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1760 u106 106),(R Z5460 u103 103),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2584,(R Z6334 u110 110),Z2584,Z2584⟩,⟨Z3422,(R (R Z7247 u64 64) u128 128),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3724,(R (R Z7458 u31 31) u47 47),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z1098 u30 30),Z4703,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1981,(R Z5706 u124 124),Z1981,Z1981⟩,⟨(R u53 Z2754 53),Z6725,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z339 4),Z3878,(R (R Z7677 u64 64) u128 128),(R u4 Z339 4)⟩,⟨(R u121 Z1276 121),(R Z5147 u103 103),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u42 Z2162 42),Z5824,(R u42 Z2162 42),(R u42 Z2162 42)⟩,⟨(R u121 Z2930 121),(R Z6937 u31 31),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4326 u103 103),(R (R Z7807 u64 64) u128 128),(R u4 Z564 4)⟩,⟨(R u32 Z1413 32),(R Z5371 u103 103),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2356,Z6082,Z2356,Z2356⟩,⟨(R (R Z3184 u30 30) u64 64),(R (R Z7127 u64 64) u128 128),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨Z887,Z4594,Z887,Z887⟩,⟨(R Z1813 u103 103),Z5486,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2634,Z6442,Z2634,Z2634⟩,⟨Z3505,(R (R Z7277 u64 64) u128 128),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3762,(R (R Z7483 u47 47) u110 110),(R u68 Z162 68)⟩,⟨Z1124,(R Z4725 u124 124),Z1124,Z1124⟩,⟨Z2042,(R (R Z5735 u103 103) u124 124),Z2042,Z2042⟩,⟨(R u117 Z2786 117),(R Z6802 u110 110),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u68 Z377 68),Z4142,(R (R Z7711 u64 64) u128 128),(R u68 Z377 68)⟩,⟨Z1327,Z5173,Z1327,Z1327⟩,⟨Z2230,(R Z5840 u124 124),Z2230,Z2230⟩,⟨(R u57 Z2948 57),(R (R Z6992 u30 30) u31 31),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u29 (R u15 Z615 15) 29),Z4363,(R Z7834 u47 47),(R u29 (R u15 Z615 15) 29)⟩,⟨(R u78 Z1543 78),Z5398,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2465,Z6162,Z2465,Z2465⟩,⟨(R Z3260 u128 128),(R (R (R Z7169 u64 64) u110 110) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z932,Z4620,Z932,Z932⟩,⟨(R u68 Z1851 68),(R Z5503 u124 124),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2673,(R (R Z6529 u64 64) u128 128),Z2673,Z2673⟩,⟨Z3577,Z7301,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u1 Z182 1),Z3801,(R Z7542 u110 110),(R u1 Z182 1)⟩,⟨(R u87 Z1172 87),Z5084,(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨(R Z2079 u103 103),(R (R Z5751 u103 103) u124 124),(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u117 (R u87 Z2847 87) 117),(R (R Z6878 u47 47) u110 110),(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩⟩,⟨⟨(R u65 Z431 65),Z4182,(R (R (R (R Z7740 u30 30) u31 31) u64 64) u128 128),(R u65 Z431 65)⟩,⟨Z1349,Z5189,Z1349,Z1349⟩,⟨(R u42 Z2254 42),Z5856,(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R u57 Z3002 57),(R Z7028 u47 47),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z4492,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R u65 Z1694 65),(R Z5415 u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2503 u110 110) u128 128),Z6246,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3357,Z7195,Z3357,Z3357⟩⟩,⟨⟨(R u4 Z976 4),Z4646,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 Z1903 117),Z5674,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R Z2714 u124 124),(R (R (R Z6598 u31 31) u64 64) u128 128),(R Z2714 u124 124),(R Z2714 u124 124)⟩,⟨Z3619,(R (R Z7376 u64 64) u128 128),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3691,(R Z7434 u30 30),(R u65 Z28 65)⟩,⟨(R u53 (R u29 Z1032 29) 53),(R Z4684 u124 124),(R u53 (R u29 Z1032 29) 53),(R u53 (R u29 Z1032 29) 53)⟩,⟨Z1957,Z5694,Z1957,Z1957⟩,⟨(R u117 Z2741 117),(R (R Z6686 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u78 Z268 78),Z3860,(R (R Z7622 u64 64) u128 128),(R u78 Z268 78)⟩,⟨Z1221,Z5133,Z1221,Z1221⟩,⟨(R u42 Z2145 42),Z5812,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R Z2910 u128 128),(R (R Z6916 u64 64) u128 128),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨Z543,Z4300,(R (R Z7784 u31 31) u47 47),Z543⟩,⟨Z1390,Z5358,Z1390,Z1390⟩,⟨Z2334,Z5982,Z2334,Z2334⟩,⟨Z3076,(R Z7079 u47 47),Z3076,Z3076⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R Z4528 u103 103),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R Z1764 u106 106),Z5473,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2600,(R (R Z6348 u64 64) u128 128),Z2600,Z2600⟩,⟨Z3460,(R (R (R Z7256 u30 30) u64 64) u128 128),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3735,(R Z7465 u47 47),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1104,Z4707,Z1104,Z1104⟩,⟨Z2000,(R (R Z5722 u103 103) u124 124),Z2000,Z2000⟩,⟨(R u53 Z2758 53),Z6734,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z346 4),Z3882,(R (R Z7687 u64 64) u128 128),(R u4 Z346 4)⟩,⟨Z1291,Z5161,Z1291,Z1291⟩,⟨(R Z2210 u47 47),Z5828,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 Z2934 121),(R Z6942 u110 110),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4340,(R (R (R Z7814 u64 64) u110 110) u128 128),(R u68 Z580 68)⟩,⟨(R Z1441 u96 96),Z5386,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R u42 Z2365 42),(R (R Z6100 u64 64) u128 128),(R u42 Z2365 42),(R u42 Z2365 42)⟩,⟨(R (R Z3208 u110 110) u128 128),(R Z7140 u31 31),(R (R Z3208 u110 110) u128 128),(R (R Z3208 u110 110) u128 128)⟩⟩,⟨⟨Z895,Z4600,Z895,Z895⟩,⟨(R Z1817 u103 103),(R Z5491 u124 124),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2649,Z6474,Z2649,Z2649⟩,⟨Z3531,(R (R Z7282 u64 64) u128 128),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3778,(R (R Z7488 u64 64) u128 128),(R u68 Z166 68)⟩,⟨Z1128,Z4729,Z1128,Z1128⟩,⟨Z2053,(R Z5739 u103 103),Z2053,Z2053⟩,⟨Z2806,(R (R Z6838 u64 64) u128 128),Z2806,Z2806⟩⟩,⟨⟨(R u1 Z389 1),Z4159,(R Z7720 u47 47),(R u1 Z389 1)⟩,⟨Z1331,Z5177,Z1331,Z1331⟩,⟨Z2236,(R Z5844 u124 124),Z2236,Z2236⟩,⟨(R u57 (R u42 Z2952 42) 57),(R (R Z7006 u31 31) u47 47),(R u57 (R u42 Z2952 42) 57),(R u57 (R u42 Z2952 42) 57)⟩⟩,⟨⟨(R u78 Z634 78),Z4367,(R (R (R Z7841 u47 47) u64 64) u128 128),(R u78 Z634 78)⟩,⟨(R (R Z1548 u93 93) u96 96),Z5402,(R (R Z1548 u93 93) u96 96),(R (R Z1548 u93 93) u96 96)⟩,⟨(R (R Z2475 u47 47) u64 64),Z6182,(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,⟨Z3319,Z7177,Z3319,Z3319⟩⟩,⟨⟨(R Z942 u23 23),Z4633,(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R u68 Z1859 68),(R Z5507 u124 124),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2678,(R Z6549 u30 30),Z2678,Z2678⟩,⟨Z3589,(R Z7334 u31 31),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3826,(R (R Z7556 u64 64) u128 128),(R u65 Z206 65)⟩,⟨(R u87 Z1178 87),Z5090,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2083,(R Z5793 u124 124),Z2083,Z2083⟩,⟨(R Z2880 u64 64),Z6884,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R Z461 u14 14),Z4187,(R (R (R Z7753 u30 30) u64 64) u128 128),(R Z461 u14 14)⟩,⟨(R Z1367 u31 31),Z5315,(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨Z2267,(R Z5860 u124 124),Z2267,Z2267⟩,⟨(R u57 Z3012 57),(R Z7034 u47 47),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u15 Z706 15),Z4500,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1706,Z5445,Z1706,Z1706⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6286,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3375,(R (R Z7201 u64 64) u128 128),Z3375,Z3375⟩⟩,⟨⟨(R u4 Z984 4),Z4656,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1917 117),Z5678,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R Z2718 u124 124),(R (R Z6626 u64 64) u128 128),(R Z2718 u124 124),(R Z2718 u124 124)⟩,⟨Z3641,(R Z7389 u47 47),Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3671,(R (R Z7397 u64 64) u128 128),(R u1 Z14 1)⟩,⟨(R u68 Z999 68),Z4667,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1935,Z5683,Z1935,Z1935⟩,⟨(R u53 Z2726 53),(R (R Z6650 u64 64) u128 128),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z214 65),Z3831,Z7567,(R u65 Z214 65)⟩,⟨(R u32 Z1193 32),Z5096,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u57 Z2097 57),Z5798,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z2891,(R Z6897 u110 110),Z2891,Z2891⟩⟩,⟨⟨(R u15 Z499 15),Z4268,(R (R (R Z7763 u30 30) u47 47) u110 110),(R u15 Z499 15)⟩,⟨Z1374,Z5321,Z1374,Z1374⟩,⟨(R (R Z2291 u106 106) u124 124),Z5865,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R u121 Z3037 121),(R Z7043 u30 30),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R (R (R u15 Z728 15) u31 31) u47 47),Z4505,(R (R (R u15 Z728 15) u31 31) u47 47),(R (R (R u15 Z728 15) u31 31) u47 47)⟩,⟨(R u42 Z1726 42),(R Z5451 u124 124),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6306,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3385,(R Z7229 u31 31),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3712,(R (R Z7444 u30 30) u31 31),(R u65 Z33 65)⟩,⟨(R u117 Z1059 117),Z4691,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R Z1971 u110 110),(R Z5699 u124 124),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u117 Z2747 117),(R (R (R Z6700 u64 64) u110 110) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u15 Z290 15),Z3866,Z7641,(R u15 Z290 15)⟩,⟨(R u57 (R u29 Z1242 29) 57),(R Z5139 u103 103),(R u57 (R u29 Z1242 29) 57),(R u57 (R u29 Z1242 29) 57)⟩,⟨(R u42 Z2154 42),Z5817,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u57 Z2918 57),Z6926,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z551 4),Z4308,(R (R (R (R Z7793 u31 31) u64 64) u110 110) u128 128),(R u4 Z551 4)⟩,⟨(R u32 Z1395 32),(R Z5364 u103 103),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R Z2346 u110 110),(R Z6018 u47 47),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7091 u110 110),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z833,(R (R Z4542 u103 103) u124 124),Z833,Z833⟩,⟨Z1777,(R Z5478 u124 124),Z1777,Z1777⟩,⟨Z2608,(R Z6386 u110 110),Z2608,Z2608⟩,⟨Z3488,Z7266,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3743,(R Z7475 u110 110),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1115,Z4716,Z1115,Z1115⟩,⟨Z2033,(R Z5727 u103 103),Z2033,Z2033⟩,⟨(R u53 Z2763 53),Z6756,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3966,(R (R Z7694 u30 30) u47 47),(R u68 Z361 68)⟩,⟨(R Z1313 u30 30),Z5166,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2219,Z5833,Z2219,Z2219⟩,⟨(R u121 Z2940 121),Z6964,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4353,(R Z7824 u47 47),(R u68 Z589 68)⟩,⟨(R (R Z1446 u96 96) u124 124),Z5391,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2439,Z6118,Z2439,Z2439⟩,⟨(R (R (R (R Z3234 u31 31) u47 47) u61 61) u64 64),(R Z7149 u47 47),(R (R (R (R Z3234 u31 31) u47 47) u61 61) u64 64),(R (R (R (R Z3234 u31 31) u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z911,(R Z4610 u124 124),Z911,Z911⟩,⟨(R u4 Z1828 4),(R Z5496 u124 124),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2662,(R Z6493 u30 30),Z2662,Z2662⟩,⟨Z3563,(R Z7290 u47 47),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3786,(R Z7518 u110 110),(R u68 Z171 68)⟩,⟨(R u87 Z1161 87),Z5076,(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨Z2070,(R (R Z5744 u103 103) u124 124),Z2070,Z2070⟩,⟨(R u53 Z2818 53),Z6858,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z418 65),Z4170,(R (R Z7727 u47 47) u110 110),(R u65 Z418 65)⟩,⟨Z1336,Z5182,Z1336,Z1336⟩,⟨Z2241,Z5849,Z2241,Z2241⟩,⟨(R u121 Z2977 121),(R (R Z7015 u64 64) u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u78 Z683 78),Z4480,(R (R Z7848 u64 64) u128 128),(R u78 Z683 78)⟩,⟨(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64),Z5408,(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64)⟩,⟨(R Z2480 u64 64),Z6214,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3337,Z7182,Z3337,Z3337⟩⟩,⟨⟨(R u87 Z954 87),(R Z4639 u124 124),(R u87 Z954 87),(R u87 Z954 87)⟩,⟨Z1871,(R Z5657 u103 103),Z1871,Z1871⟩,⟨Z2689,(R (R (R Z6568 u30 30) u64 64) u128 128),Z2689,Z2689⟩,⟨Z3596,(R (R Z7353 u30 30) u31 31),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3680,(R (R Z7410 u64 64) u128 128),(R u65 Z20 65)⟩,⟨(R u68 Z1008 68),Z4671,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1942,Z5687,Z1942,Z1942⟩,⟨(R u53 Z2732 53),Z6666,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z228,Z3837,Z7586,Z228⟩,⟨(R u32 Z1202 32),Z5100,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u121 Z2125 121),(R Z5804 u124 124),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2898,Z6905,Z2898,Z2898⟩⟩,⟨⟨(R u15 Z512 15),Z4282,(R Z7771 u31 31),(R u15 Z512 15)⟩,⟨Z1379,Z5325,Z1379,Z1379⟩,⟨Z2295,(R Z5869 u124 124),Z2295,Z2295⟩,⟨(R u121 Z3041 121),(R Z7050 u47 47),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),Z4509,(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨Z1741,(R Z5456 u103 103),Z1741,Z1741⟩,⟨Z2576,Z6322,Z2576,Z2576⟩,⟨Z3417,Z7242,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3719,(R Z7454 u31 31),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1077,(R Z4700 u124 124),Z1077,Z1077⟩,⟨(R Z1975 u110 110),Z5703,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u117 Z2751 117),(R (R Z6712 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z3875,(R (R (R Z7659 u31 31) u64 64) u128 128),(R (R Z329 u79 79) u103 103)⟩,⟨(R u121 Z1265 121),(R Z5144 u103 103),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u42 Z2159 42),Z5821,(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨(R u57 Z2927 57),Z6934,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4312,(R (R Z7802 u64 64) u128 128),(R u4 Z560 4)⟩,⟨(R u32 Z1406 32),(R Z5368 u103 103),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2351,Z6054,Z2351,Z2351⟩,⟨(R (R (R Z3181 u30 30) u61 61) u64 64),Z7120,(R (R (R Z3181 u30 30) u61 61) u64 64),(R (R (R Z3181 u30 30) u61 61) u64 64)⟩⟩,⟨⟨Z879,(R Z4551 u103 103),Z879,Z879⟩,⟨Z1788,Z5483,Z1788,Z1788⟩,⟨Z2613,Z6418,Z2613,Z2613⟩,⟨Z3498,(R (R Z7271 u64 64) u128 128),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3759,(R Z7480 u47 47),(R u68 Z159 68)⟩,⟨Z1119,Z4720,Z1119,Z1119⟩,⟨Z2038,(R Z5731 u103 103),Z2038,Z2038⟩,⟨(R u117 Z2783 117),Z6787,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u68 Z371 68),Z4128,(R (R (R Z7704 u31 31) u64 64) u128 128),(R u68 Z371 68)⟩,⟨Z1320,Z5170,Z1320,Z1320⟩,⟨Z2224,Z5837,Z2224,Z2224⟩,⟨(R u121 Z2945 121),(R Z6982 u30 30),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z599,(R Z4358 u124 124),(R (R (R Z7831 u47 47) u64 64) u128 128),Z599⟩,⟨(R (R (R (R u29 Z1471 29) u30 30) u31 31) u61 61),Z5395,(R (R (R (R u29 Z1471 29) u30 30) u31 31) u61 61),(R (R (R (R u29 Z1471 29) u30 30) u31 31) u61 61)⟩,⟨(R (R Z2452 u79 79) u103 103),Z6146,(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,⟨Z3257,(R (R Z7162 u64 64) u128 128),Z3257,Z3257⟩⟩,⟨⟨Z916,Z4615,Z916,Z916⟩,⟨(R u4 Z1837 4),(R Z5500 u124 124),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2668,Z6514,Z2668,Z2668⟩,⟨Z3570,(R Z7298 u31 31),Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z175,Z3794,(R (R (R Z7538 u31 31) u64 64) u128 128),Z175⟩,⟨(R u87 Z1165 87),Z5081,(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨Z2076,(R Z5748 u103 103),Z2076,Z2076⟩,⟨(R u117 (R u87 Z2836 87) 117),(R (R Z6873 u64 64) u128 128),(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4178 u124 124),(R (R Z7736 u30 30) u31 31),(R u65 Z427 65)⟩,⟨Z1340,Z5186,Z1340,Z1340⟩,⟨(R u42 Z2246 42),Z5853,(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨Z2999,Z7025,Z2999,Z2999⟩⟩,⟨⟨(R u78 Z690 78),Z4485,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u1 Z1663 1),(R Z5412 u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2498,(R (R Z6230 u64 64) u128 128),Z2498,Z2498⟩,⟨Z3352,Z7190,Z3352,Z3352⟩⟩,⟨⟨Z967,Z4643,Z967,Z967⟩,⟨(R u53 Z1885 53),(R Z5662 u103 103),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2704,(R (R Z6586 u31 31) u110 110),Z2704,Z2704⟩,⟨Z3616,(R Z7368 u31 31),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3686,Z7428,(R u65 Z25 65)⟩,⟨(R u68 Z1015 68),Z4680,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1949,Z5691,Z1949,Z1949⟩,⟨(R u117 Z2738 117),(R Z6678 u47 47),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R Z254 u14 14),Z3854,(R Z7609 u47 47),(R Z254 u14 14)⟩,⟨(R u87 Z1212 87),Z5130,(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨(R u42 Z2137 42),Z5809,(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨(R Z2907 u128 128),Z6911,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨Z535,Z4294,(R (R Z7779 u31 31) u47 47),Z535⟩,⟨Z1387,Z5355,Z1387,Z1387⟩,⟨(R Z2320 u61 61),Z5954,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨(R Z3073 u64 64),(R Z7072 u30 30),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R Z4518 u103 103),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨Z1761,(R (R Z5461 u103 103) u124 124),Z1761,Z1761⟩,⟨Z2585,(R Z6338 u47 47),Z2585,Z2585⟩,⟨Z3424,(R (R Z7248 u30 30) u31 31),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3727,(R (R (R Z7460 u31 31) u64 64) u128 128),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z1100 u30 30),Z4704,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1984,Z5707,Z1984,Z1984⟩,⟨(R u53 Z2755 53),(R Z6727 u110 110),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u4 Z340 4),Z3879,(R (R Z7681 u64 64) u128 128),(R u4 Z340 4)⟩,⟨(R u121 Z1277 121),Z5157,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2189,(R Z5825 u124 124),Z2189,Z2189⟩,⟨(R u121 Z2931 121),Z6938,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4328 u103 103),(R Z7808 u110 110),(R u4 Z566 4)⟩,⟨Z1418,(R Z5372 u103 103),Z1418,Z1418⟩,⟨(R u42 Z2359 42),(R Z6086 u110 110),(R u42 Z2359 42),(R u42 Z2359 42)⟩,⟨(R (R Z3205 u110 110) u128 128),(R (R Z7128 u30 30) u31 31),(R (R Z3205 u110 110) u128 128),(R (R Z3205 u110 110) u128 128)⟩⟩,⟨⟨Z888,Z4596,Z888,Z888⟩,⟨(R Z1814 u103 103),Z5487,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2635,(R (R Z6446 u64 64) u128 128),Z2635,Z2635⟩,⟨Z3527,(R Z7279 u110 110),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3763,(R (R (R Z7485 u64 64) u110 110) u128 128),(R u68 Z163 68)⟩,⟨Z1125,(R Z4726 u124 124),Z1125,Z1125⟩,⟨Z2044,(R Z5736 u103 103),Z2044,Z2044⟩,⟨(R u117 Z2787 117),(R (R Z6805 u64 64) u128 128),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4148 u103 103),Z7712,(R u68 Z378 68)⟩,⟨Z1328,Z5174,Z1328,Z1328⟩,⟨Z2233,Z5841,Z2233,Z2233⟩,⟨(R u57 (R u42 Z2949 42) 57),(R (R Z6997 u30 30) u110 110),(R u57 (R u42 Z2949 42) 57),(R u57 (R u42 Z2949 42) 57)⟩⟩,⟨⟨(R u29 Z618 29),Z4364,(R (R Z7836 u64 64) u128 128),(R u29 Z618 29)⟩,⟨Z1544,Z5399,Z1544,Z1544⟩,⟨Z2467,(R (R Z6166 u64 64) u128 128),Z2467,Z2467⟩,⟨(R Z3261 u128 128),(R (R (R Z7171 u47 47) u64 64) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R Z938 u23 23),Z4622,(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R u68 Z1853 68),Z5504,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2674,(R (R Z6530 u64 64) u128 128),Z2674,Z2674⟩,⟨Z3579,(R Z7303 u110 110),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3803,(R Z7543 u47 47),(R u1 Z186 1)⟩,⟨(R u87 Z1175 87),(R Z5085 u124 124),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R Z2080 u103 103),(R Z5752 u103 103),(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨Z2859,(R (R (R Z6880 u64 64) u110 110) u128 128),Z2859,Z2859⟩⟩,⟨⟨Z436,Z4183,(R (R Z7744 u30 30) u110 110),Z436⟩,⟨(R Z1362 u31 31),(R Z5190 u124 124),(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨(R u42 Z2255 42),(R Z5857 u124 124),(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨(R u57 Z3003 57),(R (R Z7030 u64 64) u128 128),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z4494,(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨(R u65 Z1698 65),(R Z5416 u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2504 u110 110) u128 128),Z6270,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3359,Z7196,Z3359,Z3359⟩⟩,⟨⟨(R u4 Z978 4),Z4647,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 Z1905 117),Z5675,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2715,(R (R (R Z6600 u31 31) u64 64) u128 128),Z2715,Z2715⟩,⟨Z3620,(R (R Z7382 u64 64) u128 128),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3692,Z7437,(R u65 Z29 65)⟩,⟨(R u53 (R u29 Z1041 29) 53),Z4686,(R u53 (R u29 Z1041 29) 53),(R u53 (R u29 Z1041 29) 53)⟩,⟨Z1962,(R Z5695 u124 124),Z1962,Z1962⟩,⟨(R u117 Z2742 117),(R (R Z6690 u47 47) u110 110),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u78 Z269 78),Z3861,(R (R Z7626 u64 64) u128 128),(R u78 Z269 78)⟩,⟨Z1224,Z5134,Z1224,Z1224⟩,⟨(R u42 Z2147 42),Z5813,(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R Z2911 u128 128),Z6920,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R Z544 u79 79),(R Z4302 u124 124),(R (R (R Z7786 u31 31) u64 64) u128 128),(R Z544 u79 79)⟩,⟨Z1391,Z5359,Z1391,Z1391⟩,⟨Z2336,(R Z5994 u31 31),Z2336,Z2336⟩,⟨(R Z3077 u64 64),(R (R Z7081 u64 64) u128 128),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4532 u103 103),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1765,Z5474,Z1765,Z1765⟩,⟨Z2601,Z6350,Z2601,Z2601⟩,⟨Z3462,(R Z7259 u31 31),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3737,(R (R Z7467 u64 64) u128 128),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1105,Z4708,Z1105,Z1105⟩,⟨(R Z2001 u47 47),(R Z5723 u103 103),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u53 Z2759 53),Z6740,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z347 4),Z3883,(R Z7689 u30 30),(R u4 Z347 4)⟩,⟨Z1296,(R Z5162 u124 124),Z1296,Z1296⟩,⟨(R Z2212 u47 47),(R Z5829 u124 124),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 Z2936 121),(R Z6943 u47 47),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4342,(R (R (R Z7816 u47 47) u64 64) u128 128),(R u68 Z581 68)⟩,⟨(R (R Z1442 u96 96) u124 124),(R Z5387 u124 124),(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨(R Z2372 u14 14),Z6102,(R Z2372 u14 14),(R Z2372 u14 14)⟩,⟨(R Z3209 u110 110),(R (R Z7141 u31 31) u110 110),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨Z897,Z4602,Z897,Z897⟩,⟨Z1818,Z5492,Z1818,Z1818⟩,⟨Z2658,(R Z6478 u110 110),Z2658,Z2658⟩,⟨Z3533,(R Z7284 u47 47),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3780,Z7504,(R u68 Z167 68)⟩,⟨(R u87 Z1156 87),Z4730,(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨Z2055,(R (R Z5740 u103 103) u124 124),Z2055,Z2055⟩,⟨(R u53 Z2807 53),(R (R Z6839 u30 30) u31 31),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u1 Z392 1),Z4165,(R (R Z7722 u64 64) u128 128),(R u1 Z392 1)⟩,⟨Z1332,Z5178,Z1332,Z1332⟩,⟨Z2237,Z5845,Z2237,Z2237⟩,⟨(R u57 Z2953 57),(R (R (R Z7008 u31 31) u64 64) u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),Z4368,(R (R Z7842 u64 64) u128 128),(R (R Z651 u79 79) u93 93)⟩,⟨(R u87 Z1597 87),Z5403,(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨(R Z2476 u47 47),Z6190,(R Z2476 u47 47),(R Z2476 u47 47)⟩,⟨Z3321,(R Z7178 u30 30),Z3321,Z3321⟩⟩,⟨⟨(R u87 Z944 87),Z4635,(R u87 Z944 87),(R u87 Z944 87)⟩,⟨(R u68 Z1860 68),Z5508,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2680,(R (R Z6554 u30 30) u110 110),Z2680,Z2680⟩,⟨Z3591,(R (R Z7342 u64 64) u128 128),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z207 65),Z3827,(R Z7557 u110 110),(R u65 Z207 65)⟩,⟨(R u87 Z1179 87),(R Z5091 u103 103),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R u57 (R u42 Z2086 42) 57),Z5794,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R Z2881 u64 64),Z6885,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u78 Z472 78),Z4188,(R (R Z7755 u30 30) u110 110),(R u78 Z472 78)⟩,⟨Z1368,(R Z5316 u103 103),Z1368,Z1368⟩,⟨Z2273,(R Z5861 u124 124),Z2273,Z2273⟩,⟨(R u57 Z3013 57),(R (R (R Z7035 u47 47) u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u15 Z707 15),(R Z4501 u124 124),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1712,Z5446,Z1712,Z1712⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z6290 u64 64) u128 128),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3376,(R Z7205 u30 30),Z3376,Z3376⟩⟩,⟨⟨(R u4 Z986 4),(R Z4662 u124 124),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1919 u103 103),Z5679,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u53 Z2721 53),Z6634,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3642,(R (R Z7391 u64 64) u128 128),Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3674,Z7398,(R u1 Z15 1)⟩,⟨(R u68 Z1002 68),Z4668,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1936,(R Z5684 u124 124),Z1936,Z1936⟩,⟨(R u53 Z2728 53),(R (R Z6652 u64 64) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z218 65),Z3832,Z7576,(R u65 Z218 65)⟩,⟨(R u32 Z1196 32),Z5097,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R u57 Z2099 57),(R Z5799 u124 124),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z2892,(R Z6898 u47 47),Z2892,Z2892⟩⟩,⟨⟨(R u15 Z500 15),(R Z4270 u103 103),(R (R (R (R Z7765 u30 30) u64 64) u110 110) u128 128),(R u15 Z500 15)⟩,⟨Z1375,Z5322,Z1375,Z1375⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z5866 u124 124),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R u121 Z3038 121),Z7045,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R (R (R u15 Z729 15) u31 31) u47 47),Z4506,(R (R (R u15 Z729 15) u31 31) u47 47),(R (R (R u15 Z729 15) u31 31) u47 47)⟩,⟨(R u42 Z1729 42),Z5452,(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6310 u30 30),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3412,(R Z7235 u47 47),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3713,(R Z7446 u30 30),(R u65 Z34 65)⟩,⟨(R u117 (R u87 Z1062 87) 117),Z4692,(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨(R Z1972 u110 110),Z5700,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u117 Z2748 117),(R (R (R Z6706 u47 47) u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u15 Z296 15),Z3868,(R (R Z7642 u64 64) u128 128),(R u15 Z296 15)⟩,⟨(R u57 (R u29 Z1248 29) 57),(R Z5140 u103 103),(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,⟨(R u42 Z2155 42),Z5818,(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨(R u57 Z2920 57),(R Z6928 u110 110),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4309,(R (R (R (R Z7795 u31 31) u47 47) u64 64) u128 128),(R u4 Z554 4)⟩,⟨Z1398,(R Z5365 u103 103),Z1398,Z1398⟩,⟨Z2347,Z6030,Z2347,Z2347⟩,⟨Z3158,(R (R Z7106 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4544 u103 103) u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1779,Z5479,Z1779,Z1779⟩,⟨Z2609,Z6394,Z2609,Z2609⟩,⟨Z3489,Z7267,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3749,(R Z7476 u47 47),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1116,Z4717,Z1116,Z1116⟩,⟨Z2034,(R Z5728 u103 103),Z2034,Z2034⟩,⟨(R u117 Z2780 117),(R Z6760 u110 110),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u68 Z365 68),Z4125,(R Z7695 u30 30),(R u68 Z365 68)⟩,⟨Z1315,Z5167,Z1315,Z1315⟩,⟨Z2220,Z5834,Z2220,Z2220⟩,⟨(R u121 Z2942 121),(R (R Z6970 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4354,(R (R Z7826 u64 64) u128 128),(R u68 Z590 68)⟩,⟨(R u29 Z1464 29),Z5392,(R u29 Z1464 29),(R u29 Z1464 29)⟩,⟨(R (R Z2449 u79 79) u103 103),Z6126,(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,⟨(R (R (R (R Z3235 u31 31) u47 47) u61 61) u64 64),(R (R Z7151 u64 64) u128 128),(R (R (R (R Z3235 u31 31) u47 47) u61 61) u64 64),(R (R (R (R Z3235 u31 31) u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z913,(R Z4612 u124 124),Z913,Z913⟩,⟨(R u4 Z1831 4),Z5497,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2665,(R Z6494 u30 30),Z2665,Z2665⟩,⟨Z3564,(R (R (R Z7291 u47 47) u64 64) u128 128),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3787,(R (R Z7521 u64 64) u128 128),(R u68 Z172 68)⟩,⟨(R u87 Z1162 87),(R Z5077 u103 103),(R u87 Z1162 87),(R u87 Z1162 87)⟩,⟨Z2071,(R Z5745 u103 103),Z2071,Z2071⟩,⟨(R u53 Z2820 53),(R Z6860 u47 47),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z421 65),Z4172,(R (R (R Z7729 u64 64) u110 110) u128 128),(R u65 Z421 65)⟩,⟨Z1337,Z5183,Z1337,Z1337⟩,⟨Z2242,(R Z5850 u124 124),Z2242,Z2242⟩,⟨(R u121 Z2979 121),(R (R Z7021 u64 64) u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u78 Z684 78),Z4481,(R (R (R (R Z7850 u47 47) u64 64) u110 110) u128 128),(R u78 Z684 78)⟩,⟨(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),(R Z5409 u124 124),(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64)⟩,⟨Z2485,(R Z6218 u110 110),Z2485,Z2485⟩,⟨Z3339,(R Z7184 u110 110),Z3339,Z3339⟩⟩,⟨⟨(R u87 Z956 87),(R Z4640 u124 124),(R u87 Z956 87),(R u87 Z956 87)⟩,⟨(R u53 Z1874 53),(R Z5658 u103 103),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2693,(R Z6570 u31 31),Z2693,Z2693⟩,⟨Z3613,(R (R Z7358 u30 30) u110 110),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3682,Z7418,(R u65 Z21 65)⟩,⟨(R u68 Z1010 68),Z4672,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1945,Z5688,Z1945,Z1945⟩,⟨(R u53 Z2735 53),(R (R Z6670 u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R Z249 u14 14),Z3839,(R (R Z7587 u64 64) u128 128),(R Z249 u14 14)⟩,⟨(R Z1205 u23 23),Z5101,(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨(R u121 Z2126 121),Z5805,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2901,(R Z6908 u31 31),Z2901,Z2901⟩⟩,⟨⟨Z517,Z4286,(R (R Z7772 u31 31) u110 110),Z517⟩,⟨Z1381,Z5326,Z1381,Z1381⟩,⟨(R (R Z2316 u47 47) u61 61),(R Z5870 u124 124),(R (R Z2316 u47 47) u61 61),(R (R Z2316 u47 47) u61 61)⟩,⟨Z3061,(R (R Z7052 u64 64) u128 128),Z3061,Z3061⟩⟩,⟨⟨(R u15 Z765 15),Z4510,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1744,(R Z5457 u103 103),Z1744,Z1744⟩,⟨Z2581,Z6326,Z2581,Z2581⟩,⟨Z3418,(R Z7245 u47 47),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3721,(R Z7455 u31 31),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1082,Z4701,Z1082,Z1082⟩,⟨(R Z1976 u110 110),Z5704,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u117 Z2752 117),Z6716,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z334,Z3876,(R (R Z7666 u64 64) u128 128),Z334⟩,⟨(R u121 Z1270 121),(R (R Z5145 u103 103) u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u42 Z2160 42),Z5822,(R u42 Z2160 42),(R u42 Z2160 42)⟩,⟨(R u57 Z2928 57),Z6935,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4322,Z7803,(R u4 Z561 4)⟩,⟨(R u32 Z1407 32),(R Z5369 u103 103),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u42 Z2353 42),Z6074,(R u42 Z2353 42),(R u42 Z2353 42)⟩,⟨(R (R (R Z3182 u30 30) u61 61) u64 64),Z7123,(R (R (R Z3182 u30 30) u61 61) u64 64),(R (R (R Z3182 u30 30) u61 61) u64 64)⟩⟩,⟨⟨Z882,(R Z4552 u103 103),Z882,Z882⟩,⟨Z1789,Z5484,Z1789,Z1789⟩,⟨Z2622,Z6430,Z2622,Z2622⟩,⟨Z3500,(R Z7274 u110 110),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3760,Z7481,(R u68 Z160 68)⟩,⟨Z1122,(R Z4722 u124 124),Z1122,Z1122⟩,⟨Z2039,(R Z5732 u103 103),Z2039,Z2039⟩,⟨(R u117 Z2784 117),(R (R Z6792 u64 64) u128 128),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u68 Z372 68),Z4130,Z7707,(R u68 Z372 68)⟩,⟨Z1325,Z5171,Z1325,Z1325⟩,⟨Z2225,Z5838,Z2225,Z2225⟩,⟨Z2946,(R Z6989 u47 47),Z2946,Z2946⟩⟩,⟨⟨(R u29 (R u15 Z611 15) 29),Z4361,(R (R Z7832 u64 64) u128 128),(R u29 (R u15 Z611 15) 29)⟩,⟨(R (R (R u29 Z1472 29) u30 30) u61 61),Z5396,(R (R (R u29 Z1472 29) u30 30) u61 61),(R (R (R u29 Z1472 29) u30 30) u61 61)⟩,⟨(R (R Z2453 u79 79) u103 103),Z6150,(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,⟨(R Z3258 u128 128),(R (R Z7166 u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z917,Z4616,Z917,Z917⟩,⟨(R u4 Z1838 4),Z5501,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2671,(R Z6517 u110 110),Z2671,Z2671⟩,⟨Z3574,Z7299,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3797,Z7540,(R u1 Z176 1)⟩,⟨(R u87 Z1166 87),Z5082,(R u87 Z1166 87),(R u87 Z1166 87)⟩,⟨(R Z2077 u103 103),(R Z5749 u103 103),(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R u117 Z2843 117),(R Z6874 u110 110),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4180 u124 124),(R (R (R Z7737 u30 30) u31 31) u110 110),(R u65 Z428 65)⟩,⟨Z1341,(R Z5187 u124 124),Z1341,Z1341⟩,⟨Z2248,(R Z5854 u124 124),Z2248,Z2248⟩,⟨(R u57 Z3000 57),(R (R Z7026 u64 64) u128 128),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u78 Z692 78),Z4487,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u65 Z1689 65),Z5413,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2501 u110 110) u128 128),(R (R Z6232 u64 64) u128 128),(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3353,(R Z7193 u31 31),Z3353,Z3353⟩⟩,⟨⟨Z970,Z4644,Z970,Z970⟩,⟨(R u53 Z1887 53),Z5672,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨Z2705,(R Z6594 u31 31),Z2705,Z2705⟩,⟨Z3617,(R (R (R Z7369 u31 31) u64 64) u128 128),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3689,(R Z7431 u47 47),(R u65 Z26 65)⟩,⟨(R u68 Z1016 68),(R Z4682 u124 124),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1951,Z5692,Z1951,Z1951⟩,⟨(R u117 Z2739 117),Z6682,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u78 Z262 78),Z3858,(R (R Z7617 u64 64) u128 128),(R u78 Z262 78)⟩,⟨(R u87 Z1215 87),Z5131,(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨(R u42 Z2138 42),Z5810,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨Z2908,(R Z6913 u110 110),Z2908,Z2908⟩⟩,⟨⟨(R Z540 u79 79),Z4296,(R (R (R Z7781 u31 31) u64 64) u128 128),(R Z540 u79 79)⟩,⟨Z1388,Z5356,Z1388,Z1388⟩,⟨(R (R Z2321 u47 47) u61 61),Z5958,(R (R Z2321 u47 47) u61 61),(R (R Z2321 u47 47) u61 61)⟩,⟨(R Z3074 u64 64),Z7075,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u78 Z797 78),(R Z4520 u103 103),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R Z1762 u106 106),(R Z5462 u103 103),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2598,Z6342,Z2598,Z2598⟩,⟨Z3425,(R (R Z7253 u30 30) u110 110),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3729,Z7462,(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z1101 u30 30),Z4705,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1987,(R Z5718 u103 103),Z1987,Z1987⟩,⟨(R u53 Z2756 53),(R (R Z6730 u64 64) u128 128),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z341 4),Z3880,(R (R (R Z7684 u64 64) u110 110) u128 128),(R u4 Z341 4)⟩,⟨(R Z1282 u93 93),Z5158,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2193,Z5826,Z2193,Z2193⟩,⟨(R u121 Z2932 121),Z6939,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z574 68),Z4334,(R (R Z7811 u64 64) u128 128),(R u68 Z574 68)⟩,⟨Z1422,Z5382,Z1422,Z1422⟩,⟨(R u42 Z2360 42),Z6094,(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨(R Z3206 u128 128),(R (R (R Z7136 u30 30) u64 64) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z892,Z4598,Z892,Z892⟩,⟨Z1815,Z5488,Z1815,Z1815⟩,⟨Z2639,(R (R Z6448 u64 64) u128 128),Z2639,Z2639⟩,⟨Z3528,(R Z7280 u47 47),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3775,(R Z7486 u47 47),(R u68 Z164 68)⟩,⟨Z1126,(R Z4727 u124 124),Z1126,Z1126⟩,⟨Z2046,(R Z5737 u103 103),Z2046,Z2046⟩,⟨(R u117 Z2788 117),Z6823,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u68 Z379 68),Z4156,(R Z7714 u110 110),(R u68 Z379 68)⟩,⟨Z1329,(R Z5175 u124 124),Z1329,Z1329⟩,⟨Z2234,Z5842,Z2234,Z2234⟩,⟨(R u57 Z2950 57),(R (R Z6998 u30 30) u47 47),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u29 Z619 29),Z4365,(R (R Z7837 u47 47) u110 110),(R u29 Z619 29)⟩,⟨(R u78 Z1545 78),(R Z5400 u124 124),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2469,(R (R Z6168 u64 64) u128 128),Z2469,Z2469⟩,⟨Z3263,(R (R Z7172 u64 64) u128 128),Z3263,Z3263⟩⟩,⟨⟨(R Z940 u23 23),Z4624,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u68 Z1854 68),Z5505,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2675,(R (R Z6534 u30 30) u31 31),Z2675,Z2675⟩,⟨Z3585,(R Z7304 u47 47),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z187 1),Z3806,(R (R Z7551 u64 64) u128 128),(R u1 Z187 1)⟩,⟨(R u87 Z1176 87),Z5086,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R Z2081 u103 103),Z5790,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨Z2865,(R (R (R Z6882 u47 47) u64 64) u128 128),Z2865,Z2865⟩⟩,⟨⟨Z440,Z4184,(R (R (R Z7747 u30 30) u64 64) u128 128),Z440⟩,⟨(R Z1363 u31 31),(R Z5191 u124 124),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R u42 Z2256 42),Z5858,(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨(R u57 Z3010 57),(R (R Z7031 u47 47) u110 110),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z4496,(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R u65 Z1700 65),Z5417,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2506 u110 110) u128 128),Z6274,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3372,(R Z7198 u110 110),Z3372,Z3372⟩⟩,⟨⟨(R u4 Z980 4),Z4648,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1907 117),Z5676,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R Z2716 u124 124),Z6602,(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3632,Z7386,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3696,Z7438,(R u65 Z30 65)⟩,⟨(R u53 (R u29 Z1043 29) 53),Z4688,(R u53 (R u29 Z1043 29) 53),(R u53 (R u29 Z1043 29) 53)⟩,⟨Z1963,Z5696,Z1963,Z1963⟩,⟨(R u117 Z2743 117),(R Z6694 u110 110),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u78 Z274 78),Z3862,(R (R Z7627 u47 47) u110 110),(R u78 Z274 78)⟩,⟨(R Z1234 u96 96),(R Z5135 u124 124),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u42 Z2148 42),(R Z5814 u124 124),(R u42 Z2148 42),(R u42 Z2148 42)⟩,⟨(R u57 Z2914 57),(R Z6923 u31 31),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z545 u79 79),(R Z4303 u124 124),(R (R Z7787 u31 31) u110 110),(R Z545 u79 79)⟩,⟨Z1392,(R Z5360 u124 124),Z1392,Z1392⟩,⟨(R Z2342 u110 110),Z5998,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R Z3078 u64 64),Z7083,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u1 Z817 1),(R Z4536 u103 103),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1770,Z5475,Z1770,Z1770⟩,⟨Z2602,(R Z6362 u30 30),Z2602,Z2602⟩,⟨Z3465,(R (R Z7262 u31 31) u47 47),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3738,(R Z7470 u110 110),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1110,(R Z4710 u124 124),Z1110,Z1110⟩,⟨(R Z2003 u47 47),(R Z5724 u103 103),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u53 Z2760 53),Z6743,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z351 4),Z3884,(R Z7691 u30 30),(R u4 Z351 4)⟩,⟨Z1302,Z5163,Z1302,Z1302⟩,⟨Z2213,Z5830,Z2213,Z2213⟩,⟨(R u121 Z2937 121),(R (R Z6945 u64 64) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z583 68),Z4344,(R (R Z7817 u64 64) u128 128),(R u68 Z583 68)⟩,⟨(R (R Z1443 u96 96) u124 124),Z5388,(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨Z2428,Z6106,Z2428,Z2428⟩,⟨Z3211,(R (R (R Z7144 u31 31) u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨Z899,Z4604,Z899,Z899⟩,⟨(R u4 Z1822 4),Z5493,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2659,Z6486,Z2659,Z2659⟩,⟨Z3534,(R (R Z7286 u64 64) u128 128),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3782,(R Z7508 u110 110),(R u68 Z168 68)⟩,⟨(R u87 Z1157 87),Z4731,(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨Z2056,(R Z5741 u103 103),Z2056,Z2056⟩,⟨(R u53 Z2808 53),(R (R Z6844 u30 30) u110 110),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u1 Z395 1),Z4166,(R Z7723 u110 110),(R u1 Z395 1)⟩,⟨Z1333,Z5179,Z1333,Z1333⟩,⟨Z2238,Z5846,Z2238,Z2238⟩,⟨(R u57 (R u42 Z2954 42) 57),Z7010,(R u57 (R u42 Z2954 42) 57),(R u57 (R u42 Z2954 42) 57)⟩⟩,⟨⟨(R u78 Z679 78),(R Z4472 u103 103),(R (R Z7843 u47 47) u110 110),(R u78 Z679 78)⟩,⟨(R (R (R Z1602 u79 79) u93 93) u96 96),Z5404,(R (R (R Z1602 u79 79) u93 93) u96 96),(R (R (R Z1602 u79 79) u93 93) u96 96)⟩,⟨(R (R Z2477 u47 47) u64 64),Z6206,(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,⟨Z3323,(R Z7179 u31 31),Z3323,Z3323⟩⟩,⟨⟨Z945,Z4636,Z945,Z945⟩,⟨(R u68 Z1862 68),(R Z5654 u103 103),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2681,(R Z6562 u30 30),Z2681,Z2681⟩,⟨Z3593,(R Z7343 u30 30),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z208 65),Z3828,(R (R Z7561 u47 47) u110 110),(R u65 Z208 65)⟩,⟨(R u87 Z1180 87),Z5093,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u57 (R u42 Z2089 42) 57),Z5795,(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨(R Z2883 u64 64),Z6886,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u78 Z478 78),Z4254,(R (R (R Z7758 u30 30) u64 64) u128 128),(R u78 Z478 78)⟩,⟨Z1370,Z5318,Z1370,Z1370⟩,⟨Z2275,Z5862,Z2275,Z2275⟩,⟨(R u57 Z3014 57),(R (R Z7036 u64 64) u128 128),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u15 Z710 15),(R Z4502 u124 124),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u42 Z1717 42),Z5447,(R u42 Z1717 42),(R u42 Z1717 42)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R Z6292 u64 64) u128 128),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3380,Z7220,Z3380,Z3380⟩⟩,⟨⟨(R u4 Z987 4),(R Z4664 u124 124),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1924,Z5680,Z1924,Z1924⟩,⟨(R u53 Z2722 53),(R Z6638 u110 110),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3644,(R (R Z7392 u47 47) u110 110),Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3675,(R Z7401 u30 30),(R u1 Z17 1)⟩,⟨(R u68 Z1004 68),Z4669,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1937,Z5685,Z1937,Z1937⟩,⟨(R u53 Z2729 53),Z6654,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z219 65),Z3833,(R (R Z7577 u64 64) u128 128),(R u65 Z219 65)⟩,⟨(R u32 Z1197 32),Z5098,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u121 Z2121 121),Z5800,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2895,(R (R Z6900 u64 64) u128 128),Z2895,Z2895⟩⟩,⟨⟨(R u15 Z505 15),(R Z4272 u103 103),(R (R (R (R Z7767 u30 30) u47 47) u64 64) u128 128),(R u15 Z505 15)⟩,⟨Z1377,Z5323,Z1377,Z1377⟩,⟨(R Z2293 u124 124),(R Z5867 u124 124),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R u121 Z3039 121),Z7047,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R (R (R u15 Z730 15) u31 31) u47 47),Z4507,(R (R (R u15 Z730 15) u31 31) u47 47),(R (R (R u15 Z730 15) u31 31) u47 47)⟩,⟨Z1735,Z5453,Z1735,Z1735⟩,⟨Z2560,(R Z6314 u31 31),Z2560,Z2560⟩,⟨Z3413,(R (R Z7237 u64 64) u128 128),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3716,(R Z7447 u30 30),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 (R u87 Z1065 87) 117),Z4694,(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨Z1973,Z5701,Z1973,Z1973⟩,⟨(R u117 Z2749 117),(R (R (R Z6708 u47 47) u64 64) u128 128),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R Z304 u23 23),Z3873,(R (R Z7643 u30 30) u31 31),(R Z304 u23 23)⟩,⟨(R u57 (R u29 Z1253 29) 57),(R Z5141 u103 103),(R u57 (R u29 Z1253 29) 57),(R u57 (R u29 Z1253 29) 57)⟩,⟨(R u42 Z2156 42),Z5819,(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R u57 Z2921 57),(R Z6929 u47 47),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z555 4),Z4310,(R (R (R Z7796 u31 31) u64 64) u128 128),(R u4 Z555 4)⟩,⟨(R u32 Z1401 32),(R Z5366 u103 103),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u42 Z2349 42),Z6034,(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨(R (R Z3179 u61 61) u64 64),(R (R Z7117 u64 64) u128 128),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨Z859,(R Z4546 u103 103),Z859,Z859⟩,⟨Z1782,Z5481,Z1782,Z1782⟩,⟨Z2610,(R (R Z6398 u64 64) u128 128),Z2610,Z2610⟩,⟨Z3491,(R Z7268 u110 110),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3756,(R (R Z7478 u64 64) u128 128),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1117,Z4718,Z1117,Z1117⟩,⟨Z2035,(R (R Z5729 u103 103) u124 124),Z2035,Z2035⟩,⟨(R u117 Z2781 117),(R (R Z6763 u64 64) u128 128),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u68 Z366 68),Z4126,(R (R (R Z7696 u30 30) u64 64) u128 128),(R u68 Z366 68)⟩,⟨Z1316,Z5168,Z1316,Z1316⟩,⟨Z2221,(R Z5835 u124 124),Z2221,Z2221⟩,⟨(R u121 Z2943 121),(R Z6979 u47 47),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4355,(R (R Z7827 u47 47) u110 110),(R u68 Z592 68)⟩,⟨(R (R (R (R u29 Z1469 29) u30 30) u31 31) u61 61),Z5393,(R (R (R (R u29 Z1469 29) u30 30) u31 31) u61 61),(R (R (R (R u29 Z1469 29) u30 30) u31 31) u61 61)⟩,⟨(R Z2450 u79 79),(R Z6130 u30 30),(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨(R (R (R Z3237 u31 31) u47 47) u61 61),(R (R Z7157 u64 64) u128 128),(R (R (R Z3237 u31 31) u47 47) u61 61),(R (R (R Z3237 u31 31) u47 47) u61 61)⟩⟩,⟨⟨Z914,Z4613,Z914,Z914⟩,⟨(R u4 Z1834 4),Z5498,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2666,(R Z6497 u31 31),Z2666,Z2666⟩,⟨Z3566,(R (R Z7292 u64 64) u128 128),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3789,(R (R Z7522 u30 30) u31 31),(R u68 Z173 68)⟩,⟨(R u87 Z1163 87),Z5079,(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z2072,(R Z5746 u103 103),Z2072,Z2072⟩,⟨(R u117 Z2833 117),(R (R Z6862 u64 64) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u65 Z422 65),Z4174,(R (R (R Z7731 u47 47) u64 64) u128 128),(R u65 Z422 65)⟩,⟨Z1338,(R Z5184 u124 124),Z1338,Z1338⟩,⟨(R u42 Z2243 42),(R Z5851 u124 124),(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u121 Z2981 121),(R Z7023 u110 110),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u78 Z686 78),Z4483,(R (R (R Z7851 u64 64) u110 110) u128 128),(R u78 Z686 78)⟩,⟨(R (R u32 (R Z1631 u31 31) 32) u64 64),Z5410,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R u32 (R Z1631 u31 31) 32) u64 64)⟩,⟨Z2487,(R Z6222 u47 47),Z2487,Z2487⟩,⟨Z3341,(R Z7185 u47 47),Z3341,Z3341⟩⟩,⟨⟨Z958,Z4641,Z958,Z958⟩,⟨(R u53 Z1879 53),(R (R Z5660 u103 103) u124 124),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2698,(R Z6581 u31 31),Z2698,Z2698⟩,⟨Z3614,(R (R (R Z7361 u30 30) u64 64) u128 128),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3683,Z7421,(R u65 Z23 65)⟩,⟨(R u68 Z1012 68),Z4676,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1947,Z5689,Z1947,Z1947⟩,⟨(R (R u53 Z2736 53) u61 61),(R Z6673 u110 110),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨(R Z250 u14 14),Z3840,(R (R (R Z7596 u30 30) u64 64) u128 128),(R Z250 u14 14)⟩,⟨(R u87 Z1209 87),(R Z5127 u103 103),(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨(R u121 Z2128 121),Z5806,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2904,Z6909,Z2904,Z2904⟩⟩,⟨⟨Z522,Z4288,(R (R (R Z7775 u31 31) u64 64) u128 128),Z522⟩,⟨Z1384,(R Z5352 u103 103),Z1384,Z1384⟩,⟨(R (R Z2318 u47 47) u61 61),Z5871,(R (R Z2318 u47 47) u61 61),(R (R Z2318 u47 47) u61 61)⟩,⟨Z3062,Z7053,Z3062,Z3062⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z4511,(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z1750,(R Z5458 u103 103),Z1750,Z1750⟩,⟨Z2582,Z6330,Z2582,Z2582⟩,⟨Z3420,Z7246,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3722,(R Z7456 u31 31),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1088,Z4702,Z1088,Z1088⟩,⟨Z1978,(R Z5705 u124 124),Z1978,Z1978⟩,⟨Z2753,Z6719,Z2753,Z2753⟩⟩,⟨⟨(R u4 Z335 4),Z3877,(R (R Z7672 u64 64) u128 128),(R u4 Z335 4)⟩,⟨(R u121 Z1271 121),(R Z5146 u103 103),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u42 Z2161 42),Z5823,(R u42 Z2161 42),(R u42 Z2161 42)⟩,⟨(R (R u57 Z2929 57) u61 61),(R Z6936 u30 30),(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨(R u4 Z563 4),Z4324,Z7806,(R u4 Z563 4)⟩,⟨(R u32 Z1412 32),(R (R Z5370 u103 103) u124 124),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u42 Z2354 42),Z6078,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨(R (R Z3183 u30 30) u61 61),(R Z7124 u110 110),(R (R Z3183 u30 30) u61 61),(R (R Z3183 u30 30) u61 61)⟩⟩,⟨⟨Z885,Z4592,Z885,Z885⟩,⟨Z1805,(R Z5485 u124 124),Z1805,Z1805⟩,⟨Z2623,(R Z6434 u110 110),Z2623,Z2623⟩,⟨Z3501,(R Z7275 u47 47),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3761,(R (R Z7482 u64 64) u128 128),(R u68 Z161 68)⟩,⟨Z1123,(R Z4724 u124 124),Z1123,Z1123⟩,⟨Z2040,(R Z5734 u103 103),Z2040,Z2040⟩,⟨(R u117 Z2785 117),Z6798,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z373 68),Z4132,(R Z7708 u110 110),(R u68 Z373 68)⟩,⟨Z1326,Z5172,Z1326,Z1326⟩,⟨Z2228,Z5839,Z2228,Z2228⟩,⟨(R u57 Z2947 57),(R (R Z6991 u64 64) u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u29 (R u15 Z613 15) 29),Z4362,(R Z7833 u110 110),(R u29 (R u15 Z613 15) 29)⟩,⟨(R (R (R u29 Z1473 29) u31 31) u61 61),Z5397,(R (R (R u29 Z1473 29) u31 31) u61 61),(R (R (R u29 Z1473 29) u31 31) u61 61)⟩,⟨Z2454,(R Z6154 u110 110),Z2454,Z2454⟩,⟨(R Z3259 u128 128),(R (R Z7167 u47 47) u110 110),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z926,Z4619,Z926,Z926⟩,⟨(R u68 Z1848 68),Z5502,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2672,(R Z6518 u110 110),Z2672,Z2672⟩,⟨Z3575,Z7300,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3799,Z7541,(R u1 Z180 1)⟩,⟨(R u87 Z1169 87),Z5083,(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨(R Z2078 u103 103),(R (R Z5750 u103 103) u124 124),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u117 (R u87 Z2845 87) 117),(R (R Z6877 u64 64) u128 128),(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩,⟨⟨(R u65 Z430 65),Z4181,(R (R (R Z7738 u30 30) u31 31) u47 47),(R u65 Z430 65)⟩,⟨Z1343,Z5188,Z1343,Z1343⟩,⟨(R u42 Z2253 42),Z5855,(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨(R u57 Z3001 57),(R Z7027 u110 110),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u78 Z695 78),Z4490,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u65 Z1692 65),Z5414,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2502 u110 110),Z6234,(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3355,Z7194,Z3355,Z3355⟩⟩,⟨⟨(R u4 Z973 4),Z4645,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u53 Z1891 53),Z5673,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R Z2713 u124 124),(R (R (R Z6597 u31 31) u64 64) u128 128),(R Z2713 u124 124),(R Z2713 u124 124)⟩,⟨Z3618,(R Z7373 u110 110),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3690,(R (R Z7433 u64 64) u128 128),(R u65 Z27 65)⟩,⟨Z1023,(R Z4683 u124 124),Z1023,Z1023⟩,⟨Z1954,Z5693,Z1954,Z1954⟩,⟨(R u117 Z2740 117),(R (R Z6685 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u78 Z263 78),Z3859,(R Z7620 u47 47),(R u78 Z263 78)⟩,⟨(R u87 Z1218 87),Z5132,(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨(R u42 Z2140 42),(R Z5811 u124 124),(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R Z2909 u128 128),(R Z6914 u47 47),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R Z541 u79 79),Z4298,(R Z7782 u31 31),(R Z541 u79 79)⟩,⟨Z1389,Z5357,Z1389,Z1389⟩,⟨Z2332,Z5970,Z2332,Z2332⟩,⟨(R Z3075 u64 64),Z7076,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u78 Z799 78),(R Z4524 u103 103),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R Z1763 u106 106),(R Z5463 u103 103),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2599,(R (R Z6346 u64 64) u128 128),Z2599,Z2599⟩,⟨Z3427,(R (R Z7254 u30 30) u47 47),Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z88,Z3733,(R Z7464 u110 110),Z88⟩,⟨Z1103,Z4706,Z1103,Z1103⟩,⟨(R Z1998 u47 47),(R Z5721 u103 103),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u53 Z2757 53),Z6733,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u4 Z345 4),Z3881,(R (R (R Z7686 u47 47) u64 64) u128 128),(R u4 Z345 4)⟩,⟨Z1288,Z5159,Z1288,Z1288⟩,⟨Z2198,Z5827,Z2198,Z2198⟩,⟨(R u121 Z2933 121),Z6940,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z577 68),Z4336,(R (R Z7812 u47 47) u110 110),(R u68 Z577 68)⟩,⟨Z1423,Z5383,Z1423,Z1423⟩,⟨Z2362,(R (R Z6098 u64 64) u128 128),Z2362,Z2362⟩,⟨(R (R Z3207 u110 110) u128 128),(R Z7137 u31 31),(R (R Z3207 u110 110) u128 128),(R (R Z3207 u110 110) u128 128)⟩⟩,⟨⟨Z894,Z4599,Z894,Z894⟩,⟨(R Z1816 u103 103),Z5490,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2648,(R Z6454 u30 30),Z2648,Z2648⟩,⟨Z3530,Z7281,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3776,(R (R (R Z7487 u47 47) u64 64) u128 128),(R u68 Z165 68)⟩,⟨Z1127,(R Z4728 u124 124),Z1127,Z1127⟩,⟨Z2052,(R Z5738 u103 103),Z2052,Z2052⟩,⟨(R u117 Z2789 117),(R (R Z6828 u64 64) u128 128),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z384,Z4157,(R (R Z7717 u64 64) u128 128),Z384⟩,⟨Z1330,Z5176,Z1330,Z1330⟩,⟨Z2235,Z5843,Z2235,Z2235⟩,⟨(R u57 Z2951 57),(R (R (R Z7000 u30 30) u64 64) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u78 Z632 78),Z4366,(R (R (R Z7839 u64 64) u110 110) u128 128),(R u78 Z632 78)⟩,⟨(R u78 Z1546 78),Z5401,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2472,Z6174,Z2472,Z2472⟩,⟨Z3317,Z7176,Z3317,Z3317⟩⟩,⟨⟨Z941,Z4632,Z941,Z941⟩,⟨(R u68 Z1857 68),(R Z5506 u124 124),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2677,(R Z6542 u30 30),Z2677,Z2677⟩,⟨Z3586,(R (R Z7306 u64 64) u128 128),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3823,(R Z7553 u110 110),(R u65 Z202 65)⟩,⟨(R u87 Z1177 87),Z5087,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2082,Z5792,Z2082,Z2082⟩,⟨Z2878,(R (R Z6883 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R u42 Z456 42),Z4186,(R (R Z7751 u30 30) u47 47),(R u42 Z456 42)⟩,⟨(R Z1364 u31 31),Z5192,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R u42 Z2258 42),Z5859,(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨(R u57 Z3011 57),(R (R (R Z7033 u64 64) u110 110) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z4498,(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨(R u65 Z1703 65),(R Z5443 u103 103),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6278 u110 110),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3373,(R Z7199 u47 47),Z3373,Z3373⟩⟩,⟨⟨(R u4 Z982 4),Z4652,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1914 117),(R Z5677 u124 124),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R Z2717 u124 124),(R Z6614 u110 110),(R Z2717 u124 124),(R Z2717 u124 124)⟩,⟨Z3633,(R (R Z7387 u64 64) u128 128),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3707,(R Z7441 u47 47),(R u65 Z31 65)⟩,⟨(R u117 (R u87 Z1053 87) 117),Z4689,(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨Z1966,Z5697,Z1966,Z1966⟩,⟨(R u117 Z2744 117),(R (R (R Z6697 u64 64) u110 110) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z277,Z3863,(R (R (R Z7629 u64 64) u110 110) u128 128),Z277⟩,⟨Z1235,Z5136,Z1235,Z1235⟩,⟨(R u42 Z2149 42),(R Z5815 u124 124),(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨(R u57 Z2916 57),Z6924,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z546,(R Z4304 u124 124),(R (R Z7788 u31 31) u47 47),Z546⟩,⟨Z1393,Z5361,Z1393,Z1393⟩,⟨(R Z2344 u110 110),Z6010,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7084,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u1 Z819 1),(R Z4538 u103 103),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1771,Z5476,Z1771,Z1771⟩,⟨Z2606,Z6374,Z2606,Z2606⟩,⟨Z3467,(R Z7263 u31 31),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3739,(R Z7471 u47 47),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1113,(R Z4712 u124 124),Z1113,Z1113⟩,⟨Z2030,(R Z5725 u103 103),Z2030,Z2030⟩,⟨(R u53 Z2761 53),(R Z6745 u47 47),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z352 4),Z3885,(R Z7692 u30 30),(R u4 Z352 4)⟩,⟨(R Z1310 u30 30),Z5164,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R Z2215 u47 47),Z5831,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u121 Z2938 121),(R Z6949 u30 30),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4346,(R (R Z7822 u64 64) u128 128),(R u68 Z586 68)⟩,⟨(R Z1444 u124 124),Z5389,(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨Z2430,Z6110,Z2430,Z2430⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),Z7145,(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z901,Z4606,Z901,Z901⟩,⟨(R u4 Z1825 4),Z5494,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2660,(R (R Z6490 u64 64) u128 128),Z2660,Z2660⟩,⟨Z3547,(R (R Z7287 u47 47) u110 110),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3783,(R (R Z7511 u64 64) u128 128),(R u68 Z169 68)⟩,⟨(R u87 Z1158 87),Z4732,(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨Z2067,(R Z5742 u103 103),Z2067,Z2067⟩,⟨(R u53 Z2809 53),(R (R (R Z6847 u30 30) u64 64) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u1 Z398 1),Z4167,(R Z7724 u47 47),(R u1 Z398 1)⟩,⟨Z1334,(R Z5180 u124 124),Z1334,Z1334⟩,⟨Z2239,(R Z5847 u124 124),Z2239,Z2239⟩,⟨(R u57 Z2955 57),(R Z7012 u110 110),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u78 Z680 78),Z4477,(R (R (R Z7845 u64 64) u110 110) u128 128),(R u78 Z680 78)⟩,⟨(R u32 Z1623 32),(R Z5405 u124 124),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R (R Z2478 u47 47) u64 64),Z6210,(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,⟨Z3325,Z7180,Z3325,Z3325⟩⟩,⟨⟨(R u87 Z948 87),(R Z4637 u124 124),(R u87 Z948 87),(R u87 Z948 87)⟩,⟨(R u68 Z1863 68),(R Z5655 u103 103),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2683,(R (R (R Z6565 u30 30) u64 64) u128 128),Z2683,Z2683⟩,⟨Z3594,(R Z7350 u47 47),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z212 65),Z3829,(R (R (R Z7563 u64 64) u110 110) u128 128),(R u65 Z212 65)⟩,⟨(R u87 Z1181 87),Z5094,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u57 (R u42 Z2093 42) 57),Z5796,(R u57 (R u42 Z2093 42) 57),(R u57 (R u42 Z2093 42) 57)⟩,⟨(R Z2884 u64 64),(R Z6891 u30 30),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R Z490 u106 106),Z4256,(R (R Z7760 u30 30) u47 47),(R Z490 u106 106)⟩,⟨Z1372,Z5319,Z1372,Z1372⟩,⟨(R (R Z2289 u106 106) u124 124),(R Z5863 u124 124),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R u57 Z3015 57),Z7037,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u15 Z716 15),(R Z4503 u124 124),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u42 Z1720 42),Z5448,(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6294,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3382,(R (R Z7226 u64 64) u128 128),Z3382,Z3382⟩⟩,⟨⟨(R u4 Z989 4),Z4665,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1925,Z5681,Z1925,Z1925⟩,⟨(R u53 Z2724 53),(R Z6642 u47 47),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3645,(R (R (R Z7394 u64 64) u110 110) u128 128),Z3645,Z3645⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40257 ok40257)
