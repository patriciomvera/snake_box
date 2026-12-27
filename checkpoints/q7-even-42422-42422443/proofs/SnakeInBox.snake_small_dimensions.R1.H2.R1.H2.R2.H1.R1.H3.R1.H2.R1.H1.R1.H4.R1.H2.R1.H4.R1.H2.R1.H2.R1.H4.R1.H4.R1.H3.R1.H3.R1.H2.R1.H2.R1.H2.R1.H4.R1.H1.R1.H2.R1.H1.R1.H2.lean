import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s29612 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 100064618266629) (lf 90119) (lf 90119)) (node (lf 11879653541) (lf 9371981916323250487348) (lf 11879653541) (lf 11879653541)) (node (lf 14564270277) (lf 7674566187574735667212) (lf 14564270277) (lf 14564270277)) (node (lf 8523735087) (lf 7674728336952530599984) (lf 8523735087) (lf 8523735087))) (node (node (lf 11476787339) (lf 1080963975187660854) (lf 11476787339) (lf 11476787339)) (node (lf 8781505959783715618958) (lf 126450682937420) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 729157) (lf 7969840194643703595022) (lf 729157) (lf 729157)) (lf 7986667575)) (node (node (lf 12147925139) (lf 1008923973201428566) (lf 12147925139) (lf 12147925139)) (node (lf 105015777091763) (lf 8855473106447699329120) (lf 105015777091763) (lf 105015777091763)) (node (lf 140202699612375) (lf 84672461881366) (lf 140202699612375) (lf 140202699612375)) (lf 3227925)) (node (node (lf 2214813719) (lf 837765193303277614) (lf 2214813719) (lf 2214813719)) (node (lf 140200551833775) (lf 1022435873809694758) (lf 140200551833775) (lf 140200551833775)) (node (lf 13282160193960348811304) (lf 91270202834976) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3424599))) (node (node (node (lf 1597587) (lf 1026916381612605486) (lf 1597587) (lf 1597587)) (node (lf 12550791339) (lf 1144014369366573110) (lf 12550791339) (lf 12550791339)) (node (lf 5167996997) (lf 14899314700) (lf 5167996997) (lf 5167996997)) (node (lf 132507057856721) (lf 114361557975096) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 5301723147) (lf 1026922978548154426) (lf 5301723147) (lf 5301723147)) (node (lf 3691421747) (lf 1144034160575987788) (lf 3691421747) (lf 3691421747)) (node (lf 119311441748119) (lf 118756785979406) (lf 119311441748119) (lf 119311441748119)) (lf 2089211)) (node (node (lf 1677910037) (lf 1135026961791287386) (lf 1677910037) (lf 1677910037)) (node (lf 3825655861) (lf 16845471756) (lf 3825655861) (lf 3825655861)) (node (lf 123709622460577) (lf 7674638250666331865110) (lf 123709622460577) (lf 123709622460577)) (lf 3309863)) (node (node (lf 1335331) (lf 8265105211006091182126) (lf 1335331) (lf 1335331)) (node (lf 1597507) (lf 1044959920737026108) (lf 1597507) (lf 1597507)) (node (lf 909421) (lf 7674728328156437577760) (lf 909421) (lf 909421)) (lf 3391845))) (node (node (node (lf 581639) (lf 98964972617780) (lf 581639) (lf 581639)) (node (lf 15906152589) (lf 9372080996614564446262) (lf 15906152589) (lf 15906152589)) (node (lf 53331750412361) (lf 7969669057857863204878) (lf 53331750412361) (lf 53331750412361)) (node (lf 811059) (lf 122058945577028) (lf 811059) (lf 811059))) (node (node (lf 5435957261) (lf 119855693643852) (lf 5435957261) (lf 5435957261)) (node (lf 31339638579237) (lf 1080983764853276750) (lf 31339638579237) (lf 31339638579237)) (node (lf 5973401625) (lf 90169885884436) (lf 5973401625) (lf 5973401625)) (lf 140203773386943)) (node (node (lf 14563877013) (lf 1035953267681312868) (lf 14563877013) (lf 14563877013)) (node (lf 11585104750433446281258) (lf 15234924564) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 57731139018789) (lf 999906879482658838) (lf 57731139018789) (lf 57731139018789)) (lf 3277113)) (node (node (lf 15369412773) (lf 8043600170231632674868) (lf 15369412773) (lf 15369412773)) (node (lf 125357547602052) (lf 15235317828) (lf 125357547602052) (lf 125357547602052)) (node (lf 1941675) (lf 96768029491236) (lf 1941675) (lf 1941675)) (lf 3285391))) (node (node (node (lf 1384593) (lf 1144013270325116980) (lf 1384593) (lf 1384593)) (node (lf 105015240155307) (lf 8265105217603160948794) (lf 105015240155307) (lf 105015240155307)) (node (lf 1080987069898621072) (lf 7674566188674247294990) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 1024117) (lf 14899773508) (lf 1024117) (lf 1024117))) (node (node (lf 1543675923) (lf 139646903238732) (lf 1543675923) (lf 1543675923)) (node (lf 101716973625493) (lf 9371954913417183887446) (lf 101716973625493) (lf 101716973625493)) (node (lf 1126021967331803290) (lf 8560136008302017871892) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3211529)) (node (node (lf 981886983751221386) (lf 1135039056553410672) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 68723570860085) (lf 1022431475360464928) (lf 68723570860085) (lf 68723570860085)) (node (lf 57731273252903) (lf 7231844337501482516506) (lf 57731273252903) (lf 57731273252903)) (lf 3162439)) (node (node (lf 8486322024707295297670) (lf 1080962874132234292) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1646665) (lf 5682236762817187397644) (lf 1646665) (lf 1646665)) (node (lf 7315693645) (lf 891817190964641830) (lf 7315693645) (lf 7315693645)) (lf 3187075)))) (node (node (node (node (lf 1138821) (lf 819750798753185838) (lf 1138821) (lf 1138821)) (node (lf 15637815465) (lf 837769591484006454) (lf 15637815465) (lf 15637815465)) (node (lf 15638143177) (lf 855774098549407756) (lf 15638143177) (lf 15638143177)) (node (lf 16175194287) (lf 114361021104176) (lf 16175194287) (lf 16175194287))) (node (node (lf 7453250302387237781643) (lf 1135007170716205110) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7583703081) (lf 981902372551442508) (lf 7583703081) (lf 7583703081)) (node (lf 565269) (lf 936853185627815950) (lf 565269) (lf 565269)) (lf 15638143161)) (node (node (lf 3691192343) (lf 1080981567373705302) (lf 3691192343) (lf 3691192343)) (node (lf 105015777091735) (lf 9372081019704308629600) (lf 105015777091735) (lf 105015777091735)) (node (lf 139653010940122) (lf 855771900197208086) (lf 139653010940122) (lf 139653010940122)) (lf 3211543)) (node (node (lf 157232310468630) (lf 963865983540887598) (lf 157232310468630) (lf 157232310468630)) (node (lf 139650796044462) (lf 1022418282294476848) (lf 139650796044462) (lf 139650796044462)) (node (lf 132506789404873) (lf 855785095008026656) (lf 132506789404873) (lf 132506789404873)) (lf 3277145))) (node (node (node (lf 106501) (lf 1080959577141149742) (lf 106501) (lf 106501)) (node (lf 11879669925) (lf 8265105215404137693238) (lf 11879669925) (lf 11879669925)) (node (lf 7315529805) (lf 5903624714399380570126) (lf 7315529805) (lf 7315529805)) (node (lf 1085498367919587536) (lf 122058542907452) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 783705509597364358) (lf 1080966174076698682) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 3691405331) (lf 1135030259721961548) (lf 3691405331) (lf 3691405331)) (node (lf 122609976631495) (lf 5903633724897170210836) (lf 122609976631495) (lf 122609976631495)) (lf 8389500989)) (node (node (lf 2214797333) (lf 1026943869269082208) (lf 2214797333) (lf 2214797333)) (node (lf 11511025036863824265240) (lf 936826794463068174) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 123709957996704) (lf 999900282412793878) (lf 123709957996704) (lf 123709957996704)) (lf 3457327)) (node (node (lf 11476983971) (lf 9298140893534214635566) (lf 11476983971) (lf 11476983971)) (node (lf 14161584323) (lf 12617474108) (lf 14161584323) (lf 14161584323)) (node (lf 892971) (lf 108862389141536) (lf 892971) (lf 892971)) (lf 3408231))) (node (node (node (lf 1630343) (lf 981883683739484212) (lf 1630343) (lf 1630343)) (node (lf 1062946280492531852) (lf 1008908577555447866) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 62128917192781) (lf 6789095451536813932558) (lf 62128917192781) (lf 62128917192781)) (node (lf 2007267) (lf 13960200272) (lf 2007267) (lf 2007267))) (node (node (lf 9731956877) (lf 125351037075461) (lf 9731956877) (lf 9731956877)) (node (lf 33538661720085) (lf 1080987063388209230) (lf 33538661720085) (lf 33538661720085)) (node (lf 14564384969) (lf 6936768486617095995412) (lf 14564384969) (lf 14564384969)) (lf 1148555359906676926)) (node (node (lf 7969822190145161576596) (lf 1135032459349426276) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 105016045559987) (lf 1022420479572934678) (lf 105016045559987) (lf 105016045559987)) (node (lf 107598678058756990325784612) (lf 108861718052886) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3473723)) (node (node (lf 88858040197222780681601030) (lf 837768491972378676) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 47834057990211) (lf 16845946950) (lf 47834057990211) (lf 47834057990211)) (node (lf 1958059) (lf 103365099356196) (lf 1958059) (lf 1958059)) (lf 3457393))) (node (node (node (lf 1646761) (lf 100064484229174) (lf 1646761) (lf 1646761)) (node (lf 131403519221927) (lf 8855446063959214129210) (lf 131403519221927) (lf 131403519221927)) (node (lf 745555) (lf 855774098683625486) (lf 745555) (lf 745555)) (node (lf 958517) (lf 14899789894) (lf 958517) (lf 958517))) (node (node (lf 10403094675) (lf 123154362794062) (lf 10403094675) (lf 10403094675)) (node (lf 6936804533563976614036) (lf 9298239994716249522262) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6510305357) (lf 107762072190996) (lf 6510305357) (lf 6510305357)) (lf 3326217)) (node (node (lf 10403094669) (lf 1144052852743716988) (lf 10403094669) (lf 10403094669)) (node (lf 12685107381) (lf 1022408385884373028) (lf 12685107381) (lf 12685107381)) (node (lf 131407277777063) (lf 87971265249306) (lf 131407277777063) (lf 131407277777063)) (lf 3359055)) (node (node (lf 3825541159) (lf 1080962874132250676) (lf 3825541159) (lf 3825541159)) (node (lf 7047028807) (lf 7674485122781442850828) (lf 7047028807) (lf 7047028807)) (node (lf 1974509) (lf 108862791794726) (lf 1974509) (lf 1974509)) (lf 3416479)))) (node (node (node (node (lf 1138823) (lf 95666437734446) (lf 1138823) (lf 1138823)) (node (lf 3959808043) (lf 9297996782744185028662) (lf 3959808043) (lf 3959808043)) (node (lf 6107537483) (lf 7674638245168773726220) (lf 6107537483) (lf 6107537483)) (node (lf 1974385) (lf 855787295641927736) (lf 1974385) (lf 1974385))) (node (node (lf 1207006482449645572) (lf 102263507484730) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 11879702673) (lf 1080981565829988428) (lf 11879702673) (lf 11879702673)) (node (lf 48934106587207) (lf 999906878945787918) (lf 48934106587207) (lf 48934106587207)) (lf 134155989614776)) (node (node (lf 100615582834835) (lf 1144031962157006934) (lf 100615582834835) (lf 100615582834835)) (node (lf 100617327796375) (lf 9372026978707803340900) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510288977) (lf 999887088273063958) (lf 6510288977) (lf 6510288977)) (lf 3473695)) (node (node (lf 1318945) (lf 1080959575597350958) (lf 1318945) (lf 1318945)) (node (lf 4094107681) (lf 16845766704) (lf 4094107681) (lf 4094107681)) (node (lf 16175145189) (lf 101165807632416) (lf 16175145189) (lf 16175145189)) (lf 3473755))) (node (node (node (lf 1155205) (lf 1144009971790233646) (lf 1155205) (lf 1155205)) (node (lf 12684976269) (lf 9298140897932261146678) (lf 12684976269) (lf 12684976269)) (node (lf 44535523106831) (lf 81373390077966) (lf 44535523106831) (lf 44535523106831)) (node (lf 1085498367650955440) (lf 108864268189756) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 95667109314694) (lf 1135009369739460666) (lf 95667109314694) (lf 95667109314694)) (node (lf 12148170899) (lf 1135033558256894028) (lf 12148170899) (lf 12148170899)) (node (lf 999917878962176198) (lf 82473304375316) (lf 999917878962176198) (lf 999917878962176198)) (lf 139105000063164)) (node (node (lf 5972959257) (lf 1135030259721961477) (lf 5972959257) (lf 5972959257)) (node (lf 12416639145) (lf 16845488142) (lf 12416639145) (lf 12416639145)) (node (lf 843875) (lf 103364159832086) (lf 843875) (lf 843875)) (lf 3244337)) (node (node (lf 1351717) (lf 9298167915131978907694) (lf 1351717) (lf 1351717)) (node (lf 8338874188302428700867) (lf 15235530942) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 811083) (lf 118757993938976) (lf 811083) (lf 811083)) (lf 3539303))) (node (node (node (lf 1253511) (lf 1026919677798285319) (lf 1253511) (lf 1253511)) (node (lf 1433647) (lf 1135009369000869946) (lf 1433647) (lf 1433647)) (node (lf 101553901350691461298454544) (lf 7305604285601620901902) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2056403) (lf 15570813032) (lf 2056403) (lf 2056403))) (node (node (lf 10805715085) (lf 131948912148485) (lf 10805715085) (lf 10805715085)) (node (lf 103916265447603) (lf 1135033558256894030) (lf 103916265447603) (lf 103916265447603)) (node (lf 1008925627905540248) (lf 855785094202720276) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3260675)) (node (node (lf 6107389979) (lf 1080990363466727526) (lf 6107389979) (lf 6107389979)) (node (lf 9224227824150620029098) (lf 16845553686) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 134705543946405) (lf 118757322850326) (lf 134705543946405) (lf 134705543946405)) (lf 3244349)) (node (node (lf 127005338443943) (lf 8412553066105004310580) (lf 127005338443943) (lf 127005338443943)) (node (lf 98531217821732469624815622) (lf 16846028880) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 2056363) (lf 6789194543922755797030) (lf 2056363) (lf 2056363)) (lf 3359091))) (node (node (node (lf 1812045835) (lf 981884783251111990) (lf 1812045835) (lf 1812045835)) (node (lf 105015105904807) (lf 9371972912422530613306) (lf 105015105904807) (lf 105015105904807)) (node (lf 14698602707) (lf 91268994875406) (lf 14698602707) (lf 14698602707)) (node (lf 16980549861) (lf 127557308317776) (lf 16980549861) (lf 16980549861))) (node (node (lf 12013723795) (lf 131950321729614) (lf 12013723795) (lf 12013723795)) (node (lf 9002857884217955877012) (lf 9371954915616207143002) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8389353549) (lf 127553281785876) (lf 8389353549) (lf 8389353549)) (lf 3260685)) (node (node (lf 12684894357) (lf 810743595539005486) (lf 12684894357) (lf 12684894357)) (node (lf 16980091067) (lf 1044959919126413348) (lf 16980091067) (lf 16980091067)) (node (lf 8781695141208057757862) (lf 103364428267546) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3490127)) (node (node (lf 7046766629) (lf 8855419039062914973748) (lf 7046766629) (lf 7046766629)) (node (lf 5973352521) (lf 7231790286609372577804) (lf 5973352521) (lf 5973352521)) (node (lf 7584211047) (lf 855785096081768496) (lf 7584211047) (lf 7584211047)) (lf 3359103)))) (node (node (node (node (lf 1204363) (lf 981880385338818606) (lf 1204363) (lf 1204363)) (node (lf 1400995) (lf 1008906378532192310) (lf 1400995) (lf 1400995)) (node (lf 14698504387) (lf 999906878811570188) (lf 14698504387) (lf 14698504387)) (node (lf 13577312605488510795824) (lf 936853188446388280) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1187981) (lf 981886982274367546) (lf 1187981) (lf 1187981)) (node (lf 16174686377) (lf 1026940568519524428) (lf 16174686377) (lf 16174686377)) (node (lf 12618104419557713788950) (lf 108861181181966) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 1040507)) (node (node (lf 963853893275631750) (lf 1026940570868416602) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 828762948696850582) (lf 9372081028500401651824) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1585320401054597152) (lf 91269531746326) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3227941)) (node (node (lf 6509830169) (lf 1008901980485697582) (lf 6509830169) (lf 6509830169)) (node (lf 175925887434800) (lf 15235219512) (lf 175925887434800) (lf 175925887434800)) (node (lf 15638241449) (lf 936853186835775520) (lf 15638241449) (lf 15638241449)) (lf 3375457))) (node (node (node (lf 1105927) (lf 837768495797583924) (lf 1105927) (lf 1105927)) (node (lf 12685025421) (lf 8855464076158700388406) (lf 12685025421) (lf 12685025421)) (node (lf 1712209) (lf 855766402102116366) (lf 1712209) (lf 1712209)) (node (lf 958515) (lf 118759872987196) (lf 958515) (lf 958515))) (node (node (lf 3288473615) (lf 117653516156933) (lf 3288473615) (lf 3288473615)) (node (lf 12550824099) (lf 1144052852273938508) (lf 12550824099) (lf 12550824099)) (node (lf 999917328870719638) (lf 87970862596116) (lf 999917328870719638) (lf 999917328870719638)) (lf 1720444884832141422)) (node (node (lf 12416393367) (lf 1144037459580928096) (lf 12416393367) (lf 12416393367)) (node (lf 833265998702641304) (lf 124807321649172) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1892579) (lf 972881983183716374) (lf 1892579) (lf 1892579)) (lf 3424565)) (node (node (lf 15369281699) (lf 9298194936729743179822) (lf 15369281699) (lf 15369281699)) (node (lf 97926681079912863791333380) (lf 1859774) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1958125) (lf 7674593222366639472676) (lf 1958125) (lf 1958125)) (lf 3359083))) (node (node (node (lf 1253509) (lf 1080962875676033076) (lf 1253509) (lf 1253509)) (node (lf 11142328842871013457934) (lf 1026922976333381690) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 131956429430984) (lf 6789122473134578204686) (lf 131956429430984) (lf 131956429430984)) (node (lf 1728691) (lf 108864805060676) (lf 1728691) (lf 1728691))) (node (node (lf 14027071633) (lf 138547391594572) (lf 14027071633) (lf 14027071633)) (node (lf 103915996995733) (lf 8855419057754612645974) (lf 103915996995733) (lf 103915996995733)) (node (lf 122610245066907) (lf 855787293226008596) (lf 122610245066907) (lf 122610245066907)) (lf 3514795)) (node (node (lf 14698111115) (lf 1144040758115811430) (lf 14698111115) (lf 14698111115)) (node (lf 9224227823600260169882) (lf 1022413883174158368) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9003056068993060733092) (lf 6493974574551758274586) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3473729)) (node (node (lf 6715398561535624495238) (lf 98961281613876) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1035937878814244998) (lf 1859806) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7584194661) (lf 8560118003799113007142) (lf 7584194661) (lf 7584194661)) (lf 3506547))) (node (node (node (lf 10403029131) (lf 1026920779524898870) (lf 10403029131) (lf 10403029131)) (node (lf 7010555477762724118670) (lf 117653516173388) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14698569875) (lf 999895883829346318) (lf 14698569875) (lf 14698569875)) (lf 8523800663)) (node (node (lf 7748434236364146507923) (lf 138547525812302) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 30239992635415) (lf 9298239996915272777818) (lf 30239992635415) (lf 30239992635415)) (node (lf 1024077) (lf 855768601662275606) (lf 1024077) (lf 1024077)) (lf 3211535)) (node (node (lf 103364831690900) (lf 9297969756748374245422) (lf 103364831690900) (lf 103364831690900)) (node (lf 2072765) (lf 1130506871703568422) (lf 2072765) (lf 2072765)) (node (lf 62129454243941) (lf 114359544709146) (lf 62129454243941) (lf 62129454243941)) (lf 3260753)) (node (node (lf 11342766245) (lf 9298167918430513791028) (lf 11342766245) (lf 11342766245)) (node (lf 14027399367) (lf 8559964867118130970636) (lf 14027399367) (lf 14027399367)) (node (lf 8523735143) (lf 7674692308155511570480) (lf 8523735143) (lf 8523735143)) (lf 3473791))))) (node (node (node (node (node (lf 548875) (lf 9060319237) (lf 548875) (lf 548875)) (node (lf 12416524453) (lf 9298239976024551850036) (lf 12416524453) (lf 12416524453)) (node (lf 15638012101) (lf 999887087601975308) (lf 15638012101) (lf 15638012101)) (node (lf 7449731119) (lf 107763951239216) (lf 7449731119) (lf 7449731119))) (node (node (lf 13624270987) (lf 1135007169977434117) (lf 13624270987) (lf 13624270987)) (node (lf 8781505959233624260750) (lf 131948912164940) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 958553) (lf 103363622961166) (lf 958553) (lf 958553)) (lf 16443580633)) (node (node (lf 12147957909) (lf 1026938371710943318) (lf 12147957909) (lf 12147957909)) (node (lf 101717107957927) (lf 9298194964217533874272) (lf 101717107957927) (lf 101717107957927)) (node (lf 1144037465621479638) (lf 6493974572352735019030) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3277077)) (node (node (lf 2214813711) (lf 9297996778346138517550) (lf 2214813711) (lf 2214813711)) (node (lf 105015844192430) (lf 1044959919260631078) (lf 105015844192430) (lf 105015844192430)) (node (lf 132506789404901) (lf 7674638256163890004000) (lf 132506789404901) (lf 132506789404901)) (lf 3473751))) (node (node (node (lf 1597603) (lf 1035923580733145134) (lf 1597603) (lf 1597603)) (node (lf 11745452171) (lf 1008906378532208694) (lf 11745452171) (lf 11745452171)) (node (lf 5436448837) (lf 127552744914956) (lf 5436448837) (lf 5436448837)) (node (lf 132507057856689) (lf 118759604551736) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 5301985295) (lf 1026922978682372154) (lf 5301985295) (lf 5301985295)) (node (lf 3959857203) (lf 1026943867054456908) (lf 3959857203) (lf 3959857203)) (node (lf 122610110881991) (lf 14899331086) (lf 122610110881991) (lf 122610110881991)) (lf 2056411)) (node (node (lf 2214797335) (lf 1135026961187028999) (lf 2214797335) (lf 2214797335)) (node (lf 3825655849) (lf 1022399588314824718) (lf 3825655849) (lf 3825655849)) (node (lf 123709958062288) (lf 999895884366217238) (lf 123709958062288) (lf 123709958062288)) (lf 3359023)) (node (node (lf 2617548835) (lf 8855401021365870575662) (lf 2617548835) (lf 2617548835)) (node (lf 4765294659) (lf 1130531062436134972) (lf 4765294659) (lf 4765294659)) (node (lf 893027) (lf 999906880153747488) (lf 893027) (lf 893027)) (lf 3424613))) (node (node (node (lf 1171591) (lf 98965106835508) (lf 1171591) (lf 1171591)) (node (lf 15906349197) (lf 102259816497210) (lf 15906349197) (lf 15906349197)) (node (lf 62128917192783) (lf 999881590177972238) (lf 62128917192783) (lf 62128917192783)) (node (lf 679987) (lf 13154893892) (lf 679987) (lf 679987))) (node (node (lf 3288604689) (lf 119852807847943) (lf 3288604689) (lf 3288604689)) (node (lf 33538930286629) (lf 1135026961187029070) (lf 33538930286629) (lf 33538930286629)) (node (lf 12691792317210438467608) (lf 6936723450620822208532) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 140204511707358)) (node (node (lf 12416458905) (lf 1080989263820882020) (lf 12416458905) (lf 12416458905)) (node (lf 11585104750433446281242) (lf 16845537300) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 107598678076773038304280644) (lf 107762206408726) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3359035)) (node (node (lf 8412526037914533249156) (lf 8264961099116549947444) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 125357748953220) (lf 16845930564) (lf 125357748953220) (lf 125357748953220)) (node (lf 1958115) (lf 855785095276462116) (lf 1958115) (lf 1958115)) (lf 3375473))) (node (node (node (lf 1646737) (lf 1144013270459334708) (lf 1646737) (lf 1646737)) (node (lf 97318524510351) (lf 9298122885732774887482) (lf 97318524510351) (lf 97318524510351)) (node (lf 1080987069898621072) (lf 7969714093854136991758) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 8389566517) (lf 127556503011396) (lf 8389566517) (lf 8389566517))) (node (node (lf 1812111379) (lf 139647037456460) (lf 1812111379) (lf 1812111379)) (node (lf 134702591025317) (lf 9298185951520720978006) (lf 134702591025317) (lf 134702591025317)) (node (lf 1126020317460381850) (lf 103364025614356) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3227913)) (node (node (lf 10805797013) (lf 1144046255673950320) (lf 10805797013) (lf 10805797013)) (node (lf 8389107765) (lf 1044959918857977888) (lf 8389107765) (lf 8389107765)) (node (lf 108203214782563847118798918) (lf 7674566195271317061658) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3342663)) (node (node (lf 1384489) (lf 1135006070465986612) (lf 1384489) (lf 1384489)) (node (lf 4899528773) (lf 5903597691702104670220) (lf 4899528773) (lf 4899528773)) (node (lf 8389501005) (lf 936853187238428710) (lf 8389501005) (lf 8389501005)) (lf 3219847)))) (node (node (node (node (lf 1204357) (lf 837765197128482862) (lf 1204357) (lf 1204357)) (node (lf 15637881001) (lf 8043618185729653817398) (lf 15637881001) (lf 15637881001)) (node (lf 8560262142083443769540) (lf 7674584201973245181964) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 17114718439) (lf 118759067680816) (lf 17114718439) (lf 17114718439))) (node (node (lf 1155085) (lf 1144014369836744758) (lf 1155085) (lf 1155085)) (node (lf 7583703057) (lf 1008923970718318668) (lf 7583703057) (lf 7583703057)) (node (lf 958485) (lf 972881982646845454) (lf 958485) (lf 958485)) (lf 16376463576)) (node (node (lf 5838675991) (lf 1135024762163740677) (lf 5838675991) (lf 5838675991)) (node (lf 101717107859607) (lf 9298194966416557129828) (lf 101717107859607) (lf 101717107859607)) (node (lf 139653010940118) (lf 7231844335302459260950) (lf 139653010940118) (lf 139653010940118)) (lf 3227927)) (node (node (lf 157232310468622) (lf 981880382318805038) (lf 157232310468622) (lf 157232310468622)) (node (lf 139650796011694) (lf 1022420481317765168) (lf 139650796011694) (lf 139650796011694)) (node (lf 132506789404841) (lf 7674674284960909033504) (lf 132506789404841) (lf 132506789404841)) (lf 3359067))) (node (node (node (lf 172037) (lf 1135002771930857477) (lf 172037) (lf 172037)) (node (lf 12685025451) (lf 8412679167994082541622) (lf 12685025451) (lf 12685025451)) (node (lf 5436448781) (lf 6493920524759159963662) (lf 5436448781) (lf 5436448781)) (node (lf 1085498367919587504) (lf 12752224316) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 79174434898054) (lf 1080966174210916410) (lf 79174434898054) (lf 79174434898054)) (node (lf 12282405043) (lf 1144037459110920268) (lf 12282405043) (lf 12282405043)) (node (lf 122609976631447) (lf 6789077440436839301140) (lf 122609976631447) (lf 122609976631447)) (lf 14020088513050675347516)) (node (node (lf 3825410069) (lf 1026943869403299936) (lf 3825410069) (lf 3825410069)) (node (lf 101717107974313) (lf 1022431474152505358) (lf 101717107974313) (lf 101717107974313)) (node (lf 1013431976446263456) (lf 8560117995003019984918) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3506479)) (node (node (lf 12013854883) (lf 8412724199592309817390) (lf 12013854883) (lf 12013854883)) (node (lf 13624729795) (lf 16845865020) (lf 13624729795) (lf 13624729795)) (node (lf 909411) (lf 7969930276531855818784) (lf 909411) (lf 909411)) (lf 3424615))) (node (node (node (lf 79791760605869320014184452) (lf 1008905281503756340) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1062952877965000844) (lf 1026922976333365306) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 62127843418129) (lf 6936669404126758780942) (lf 62127843418129) (lf 62127843418129)) (node (lf 2007251) (lf 122060287754328) (lf 2007251) (lf 2007251))) (node (node (lf 10805715087) (lf 125353251864652) (lf 10805715087) (lf 10805715087)) (node (lf 93091568025198314593337380) (lf 1135030259721961550) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14564384921) (lf 855780696156143636) (lf 14564384921) (lf 14564384921)) (lf 3162371)) (node (node (lf 1269787) (lf 1135032459483644004) (lf 1269787) (lf 1269787)) (node (lf 105016045559979) (lf 124807321665558) (lf 105016045559979) (lf 105016045559979)) (node (lf 107598678076771388835266596) (lf 7969930271034297679894) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3506491)) (node (node (lf 88859811084653856798556166) (lf 7896044232040197341236) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 56630687948871) (lf 124809469624400) (lf 56630687948871) (lf 56630687948871)) (node (lf 1859787) (lf 1044939578161299492) (lf 1859787) (lf 1859787)) (lf 3482023))) (node (node (node (lf 7379454317793767374980) (lf 100064618446902) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 105015240155279) (lf 9298167921729048674362) (lf 105015240155279) (lf 105015240155279)) (node (lf 680003) (lf 90169483231246) (lf 680003) (lf 680003)) (node (lf 2072821) (lf 127556637229126) (lf 2072821) (lf 2072821))) (node (node (lf 12013707411) (lf 125353251864654) (lf 12013707411) (lf 12013707411)) (node (lf 9002857885867424759972) (lf 9372081014206750490710) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8389402715) (lf 114359142055956) (lf 8389402715) (lf 8389402715)) (lf 3178765)) (node (node (lf 12684845205) (lf 1144052852273938439) (lf 12684845205) (lf 12684845205)) (node (lf 139100906021045) (lf 1022418281489170468) (lf 139100906021045) (lf 139100906021045)) (node (lf 128108608413863) (lf 91269800181786) (lf 128108608413863) (lf 128108608413863)) (lf 3408207)) (node (node (lf 7046766631) (lf 1135006070466002996) (lf 7046766631) (lf 7046766631)) (node (lf 5436416069) (lf 999877191997177868) (lf 5436416069) (lf 5436416069)) (node (lf 16980484325) (lf 114360350015526) (lf 16980484325) (lf 16980484325)) (lf 3441021)))) (node (node (node (node (lf 1204359) (lf 95666571952174) (lf 1204359) (lf 1204359)) (node (lf 3959775267) (lf 100060793241654) (lf 3959775267) (lf 3959775267)) (node (lf 6107553867) (lf 96766418878476) (lf 6107553867) (lf 6107553867)) (node (lf 62129454063665) (lf 7674692312553558081592) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1207006482650996740) (lf 102263641702458) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 16174686383) (lf 1135024762163740748) (lf 16174686383) (lf 16174686383)) (node (lf 48934106488855) (lf 107761669537806) (lf 48934106488855) (lf 48934106488855)) (lf 15571026104)) (node (node (lf 118207768879251) (lf 1008926172224684122) (lf 118207768879251) (lf 118207768879251)) (node (lf 105015642742935) (lf 9372081021903331885156) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510288929) (lf 87970996813846) (lf 6510288929) (lf 6510288929)) (lf 3490079)) (node (node (lf 270361) (lf 1135002771931103278) (lf 270361) (lf 270361)) (node (lf 4094042145) (lf 1022420481854636088) (lf 4094042145) (lf 4094042145)) (node (lf 132506789388489) (lf 7674692299359418548256) (lf 132506789388489) (lf 132506789388489)) (lf 3490139))) (node (node (node (lf 1220741) (lf 1144009971924451374) (lf 1220741) (lf 1220741)) (node (lf 12685025445) (lf 8412724203990356328502) (lf 12685025445) (lf 12685025445)) (node (lf 12322920481182758551622) (lf 6493929531958414721038) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 1085497268139327664) (lf 7969930291925018607676) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1187857) (lf 1144016568860000314) (lf 1187857) (lf 1187857)) (node (lf 12550856883) (lf 1144040757645852748) (lf 12550856883) (lf 12550856883)) (node (lf 999917878962176150) (lf 5903651739295679725588) (lf 999917878962176150) (lf 999917878962176150)) (lf 1139548161054703804)) (node (node (lf 5973155865) (lf 1135030260326170720) (lf 5973155865) (lf 5973155865)) (node (lf 12416639129) (lf 1022407285298987028) (lf 12416639129) (lf 12416639129)) (node (lf 811075) (lf 882809990636142614) (lf 811075) (lf 811075)) (lf 3309873)) (node (node (lf 55528894308389) (lf 9298185929530488422446) (lf 55528894308389) (lf 55528894308389)) (node (lf 1613893) (lf 16846143678) (lf 1613893) (lf 1613893)) (node (lf 811051) (lf 14899478560) (lf 811051) (lf 811051)) (lf 3178857))) (node (node (node (lf 1384583) (lf 1035926879268028468) (lf 1384583) (lf 1384583)) (node (lf 26941189316623) (lf 1144016568389828666) (lf 26941189316623) (lf 26941189316623)) (node (lf 101553901350691461164236816) (lf 7969687072256372719630) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 2056371) (lf 7674737355146901635140) (lf 2056371) (lf 2056371))) (node (node (lf 11879456909) (lf 131950321729612) (lf 11879456909) (lf 11879456909)) (node (lf 101716973740197) (lf 1144040757645852750) (lf 101716973740197) (lf 101716973740197)) (node (lf 1794139) (lf 7969822183543728963604) (lf 1794139) (lf 1794139)) (lf 3293443)) (node (node (lf 12550627475) (lf 1135033558256893957) (lf 12550627475) (lf 12550627475)) (node (lf 9224227824150620029082) (lf 1022431474957811738) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9003074085041039229124) (lf 1044957169407819798) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3350935)) (node (node (lf 100617059360931) (lf 8855274923874838855732) (lf 100617059360931) (lf 100617059360931)) (node (lf 127008023060679) (lf 124809469689944) (lf 127008023060679) (lf 127008023060679)) (node (lf 1663147) (lf 8560081975002093977638) (lf 1663147) (lf 1663147)) (lf 3391859))) (node (node (node (lf 1812062219) (lf 981884783385329718) (lf 1812062219) (lf 1812062219)) (node (lf 105015105904783) (lf 9298194943326812946490) (lf 105015105904783) (lf 105015105904783)) (node (lf 14430134467) (lf 7231916388498450808846) (lf 14430134467) (lf 14430134467)) (node (lf 16980549813) (lf 14899937368) (lf 16980549813) (lf 16980549813))) (node (node (lf 14161207443) (lf 131950455947342) (lf 14161207443) (lf 14161207443)) (node (lf 9002857885867424645268) (lf 9298185953719744233562) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 794701) (lf 6493947550754970746902) (lf 794701) (lf 794701)) (lf 3293453)) (node (node (lf 12684894349) (lf 810743595673223214) (lf 12684894349) (lf 12684894349)) (node (lf 1548469) (lf 15235055652) (lf 1548469) (lf 1548469)) (node (lf 1044962122311188646) (lf 12751945754) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3539279)) (node (node (lf 3825606697) (lf 9298140896832749518900) (lf 3825606697) (lf 3825606697)) (node (lf 7047094345) (lf 7674512144379207122956) (lf 7047094345) (lf 7047094345)) (node (lf 8523751535) (lf 7674674293757002055728) (lf 8523751535) (lf 8523751535)) (lf 3383707)))) (node (node (node (node (lf 1335435) (lf 1008901982968873006) (lf 1335435) (lf 1335435)) (node (lf 1532075) (lf 1026920777310109750) (lf 1532075) (lf 1532075)) (node (lf 14698504331) (lf 107761535320076) (lf 14698504331) (lf 14698504331)) (node (lf 132507192074449) (lf 1044939579503476792) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1171471) (lf 981886982408585274) (lf 1171471) (lf 1171471)) (node (lf 16174686353) (lf 1035947767908483148) (lf 16174686353) (lf 16174686353)) (node (lf 12618104419007622332438) (lf 7969930266636251168782) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 1007707)) (node (node (lf 7896026202252887867526) (lf 1035947770123173978) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 855785096552431766) (lf 1022405085738827788) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 123710025179345) (lf 6789194535126662774806) (lf 123710025179345) (lf 123710025179345)) (lf 3260709)) (node (node (lf 15100813465) (lf 1035923578652573742) (lf 15100813465) (lf 15100813465)) (node (lf 175925887434784) (lf 16845832248) (lf 175925887434784) (lf 175925887434784)) (node (lf 16175145161) (lf 972881983854805024) (lf 16175145161) (lf 16175145161)) (lf 3490145))) (node (node (node (lf 122887) (lf 98961147199493) (lf 122887) (lf 122887)) (node (lf 15906349233) (lf 9298185933928534933558) (lf 15906349233) (lf 15906349233)) (node (lf 53331750412365) (lf 7231799294908138962958) (lf 53331750412365) (lf 53331750412365)) (node (lf 974947) (lf 1044957171957956668) (lf 974947) (lf 974947))) (node (node (lf 5435957263) (lf 117653516156935) (lf 5435957263) (lf 5435957263)) (node (lf 12550824083) (lf 1008923970718318670) (lf 12550824083) (lf 12550824083)) (node (lf 1777753) (lf 6936714443421567451156) (lf 1777753) (lf 1777753)) (lf 210015244730486)) (node (node (lf 14563877015) (lf 1144037459110920199) (lf 14563877015) (lf 14563877015)) (node (lf 1531963) (lf 1022425976996937748) (lf 1531963) (lf 1531963)) (node (lf 1859779) (lf 122058542596118) (lf 1859779) (lf 1859779)) (lf 3408183)) (node (node (lf 125906229436579) (lf 9298239972726016966702) (lf 125906229436579) (lf 125906229436579)) (node (lf 125907571876035) (lf 2056382) (lf 125907571876035) (lf 125907571876035)) (node (lf 1941731) (lf 6789194542823244169252) (lf 1941731) (lf 1941731)) (lf 3391851))) (node (node (node (lf 1384581) (lf 1135006070465789957) (lf 1384581) (lf 1384581)) (node (lf 11142328842871013425166) (lf 1080966172667134010) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 123159329702032) (lf 6936696425724523053070) (lf 123159329702032) (lf 123159329702032)) (node (lf 1126034062429536434) (lf 999913479639531588) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 14027202705) (lf 138546787221511) (lf 14027202705) (lf 14027202705)) (node (lf 99517816152213) (lf 9298140915524447191126) (lf 99517816152213) (lf 99517816152213)) (node (lf 122610245001371) (lf 7305757411287486660628) (lf 122610245001371) (lf 122610245001371)) (lf 3547567)) (node (node (lf 14698373275) (lf 1144040758250029158) (lf 14698373275) (lf 14698373275)) (node (lf 1548349) (lf 1022418281220735008) (lf 1548349) (lf 1548349)) (node (lf 9003074083391570215076) (lf 6789122479731647971354) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3522881)) (node (node (lf 8486285992611741450374) (lf 963869282075770932) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8486466154191170060422) (lf 2056414) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8389533805) (lf 101166210285606) (lf 8389533805) (lf 8389533805)) (lf 3539315))) (node (node (node (lf 11476770955) (lf 1035927978779656246) (lf 11476770955) (lf 11476770955)) (node (lf 8781505959783715651750) (lf 119852807864396) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 981902380672499858) (lf 96766553096206) (lf 981902380672499858) (lf 981902380672499858)) (lf 8523800631)) (node (node (lf 3556974613) (lf 139647037456462) (lf 3556974613) (lf 3556974613)) (node (lf 11437512781245968695334) (lf 9372081016405773746266) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 123710025195735) (lf 7231817313704694988822) (lf 123710025195735) (lf 123710025195735)) (lf 3244303)) (node (node (lf 103364831690892) (lf 9371756733043346669614) (lf 103364831690892) (lf 103364831690892)) (node (lf 105015911309487) (lf 124807321796646) (lf 105015911309487) (lf 105015911309487)) (node (lf 57731273498697) (lf 14899429402) (lf 57731273498697) (lf 57731273498697)) (lf 3342673)) (node (node (lf 11879653543) (lf 9371954894725486215220) (lf 11879653543) (lf 11879653543)) (node (lf 14564270279) (lf 82472767504396) (lf 14564270279) (lf 14564270279)) (node (lf 7449927759) (lf 103365904662576) (lf 7449927759) (lf 7449927759)) (lf 3506559))))) (node (node (node (node (node (lf 548899) (lf 138547525812229) (lf 548899) (lf 548899)) (node (lf 15637749925) (lf 9372080995515052818484) (lf 15637749925) (lf 15637749925)) (node (lf 14564335817) (lf 87970325725196) (lf 14564335817) (lf 14564335817)) (node (lf 16175194343) (lf 999907980739133488) (lf 16175194343) (lf 16175194343))) (node (node (lf 11476885643) (lf 1135007170581987382) (lf 11476885643) (lf 11476885643)) (node (lf 1450033) (lf 138546787237964) (lf 1450033) (lf 1450033)) (node (lf 729109) (lf 882809990099271694) (lf 729109) (lf 729109)) (lf 16443580601)) (node (node (lf 810731505810817156) (lf 1026938371845161046) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 101717107957911) (lf 9371981940512506298464) (lf 101717107957911) (lf 101717107957911)) (node (lf 123160269373654) (lf 6789122477532624715798) (lf 123160269373654) (lf 123160269373654)) (lf 3293461)) (node (node (lf 2214780943) (lf 9371783754641110941742) (lf 2214780943) (lf 2214780943)) (node (lf 1144019321196298414) (lf 15235072038) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 15638257893) (lf 999895885037305888) (lf 15638257893) (lf 15638257893)) (lf 3490135))) (node (node (node (lf 7158066364012550996100) (lf 1035923580867362862) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12550758563) (lf 1026920777310126134) (lf 12550758563) (lf 12550758563)) (node (lf 59928820162629) (lf 5534689832924518449166) (lf 59928820162629) (lf 59928820162629)) (node (lf 132507057660081) (lf 14899675192) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 81605370723237347941498886) (lf 1035930177802911802) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 3959873587) (lf 1035951066443415628) (lf 3959873587) (lf 3959873587)) (node (lf 122610110881943) (lf 127552879132686) (lf 122610110881943) (lf 122610110881943)) (lf 2056379)) (node (node (lf 3825410071) (lf 1135026961925505114) (lf 3825410071) (lf 3825410071)) (node (lf 3825639465) (lf 1022405085873045518) (lf 3825639465) (lf 3825639465)) (node (lf 1013431976446263456) (lf 96767089967126) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3408175)) (node (node (lf 11208532131) (lf 9298122879135705120814) (lf 11208532131) (lf 11208532131)) (node (lf 13356277955) (lf 12617277500) (lf 13356277955) (lf 13356277955)) (node (lf 1007725) (lf 107762877497376) (lf 1007725) (lf 1007725)) (lf 3457381))) (node (node (node (lf 1237127) (lf 963869285229969460) (lf 1237127) (lf 1237127)) (node (lf 846773498378748044) (lf 963872580610654266) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 53331750412305) (lf 82472901722126) (lf 53331750412305) (lf 53331750412305)) (node (lf 111830139851395718072385586) (lf 122059079794758) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5436088337) (lf 119855827861580) (lf 5436088337) (lf 5436088337)) (node (lf 33538930286613) (lf 1026943867054456910) (lf 33538930286613) (lf 33538930286613)) (node (lf 123709622509769) (lf 855775198597922836) (lf 123709622509769) (lf 123709622509769)) (lf 140204511707326)) (node (node (lf 14563942553) (lf 1080989263955099748) (lf 14563942553) (lf 14563942553)) (node (lf 11585104750433446215706) (lf 1022405086409916438) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 107598678076773038304280612) (lf 999907978994302998) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3391803)) (node (node (lf 1368103) (lf 9297978767246163886132) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 124809469542470) (lf 1630279) (lf 1630279)) (node (lf 2056431) (lf 855787294299750436) (lf 2056431) (lf 2056431)) (lf 3408241))) (node (node (node (lf 1384601) (lf 837769595174993974) (lf 1384601) (lf 1384601)) (node (lf 105015240155303) (lf 8855419042361449857082) (lf 105015240155303) (lf 105015240155303)) (node (lf 1728595) (lf 999887087736193038) (lf 1728595) (lf 1728595)) (node (lf 958565) (lf 114362497499206) (lf 958565) (lf 958565))) (node (node (lf 1812127763) (lf 117656804573262) (lf 1812127763) (lf 1812127763)) (node (lf 134702591025301) (lf 9371972927815693402198) (lf 134702591025301) (lf 134702591025301)) (node (lf 9224371956382669815962) (lf 1044939577087557652) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3260681)) (node (node (lf 10805797005) (lf 1144046255808168048) (lf 10805797005) (lf 10805797005)) (node (lf 1423205656064114740) (lf 15235022880) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 108203214782563847118798886) (lf 7969714100451206758426) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3440973)) (node (node (lf 2751782949) (lf 1144013269854945332) (lf 2751782949) (lf 2751782949)) (node (lf 5436416071) (lf 6493893502061884063756) (lf 5436416071) (lf 5436416071)) (node (lf 16175177957) (lf 12752044070) (lf 16175177957) (lf 16175177957)) (lf 3375485)))) (node (node (node (node (lf 1335429) (lf 95666437718062) (lf 1335429) (lf 1335429)) (node (lf 1400875) (lf 8264979114614571089974) (lf 1400875) (lf 1400875)) (node (lf 1663051) (lf 90169349013516) (lf 1663051) (lf 1663051)) (node (lf 16040911023) (lf 14899609648) (lf 16040911023) (lf 16040911023))) (node (node (lf 1206973497100812292) (lf 1144014369970962486) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 11216124826914795094032) (lf 1026938369496236108) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 12544308436063285182484) (lf 122058542530574) (lf 12544308436063285182484) (lf 12544308436063285182484)) (lf 16376463544)) (node (node (lf 5838921751) (lf 1135024762768031830) (lf 5838921751) (lf 5838921751)) (node (lf 105015642841255) (lf 9371981942711529554020) (lf 105015642841255) (lf 105015642841255)) (node (lf 139652943790294) (lf 7674566193072293806102) (lf 139652943790294) (lf 139652943790294)) (lf 3277079)) (node (node (lf 157232310435854) (lf 1008901980485681198) (lf 157232310435854) (lf 157232310435854)) (node (lf 1144019321196298414) (lf 122057602654256) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 15638257865) (lf 7969822190140798730272) (lf 15638257865) (lf 15638257865)) (lf 3391835))) (node (node (node (lf 303109) (lf 1135002772535476270) (lf 303109) (lf 303109)) (node (lf 11879669901) (lf 9298122883533751631926) (lf 11879669901) (lf 11879669901)) (node (lf 5167947789) (lf 6936642382528994508814) (lf 5167947789) (lf 5167947789)) (node (lf 8892402629997261095088) (lf 107764756545596) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 783705509597364358) (lf 1135009369000722437) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 12550840499) (lf 1135032458745249868) (lf 12550840499) (lf 12550840499)) (node (lf 118211661586583) (lf 6936651393026784149524) (lf 118211661586583) (lf 118211661586583)) (lf 139105000128748)) (node (node (lf 5972893717) (lf 1035951068658057312) (lf 5972893717) (lf 5972893717)) (node (lf 101717107974297) (lf 124809469083662) (lf 101717107974297) (lf 101717107974297)) (node (lf 123709555343520) (lf 101165136543766) (lf 123709555343520) (lf 123709555343520)) (lf 3522863)) (node (node (lf 12013887651) (lf 8486511175887282241582) (lf 12013887651) (lf 12013887651)) (node (lf 14161600707) (lf 114361960783952) (lf 14161600707) (lf 14161600707)) (node (lf 909387) (lf 999913477223612448) (lf 909387) (lf 909387)) (lf 3457383))) (node (node (node (lf 1106053) (lf 1008905281637974068) (lf 1106053) (lf 1106053)) (node (lf 1062952877562298508) (lf 1035930175722324026) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 101553310987325458780586000) (lf 855768601125404686) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2007219) (lf 14497071192) (lf 2007219) (lf 2007219))) (node (node (lf 11879456911) (lf 126450682920965) (lf 11879456911) (lf 11879456911)) (node (lf 93091568025198314593337364) (lf 1135032458745249870) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 15101272265) (lf 96766955749396) (lf 15101272265) (lf 15101272265)) (lf 3195139)) (node (node (lf 3959644179) (lf 1144039658604183652) (lf 3959644179) (lf 3959644179)) (node (lf 105016045559963) (lf 124809469149206) (lf 105016045559963) (lf 105016045559963)) (node (lf 134705812644005) (lf 999913476552523798) (lf 134705812644005) (lf 134705812644005)) (lf 3522875)) (node (node (lf 88859811120682653817520134) (lf 8043618184630142189620) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 98530627489893313900199942) (lf 1044959922079203408) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1859755) (lf 12752027684) (lf 1859755) (lf 1859755)) (lf 3506545))) (node (node (node (lf 1138699) (lf 100064618463286) (lf 1138699) (lf 1138699)) (node (lf 131404458762415) (lf 9371954898024021098554) (lf 131404458762415) (lf 131404458762415)) (node (lf 6107619411) (lf 855775198195269646) (lf 6107619411) (lf 6107619411)) (node (lf 2007269) (lf 118761215164496) (lf 2007269) (lf 2007269))) (node (node (lf 14161191059) (lf 125353386082382) (lf 14161191059) (lf 14161191059)) (node (lf 9002857885867424759956) (lf 8855446081551400173658) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 745549) (lf 118757188632596) (lf 745549) (lf 745549)) (lf 3195149)) (node (node (lf 12684845197) (lf 1144052852877934716) (lf 12684845197) (lf 12684845197)) (node (lf 1548475) (lf 1022420480512458788) (lf 1548475) (lf 1548475)) (node (lf 1071984270166999238) (lf 999895884634652698) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 3440975)) (node (node (lf 3288670245) (lf 8043744285419708792884) (lf 3288670245) (lf 3288670245)) (node (lf 5973286981) (lf 78074720927756) (lf 5973286981) (lf 5973286981)) (node (lf 1941733) (lf 14899527718) (lf 1941733) (lf 1941733)) (lf 3473789)))) (node (node (node (node (lf 1335431) (lf 963865986829303854) (lf 1335431) (lf 1335431)) (node (lf 3959775243) (lf 963870381587398710) (lf 3959775243) (lf 3959775243)) (node (lf 6107521091) (lf 103363488743436) (lf 6107521091) (lf 6107521091)) (node (lf 13577312605488510992464) (lf 8560136028093227171896) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 9731940491) (lf 102263641718842) (lf 9731940491) (lf 9731940491)) (node (lf 132503030849705) (lf 1144031961552699468) (lf 132503030849705) (lf 132503030849705)) (node (lf 65426780905495) (lf 7674737325460087685134) (lf 65426780905495) (lf 65426780905495)) (lf 2056315)) (node (node (lf 118209782161559) (lf 1008926172358901850) (lf 118209782161559) (lf 118209782161559)) (node (lf 855785096552530086) (lf 9298240003512342544486) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 6510223393) (lf 855775198732140566) (lf 6510223393) (lf 6510223393)) (lf 3522847)) (node (node (lf 270353) (lf 1144009971320061998) (lf 270353) (lf 270353)) (node (lf 3825606689) (lf 124807321944120) (lf 3825606689) (lf 3825606689)) (node (lf 132506789388457) (lf 103364830920736) (lf 132506789388457) (lf 132506789388457)) (lf 3539291))) (node (node (node (lf 1351813) (lf 837768490630152197) (lf 1351813) (lf 1351813)) (node (lf 11879620749) (lf 9298167919530025418806) (lf 11879620749) (lf 11879620749)) (node (lf 12322920481182758551566) (lf 6789077437138304417806) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 974965) (lf 114361826410556) (lf 974965) (lf 974965))) (node (node (lf 1140973581) (lf 1144016568994218042) (lf 1140973581) (lf 1140973581)) (node (lf 12282388643) (lf 1135039055815114828) (lf 12282388643) (lf 12282388643)) (node (lf 972895731106496662) (lf 6789122476433113088020) (lf 972895731106496662) (lf 972895731106496662)) (lf 2089087)) (node (node (lf 10268893333) (lf 1135030259721961479) (lf 10268893333) (lf 10268893333)) (node (lf 12416622761) (lf 1022418280415428628) (lf 12416622761) (lf 12416622761)) (node (lf 811043) (lf 891817189890899990) (lf 811043) (lf 811043)) (lf 3375413)) (node (node (lf 10773132748219717271556) (lf 9371972905825460846638) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 5167980613) (lf 127558584090728) (lf 5167980613) (lf 5167980613)) (node (lf 614443) (lf 127554087092256) (lf 614443) (lf 614443)) (lf 3228009))) (node (node (node (lf 1646727) (lf 1035926879402246196) (lf 1646727) (lf 1646727)) (node (lf 11142049619144025096206) (lf 981886979388588090) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 132506252353737) (lf 84671925010446) (lf 132506252353737) (lf 132506252353737)) (node (lf 1859795) (lf 999907982081310788) (lf 1859795) (lf 1859795))) (node (node (lf 14026940557) (lf 131950455947340) (lf 14026940557) (lf 14026940557)) (node (lf 101716973740181) (lf 1135039055815114830) (lf 101716973740181) (lf 101716973740181)) (node (lf 12765696388194831515674) (lf 8560117993903508357140) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3416479)) (node (node (lf 14698111123) (lf 1135033558861054054) (lf 14698111123) (lf 14698111123)) (node (lf 9224227824150619963546) (lf 15234973722) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9003074085041039229092) (lf 14899396630) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3375425)) (node (node (lf 127005338427555) (lf 9297996781644673400884) (lf 127005338427555) (lf 127005338427555)) (node (lf 127008023044291) (lf 15235481688) (lf 127008023044291) (lf 127008023044291)) (node (lf 9224444023323630321834) (lf 96768163708966) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3424627))) (node (node (node (lf 2885804043) (lf 1008906381015384118) (lf 2885804043) (lf 2885804043)) (node (lf 105015105872015) (lf 9298239979323086733370) (lf 105015105872015) (lf 105015105872015)) (node (lf 14430134419) (lf 7305703364793423233038) (lf 14430134419) (lf 14430134419)) (node (lf 16443547829) (lf 15571075176) (lf 16443547829) (lf 16443547829))) (node (node (lf 12013756563) (lf 138546787237893) (lf 12013756563) (lf 12013756563)) (node (lf 1499191) (lf 8855473103149164445786) (lf 1499191) (lf 1499191)) (node (lf 1024097) (lf 6789095455934860443670) (lf 1024097) (lf 1024097)) (lf 3326221)) (node (node (lf 12684796045) (lf 8043591159733843034158) (lf 12684796045) (lf 12684796045)) (node (lf 16980091061) (lf 16845668388) (lf 16980091061) (lf 16980091061)) (node (lf 1071983720075411622) (lf 108861986488346) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3211601)) (node (node (lf 7046832169) (lf 9371927873127721943092) (lf 7046832169) (lf 7046832169)) (node (lf 7047159881) (lf 7674521151578461880332) (lf 7047159881) (lf 7047159881)) (node (lf 7584211023) (lf 8560118009296671146032) (lf 7584211023) (lf 7584211023)) (lf 3408255)))) (node (node (node (node (lf 1597579) (lf 1008901983103090734) (lf 1597579) (lf 1597579)) (node (lf 1400971) (lf 1080963973643862070) (lf 1400971) (lf 1400971)) (node (lf 119860392116362) (lf 999913475881435148) (lf 119860392116362) (lf 119860392116362)) (node (lf 132507192074417) (lf 12752191544) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 3154255887) (lf 1008908580038639674) (lf 3154255887) (lf 3154255887)) (node (lf 1080961229026295952) (lf 1080983764853276748) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 122610110882003) (lf 999913476015652878) (lf 122610110882003) (lf 122610110882003)) (lf 1007675)) (node (node (lf 963870386017198214) (lf 1080983766396960858) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 855784546461073558) (lf 1022431474018287628) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 123710025179297) (lf 855780696290361366) (lf 123710025179297) (lf 123710025179297)) (lf 3309861)) (node (node (lf 15100813457) (lf 1080959575597367342) (lf 15100813457) (lf 15100813457)) (node (lf 175925887369248) (lf 124807321976892) (lf 175925887369248) (lf 175925887369248)) (node (lf 16175145129) (lf 122058542678048) (lf 16175145129) (lf 16175145129)) (lf 3514795))) (node (node (node (lf 188423) (lf 98964972601396) (lf 188423) (lf 188423)) (node (lf 15906250893) (lf 9371972910223507357750) (lf 15906250893) (lf 15906250893)) (node (lf 62127843434573) (lf 7305586271203111387150) (lf 62127843434573) (lf 62127843434573)) (node (lf 974931) (lf 14899707964) (lf 974931) (lf 974931))) (node (node (lf 2214731789) (lf 117656804573260) (lf 2214731789) (lf 2214731789)) (node (lf 6863008549520194945170) (lf 1080981565829988430) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 6510288983) (lf 855774099086278676) (lf 6510288983) (lf 6510288983)) (lf 210015244730478)) (node (node (lf 10805780629) (lf 1144037459715145824) (lf 10805780629) (lf 10805780629)) (node (lf 33539064422427) (lf 1022435872601735188) (lf 33539064422427) (lf 33539064422427)) (node (lf 1859747) (lf 12751912982) (lf 1859747) (lf 1859747)) (lf 3424567)) (node (node (lf 12148088997) (lf 9372080992216517935150) (lf 12148088997) (lf 12148088997)) (node (lf 109964384813188) (lf 1022431477776384068) (lf 109964384813188) (lf 109964384813188)) (node (lf 2056429) (lf 6936768495413189017636) (lf 2056429) (lf 2056429)) (lf 3457387))) (node (node (node (lf 1646725) (lf 1135006071070359604) (lf 1646725) (lf 1646725)) (node (lf 11142328842320922066958) (lf 1135009369000886330) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 131955422724240) (lf 855771899660337166) (lf 131955422724240) (lf 131955422724240)) (node (lf 2007157) (lf 114362363281476) (lf 2007157) (lf 2007157))) (node (node (lf 7674638256168252850316) (lf 138547525812300) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 103916265447589) (lf 8855446079352376918102) (lf 103916265447589) (lf 103916265447589)) (node (lf 1126021967331868874) (lf 7674692292762348781588) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3383707)) (node (node (lf 120409073868947) (lf 1135039055815114757) (lf 120409073868947) (lf 120409073868947)) (node (lf 4094124085) (lf 1022420480244023328) (lf 4094124085) (lf 4094124085)) (node (lf 1892455) (lf 6936696432321592819738) (lf 1892455) (lf 1892455)) (lf 3547567)) (node (node (lf 8486322021408760414342) (lf 981883680853688372) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1035945575462789254) (lf 15571116136) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 7584194637) (lf 103365233573926) (lf 7584194637) (lf 7584194637)) (lf 3252619))) (node (node (node (lf 13624254603) (lf 1035927978913873974) (lf 13624254603) (lf 13624254603)) (node (lf 8781442908838841073806) (lf 123151745400908) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 680005) (lf 999900281875922958) (lf 680005) (lf 680005)) (lf 7986798679)) (node (node (lf 10182836929063844724740) (lf 981902375437156438) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 11437512781245968695318) (lf 9298185957018279116896) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 140202833862875) (lf 7674539171474529533974) (lf 140202833862875) (lf 140202833862875)) (lf 3178773)) (node (node (lf 103364428988556) (lf 8043600166933097791534) (lf 103364428988556) (lf 103364428988556)) (node (lf 140200551866551) (lf 138001461329958) (lf 140200551866551) (lf 140200551866551)) (node (lf 62129454227529) (lf 127553684439066) (lf 62129454227529) (lf 62129454227529)) (lf 3424597)) (node (node (lf 12416524455) (lf 9298185932829023305780) (lf 12416524455) (lf 12416524455)) (node (lf 15638012103) (lf 6493974566855176880140) (lf 15638012103) (lf 15638012103)) (node (lf 7449927727) (lf 936853187909517360) (lf 7449927727) (lf 7449927727)) (lf 3539327))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 810743599364210734) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12416589993) (lf 837769591349788726) (lf 12416589993) (lf 12416589993)) (node (lf 15638077641) (lf 6936714439023520940044) (lf 15638077641) (lf 15638077641)) (node (lf 17114734831) (lf 108863462883376) (lf 17114734831) (lf 17114734831))) (node (node (lf 13624369291) (lf 1135007169977434119) (lf 13624369291) (lf 13624369291)) (node (lf 7583703087) (lf 139646433083468) (lf 7583703087) (lf 7583703087)) (node (lf 5973254165) (lf 891817189354029070) (lf 5973254165) (lf 5973254165)) (lf 16443449529)) (node (node (lf 1237015) (lf 1035945571099918422) (lf 1237015) (lf 1237015)) (node (lf 105015777091751) (lf 9298240000213807661152) (lf 105015777091751) (lf 105015777091751)) (node (lf 1144037465621479638) (lf 6936696430122569564182) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3162391)) (node (node (lf 1812127759) (lf 95662746730542) (lf 1812127759) (lf 1812127759)) (node (lf 139650796044470) (lf 16845684774) (lf 139650796044470) (lf 139650796044470)) (node (lf 16175145191) (lf 96767761055776) (lf 16175145191) (lf 16175145191)) (lf 3227993))) (node (node (node (lf 1089541) (lf 1080959577006932014) (lf 1089541) (lf 1089541)) (node (lf 12550758539) (lf 1135007169977630774) (lf 12550758539) (lf 12550758539)) (node (lf 44535388872717) (lf 5682263785514463297550) (lf 44535388872717) (lf 44535388872717)) (node (lf 132506789224625) (lf 127555697705016) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 96216999387275) (lf 1035930177937129530) (lf 96216999387275) (lf 96216999387275)) (node (lf 3691405347) (lf 1080987063388209228) (lf 3691405347) (lf 3691405347)) (node (lf 119311441649815) (lf 5682272796012252938260) (lf 119311441649815) (lf 119311441649815)) (lf 2072701)) (node (node (lf 5972893719) (lf 1144034161180262490) (lf 5972893719) (lf 5972893719)) (node (lf 3825639449) (lf 104463134908430) (lf 3825639449) (lf 3825639449)) (node (lf 123709958062240) (lf 7674674279463350894614) (lf 123709958062240) (lf 123709958062240)) (lf 3440943)) (node (node (lf 12013838499) (lf 8855419035764380090414) (lf 12013838499) (lf 12013838499)) (node (lf 13624713411) (lf 15235252284) (lf 13624713411) (lf 13624713411)) (node (lf 893003) (lf 999907979665391648) (lf 893003) (lf 893003)) (lf 3359079))) (node (node (node (lf 1368199) (lf 963869285364187188) (lf 1368199) (lf 1368199)) (node (lf 1062952877965000868) (lf 981886979388571706) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 62127843434513) (lf 6493947546356924235790) (lf 62127843434513) (lf 62127843434513)) (node (lf 2056437) (lf 13289111622) (lf 2056437) (lf 2056437))) (node (node (lf 5436219409) (lf 123154362794060) (lf 5436219409) (lf 5436219409)) (node (lf 31339638464533) (lf 1035951066443415630) (lf 31339638464533) (lf 31339638464533)) (node (lf 15101272279) (lf 6789194534027151147028) (lf 15101272279) (lf 15101272279)) (lf 140204511576254)) (node (node (lf 14564139161) (lf 1135032458745249797) (lf 14564139161) (lf 14564139161)) (node (lf 11585104749883086422042) (lf 1022408384944848918) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 107598382910851810972958756) (lf 8560181045397803286550) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (lf 3440955)) (node (node (lf 56628540203047) (lf 837768491838160948) (lf 56628540203047) (lf 56628540203047)) (node (lf 47834058006599) (lf 15235334214) (lf 47834058006599) (lf 47834058006599)) (node (lf 1958091) (lf 7969840206738331500580) (lf 1958091) (lf 1958091)) (lf 3441009))) (node (node (node (lf 1646745) (lf 100060658843653) (lf 1646745) (lf 1646745)) (node (lf 97318524477583) (lf 9298140900131284402234) (lf 97318524477583) (lf 97318524477583)) (node (lf 712787) (lf 87970459942926) (lf 712787) (lf 712787)) (node (lf 7852564533) (lf 118760544075846) (lf 7852564533) (lf 7852564533))) (node (node (lf 10134659219) (lf 119855827861582) (lf 10134659219) (lf 10134659219)) (node (lf 103915996881045) (lf 9298194958719975735382) (lf 103915996881045) (lf 103915996881045)) (node (lf 794715) (lf 12751896596) (lf 794715) (lf 794715)) (lf 3293449)) (node (node (lf 12684894363) (lf 1144052852273938437) (lf 12684894363) (lf 12684894363)) (node (lf 12685107381) (lf 16845635616) (lf 12685107381) (lf 12685107381)) (node (lf 108203214782563297027211302) (lf 999887088541499418) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3457357)) (node (node (lf 3288670247) (lf 1008905279020580916) (lf 3288670247) (lf 3288670247)) (node (lf 5973286983) (lf 855762003921321996) (lf 5973286983) (lf 5973286983)) (node (lf 16980517101) (lf 107763280150566) (lf 16980517101) (lf 16980517101)) (lf 3391869)))) (node (node (node (node (lf 1597573) (lf 95666571935790) (lf 1597573) (lf 1597573)) (node (lf 3154468899) (lf 8412553067204515938358) (lf 3154468899) (lf 3154468899)) (node (lf 5302231115) (lf 7231916387398939181068) (lf 5302231115) (lf 5302231115)) (node (lf 17114718383) (lf 127555160834096) (lf 17114718383) (lf 17114718383))) (node (node (lf 9887797105876965343236) (lf 102259682131973) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11879702697) (lf 1035945568885194828) (lf 11879702697) (lf 11879702697)) (node (lf 1761367) (lf 12751847438) (lf 1761367) (lf 1761367)) (lf 16376332472)) (node (node (lf 84023517546404981246148614) (lf 1135024762902249558) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 105015642841239) (lf 9298240002412830916708) (lf 105015642841239) (lf 105015642841239)) (node (lf 1843297) (lf 7969714098252183502870) (lf 1843297) (lf 1843297)) (lf 3408159)) (node (node (lf 157231907782670) (lf 1035923578652557358) (lf 157231907782670) (lf 157231907782670)) (node (lf 4094107697) (lf 15235153968) (lf 4094107697) (lf 4094107697)) (node (lf 15638257833) (lf 999900283083882528) (lf 15638257833) (lf 15638257833)) (lf 3440987))) (node (node (node (lf 565253) (lf 1135002772669693998) (lf 565253) (lf 565253)) (node (lf 11476967565) (lf 8412697182392592056374) (lf 11476967565) (lf 11476967565)) (node (lf 100344827885064449117683724) (lf 7674512145478718750734) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1085498367919390896) (lf 7969885255928744820796) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 95667176464518) (lf 1135009369605242938) (lf 95667176464518) (lf 95667176464518)) (node (lf 12148170915) (lf 1080990361923141708) (lf 12148170915) (lf 12148170915)) (node (lf 122609976533143) (lf 999881590580625428) (lf 122609976533143) (lf 122609976533143)) (lf 1139548161054703804)) (node (node (lf 3825475609) (lf 1080987064931844192) (lf 3825475609) (lf 3825475609)) (node (lf 12416639157) (lf 15234875406) (lf 12416639157) (lf 12416639157)) (node (lf 827491) (lf 7969840199041750106134) (lf 827491) (lf 827491)) (lf 3211569)) (node (node (lf 8338730055520019054755) (lf 8855446057362144362542) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14161633475) (lf 124809066823768) (lf 14161633475) (lf 14161633475)) (node (lf 909355) (lf 114359947362336) (lf 909355) (lf 909355)) (lf 3506535))) (node (node (node (lf 1187975) (lf 1026919680013271092) (lf 1187975) (lf 1187975)) (node (lf 1062952877964951692) (lf 1080966172667117626) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 101553901283135817486237712) (lf 7231817309306648477710) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2056419) (lf 1818814) (lf 2056419) (lf 2056419))) (node (node (lf 14026940559) (lf 126452897726540) (lf 14026940559) (lf 14026940559)) (node (lf 93091568025196665124454420) (lf 1144039658134208590) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 15101272217) (lf 6936804515414115024916) (lf 15101272217) (lf 15101272217)) (lf 3227907)) (node (node (lf 3959644171) (lf 1144039658738401380) (lf 3959644171) (lf 3959644171)) (node (lf 105015911276699) (lf 15234940950) (lf 105015911276699) (lf 105015911276699)) (node (lf 128108474179749) (lf 114359276273686) (lf 128108474179749) (lf 128108474179749)) (lf 3178813)) (node (node (lf 100617059377319) (lf 8264979113515059462196) (lf 100617059377319) (lf 100617059377319)) (node (lf 98531217785703672605851654) (lf 15235416144) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2056395) (lf 107763145932836) (lf 2056395) (lf 2056395)) (lf 3539313))) (node (node (node (lf 1006739467) (lf 963870384875814966) (lf 1006739467) (lf 1006739467)) (node (lf 131403519221903) (lf 9298185936127558189114) (lf 131403519221903) (lf 131403519221903)) (node (lf 6107586579) (lf 7305658328797149446158) (lf 6107586579) (lf 6107586579)) (node (lf 2007221) (lf 14899871824) (lf 2007221) (lf 2007221))) (node (node (lf 10403111059) (lf 126452897726542) (lf 10403111059) (lf 10403111059)) (node (lf 9002839869819446395028) (lf 9298167939321234718810) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1024091) (lf 14899380244) (lf 1024091) (lf 1024091)) (lf 3244301)) (node (node (lf 10805747853) (lf 6862999539014284247086) (lf 10805747853) (lf 10805747853)) (node (lf 16980091067) (lf 1022424878559035428) (lf 16980091067) (lf 16980091067)) (node (lf 1071984270166999206) (lf 96767358402586) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3457359)) (node (node (lf 3825541157) (lf 9298122882434240004148) (lf 3825541157) (lf 3825541157)) (node (lf 7047028805) (lf 6936642381429482881036) (lf 7047028805) (lf 7047028805)) (node (lf 2072813) (lf 6936804530807277813808) (lf 2072813) (lf 2072813)) (lf 3539325)))) (node (node (node (node (lf 1597575) (lf 981880385204600878) (lf 1597575) (lf 1597575)) (node (lf 1433771) (lf 981884780365316150) (lf 1433771) (lf 1433771)) (node (lf 6107521035) (lf 12751831052) (lf 6107521035) (lf 6107521035)) (node (lf 13577312605488510992432) (lf 103366441533496) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1155211) (lf 963872583899070522) (lf 1155211) (lf 1155211)) (node (lf 132503030849681) (lf 1008926169741606988) (lf 132503030849681) (lf 132503030849681)) (node (lf 12618104419557713788998) (lf 999907978457432078) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 1024123)) (node (node (lf 819738705199775878) (lf 1026940570734198874) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 855785096552530070) (lf 9372081023002843512934) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 53332287299617) (lf 7305658333195195957270) (lf 53332287299617) (lf 53332287299617)) (lf 3195173)) (node (node (lf 794657) (lf 963865983540903982) (lf 794657) (lf 794657)) (node (lf 1441184869865881632) (lf 1044959920468590648) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 15638241481) (lf 882809991307231264) (lf 15638241481) (lf 15638241481)) (lf 3318163))) (node (node (node (lf 1613957) (lf 837768495663366196) (lf 1613957) (lf 1613957)) (node (lf 15906250917) (lf 9371954895824997842998) (lf 15906250917) (lf 15906250917)) (node (lf 12322920480632667160590) (lf 6936651389728249266190) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 958547) (lf 8560262131081817030716) (lf 958547) (lf 958547))) (node (node (lf 2214731791) (lf 9060335692) (lf 2214731791) (lf 2214731791)) (node (lf 12282388627) (lf 1144046255204073548) (lf 12282388627) (lf 12282388627)) (node (lf 999917878962077846) (lf 7969714097152671875092) (lf 999917878962077846) (lf 999917878962077846)) (lf 1720444884832141422)) (node (node (lf 10805780631) (lf 1135030260460388448) (lf 10805780631) (lf 10805780631)) (node (lf 12416622745) (lf 1022420479438716948) (lf 12416622745) (lf 12416622745)) (node (lf 1876195) (lf 936853186164686870) (lf 1876195) (lf 1876195)) (lf 3391797)) (node (node (lf 12148056227) (lf 8855473078959908634670) (lf 12148056227) (lf 12148056227)) (node (lf 6778626117) (lf 1556579) (lf 6778626117) (lf 6778626117)) (node (lf 109412288176133264657432618) (lf 855775199671664676) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3309929))) (node (node (node (lf 1187973) (lf 1080962875541815348) (lf 1187973) (lf 1187973)) (node (lf 11142328842871013457958) (lf 1008908577555464250) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 132506252353681) (lf 6493974567954688507918) (lf 132506252353681) (lf 132506252353681)) (node (lf 1859763) (lf 8560181070686570725444) (lf 1859763) (lf 1859763))) (node (node (lf 11879587985) (lf 138546787221509) (lf 11879587985) (lf 11879587985)) (node (lf 103915996995749) (lf 1144052852273938510) (lf 103915996995749) (lf 103915996995749)) (node (lf 122610245066955) (lf 101165002326036) (lf 122610245066955) (lf 122610245066955)) (lf 3449251)) (node (node (lf 12550627467) (lf 1135033558995271782) (lf 12550627467) (lf 12550627467)) (node (lf 9224218816401005428890) (lf 1022408385615937568) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 8707908163813707907236) (lf 127553416003606) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3408193)) (node (node (lf 127005875364007) (lf 9371783757939645825076) (lf 127005875364007) (lf 127005875364007)) (node (lf 963880284776317062) (lf 16846094424) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1941613) (lf 855785095410679846) (lf 1941613) (lf 1941613)) (lf 3473779))) (node (node (node (lf 9597722763) (lf 1008906381149601846) (lf 9597722763) (lf 9597722763)) (node (lf 131404458745999) (lf 9372080998813587701818) (lf 131404458745999) (lf 131404458745999)) (node (lf 14698569923) (lf 7969786151448175050766) (lf 14698569923) (lf 14698569923)) (lf 8523800679)) (node (node (lf 14161240211) (lf 138547391594574) (lf 14161240211) (lf 14161240211)) (node (lf 31339772698647) (lf 9298194960918998990938) (lf 31339772698647) (lf 31339772698647)) (node (lf 8389402701) (lf 6936669408524805292054) (lf 8389402701) (lf 8389402701)) (lf 3162383)) (node (node (lf 87971266199692) (lf 8264952088618760306734) (lf 87971266199692) (lf 87971266199692)) (node (lf 16980091061) (lf 1022420480646676518) (lf 16980091061) (lf 16980091061)) (node (lf 1908841) (lf 7969930273233320935450) (lf 1908841) (lf 1908841)) (lf 3244369)) (node (node (lf 7046897705) (lf 8855446060660679245876) (lf 7046897705) (lf 7046897705)) (node (lf 13490512069) (lf 999881590043754508) (lf 13490512069) (lf 13490512069)) (node (lf 7584210991) (lf 101166881374256) (lf 7584210991) (lf 7584210991)) (lf 3441023)))) (node (node (node (node (lf 1335443) (lf 1026916381478387758) (lf 1335443) (lf 1335443)) (node (lf 11745452195) (lf 1135007169977614390) (lf 11745452195) (lf 11745452195)) (node (lf 44535388921925) (lf 114358605185036) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507191877809) (lf 8560172056890246201400) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 5301739535) (lf 1008908580172857402) (lf 5301739535) (lf 5301739535)) (node (lf 1466419) (lf 1135026961187029068) (lf 1466419) (lf 1466419)) (node (lf 119311441748167) (lf 114358739402766) (lf 119311441748167) (lf 119311441748167)) (lf 2072827)) (node (node (lf 963870385950048390) (lf 1135026961187028997) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1515577) (lf 15234859020) (lf 1515577) (lf 1515577)) (node (lf 123710025113761) (lf 7305703369191469744150) (lf 123710025113761) (lf 123710025113761)) (lf 3162407)) (node (node (lf 123156108083344) (lf 1135002771931119662) (lf 123156108083344) (lf 123156108083344)) (node (lf 175925618933792) (lf 1130512370738184252) (lf 175925618933792) (lf 175925618933792)) (node (lf 8855486620552901755048) (lf 12751994912) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3375461))) (node (node (node (lf 319495) (lf 98965106819124) (lf 319495) (lf 319495)) (node (lf 12684927117) (lf 9298239977124063477814) (lf 12684927117) (lf 12684927117)) (node (lf 44535523155985) (lf 7674521152677973508110) (lf 44535523155985) (lf 44535523155985)) (node (lf 974899) (lf 127555966140476) (lf 974899) (lf 974899))) (node (node (lf 3288473613) (lf 119852807847941) (lf 3288473613) (lf 3288473613)) (node (lf 1482805) (lf 1135024762163740750) (lf 1482805) (lf 1482805)) (node (lf 5973401673) (lf 7231862348601457147924) (lf 5973401673) (lf 5973401673)) (lf 1720444884832141422)) (node (node (lf 12416393365) (lf 1035953267547095140) (lf 12416393365) (lf 12416393365)) (node (lf 32439015923739) (lf 1044959918052671508) (lf 32439015923739) (lf 32439015923739)) (node (lf 1876069) (lf 7674728322658879438870) (lf 1876069) (lf 1876069)) (lf 3473719)) (node (node (lf 15369314469) (lf 819754093328646196) (lf 15369314469) (lf 15369314469)) (node (lf 1026930679425286276) (lf 1044959921273897028) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1941707) (lf 855780697229885476) (lf 1941707) (lf 1941707)) (lf 3506539))) (node (node (node (lf 1253521) (lf 1135006071204577332) (lf 1253521) (lf 1253521)) (node (lf 97318524510375) (lf 8043744288718243676218) (lf 97318524510375) (lf 97318524510375)) (node (lf 131956429430928) (lf 7231844330904412749838) (lf 131956429430928) (lf 131956429430928)) (node (lf 8389566565) (lf 118760409858116) (lf 8389566565) (lf 8389566565))) (node (node (lf 1204243) (lf 139646433067013) (lf 1204243) (lf 1204243)) (node (lf 103916265447573) (lf 9298167937122211463254) (lf 103916265447573) (lf 103916265447573)) (node (lf 1126021967331868826) (lf 7969840197942238478356) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3178761)) (node (node (lf 120409073868939) (lf 1135039056419192944) (lf 120409073868939) (lf 120409073868939)) (node (lf 8389107771) (lf 1022425977802244128) (lf 8389107771) (lf 8389107771)) (node (lf 65427989127239) (lf 855771900465643546) (lf 65427989127239) (lf 65427989127239)) (lf 3342661)) (node (node (lf 8486322024707362447494) (lf 1008905279020564532) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 1035945575395639430) (lf 16846225512) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8389501029) (lf 882809991709884454) (lf 8389501029) (lf 8389501029)) (lf 3449251))) (node (node (node (lf 10403045515) (lf 1080963975053443126) (lf 10403045515) (lf 10403045515)) (node (lf 8781505959783715651726) (lf 125351037091916) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 679957) (lf 101164599672846) (lf 679957) (lf 679957)) (lf 7986798647)) (node (node (lf 10268876947) (lf 981902375571374166) (lf 10268876947) (lf 10268876947)) (node (lf 11437512780695877238806) (lf 9371972933313251541088) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 140202833862871) (lf 7969687076654419230742) (lf 140202833862871) (lf 140202833862871)) (lf 3195157)) (node (node (lf 103364831641740) (lf 8412535048407959912494) (lf 103364831641740) (lf 103364831641740)) (node (lf 140200551866543) (lf 1022425978204897318) (lf 140200551866543) (lf 140200551866543)) (node (lf 13282128667113555558440) (lf 90170691190816) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3408215)) (node (node (lf 15637749927) (lf 9298194940028278063156) (lf 15637749927) (lf 15637749927)) (node (lf 14027399365) (lf 7231844329804901122060) (lf 14027399365) (lf 14027399365)) (node (lf 8523735119) (lf 12752126000) (lf 8523735119) (lf 8523735119)) (lf 98965106622469))))))
set_option maxRecDepth 524288 in
private def p29612 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd7c0e0883896f31714327856f00921a944ab88b116f22e7e1ae81c110bd2de65d18b790ac22e7a7d9cfcb0b8a3ecc7e28fcd840e16743154fcb8b8a191c2cd86291f9310143454fc59f823eb42e885c51f8a18bc7e48949129601ac06a824a9f931a945d58b9106be0e4c45188a116ce3f1e06c806a9f8b3f047d686a51f8a2eac1af88a311423ed27e2cfc11292252c7da4fb39f823eb4323868d0b3a166c5d58b9b07220e3c5b38b910c4e3eca7e1c09904953f067d686a50c8e3efc5d58fc10d1e2e6c0a2839116cd3f062c883371f8229bc1ae89fc9f830cdc2c889d186c60d7c4e84fbf8c8e1a2c7dec1470d193ece2e2862f17a23ecc06b806b1dba010c5e48b31086223b27ddc297071124662818bda922f246448b806a8e2f1c5c3704faf9d361cea765c0471d96076c199800d1dcd3eb67d78fad0d4613bc27c8a989f7300dc1e14fb78dc61f743bb4fb5853601aa7d9cbd1006e00c45e18b21084e232a76cc6a11db11c663ee87189f6325344a7806a9f5f193c2e286470b2218ac11985549f5b0d6c35186a10d2a1a943238b1315e629bc0a88fad0d1a161c58585f90cee1afc3fa8aad0fd210443c6874509aa190c1a14fad929625245dd86a10ba217143528389070e0cc41998307052618bc315827d0b363eae067806a9f533a1c1cc4fa78ff23e147b94fa5828e01aa7d1c2931f43182413f4f9f824a04cc24c4f9d868a3e5426a4f9b88e20eb41eb4f999eee138c2ea847908ee087410c80249f2f03640cf806708c13a4e1b68e929ea71a843078f529f2b1d343ae87949f271a8430586c49eeb1a047ba4f9181ae067a3c0c7df0f011eee2fa843d0b6e1eec2194f8f8f3a1dc27c6c147040e3e2e06d806a9f131d743a64f878e7e3e163e587ac9e5716dc79587489f071fc43a18f818d321ae431f83409eff3adc3f24f7d8c2e0a1413d4f298d3a3ca27bdc3cb178d1da63f987689e6714c47994f79819a02aa7bbc5cb0caa138a7bac10d05fd3dce1e585629ee3100c0354f6f8d4a39f41ab8e7f05720aec7a446e58dca012a73ec6a50ba608941138e7c8f771eec3f4876a8f7b1ef42db4f6d8c0e1b0a7b5c3cb192d3da61e58e689e8f1a9432c82b905763d1c27246d58daa1f9a7b3c43d0c313d9632f86dd8dba1f943554f63844217527accf590f013d863aa839c8f171fcc3c546bd8d321af27afc5ff0d791e6e3f387e90ead1b6636c879a9ebb03bc08f4d15821a071c68a4f5b8c023b0a7acc7df0fed3d5e3968f558d3219dc2fc86b88acf14c42b34f5386fe1b127a8c3810d893d3e0ff81f90aa93d3629c853d03b51ee636e87b90b6d1e4e36c87929e971fa43c64f4988363d1a0aec08702ba3d1e20c802488bf117c3c64f459e6e1fda7a1c53b0a7a00927a0c4431c913cfe33c86b68ecf1f2c3b34f3d9d0a1f0a796c5f30d6d1cb678d87f08db71b6c39646d78d321afc3fb86d70e7a1fd436a874504220a9479683411e770e3c17d4f398aca1c9e3938f378fbe1eaa79ac21104ad3a3674685b69e670f2c2b34f318f5a1f2c3c14f2f81a60a72796c6bf1e2a095a795c7cb0f793ca615283409e4f16d421a4f2584220a941a34f238276045a790c467092d1ade34c86b69e3f084414382569e3b11b420984d49e371fcc3f24f198f961ca278bc6990422097435f8f158e521f2c3fc4f13816202bc00c805f02313c460ec860d03b93c3e07381048dcb1f043724f0d856e196c07983168ad30e941ec4269808e15a413481da9e1700d40fc81a503850bce184833885d30ba432682f29e13011c0fd826503b13c1e23884de9e0b03b4075865a9e070ab41a84f0185560c5a77fc3f908b93bf628f862e9def03a41d68ef69df7127432d4ef981ee3bde26c847a9deb00cc09f806a9dc315ac1fe8ee09de719bc1764eed80923bb2778c047042e08640ed4eef9dd6175435181609ddb0eac1eb4eeb8d4a086c2ea4edf842e3b7a770c0471dc13ba6183826507053b9e02381fd00d53b961c1860f070d3b8e26d85d49dc3077401183da895312a432d4edf8c1a09f276ec04907fa01aa76dcdb50c2636ba76cc6a5070d3b5e33782f09dab058c0b382f09da705bc0b982f08e2f1f8c38b4ecf83f23b3a768c143033d3b3e02381a503b93b361328ecb808e07ec0ef47618fc21d82764c7450fd21c3a763c0a303153b1634f85eb0ce21aba761c6990cf61afa760c40700d53afe3f286dd0e861f441a085b30c893af62d185a90c8a0d0475dc7d50fbe1d1a75cc05f09a13ade3f9874288bf1b543fa445988b2018c22f4e7b9cf6139275ac6990c02084435e8e9d06893ace190839a9d630ab41784eaf8d3e17bc1bc866b0d5d3ab629b85529d433a8427a86b316293aae3fe839d0eb71b6c3ad4ea988021a2a753c151068d3a9608681888d6719ac34f85ef0d653a8e352821b06ad3a861bc84f516293a7e34c8e9e9d331a6474c86dd0fca3a543a286d50fea3a7e35d86bd0c6a16843554e95868618e474a4e9d8fea3a6e3f487449d331a643a187f1068618fc35d4e9785460d0274ac3450b521aaa749c21b06a93a46159838a9d1f16dc3fa8e8d8fd21eea745c3a507ee19b41df4e898d3605441a24e878eaa3a163f987f09d0719ec35d4e818db21fea73fc4e30cb20d5a73ec4e31cf711dc23c80249cf314e430681d70ae939de20783cb0865) (ReplayFast.packedGroup 6 0xd8c331869719d23f9e35582c71fcb1fbc3ad83989eaf1a5c7ab86aa893f127c32d4fe38012003c27e841c9e5722cc418821105460d042fe8f2a9bcf379c2b08e589fc30af432d4bd18cde2f426ebc1c70642375a056cfcb01593f56156836905e13f2e01880350526085c1244fbb85420c8417d4fb78b9218ba5e1c21105463cac1a048f79e321d22056c0ad006e23045e18948815b23dc0564f3987e22a5a75dcebb0c892f46019803505562f425ebc5fd0cfe071c79c825a8e471fcc3914bd1865e0bba056c03700ae002402680ad19252e0e0f28b82952f2a5c0254bc980962a5c04948f791ee20b21cbc2c705920e5a5e1c3b711b12ece1b688ae914f00c401a821b114d2e8e30386c491ef028c47b4b9b806200d431585c904912de630482930c552dd67b68f9309460c1c3494b678c0a15ba5a8ceb70ea92d0e263868a918314dc46047ab8f561f7c3b648c18cda16442a948a786da09323c3c1971b650f0e2e888a7078600d401888c1168600c401b878711b123061e18031006e1a8c5a8878709de23025a8c3c3006200d445385d11687189c1244b218f961e923c3cbd11786109c59046ff8bf2158a371c7dd0dc6012a283c4510a073edc02543c38a06191c7e588a70b3a17141e1862f16f2141c37f8bb30b0e18445e88b670f0e1a245d1806b099604ec0a08b431faa2f241f2802b16a200f45cd812f17a203142e2862f05263eec0d08bd716ea07bc163871780961c5c0da4bd7973608cc5eb4fdf8a8a1aac7edc7a30fbe1faa7eac3db00460a4c7ddc6a10ca61a940ed83191f752e8e14b8ba297af0e445d54ba38d421a941c48bba8f0f2f443238bb316ce03145eb83f10262145c22887770fba1e1c261848f0d461a842868bda8a07191c7e588a70b3a17141e1862f16f2141c37f8bb30b0e18445e88b67018a140c3478bd70262145c7ed83dd1faa0334035833317453f6e5e88bd707e2194424784c30f0e1f743bb84531fb63f5425a80cd1fbb04e40354fdb8ad2108c5e145038a06132c03580cd1faa128c5ed45038d461a841ee8fd5019a01ac5ed84cf0a053f6613281da9faf0ccc0354bb397be21cc34747078fc21c1a5d1c6a30d421a94286838717652e1e267806a90e7050c5d146ff8b0e15dc297804300921bfc34488731faa2e1a3e9c7e90fa619127eacbd1179210c45984b878ca2011402484b511ca2f5c2498bc890e701145a846ff808e011435186a10ca6191c34783190dfe2d4443982f7173521ce0238b868dff12ec446887310fa21b42fc86ff098e21bc23683cb092d1bfe27588768d2b1f8c37f43c39f962de4453869507853f4e2788aaa878714fc1e18bd69f4f012c0468a978dda1b821e1c3c309022f0a34ac6270d121a5406c8b9b152e2e4234ac6890c4e16745cd8b910d2a01ac0a28a97872a2d9a48cc4f9152d1a562e280430ba2011c13e80450ca60c645cd8b9116a22cc45c382f704a62022283c8a70b0e16742bb8b791f961a8434a86530ba2171432385070c5e24643478fa71f8a1a8c7e8cfd109ce13b45544fd195de3f3e2798a9e9f8b133c7dfc45700d53e9e29780450086011c4b6895704fa0c642fc8677105e22240e38fa70ac93b7615182a513892df617e87f70e7b1f7c39e4919914e1a242e285070c5e161c2ce8b790a7e3f2c2e88fbf16fa0354125891904912df6344852f0d461a8434a86510ba21714352806b1dba3b9c0228043124a25b44588957096a09f42fc8677121e2df4236832f0d7e217c3fb82a31f83199c3eac7df0faa191248cc6a30d42194416e81c300460054035845717760f6417984b512311cde3f487369f7f0ccc35086a5070e2eea7dac7dd0f0d1bde3f086f69d970e1c13d4507914e2de47e586a10d4a191c283868f1d960ccc1498fba9f4f3d1435f4ecb8b3a161c323868f1d9615dc29786950ca23ed414b806b1dba01144ab84b50bf219dc7d3890e9f6b16742c386470d1e3b2c7da832f0d421a947ddc38517752df635086a5070a255c4178b7d11113ed62bb852f0d2a1944352829b00d63b7402288b112ae20bc42f84b50bf219dc108835d0546243c47c83411ee63ece7c287489d971a844b682931f6a1a844de8b170d4a017c1998ecb14820e145be44978cfa125c79885628a0f141c35086a30f5b2bec2768ab88a0f229c31385870b3a15dc5bc853f0a5e3f2c30885070a1e133c26387ad1f6619e434a89570bf23e9e35f8fa711f13ece03580b301a603341e18bd116422cc45e18029085601bc1f58453011e3eb63ba86ed8fc61bb23d6c90f1f69141e35187ad124a141a3d6c8a70d12161c2ce857716f214bc7e586950ca61a942738a6b160617e433b8fad099604ec56f846d0cca1afc3fc87f70f961f7c3d687d50aca19140e282a5063228d27d6c9371f69141e7e588a717b6167435186a10d4a2eec28384cb1f7601aa5efc1451747035c03548a796f23f2c32785c50c8e18ac314868d1f7e081c06d88a717be01ac77380490ade2e8c4ab48a7914e2f7e01a803717be2dd42a08bc2914f036c323868d040e0a147df806b1dce1714327856f0092197c2ef86470d1a0c7c34a86a51746229c1af83990f361aaa5d1cbdf170e15845e44b7d838e2df25bccfcb0c9e17143238fad1f823ecc2c8862b0c52154c3468555040e036c01b806b1dce2de43528bab06c6)) (q (ReplayFast.packedGroup 6 0xdc1e043bf806e0efa1a8c6a506a10d4e352835286ab1a941aa43578d4a0d5a2abc5370aad156e29b855a8d631a7c35846af8d3e1aba356c69f0d593e0e0218f829d0f1a5c7434849806a2122460c5e511813f2e2f48fca9eef1a8c7bb4f4d808e3d32745c0371d151b2e36580069fe31474268450787ca141a7f7c18318f5020e0548081010617526b5cd6b1b02060c6384feb994a060c6be4fe987b614ec1d6865a9fcf173411382250cb63f8e239847500493f7e6ca8e350a2e38e27eac5cd0b9602247a14fb39b2a385c1ca8dfa9d03008400c841c8ee317e42b246bf8d3217fc21a86bf1d021dc27c1c0cf1d613d9610b80cf01aa09f476782489e3b0eac1ec4f1b8c921a2a758c08301553a5e021804704f91b7629c81d70db93a1e34d869d14cd379e33685370aaa1a3410188a09bbf19b42c8868a970f2e1c6ebc049096d36de297853116153586207843b0869342e71283951b65330633b867915cd317e64782531bc9222e199888a98a3379c73145538cda3aa42a94c0d8c961a3a5cdc21b06da05941254b87896e12cc1d683d8914f0eac20c88a70a192dd6296893f899a2e1a494c13b02721a3a453c4cb0969229632688a18d161a340a3833891170cc4035487b8b3a0cc4346484980a600540e14845808a011c18e483798be342c0c38d60903714c42fe867f1035205e2ef865f0422205a40dc1c70ac9205e30087f18d2e3c6a3dac64b09421a3a3a2c65f0bbe1aae34b86aa815b14e436e40019f960002026cdc919c60b1c70b4001815a00dc46083c30002229c3a28539009a0e0c5dc404d80b2015c004804d17a2213c40388370bbe197c4308f6d01522124422819e8e8b02b433180010a7200dc460805900ae0f0c1b18745103e208c2ef8f5710623db43da819f10361f9e0cb8b648f6b13f427788168e8b00042e680350062229c056836304920a143318697006e23040198b4116e60b1c1cc87570fd21f9c3a286ab11d6177c4504743806600d459b8b6d058e2e4a35cc031006a0932000c0ad006e23041e180010e86229c35a804d001a016c41b8bd103b20e1436e8de50d72207c40588230bbe197c1af8f568d731ae41af88a5038e219235cc6010d2e1ed433d81c70d7224fc3f885df1ec920de34b884f100e20dc2ef865f0c020d7c7c1485386ce00cc01a884b8cde3ac23dac8790cbe21ea3a1c743009a016c00687b503b21b7401b88c11252013402d800d03b200d401b888b106225344ac8385116614bc2fe867f038e377c6db835f042215047948fb30ac91d0e02c80570012003c3a1884b1eda181c0cf84fd083a3baa3a1c84b0e862e8a425c033006a21843378fd48f6b00dc4608bd1109e21842ef865f1eda108442587b51091212e303804d001e01742c3856f0ada2dd41eb4849906e0d7c0048057009a02a44038697001a016c0ed88451096065c3558c670fce1fa43ab8d8104a60e72422c853106e002c004804d001e017427e84ff109205841ed88451082054405183cb18a10006056803711820134006805b0002076436e8b9b181a33026e7ce870735330635a8059057e016c19c83850cc60d8c43d83211c39303602c82bf00b60ce41b1866310f60c841b68e1690f721e443d85df1ead2e6e026805b001a00040ec86dd00b20afc19c83c3114e24a444583851062375c4ac492987062e8a481c2111e5123ae1088e968e8700cc0188f2b069a05da394c41d0ba91b762c38b6680030afc0568697006e230400086dd114e1d0c40f88a113a21ca23a1c191015a177c3318697006200d41b18f570d561f943f387f30fd21d0c3ab839d050a092439a820d1d2e229236ec3c300021ed401b88c10dba25323dac4210f691b761e18001114e1b743dac05900ae00cc018800b0012003c7b68607033e13f477e816102fa10743d2c22b0ba91b760568363114e177c331869710621b744594001815a1a5c01b88c10786000440f83630f4a253439488a711411ca630080371182084415183410e921d343e5875d0e521ff47aa893f0b0e2d9c39a81c5050a095a3d2c3630d2e00cc01a8f6d0842228410882a306821d0c3a687f30eba1d543ca87a51252065c65c839b058e35fa3d2c05900ae016c02e84fd09fe245c48188eb02a23c7239ac5870c0a18aa210c37d1745000605684210e6a177c29786630d2e00cc0188027006a00dc30883631eae35fc6e78cc1181a1aac09480bd0fda1f9c3e587e90f4a1d5c2a2857707de2e6c1428399064a16043da87b70fba1e5c37786e7011a00040254735878602b421088a706c61cd47b683630bbe14bc33186971fc615dc7ef4fe39e56181c02b805d173618a411585d51fc6116a39ac5df0a5e198c34b88311166084415183410e861fcc3cf87350a9612241674f8384223c6e3558f1b1f051dbe3e5876e884302b42ef86630d2e3f9c2c3842110460d8c45386dd114910867f38577015a177c331803300620f0c1b18f57114e10847b686071e563fa4115862f1fd605da7f6c19707353fae02b800b001201740b084fd08b53fa63038033006217540bb800b0012136c0b04f2b806600c40bf44218bbe14bc331869711663cac418821105460d043a187f30f3e150c21088e09fcf02b47f4854117360a142ef803306c6198c34b8fe719e11b7610882a306821b743a14fe997360a142ef8033006e) (ReplayFast.packedGroup 6 0xcbc85950c984360db41a850c7821a0bf2862c2111d11430e52d843b149d43061be86c4a17f17241ac47f386be1fca85ec2b30cb5412e25d904aa15b19bc85650b98f2a1e4c7c487fb217142ee2da8346a1731af435d85af0c7e0d1a85bc3610fa142d630086bca1670aac77946738ce61aba3ebc60f0fad42c6335868ea15f0ad40ed50ad865e1a3a855c2ab065e0baa854c2170495429e10b827ea14b02f404950a3876e152a850c1c105e1420e1b482ad20b2420a84fc3691e0542764f0843b13d1420e1b49082a1370ab47f38f029d670d8c759509984020a7284bc4130c0610da84ac66f0d1d400e33a9002a127028c21b50919fce0d5a823c66d208d423e03b8024a11b028c3f4508b8bfe3b0a844c10d0796126a843c135022d42160e085549f0f19fc0e3881b1f0e0bea841c2ad06a542062098411150541fe051860304b141f637387e49eeb0a947ba507b838e37926b0c0a30c0635823dfc7bf093141e62e9824aa0ef104c0518603086941d61528342a0e704ec08e41df83fa077a838c64d0d8a17241a8506f8c1e1b12836c5b509a941ae02f8462a0d30ab4176506786da3a8a832c137022d418e0e085ed0ab541860ad8f6ea0bf0d341c3505d84360d4282dc2ad0cb541661ab82210715140e281844ea0af0204058505584363c0a829c1b7048d41460a1806aa09f0ea41de504d8c161b0a7accf590931412e2bb868aa09315dc1e2856ca08f16147a7503d8146323a7a7c56d0ae616e43068f4f207a0762822c72d0d55410e3f28e850d794106306856ca07f033c13f503d834a155281dc2a306c240da81cc3a507ad40de3558f7f068540d62c690330d151efe3c287bea067182c1fd84090ad940c60ce852ca05f060469e502d86920e1a815cdaf1b5210c4633502983fe0762813c48719dd409634590238cde0ce23a9c7530095287651f84f9143940866d88da90926344a2a9c5970aa5407e34c82a30d6e40763e987f4a03701fc05450198146325a80bc0ef202b04e408b4a3f9d5e28fa809c20b0b3d40461b48356a01f081c19c500d882611b43d487af1e963e3c3c284d5086e061c24d500b83d61b8a804c22106a1401e3a68ff4a00b01fc0584d0b9a16383275ec5e11d79400e0e082eaa00334f42498e4c9fff043c38386d09ffb01fc7bc4ffb80fe02aa7fcc60f0d853fde29b82171fb317b42ea47d988761f627e2c0cf015d3e763b787909f3319ac2f586ac9ee708242cf4f658042045a7a8c0ef022d3c5e25b84b108ea045a789c4fb1df311c426e4ef78cd61ab275ec3b70a853a9e10883469d2b06146d94e83819a02ba73fc3a507b539ee36586d08a0f01042834bc980522f2273bc6a31f312f5e34e8f9c8f77103c3dd40838086020a5cfc2911ec9125e298849691d711547e248738d4639ea2d2c5a51d791fce34b8e948aa714dc2a947e98a622f5a3f1c67d1ee51f861af8b9e8fbf180478b47dd8d4a39fa3edc69d1d4d1f662fd8e768ee314c43b844218d4210823ebc6a11ea11f4634e88ea8dff14c437f47cb808e3f623e4c20710e50bce09c82f28f83011478947bd8d323a0a3d3c49d1ded1e8624e8ef8868b1a741a245438a5e150a07ec02b01f9158e2988562836b00b40da43b9805e0ee2048c02901210236014808c811f00a404740938052024a087c03d021d029601d80a4839700fc0e541cd807e07320e4c03f03910f3e02083ce87a301041e843cd80820f3235dc6990d75159629885648f3b1fa43d046e78fe61b9a3bcc7f30f4d001e3e080068e371f0438d46f18f821bc23aec7c10ef11b3e3ee86ce8e171f7438547018fba1c0238ac75d0e291e163ce87848e271e7438947b78f961ef23d1c7cb0f911ce63ef87388efb1f7c3be475f8fbe1e8a3a9c7530ebd1dee3a9877a8ec71d4c3b147978f2e1eda399c7970e651c863cb87208e3b1e5c38e46cd8fc61b32365c7e10d951c7e3f0871e8c8b1f6c32247bf8fb21912374c7d70c891b9e3e886448b6f1efc2db404b8dd2012a370c6e700951b7e370804a8da31b7c02540078da2001a369c6d3000d1b3e36780068d9b1b34003474d8e9a1d743fe86b69feb05441a186430d320d142da863f0b5e1adc3c6c7f50fd21e3426a4f5f8d323d7a1a0c69d06810d1e34e834686871a741a144d58d3613522a2c52f0a89152629785488a8f14bc2a3454b8a5e152a78ec0491e393ac60218eb09e4701147914ba38d422e8a7bcc0431ef12d9e29c8b6687871a7c1e14f9b80923e6a749c6a51d253e8e10b8fa29edb1a847b6426983f609a2788c0471e213d3e29b8f4e9e1f00cc7874569809215a27aec0451eb93fce2ff8f3e9e0f1a8c7834f038d4a3c0a770c1ff1dc1076602381d883b7011c0ed41dd808e07720f0c04703c10f6e02483da87bf01241ef43d980920f621ebc04907ad0f7602483dc8d8f1a8436346c58d421b12361c6a10d851b2635086c883bf011c0ef44e18d46138226fc6a309bd0d66352835889cb1a8c27244dd8d461372271c6a309c506be29e81ae876314ec1d840b1808602c22bac5390ae9046602281188237011408d411f808a047a08ec045023902be02180ae8153010c05440ab808602aa082c0330209045e02281168aab14dc2aa45598a6e15622b9c5390ae515c629c85708adf14e42b7456d8a7215b20e1c03503850ef601b83bc8783))) (q (q (ReplayFast.packedGroup 6 0x153478551e98276129408c51e7807e0fa42b086e10e4207328f2c06300c20efc8f1c0230385478625580f30231477e0778f22a3bb0f741ef8063003a02a275cc0631d7140e61fb90389d83036c7604bcd8a8a2e2e3ce87a897132e245c5839517252e261c8839317112dae19791be966b0114023911696672ccc5b58b9305922cd25dfc3790bde19243574bbd884e03040494b83858a04ac07e4b71977a2efc1f58bcc96d32da45c18b70a21f0b2487d50fd819243f25b6c07101192cde29b853d221d2cce5b68b3705862cca5b6c2c5058e2db25b4c1f103d62da25b7c02f005a2dba5dec3f307de2ef238bc1a30e2d1d463808750a3b709ac14e51d985c246fa8ebc627202546fe29b853d237d475632a85390a760f6425a51d38a6e14f410281c2a3a32f042438bd4a39f0a6c31751cd8a6e14ec1df51cb8a6e14e48098f7317a51e5e3cb86e0a3930354317451797aa2f3c28b8b64972f15e45ee4b3f96e22cfc1638b96a38f1fd474d8342a38b14dc29c805500a6167a497c5370a7224b44958579125d470e785827aa383035422d4fc98c92101c7e451bf8406070a5e9cb6517320e545c74b4d978a2f4c2498b4ca37b082c19c51b58a6e14e4842c06700ca167a786c15902aa0092745c67521090c4601e8311188921462dc85c104fd129e2f68eac86230c44337803f18e221441858c7f0622010464c8f0f18623c346508e8b0cda1a0c6498f0b094e3292786cf0f1862121c649831100823a2c64c4ee1874a0efa428c041193221442578ca290a32144650811f0622039c618804119323a2c2438c9290a3010464c803f18e23b8465283110276046c073866f1d161a1c3368c31192631fc78584a798d60b1c2a08850862300fc638804119322cc45978f0d0276129c1fd915b008a0c44185868d0ad63fa2786d1b518ce04dc5988b2f1e1a46ee8ac81169e1b46d46338137007e31c40208c9916622cbc189831106163c342568118a36b00fc63891b50626323a8dac04119322cbc8da8b3122b2047c256c4ad0cb546d601f8c712376010464c8311035646d40ee51bb83f607f48dccc7b072a31fa8dbc1fd03b946d62b5868a8e3b1c7408b4f0f826a3c3a112c2b9044a0d42814c575205215b28d9c6250c3e17527a3c6591e8d21ce2e98225044e21ca8d8c46d09a946be1be86c8a35b007c0e151ab8c0a161c314436b8bce0dac33951a989aa1e4c3fd8ff28c67411435b46318c6616e431847e38a621f8a8d3c137023139f632c84d91cfa0d628d2c10d1a9d468e09c811c9e8f139420d8f46a34311c42584f6f89b23dba8cfc5ed049546762078432a04f39848138e72a3370544680519989f63c1a397c1f5017e023414686ed0e5d465e35b85af0681465615983509d533ee42018ea8a32713f4361519188063ee28c7c3cb1fe61fe48c6c76f0865462e0a8810d1a0146260a890dca30f18e431a86370cba1cf43c082fd09320c7c25d868e892f0f2c24b518596a20e628c1c6a123030aac32d517f8be617742248614a2fb15dc1428616a2f706940ec5179840a167a8bbc1c10bda091a8bac14522e703640cf517185620404176516f8af2150a8b6c32f1e0145ae33183610d5545a679e86b6a2cf050426850858bda421284dc6a52135459679e8614a2c7457c09d81191e461284187915ca2c31674000806aa2bf03c4079915d8d06196a0dac2c70369456e08d915981e603c432d51578aea167a8aac2af056a0ce28a9c2b9044a0d5a0e5c5610395454601480c10da1453e310861b0ba945361708104a29719d42ad47338dc21ccc1465025880e101403480672049452606d8462a28f01a403284d0a1b7019486d5145828a067a89dc29d040e08243494eb387fa0f723c3c78722760a1c36185b91ff206447599145130e1ac427b899ea28b0de44cf84f7130d450e2218449130d45063aa839aa27f05cc124513d8c2639d289dc6111c1a065c6d98ff90a1e035c14e8065033d44e6100824ca26f01a414e4eb38c22143c2218db31f2e39ba3cdceb30f3644d62ed866306c61aaa899c2ab062944c630681d70add44be2f78672a25b07bc016803d024a1b92895cfb9077a134400b8599127d1ba67c286e88e171c2c087512981ea196a893c1a7038544962a681c2a24719b42aa5121860a196a38ec3110cb51bce38e86f2a23f153c1df47058e3a1c1288ec3a51cfe16141df511b80de029288cc077019202aa88bc6570631445634e863b1f031edc3a487f91f0118ee31d864122271adc888ce9d0681443e10081c285970a8419082caa21b035c7684f71806e3dc2885c54f1f7144260f381cc896711c425951079d761f4231fc63f068144161838b66997f00ac017802d197d440e184811c8dff19dc7aa8f450dfd440607c8024a1ff084412c50fd80ee02a273fc3f71cfd43ee0d181b4a1f3065c1cf50f7860e09940ef4ec984223b1c7648344a1eb0ab483350f38aee1a4a85ec6a5217943c610d8354a1df10c424d50d985664362876c1dd04f943ae09b811ca1d3032c05750e781fa1a543844c5d830e3172872c31f0735438e0f886e4a17f0acc1be90bf218143861aa85c90d89437e2f090a2a1bb0a8c1ae8342a1b7017c14e50d986f608841ac50d7821a1a0486650d58cd61a2a869c0ef02314346159837d2191433e0a59066a19b0c8415082fca197) (ReplayFast.packedGroup 6 0x17d497e52ff83ae0c6297ec43d0c291c9e33e87d48acb095c3938564a30b0844143918506814a9615792a4a5f7182c2b752f981d2041207dc0fb05994bde34e878f0f2a1f547c485b3068d4bd620083bca5e7007496452f182a22f5a806c3cb201a1f8a952c21925494bbe1d492eca5c714dc2f6906325c64bb2975d11902f54b169628160a29700d401882448d93183c1c086c88aab452c9758554a5db418c74592eb88060ef2974c5dd0bb22ab2973c02102c1428633a90a096cf07545b34e919d263a4483352e582d209326c7c16905c20912694c0ef247131f66c78c7d1a511d463a88364a0ab0d9c82a4f6788d2104c26a4f478bea3d9a439c8731e8e0d5a6c4ce111be20e4c6c44cd589123352971c3a70ba94b861d383c0a5bf10041df52dd8bee185a96dc5850add4b660dd8024a0130dec8045059874e0ef21a9d05906a54b5e025877b08994b561d285588aff0fcc2bf52d382820412968c04907aa0092967c1fd03b54b362bc8b16a59704ec08c52c984f63de414152c783a609f2962c01d08f54b0e34d84690fa54b067c285668f731ee43e152bf8bd218ba829c21920a54ace15581b725654af609c8118a57715dc30b52b984423c0a040d005016202041ab52b789fe3fe295ac67b1d0a3adc35b85af1e514ace10f81d3035d4ac68988e7907fa3bb67cd8eed09c54abe2d786b6a55b177c32f85449e9319641588f4909c948962fb9224a5574a9c78684df09c211e4954c41b00494a9e23b841909b940a601183ad20514a960db81aea54717a4946c21b048d430686085c925193dfe1af82110e8a3dfc7944f7d8c1a44c40eb85771ef94a861af86ab0fca3adc33d8f290b5e18ca941c7e50b5e4a0a94fc21b23294a7610b85e90ba918f60a886bd0d7616bc2d6863d17ad4a6e73c913125330ff41eb472d8e5a1ef2921c6010146490c35b529185660d5a5e6c5d90af22f349484fbf88aa3efa94bd16b1efe42da948c57910354a1e1599066a2c3166c8b0512b880244aa848c6a52121229e1d788a69d1f1a6474745cf8b9e4a42822c5db208902460f28090a3cf07ac8f3407d827e01f27f3c6a51fcd3fa60248fe88f7717743dd46d78c021b5a3a6c67b0e9949561ae9286a44b176c92a52078d4a481a8c7cf4d244918ee2ff918e8b5716ac31d50298c1640a294ac5f31d8549861ff92609f5f01147d751ed825647b28f9c0bb23e5443e0f2910e9f9b17a47e641cb83d6072a0dac1ef03694476201911ca4db08149365125840a449216ac20305a9482e09a920aa3ef146c8fb517b8a4245d287dc1e521f5453609f914ca2670cbc89947e38bf61f8a88dc0b52235440e09c91028ee319dc3b847cb83f61f2a792c69d1e491e861d487a09dc307e48bd431180760c421fbc3f71dc14a4e20091cca0c719d483145bd87f23c721e1c5bd078515a61fb85688e9b1d347944e8f8a623a3c7aa5291a252021c0b04c7d830a31f2947c363050e3f9489a528d86fa465292dc2b124b541168228ec2a5171fe4944cf1920fd4a1e8c28fd0a50b0a4c85452839d6e0d02940c3750ce549fe1d2856ca4fb16842d49112a4f709742da8436a4a33e2492852798b223a2a7d2c2071f4949de3e9873b05f53c261838f08a4eb0fe41ee5273807a049c371400380060292938c0cf1ff549be26384b6a217100c885526d8a9e070a935c1330dc549a62f4862ca4cf033480d5265802e0ef2931c5b90b92091a930c03701aa01ac00b83be9d830824760525f810e02142ea525d81b2118a92dc2af00493f1e067845a9f5f04dc7e342ff854a0bfc7d78340a0b71a9482d5259a0ce3bac92bc15702a63d0a131c263010703340415255850e185a3dac4b70f6a12c2140c3f907b109e614085c904f1494e2fb8258a4a31ff435e524f8fea3a6c83a524d89c2138c238850aa49304dc924811908f21372804c2b32011490e921818aa2df17648b7524b81963fea924c137248f478486984e2a48b11c428084dca4871c4c3fd52418c9a0c5a91fc5db22d548f68f0865aa47712bc08c523982720c2408b47978dda48622bfc7970afd44a607b9128a46f10ac919c06f246548d60328061033d48ce05a808ea4630fec035522f8d0e3c12916c51f033d48ae3728789098548a601083ff0779489e3088458a25f033c0554ff187f605142518ff0952f01c40608a9723e1093e204912e848b09142e0824e845f08bc2ea512f828a44ba912c01f03b20adc32d4f119e2215b2911c02107ad488620183bea43f129c0e1454d8cde15321d2c3a507ee0ef290ec40109a147c606091f0a4370304215808ea43301c40475217841601aa90ac1450196067a909c1fd067148462c885e50c55483e8ac8118861f0c3c32d520d87f60f5a905c0e702314826180865aa40f19bc1568efaa40b002c009806aa407069c15e52018012004403542e385c60b4c32d51ff80be018418082d1067147f68ac91e8a3f70e9c1df42e5842e436a16ac2d3038501f608282d505ca196a03dc07b00fa17528fcc4a523dd47de202813b094a134288fc403223d47d61898f08a3e701bc8f8c427011d473e2f491cea3df04ec869512f806203440354fd186ba1f4248cc375225d1bce1d483c084df09bc7e884f5123109be2778fd084c7098c13785d48123024437990faa3db038c16380fca3d7017c033845a8a9b)) (q (ReplayFast.packedGroup 6 0x36caa0ecb211d79506e0a59082a76f103c9db5419934a44c451654179d6e3a1431fc6bd0d7616bc31f532784224c9a75dc6811d7542d63fc90b4a1cf038409090e69f031a642ff840f1f011e0e08381c50f06126a3f4c5790fd150562bc87e28f7f1a74152810d0d021efa806c67d2019504e0a584d4a82344dca07c0db08b9503633d936c8c47188c2ea540b808200fc2b354098f8a4892a03c60723250f1e32584fd078e464aa02c5a51439500e3f687a324495006236815109a93e363368f8ca7ff16443184f8d8c0e3e32539c4591b5d29365268eaf14e54ff62c88628949b13e452643db87f60f6a908c2871e8d3e362f285912422377c2a986291f1a1a327e1c5e91f854fee03f8160a7f310c46a75217880e485a9fbcca3030a35529fac5e71ded4fce15086690fa54fc6143839ca7df17cc35e44b78aee3af212fc4c7096d06a60fd81a904be076238bc1e50e2d4fb634384a10cb54fae7058ccd090e380a9f4cda51b62121c65c53e785760d629f2c7a30e9145de10b829306e645da7e6c2991f993d8e3528f62a147199485143b987de0ee29f1d37b2535437e33290de8acf19dc2b344b389f612ca75ec6651d794ba62ed92e885ab069c16a53e18ede35829cec4fd27ba4e749efc5c723254f762dc9192a7b713fc36153d989de13e454e52c985264b221e3c5c709b90286207843d0bea10d4219809f01420f1a9ebc40508b54f5627f93d38d863b9436353d1821a34f29e5c06727954b5677092d48bd717ac96c53cf890233a29e6c4f315714f2e02f845ca793176c81b53c78bea110c30a4d9b9f1e1caa645cd9b030a322a9e2c4ff1ed94f0e10883409e8f17747a353c1832e146225bc52b096e0fe45c35269852649a285dce9b1e9642ea5bcc5e916f14efe2218618814f029c04453bd8be618529ddc443156945f6745917d22ed4ee6123824b036e00949bb807909c542ee85d84d4a76f14bc2f093b2a76b043461c53b38d3a180410887b6a763110c2248a7e9feb11244ec4e7b821a2b6a1fac3f50dc518f67fa8e9d0c790f1e1e38e7aa75f085c304829304f516b67c487fd0e961e4c23686b70b5a13529d4c60127514db6152936ca75b085c13e53ab8b7e171c3154229845208dc2ea53a98bfe267a2c4c0e925a50f4e2c4860507a615b29d3c3c5086517462e8827ea33f086c8cf411b826a046a84bc0a3191927de05190968ceb27dc99a45558cea15529d2d27d0c654e769ce86aca74718142c1856ca73f004c9cf53a18bd218aa822c5f320894e7e02881049e9f3ab41d28f4ea73b192c26e4fcd8406498c7e65049881e18548248432a583456408f4783a5821e0a9cdc40708b54e6610b91769d770a9434e846902a24bdc26a87db8b6a16c475d87daa5ef0a940a892f6a72f117c79f42cf85460b3a889c6010422444a9cac5d304fd4e4e04d8282a64f104c99353918b92092a9c7c5e904914e3632c930308321392954d2a7255213728cbce851d6e465a9c5c159083613929c4c5ff0d6d4e1e2f4824a8acf17e42b3507d854641f48b5538582f205fc9c1c07902c14e0606580aaa6ff2aa4565843d160d279e4f389dea6fb056c833537b8a021b22981c2b526054de692285c726694dde2e9841908361ae401249f78b8e4dca4f3c9f7087a279a9bad3611dca4cd22aad2d90aa90b5e16b865aa6e711c428084e4a6e300d401982f0a22b17fc2079114957710f455d4e8f8bf23a3a93fc6050b0649fc7565367a6ce273c1b18a6aa6df0ab40ad83528c8b1a64322536da4fa4a82986cf77261a138a9b5c15b21b116ce3a385b28c8b16ac32287d51f1216ce3fb91968b5716cc2d5536986d240229b3c35f06ba27e27b1c6091ec54d9671c8e2d090e338a8e6c40323994a76304929ca6c71a843078f62a6c31404363513780c644da9afcdb1194206146a8535d8a0a1b1a99ac5010d8546be74d869d06ba0a8c99a87d29cfb0acc8d7837d108a39f29adc4670b494c3623b8479261a1752978c41325e14d661ff8fb8a6af44a492f816086e30dc480453558bb24b729a9c2ab02060cb417653518c1615b296ec28725b94d3e2008fb88f8b1f143e187cf1d361c8c9a6c75b26014d2e14385f70c314b6601b80350ab506ee29b81ba8aab4b642aa41bba0b60ab423990910aaa055c0dd8fe2a593085c85392c922324d2a0aed2c903a605729a5c1a504914d260ad822120214d1e304838aa68b0e2c864534389f23afe2778aa08b4b0d7c34b82a50d02169475f86aa9e933d242e5865aa6830fd4915533f8cde0ab47f390109e930abc7a4533d86e6400a99dd25b0cb54ce63308697266f119c39353358b6619041a044b3898e12ca999c66f065e1a421dcc54107714cc6018803302ed43be086868121de063a808c2ad20214cbe1f986e2a18f1a04863532d8716427a995c03f0076096a994c2b306f64322993c6030f6d4c9602380490ae94c8e2e98248a643155c40f5301850e17dc985930121fd4c7e0ad90f49f5b3eb4226531d86da418298dc1a506314c660d281daa62f0da483045578bda155a071c0e301f94c5621e89c8a62705447b347278a621c9a369c7210da54c467ca90dca61f00840118fe0a61b088c10f8024a15719bc855530b84220d12984cf850fc54c1e238865aa34313ec8d0530583020e6a981c2b700494c060c1839ca5fb) (ReplayFast.packedGroup 6 0x34c5ea888a969f04441fe88b516de166c1978331027e04140ba920501a62d3a7f2c031012e04047a14b6f96de22d408883fd0a6e14ec198833324c2458411c92211fc945862e185bb0c5d2dbe45a83fd0b8616ec5b78fe5047218aa7f2c8b5006204445828ba106c60d7c1978fd38b86172c32b85bb13ae218c92c4b6f82222d6634489f4969f519c0884b3f8b9a16ec12349f5a3a22d0245ac3fd022227d45b5832f167e0c7c2e685bb04920a1414988b5169e29dc4de9255140922d6088832f160a0ff432a85bb0a721a2457280450092218c4ad8833116a12d47e888fb12224c243a44b4f82220cbc2dd85cd16d60ff41248285063e2f542dd8001169d2cfe14d9100966b1a242964ae5866645824fac36d0b9a04442dd8b6b049904465728b6f1fca2cd432b86491fa60bbca3480311276044450289f509e22792088cb051fca2b945b78b5907fa2cd47e99469006214f429d8b3f1732026404b80250222226aa34cfe516de44062e685bb04913f4e5ac85cd0b7605d41244b998caa173432b85bb0a7a14ec1248175012e05b48804b6f95ca2dbc5b28ba707222e625b7c36d07fa3f945b74ae587fa14e429e94691fa63f9459a83fd0b86172c2e686570b760c54572947507121ae492c547587fa0a4ca344ae582e6059c9438ae4a8d351a42dd8fe50b9a091aa34cfe5227f17342dd913ea59b0514347511781b245827f2cfe507fa19243468035166a170c2dd86490b3616748e7862f00d624a45784fe5a8da45ec1fe86490d1a189c5e94b058c9215dc582868c9fa707ec7e94fd7927609ba7e9c29303b52dbe32b8293053208e47a68ae506291f9e7c887e6959f24ec5674b058aee16ec1fe85c3160a18aa538c537129e25342e185cb0cae16ec1af925914e12c16142831f160a0ff42dd832f17aa00045b74bd58a6e218c4a78363172f3f943a24b6f87fa15dc5a74b5da4ae0d5a5a7c5c30b7618a47e480db11152c162bb887b87fa170c2dd864912da25a4314862b10f61a347e480db1fad2bc632b85390a7a0c5c3e5911695cb17342dd824905260e22569d2cd16252b3e56784eb1fa52b3e57884f7154124ee29e853b16b917c62f885f515a50ff629b853928ea0ff4809868908062f542408bc087fb51d41fe864912761a2ca3b8bdc9277195c32785370a7219245868f1b099a131c7f48ae5178e0f2c56743fda8ea14dc29c8b97236a404c3449473080e0ff40cf851687fb51d429c8537172e2dac809840316de0ff41f0832f0d1215dca3485cd0b762bfc49d8b0513f617642f88bd516e62f1c0d98bbf16120d8c89a8ba70fda1e8c30b8285051609245a7817316c92d3e098922b1772124c1848b4e972f51a429b853928f22bfc5cb8b04a8f351d45ee8f1b0a6e51dc5df84f5162551de5b58b730a824a4c5e054758c9251bc8da8b8928e61a3c2049475033e472aa3ac6490d1e2f4c28e8bd8a8e714dc29c946580c601842cf54278a7214eca134b898a7214dca37864928c92d767868f7696b7184c5c74b5997122d745ad838f16b151c61b482eaa8df1924346546d8c921a3aa35d2931e3551a65df8b1909f22adaa33c32f0b9a16ec8df8246a8cb1a3c2048f72a8c714dc29c864903fe5186347945f8812167aa2ec40508c1516e26390d4a6e317042e4862aa13719bc9b8909aa8b313fc3634fab880a3eaa2b3cf551e8a159aa2bc2871bfd51563438efaa8a717b42c29122a8a314542898e6ca89f4c0c32d47d98fb21eac3f1489b8b3616740354571913615c40218049112a227e7378e690862328a44dc0430ae2226c44f804527ef10e49fb941e897311c425c544d80aa0144268544b86360af2a24c40f0c75510e44f84f71125394e31d8a4c8ae315c444f889b89e6224a2b8c51b112a510c44d84fb112e15c445888a389f2224a356c5850ae515c60248047002e014c02a866b1f321ab444983bd114616e42f383b71156455c21e85711ca6511e1e58a4ca88b182c992544389da224a6dacfeb1b6951062c3856ca87f19ec7dd44b9808a012425c543d91e623c40125393856a196a96ac66d0b0a4b52978c4931aa948c61c98e2aa10f039c8434f3b809248c279acf3b1e693a4e0ad8e928df707149c9425b8272434a001c04b0dc61d8c37d8003079d095612d85af04a94a26a1884130422054497884d507264a243c8543785fa3e241c88342a55f17f4a1b46398c0218e22d6c4fd25550d1e23685ad21760d1c3fa92aea83b50743fc53738aee1f8a17fc10d05fd3cce33e8f32a67719bc35185cb08364cea7a4c66f0d4611c42808f4926e550ee23386790c89444626c86c28aab11dc23c85bf0aa923de108907f11ee3a223f8c0cd053918e63f8943b0c724442a1dc6b70c6a1fc2a1cc5db0d5516de29785e1081e16daa1bc903038e23dc12b54359a6206146414f338bf63cca983c6a3260d50ce0d890dea50749f49d292830d5550be337803500660bba2aac41b0aa94b56305935125aa15ba93dc603014649ea696cc7f1a5a06146c8542b836250aa38bc03f0e2d4c9e34e9326a85b50b426a532782a2104c99387490f2250baa18c15108263b1c3878f4b1d3650be26a86431d4d50b63ca8715031d50ae1429262a853052c958542787fa0f62942c5e925094bfe97f8388a84b380c2a08dc0a8470d7c319542183de4ab2a0fce6f0a42)))) (q (q (q (ReplayFast.packedGroup 6 0x2f160cb93e88ba70f2c790436f86de174a338c66d0ce12f0633782ab260d19c62f692d88bd719c42f54bb986f2174e10b85ef0d710a0e02380430ba6171c1414705a46610c47d641b5836a1c148f64bb5a09a0f725d0c4ef13b92cf65bd8ba109122cf25a3c0310a7a14ec5a34b9f828a2e7a5d0c48116f52e7e059819e868f19ec1528346973b09ac0544b5d880e2d725ccc3e50dc92e561f486e495cb033457247978f2e1b7a5c9c20b1ee12e162e185cd0a7214f40fe81db03ba3b9c18380db207d2c8e0228b229703420c1c34b6983c63d345b4407780ee01fc0be4b7f84163bd25bdcbc125262f048e68f1a96ef14748a24b6f826e067a5aec5370a722d725b1c3e724d52d763138f7296b7177c32f8f5696b32f745ad8bce96af2f2c2188bc4969f2a7c0a88a50969719545a4c045009212d25a3c043211d2d1620284d09647039c7a14b1181ce47a2431c04310c52c363768b6c95ff059c1254ae584d6406a569c0bf16d92b3e2158092940301bc04641cb8396158400283d0930b146c268497b816602aa4acc0c10dbd25361358e8285db195c324823305da2cda45aceab1ea9223632494630d19145e45a818103062c8a1fec043008e0a0a088c1110a2e192429b8a3d07fa1a3c9498bc1076e28823a1c5c30b76445c31745178a2e1d0c14983fd171121860a28f908e87044428b888d10c21d0c1c3488d8aee223245acb45030e2c92446c3fd28dd218e019853d0a7601fc074802490c3170c2e6827b10c22ed228bc5170e870db43a145178a2e04443a183fd070a2e54190837312f5218629c853d03fe07723a1c863173a0ff45c988b5129a21843a1887a90c304441fe888d172622d4430887a911b195c5c985390c9222324a6c111070d22d60228047159d218e1fe8537116a253400980511092218c0828b32929b22d45df894d12d228141ae887b14ed25361b1894c916b044429c864907fa195c1758ecf0a2e170c2e68537116a0154021883304fa0a4c7b9946e916b0ff432b864905da50bc28b85cd0b7622d41ab895906be3f944c2824b22e23f541358bb892b3145c45a8bbf07fa195ca17864922e23d0c088853905d63b3c17685170b9a16ec4de80971faa092c1359087172a2dec17b8b4a916b044429c864907fa195c1758ecf05da50bc2e185cd0b7603a47a1807f12b222d419d86af070e0a0c4de48b587fa195ca17864905da03a47a181110a720bac76788b492b30ff432b942f0c920bb40748f43022214e41758ecf06be22d603f81110b86173492b8985070e0a0a446c2eb05da3b3c8438ace8a2f044429c853d04a20784446838516f6071c28b88b5173a0d7c5df8b16916b14e429e811104a20784446838516f6071c1fe8b950642280445a8377162d22d629c81110a7a09440f0888d070a2dec29b81c7161a3dfc28b488d8cae419c29c853d022209440f088b504a2044429c888d038e256492b4acf96920bdc5bb4517949a071c4c243fd87fa51ac28b4a7180ce01a419c49b596be2d5c2b08b62927324e45ee48b587162dea28bc8b507fa16ec28b85c30c5608cc31480db040e044481285371e36051c3f38fb0916b0ff432488b50d15256e7bb826e929b21841af8fd2916b051c45a851707fa04442e185bb0a7214f429d86490c5218ac3579025040e036c0ee9205240200040128f3b12b624e65c28561178d22d61fe8bdc911b22344ad81c71065145e1fe8bdd0a2e2efc8df82dd006a14e445a8939174e0d7c538857912b621ec52649398a6e14e456948b58a6e2f0458883b7156d1f9e5ee8bc10a822dca28bc517116a0ff429b8bdd17822dcc2a08f1b15fe051c3f348b58a2e14e4088853d040e07741fe86570c9e14dc3248f1b099a131c7f48bdd17822dcc5c28bc70ac21504586451787fa04442e185370b7614e429d8bdd17822dcc5c78541129a2c445868613050e3c6c5e789b5028e40945cf8ee7170a15841ec8bc687fb044429b853904161a2428b83fd236a404c2038339116a24e417089f50cae1924769852c93eb17342dd824c9273082c1fe91b5238a51cc7b88b58916b082c08883fd236a0ce48e294731ee21a2416f89f490f7173432b8b5c87fb1a241fe86550a720114024895b096a23ec7bd891087fb0ff445a887b0b36082c2e191cf1de922d629b853b0b36145c2e183bf041616ec31784570a72044429e81dd0d12509c45a89391dea27d249cc1110a720114446895b106647540e3891117022d1c2498b7e916b145c2e1820b0b7618bc2e68e97116a3f2c7df48b58c92016419b892923a617342e18e970b762e6412345178a2e24f449c8bbf1fad21ee29b8539159d145e43d86890a72044429e820b03ba170c2e68537116a09ec14180cd1da2145c567c40723ad22d643d85cd0b8614e4088853d0416077445a8acf0c4e09f4067859b0d122b948ea850b17b12b9609c920524712b3e45a86890a2e44348b048b58d1214e40888537202651cc8128ed10a2d21ee5dc811107150ff6344853b0a6e48844fa4111977e2b3c4b688b502220ff42e185bb10f62b9406991c890f72b3c43d4b0586ba29da567c8b502222c141fe85cd0cae2dbc1978169169e2f54567916104722e841ab89d786c60d7c4eb4acf80aa00c422a8ace97ab0cbc198813f07fa170c2dd8bd50c5a0354902810497ab0cbc018831f050a) (ReplayFast.packedGroup 6 0x103c21f809f0869209e4638eaf09f224da411c4f9118d207e02180450a12207c413891511d220b44118f5f0fea3d2c4188c4303023d9a418c049008a06146a284311a9920b6028804f033d209e028804f033e139c4738197104701240218dad18ca10c46d3481f927a139c493481199463a546aa480d9d9e161c5bc41b5834606d2177c66f05dd202e2529072900f032c76847cd8272478489091ba8f573e3c3e647978002485a3acc0290f2d1ae610182e1235a4532339c401077a0ea403e4563828a1474268922f093a01f21e6c0290da21d841e683a1077910ce2b187ab08650c6e000868b181a082c8284317863642bc18b457d87d60fcc72b45578bea1e8c3b7843d2091150620785f508650dd6337947085fb367c1ca8e1c85e304e481191ba85630c24179866f2375093601690e280bb19bc15882f080b7112421e8a5680af00040358fa504121a3201bc00101b63b047d2868c806b17942c8912280630c5c3e58318801700040228fdc801316e42e4824c80030004005805700b60a740048373229500360c28be0801300242bb800d006a00dc0188557119500c6006800111a6002c40682870012015c02d829d006a00dca124009800200344698031001a00242be88d90067500c89a403180162034006c0010016015c018803700b600cc006829d12650036006800111e2002c14388108067003400088f10016204414380570002002c02d829d0002015c02e845d1c110036005800105fa209c21e85f50afa20b42f1840f00ae017422e83750012003401a805b0ce600cc3f6876f0f4610cc30a83c50aee15049a881db104615846dc4673806e3972019c5e30cc61aac21680328a83002c01a80370aee150499042fd8ce600042be895f0bc6002494b88a900ae002c000805b053a0bf2339c05700ba000422e843d0002002c02b805b053a0a1c7044033806600c401a8bf30592302a1bac3750002258c005800900ae016c14e8375001620c42be8969226a1f9475b8fd105fa22ca054c5db252d002600088570016201c143805700b60a7400480a91082028c63d40018afa0002338c211255d15f6005805700b60de48a585eb0539150e0e38f328897482432d82d111490dd6005805700b6150c14e857d0ce2150c0058057006a016c1ba829d1b810dd6225854312be0a1c1ba46718896150c4af8375050e112c2a1895f0016015c0198035006e016c14e8ccd0ce6217416482c7073219c43ac89490f461764a12836e8ce7002c02b805b0a860a741ba844b12be515c35a8bd110a60e1231cc42b1c01185e15191128a87150c00085eb8bce1ac22a1c3750c02112c1ad83790a8608443a6888517a2217492887d08a87112c5d943758896002c41685eb06ea18e42f3867286eb17ac005844b105a002c02b805b06ea150a2f5c44b001620b44038617104e179c2f5835b00161ae410d835d101517ae005844b105a17ac40f80370c7238b41db880c8c73002c22583791059185e005805700b6184414e844b105a15f61bc914a889713e430b844b0c2221a4330857d2089185e2258bd109f220f430b87f527dd185e22586d5226916ce74293ee8afb0d6c005805700b6150e14e914a8a7f1814a2044b7842218e2225c44b0d4e00062f48000889713e446942fd86da452a02cc2a111c1009e3fc87a32779002e0058033004e00d401b8059057e2f447e5906310a62ee425b888512be2524457867b252a17cc2ec82a50ff21fdc3fe8b210f461cf43ad837322960ba446c8285063e428c75e8619073e0bec17e857d0896048c38b44b780b2214c7e58bd10cde002c3308875096e22a4950887e896f01640058bd110a600dc83184b70fca3a1494a886510f20d7c1b98033006a452c1748285063e2e5a25bc661287213e41af889088fb19ec1af936c86e33ea435e4059909e01642ef866509f220f41b186ab0fca3a140058fcb27de234a1b7c5f30c2d01661b780591f96213c0058bb912be17cc1b88885226215dc23e87f90d7911f6590889c86e31834005867b1e5a1fe43fb8b210e7a50fc0e2856f096e236202ccfcb109e14fc02d805d0b3e01645dc895480b301641b7cbb910b9016602c836f06ba22621b7c059001619dc7e5884f0cca2ee44af88af0bb215e415186450b661d7c23e854280b33f2c427805900b60dc419c836f006600dc4af88850af20c8466a8e1e86e3002c4278f550ff22c841b8895f0af2227675e88d8909f2274338884e913b19c444e8943177225224a1c00b0be6410c89a49339c06109c6094921838a02b2489c5870d15243601e8ffe920317fc31948e18a5e3f0244ecfcb128521d62eb85df0bb64b644a14871830e3442007cd5f18ba3422005c8e10c1e016402b8033006e01740059193033e003c7a99335113a13445e2400f80b2015c307800b2326067c02e87d7266a3cac268800f10e224cc43a890111fb19849ad4871806600dc5e2400f80b2016c335837706721a3a005c00b00123d4c0b0805900ae003c287887091332ee44574871833e4cc2007cf530fae1a84005800f121a244c4388899256e11ec47e8cd308ce2484741c6610b492436277890d177224ca486c00b00123d4c0b080590fae045c350800f256e11ec6698885115e462c4864cd3801600343358bbf12323f825ecd1870f1d23865dc896909f223825eac12f19a5)) (q (ReplayFast.packedGroup 6 0x40c2167c48d0a920b3c27c88be859f23343bc877d0f3a19842a5882b1006201416787390fd645ac91f85e30ec920ae27c88c8900b13e441d4803805200b401583731d1607049768c07197616642cb80170132040c035479d8cee17e42a58f550fea21043309423281a4e942f18867053e20ec464832f26791df627c888e8ef3369c27c88028ecb237ca0388d08ebf1dbc849454986b60d7c1b184f9117e15243ff8d451069152698f888e8a8f0f2c80c448d9d5e151c246895d119a131c485867d099a20142f488f507ba0f2c2a48b7910561d7c49f82990c5618c430384390a36235c4b3840f0d7e38141298b9c8ebf115c14d86308a93201426788f5098e242c23384bb0aee167444d8f4511d6473c3038966891b131c48584bb119a12343b288f50a92235a246c467005e00ac3af877d1e6e1de424689470cd2216c47a93731d151de6332916e8dff19bc345454791ea23342a386ff12161e743bc8f498cda1a2a3bcc9470af225743bc88d709da247ca038ff312cd1de64a3802d0ef11bfe46688f50bf600b437f895d278a377c4b389470cee1adc3bcc7f91642437c46b46ff8f3a23342bc89470cda2d0a2a4c029005e10be20785dd087a10ba2a3c8f5119a00b4017877912ba1bfc4a385d90a92151a37fc8cd11ea1de44ae866d0dfd1de63bc8ddf128d1de67c585498f3e1de43f1854912151e7646688f5005e00b42bb8f59128e152448587e30f521e747a645498a92220c7c687f92116259c9e292b712ba3d244154f8d805a00bc5908f4d8a8e178446b45498bf600bc0168f4d12ce19dc35b87f9164215227a6cf4d278a25727c5c02d005e152633285489eb315dc47a88cd0cda16444ae86ff9eb21bfc4414b9997321f8a37fcf4d12ce3d7c37f87f5078a0f2c7a5890b2342247c2098f8b262622b27c5c02f16f642f41598465219e13527a6c5fb0fae42b4415885b050e028c7a686c706fa22b47b8cfd11edf1d2478c90fe9e9b13fc7a64f5991ea233433f85311e9220ac7ac89670d324a5437f87f5078a0f2c48591a1123e3d2c2348f6726264fcc0a588ad21ea216a7acd2b71ff23d3648584fd11c2247a7a4c28721193d162fc84969e8704347ac8ec29e773c1496942f98f02119c17c9338979b0c7c34942f985f2126a4a9c66517990b3e016802b06c20b3a466cf3b119a1acc4a94f3b919a0de44a9454b8bbe1d147ed854a919b13e4466454b805a00bc32f854a9e570d8c1af89c6856304e41584f1ba21e0b2438d8b858e062192000c00117092c8e0008b229e1b00047d54ee78002495a43dc00110f524ee000893a9137000444d4ed580023d222d6c0010b593b4e000933a9d83000479d4eab8002513a74bc0011f193a5600093169cfb00049dc4873800221ca73bc0012605395e00092a89c3f00049c64e0180024c326dcc0011cf906ee00081ba9b4f000498e4da180024cfa6c7c00125a1353600092aa9a8b00048304d3f80023efa688c0011f5d3426000925a99ab00047d24cd380023c3262ec0011edd303e000912a981700048484bf380023f8a5f0c0011fcd2dd60008b7491170004445493f800224fa5efc00117bd1f2600087c891d700044754bd1800239da5cdc0011e852e2e0008ee6804b0004012406b800201aa2f5c1630bd518e65c5842d0c712e2e6088423181d263e4c4898f130e23844c545eb82ce432c5d985eb01b2473a2f5c66f02ce17ac5c58f6d0d1a1a2c28e8ed09717059c865838b02ca4a1248bc4ed15f517ae000866f0bd6226c19b92cc8bd705949428051033e432c2f585910b0e16742cd857702960e0c1c5884b02b64f140d885e917360a145e28917102621b447688ef10362e2c9564917922e241c437908d1029245e028891710fa246c412810d082611b4051942c922f1f8c47087a9122e1e749564bc5924a243c47c88e112ad2ee60e38b9c9767181c9a34087810e10725cecf3317333d147f94b9784a23f1484b4b63898e148a4b4c52f0cce0a843e949638caa194432592c092bf410ca1c49558c1e182c0ed4949800210147c548998bd22262429c04110a520364068ee0928701045b14933855a426a38bc02d0e2d097e27f825e8a8310f42a048f18a7a4e4a470c5fb201923663378ed490cb04844324375855a0dd2469c0cd1739232e3379352916719bc83448af8cde416a454c66f23050bae33782ea914b140425c489d8cde4492323c6470c92192c03e48998c124b22448c36926dd22163378ed290ff16fc9bb48798bca49fa43ac3731b1d173e2e585ce8daf19ec36b4869800210241048bde90cb038407e485da3c21c7242bc30b2029214e0628b9890831b5474d82a322d616a41a048278cf24a0a0afc31d062a03cc95e415d8002057c2e3815c8fbb056c3ee481f89ce13d4492443f887e238c279893c887f215c4138841087e110c46a93f509ea237221fc055087e005c1df8841103e209c7af87fb0db2214c24093c090a7014402780451a7e0614429481f8086209c4208c9d0a16207c7af87fb0db201242388045096a12ec9e0485789e6209a429c19f1b41213e32584b49083209c27988b6887f209c27a8827087e3b1441ec4f311b920c60248045106110fe413843f00a2013c02180451f3220f44b084431a9e327c0cf81851b5d20f62c88035046618c2418c471096910fe7cc88f8813f) (ReplayFast.packedGroup 6 0x4512667c4891cb51e9611d87a485db04ec6f7422985d20bb411442d78b7217242e182d7049130e661c83950726333a6c1c2091851251e6c48d8283f707ec8488291128d384e116823d0ba92b169d88ac5276210f45514dfd8b7617341254def8d42483a655c5bf20f132a62dc939096bf32ac6544b2587f60f7258dc21720ad26d65bd89b5164a2d845af8fff163517c62f985f09b97481490081609b7b183c13e4cc99b7a37bc1638cc899cb33946e54df9946a110c513424190ee110c436422f848208ba6f9c5bf264536661438fca9b2715e45814d8b9b3237f41ca8e189aff05dc11c81789a573cac1af93149a4f198ca1c4c6f808200fc01d8c6e996b006c6c54bf1805600bc0148bf09803487c8939092860707f41818fdc97d32fa46004c3d808230f2654cd7f1952049465a4d1b8c22279c2218ff495e314040b0426b9a4e048c0978d1b0c2634aa041c26b01062bc41c14be981862fa2600cbe9018e02fc600430d803a4b9a15ec34f0cb506ae0d5830d057915f61f2857c9b17007c0b04d27824604bc6934b9b81f22e6a67dc53b261d313e627818519f536266fc8e13072637ca6c1cd831b26362a68bc03d1a2d347668e83951b1132ae0948caaa14702640354bf997ea184c5fc509ba4be0092849c53d0cb537e61c883951bf106b6350865b26c6175413081ad2895345e020803f1a2d3f567ea8aa2801b06040065091808e07ec035508f81962dba846cd8718f6061469250899b0e06046924085870602140b04c27991e367c0c28d3c87ef100c1fb9156984b30946134fd7818202d464f4bd5a01a2f52690c1851a4135fe095812902423412689cc1f1402327a663ccb91afe36046ca8f1b1a252ef65de808d00de324a61cccc707223322614c0431fad3096614818303023092614cca9030e30a2007c00f18712ff60608bfca0fb361c6fd8e71872237da735c2f7065130be6178e7107d23992617c3f307ca39aa608c8a927a52ff605a8c2e97d32fa405e80c518212fa65fe80c11b052f8e5f4907d018202ec5f1507d980202d46304be9817a031405b8be883970fa40e54d699ad2319c0c38d12a0db327c0c28d4e995704bc0918caaa0d7010c064806aa0d3066c0ce806a9fb704947ed4d91850a3642830c60d2649416e6bc8daf0302353a6c8cfb319670e4c1c78d90994f38841ca8dae984f309c6598185194d3f2e30891431f962632828c1ed179137d60238df4987b00ec61e4ed981c2043a6a9cd5319493ab66ab81851949354e0c28d529beb342401281a51dad2fde0c28bf6972b01045ca4d93871e364a6edc2751dc10216042827c9bb317b46e9c66d1d5937460a2921c952f0fac54b430f9e1e19bc1874dc38cde0b6c32d4d679db20ac26afcd5f1ace07d40f38dd89acf357c6e881eb1be9357e0f481f703e6374a6aecddb03ce37da683c2c50592370a67cc5d509b64d5a4b1c4ab12c5000e01d843107ca000a632c1f7265d316e1598be0989b19e47a14c4398b635740c38d06987333e46af81851899003e0078183030230e2187c4a1061d21c663288710302310a139c27320ad31966b3887118c9410e76892cd033d306e821842b0846306a824cc7b1ade061c69250439cba10b460f503f87623422811c1ef03e6370255ec3eb076e2f224cbcabd050e265a3dcc69d042217dc3dc934a9d131f1c9e344978bf6125a3c5c1510f163adc8368e88a03719bc29c9180868f05441a350198a4e148c3cbc14301b21e5a7ecc5371fb10b5e33782d69e1b010c7864c0788021a1c16a8c070cb540360968131026632d238fc493024e010401480c12455072e38f876103953ffe1f183a3086247cc1e787630de93fa606d8627080e1172134c1a504d2100c2a791fb04513f9e8ac91a69fcb05142684fe38d2e41f2413c2a306ba198c413480386ba200a6acc60d25b521c60c1887099e714bc23387be988f311c6ac818519e53f86233868121113f760d581dc9fb704ac0978ca89faf03340354fd58af22a920ffc04703fe01aa7e9c4a106313f2e4d7843d1331151633285449f83016c8618a6880b7016c5248443148535f66b78d790c2635f21fec5c10b720ff27dfc67b05f5386e01080230579339667282c71c353ec64e682a1141538461398f830ba937163318361281933666e28e11058e33627d7cd4f21d636ba7d6c46d25113eae337832f0d193ea61be86c69f4b0a8c1ae83409f1b10647694f8b88d24a227acd18d0f213d3692792949e8b017c19c4e9d85421a6c23687b3821a1f4c39d90cc8b0319a4151943a839b2e8c7c994610d1900162b085810f661d8438f83cf000a0732702c06720d50bbe102820b05dd373e35b8e9d21b9301e1d483be96a3138c076810492bb081c1018244928f223c17582af03b123d605a8b6c91bf00a405f86e491a3049c1f38493098523366e787bc8f7714c41e587ba90830d84420415d844243641bd828302b9232629b866d0cb522fe0fb9420911f0aac17548678282487242dc20105d520ee35b93f30fe920d62c2866d0d19190e321834290574ea436e8a2689630fdc379934f096120160fc931890070e745a887d08f3b0d9c87a821b055a42842f681c125c912363f687e50fde3c6475b934c859f123427782ce8efb131c6ef477981aa11723b2c3ff08b914969e585248a97080c19c454988ae))) (q (q (ReplayFast.packedGroup 6 0x451ca26868923f20734360816d0a0a136426d815b22ba415c0d5894721b608f40d64947928e016c68d835d1f65073634186890d423e4c9ae86c5039a136426d85b90b92183c4648b251e5e05b4123854f034e0ec46694cc989b24b12172c22f08123f940bf800d045e1a84308840909a246d428284d922ba47e43448683228e3ae47f28cc905ca421436086a122520dcc1a78ffb0c2206ac2ba83d71c361f5c14e8d1c85cb0034117840909a214148fc86891d723f9466486c11ff6136c35086111fb20b9410b8d1da1c63f2c143908c99933fec61342d78b9216e412482d7240532ce7d98cb32119329e34186a122523d4c1a7837d22ba3186814847a97cb030406380bb17c930e628a8aa8954b44a45518b58845f003455280791b121a84308816d289a451c75c8cf3194e1b0428284db127605541178c610cde1a1c61c829d04c208f47774c399db63ecc61c89471966332468d4c61927613643468c61028e3b047ff4ca799e600346ec816d228e51348fc86a10c223e4c9ae86c509b2136c0aa85b90b92183c88c8b251e5e0ec476d92631cfa30043438d1d030a323a552ceb91fea3644360800d0d42141426c84db1f7a19243d28d91001a0d346c4850509b23ae47fd8fbd0d0e19b432e8cf323f212ec76d8d210fae329c02d8c1b158a14545528a8a9a4334847f5cfcb050e2caa690cedb194f327c6538d209f7b451ca2686a11276112e225868c9ce34fec5ac91289b6b41b46d74d919b12003435086111f264d7436284d909b616e42e1860f164a3bdca2691471d7233cc14e83b1215e334c6e98db50cde1a1c6c58c1b1b2136d6346865b028e45526c9c061067136467e5805b158a346c728857901522ac26b4c6a126a20f5c01083ad020a19bc68f43a9875211ea6afc687245e01f479d847b066a005c49f4d57a416003a6a3c6131cb9345e0a092d309a219bc204868c9a033ecc6c88e70989f184c7284729a092184c6ab81871949082626784cd0d421a2434182091712308c3078728801b313c28e800d02f2482c680817a8e53034c26784cd127e0a749008017042e08f43944c4f801a1acc75c9145001a05e40a084d10812003475c91451a2e451c308829d0c1e1f5c83986c5207e476c7a9945d19e64bec6ec8c4e9a3f1a34782807c989f2fe4562805b1ad236d4627819706be364a68bc6111d7251748a28d170282482c26884091291345e00686111d7251748a291471fea446468b868321fe315a68bceb9228a00347fa91190c22517468b86871db636447f74d179d724514308945d228e43fc4a44cf388023ee4268866d1f7933c6757826e98c31a3490488a0989f320c69881871ae1308e0698f2f00a6015a60fc05700a60a725fccc9f1af2061c6a74bf5872250d25b0cd9120f92a8e069805692933b6c6be818120b642243098d56881b08ac6cf43179826308c3098c1e84d71f5c18b422ba05e35ca075cccd19e2184c67540838306323a006c373081a1a840a0826b001a482c28e84fd020a00647408f7901061b0411d822b0a2e1752041c141020a00647bc800e801b103413581410d4212ec3088867289a451c268894908120b7c0b88175020a3c3c07680eb119244dc7a987d70c1e403c450865d0d8a08ec04188371546108c0068c60954735a40cb8aa315162924552ccf314310036211842d001a2fd2135c40d028209ac202898484d710349058aa50a3a416c26686a102ea2d4c60d837317d2482c0a086a1020a008400c80ed01d6483462b80ab016201843eb860f221e0ce4362915d04ea35f42be8edb1a2e357c0c0826b17922fe48444b5382824bd47dc904f0042232416c8104954b103490581410d42219c8a38eb909a23b0481984091afa05c40ba8edb154a2d4c16fc66f05be1a325a9ce09221e3cec3438ca6954b306c28a8a7d15162a940c083cb1a3e184c6a343778cd60ddc79d46399f9614543088459050e18e453e8a8b154a0f2c7034837906e313c0c1818118752cae66684891c051036206851d1afe103428d851d0d4205dc88c912523d23fac890915f16562d840c18b529fd7133428d851d0d42184489591430c2644d47f55143a25618447f79135a396457a7f7cfef1af944ae76d8b6522bd44960bb8d01a232315e6b48c5718aa061468051219db62f0c6be51178cb61a3416888a0a2270a1c929510f8c2214e429b945f16b143fe8f4813b05da48142048b58881b36246bf8eaf0a0a36247bb840d0d121a0c17681772232358e6238d039ad20e54696440d9b12184422c8edb1afa05dc88c840d1787060c64f440da23214147bb8c5720e60bb43eb8fcb0bee0d6c325866f0cda138c68d92e9158a10341b6852f00b61a745e14c57830606046224c47988e315c0c181811865315e62b81871a053436066805698c3343463081871ac5438e6538e08a11342246b74b55911639dc34681ff0631145e28b8b54a19f163c0354edb9db6361a861c659063102161c1827d010a17348944fff9276136c7ff50af82b61412849c1ff04ea037283cceb109c92e6e32b86551735046e073811a9b773f747ec4cc999920b241628dbaa0af3bcc1748657045d40fe132829c9fff056426c903f0cb53fd68a2817e987b00f461e4fdd8802416270ccd5f1a2e1b8a6f7c401209d35b6953830c92ab06944aa4d239a4606046b64d899d72) (ReplayFast.packedGroup 6 0x6d434181ff1e76404460890c327a506d6346866d269e08220d0ca5d06ba27aa08cc1a1094e0adc09d800d209a1a8430886c70d86446408c91ef04722c9411785b90b92171c2e1801f01e2456427086b106ae47d411a866f0d0e227c0da8e6f09ca0d8c69544e5958613b454241b59b92377470b8ce3036a35c2253c2b70276068400686a10c221b0c08c91ef0b72171c2e180f301e23bdc270915f22b22324343934f04de13343bc852902e639bc2538e0f1c4e0e3c71d44a78c262caa226c4cf1ff2034c14e8239040e021215bc00d1ff2113415b8611039111360d0844d080a18443bc444d8342446415b8c57136a05b43448cb2856f0684068800d0c220adc22682071ff20a72226c1a101a2003415b8689228a1484213ce6f227a383215bc611001a05140d080d102e645140b282b7010b3fe436184cd010a1724848864d06320d5c9e942b7834203448a28521028a05940b9800d209a1b1c7fc86c31d5e13345da90e90b8e13842268383094e15dc60781ff0632196415b82b5084d129e7378e3d20920e3c3098e26889b06840688145001a059436185c709c217247fc90e9228a13345da8eaf0a4205cc826835722a6193432c82bb0d1a15dc60784278762227c21380970049109e45b84f917890fbe0dc855a85db3ae406a8528845f1014a0741fb9b76129a0d5c0bf018238220d0c3ef0d12003436185b90d42170c0d0844d0cde07ec86593d30b920ab41ab8ff90102212c0d882ed209a2c94308824b226e503c1ba8db50d8616e46e98ff9209a227c27281ab045e109c61044e594fe284c4c38953150111363448401209e4d3c171912287df00340d081fb219622cc9e941fb86e6068600681fb03421b0c2e485b91ff218440e4837581ae0a740b39138839344dc86d940f0a5213420d0c1fb001a1b0c0d0837523de1a242e485b91ff20924885900518fa42341ca84e483430dd400686c703f647bc36185c90b7241345928ff90c2205fc1a68249089a1334167852908ba018405980cf12aa0e0c6b682f525ea374c0e181a1187a42342728d5307de07d42be86e10e420a1c0e48dec8afb04a40918cb089cb36942448cb887df0fbc1f48e58889b00348268b251ff2184422c8cf31db618e46678cea86eb00340fd86c305b717242dc8afe83f705dc00686c30b8e413459281fb0c9619b49a7866b25d213943418ff90c2245ec874820901ae0a74100800906da0b6a18bcceb0912397216dcc1b113e2a144c38a43252e2762104c00d1ff243a48bd904d164a33c418b8d7d0a1e01c416d8e6e83f705dc00686c30b8616e48268b251ff21b1c350861122f643a46c4850f099a0674176808503f61a2418b8d7d00e208245fc82db862e2f94215808f0dea1dec2be889f08990826344904f269e48246f341fb8c2200347fc8d89033a021436184cd21d245ec0a285c90b724134592868d181e306c44f8249116e081483441cd90e235ea0d6c55b28c9021626784cd183d01e66918d8480631a843608084801b00340188169001a00c403c886301d21a8480281ad1ea613f49fd41ab8856108c5ff4079806200340b5861100f227d46fe91d9171101e600681ab006203a40a0810502c61a848fc8611035a143c28d84cd00f21a2403e867310ea35a43d390f71b6a15f461e8be3183607340c981fb17da31c45e481eb1d5907ee0c28bfb0e0a35220e6cbe3180a319c3828da880f31a840d684cd09fa1b040748141020a19bc0b5868d039a4d5c664830d0bda196c9068079048a07ec2ba8f72839b19bc3468ca70f3a45e41ba41ad81d2345c8578cc900f906ae018800d02c606aa049d4351b29021632d834f26ad01e616d8205224d00c600691f9035a13f428e851b01260734186920d0d421334267807902c200c400986890d0e2a92018c30d0d4201e40b080f501ee004c88c84cf099a1844018868322ba08242e19473111a1b145aa8084806301e40b0816d223203d400f93510b9e034c0188dcb051e0e0c61341cd839a1a1c3448f53035a024c88c800d099e133428d851d23f2184461189b59db63ab484686131b69073630889b5035a13f4049851d001a05b410491f9039926d600681ad0a36024c0b6851d23f2446426784cd0b9e08d40699091198e263e5fa8d2c8b9f340476d4093835a003427e898f01261a1c344851b0d42173c7fe8e708b9f06b4267800d23f2147428d84cd01261a24343898f09fa05fc186920d25ea2d7c2e79351059e1b044da87d70d420dcc450900f03fa02124dac17f0d4240141c18be3187a0c1c1988dcb01ba08cc3d28b7116d226d40c986e30dde2c7c60d90a496bf1b143079005184d263e0d6851d02fe14740068f53200a47e41a68c26835747e46134093801a47e40d6851d0126183c80286c1184d024e0d6851d02fe00340d684fd0d8a0d34186851b035619b496f808717e2483434186490a3a47e45af86a10f4a306c5f4831701261bbc6178e19008e08ec61e80dd1792078c49f423b84ea40120d5c1ad0a3a05fc0d6851d0c2206ac5c48bd283571a84346800d035a1b141a691291992457427e830d0a364bd490693fb26ae17042bb8373047606ac6de857518362cac143898e928f02dc05e8bec835b18440d682e59d725172117cc93030a350a0e6d119196506b6172800d045e1a0c3508611081213448da91291fca)) (q (ReplayFast.packedGroup 6 0x15b2220c4051f8d04ee49583b7118d00c609d8bbf00610b963448bd2827704ec264803105ca110449d804f08b610fa172c2ed027600c426588610b8616ec17243798086145a172c62b0d121d0c5e9413b8062172c09d924508b210fc49d413b810a04ec3cc403186f20b9440f844106da00c2220c5011ed900c626484cb0062110440f835b052608cc2f0881d006a24dc2b8893d102e24aa40fc441010a207a172c82b27ea20ac22080310996132417285e090c3132c26482ed0bc120ae220808506f21e6657684ef160d11061b684410f322e8c01884cb1eda3e442528607129a4cd426482990536372c62b479986f211049bc813a888311049fa844100620a1426584c906b61e64430829905260a6c2f08c291d820e2402285710a7e20ac74c814b001d20ae4ab819711691e662208031099613242f084f512d90a5614a829700d5178614c829b00d511061bc835b010a00c414284f5163229d415bc197282e3d82018c36d056e11047b684a5093a2e8c3039335099617a4315862f0d0616748ba80311e1a315a220c441056e02145348ac90bc24de457645e186b611a40a89289262626bc3ca87d71f1241d450e444186f211049bc82b6888313d42738fce8277021427a813a856f218c9fa836d114a110423886a310c60d6c15b85e10cc21e647af87f509f22924420837313bd1e6652b8a7d08fa178c5118f57096e2b1c36e89988bc313245548a6b159617844d8879916063d543fc8b210bd24a7410b8fdd119a23048e08afd286609223cccaa90a7e1b7425183a5070e230472083b715f9178620785ff0422028c4158b030a623d547c087f50bc23a6c57e8799278520ae056853f038a0f1412e8d9b086d0ade22082b68f330a7c4644441914a11c44318915032e13d422089390f323a143de8f5f1eaa1af44158ad0927312ec28c843902b623342714441897613d40cb8471010a0d6c49c87550f320e741cd8519018e07cc279843914a2236c46b8a85119a110492684dd029605ac0b384a51d6a3f6c39949399d0a505c7af8a5c922b13d49e648cd8b7e171c31748a586f209ba44cc6990cee40747aa488d866a01aa438c3211199218e04283790eb2207e58387a789f22a9a3acc4f509e62ad2394c2a50546270234fc4f5155504ee2738af8810b021409d82330d3e2f3c5bd83b30a6e14e430884c91ee61f9c562472192722502382c26d071104ee1bc813a8dc3010c686413b84de1a8c04288610276129428086731ffa056c26d8c27071209b43d2467398ae2534206413b84de11c4042938b1df23de42e39335010a21844088e4f027601141b68085099219ca130c26104da175234fc611010a10148a44673835a0e22338cc8f1a7a061c6b94639a716387a2e7cacb212e26c22ccc2870ce115f65df855b927609ba272c5f312bd057e32c815e89734a4c339424387ca090a253c01b1131077e0608ace8233077c08c444d82522f52219c3091acd0f360908ed886ef131c8d04375914a3b5218bc0b5079906ee1b481ba806f101401b42fd8bf610ca16bc0bd0eb1090e0608704837329342bc8a6e81d7360468c818518e102160428689244e2d6434384cb19e21a8c2389379260e03ac21f8243037244644da424388e21a8c0cf816700c2138c88b841b08323aaa0dcc6890d0e2d643518d1f02ee05644da80ab23fe069e6ff8c4f1c9103ae34384cb27da0c148dd40858c2202140b5817101d61a8c2388f071eee12941ba8459129103ae042826f0d3e2efc1bb4085810a05b40758f0704de02141218ef681d702140b984a5223205b46b14085a44e33c42388eaf010a137c26e84b9254e3b4c0b384dd1fba306c2e584df02961a8c1ad90e31a9a056c68d805b05460d0c6f981b91f12069c97487ef22ba45ac61c8eda810b3abc67884710d46489c26584c90a02128c252843f010a48540b3893b09c616fc2e38fdd08361064075868322ba3aac18b90491b3240b414740eb9afa1ca418b408582ee056c30890e301d605dc0a586a306b6021404d8ffb28e6457414f805b06861d2c7c487130ffa062c9f78197056f2c2427c8aaa810b03ac341817709b610fc35180dd02aa056449d806b03fe457417e8ea90762334c5aa8219010a0b5c13e8feb1b1503ae34680eb0cda4d3c24482b686eb1a0c8ae82d91e750bf633685990d190bb640f82e5926e13bc48a42df85fa37fa15bce631a8e380a147d3951c0109ee6aa8d7b030e328a104cf2d1e7a0dba0f0c1e11832108c60e41e1885610b472d41c98b72170413d41b5a5220e2a0d6c291051e01aa08ccee103c20abc1754085869e0e1a03cd1690c3100360068611023205049058079010a05a47fc844d226e1342042c611001a046403c80851ff20722042d20b0d86170c2e385c90b723fe40a086a101ae05c41ba8f9109c2357c04240798d42046400686c30b8601e40ba816f2232171c308816905da06b427082e51abe2d8203cc11900f2003436185c90b7205ac12541ad8232482c0a0800d0a52134420489b480f306d400686c30b860464350817b0b7241343088079028210243418b5309a23cec29482e7035a117203cc1b5001a1b0c2e181190d4205ec2e384e10b723bdc9058ff905be09bc79d85290d0e3f146818078836b04640b1800d0d86046490585c30b8e17240a086a109c233c4266819d1abe) (q (ReplayFast.packedGroup 6 0x8bc2e589f502d208f4137439396ca170c2dd862917ba2f3c28a892e8237035400591d9011219240a3822f098e13343708393065e046c4fa81690a2d0e4e06a84cd0016051c11780890c924b4c9cf80e9154605ea005c089045e195c00583799dae034e11a817e801708bc59b80890b76192406a86af040e051c5bd853713ea034c1bc8405006e3c3400583930277288c09d43938a3620421bcc22f01122cdc4fa80d50d12170c2dd8629045e2cdc0448207028e403c79790090b7619243578b7b076614dc5d38b4116e61f9c4e882c913f90b962e185370b7614e4324862f19961a32117c08907262d92088c4230c45022604485bb1dee14f40884089822203540b581410c920b9426686e10b9a08e42e580891646145a088c0d500621de406a82e50b86172c32a85bb0c92133c266823902ee044411786290d1a036c28d820706f2480490284dd02c108be08880d505ca08e426784cd0a7214ec01883db16ba2dec29c85e101f2207c45b88cf09120f2c59d411181aa0b9411782e517120c7c06a8539047216ec77b8031050a0d6c294862b0c9e00342f88371022118ae49d850d001a18aa172c0d500620b943bcd44d0af914f60b5895a85cb192429e82e50d1a05d4668462b903e188e9ec8ab48a7b0b94324868d05ba440406a82e50a7a13342dd85c30c561de2172c2e501a914f606a80310b86192429e868d05ba23543629103128a188c0bb494582da440246ac0d50b8616ec317853d16b2193c49d852900621432327cb7b0a6e23541db89448a7b170c2dd862f01aa13348e54031898e00c206ad46d167a476406a816b0a7903567bb80d5177e09ba16ecb7b0766195432785370c92080c16e8c0087272e3c1c98ba6920b12bc08e40d5a8da035459e816b23b214f60b489f486f32ebc66740f996f614dc45e83b712090356a36852d01aa04fc29b85390c921a2c7e4820b2026115c69f800b06f10356324868f02ee14b406a86550cae19243458fc90416002c07c8b470a2d0e162e185cd0a7214f45b58235236e0e12179c20b17360bcc59c4cd1a3b244021c2cecb0709333e1b48ee700a6014419c4baf8cae3b9c1a68844870b0e1459ccb7b175e121c59c4ccb840a517a658c20505d52d5e34590190d1d2cb65ab8b2c8c47446428b45038862140a30ec61d0c4531663518ee2958b2b146ae4c3599620614618462d8c5a30d462c81871a0930d60c181811869312e67b818518951c768c7871c999307ac5ca4cc7805600bc67442598c02096262fcc5f1bfd32f660684b4996f17047db4cb3999637c41638dbe995f0f9c1f68e5888eb11d415d80f8994f03844864c8d8c26114a226c44d201a3634095812f196d16362c6856e989f07d49a044cb899613240354b7d8cf62df4761458d8b1a433a624cd07197a0b0c66845ef977e17ba4f3cc4913cd17be10d85ef195232ac2ea4c498a1e346c84e4c3d80c23d122e9c67d0ba530e679b85a71d1130de92893c2985f10ec9dd4c238bda379a281c3e50a05307e2bb868c983b17949fe451388da144a60cc3ad07bd1bee3bd84528bf717ec1e5876f1f0a10dc37d8f3288bf135422f8f5e9823183413f48998a622262602d3e52695163e3378c0483a307442c7856e981f08448894c05911a1a3a601c13922b52ffe49f868a97f707148994bf788724e9a5fac69d054619a48834beb83ae44ca5f4c1c128a51e0e33e91330f0645b21d5c3ab010d1f1e3e392dc97cb0c849474be3879615025eaca710d252f4e1f992d68aaf17742ab4bb788ce2d5217ec3cb05f92ed6083849a96e3071404d82788dd3119c3744b698cc63f8a5afc285214d2d5633491ae96a71a0415287d4963b182414992be961b471c35e4affa56a0c848a045bf8b7e171c3144aed8c961a32567c4310a0d2b267b68ff922752b160f481f31ba92a9e4a380b518cd2a9658686de800b07ac00240f781ee3322540cdfd1b86091253fc02b00522fba312c1f303ea3852231ca711c0a364c23145959fee085c8e145938b2a164c035407380e201cc5f6461f808a04e4445811c84c73e0c312861f04c529a606c8ed0944713d441e426184c20e22509c6850cb527669188dfe9383060c0c08c36936b19e40868f43090a32ba4c3cc0317ee2faa4afcc8d1a7606146ce49559f82279c1b0937e8e531ca47d849538d261a3c336919087df17b41f749499f720f0403491e292831224676493d88da104c8d44027804e4fba49cc66f230108f611e8bd08b9f2ac486f8b0a8a2717cc9cb84d489071acc1378d450905142e33094388907144c2e78483127a142c71e448395be2c2458393ef0fea3a6c2418a6b26ce27e46ca90dd029606040bc920b1a61120e535869d161219e423390ad070e28d47268bb7054a120c3e945cf84de35142e7826f0a163534714821907120e1c304829312724a122e7c51326ce09bc285893d0bd2353400d82af036e4a9482982eb05263de477485ce927b0d7c27c8a4892734464963488d866e2232495c64b0d15231e44d868a914b0864012486383ea1b92289c50b0a251446a288db10a2236ba430d0db201d1e36209878d2711144e6d985131ce51e4e3c984d490570e1c727481f96f610b42118b1c902f181c95f47999cd239d42b08dec8e8732d418680ef213518b667a8c49030a356a2c5c409080a18b22b6c6050b16) (ReplayFast.packedGroup 6 0x1fbc54a875b01520e740cb8a8a8b3326242ef8285050e2a442cc929713b51666197866f0bbe0d7c3a284b70fca2a5475b86a101522e8c985868f1f56205c0a584090d623f1c8bd8c568aff2a4c1918a4506be262445e866d0b3215fc1438a911d163a5c4ed8a950c2e19dc43c8a8e8aff16641af857f063e0cbc92a89da8b330d7c2bb859128122a422bfc66d04221a442bf8a95096e176c7458a910b3242dc4ed45998c021d247c48f190ffa3d5412b8921151d15fe45e8e97001a2a42191ca4506be262410888bb117a22e450a82a51e521d247c48eb71e321e8c3fe875511ee2a347ad8a951d2e2a4414385f70bb646142cc93f1181e489430c8323025e02dc2bf48f7942a26247bf8a4488df327c87490050f82416a054c7d7131211bca0384fd273a2a447d48a93001a291405490ad13b511be3eb898914f2028c17a88b9151211bc52290bf06fa4014647446f8826180c05190c50422054447b94310e921d2c5eb80c31e321dbc389846f04ba27dc83b818f03ce0f94091890c97973abc27a8a92978f06dc5a246e98a6219f437487e285ff084433e81c705fd2d5e0a58b0c855f0abc5ab424b8bc217a410d836d2546092c10290a297831fdc3de48a5843a229218ac64d06292efe3378b2322d92ec61c582de975f0e1c16f49dd93ba0d8c9b249dd89f227725d3c7cd184d2e6e84391a31de52e3e2f48654971315dc2f4862892d325a439d4b7b8a5e199c1214623854219ec3fc87f71f0a1cf47dd8623038a02b457b4b7396f226a25b5c5e30bbe2a625b2cb1d16bb22a47c18fa28f6b0f0c5c38b4702721a4c3da85bd166d2d662f491aa96af06dc1754b4d8cda16142f68f4e9697285c31c8a9a8a57294454292891325097e27f904d0a564f2c12f8b4693a70d7c1b189d284bf13fc295904d28b2097c184868f0d261ed433694651dfd2d1e78b83f905023d945c34b4597e622125a0c35d0b01036e06d8ac8967f26a41438af8967b2b54143899e967719f417e4b3984361de213bd271102107fe7e28277152d052618c814903fd00060008c58966f00048a7461d8002187238ec0010e39127e000849e966700046014a138002284a130c00104c1098e0008262965f00046e14b2d8002384a49cc00112711d0e00087429647000490747a580021e92225c00108952c7e0008d1e861f00041874aa7800233e2219c00108652a5e0008e10944700047f349f58002301a134c00104d10ac600082b093a3000479d485d80022172178c00105e11f3600087cc8ac700042b1495b80022f024a2c00128a924ee0009306925f00048dd48d580023d8a457c00126c522a6000929c910b0004457487b8002481a03dc00100f5213600091fc908f000489442e380020b8a421c001241101f6000807c903f000491747e7800248f23bcc001236512b600084ac8e4300048ac471f800222a2370c00121791ac600091628d5f00048ae465b80023c12254c0010951195e0008efa8cab000477545d580021752327c0010cb519267aa8ad08c733f8479887e28c570f2c4fb46239036071c2bb8bcd1f7d17c61d183d08b8317042e486288b9b047c08e801900be02aa2e5c60924d1170e08f8c568b77008c00d841c8afb11b4a1642bd80021a8415e455b8002289c5e089ea8a7b0aac18c453b8c16155a29cc10d21de33f229bc313275a0e2228bc64d0d1d110600086850f990f6e1f98c8c8727180461b43858cb218e2045c08b154d0c6e1af8e988237049408d43178bee3c7a17cc51b0881074630681d0807700ec18b428f90a20a3a0ddc66f03750bce132909285cb0f9438f42dd8d020be2001c0bb000509ae0158a9684871a0474e423d8c960c6a117cf9304d5046e0f48e6a800b0fa400240f9826e45ca06ac0e72475022606d840519a9000604480f9009e015406a80010a42116a07cc0f916f6022402180d50092000428e8bcb165a108c45b40d581f200040448b4b0092011408d851f01a9046e000850f011201240218b3d02de046a07cc089105a000206acb4d01f1022606a800122f6022206ad46d01aa0004534808881ab022400086490a3e2d5a044c57d011216ec00080d5028a173432484cd033a015c11782e5048d08be2e1800101aa13340ce851d0d86022443d888b070e2ec206ac64901aa1a3a09dc3b713f9035604485bb0d62156c324868b0112035409d89f523b22cf209dc0010cae08d40b78165012e221417940d5811216ec2e6824b0002022443d852302de059459f8b6b070a025c27f91a3173502260008089028a00c406a85211689035632480d50d1a035400085bb0c920b7477b81731276440406b820717fe09ba06ac08900021a2443482e5227d022600081711679002e1ae885e800302242dd86490d5e002c0008b7b0a6e04ea000c089045e000432b80d505d608d4324868d16ba002c02480430a1e046e5bd83b3179e2f1c58f8c1b04862cba06ac00b01aa004c969822f166e000400580891666210c08d884d107e08bc32480010d1a2d7421d8bce8237002c06a88430a72215402484c71ef6211a005c089001616ec32486af0ab5002e117864900021a3406a84091712133c2f04001845e035432481470d12081c00591d90236101406d8001006e3b045bd83b30a6e14e43f3872082370354344811b072602242dd86490d5e170c08d800b23b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2e4480a8857060a37540f58a131c1d0c2e5c882f1a10e0b5e49c8f0e81e704bc705920b090a3332078c0ef1ade060c63d80e701e603c400c8021025e2e44055806327d623241df412f825204bc7068dff23f247a4252880b1ade008400c8313030637545628c7b007e4464055920d1826033c7038e0907ca10ac16b412f9bfe440c2528e0c82532e44098812f024604a47058df71a4a333484380e724160c1432384a10c9d0a0627684f915e5098e87e8f83115108c67eb8d131fae2ef20d4c2bb02a6419a00ec4ef003904e622b91ce82270154932401d801e4d0c00e86610d2e13e45d083630646231453d8a4708ce3a5c1518a990a5e01ec50b87d71316180c0518bf5117619f42f482850e6a2a6a03dc6810f65007634b800f084213e45d080a9118a285c2338e970d02435c4b48a98801f131c03d945b001e044c0d493c509f60072089c00f09f2131c03d8b430efa516c349800f022604e40d4c523098e01ec349811302862d0c3258b4908aa115c4458b8b015a2d1a09cc4fb0a3e04e42768af28273192c5a486310f920f4c3378143201e0a140c884ed13e62bdc0d487f90ffa04e4590875b078a3af486f884f0ac20e5c1858f0f06123312089c4c7022614b20d4cf5515ed04e63fc876f09da2b0c20785ff086e028c5b94113801e13e4263807b0d262d0c3258b4908aa115c4458115022613ec337945b027228c456189f32116188c5b9413989da003a08ac4c70a4d044e27d800f00f6516c9e2801d89f2245a007c4c700f6516c9e2800f157208c429384fb1d7d003e263807b1686192c5a4866f0cba1934349945b0efa4f141e18113001e4eac318937108aa115c44585271e26045425a801d071602bc613401d91164dc4318860902723bd400e8b6703524464938817683533e8462b81a902ae0e1a0d4c3871b1e054c23a401d8502007401180ab21d904e60fe81d104fa0a0400e912e822b04e41788905022e405c909856d00320f64055835907162ecc13e400f8226131c03d8b430c962d243498207001e04e469f852c801f01ec5a1864b098e12d4259811316921a4c1e18115015a0f4c1ea85691dd22d6422b8263111606a43bc83ab001d15a603d8b430c96131c25a84b30c9a1a4c1e1852d1672086c1d5841d06b2006c784411580f62d0c32584c7096a12cc089866f0cba516c3be83c307b204542de8b38822b131c2964113898e01ec5a1864b16921a4ca2d877d0786045406b864b0cde050c80782070322197432693c51a7e01ac2df83d31e260f6410d8441250e0ac41bd814b02ce058c25a81130ad213bc4ee444186b2059c8ca43d987b236dc54f8ab113c6294423486770bf2407a1eccf2b09de2a6c5b58f56822b131c03d8693028618c49b8845508ae147c5c58921015a0452118c4c700f61a4c0a193c511c608c405683d303fa1f2469f8630846301ec9e288e3098e1a4c118807b28b64f1455c88e3098e1a4c3e484550b7e3c4c9a142318c624dc422a84570a3e045644587b482272ae45588a85132619dc921407b8b3a20c42cd9069152a1df49e284c707862a5c2a4852d00d6163c313861b046201ec2208f0f0226045428b8179270a4d1493892a31e164eb203dc61b0c42189c2ce859b00d60f0c1ec821b0caa4e1c453807a87b3166c2c3862f043a086458d821717e60e241ec462f8c42189c2c383c3166e091c2de8e810c5e453465e42318c3618842cd858f0b3a01ac2c383c306da08c459b85bd0e86229c5ad807b80f610723a1c6270786110408a8bae8463087410c8b1b0462085c5f9838907b23c3c3a1817687b312d41ec830d001d2d6e65e88a716fe021c0bb4a97898e166c2ce858716c6149c6888b86952b166c2c383771e3a3c4a418c4c710624fd454a84f909de231254ac92509da2372549c81909e2203a548c04518ad2a3e0a1900e951b1a1c4214a8b9d9e06947884a8992720aac7e94a7980621aca522c4ff0a4d15962fe81c70ac9285663882f718891c863908f2293b7131c006498989fa0c3427f83d68c5f4e1426d81788b770a4c10b86a111522e8c303862f152e36f42dd81dc925324a4591448d86be1234a1c4921808a375a47bd0ad1f56332c85548bd8e42047a45dcf6f278522e621a876f21691e2e856849d00191cb67d590cb215a166c8b346439d6e0544321878a8cbf197ca1c450b86be142a2fbc5dd25f91666151835d0be60c8495a8f4d16fa1d5498241b5836a0d5225bc3231d5e2a4a191c4b70c6a2a5405486a70646183c8c98598815318d454a84b701522a44a038598815318d454a84b70bee276c1b180a91ea628545f289888c6b22e45488635148a22f427286630e5918d645c8a9106be22ec31a84e4917722e454885f30bb61984a1148b9917629141af88bb148a22e435383230c1218f454486a31d32052c53c92b11ebe2a3c3fa8b5b10822a344ed821725c522ee45d8a8d117a1d143f28e851ebe29e245ec8bd06b635142cc48bb91721a9415988c1119237bc6ef48b9942a22e423e8a4491732854166872d8bee276a166c67b0d2e198c150836306421cb435585a10b461adc3fb87390faa11fc1664879a516422a2fbc8bd1d2a16662778a8888fb198423e457f823e03c45cd436186c2505c42087e50fea3a7a25bcbcb15150c8e522898915260d7c191857f151a177c2cc8745096e) (ReplayFast.packedGroup 6 0x31fc0248c99008e31c40228c4516620c44180884314261a1c6528ca103d6124c9a0407381860d7c0618091011e319c039816521ea228a061c08f18ce01cc0b78c31008a31140488919008e31c400b80551e3631ac0e0894b077e23741db8c928123023c633807302ca05bc618835b011631fc0238c71008a31140288f1b18d62124757809101861f8445840c3a1e2419c180854a81233abc1b1885f09f220fa039c0c3273e2fb40478c670186044c649842d02c63154039808b18fe011c63882bf05c2024463540c386b6012464c804718e20114622801518623c6c63580c301ca21249368ec5194a15842b9885506c6255a072c01700aa0efc6188045188a011c6388f1b18d6022c63f82d306b64282061c08f18ce039415f80c281cb0114622804718e23c6c63580e51091030e6498045188a2fb443286fd0e061d8437882310186121c65040c38a42012464c83e3011631fc0238c71026e5134652848f0ac217c2047c08f018631ac424939f1862044c072cc93011631fc09b8dd88187030c618808f273d030e0238c71008a3c6c622408f808e31c40228c4501ca30c40478947018601b411a8f1b18d5023e15f8045188a039461888650e061a540158123009232640238c7106223324652811b18d605d436f804718e2022c63f82b1011d05d60248c99002e0f8c187411b857e011462280e518622194381871b008e43ec63840e5857e01146228123011631fc0248c99008e31c400b805505c231ac07282730e2d03960c88045128e05a462b408b808e01146228a15023608cc04583051861022e0ba8bed0052012464c801700aa08fc633808b01ca09ce1f183bd1925039608d8047008a31c4622812504e603941c88c5502d6320a11fcbed0236011c0228a1518e207a4622812500a20c440b88163190631540728ca3021e1c1c1c7806d1f22147c28e8c9f19420fc48a8417582de05d41638c6684670b0c6358233047e08d46418397871e01b2119c2bf002a0b0c635811b008e011450a8c7103d23114092804919320c445f68029072e30c41e682c50e1a320c119806d017e237c5ca83e3194a49b46494397857e4e7a163c39119050b0e02282c7058630c4641817106b305ac62b411b82360afc0228c450092326465184931942123c18f805100aa13449cf851d1862319c16382c5237231ac1198c82861f447c649411b861e0d640228c45008e31c418783970e82046a1cbc0491932327c1f28047008a28544008c451946124c6508c7103d2049418888530dca319c28e8877088a21b21accc9f009232640228047063e31146518493194231c40f4812502360c643a082ab0ffe214c633851d10590c3e0248c99008a31142498ca100aa0144247898519450c2e14e806c860b439c1e642b183ca31ac243910b192509ce0f482f7121904de243808f8d12328203fc2c910c900fe01f900a80db03c4036807f1b0e04dc04790490477032c0d5c13d033d04de666807f1b0e023c0789049019601b48a2813681e3383403f8d8700da058c66680f118f6485409b40f180fe361c0478d2502c633340b28c13035638242448e0302ce37ec09080f100da2e4491b8dff090a1bbc7058701228a1e8407e8b83057e37dc5468c3c835701fc6c38163199a45ec09bc4851c1503c603f80f11b0d04ce0689144825f128449c412982620fd2078c08f1a4a039407083051add038e2a8840a811f023c666802b026e01b45c8908f062231ec6ff8b6f246a45cc05980d1056238246098df70256038c6b78f51062648dc56286ef01e2319470586b11c1d038e036908f16de31ec0688c1301c61bbc47a40e3811e33345c88dff00da48d41588df702562dbc09b91731c1202cc847831100561c0463291ed01c6383c6e082bf1656153c8f240f3848a32a46558594811f023c6fb8b9101ce37fc8d3908702de0c3c1898c131c1637545628133007e03ca078c0b5005203c2079c029026e01b45b791730166032c7048c7b01e33ce491b408f9722039c09b81050cde1f34706406d81e204bc0478d25090a333425d806d2415023e07880f30476333404781ab0615023e28780f304e604a4705823b199a38246b783591c0e0e5c0b78c1300e2023c3778fb511a10e5e215830a86b304a4705823b199a1204701806d20710c2e0b78c12860b058c666427382c6333411dc485025f382c094c51d1c1903ce28f8e0c80db382c5c8806d1a4a421c787893909563832036c07f1b0e058c6b7813d091e041c09380e5209238346ff84ff01e609cc9c091191c1200640368c13020a06ac2159011011e0e1c37782f50e1503ce28f80f19b0e01fe1828c13025e06440789089211a349470692711c1203cc03f897b007a37fc094830b08562f24074914d1b82079411d8dd4861706440789089211a0c2c0308ffa86470c1c6ed430b81e23334182812f032238348448dff172205fc59584851c161e84344868708950c16078819122324232097c19101e242245b0812f02da304a097c0f11a4a38340c8908d211237fc9388e0901e601fc4bd803d025210ac5e4823b158903ce1f883e507d6382c7038e03094640e2078ce0d032e04bc70580f3091e12ac2578e0706163334015830507ce010409480f124550c1605e80b71826446463d40f1825e03c46fb8ac503ee408c707854d0d1d03c607984ab01e2)) (q (ReplayFast.packedGroup 6 0x11c021853f045a227c7348ded094e23bc2b087f90f322c842c888ed1d7a22da116c43f045a4fd4222422d887e4fd447c800f087e012429f93f5121e23744ab84a70ff23e141e186b5002e01543f185770c6212b42df822d077a306a256c4ed124910fe35a843f001e1434007801700aa0ef4024853f094e1fdc3c087f91f0a0f0c35a8047095a15dc31885bf045a306c25b88cf116e314424085d2845b08e4596822d0fba1c12256c4f9096e233c3f188b6887f1ad421f44a79eaa3d7c47744a189ea208a23ac2b31089112e6368de10862378a222c83d126d10a61e5895688170124022926e87eb052c0ad831b0ae10fbe197853c87b30cbc18c43d58092011c30285748757010c548430b8c22013c0298251050e0c2a1bbc5f5277d0d668588a7900190c3e23886a311910c160bd858902fd0a66250871c84674bbc83141bf8cde3424327413b8cfe0a1c40d85651e6e16a43e340f1889230147e840e38cd24cda06dc4fd27be138204cc4fd209a4a9c9bc83df2326171c30784e1200a181c04c8a7514ba260c0068287113e149c07880d92275026600584fd2326171c270814b09ba026475b87550e8e1a74307900508ca4134953937907be036c15180e3001a2c54334872715d1038e2938c0d0322439206dd04d140627ac4ff897913de003444f83cb050e036c7034099868643749858232812f1f149a5400b837e02641ae829913de025c0718305001a278c163936709fa4a9c00585ad03420f1c2938523209a06743b289ff07be0fbc1e5813b1ca90a669bc809681c70b1c9b39407012f06fc04c82c726ce038c14c8389061e0c1430481a106ba025a187c1bf05320264163936701c60e1c1c481a106ba3d7c4f187f9087a1dbc2a083c51cf227fca24837713dd0b1e0df82c701310c161ae8a02858f0d7427989e285330eac502427382860ce204cc1bf14a202642799366813306fc04c940714ba29442078a75087a13f49bc93dd209a00345318a4d0a4e148c33e819d05fa11742a981b8813306fc4ea809901c506fe1af836309f2271a0d2c0a324221eac0bec5f5081e10f421a40f38bfe028c45c40e381c605f41ae835913d6085c1ad80f31f4609cc9f787f90f4606944f789e3087a3d1ca248285182227fa0d2cf1313c6171c5af8f4682fb06944f581a512f2217c1ac80e3014605f427d829913de09cc7f98f15181d06961ae80e282fb353400d82c681c7275453b88b1061e353400d80e313060b1c0d040e3916227541878d4d14ba129c0be8a7507aa294204cc3ab06ba0d8c0d0835b14a20e2410b838711621a8c1ea8a750bd222a414992850c12069418282470836106426d84d710fe026488c93ad1dfa13ec78581bf1cee4a6c1ef817901fe481432785931a7e162c07143d5a7de1fe43b78541078a39e452683cb06ee298a187c35d06c6297427e83ab09f6298c7f987f90f4605f414c8a75061e260c9088a50861f297427d8a63042e29442ff85dd087a103c7be8e5281e71a8c88c80f305223de47fe8eb100ee05ec09e8b5085330d6c14c821705264a1488c8fa085330d6c14c9119200a43a40bd429985320c3c1d5c9d716090c3e27d85ff06c60d744c18a5114c6028c2078ff30cf21afc3fc84230ede321421b9039079614fc526429989f60b4c1ac840f0bfe025c187860506be29344e5829912dd0d664eb8a04860b22c435a8d4d003606941c48983058f02c484b41a584324a143049119034905f6508867b21161fdc39e90cd21ae041c2598a62812f1ad40be8099012e0b1c1ad80ab06b2353410c81a5060a0e241af909712dd0d6635a817d0132025c05582d30d4617a41ac88a9042e0a4c7d093ad09b63bf41c38307062618b41c78c4686b313ec35a8389061e0d7c81e896e86a7355c0bc430f881e27544f789791fe619e405187f90d7e2c9c21493b2860b27ac50282d3081e0c14163835b1a9a06944bc8389212d06962f48293275a069412343058bfe171c30486051e2625e44ff89ef05330f2c7f9875f0ff105f6169835b250a0a6418789eb140a25e42ff817d060a4d9a0bec299061e0d6c942897913d605f4169430f86b64a14169835f139225bc27b936702fb05f48028389014632242158be682fb0d6c8cc817b02fa43a490583890ce10a661ad928505a60b1c187835f139225bc14c84f726cd0a661ad928508aa0a64802838920790c3e21c835b250a0b4c4f58a0512f2103c18789f90712028c5cb86bf09f619e44f742998bd22f440bd8cab053241a2187c9eb140a17fc169835b250a25e4182c6bd27c21fe2169cf2b13c50b1e42f835f10710b0e5bb8e4c8563210c347427393a6280a11fcb251d661a2a119cedd0fae25e2118c7490ff218fa0bac41306be054432187e50fe650e43a586370f2504de6d18c91030a350208dc353070d020e6cf80831ae5044e0bc817d01df03440cf40e58a020032061c38117d502462088512811f03bc832408b895a0c72039c04500e6320c045808f06b230c2047c08b011e01cc641804518ae309c1a685710121022e0458c7f009e3b440398c8302e230c40618ca2811f01cc641808f02e230c4651882d01871474048c4851941023e0228c4518ce048c19d80731906022c63f8051009e014c02a8b3118ae20446138195032e372c0b584d9186200ac04783390cde0b44327408f8116) (ReplayFast.packedGroup 6 0x14e0298413081e2312029c0111fe61fd47a58015087246c431d80f31236418440c4051924a24f447c4049802e0054021804500a201cc024895f22f6014a024c0110cf223e49c487f90ede17fc35a8015087201241c483871cf223740b0919c80e7005c008814b0d6a012418d83f5112a014c1c483871cf23da45264053809201147228d3b0926392a028c051009e014c02a8dca802f052c00b815b09f63abc00a851b0a3e004435a8049008601140548c2700e640841c48387030a39e46a481610636511c44a4161885223e2054c8970636243a00bc051009e014c02a8dcb1d5e01d400b88ff121e13c40544017802a147c28d801700aa0ef40248043008a01cc81081851aa212046a14075802a013c02a800f08b9004e0b49386802300e403a8011009e005402a845c8023501c0d180130022005c20e81610c0e2e3a0f2c51f0755068e00a8043008a3db4075c51f18ad01d6757896d09f2238a01fc049008a00fc025d2f11cd1011e027805527ea117201fc039002a147c2908e7280730054027805508b50056028804f007e012c00a807511f5005600a804b1d5e128446e4015809600e401f8015061603ac2ee85f30092011c4748813089237ac73281a3050a18643e18e85252a21b473c8f5511dd068e2f9804700863b7c4778f550ac24592075c0eb009700e401f81a3002a08b447181e50092010c47d889f09c210f427d8e6500962442116c03f0072068c0218073009208b412084ef118a22dc44f84e109f618d40c3810d07de0c6c435837b1125090601c803f09f2068a116c01503460c2c27c880e83cb13bc49341a3802a0c2c02180730092011c0d18eaf105e23742ee81e5050a3b7c4ab88f91eaa10f43fc8e650f46129c97e41e58be6012447c8f470f863a147618f55111239e44ab41a39d5e25b2025c4ad092614747364015802a3abc4b040158026004400a8017009603aca1e4075833e12b2025c8f30092010c44f804b09f613bc48e404b92ca0124021889f1212012c440822d10b2209c45582b326fa1432025c10d09c100fe01c8075009600fc028804f002600440218045033e23cc4088c5715e2003428888e880eb00e403a40eb905a12b203ac1a3007e153a025c04b007e004c0088015002e01d4a1e80eb0fae0c2c40940eb81d6239444a8013002201144368ee5021a464c0b0919b11cd01d6075803f288a068c27e81e51212241c44b88ff0a6201d499385d70bb63bdc48741e5807e068c27e80eb0086079421f807483cb00440098161288a0114526891b02a2104c23691b10f1e1e543c087150a7221f43eb92891049068e0248043113d03ae024804509fe49ba03ac03f00ea03ac40a4075807e01d4075c54f1ff101d6414800d00ea238440c84fd0a45012e01f80130022010c02286c709fa0584338403fa88a011c02280eb03460794025824128b20a0c01f88ef1a2a239201fc043008a112c05193b5007d0a0e0248045104a205440983cb021a34d2120c1e500960904141881d1e82204a141c24103ca51140218283125a23bc051844319110a0e0f281a3008e41ea120c1e50096068ca22804712a241ec41441e5834651141bf81e512a220a40e380130022005400b851328790796027837f00a20c2c0f2819f095a204a0f2c37f0616068c02480431026227c27084ff021a20520d1c0eb1102068c1bf830b1011068e075888101d6012c404944510fa0124021886d0146112c6438c8907960904a2c803e81d70df423a40758aee15e4345866d1041012e14183fd115d00fe43781c7120d00e629e80eb0c22012400b8043008a01540398d3d1c92391c1f2803919ce068c21183bd1c8500e601c82bf01d639240248e4707ca010c03980bb008a34f4025853d0c222194381875d08a213dc227403981d639240248e4707ca010c03980bb008e37940228d3d009614f43088039273e339c0158121007e113c281877503ce0794376806d1b9a48cc11a8c16807f012472383e5008601cc05d861100ea00fc3bb84f708a100fe0228d3d024200ac0238de5007e164472841a38176113c3ba86ed030e48cc6b98169182d01d64248dcd008e37940f2802d0092391c0218073008a34f401c8075273e339a03ac0bb0242141c27b8502809714f4075861100a2012402380390026005c021804500aa01cc47c85e725022e8c7cc810510920efc65f8d3d1c9237947238ce71b9a390c05d83e501c204840d181e50746012c36f85030d9a1d8c20f83b7084a01d41e78e8f129d112e02480470086112a270c04300e6012402284e08a7b03ac024804307de01ca270d3f91a910fbe72484311c8d08b6023804507dd03ae075822d27ea23e2116c0490086227c11680eb0a7a181c02888170bd218a42bb84e1288a003c9fa84fd178914f69fa896c81d708b4021807301d623ec0518b1d106503ae29e80ea8a9f010c0398051009e0124022805300aa12b40cf84fd1b962fe42188d49030e35d229ecb1d1eda010c0398051009e028c256819f09fa2a4a075c0490a7e23bc028804f008e010c022853d112a3d4c210881310da071c0758d19033e043400788e48a7b181c60e88ed06be1d143f2864311ce501c27a88e88a27010c0398049008e37a42188dea89c33e44256c043009240ac03980451b6a06142188d48894f10c42b08dea887f028c039422d8092))) (q (q (ReplayFast.packedGroup 6 0x37242a6885c874f09943e58ecd100a007c2a792d285ef0bd417b8ddb1bb909a670b8bab03d207cc0fb8ddd1bf609a471f402d824a00f40f7802d0a3a058c0b78d71182a2a9405ac0c1016a38d41d0cfc719050be620083a109720be21d0c3a10a3638d41f986891c7d0e860a384d109461a2471883e91c7d0be6698859519c610041d385bd1b2a0be42ca84a31c62123c090803d063e00b42008ba917562e944a28689053e38fc1de81f107421b44653847f09161d841e8855f0ac249da2dec1b10086059412243a7893a10040bc851d0d660ef41d384e304dd12e60d88401175647e425283b302f2039c78790870972223a2cac401076636545d581070b2a05040c08d7101d212e4082866f0d1a2d842d6cd8301251656671840107663654091803d05f22eac2c986891c7e37bc343824d077a193c381818110ca38ac6b882bf151a0d3c67d459399c606c470b804d225a2e1217cc0c5016e38d417c8c82876714747f242678862492c64140ed876615341008bab01ce03a4076918f04ce099433843b387ea0ecc9b2458f818a0f9496b91190862320a096c12d00560fc44ac458d883e49722c5c4ed09f22bda2c4c6111c09011610080448ae710142908fe48ae3147c7e345698be617d456b42fd8af20bf20ccc32703320e6a2b2c47900490dde05182870bea110c1bb87c30e461da4793907e882f0a4c10b938e882b105420b86ca8abb3abc4b5455986da4a8a2aaceaf1571150e0518c78890f4354121ca7104850fe65288a750c0e15c48c984ed14cd0fde238938b0021090e61e91bd08ba050c29641d18906019c225405f8fae183c3508555149a0744121933500be19b441a8585208e40d445090391f360b8c2ac405f8c1e090c8c98555149a1b1402f83f71f8211641fc8ed1033e45144a9813d1cda39742438cea87f3018c0688fb918350fde056858704ca150c318405f8c1e090c8c993350aaa29340e886c50d861f5c02f80ad0b0e14fc132863123d60fe401c850309a230f4349405f9f8211642b483f7023e04747ae801900be35e40558bc287ef07446da911904ea306c1fb856e84871f5c30786c30d8a155452681d10aca4adc35082430cda35642c29047206a22f413a868b1312147462b42439d5e15942b9865d0cde1574121852f050115ce81a841f1d521a8445e90350d8a1b0c2c48c1b0a36244c347845d281e30f4067857318ad162688c8c57108e4e0a2b9c0f70c9e0b8c8ff82448acb1594757857189e629aa2b2c6a704dd15562aa8eaf0ac915a67e08a728aab155430793350ad215b67578a628ad3183c99a919309ee29822b2c5550aba4adc137455d94c613bc52f45558a62183c3eb85550aba1974337866b0aca464c121ce87048613c45058729139a119c03d4243942227541218a668acb13e4535455d891e14c42ae86a1117a08fc2b283cb1a9215a48c9810d141915a6247855d047e1a8445e83cb1a9204342768a0a8acb282452b919314aa15944e482430cc6199c52e8f9914b1159648c84ef14b915562b2850f0ad215c42aa8b788acb143c2b487d70d423f0422c85650cde15b42b8c4f714b915b6247855d0fb20f2c2bb8e6507ba2c945ea4565891e157445e823f0ac915a6247855d0fae1a8433588bd047e4fd47e084590acb353c73283cb021a28222aac5770b0e1f6452645519d5e260c27c89808a9f0c1c4474543a3d645ca29ec66f164514e619581bd111d111e32d8104841f41fc4fb80a3088e083c8f38254873f064c7cf839e8a274f2c2964511838e150c1e587af0f623e3c36d927a8a0f166c12545038a7e161c33789130d1a128c8a38eb9066e3b02270c197073621043ab44cb974617a41c18b790b3a161c2dd439385460d741c941bf850e01b2008c011037d12b600888a4894f00445a2424b8022092a250c011178d02260088088890700442c7447580221e5a230c0110b19114600884ca8897004446344458022223221fc01109050a560088294885300442f041ad802206b21c2c01107090a3e008828e884b0044551441f802241a2205c01120310ff60088b92847b004411e43f5802221a202bc01100ad00de008803687ab00445bf43cf8022226a1dfc0110b590eae0088f8c861700442aa42ed80223a5a141c01110e5093e0088e768483004472b422d8022316a0ddc011037507960088da6834700446d0416180223532079c0111a8903ae0088d3e8153004412740798022334a03ac011126501ce0088c5c80d70044605405580222fca029c01117c101460088b74809f00444454047802224fa022c01117bd010e00887c8807f004447540258022009201cc01100d500562f980788023004401c8047002a243c02784f900a1005603a8038802300e400880150086011407580110086011401f81cc8097012c739404f807200440f280148093436474840178c02095c1c78fbe80233abc00b801102b60bb2008c011002e510c4584011802e052c0088015009e01540248eaf00e643747c487fd1eaa014c1ea846080e7052c008831b10bd014e008895706c22152024c0490022052c18d4049802e24642224017802e011e0238014802f005c00a8043008a01240298073121d014e2778015008601140298073a7ee2482029c14b002223fc0ad80a880a300442058634809301240ad814b0022014402984ef11cd) (ReplayFast.packedGroup 6 0x3a1c0958a9f15b62b0c4d48a6715ee2bcc20780a30796180c10884371f1e16da095c607171213b425b8ab111c22a12093c575253215ba092c66f108642ca091c4d9127100fe01f86308237103c59d4113995e397c1f18e6681fb19f45fa40f99de20874127831881cf11dc1d840dd908e4fec06e40e18c9a1a3206fc66f03a1031e1ae84e0818b1a745a940b78d460fda04cd39d013102d60fc8a8a81271a942f7407181822af2026c6a3051d01060ab8024807b145c32683f50d1900be6248cd8805b00bc71c802d01cd00be01d80711b2a02dc28780411a6200b46718121005600f404981811ae238ac71e802f15ca38d403680b5009a0e543718e170eee12240a38e2d08020be43448dc91c7e080c1ed906b08563052026c0711b2a010469881811ae200bc71a804d1c7902d60f381f303da377470b83231b9101c6099803a809b0f941f983eb1c6238fc71684a3223900ee0268e35008234c40168ce3024200ac01d8d95012606040628d711c7a38ac572806d016a3ae424784a31c620f940388853194e1c0c17a8865057e30f45b0407183ea07cc0388e3e816b01046988d95012606047fd8d7080e31a2470b403b9c7a2e7c0168ce3091238b42008fe5091e013471a80411a620384090802b1fe238c41f2803b079a2434386807101bd00ee0268e351fe238c41f2802d19c6122471684011fca127424780411a6202d41338165182a00ec6e485bd0b2500ee1f28e2b05ea10045d5803b0d121a1c10182e3114100ee0208d31005a338c0908e1701be0bdc01d8c82816b0514016811280e30104698802d19c60484015803d00861a240368e3f018e0fcc431404d880a01346b880411a62061c1d0404da2f600be0209271012500b607c802d1c6a036409e922d1c7900b607c80411a6204ac6b8802d0196061c641402d805a320c0958d710082061c698402d805e04ac6b88439005a03e471e851d02de219c60a8e2d183601c406083eb23e212dc37680f90a3a05bc60a8029027a0104698803d02161b7c0f18f91100e00e403684090c4900be08d8e3907e23054060842b025635c490c80411a6200f401481270dde1b8c6b880f9008234c40c38c8321d238ac4a68275009a01b2016c1231c5a00b42408e38805b00b42628063035603e2016c0f902c635c40918e2d005e0104698803d175605bc60a842d1c7a14742b180fd016a385c0169219024a372437786e3008a07cc03641338a3a38f2091cbab01f2048c71e816f093a4bd401092d30cde2cbc58f83f50489048e0918e3c8257058c07c412381f2058c6b8811b182a00a40208d311c72049c01e8187190638ac09581330a3e048c71a90e9129a1bbc060827500da01343714133847603e2095c3e107e215c471a412380e2147c90d8e34823705bc07c40fd87da0f8c71c84a31c6103e60208d311b2a03e407e8e39008234c46ca8123007a03a40b48c15017a024c715927115ca38d403683f108560e5470b914d20a2372207ecd95008234c407c80fd1c5a38f408d851b1c6a05a43d08305025619bc0208d3117562c7c597911d1b9238c41f28594825738f4074804109f622149fd809281fb36540208d3101fa38f408d851b1c6a108c1f58d95016e01046988123007a30540bd80931c562b9403683951c2e2cd471f81f51791046e0a08e3d008234c46ca8123007a2eac0958e35018a046c325849d09a2219c1f083fb081238b47188e3f0d1a00bc1d1842301da37240f887530771046e5d5811b0266385a08dc12b1c6a046c0a080411a623654091803d175604d4268886707f610247168e311c7e2c7c017842303ee19bc2c78304826b36540a080411a622eac26481811ae205a4182866f072a2c7c2d68dfa8257050471e80411a6236545d5840509a21274099812b25a603a407c412b828204aa08dc1411c7a36545d585151c6a1014268849d023604ce40f807c823705046ca85151c6a046c182812b8cde00dc5b0411b808234c46ca80fd82d203e60c08d7081db207c8a64041808238f2026c1e71bb90106026811b1c2e09346b880f90a3a129458891e919c604ac7f88e31008247dc71a80ed01fa04cc60a40ed9c2e07a40f981f703de037c6ee8dfb1c7e37240768e2c81fb09ac6e88e2c81f3013409a80fd182a030407c8e3481fb01340b780fc81f3147c07c407780ee4e0209ace39009a04d460a816f01cd04d61348e31095e04d2134c24d1ae200a408d8e171c7209a44a186ef16d909a608d8e1707a2037c9b2411b809a2eac3e6864d1c5610cc88183091a5248d427f811a849b01348fc816301fb38e4073c48519c501360268e3101ce03f409ad03924164d9207ec04d1c620fec073922323d101366ca804d23f235c407e8e17030647a46418e2b0032234c098c39500d903f607380fc809b039c9058e3907ce365402080e7016e013407ed1031c5501369b2804d01bf385c0f78134809b38e467193651c2e00ac6ca81310dca1d0438180df009a442c34940df81fa0ca406f82f5023d04d61348dc881cf04d407384a512a64d9209ac13517561f3407384a51c7212bc71883e700823654098848f016e4d9433784c30f121a143368e3f129209346e4413581ce12947ef8e2b247248a49b240b7817a02dc60a91191905039e09a80e709562eac16b811687a304d40738bab03d207dc0f78ddd1c7e)) (q (ReplayFast.packedGroup 6 0x3c0c1c5829700a209ba029c0ed00a6056c074866f0c0e2e8c15e847b075e2e3a029c2ad0cde1a9449d864f00a601ac23980751eda021c32b861d0d1501d603a866f055a1a9408180df0992127c14a853f07160e9c1978a8881bf42b41c5829701bd03b6156837881d702e450040898d4a24e415683571e06153c0d7815700a9004e0098073866e040c459401380e60cd4009859d0d2501ce00982ad0cde1a94039805300d624ec32784730d4a055c345841d166d01ce0398f6d01d6004c8b9843e80e703ac156866f0d4a1414039864e80270ab433786a500263bcc76b81470112080c0758f0d21961a243279371101a3c0c1ab8bb304fa0e2c361911101c3195c282403783fa07e41754013828219bc01b82ad20ce086c00940dd840e216a064c32b065a00e205dcce705923732054c3cf0c61029e4de80a315ad025688c82788097086c05383570c9a024c87a82b3050603447578095251a15642f6804b02863b448de868b22f64d3c0c88427283e044473040958436029c1ab82b321ea024c04a81430a95025628b809501c1029e0b28092812b081405440938126056c1414093812600fc10d9387233e091404a804b805a012c03640958d4a0b54344868713ea0d5c327814b08ca02548bd80ed02fd025621381e1153a2a0c840845f156d024e10d919f048a024c16a8357012a058c739848519dd02568cf824501261ae40bf40938126025429140938436024c28b835702b609ba04ac0950d2609148cf821b014e03644ae82d502860d5c01c83ff02c6409a053c21b270e149c22c409584364e1c22c824504364e1c2938407040a1632025c38f1c4900fe65486c2806b04fc97c401d806a1fe47aa801d15cd00d65908f850ee22c2c75e8ab0803b3fcc3244005800a133401f801d0a42107c2ce8630803b00fc00284cd099e00d49fa83c3001e184400e81cd0c621a0c34485870b3a0f3c16f804b012a05b41a680dc812b1a2416f8683125215dc25d8c57019205dc4e8865b06d20b64327846508f6008c04a831905e6076a04ac387012a0fe40f98db703c6029c3df86390cca2b32053ca3109da287a04ac4f909de12dc5a58a7a809700fc0078005003a0734318868905be1a0c1e18929099e0f3c2ce85870a5232dc4668035269e501c75980e70096138c32c8479012a04e41c54095863202ec01281db012a029a05dc01b03a602c462b404b89b201e4478905e803b00fc00e8004807f001426784cd085100765b08fcd0d1200fa002d3f5009603fc198833301d614b485682f5006a003c28786110a920f3c49586310b7e05248818307220a0b3c00e813509c625340b2816702b6002c05d9365074a252408d8ce119ba30b466d8cc30862001200ec04b03d2003c00e84210a1900769fa804b01fe0cc419980eb0a920f3c0a491050c6216fc8568035078600742f48260803b003c35a87d7003a04aa0a4c1e9001e2e8c286804b01fe0cc419980eb0a920f3c2e0844b0c9a14b49fa81e9088216fc49590ad006a003c2878611026a491c271800b063a492c0b281671e1629fc9b283a50176046c6708cdd195a336c65d8bef19be07c4172411b890a34bc6408dc71c5e38dc719812103e22b3a05dc0bb090a2ff45f740bb990202ec71940ff8d26098c2968fe905be1a4c131852d0872161c2bb81e9009642b49fa800f01fe143435a801d02662a7c5618af702362b6a07fc6930b3a098c29680eb1fd2188430d84570096166c60685170786501c0ff814905e203fc18c821d0712056c62b421d83a609c459b841b083200920a4c14903ca14da0fbc485279d07a602585230a4e115c22a804f0475012e01a81e90a464d6422a84570a4e012c304819b079e0a543499371088a2e2c13e93810032041481341e9809607a40fb84fd1ea6132a0fbc00f0a1a087453883c316f2167420f81f70a5908763378335066e03ac10e41e98d26166c2ce841f001e012c29686930c4207a4a0383c303ef2d740f2838683d31a4c2ce85870b761432025c1f708aa115c11e84450096149c01a9359001e468c7e2824d0716093c24081e884cf1a6433d883a849f34cc64281851b2d093601a93f5001e1ad427e801d049a13b41408a3113522b0c1db8e7b014630ea126c4b7143e2ab44f18b7b153d08f634981f7001e3fa430d804b07863f145d8919317460e0c5b0834d06962cdc74085c2809707dc22a804b04770934349404b83ee147c7b6845708aa08f49fa800f0816050c5c58043015a4eac1ee84dd047612dc8d1804a83ef14b40fb824f0d262a3c318424f849e14b20fbc52d03ee098e349824f8b3609362ce841e843b14b40a18549089507de29681430dfe15241e74035806a377a0f4cc8b1a7100d601a84cf099a146c0f4404587de323a01ac8c1006a16440fb83bb043a01140e68528847713b427c858b15b62bec4d48ac3177228c2022c0350a4201149ff421d8a4e1a4c101841e83ef4bd41de83ff0a450736007851b0ae607348f78276839b003c266851b08ae15cc1e1821d02ee098c0fb861f0399087622b84cd078607dc222868713a107de28d84cf001e133421485731a1504e63048b7902720f3a0f9cadb03df13b425b41e988524ffa0f1caf709da2ac20e8ceaf15b506ae2cb841e82f715e410441358a5a16fc0b184e2826713fc27687d7096e11b4868852a8257) (ReplayFast.packedGroup 6 0xbc42b889c70cc6162c527857305e2198c2b18a530bfe19ec48086b70b4e177c3fc8a4b0ede160c9d18bf70b95162e2b18a53208a0bc22b8c5750ac6294c52185ff0cf60bc42c58571149d162e2ba85730ac6294c52185ff05e23b0c3fa86d50e8a45dc525457585e20d6c2778a4709ea2924005856305e213bc52382f5011e12dc1c3857f27a115ce2b18a53148617fc33d82f505e215442b48a4f0bb64a543fc87a30ae613d42778a49148e023c25b846700164b7433785770d1612ec62645738ac6294c17885718bb61984319456985e200142b2c4f51491158e2b185651491158e2b18005149d159627a82f08ac70bc42b184ef148d158e30884f51492276c27e8ff90a4e1544143806d084f035c89d427783963caa130d0f520aa0da42f58050827b0db401640c186aa13e4550405784c20ef2029c053033a3ae2029c16f228a011c266813d02e2015c32586510cb2111c222805315d9015e8a28171099a04f4060864d0ca6015c54084468183451428e816302e204f400280c104ee1b0a060c51d0a42143c2138e6f18422f6c6bd842b01821abc90c8e750dea0fcc37d44278a3a133429084271c9e158c1c44427899a06b42138bdb0d5d158e02581ad1d2115862898aab09f20fba0a3c16b027e2d4201cc409028e00e2054c0a9079e403c34944758d1e11d434544838cde120c812868e8abf1a8c2b280108ab7132430c43ab89ae0eaa169ceaf05a50076757801c814f3abc05341339d5e04ca2acceaf0ad1153e75787ac87f33abc1fc400b9d5e002a163ceaf058d152e7578b3e8a933abc59e45379d5e156a295ceaf185d149675787588a2b3abc2e745139d5e2452283ceaf26fd1416757936683733abc0dc41a19d5e068227fceaf1bf113867578b4e89bb3abca0c44cf9d5e39ea264ceaf25d1130e7578cc089733abc74344b39d5e2bf2257ceaf124512ae757891e894b3abc58944a39d5e259a24fceaf110d122e7578882890f3abc46d447f9d5e284223dceaf146111ce7578a2c88bf3abc4d4445d9d5e26e222dceaf12f1115e75789a488ab3abc485444b9d5e2972220ceaf157d10fe75789ea88733abc58344319d5e2bba214ceaf126910767578930881b3abc4ea440b9d5e22b2203ceaf14cd10167578af687ff3abc50143fb9d5e28d21fbceaf13f10fd67578b0287df3abc58443ed9d5e289a1f5ceaf14810f9e7578a6a87cb3abc56f43e39d5e2aa21f0ceaf15950f6e75789b087a33abc56843cd9d5e267a1e1ceaf13790f067578ae6877b3abc57543b99d5e29da1d7ceaf162d0e9e7578ae887473abc58743a19d5e2b521caceaf13750de67578ad686d73abc58c43599d5e29d21abceaf15850d567578afa86a73abc57c434b9d5e2c521a1ceaf13890cd67578a0486673abc4f7432d9d5e27ca194ceaf13fd0c8e7578a84863b3abc55a431b9d5e264a17cceaf153d0bde7578a1e85e73abc4f142f19d5e2942177ceaf15610b9e75788d685cb3abc57942d99d5e26ca16bceaf15990b567578aac85a33abc4fe42cf9d5e2b8a164ceaf14dd0af661e8a7108b50aee05f8fa6804b0aec01242b59d5e255214bc15b06a90a5615590b324164bfc780428fa206482c8594283865e0a0c1b990b285070a0c173872c85070cbc1b9888e85030ad498d4279a56e131c27f93db278a0a04141913704f205bc654428389fe131c29180d9278a1172140c4ff0a4603649e2817108ba09e629183ff03e109de65480d7026900de155895b065600dc859920b063109c67e290e90a59062e3c887950ede1c5483b818b08720644296426fa4e2492c296426b82b6036a134c6a308e2023c27d8f0701ea4a9c26388c909660f0417881f084c7055c83342619d5e043452040fb864e03ea127c67b2199093616885168497119c33280c48237140408d4241854a071c2fe8f34847b065c09c423b8d06213210ec6a30cde256c494916c840b309c802840c82f719dc0bd40278886009a101c2a3068507f61ae839a83f31a6c08841f79c46121466b41f39cde108c73041f183ee250472f41e98282144a0f1c5790dd1057e0c983270735022e155901b1cf2075c045815e83c30dcc01641d99e4a3e548d841cd8cd2407a0e5c95b011d06be93a852c82db047408f80650042007c0ec812682930f2c0518c8681eb196415a80f5048104e6152846d02a242ec3878ea4826b183c84c8008811f12cc007808e8257032c9259078811f13ec8cc808f23be14947a8405f80be154208dd2a7016d0446152846d0fb6500423692f681ff4bac1a940ed88260f2c7ac91b081d30fc493940df83961b4206ec0a314b5021e4ad853c80eb1fe4796406b8b8a1742034c06b010e01a49fa8a3880d728cc0348005147101a67578069147a01ac03a8a2f09fa28cc043c4f5147501d60348a3d0c2201d451989db010e0d6448c8486810f13bc51d40759d5e13ac51d406b80d628cc0348a3d13b63fe4293897f033a0a1c564806c80d701a43c38a3c80d33abc51d806909de28ba034c0690296079418d8a0e80d307945078069146619848cc8a25145617fc33c94230bc6286a034c4f71435014e034806105de00e41ea8cb080a3004c02892bf0026014465b8f0300a642b45d94053802618c42cd86891166040c1254051855a3a8c07681030a0e014c0ad82ad01ba0dac00985c11f56)))) (q (q (q (ReplayFast.packedGroup 6 0x5140ce8ec10a3a14840014031808e00ac28e80310095011e1b6802b099a00ec28e819d009e20aa01dc689005600c40158521007618c428e816d06624f4a01dc02b099a107a018c0d7040e011a015d1751b121a240a28f910c6200ac077819f242a02cc018866f00da0c4401d825100d60cbc3908e491ca2305c69e83f303ea00a40d38a1d02121cca01dc1451f2200c433782bf0d1200ac0d381451f22485491a80ef00da05145dd8e51182e323c03780eb0e5e1bbc62f8701053219c469e816310ca339a018c145033e03bc7c8802b187a1a1c01880b5007632a436240b5845a465201dc03b00161424727406180120f8a01fc3cb074100ae015803b00623622015c1450056067a001cded194635546778e750f3239bc73481eb0242000a015c02b065e018c06b80d10d12018401f93d30d420d6c05a82e3048902d624e8d88807f0d6c01f887b0765018606b80d10cde0d6c403838707161a944429083055a08840b1884702ae2364030827d016a0eb46fa406186b632a2015c02b228a035c036402b850a1a244038145228a018c0688c3d0d0e0c0418380610d4a36244a28447005501861ad800b19524eb41c486a101c21b0a015c043100e0c440368cef1cea328c0cf81f50056018406c80d1086639bc6108d5507e601bc09082ba84b70b4c1ae82768497059c016415d82ba2352124c009005902ee05d802c844716147a4421f843e088c2af4243801250e2115c1c5024d07be1be8134836f310c4e08c4a82f73c3c856908681830f9c2188f8b07b5024e3f787fd1d3d02260a58661206d015610d86a5127202240db805480e3193443090db007a44dc28b84250609005614d8fc2801300241158cf0801307bc004800502d90026004822b06c613e45d04009800a07bc1ad801520120024038835b03de212c115908302ae1a943378073125e001427784a10182052427c93d908ce285c2f989b480e307bc1ad900921064ae403986a9045605a43ce809309de0a14136817a8013002400a822b03de0d6c42590092106055c038400983de0d6c00a900921064ae403980050d5208ac0b4824305c21e7443a84ef00120a140bdc29104ca030423084f927b22a6c0bd8a9884870d6c0f782ad05d640248418157045601c6250850c802b0d6c0f78073055a19bc11586a500e200541219011265a1f9c0ab832f21560a04253850c8487086c0f74071855a01c49a241938b2e0eec6e94071a196058c87a401583de0ab400286a904561a941ad90670f3a098c9a284ef119624e419790cb2156030427c93d902d2119437984a11532262c46184b7050e4fbc049853d0cf21fe43fb926718fa261c00a8b210f0204dc45f8f9f00e1042e0c9810b031108ae0f7835b01e5021e35188cb010d07be1af82dc839b119c33c81cc835f14bc1254173898e09e412f4153895a3f620a4c4f9096d04d68378ba302a604d47c9945902e607bc56c89a715ea0f2c05186c7035e43a428f8148835f08ac59281ae845732646d487c1200a08aa0b9c153026a07bc5604153826a054ca2c8f93026a13bc1d083a7072a0d2c1ac84130c563e74a004149934e2b040a480a32072322464284231539052656c89a71582052457a416582ca0b6a09ad459001a09c409a8083184e516412d90d321b60b7a09ac6c5033a05cc0b3813482e70674a2c800d0d8e147c36285c90b7209c435086711446469c00f81732276090c1234173a8b200341388671234e007c3508a23033a1b1c28f86c502e644ec2e485b90492090e44e81a6826b059409a8ca883df13f4363419b82da434484f8c3d015e3b44613818ba02e4f9c80a416d82a603b40068f5302da05e6a089031227505b6032815304d63d4c076836d005a0d8c0d4821b001a01b4143816d0cde2214808868f075221d40f8416d92ea13c44b8415380ca09ac9ec406580ca03b6263856480cb05e47a9824302da40140a990d11eba0d341a7814b04d601941d083ed06ae0c8c006846d082213543c787950e7a1c5486b8ea5087e06444c7866f110a1e7429690250d163184809406580ca0e5422f831b0bea11b4209843d09aa03b43c8853b08b901960518065143a0d4c08690810af90196051800d031611ec267854b05f2019421e9411187d062e051846d0826062c26a417984d607bc0e8416d82f2419a032c6a1186631e48818963023a1b0434988c900ce01940b6859e82f3090c8688f5304d60ab41a4817913b628741d383530ac60ffc96a8b7b074505e632685170d1630f453891bd07aa066c0bc4243a8b23d4c8688f930ac6003436285c9213e4324326851704861a2a2b1c563074d159613c8a448ac728741ca83a10a220d2a028c36900a10bc62bb8faa85bb13e413bc2770ad2293a13bc2f10cc2158c5298277096e290c33c85f30bb618cc2778a4705ba281c2b284770ae2293494d8f2b04ee12dc2b18a5305e2198433c85f30bb618cc1ad84ef148e1a8c16e8a07119614f41c4916c8ae3192c25b856314a63fcc3fb87810ba6412c5cc456585e213bc52386a305ba281c49c82f10cc2158c5298277096e19e42f985db0ae509de2b18a5305e20b7450384f509de2924523895b138e4fbc3fa86d504ee349a16ec2f10aca0bd45218571149a158c5298f550ff23e143fb82f109de291c04784b707960b7479945739e5618ca2b8ca430aea) (ReplayFast.packedGroup 6 0x18a029c053147e4344032c35907420e9c031814b00a628fc032839500d60d4c186846d08264a6ca00834b0f2219f43c6836b0c1e0e0410b85fa80d701941ca83590742014c51f87d70d460e9c031814b00a628fc1b586790bfe373c1ff92b302460582032c35907420e9c031814b00a628fc03880a30c0608441b58fad06a6019421c81971d8e3b2438882c71e321c7c035825d08ee182c1154065874e0e841ac8fad06a601c41b5806304a2401405184fd209a35b41a583df1ed5018e0298a3f074e018c1b58065087207bc09a835907020e541d080db1f5a0d4a032c06306d601941a5806f07fe0e841d383cb0cfa014c51f8467097a19a4790877f21a246bc1ac406f80ca018c1b5806b874e014c51f871f097a11941a583a105e2125a032c06507420ffc031836b00a628fc3eb90bf072a0d647e8806b0e910196031836b09ce0d4c0298a3f0c161c7c0618db908ee0e541ac82110742049c0518603038a09743958f8f00c9018e1d08053147e0e9c0378071072a018c0e281d7173a0d2a031c06f06b217fc1d386790d6e1fd403183a70bfe19e435b87f51e9601bc1ac87f70f023a6c038839500ee01f4a0083530d46014c51f807f855624e41978465176a0c6203ec053147e0e9c2da8fa507fe0aac233849b020e0f6203bc053147e0e9c1e283cb1cf20d2a038c3590bfe0e9c33c86b70fea3a6c35a8053147e09447e880a307120ffc5fd87de80df1ad40298049147d018e5db83fe80a70bd4031805306d501ae3b780659ac20c72029c053009d018e17a806506b2018c5e04065874e019435a82f51122420c1a9814b08ce1a043c683a080cb0e9c1ff90d70e7a2f02031ca1d074e0e8439e8f75038a1e04086868108ce3f840d7849b06960e8c1e286ac80a70e841d38a1d00a60d4c27e9193209a183c2b140538826019434d810d0d020d640888bd92801013e21c84f3063901161f480de808730d465c403f808a41bc5d1803f00da436c0278427008608148698082809f41bc5d1803f00da436c89b8045026a134201fc03f008a41bc5d18997007e2e8c022906f026a013c56e89a30146065c6cf90e9191d013e1438045007e41bc22b813509ea2682021c0cd227500fe0318f93008a0034037804f20de2e8c09a86a126ba00fc0168043001619bc10e89290232345450e4043807e04d4022935d0d8a172414b403f80863e4c0228b25001a01bc5d18053007e391a029cba30d8a013c0378045001a3e4c592806b06b604d49ae80530b8e0bfc7238a1d079608744f48197018e367c18f9235249208ba035c06b14b501be7c98ba3008a018c0068ea100a5018e02984bd1c99014e027804520de2e8c7c9813500a62c04006806323ba0f7c1ee8eb300461a4c967913718bd018e7238045026a3e4c5d1805316020034563804f20de028c7268c8f09261f0469e4053826a014c1f083cb1c8e01145d1813508721b142dc8f9307be0f747598193096615e47284053808a3e4c35080631d66014a031c4f900c601ae1e58e4680c704d453e405387be2c9460c8e7f00421a4c03e81f0809f0114027800d026a014c8378f93135a266403187e307961ebc7c785411319018e2bb85791e9226aa029c045009e00348378f9300a601ac03185770af23d2427a82d880d713d422e406388862cec61c87e280a741bc0218551008a013c0068f930d42266c02989730cde42b411f868f166601768008e4680a719f429883cd0bb6119c5b4404fa0de2e8c1ca8135135e13dc4c8404b87ca0f8428883f4806300c4016404787ea3e1c1fd4045a6c204d467840438d8a04d41b6907121c2010c82180d702c9010e36285c906da0d4484f8ba321a241bc03886c520de17245d1819b05bd00f68b690ad025e24a2018c02906b600d401e8d9f072238740218169006201149c2823500b901160aa80452232309a021c03d06b6010c0bf4045810e4052021c03d1b3e305c05e83911c3a00d433782bf005204041708dcd0086018c7fd8c8f00de0234377871921f6379442b8c26808704fc1038bbb18522e9c727403d8052058c67380d7090a0b0c727403b890a393201ac03502c600c401e803a806b367c1c88e1d008600d401d404386b6089401ec00b196900ee673802906b600ec05d82c5040208dc0e18e1d007a154c021403d86b600a401d80d3017500ee018800b00120cb401d84e707ed00ee004840d00160cb40a58135066a068485c9312806300a41ad80311c3a0e446cf803d20b900c61ad802920aa0cec673800904364a7c0c58d3d0062373405d875100fd00c6807814301a500a601d8c1700620d6c4ec8d9f00520674727850f00da02fc0018e4d0286147c724842b03be0fc437a877b08a6069c24083fd1c8500a6036803b182e02fc014803106b627646cf80031c9a050c7688a69019639241888c8f01d61bbc37586f50dda1bdc3bd8e4f008e0114025812d01d2339c06a8d3c80972eec0f681f503ce37347288de50a9a15ac75983030951011e1f8806d017e446c143842b089d00ee018835b13b2367c0018e4d02de12146734031872e3872015c44908860c8a001c00300561474727400380621a240014031808e00ac018803b070e00b428e852104b62f6c0f98401209e2a32001c047005600c401d838904a20e1c1848307033a0cac06484c50802014c663807700a6)) (q (ReplayFast.packedGroup 6 0x13640008011212a01b4005803904960002008d2350d42050c53480e9025a02ec19c86851085000603680e10072136c26c802501a61a84008835b02d603a406881010f4a052400080e70706032c10c81db056219343428319020e0094057813103ed02be06980e100720344000820d09b61a84080900502960624633870f1d360d141fc81c9014613d452b401180da1a8407085010072136426d8159024207b433781bb002208fc75483b080db056c01cc06d0072009428b937c80db03a401c802501a61a8434980af00da19cc09e80d918ad01b60708501015e00e4012869301ba3acc064895301a61a840bd8d7f027a47ac06c939b238204740598bf1062631bc226811327d201b45628d6b0e66094c8dc40af80720094347866f0016254c01680a982e207c201cc0d301521b143eb8039129a3f1409e4039815203ec01290ad01a6038436280af001604842809103007206dc0a392e1106e120405e8d0f1882060c67f40bd817a06140f940bd98c6060462940af94d2443409e40a981c214048d18025017a4c7c15e8c3d01523b447a9813f015e00e205ec0e10d4203a41c180bd0756040205ec2bd031500e60908039106e01be97086f309c500e62448c24804b034c99a8eb927ae00e40c580248073034407a402581a64cd475c93d702424d3c592806f027a034c99a8eb9228a03a407091470d42034405e823b024e00e4341814101f2068c20d84d7004a1aba07cc38301f22a9c6bf41f3830e35920f7c3db01460f820f0c7f90f461e741b6900903de0b9422f935503c107be15984670cf2419c0a586bb0f1a1fd47a591b108220c8a0f6c00b0059036606c81fe83d3302491b8c6883cf1b5428541d58cc2090a0dfc25102ba06fa0e4c05f04ed0676351819c80831a943378847055a193c30690410ade0eb40ea8040812b072404a90a882f30bdc19082f281db03b4002804727a613f40f38179063e0034347865d008e07a427c8a1683d30c844f6935b1399079e18f800d0d1e19b432e804709de079c2b682c9081a2dec23f41e783ce0c8475d833283cf05441f6834326224c4a0bcc32d064211ea023c611008d0576308817880cb1844032402382ba008a054c0a9004501460288022802b005401141e184c2008a0b9c61102e505b6308816c83bf18443f841d38506008a0e7c6110569072e30881e8816302c401140138026008a002c0050045070e26580228377140c01141a7882e008a0d1cb8f0045003e00780228343184447b419f8c224f2a0cecb650045066e308854a831f18442a4418b963a008a0bfccb7004505be308846282cb18447cb41558c22141a0a4d3a10045051693c8022827b4afc011412f8c224212096c5eb004504ae1e98022824f0f3c01141238a7e008a090c2ed00450466a038022822f45dc0114111a75e008a080c8a9004503ee210802281eb46ac01140ef8dba008a075c8c1004503a65d1802281cf1cd401140ad815a008a070cf6d0045037e2c8802281bb161c01140d98c42008a06ac6090045034e303802281a317a401140cd8bca008a065c59d004503262cd8022818f184414e40bf8526008a05ec629004502ee3188022804b0ae40124047808e05b405d836d04920c6c27983da81770dfc1b6804720aa430474986c50c1e02f405d845b09d625d205ec60f026a09241ed40bb8c1e008c0cb84e712fa1e6c22f404782da011a025c4430869011e05d86c30b72413401f837d00461e1c143806b07c20fec02383f50146012c3f481bb096502ee01f837d0046094405d828700da436c7c886730352045a023c3fb07ee0c8415083f5008e15e42bb8c23096502ee05d888509b233c205dc251004606fc01f8ae506fa436c7a88f91069a00b44308d2d226e45246da802313ce002419084fe816b19a407d40b1800a33c2045c35d15fd01561b38054810f0a3c2bf407d8cde022a03dd3430a9d01e600481a080e70da4039407781ea0e12038c0090cbd00e6105803880df1064073404f854201ea011c52500e20794011804f09f2293a011c02300f1019635183731272023411988f68047008c043804f0012209c27c81e113c1008e03b806500de05b403c807d14ca0efc06d84fd004641341ef8a4d14b60f2c7fc90050aa2037464b407d80f201bc032813500ee01f405883bf09fa008c8268ff907be26dc7b4899c8163119c0278661134e0e04a02407d80ca01f40a580db00e101f603c846700de013c330807d1582028c301800926161d243a58f890ede1c4c3f7818f0d5600b42d185a706e610dc4f8849517e901f6128807900ca01dc1df84fd0046006c82683df016201f45418547155d01e603b8149009d00f6155866f0d4600f47d58939065e42b41c486b108ee0c6420481cf03a609d420f807918ad023e00481e0811b0cbc14a4087956e01f627c804e80ef013c032826927b101c69ec804e80df13bc027406b801204f2032c7a7009d018e44281a308ca504a029c35d200d013e027835309da0c72027c05300c613ec027406380a60e84031808f087211642958e6e80c7014c783815b0296014c4ad83ff00c60dac1d085ff06b20a8c0058b0c80c7014c03184390396023c0f7809880c70e8418e81970a1e014c2808471087611646d6812b193a028c7fc839480a7018c0a583a70742014c1b58065127a0d4a032c06502b6) (ReplayFast.packedGroup 6 0x104c031827680df17fc191406385ea1fdc3fa873d1e96435c8d8941b05e500fe01f84b708da1fdc39e82f70cf60c8c3c680050296014c86b82f280a71fd474d87f90f461fdc17b867b06e643d413b82a500b606bc794927d05aa08348be403f8fea3d2c3fb873d0ff21dbc17b867b098e018c17990cd0646104c01f83c5086e061c7b3403f85ee19ec029827706da1fdc39e90cd020e1fd434c84b508ca4fcc01f8ba480c71fd419184691e96134c17b867b08261e3403184e080c302b4177405b86b60cec004825b00c2016c17b806f0bda07049768be903260bbc09d831b273206b4081833705d101be17b92950ff21e8c590867b06761ad426482d504124b742a28285063606c410b8245048e0e1c88c885080b7002403082f7252a1ff43ad87fb0db21fd43fb867b054a0cec12d866f0aee3a2c16a852f0cca06bc96184b705f21a2c13484bb00b5018619d825b0cde00241ad90ab065e06c40e084c905aa307c2a285b30f3d016e2bb866f00c2065c3468519063e184c87c405984ee054485c93130645012e0048cf1000a05b42aa85f30d7a1fdc3fa8f4b007e0acc833814b00873d9c191403f9e960cec234848705ce1a6c17b867b007e052c26a85b104ce0d94179874f0f3a0b5433287d3054e0aa420a403f85ee19ec10d84690d364044833803f053e19a402c889905aa2d34177403f89da0bca01dc157044e06d2015c02b02a900e617a8018806f0f8c7418a1880670004023805b006e11c408d85011a36137c334814b0066112422183230bb640ea01bc001008e016c01b81550cc200e423385a5003100e655d84b6806f0004224844309ea0c8a019cd1b054605540e78669279100961ad80f30015007e3d585f68037006c0ad80030a3a006c0b184d909fa1a8c0b3802d0016007c0928386803f00ec673401b8006147400f801b03e2007c20f800309f63bb400d851d0a3e13f4905817101e600b4019800b006e0e1a00fc0030a3a007c01280a901e607b2012c01f0006147427e90ad004900ce33891191836017425b40259702390c2408e4c803f000c28e806f08063d2200dd04f20b2138a001c025000600140b9800d078e11d4291400382c2006c0798025003e002c0198003055d00ce00d80f3004a007c0058521215a20aa00fc02d003700940b0801b2702007c0b39199234e09ea012c11502c2006c01280ab019e14a2012c81102c2007c96585268007000c2914019804a006467840258072006401280b3008e00fc0198043139e072402589c88087346c00485db012e1f5c27a8976806702cc0128019007e00cc2bb80091a4e1fbc3ad87e51d6e1fb43d180470bb6010c038805b252e0e747e581970d9244c4072868b0cda13e47ea4071808e4d2c30c81c90b5e3e92021c0330aee184c3eb9227008e0a1c0e485db0cc640ec0048d270fde1d6c038800d01ca11c4021407180121a2c32580430a021a4c237831f03060e6a021c14b09bd00ce01980091a4e1f9475b87ed0f46011c2ed81c91f4a16bc30a87d71f9500fe00c802509f213d450c4039811e009200cc0b3004a011c350817313b6092401c93d3003219bc126868b0d1e24a4327831f041600fc2968483019e03dc62b403f801206441cd87570daa01c40d58068803302cc012803913b605cc00480ed003206441cd87570daa075200cc52d007e092400c816b04de010c242935e8033315c88c912f02ee00640e58104807f067c08e40398492276c0df87d7007213e4277898a8073036c27e81670a4d009605980470072009404c84fd13b642b49e940258166011c01283e70896012c0e44025807202cc05d803f00ee12cc2ec807f26f602f41fb80a3004902f69bd83e50702183c33283e10d3a0a8c0f183f5042e4f8c0eb92f281470e0435080c3025e2efa03fc3e10bea0f6c0f78287181e1c9436d8e9b0f9e3f441fb92bb004901de1f085f50d4219b403b800d07ca1a2c23385770b0a0fd41e5867d0fc61ea43d787b116aa1e1436d83f700fe1e0c0e28381062e0f6a01fc0b3007202ec0518077001a1e1c01f866d0d421b04158847709ae11e40a940778a0201dc18740a3816600e405d92270992028c280937b096202f4191853701e20f3205ec4430096396c18d83b705b1028e05184bd09e612da051c00d244e028c27983228147110c736404b86ee169c2d085a9050e028c83f8d9b009501e61f3840708961544221828706ee41dc2d487730db641fa01cc0b3007201e423d84ed05ed01e64ed8173008e1f5c856827102ba030482680c9017a0d5c22083cd031e10fc03c83d108d22e3407e40c98896154414385428183276c3eb815d04e205cc02380c10ada112c2a88287014631dc240848518e630ac81c920b18ea124c61940c193b642b405e813306ad02f63eb85f5017a117c0cd832d01463dc205ec7d708d24c4c944879508b63e248c440398166011c05e803907c210c41f380c126261b243ca80c91f1246241fb40398072139c1ab4039832e011c273840701961b2401c845f065e0aac1bb85d9267a0b92065c047080e065c06487d7007103263c5871e817b0fec273847a81770fec27982f68167000405840af800233c201cc19b08be200c196402592b600349994011813e1b42000c11900020384008910d0072059c0b1806d09b607b406986a10451004601280e10072))) (q (q (ReplayFast.packedGroup 6 0x7c2a04013878a0f2c73c83ae801b1a741e182110bba0de4053840f087a05f43b58e8d175a3f1459340078072004c01b83e707f6001c00c8033244e00348d283e4801b0fec1f2810d244e003401d800121d636bc08f8021023a019c1eb85cd1eba0fec1f283e11af21a840c1817d1652325445e876d09221974062403ba44e352c7ae90eb0b9a35dc6d58183193500de27980008033004c0038019086211ec0e884cf006e162408e84bd001a354201bc431000211240068e6d097a074200cc0070032004c00084e907c9006600c8001006e017c152868108da0004208810d02a2500409c90bb0f2a1ceca1b40378002004c01b841109d20f9c0a881d8806f13a41fd4013800e003400980010032017c01d84b9004a07441ab85f508ce00dc1728f49044615dc31c8404806f1a04152852f0cca06bc373804f0f7e1f4c3b6879f098212fc39d809f21be1c5c7ba402589da0002009c03904a20e0c09a400782e600e4913802b000e00042ee9375001e0e0c03c8bad0f720f6c274845e801f103c2088356800f3fe42808cf08003001c01b855500320bd401e8001002605e2000c037001e0f8c01e8277000e155400c802505ea000425b8fed0eae3a6c83a937509c100f600380370aaa011c00780ae804b00dc0038555004a09dc023800f00da012c17c40258676096c009c037001e001c2aa8001096e33c428080b71ada0dd2000c007006e15540078001008e09dc1f18019047a0be401982f5021a065c24792271f5d000601b800f07c6001c2aa800105f2006411e8277024203a416a8b7b05e60da4028807300263e44012400f806e001c2aa8005008e00ec13b84e105f2006417a82a527aa12dc006846d0d0207e485d865d0e76003c3474037806e01ac13b401586e6005201bc037000e2a1c01e8aa109d605d40028aaa807b014c25b833b006e1a5c0038049000a176c330846703aa12342d287eb132a288401e89e50546038c81d94291565014e01b800709de2a841348560809300dc003869e806f006401b800105ea01ac0e14037808e09dc00c82f5006e4f5447e84b6806f011c13b8019054a176c004808919e2011c13b801905ea13d401b8675096d00de2338036807f043469b403b89fa000a012c12d02fe4042007c31f218d001e007836d0492001a007c277000e003c00480931f1218fc3fa86d50a160012007c00f004a12dc01d895b19e100ee003827706c200fa012c025007500fe27a89de8077001c27a8a7c804b001c13b8ff30fea1b54285800704ee003c1b0848f09ea074c4ef400f804a09dc003803b1b8a003c4ef84f5000d003e13b80070076001400792948077009413b89bf06c2001a012c08f000d003e0f387f4800f001c1b9800e800f009400386b5001e00ec009821b03164cb201dc025001e001c17b867b0d6a09dc0a282d50d761fdc01d831b002a06bc25b4015842e034405f8247037a414c00a8451007e07741c38110807f19bc09580dd088a1a4201dc00705ee19ec35d87f51d361fdc39e87f91e32009448186d7048200ea007c00705ee0bcc00783e300a609dc0cb808a807707140304025801e0f8c00382f7032e00941ad887106e60bca012c007001e1ad40168025050a0e3c0148387007600fc91a816504e600ac710403f800e009435a800f07c600b41428029070e00ec0cb8b6102de00ac6d7403b801e0f8c98f803e804b003c00386b5005a0bdc1f192950ffa1d6c87c817900b609dc4488cf0800f003c1f1800705664df401f4007800e0c6c01282f3072609da01ad22700563922003c00f0d6a001c01283e3032e4fbc3fe875b00b209dc01d804906f600d41ce4059800e003c1f193ef0ffa1d6c3fa8e9b032e17cc01282f306ba16ac7d281fd005a16a418f81cd096e021419186930aee009a003c00f004a0bcc17a83e3090e0b9c0cb805304ee096c1c985ab282e0adc18d875501de06641cd82ef064a3d542fc86770fea1fec6e78e9b0e2605340a78fa5042607345aa846b0d9e001c398870d051a043c05c818c80a7003c1f181e5007f139c17c4025801e33c41b9895b263e074c016805b04ed003e35a803f05ee003c012800500a60bcc02c806505f1014e00784b70cf2009413b8005008717cc35b8bb70fe90096002803f05ee00ec01282f3007e0bdc01d800f096e4fbc3fb87810ffa1d6c33c931f08ce0e7c9b4831b05f21fe43d1876f1e3217cc17381e10f3a156c107832280770a1c01d4025807e0bdc012803ba6520c6a012c00f096e4fbc3fe875b004a0e740ca85f306e20c9c192850f090e0b9c12880530076079417c403ba7de1fd47a587f90f4619e423691b10f1a169c96e8bd32695009615f803f05ee003c25b93ef0ff61c4c3fa8f4b0ff21e8c78c85f30cf2143c24382e706b6009480482f90636014c2368287021646c43c685b50b4e095c12c92dd269607ac04e8bd2801f00ec00782f304d20be403786bd0fea3d2c74d918904ee010c029c6b502963a42021c26900860be201dc00f05e609a417c806f007e0bdc35e87f51d3646249948276801f00fc17b800f26d209a402c82f8801f00fc17b800f007609dc13482f900b618f201dc6b506d200ec02a403f80de014c25b826905f20bd401f8ec280a70bd40378ec30fee1cf486b82f30646018c17c931f000a09dc02d82a516ae014a031c6b5068e) (ReplayFast.packedGroup 6 0xc003800f01aa006c4fd8ae10cc6435c39d8737059606c40f280bf042e069c1c3911904fd006e00b801d059a006c23e89ce803b002c00a8003000e003c9a4800d07de0f941fd83e7003a1ef200ac01f0016005c0018007001e079400a8a6d141a0b344e74017800e005c00fc00b0006001c007833b070e067200ec7f7035e045c259401b83ca001a007c00d000e003c00bc1e507cd003e00583ef07b6180400380030422006c1fd82a51eb61d3400787f90fee0fd478c873d015a071400b401b8016084419d83ef0006004c282801907ee1d2430b867707ea048c1f0800b07de00041d280eb276e12ca009c95b03a5003e0e382a50c0208447aa874d0ff21fdc78c873d002d002e00180b2800f02c4001c003000e00242728661000f000400d8007003a002c00980030d6a0e1c9f787fd0eb61fd474d87f70e7a1fe43d1876f0bba003c00f83430916127c23983ed08fe057c7a38541222a080c14483c904260534050401f803e0ccc21f840d034a3d1c0be8f7508b60a145b8401fa1ae16642b6400f8036007400980030d6a0e1c007401d83ca006e001801327de1fdc39e87f90f461dbc00385f30036123c012847b065a12bc25583570cf650fc86681090002069404f8f470bee150414480448037000c003801327de1fdc39e802508f6133c127832c8027006c012801f080e001c196835d0006004c9f787fd0eb61fe43b787f51d36080c1ab801d004e131c3d18020804f060c0be800080430e6c18f86930aee17dc000401d804a007c00d84070006001c196835d00264fbc3fe875b0fea3a6c218801d005a065c2bb8085179a0e6a00fc00300264fbc3fe875b0fea3a6c3fb87390ff21e8c3b7801b000e002c134802d010a007c0cb839b063e0004879917e803f09a424785f300320f9c1fb841d08520f84101833f016a000401592270bee027c7a38c4f1cd9006e00084ed00020acc9be836d2012117c0d283568027000c009836d056640249be90670002052c00f81a50035007e22b809108bd007631e8fa508620d5c2d480268027000c00380130aee17cc35e87f90f4600042fb843f0896110433c804280330fdc7d283e68027000c0038013001600642068333065a054404880008033001c009800300160d7400e856c8027001c00185f30d6a1a64009801904a20a1c1c4801f1e321e8c99593ef0fee1fd43fe87811d361d6c3e893f10732102c2b68195063e0c9433c868d0cba19b418a92411e160b240e281072416119c672852f0bb20954659802f0faa1264094934b013608e416086ef03d1007e3a487f90fa23cfc2b640198006001c009801f0986006403a401f85ea44c426e85810aa1006600180070026130c79687f50032130c5268bb70781006600180070026130c79687fd0eb6057c3fd87130fea3a6c7c2876f0ece0bd42f9940b003215b422a8dcf1f4a084c10a814d16aa11ac36586cd00021bac37c8709021e007c45a818d05160a2456980a50da20ed4217401f830605f422040198006130c0038019002500760008b4109da101a00cc76f0002010c5f1844a802717cc20683331e7e08c43fb87f50ffa3c647c287811d361d6c980845b22620ca400982d1282a10fa009c329066619b4345843f0976174a003c019000e004c003832f06e60aac80181a08033001c33780030be600644ad86bd0ff21e8c197868d0aee00042fb801b89da0d5a00cc0030be61ad435e87f916420dcc043800700320aac19790ab011a400c18c81b1038a007428a85790ace0b3c1e582d680330aac1b9866f21ea4c7c0d493690dc2098c865808100aa05a40b180870a1a0ea409b8987085a0002009c3730a7200b40148bbb006201f406381df01ae020a007c2690069001e00d801900061ad400983870002001c2ec852f27de1fe41b985f30d32003c3db802d00620cf46b9401b80061ad4009838706e600d400d8269006203fa009c0010026001c2bc8577003d00660008013000e15e42bb8e8b00064fbc3fc83730032007e0f2801f09da101200fc0030d6a41541c5804121e900663d18b210372112c86f8f472856155a003c0010006004c2bb8e8b00d219ec9f787f70e7a1fe43d183730cde1ad427682e5263e0e1c16482a500320b6400f8285012a071400382fa803f3d1c16b4019850e084443c82d68027000c9f787f90f460dcc0098285050e006400f9399000217dc1e6401f800217dc16b40198002000ca0e93ee8027000c1b785dd0001001e18f868c800700340038002801b13e4000400780d6011c0f2854e8007001c28980070ab2001c1f7800304d2001c03d4003800e004c1c3800700260ef41f583b9054a000c1aa815108da42ec39d8018800700040038013001a000c39f801e8007015c1f5800300020de421e8021077a1dbc2a0817d078a0f2c04d83af0c1a00cc9058f5d1afe0132019c00106f210f4001803f0a360172010c51f21d634da00fc00700330fac1de868100ae433419a83730afe34f2006c3b9071a0032009c007077a0ee434e84a30aba00042ee82f500260f0c108801906f2029c207817d0ed61dcc74d8e8d0db614cc29a864120fe09747539109029e0534369401984221a743dd83788027001c1de83b9000200641d7867d06f2103c21e80130a820bf459d876b094a15dc7458bb70669006600380011cf20f14898857706f2)) (q (ReplayFast.packedGroup 2 0x3c0018009000e4dac1f382a30cce14141f780ef07ea19dc2fc841d08523d546e78645232e1fe43fa814f029a1e7c3aa876f1d36057c1a0800107c2084c86f846b1d7a06cc365857b0021005635180cd06161752004c00b000e005400e8017001228dc51489c3104e079450640098016005c004801d002a) (q (ReplayFast.packedGroup 1 0x341f783f5000212cc066866d01be008c3458f550fea3a6c0088019041a07ea008c6a301aa24e423b821f002900060018009000e004c005800d07ee) (ReplayFast.packedGroup 0 0x2000c0024001806e002c001800f01aa001c351800901de)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29612 : (runProg 6 (evenMask 217) (s29612,get4 s29612 0) p29612).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4479 := (m.poolC true [37, 42] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4483 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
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
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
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
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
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
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6065 := (m.poolC false [6, 30] [48] 0 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h31 h32 h42 h46 h47 h64 h78 h86 h96 h102 h103 h106 h123 h124 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u22 := (R u86 Z1076 86)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s29612 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3914,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u68 Z1008 68),Z5411,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1859 68),Z6787,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2821 53),Z7661,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z213 65),Z4356,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1180,(R (R Z5658 u102 102) u103 103),Z1180,Z1180⟩,⟨(R u46 (R u42 Z2147 42) 46),Z6996,(R u46 (R u42 Z2147 42) 46),(R u46 (R u42 Z2147 42) 46)⟩,(R u57 Z3015 57)⟩,⟨⟨(R u78 Z472 78),Z4594,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1368,Z5843,Z1368,Z1368⟩,⟨Z2439,(R (R Z7187 u64 64) u128 128),Z2439,Z2439⟩,Z3415⟩,⟨⟨(R u15 Z706 15),(R Z5223 u102 102),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1597,Z6430,Z1597,Z1597⟩,⟨(R Z2691 u60 60),(R (R Z7422 u64 64) u128 128),(R Z2691 u60 60),(R Z2691 u60 60)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4232,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1064 117),(R Z5453 u102 102),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u46 Z1929 46),(R (R (R Z6882 u47 47) u64 64) u128 128),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨Z2897,(R (R Z7722 u64 64) u128 128),Z2897,Z2897⟩⟩,⟨⟨(R u15 Z296 15),Z4398,(R u15 Z296 15),(R u15 Z296 15)⟩,⟨(R u57 Z1239 57),(R Z5686 u102 102),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2219,(R (R Z7030 u64 64) u128 128),Z2219,Z2219⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u4 Z548 4),Z4642,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u32 Z1395 32),(R (R Z6028 u64 64) u128 128),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2498,Z7232,Z2498,Z2498⟩,Z3505⟩,⟨⟨Z811,Z5278,Z811,Z811⟩,⟨Z1659,Z6562,Z1659,Z1659⟩,⟨(R u53 Z2721 53),Z7462,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3776⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4270 u103 103),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u86 Z1121 86),Z5508,(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z2035,Z6912,Z2035,Z2035⟩,⟨(R u57 Z2927 57),(R (R Z7773 u31 31) u47 47),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4482 u102 102),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1290,(R Z5728 u103 103),Z1290,Z1290⟩,⟨(R u42 Z2246 42),(R (R Z7094 u64 64) u128 128),(R u42 Z2246 42),(R u42 Z2246 42)⟩,Z3257⟩,⟨⟨(R u68 Z587 68),Z4676,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1469 u31 31),(R (R Z6166 u64 64) u128 128),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨Z2576,(R Z7269 u47 47),Z2576,Z2576⟩,Z3585⟩,⟨⟨(R u86 Z908 86),Z5319,(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R Z6626 u64 64) u128 128),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u117 Z2741 117),(R (R Z7511 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3823⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4310,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1157,Z5552,Z1157,Z1157⟩,⟨(R Z2081 u103 103),Z6940,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u57 (R u42 Z2952 42) 57),(R (R (R Z7816 u47 47) u64 64) u128 128),(R u57 (R u42 Z2952 42) 57),(R u57 (R u42 Z2952 42) 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4510 u102 102),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1328,Z5801,Z1328,Z1328⟩,⟨(R Z2345 u110 110),Z7135,(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3352⟩,⟨⟨(R Z651 u79 79),Z4716,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1507,Z6326,Z1507,Z1507⟩,⟨Z2623,Z7299,Z2623,Z2623⟩,Z3642⟩,⟨⟨Z969,(R Z5359 u102 102),Z969,Z969⟩,⟨Z1818,Z6715,Z1818,Z1818⟩,⟨(R u53 Z2759 53),(R Z7598 u31 31),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4196,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1015 68),(R Z5420 u103 103),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1864 68),(R Z6797 u31 31),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2836 117),(R (R Z7677 u64 64) u128 128),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z225,Z4364,Z225,Z225⟩,⟨(R u32 Z1200 32),(R Z5672 u102 102),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u46 (R u42 Z2154 42) 46),(R Z7003 u31 31),(R u46 (R u42 Z2154 42) 46),(R u46 (R u42 Z2154 42) 46)⟩,(R u124 Z3098 124)⟩,⟨⟨(R u15 Z499 15),Z4608,(R u15 Z499 15),(R u15 Z499 15)⟩,⟨Z1373,Z5852,Z1373,Z1373⟩,⟨(R (R Z2451 u79 79) u103 103),(R Z7193 u31 31),(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,Z3424⟩,⟨⟨(R (R (R u15 Z728 15) u31 31) u47 47),(R Z5249 u102 102),(R (R (R u15 Z728 15) u31 31) u47 47),(R (R (R u15 Z728 15) u31 31) u47 47)⟩,⟨(R (R Z1603 u79 79) u96 96),Z6450,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2698,(R Z7435 u31 31),Z2698,Z2698⟩,Z3729⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4240,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u86 Z1103 86),Z5474,(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R u46 Z1938 46),Z6886,(R u46 Z1938 46),(R u46 Z1938 46)⟩,⟨(R Z2906 u128 128),(R (R Z7738 u31 31) u47 47),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R Z328 u79 79),Z4406,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u57 Z1251 57),(R Z5691 u102 102),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2226,Z7038,Z2226,Z2226⟩,(R u46 Z3178 46)⟩,⟨⟨(R u4 Z557 4),Z4650,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1418 u60 60),Z6077,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R (R Z2504 u110 110) u128 128),(R Z7245 u47 47),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z3540⟩,⟨⟨(R u65 Z849 65),Z5290,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1694 65),(R (R Z6567 u64 64) u128 128),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u53 Z2725 53),(R (R Z7473 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3786⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4282,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u86 Z1125 86),(R Z5525 u102 102),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z2044,Z6921,Z2044,Z2044⟩,⟨(R u121 Z2932 121),(R (R (R Z7786 u31 31) u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4489 u102 102),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1305,(R Z5734 u103 103),Z1305,Z1305⟩,⟨(R u124 Z2276 124),Z7108,(R u124 Z2276 124),(R u124 Z2276 124)⟩,(R Z3263 u123 123)⟩,⟨⟨Z595,Z4686,Z595,Z595⟩,⟨Z1474,Z6194,Z1474,Z1474⟩,⟨Z2584,(R (R Z7277 u64 64) u128 128),Z2584,Z2584⟩,Z3594⟩,⟨⟨Z938,(R Z5329 u103 103),Z938,Z938⟩,⟨Z1776,(R (R Z6652 u64 64) u128 128),Z1776,Z1776⟩,⟨(R u117 Z2745 117),(R (R Z7530 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3829⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4322 u102 102),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1162,Z5568,Z1162,Z1162⟩,⟨(R u57 (R u42 Z2089 42) 57),(R Z6950 u31 31),(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨(R u57 (R u42 Z2956 42) 57),(R (R (R Z7831 u47 47) u64 64) u128 128),(R u57 (R u42 Z2956 42) 57),(R u57 (R u42 Z2956 42) 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4528 u103 103),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1335,Z5812,Z1335,Z1335⟩,⟨(R u46 Z2350 46),(R (R Z7151 u64 64) u128 128),(R u46 Z2350 46),(R u46 Z2350 46)⟩,Z3359⟩,⟨⟨(R u78 Z683 78),Z4730,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u78 Z1532 78),Z6350,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2646,(R (R Z7306 u64 64) u128 128),Z2646,Z2646⟩,Z3680⟩,⟨⟨(R u4 Z978 4),(R Z5369 u103 103),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1828 4),Z6725,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 (R u86 Z2783 86) 117),(R (R Z7617 u64 64) u128 128),(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4210 u103 103),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u53 Z1038 53),Z5429,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u53 Z1879 53),Z6823,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2859,(R Z7688 u31 31),Z2859,Z2859⟩⟩,⟨⟨(R (R Z253 u14 14) u22 22),(R Z4374 u102 102),(R (R Z253 u14 14) u22 22),(R (R Z253 u14 14) u22 22)⟩,⟨(R u86 Z1211 86),(R Z5676 u102 102),(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨Z2191,(R Z7013 u47 47),Z2191,Z2191⟩,(R u124 (R Z3102 u123 123) 124)⟩,⟨⟨Z522,Z4620,Z522,Z522⟩,⟨Z1381,Z5859,Z1381,Z1381⟩,⟨(R u46 Z2465 46),(R Z7199 u47 47),(R u46 Z2465 46),(R u46 Z2465 46)⟩,Z3464⟩,⟨⟨Z758,(R Z5254 u102 102),Z758,Z758⟩,⟨(R u32 Z1618 32),(R (R Z6492 u64 64) u128 128),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R u124 Z2703 124),(R (R Z7443 u64 64) u128 128),(R u124 Z2703 124),(R u124 Z2703 124)⟩,Z3738⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4250,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u86 Z1110 86),Z5486,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z1984,(R (R Z6900 u64 64) u128 128),Z1984,Z1984⟩,⟨(R Z2910 u128 128),(R (R Z7753 u64 64) u128 128),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),Z4416,(R (R Z333 u79 79) u103 103),(R (R Z333 u79 79) u103 103)⟩,⟨(R u121 Z1271 121),(R Z5700 u102 102),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2236 u123 123),(R (R Z7052 u64 64) u128 128),(R Z2236 u123 123),(R Z2236 u123 123)⟩,(R (R Z3208 u110 110) u128 128)⟩,⟨⟨(R u4 Z564 4),Z4665,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u124 Z1429 124),(R (R Z6100 u64 64) u128 128),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z7256 u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3547⟩,⟨⟨Z864,Z5296,Z864,Z864⟩,⟨Z1706,(R (R Z6590 u31 31) u47 47),Z1706,Z1706⟩,⟨(R u53 Z2731 53),(R (R Z7482 u64 64) u128 128),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3792⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4291,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1129,(R Z5530 u102 102),Z1129,Z1129⟩,⟨Z2055,Z6925,Z2055,Z2055⟩,⟨(R u121 Z2940 121),(R (R (R Z7796 u31 31) u64 64) u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4497 u102 102),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1315,(R Z5745 u103 103),Z1315,Z1315⟩,⟨(R Z2290 u106 106),(R Z7119 u31 31),(R Z2290 u106 106),(R Z2290 u106 106)⟩,Z3323⟩,⟨⟨(R u15 Z615 15),Z4696,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1495,(R (R Z6232 u64 64) u128 128),Z1495,Z1495⟩,⟨Z2606,(R (R Z7286 u64 64) u128 128),Z2606,Z2606⟩,Z3601⟩,⟨⟨Z950,Z5334,Z950,Z950⟩,⟨Z1789,(R (R Z6672 u64 64) u128 128),Z1789,Z1789⟩,⟨(R u117 Z2750 117),Z7567,(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3833⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4338,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1166,Z5576,Z1166,Z1166⟩,⟨(R u121 Z2121 121),(R (R Z6970 u64 64) u128 128),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2977 121),(R (R Z7842 u64 64) u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4538 u103 103),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1339,Z5822,Z1339,Z1339⟩,⟨(R u46 Z2356 46),(R (R Z7172 u64 64) u128 128),(R u46 Z2356 46),(R u46 Z2356 46)⟩,Z3376⟩,⟨⟨(R u78 Z690 78),(R Z5196 u102 102),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u78 Z1536 78),Z6394,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2662,(R (R Z7361 u64 64) u128 128),Z2662,Z2662⟩,Z3686⟩,⟨⟨(R u4 Z986 4),Z5393,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1836 4),Z6740,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2807 53),(R Z7634 u31 31),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4224,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R Z5447 u102 102),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R u117 Z1914 117),(R Z6860 u47 47),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R Z2883 u64 64),(R Z7699 u31 31),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u86 (R u78 Z268 78) 86),Z4390,(R u86 (R u78 Z268 78) 86),(R u86 (R u78 Z268 78) 86)⟩,⟨(R u86 Z1221 86),(R Z5681 u102 102),(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨(R Z2212 u47 47),(R (R Z7021 u64 64) u128 128),(R Z2212 u47 47),(R Z2212 u47 47)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R Z541 u79 79),Z4628,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R Z1391 u123 123),Z5871,(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R (R Z2479 u47 47) u64 64),(R (R Z7226 u64 64) u128 128),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,Z3491⟩,⟨⟨(R u32 Z777 32),(R Z5261 u103 103),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R Z6530 u64 64) u128 128),(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R u32 (R Z1628 u31 31) 32) u64 64)⟩,⟨(R u124 Z2707 124),(R Z7455 u31 31),(R u124 Z2707 124),(R u124 Z2707 124)⟩,Z3758⟩⟩,⟨⟨⟨Z88,Z4260,Z88,Z88⟩,⟨(R u86 Z1116 86),Z5495,(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨Z2030,(R Z6908 u31 31),Z2030,Z2030⟩,⟨(R u57 Z2918 57),(R (R Z7762 u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4477 u102 102),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u121 Z1279 121),(R Z5707 u102 102),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2241 u123 123),(R (R Z7081 u64 64) u128 128),(R Z2241 u123 123),(R Z2241 u123 123)⟩,(R (R Z3233 u31 31) u64 64)⟩,⟨⟨(R u68 Z580 68),Z4670,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1441 u96 96),(R Z6134 u31 31),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7260 u31 31),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3566⟩,⟨⟨(R u86 Z897 86),Z5305,(R u86 Z897 86),(R u86 Z897 86)⟩,⟨Z1735,(R (R (R Z6598 u31 31) u64 64) u128 128),Z1735,Z1735⟩,⟨(R u117 Z2737 117),Z7495,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3801⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4300,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R Z1153 u31 31),(R Z5536 u103 103),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R (R Z2077 u102 102) u103 103),Z6935,(R (R Z2077 u102 102) u103 103),(R (R Z2077 u102 102) u103 103)⟩,⟨(R u121 Z2944 121),(R (R Z7802 u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4506 u102 102),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1320,Z5792,Z1320,Z1320⟩,⟨Z2334,(R Z7128 u31 31),Z2334,Z2334⟩,Z3337⟩,⟨⟨(R u78 Z634 78),Z4706,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1499,Z6302,Z1499,Z1499⟩,⟨Z2610,Z7295,Z2610,Z2610⟩,Z3617⟩,⟨⟨Z964,(R (R Z5352 u102 102) u103 103),Z964,Z964⟩,⟨(R Z1814 u103 103),(R (R (R Z6706 u47 47) u64 64) u128 128),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u53 Z2754 53),Z7586,(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3840⟩⟩,⟨⟨⟨(R u65 Z206 65),Z4346,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1176,(R (R Z5654 u102 102) u103 103),Z1176,Z1176⟩,⟨(R u121 Z2128 121),(R Z6979 u47 47),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u57 Z3011 57)⟩,⟨⟨Z436,(R Z4548 u103 103),Z436,Z436⟩,⟨Z1355,Z5833,Z1355,Z1355⟩,⟨(R u46 (R u42 Z2365 42) 46),(R Z7179 u31 31),(R u46 (R u42 Z2365 42) 46),(R u46 (R u42 Z2365 42) 46)⟩,Z3384⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z5206,(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨(R u86 (R u78 Z1546 78) 86),Z6412,(R u86 (R u78 Z1546 78) 86),(R u86 (R u78 Z1546 78) 86)⟩,⟨Z2667,(R (R Z7387 u64 64) u128 128),Z2667,Z2667⟩,Z3692⟩,⟨⟨(R u68 Z999 68),Z5401,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1851 68),Z6762,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2817 53),Z7646,(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z3926 u102 102),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z1010 68),Z5413,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1860 68),(R Z6790 u47 47),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2822 53),(R (R Z7666 u64 64) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z214 65),Z4361,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1181,(R (R Z5659 u102 102) u103 103),Z1181,Z1181⟩,⟨(R u46 (R u42 Z2148 42) 46),(R (R Z7000 u64 64) u128 128),(R u46 (R u42 Z2148 42) 46),(R u46 (R u42 Z2148 42) 46)⟩,(R u124 Z3092 124)⟩,⟨⟨(R u78 Z478 78),Z4598,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1369,Z5845,Z1369,Z1369⟩,⟨(R Z2448 u103 103),Z7190,(R Z2448 u103 103),(R Z2448 u103 103)⟩,Z3417⟩,⟨⟨(R u15 Z707 15),Z5233,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R (R Z1600 u79 79) u96 96),Z6442,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨Z2693,Z7428,Z2693,Z2693⟩,Z3721⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4234,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1065 117),(R Z5457 u103 103),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u46 Z1935 46),(R (R Z6883 u64 64) u128 128),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨Z2898,(R (R Z7726 u64 64) u128 128),Z2898,Z2898⟩⟩,⟨⟨(R u15 Z301 15),Z4400,(R u15 Z301 15),(R u15 Z301 15)⟩,⟨(R u57 Z1242 57),(R Z5687 u102 102),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2220,(R (R (R Z7035 u47 47) u64 64) u128 128),Z2220,Z2220⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u4 Z551 4),Z4643,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u32 Z1399 32),Z6034,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R (R Z2501 u110 110) u128 128),(R Z7235 u47 47),(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,Z3536⟩,⟨⟨(R u1 Z814 1),Z5281,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1663 1),Z6564,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2722 53),(R Z7465 u47 47),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3778⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4272 u103 103),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u86 Z1122 86),(R (R Z5521 u102 102) u103 103),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2038,(R Z6914 u47 47),Z2038,Z2038⟩,⟨(R u57 Z2928 57),(R (R (R Z7775 u31 31) u64 64) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4483 u102 102),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1299,(R Z5730 u103 103),Z1299,Z1299⟩,⟨(R Z2267 u60 60),Z7097,(R Z2267 u60 60),(R Z2267 u60 60)⟩,(R (R Z3258 u123 123) u128 128)⟩,⟨⟨(R u68 Z589 68),Z4678,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z1470 u31 31),(R (R Z6168 u64 64) u128 128),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2581,(R (R Z7271 u64 64) u128 128),Z2581,Z2581⟩,Z3589⟩,⟨⟨Z914,Z5320,Z914,Z914⟩,⟨(R (R Z1764 u102 102) u106 106),(R (R Z6628 u64 64) u128 128),(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨(R u117 Z2742 117),(R Z7513 u31 31),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3826⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4312,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1158,Z5557,Z1158,Z1158⟩,⟨(R Z2082 u102 102),Z6941,(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R u57 Z2953 57),(R (R Z7817 u64 64) u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4512 u102 102),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1329,Z5805,Z1329,Z1329⟩,⟨(R Z2346 u110 110),(R (R Z7136 u64 64) u128 128),(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3353⟩,⟨⟨(R u78 Z679 78),Z4718,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u32 Z1513 32),Z6342,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2634,Z7301,Z2634,Z2634⟩,Z3651⟩,⟨⟨Z970,(R Z5361 u102 102),Z970,Z970⟩,⟨(R u4 Z1822 4),Z6716,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2761 53),(R Z7599 u31 31),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4198,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1016 68),Z5423,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1865,Z6800,Z1865,Z1865⟩,⟨(R u117 Z2843 117),(R (R Z7681 u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z228,Z4366,Z228,Z228⟩,⟨(R u32 Z1202 32),(R Z5673 u102 102),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u46 (R u42 Z2155 42) 46),(R Z7004 u31 31),(R u46 (R u42 Z2155 42) 46),(R u46 (R u42 Z2155 42) 46)⟩,(R (R u124 (R Z3099 u123 123) 124) u128 128)⟩,⟨⟨(R u15 Z500 15),Z4613,(R u15 Z500 15),(R u15 Z500 15)⟩,⟨Z1375,Z5855,Z1375,Z1375⟩,⟨(R (R Z2452 u79 79) u103 103),Z7194,(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,Z3425⟩,⟨⟨(R (R (R u15 Z729 15) u31 31) u47 47),(R Z5250 u102 102),(R (R (R u15 Z729 15) u31 31) u47 47),(R (R (R u15 Z729 15) u31 31) u47 47)⟩,⟨(R (R Z1604 u79 79) u96 96),Z6454,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨Z2699,Z7438,Z2699,Z2699⟩,Z3733⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4245,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u86 Z1104 86),Z5475,(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨(R u46 Z1939 46),Z6889,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R Z2907 u128 128),(R (R (R Z7740 u31 31) u64 64) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z4408,(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨(R u121 Z1265 121),(R Z5692 u102 102),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2228,Z7042,Z2228,Z2228⟩,(R Z3180 u64 64)⟩,⟨⟨(R u4 Z560 4),Z4652,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1422,Z6078,Z1422,Z1422⟩,⟨(R Z2505 u128 128),Z7246,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3542⟩,⟨⟨(R u65 Z851 65),Z5292,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1698 65),(R (R Z6568 u64 64) u128 128),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2726 53),Z7474,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3787⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4286,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u86 Z1126 86),(R Z5526 u102 102),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z2046,Z6922,Z2046,Z2046⟩,⟨(R u121 Z2933 121),(R (R Z7788 u31 31) u47 47),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4490 u102 102),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1310,(R Z5736 u103 103),Z1310,Z1310⟩,⟨(R u124 Z2278 124),(R Z7109 u31 31),(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3317⟩,⟨⟨Z599,Z4688,Z599,Z599⟩,⟨Z1475,(R Z6198 u31 31),Z1475,Z1475⟩,⟨Z2585,Z7278,Z2585,Z2585⟩,Z3595⟩,⟨⟨Z940,Z5331,Z940,Z940⟩,⟨Z1782,(R Z6662 u47 47),Z1782,Z1782⟩,⟨(R u117 Z2747 117),(R Z7537 u31 31),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3830⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4324 u102 102),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1163,Z5570,Z1163,Z1163⟩,⟨(R u57 (R u42 Z2091 42) 57),(R (R Z6958 u64 64) u128 128),(R u57 (R u42 Z2091 42) 57),(R u57 (R u42 Z2091 42) 57)⟩,⟨(R u124 (R u121 Z2973 121) 124),(R (R Z7832 u64 64) u128 128),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4530 u103 103),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1336,Z5816,Z1336,Z1336⟩,⟨(R u46 Z2351 46),(R (R Z7162 u64 64) u128 128),(R u46 Z2351 46),(R u46 Z2351 46)⟩,Z3372⟩,⟨⟨(R u78 Z684 78),Z4731,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1533,Z6358,Z1533,Z1533⟩,⟨Z2649,(R (R Z7331 u64 64) u128 128),Z2649,Z2649⟩,Z3682⟩,⟨⟨(R u4 Z980 4),(R Z5371 u103 103),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1831 4),(R Z6728 u47 47),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2784 117),(R (R Z7622 u64 64) u128 128),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4212 u103 103),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u53 Z1041 53),(R (R Z5443 u102 102) u103 103),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u53 Z1885 53),(R (R Z6828 u64 64) u128 128),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2878,Z7691,Z2878,Z2878⟩⟩,⟨⟨(R (R Z254 u14 14) u22 22),(R Z4376 u102 102),(R (R Z254 u14 14) u22 22),(R (R Z254 u14 14) u22 22)⟩,⟨(R u86 Z1212 86),(R Z5678 u102 102),(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨Z2198,(R (R Z7015 u64 64) u128 128),Z2198,Z2198⟩,(R (R u124 (R Z3103 u123 123) 124) u128 128)⟩,⟨⟨Z523,Z4622,Z523,Z523⟩,⟨Z1384,Z5862,Z1384,Z1384⟩,⟨(R u46 Z2467 46),(R (R Z7201 u64 64) u128 128),(R u46 Z2467 46),(R u46 Z2467 46)⟩,Z3465⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R Z5256 u102 102),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R u32 Z1620 32),Z6494,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2704,Z7447,Z2704,Z2704⟩,Z3739⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4252,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u86 Z1113 86),Z5488,(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨(R Z1998 u47 47),Z6905,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R Z2911 u128 128),Z7754,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨Z334,Z4418,Z334,Z334⟩,⟨(R u121 Z1274 121),(R Z5701 u102 102),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2238 u123 123),Z7053,(R Z2238 u123 123),(R Z2238 u123 123)⟩,(R Z3209 u110 110)⟩,⟨⟨(R u4 Z566 4),Z4666,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u124 Z1430 124),Z6114,(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7257 u31 31),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3550⟩,⟨⟨Z879,Z5301,Z879,Z879⟩,⟨Z1712,(R (R Z6592 u31 31) u47 47),Z1712,Z1712⟩,⟨(R u53 Z2732 53),(R (R (R Z7487 u47 47) u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3793⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4294,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1135,(R Z5531 u102 102),Z1135,Z1135⟩,⟨Z2056,Z6927,Z2056,Z2056⟩,⟨(R u121 Z2941 121),Z7797,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4498 u102 102),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1316,(R Z5746 u103 103),Z1316,Z1316⟩,⟨Z2295,Z7123,Z2295,Z2295⟩,Z3325⟩,⟨⟨(R u78 Z631 78),Z4701,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1496,Z6270,Z1496,Z1496⟩,⟨Z2607,(R Z7290 u47 47),Z2607,Z2607⟩,Z3613⟩,⟨⟨Z954,Z5336,Z954,Z954⟩,⟨Z1799,(R Z6678 u47 47),Z1799,Z1799⟩,⟨(R u117 Z2751 117),Z7576,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3835⟩⟩,⟨⟨⟨(R u1 Z186 1),Z4340,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1169,Z5579,Z1169,Z1169⟩,⟨(R u121 Z2123 121),Z6974,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2979 121),(R (R (R Z7847 u47 47) u64 64) u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4540 u103 103),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1340,Z5826,Z1340,Z1340⟩,⟨(R u46 (R u42 Z2359 42) 46),Z7176,(R u46 (R u42 Z2359 42) 46),(R u46 (R u42 Z2359 42) 46)⟩,Z3378⟩,⟨⟨(R u78 Z692 78),(R Z5197 u103 103),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u86 (R u78 Z1543 78) 86),(R (R Z6398 u64 64) u128 128),(R u86 (R u78 Z1543 78) 86),(R u86 (R u78 Z1543 78) 86)⟩,⟨(R Z2663 u123 123),(R (R (R Z7369 u31 31) u64 64) u128 128),(R Z2663 u123 123),(R Z2663 u123 123)⟩,Z3688⟩,⟨⟨(R u4 Z987 4),Z5395,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1837 4),Z6742,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2808 53),Z7637,(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4226,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R Z5448 u102 102),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R u117 Z1917 117),(R (R Z6862 u64 64) u128 128),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2891,(R Z7703 u31 31),Z2891,Z2891⟩⟩,⟨⟨Z281,Z4392,Z281,Z281⟩,⟨(R u86 Z1224 86),(R Z5682 u102 102),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨(R Z2215 u47 47),Z7022,(R Z2215 u47 47),(R Z2215 u47 47)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨Z543,Z4632,Z543,Z543⟩,⟨(R Z1392 u123 123),Z5970,(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨Z2485,Z7227,Z2485,Z2485⟩,Z3493⟩,⟨⟨(R u78 Z797 78),(R Z5263 u103 103),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R Z6532 u64 64) u128 128),(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R u32 (R Z1629 u31 31) 32) u64 64)⟩,⟨(R u124 Z2709 124),(R Z7456 u31 31),(R u124 Z2709 124),(R u124 Z2709 124)⟩,Z3762⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4265 u102 102),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u86 Z1117 86),Z5497,(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨Z2032,Z6909,Z2032,Z2032⟩,⟨(R u57 Z2920 57),(R Z7766 u47 47),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4479 u102 102),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u121 Z1280 121),(R Z5718 u103 103),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2242,Z7085,Z2242,Z2242⟩,(R (R (R Z3234 u31 31) u47 47) u64 64)⟩,⟨⟨(R u68 Z581 68),Z4671,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1447,Z6142,Z1447,Z1447⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z7262 u31 31) u47 47),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3574⟩,⟨⟨Z899,Z5308,Z899,Z899⟩,⟨Z1741,(R (R (R Z6600 u31 31) u64 64) u128 128),Z1741,Z1741⟩,⟨(R u117 Z2738 117),Z7501,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3803⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4305,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R Z1154 u31 31),(R Z5538 u103 103),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨(R (R Z2078 u102 102) u103 103),Z6936,(R (R Z2078 u102 102) u103 103),(R (R Z2078 u102 102) u103 103)⟩,⟨(R (R u121 Z2945 121) u123 123),(R Z7805 u47 47),(R (R u121 Z2945 121) u123 123),(R (R u121 Z2945 121) u123 123)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4507 u102 102),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1322,Z5794,Z1322,Z1322⟩,⟨Z2336,Z7130,Z2336,Z2336⟩,Z3339⟩,⟨⟨(R u78 Z635 78),Z4708,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1500,Z6306,Z1500,Z1500⟩,⟨Z2611,Z7296,Z2611,Z2611⟩,Z3619⟩,⟨⟨Z966,(R Z5354 u102 102),Z966,Z966⟩,⟨Z1815,(R (R (R Z6708 u47 47) u64 64) u128 128),Z1815,Z1815⟩,⟨(R u53 Z2755 53),(R (R Z7587 u64 64) u128 128),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3841⟩⟩,⟨⟨⟨(R u65 Z207 65),Z4350,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1177,(R (R Z5655 u102 102) u103 103),Z1177,Z1177⟩,⟨(R Z2131 u106 106),(R (R Z6981 u64 64) u128 128),(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u57 Z3012 57)⟩,⟨⟨(R u42 Z456 42),(R Z4552 u103 103),(R u42 Z456 42),(R u42 Z456 42)⟩,⟨(R Z1363 u31 31),Z5837,(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2428,Z7180,Z2428,Z2428⟩,Z3385⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z5207,(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1590,(R Z6414 u31 31),Z1590,Z1590⟩,⟨Z2669,(R (R (R Z7396 u47 47) u64 64) u128 128),Z2669,Z2669⟩,Z3696⟩,⟨⟨(R u68 Z1002 68),Z5402,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1853 68),(R (R Z6763 u64 64) u128 128),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2818 53),(R (R Z7651 u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3966,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u68 Z1012 68),Z5417,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1862 68),(R (R Z6792 u64 64) u128 128),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2833 117),(R Z7670 u47 47),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u65 Z218 65),Z4362,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1182,(R (R Z5661 u102 102) u103 103),Z1182,Z1182⟩,⟨(R u46 (R u42 Z2149 42) 46),(R Z7001 u31 31),(R u46 (R u42 Z2149 42) 46),(R u46 (R u42 Z2149 42) 46)⟩,(R u124 Z3093 124)⟩,⟨⟨(R Z490 u106 106),Z4600,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1370,Z5846,Z1370,Z1370⟩,⟨(R (R Z2449 u79 79) u103 103),Z7191,(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,Z3418⟩,⟨⟨(R u15 Z710 15),Z5234,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R Z1601 u96 96),(R (R Z6446 u64 64) u128 128),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R u124 Z2694 124),(R Z7431 u47 47),(R u124 Z2694 124),(R u124 Z2694 124)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4236,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1067 117),(R Z5458 u103 103),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1936,Z6884,Z1936,Z1936⟩,⟨Z2901,(R (R (R Z7731 u47 47) u64 64) u128 128),Z2901,Z2901⟩⟩,⟨⟨Z304,Z4402,Z304,Z304⟩,⟨(R u57 Z1248 57),(R Z5688 u102 102),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2222,(R (R Z7036 u64 64) u128 128),Z2222,Z2222⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u4 Z554 4),Z4644,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u32 Z1405 32),Z6042,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R Z2502 u110 110),(R (R Z7237 u64 64) u128 128),(R Z2502 u110 110),(R Z2502 u110 110)⟩,Z3538⟩,⟨⟨(R u65 Z840 65),Z5283,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1689 65),(R (R Z6565 u64 64) u128 128),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2723 53),(R (R Z7467 u64 64) u128 128),(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3780⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4278,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u86 Z1123 86),(R Z5523 u102 102),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨Z2039,(R (R Z6916 u64 64) u128 128),Z2039,Z2039⟩,⟨(R u57 Z2929 57),(R (R Z7779 u31 31) u47 47),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4484 u102 102),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1300,(R Z5732 u103 103),Z1300,Z1300⟩,⟨Z2273,(R Z7098 u31 31),Z2273,Z2273⟩,(R (R Z3259 u123 123) u128 128)⟩,⟨⟨(R u68 Z590 68),Z4680,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1471 u31 31),Z6174,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2582,(R Z7275 u47 47),Z2582,Z2582⟩,Z3591⟩,⟨⟨Z917,Z5325,Z917,Z917⟩,⟨Z1765,(R Z6642 u47 47),Z1765,Z1765⟩,⟨(R u117 Z2743 117),(R Z7522 u31 31),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3827⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4314,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1160,Z5562,Z1160,Z1160⟩,⟨Z2083,(R Z6943 u47 47),Z2083,Z2083⟩,⟨(R u57 (R u42 Z2954 42) 57),(R (R Z7822 u64 64) u128 128),(R u57 (R u42 Z2954 42) 57),(R u57 (R u42 Z2954 42) 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4520 u103 103),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1330,Z5806,Z1330,Z1330⟩,⟨Z2347,(R Z7143 u31 31),Z2347,Z2347⟩,Z3355⟩,⟨⟨(R u78 Z680 78),Z4720,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R (R Z1525 u14 14) u22 22),(R (R Z6346 u64 64) u128 128),(R (R Z1525 u14 14) u22 22),(R (R Z1525 u14 14) u22 22)⟩,⟨Z2635,Z7302,Z2635,Z2635⟩,Z3674⟩,⟨⟨(R u4 Z973 4),(R Z5362 u102 102),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1825 4),Z6719,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2780 117),(R (R (R Z7604 u31 31) u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4206 u102 102),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1023,Z5424,Z1023,Z1023⟩,⟨Z1871,(R (R Z6805 u64 64) u128 128),Z1871,Z1871⟩,⟨(R u117 Z2845 117),(R (R (R Z7686 u47 47) u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R (R Z249 u14 14) u22 22),Z4368,(R (R Z249 u14 14) u22 22),(R (R Z249 u14 14) u22 22)⟩,⟨(R Z1205 u22 22),(R Z5674 u102 102),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u42 Z2160 42),(R (R Z7006 u31 31) u47 47),(R u42 Z2160 42),(R u42 Z2160 42)⟩,(R (R u124 (R Z3100 u123 123) 124) u128 128)⟩,⟨⟨(R u15 Z512 15),Z4614,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1378,Z5856,Z1378,Z1378⟩,⟨(R (R Z2453 u79 79) u103 103),Z7196,(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,Z3427⟩,⟨⟨(R (R (R u15 Z730 15) u31 31) u47 47),(R Z5251 u102 102),(R (R (R u15 Z730 15) u31 31) u47 47),(R (R (R u15 Z730 15) u31 31) u47 47)⟩,⟨(R Z1605 u79 79),(R Z6481 u47 47),(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨(R u124 Z2700 124),Z7439,(R u124 Z2700 124),(R u124 Z2700 124)⟩,Z3735⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4246,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u86 Z1105 86),Z5479,(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R u46 Z1942 46),Z6891,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨Z2908,(R (R Z7747 u64 64) u128 128),Z2908,Z2908⟩⟩,⟨⟨(R Z330 u103 103),Z4413,(R Z330 u103 103),(R Z330 u103 103)⟩,⟨(R u121 Z1268 121),(R Z5696 u102 102),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2230,Z7043,Z2230,Z2230⟩,(R (R Z3205 u110 110) u128 128)⟩,⟨⟨(R u4 Z561 4),Z4656,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1423,(R Z6090 u47 47),Z1423,Z1423⟩,⟨(R (R Z2506 u110 110) u128 128),(R (R Z7247 u64 64) u128 128),(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,Z3543⟩,⟨⟨(R u65 Z854 65),Z5293,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1700 65),(R Z6577 u31 31),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2728 53),(R Z7476 u47 47),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3789⟩⟩,⟨⟨⟨(R u68 Z159 68),Z4288,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u86 Z1127 86),(R Z5527 u102 102),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z2052,(R Z6923 u31 31),Z2052,Z2052⟩,⟨(R u121 Z2934 121),(R (R (R Z7790 u31 31) u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4493 u102 102),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1311,(R Z5741 u103 103),Z1311,Z1311⟩,⟨(R u124 Z2285 124),(R (R Z7117 u64 64) u128 128),(R u124 Z2285 124),(R u124 Z2285 124)⟩,Z3319⟩,⟨⟨(R u15 Z611 15),Z4690,(R u15 Z611 15),(R u15 Z611 15)⟩,⟨Z1476,(R Z6222 u47 47),Z1476,Z1476⟩,⟨Z2601,(R Z7280 u47 47),Z2601,Z2601⟩,Z3596⟩,⟨⟨Z941,Z5332,Z941,Z941⟩,⟨Z1787,Z6666,Z1787,Z1787⟩,⟨(R u117 Z2748 117),(R (R (R Z7538 u31 31) u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3831⟩⟩,⟨⟨⟨Z175,(R Z4328 u103 103),Z175,Z175⟩,⟨Z1164,Z5571,Z1164,Z1164⟩,⟨(R u57 Z2095 57),(R Z6962 u31 31),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u124 (R u121 Z2974 121) 124),(R (R Z7836 u64 64) u128 128),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4532 u103 103),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1337,Z5819,Z1337,Z1337⟩,⟨(R u46 (R u42 Z2353 42) 46),(R (R Z7166 u64 64) u128 128),(R u46 (R u42 Z2353 42) 46),(R u46 (R u42 Z2353 42) 46)⟩,Z3373⟩,⟨⟨(R u78 Z686 78),Z4732,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u86 (R u78 Z1534 78) 86),Z6362,(R u86 (R u78 Z1534 78) 86),(R u86 (R u78 Z1534 78) 86)⟩,⟨(R Z2660 u123 123),(R Z7340 u47 47),(R Z2660 u123 123),(R Z2660 u123 123)⟩,Z3683⟩,⟨⟨(R u4 Z982 4),Z5382,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1833 4),(R (R Z6730 u64 64) u128 128),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 (R u86 Z2786 86) 117),(R (R (R Z7631 u47 47) u64 64) u128 128),(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4220,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u53 Z1043 53),(R Z5445 u102 102),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u53 Z1888 53),(R (R Z6847 u64 64) u128 128),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R Z2880 u64 64),Z7695,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u78 Z256 78),(R Z4380 u103 103),(R u78 Z256 78),(R u78 Z256 78)⟩,⟨Z1215,(R Z5679 u102 102),Z1215,Z1215⟩,⟨Z2209,Z7016,Z2209,Z2209⟩,Z3105⟩,⟨⟨Z529,Z4624,Z529,Z529⟩,⟨(R Z1389 u123 123),Z5864,(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R u46 Z2469 46),(R Z7218 u31 31),(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3467⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R Z5257 u102 102),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R u32 Z1623 32),(R Z6498 u31 31),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2705,(R (R Z7452 u64 64) u128 128),Z2705,Z2705⟩,Z3741⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4257,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u86 Z1114 86),Z5492,(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R Z2001 u47 47),Z6906,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u57 Z2914 57),(R (R Z7758 u64 64) u128 128),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z335 4),Z4420,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 Z1276 121),(R Z5703 u102 102),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2239 u123 123),Z7071,(R Z2239 u123 123),(R Z2239 u123 123)⟩,Z3211⟩,⟨⟨(R u68 Z574 68),Z4667,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u124 Z1435 124),Z6126,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7258 u31 31),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3563⟩,⟨⟨(R Z885 u22 22),Z5302,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u42 Z1723 42),(R Z6594 u31 31),(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R u53 Z2735 53),(R (R Z7488 u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3795⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4296,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R Z1150 u31 31),(R Z5534 u103 103),(R Z1150 u31 31),(R Z1150 u31 31)⟩,⟨Z2073,(R (R Z6931 u64 64) u128 128),Z2073,Z2073⟩,⟨(R u121 Z2942 121),(R Z7800 u47 47),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4500 u102 102),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1317,(R Z5748 u103 103),Z1317,Z1317⟩,⟨(R Z2321 u47 47),Z7126,(R Z2321 u47 47),(R Z2321 u47 47)⟩,Z3331⟩,⟨⟨(R u78 Z632 78),Z4702,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1497,(R (R Z6290 u64 64) u128 128),Z1497,Z1497⟩,⟨Z2608,(R (R (R Z7291 u47 47) u64 64) u128 128),Z2608,Z2608⟩,Z3614⟩,⟨⟨Z956,Z5338,Z956,Z956⟩,⟨Z1805,(R (R Z6686 u64 64) u128 128),Z1805,Z1805⟩,⟨(R u117 Z2752 117),(R (R Z7577 u64 64) u128 128),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3837⟩⟩,⟨⟨⟨(R u1 Z187 1),Z4342,(R u1 Z187 1),(R u1 Z187 1)⟩,⟨Z1172,Z5582,Z1172,Z1172⟩,⟨(R u121 Z2125 121),Z6975,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2981 121),(R (R (R Z7852 u47 47) u64 64) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4545 u103 103),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1341,Z5828,Z1341,Z1341⟩,⟨(R u46 (R u42 Z2360 42) 46),Z7177,(R u46 (R u42 Z2360 42) 46),(R u46 (R u42 Z2360 42) 46)⟩,Z3380⟩,⟨⟨(R u78 Z695 78),Z5200,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u86 Z1544 86),(R (R Z6400 u64 64) u128 128),(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨(R Z2665 u123 123),(R (R Z7382 u64 64) u128 128),(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z3690⟩,⟨⟨(R u4 Z989 4),Z5396,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1838 4),Z6758,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2809 53),Z7641,(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4228,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R Z5450 u102 102),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R (R Z1919 u102 102) u103 103),(R Z6871 u47 47),(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨Z2892,(R (R (R Z7704 u31 31) u64 64) u128 128),Z2892,Z2892⟩⟩,⟨⟨(R u15 Z289 15),Z4394,(R u15 Z289 15),(R u15 Z289 15)⟩,⟨(R Z1233 u96 96),(R Z5683 u102 102),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2216,(R Z7024 u47 47),Z2216,Z2216⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R Z544 u79 79),Z4636,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R Z1393 u123 123),Z6006,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z2487,(R Z7229 u31 31),Z2487,Z2487⟩,Z3495⟩,⟨⟨(R u78 Z799 78),(R Z5264 u103 103),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R (R u32 (R Z1630 u31 31) 32) u64 64),(R Z6534 u31 31),(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R u32 (R Z1630 u31 31) 32) u64 64)⟩,⟨(R u124 Z2710 124),(R (R Z7458 u31 31) u47 47),(R u124 Z2710 124),(R u124 Z2710 124)⟩,Z3763⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4266 u102 102),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u86 Z1118 86),Z5498,(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨Z2033,Z6910,Z2033,Z2033⟩,⟨(R u57 Z2921 57),(R (R (R Z7767 u47 47) u64 64) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4480 u102 102),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1282,(R Z5721 u103 103),Z1282,Z1282⟩,⟨(R u42 Z2243 42),(R Z7086 u31 31),(R u42 Z2243 42),(R u42 Z2243 42)⟩,(R (R (R Z3235 u31 31) u47 47) u64 64)⟩,⟨⟨(R u68 Z583 68),Z4672,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1455,Z6150,Z1455,Z1455⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R (R Z7264 u31 31) u64 64) u128 128),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3575⟩,⟨⟨(R u86 Z901 86),Z5312,(R u86 Z901 86),(R u86 Z901 86)⟩,⟨(R (R Z1760 u102 102) u106 106),Z6606,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u117 Z2739 117),Z7502,(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3806⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4306,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R Z1155 u31 31),(R Z5540 u103 103),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨(R (R Z2079 u102 102) u103 103),(R Z6937 u31 31),(R (R Z2079 u102 102) u103 103),(R (R Z2079 u102 102) u103 103)⟩,⟨Z2946,(R (R Z7807 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨Z384,(R Z4508 u102 102),Z384,Z384⟩,⟨Z1325,Z5798,Z1325,Z1325⟩,⟨(R Z2342 u110 110),Z7131,(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3341⟩,⟨⟨Z644,Z4713,Z644,Z644⟩,⟨(R u32 Z1501 32),Z6310,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2613,Z7297,Z2613,Z2613⟩,Z3620⟩,⟨⟨Z967,(R Z5355 u102 102),Z967,Z967⟩,⟨(R Z1816 u103 103),(R (R Z6710 u64 64) u128 128),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u53 Z2756 53),(R (R Z7596 u64 64) u128 128),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z208 65),Z4352,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1178,(R (R Z5656 u102 102) u103 103),Z1178,Z1178⟩,⟨(R u46 (R u42 Z2141 42) 46),(R Z6989 u47 47),(R u46 (R u42 Z2141 42) 46),(R u46 (R u42 Z2141 42) 46)⟩,(R u57 Z3013 57)⟩,⟨⟨(R Z461 u14 14),Z4590,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R Z1364 u31 31),Z5841,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2430,Z7182,Z2430,Z2430⟩,Z3412⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z5214,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1592,(R Z6416 u31 31),Z1592,Z1592⟩,⟨Z2678,(R (R Z7397 u64 64) u128 128),Z2678,Z2678⟩,Z3710⟩,⟨⟨(R u68 Z1004 68),Z5406,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1854 68),Z6781,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2819 53),(R Z7654 u31 31),(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4190,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1013 68),(R Z5419 u102 102),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1863 68),Z6796,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2834 117),(R (R Z7672 u64 64) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u65 Z219 65),Z4363,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u32 Z1191 32),(R (R Z5662 u102 102) u103 103),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u42 Z2151 42),(R Z7002 u31 31),(R u42 Z2151 42),(R u42 Z2151 42)⟩,(R u124 Z3094 124)⟩,⟨⟨Z493,Z4604,Z493,Z493⟩,⟨Z1372,Z5848,Z1372,Z1372⟩,⟨(R Z2450 u79 79),Z7192,(R Z2450 u79 79),(R Z2450 u79 79)⟩,Z3422⟩,⟨⟨(R u15 Z716 15),(R (R Z5247 u102 102) u103 103),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R (R Z1602 u79 79) u96 96),(R (R Z6448 u64 64) u128 128),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨(R u124 Z2697 124),(R (R Z7433 u64 64) u128 128),(R u124 Z2697 124),(R u124 Z2697 124)⟩,Z3727⟩⟩,⟨⟨⟨Z35,Z4238,Z35,Z35⟩,⟨(R u117 Z1069 117),(R Z5462 u103 103),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1937,Z6885,Z1937,Z1937⟩,⟨Z2904,(R (R Z7732 u64 64) u128 128),Z2904,Z2904⟩⟩,⟨⟨Z310,Z4404,Z310,Z310⟩,⟨(R u57 Z1250 57),(R Z5689 u102 102),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2224,Z7037,Z2224,Z2224⟩,Z3158⟩,⟨⟨(R u4 Z555 4),Z4648,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u32 Z1406 32),(R Z6065 u31 31),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R (R Z2503 u110 110) u128 128),Z7242,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z3539⟩,⟨⟨(R u65 Z845 65),Z5288,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1692 65),(R (R Z6566 u64 64) u128 128),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u53 Z2724 53),(R Z7471 u47 47),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3784⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4280,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u86 Z1124 86),(R Z5524 u102 102),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z2040,Z6920,Z2040,Z2040⟩,⟨(R u121 Z2931 121),(R (R (R Z7781 u31 31) u64 64) u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4488 u102 102),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1302,(R Z5733 u103 103),Z1302,Z1302⟩,⟨(R u124 Z2274 124),Z7107,(R u124 Z2274 124),(R u124 Z2274 124)⟩,(R (R Z3260 u123 123) u128 128)⟩,⟨⟨(R u68 Z592 68),Z4685,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1473 u31 31),Z6182,(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨Z2583,Z7276,Z2583,Z2583⟩,Z3593⟩,⟨⟨Z935,(R Z5328 u102 102),Z935,Z935⟩,⟨Z1770,(R (R Z6650 u64 64) u128 128),Z1770,Z1770⟩,⟨(R u117 Z2744 117),Z7526,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3828⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4321 u102 102),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1161,Z5564,Z1161,Z1161⟩,⟨(R u57 (R u42 Z2086 42) 57),(R (R Z6945 u64 64) u128 128),(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R u57 Z2955 57),(R (R Z7826 u64 64) u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4524 u103 103),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1331,Z5809,Z1331,Z1331⟩,⟨(R u46 (R u42 Z2349 42) 46),(R (R (R Z7144 u31 31) u64 64) u128 128),(R u46 (R u42 Z2349 42) 46),(R u46 (R u42 Z2349 42) 46)⟩,Z3357⟩,⟨⟨(R u78 Z681 78),Z4729,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u86 Z1531 86),(R (R Z6348 u64 64) u128 128),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨Z2639,(R Z7304 u47 47),Z2639,Z2639⟩,Z3675⟩,⟨⟨(R u4 Z976 4),(R Z5366 u103 103),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1827 4),(R Z6722 u31 31),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2781 117),(R (R Z7611 u64 64) u128 128),(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4208 u102 102),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u53 Z1036 53),Z5425,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u53 Z1874 53),Z6821,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2847 117),(R (R Z7687 u64 64) u128 128),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R Z250 u14 14),(R Z4373 u102 102),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u86 Z1209 86),(R Z5675 u102 102),(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨Z2189,(R (R (R Z7008 u31 31) u64 64) u128 128),Z2189,Z2189⟩,(R (R u124 (R Z3101 u123 123) 124) u128 128)⟩,⟨⟨Z517,Z4616,Z517,Z517⟩,⟨Z1379,Z5858,Z1379,Z1379⟩,⟨Z2454,Z7197,Z2454,Z2454⟩,Z3462⟩,⟨⟨(R (R (R u15 Z731 15) u31 31) u47 47),(R Z5253 u102 102),(R (R (R u15 Z731 15) u31 31) u47 47),(R (R (R u15 Z731 15) u31 31) u47 47)⟩,⟨(R u32 Z1617 32),(R (R Z6490 u64 64) u128 128),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u124 Z2701 124),(R Z7441 u47 47),(R u124 Z2701 124),(R u124 Z2701 124)⟩,Z3737⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4248,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u86 Z1108 86),Z5482,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z1947,Z6895,Z1947,Z1947⟩,⟨(R Z2909 u128 128),Z7749,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),Z4414,(R (R Z332 u79 79) u103 103),(R (R Z332 u79 79) u103 103)⟩,⟨(R u121 Z1270 121),(R Z5698 u102 102),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2233,(R Z7050 u47 47),Z2233,Z2233⟩,(R Z3206 u128 128)⟩,⟨⟨(R u4 Z563 4),Z4660,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u124 Z1424 124),(R (R Z6098 u64 64) u128 128),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7252,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3546⟩,⟨⟨Z859,Z5294,Z859,Z859⟩,⟨(R u65 Z1703 65),(R Z6582 u31 31),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u53 Z2729 53),(R (R Z7478 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3791⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4290,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u86 Z1128 86),(R Z5528 u102 102),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z2053,Z6924,Z2053,Z2053⟩,⟨(R u121 Z2939 121),(R (R (R (R Z7795 u31 31) u47 47) u64 64) u128 128),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4496 u102 102),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1313,(R Z5742 u103 103),Z1313,Z1313⟩,⟨(R u124 Z2287 124),Z7118,(R u124 Z2287 124),(R u124 Z2287 124)⟩,Z3321⟩,⟨⟨(R u15 Z613 15),Z4692,(R u15 Z613 15),(R u15 Z613 15)⟩,⟨Z1485,(R (R Z6230 u64 64) u128 128),Z1485,Z1485⟩,⟨Z2602,(R (R Z7282 u64 64) u128 128),Z2602,Z2602⟩,Z3598⟩,⟨⟨Z948,Z5333,Z948,Z948⟩,⟨Z1788,(R (R Z6670 u64 64) u128 128),Z1788,Z1788⟩,⟨(R u117 Z2749 117),(R (R Z7545 u64 64) u128 128),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3832⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4336,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1165,Z5575,Z1165,Z1165⟩,⟨(R u57 Z2102 57),Z6964,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u124 (R u121 Z2976 121) 124),(R (R (R Z7841 u47 47) u64 64) u128 128),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4536 u103 103),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1338,Z5821,Z1338,Z1338⟩,⟨(R u46 (R u42 Z2354 42) 46),(R (R (R Z7171 u47 47) u64 64) u128 128),(R u46 (R u42 Z2354 42) 46),(R u46 (R u42 Z2354 42) 46)⟩,Z3375⟩,⟨⟨(R u78 Z689 78),Z5194,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u86 Z1535 86),Z6370,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R Z2661 u123 123),(R (R Z7342 u64 64) u128 128),(R Z2661 u123 123),(R Z2661 u123 123)⟩,Z3684⟩,⟨⟨(R u4 Z984 4),Z5388,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1834 4),Z6738,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 (R u86 Z2788 86) 117),Z7633,(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4222,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u117 (R u86 Z1053 86) 117),(R Z5446 u102 102),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨(R u53 Z1891 53),(R (R (R Z6855 u31 31) u64 64) u128 128),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R Z2881 u64 64),(R (R Z7696 u64 64) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u86 (R u78 Z262 78) 86),Z4388,(R u86 (R u78 Z262 78) 86),(R u86 (R u78 Z262 78) 86)⟩,⟨Z1218,(R Z5680 u102 102),Z1218,Z1218⟩,⟨(R Z2210 u47 47),(R Z7019 u47 47),(R Z2210 u47 47),(R Z2210 u47 47)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R Z540 u79 79),Z4626,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R Z1390 u123 123),Z5868,(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨Z2472,Z7220,Z2472,Z2472⟩,Z3489⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R Z5259 u103 103),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R u32 (R Z1627 u31 31) 32),Z6526,(R u32 (R Z1627 u31 31) 32),(R u32 (R Z1627 u31 31) 32)⟩,⟨(R u124 Z2706 124),(R Z7453 u31 31),(R u124 Z2706 124),(R u124 Z2706 124)⟩,Z3756⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4258,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u86 Z1115 86),Z5493,(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨(R Z2003 u47 47),Z6907,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u57 Z2917 57),Z7761,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4472 u102 102) u103 103),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u121 Z1277 121),(R Z5704 u102 102),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2240 u123 123),Z7077,(R Z2240 u123 123),(R Z2240 u123 123)⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨(R u68 Z577 68),Z4668,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u124 Z1436 124),Z6130,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7259 u31 31),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3564⟩,⟨⟨(R u86 Z895 86),Z5303,(R u86 Z895 86),(R u86 Z895 86)⟩,⟨(R u42 Z1729 42),(R (R (R Z6597 u31 31) u64 64) u128 128),(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R u53 Z2736 53),(R Z7492 u31 31),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3799⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4298,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R Z1151 u31 31),(R Z5535 u103 103),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨Z2076,Z6934,Z2076,Z2076⟩,⟨(R u121 Z2943 121),Z7801,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4505 u102 102),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1319,(R Z5752 u103 103),Z1319,Z1319⟩,⟨Z2332,(R (R Z7127 u64 64) u128 128),Z2332,Z2332⟩,Z3333⟩,⟨⟨(R u78 Z633 78),Z4704,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1498,Z6298,Z1498,Z1498⟩,⟨Z2609,(R (R Z7292 u64 64) u128 128),Z2609,Z2609⟩,Z3615⟩,⟨⟨Z961,Z5339,Z961,Z961⟩,⟨(R Z1813 u103 103),(R (R Z6688 u64 64) u128 128),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2753,(R Z7579 u31 31),Z2753,Z2753⟩,Z3839⟩⟩,⟨⟨⟨(R u65 Z202 65),Z4344,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1175,Z5586,Z1175,Z1175⟩,⟨(R u121 Z2126 121),Z6977,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u57 Z3010 57)⟩,⟨⟨(R u65 Z431 65),(R Z4546 u103 103),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1349,Z5830,Z1349,Z1349⟩,⟨(R u46 Z2362 46),Z7178,(R u46 Z2362 46),(R u46 Z2362 46)⟩,Z3382⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z5201,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R u78 Z1545 78),Z6410,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2666,Z7383,Z2666,Z2666⟩,Z3691⟩,⟨⟨(R u4 Z990 4),Z5399,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1848 68),(R Z6761 u47 47),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2810 53),(R (R Z7642 u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4230,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1062 117),(R Z5452 u102 102),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1925,(R (R Z6873 u64 64) u128 128),Z1925,Z1925⟩,⟨Z2895,Z7710,Z2895,Z2895⟩⟩,⟨⟨(R u15 Z290 15),Z4396,(R u15 Z290 15),(R u15 Z290 15)⟩,⟨Z1235,(R Z5685 u102 102),Z1235,Z1235⟩,⟨Z2217,(R (R Z7026 u64 64) u128 128),Z2217,Z2217⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R Z545 u79 79),Z4641,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1394,(R (R Z6026 u64 64) u128 128),Z1394,Z1394⟩,⟨Z2489,Z7231,Z2489,Z2489⟩,Z3498⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R Z5266 u103 103),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R (R u32 (R Z1631 u31 31) 32) u64 64),Z6544,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R u32 (R Z1631 u31 31) 32) u64 64)⟩,⟨Z2715,(R (R (R Z7460 u31 31) u64 64) u128 128),Z2715,Z2715⟩,Z3775⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4268 u102 102),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u86 Z1119 86),Z5504,(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z2034,Z6911,Z2034,Z2034⟩,⟨(R u57 Z2922 57),(R (R Z7768 u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4481 u102 102),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1288,(R Z5723 u103 103),Z1288,Z1288⟩,⟨(R u42 Z2244 42),Z7087,(R u42 Z2244 42),(R u42 Z2244 42)⟩,(R (R Z3237 u31 31) u47 47)⟩,⟨⟨(R u68 Z586 68),Z4674,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1464,Z6162,Z1464,Z1464⟩,⟨Z2560,Z7266,Z2560,Z2560⟩,Z3577⟩,⟨⟨(R u86 Z903 86),(R Z5315 u102 102),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R Z1762 u106 106),Z6622,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u117 Z2740 117),(R Z7503 u31 31),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3808⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4308,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1156,Z5551,Z1156,Z1156⟩,⟨(R (R Z2080 u102 102) u103 103),Z6938,(R (R Z2080 u102 102) u103 103),(R (R Z2080 u102 102) u103 103)⟩,⟨(R u57 Z2951 57),(R (R Z7811 u64 64) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z387,(R Z4509 u102 102),Z387,Z387⟩,⟨Z1326,Z5800,Z1326,Z1326⟩,⟨(R Z2344 u110 110),Z7132,(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3351⟩,⟨⟨Z645,Z4714,Z645,Z645⟩,⟨(R u32 Z1504 32),Z6322,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2621,(R Z7298 u31 31),Z2621,Z2621⟩,Z3641⟩,⟨⟨Z968,(R Z5356 u102 102),Z968,Z968⟩,⟨(R Z1817 u103 103),(R (R Z6712 u64 64) u128 128),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u53 Z2758 53),(R Z7597 u31 31),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z212 65),Z4354,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1179,(R (R Z5657 u102 102) u103 103),Z1179,Z1179⟩,⟨(R u46 (R u42 Z2143 42) 46),(R (R Z6991 u64 64) u128 128),(R u46 (R u42 Z2143 42) 46),(R u46 (R u42 Z2143 42) 46)⟩,(R u57 Z3014 57)⟩,⟨⟨(R u78 Z467 78),Z4592,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R Z1367 u31 31),Z5842,(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨Z2433,Z7183,Z2433,Z2433⟩,Z3413⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z5216,(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨Z1594,Z6422,Z1594,Z1594⟩,⟨(R Z2690 u60 60),(R (R Z7410 u64 64) u128 128),(R Z2690 u60 60),(R Z2690 u60 60)⟩,Z3718⟩,⟨⟨(R u68 Z1006 68),Z5410,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1857 68),Z6785,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2820 53),(R (R (R Z7659 u31 31) u64 64) u128 128),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3910⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29612 ok29612)
