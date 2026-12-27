import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1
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
private def s35924 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3326231) (lf 972880884343177248) (lf 90117)) (node (lf 8412490009117514285188) (lf 1008926172224684122) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 97322144410151951708749891) (lf 8043744288718243676218) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 57731273252903) (lf 1022425977399590938) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 7379454317793767374980) (lf 3342673) (lf 1153040264211398712) (lf 7379454317793767374980)) (node (lf 130304812916909) (lf 819749698234925100) (lf 130304812916909) (lf 130304812916909)) (node (lf 6107521035) (lf 9371972922318135263308) (lf 6107521035) (lf 6107521035)) (node (lf 8389533805) (lf 140754334187576) (lf 8389533805) (lf 8389533805))) (node (node (lf 14161240211) (lf 3416479) (lf 14161240211) (lf 14161240211)) (node (lf 31339638579221) (lf 8264979113515059462196) (lf 31339638579221) (lf 31339638579221)) (node (lf 14698569875) (lf 8412724223781565628506) (lf 14698569875) (lf 14698569875)) (node (lf 679987) (lf 846758103335731214) (lf 679987) (lf 679987))) (node (node (lf 12684894357) (lf 1035927978779656246) (lf 12684894357) (lf 12684894357)) (node (lf 66524279119913) (lf 918834387595395126) (lf 66524279119913) (lf 66524279119913)) (node (lf 6510305367) (lf 103363489062924) (lf 6510305367) (lf 6510305367)) (node (lf 2056411) (lf 5903651740395191353366) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1335435) (lf 3440941) (lf 8560081973902582349860) (lf 1335435)) (node (lf 2751782949) (lf 123154362990688) (lf 2751782949) (lf 2751782949)) (node (lf 125907840344261) (lf 8486511182484352008250) (lf 125907840344261) (lf 125907840344261)) (node (lf 66528037642341) (lf 1022431475360464928) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1155085) (lf 3318163) (lf 1153040264614051902) (lf 1155085)) (node (lf 16040583345) (lf 8265060173910305767468) (lf 16040583345) (lf 16040583345)) (node (lf 14027432139) (lf 1144031961552699470) (lf 14027432139) (lf 14027432139)) (node (lf 16980484301) (lf 1022424880303865918) (lf 16980484301) (lf 16980484301))) (node (node (lf 963853893275631750) (lf 918828890909671468) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 103915996881045) (lf 1135006070466002996) (lf 103915996881045) (lf 103915996881045)) (node (lf 5839052823) (lf 9298239996915272777818) (lf 5839052823) (lf 5839052823)) (node (lf 2007157) (lf 846764700405596174) (lf 2007157) (lf 2007157))) (node (node (lf 270359) (lf 1008908577555300357) (lf 270359) (lf 270359)) (node (lf 11585104751532957909018) (lf 8855401025763917086774) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 8523538511) (lf 1022418280012775438) (lf 8523538511) (lf 8523538511)) (node (lf 14093884496544902529086) (lf 846777895082197014) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 122887) (lf 3326265) (lf 8560118003799113007142) (lf 122887)) (node (lf 15637749925) (lf 1144040757645852677) (lf 15637749925) (lf 15637749925)) (node (lf 8486466154191170060422) (lf 963882476215320652) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8855486620552901755048) (lf 1022413883576811558) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1187857) (lf 3228009) (lf 1187857) (lf 1187857)) (node (lf 3288702993) (lf 8486484153190006341676) (lf 3288702993) (lf 3288702993)) (node (lf 1712209) (lf 1144039658134208590) (lf 1712209) (lf 1712209)) (node (lf 1974385) (lf 1022435876628267088) (lf 1974385) (lf 1974385))) (node (node (lf 10805780631) (lf 819754097153851444) (lf 10805780631) (lf 10805780631)) (node (lf 65425170161703) (lf 1008905280631341108) (lf 65425170161703) (lf 65425170161703)) (node (lf 8120901719) (lf 9372026976508780085344) (lf 8120901719) (lf 8120901719)) (node (lf 8523817079) (lf 1153029266276384782) (lf 8523817079) (lf 8523817079))) (node (node (lf 270353) (lf 1135019265209892940) (lf 270353) (lf 270353)) (node (lf 12685058221) (lf 8855464076158700388406) (lf 12685058221) (lf 12685058221)) (node (lf 141302345441489) (lf 103364025933844) (lf 141302345441489) (lf 141302345441489)) (node (lf 141304291786976) (lf 1153018271965249562) (lf 141304291786976) (lf 141304291786976)))) (node (node (node (lf 598057) (lf 3293509) (lf 1153029268558086192) (lf 598057)) (node (lf 12550758563) (lf 7527082324569524437036) (lf 12550758563) (lf 12550758563)) (node (lf 14564270279) (lf 8265123241897275113548) (lf 14564270279) (lf 14564270279)) (node (lf 109412288176133264657432618) (lf 1022435874480783408) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 14026940557) (lf 3473779) (lf 14026940557) (lf 14026940557)) (node (lf 3959857203) (lf 1135001672419835948) (lf 3959857203) (lf 3959857203)) (node (lf 1080987069898653896) (lf 8486511197877514797142) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 141303419314353) (lf 5903633720499123699724) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 12550627475) (lf 1144013269854748677) (lf 12550627475) (lf 12550627475)) (node (lf 135802505322647) (lf 7527109351664846848054) (lf 135802505322647) (lf 135802505322647)) (node (lf 12765696388194831515674) (lf 1135039055815180400) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 16577650871) (lf 7969714097152671875092) (lf 16577650871) (lf 16577650871))) (node (node (lf 8338730055520019054755) (lf 9060679758) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12819325111) (lf 8265060181606887161914) (lf 12819325111) (lf 12819325111)) (node (lf 64328477483045) (lf 1022431474689376278) (lf 64328477483045) (lf 64328477483045)) (node (lf 3293449) (lf 7231862355198526914592) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 286727) (lf 3195173) (lf 1153025968949411872) (lf 286727)) (node (lf 1368103) (lf 1026940570868416602) (lf 1368103) (lf 1368103)) (node (lf 13624729795) (lf 8855401027962940342330) (lf 13624729795) (lf 13624729795)) (node (lf 128108608413863) (lf 1022407286104293408) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 2885787659) (lf 3490133) (lf 936853188714823742) (lf 2885787659)) (node (lf 8707709976289488486564) (lf 837764093925867564) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14698504387) (lf 1080976068808933452) (lf 14698504387) (lf 14698504387)) (node (lf 7315693645) (lf 107764756799556) (lf 7315693645) (lf 7315693645))) (node (node (lf 3556974613) (lf 3539325) (lf 3556974613) (lf 3556974613)) (node (lf 11363716797751741530132) (lf 918833285265195060) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 5570600981) (lf 9298167939321234718810) (lf 5570600981) (lf 5570600981)) (node (lf 2007267) (lf 6789077437138304417806) (lf 2007267) (lf 2007267))) (node (node (lf 1548449) (lf 100064484589622) (lf 1548449) (lf 1548449)) (node (lf 101717107974313) (lf 981884780365332534) (lf 101717107974313) (lf 101717107974313)) (node (lf 6510272591) (lf 1022425976460066828) (lf 6510272591) (lf 6510272591)) (node (lf 1711436586065756268) (lf 846761402407534614) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 1597603) (lf 3309873) (lf 7969822192339821985828) (lf 1597603)) (node (lf 3288670245) (lf 1144037459715145824) (lf 3288670245) (lf 3288670245)) (node (lf 1026932878448541828) (lf 9371954898024021098554) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 66527500738601) (lf 140754333990944) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 9887797105876965343236) (lf 3514795) (lf 1153040265150922822) (lf 9887797105876965343236)) (node (lf 12819193999) (lf 963864884029276204) (lf 12819193999) (lf 12819193999)) (node (lf 14027432133) (lf 1080983764853276750) (lf 14027432133) (lf 14027432133)) (node (lf 7584211047) (lf 1044959920871243838) (lf 7584211047) (lf 7584211047))) (node (node (lf 1253401) (lf 981879285692973100) (lf 1253401) (lf 1253401)) (node (lf 9002857885867424759972) (lf 8855401024664405458996) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311441649815) (lf 9372081016405773746266) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121131061) (lf 1153009475066789902) (lf 8121131061) (lf 8121131061))) (node (node (lf 1812127759) (lf 102263507845178) (lf 1812127759) (lf 1812127759)) (node (lf 105016045559963) (lf 8412697182392592056374) (lf 105016045559963) (lf 105016045559963)) (node (lf 1843297) (lf 1022424877082640398) (lf 1843297) (lf 1843297)) (node (lf 9445881521099734106302) (lf 140750106050582) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1171591) (lf 3473723) (lf 140750106181670) (lf 1171591)) (node (lf 1400875) (lf 1135039055815114759) (lf 1400875) (lf 1400875)) (node (lf 4899528773) (lf 1035940071326990412) (lf 4899528773) (lf 4899528773)) (node (lf 909421) (lf 1022421580158320678) (lf 909421) (lf 909421))) (node (node (lf 5435957263) (lf 3359083) (lf 5435957263) (lf 5435957263)) (node (lf 7583703057) (lf 9371927868729675431980) (lf 7583703057) (lf 7583703057)) (node (lf 62127843418185) (lf 1135039055815114830) (lf 62127843418185) (lf 62127843418185)) (node (lf 13577312605488510992432) (lf 140751984681048) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 12416393365) (lf 98964972617780) (lf 12416393365) (lf 12416393365)) (node (lf 93696104730989123407757334) (lf 8855464075059188760628) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8120901705) (lf 1035953266674679908) (lf 8120901705) (lf 8120901705)) (node (lf 8523800679) (lf 1153049057485979662) (lf 8523800679) (lf 8523800679))) (node (node (lf 15100813457) (lf 1144026464598868044) (lf 15100813457) (lf 15100813457)) (node (lf 1135011022429913260) (lf 8855473083357955145782) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1153045214162190496) (lf 1022425976996937748) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3227907) (lf 1153022670011826202) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1384583) (lf 3227975) (lf 882808893406216248) (lf 1384583)) (node (lf 26941055131661) (lf 8264952087519248678956) (lf 26941055131661) (lf 26941055131661)) (node (lf 15638012101) (lf 981896877006602316) (lf 15638012101) (lf 15638012101)) (node (lf 1941707) (lf 124807187726392) (lf 1941707) (lf 1941707))) (node (node (lf 7674638256168252850316) (lf 3309943) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 3959840803) (lf 819754093462863924) (lf 3959840803) (lf 3959840803)) (node (lf 1080987069898621072) (lf 9371954913417183887446) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 9445818464107210014896) (lf 7674566187574735667212) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 14698373275) (lf 918834388467810358) (lf 14698373275) (lf 14698373275)) (node (lf 9076653869361651925142) (lf 8264979114614571089974) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1126020317460381850) (lf 16845865059) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 66527500640313) (lf 846777894947979284) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 55528894308389) (lf 139647037456462) (lf 55528894308389) (lf 55528894308389)) (node (lf 139650796044470) (lf 918836586618650682) (lf 139650796044470) (lf 139650796044470)) (node (lf 107598678076771388835266596) (lf 140754333909014) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3244301) (lf 8560036935707285307424) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 286739) (lf 3162407) (lf 1153030366995988512) (lf 286739)) (node (lf 10847144912192706764806) (lf 1135026961925505114) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 1613893) (lf 8265123232001670463546) (lf 1613893) (lf 1613893)) (node (lf 8781695141208057757862) (lf 1022418281220735008) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 11476770955) (lf 3293529) (lf 972885284268736580) (lf 11476770955)) (node (lf 8707709976289488437388) (lf 8412553061706957799468) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 44535388872717) (lf 1144026463994839116) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315497005) (lf 124808529936464) (lf 7315497005) (lf 7315497005))) (node (node (lf 810731505810817156) (lf 3441023) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 103915996995749) (lf 8412634130898297126964) (lf 103915996995749) (lf 103915996995749)) (node (lf 1531287650483863572) (lf 1026940569861783642) (lf 1531287650483863572) (lf 1531287650483863572)) (node (lf 2023635) (lf 1153003977508569102) (lf 2023635) (lf 2023635))) (node (node (lf 1548429) (lf 1144014369366392837) (lf 1548429) (lf 1548429)) (node (lf 101717040857240) (lf 1080963973643878454) (lf 101717040857240) (lf 101717040857240)) (node (lf 794703) (lf 140752723214348) (lf 794703) (lf 794703)) (node (lf 208915598835820) (lf 6493974572352735019030) (lf 208915598835820) (lf 208915598835820)))) (node (node (node (lf 172037) (lf 3473717) (lf 140750106165284) (lf 172037)) (node (lf 7046832169) (lf 125352379449351) (lf 7046832169) (lf 7046832169)) (node (lf 98530627489893313900199942) (lf 9298194943326812946490) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108807751456828358694338600) (lf 103365099675684) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 11611021453) (lf 3424613) (lf 11611021453) (lf 11611021453)) (node (lf 855780697633505422) (lf 1135001672419491884) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 15906480269) (lf 1026943867054456910) (lf 15906480269) (lf 15906480269)) (node (lf 7449927759) (lf 1022431477776384068) (lf 7449927759) (lf 7449927759))) (node (node (lf 5972893719) (lf 1080958476085460999) (lf 5972893719) (lf 5972893719)) (node (lf 9002857885867424645268) (lf 8486484157588052852788) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1108004270019068102) (lf 9298185957018279116896) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 958565) (lf 846777894545326094) (lf 958565) (lf 958565))) (node (node (lf 221199) (lf 1144016568860000314) (lf 221199) (lf 221199)) (node (lf 9224218816401005428890) (lf 9298140897932261146678) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 53332287299617) (lf 1044959917650018318) (lf 53332287299617) (lf 53332287299617)) (node (lf 141304359002353) (lf 1153049058022850582) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 204807) (lf 3375425) (lf 8560118009296671146032) (lf 204807)) (node (lf 10994520700901422022666) (lf 138546787581957) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 5436416069) (lf 8043744298613848326220) (lf 5436416069) (lf 5436416069)) (node (lf 892971) (lf 1022435873809694758) (lf 892971) (lf 892971))) (node (node (lf 3288604689) (lf 3375473) (lf 3288604689) (lf 3288604689)) (node (lf 16174686381) (lf 9298167914032467279916) (lf 16174686381) (lf 16174686381)) (node (lf 101553901283135817486237712) (lf 1144052852273938510) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 141303419363537) (lf 140754334580840) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 14564139161) (lf 1035926879268028468) (lf 14564139161) (lf 14564139161)) (node (lf 105015777091735) (lf 1035926878395613236) (lf 105015777091735) (lf 105015777091735)) (node (lf 123159866687688) (lf 9372026978707803340900) (lf 123159866687688) (lf 123159866687688)) (node (lf 7986798647) (lf 5903651739295679725588) (lf 7986798647) (lf 7986798647))) (node (node (lf 2885984291) (lf 119852807864327) (lf 2885984291) (lf 2885984291)) (node (lf 8523341883) (lf 9298239977124063477814) (lf 8523341883) (lf 8523341883)) (node (lf 811075) (lf 140752723279892) (lf 811075) (lf 811075)) (node (lf 3416479) (lf 140750106083354) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1384581) (lf 3375437) (lf 1044938479991849016) (lf 1384581)) (node (lf 11068532859376786292748) (lf 6863008545114027376684) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1663051) (lf 8855446073854818779212) (lf 1663051) (lf 1663051)) (node (lf 1958059) (lf 1022425979412856888) (lf 1958059) (lf 1958059))) (node (node (lf 1812127763) (lf 3449251) (lf 1812127763) (lf 1812127763)) (node (lf 12148170915) (lf 8412535051706494795828) (lf 12148170915) (lf 12148170915)) (node (lf 745555) (lf 1035945570093285462) (lf 745555) (lf 745555)) (node (lf 9445818463007429755056) (lf 846777894411108364) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1319067) (lf 963870381587218439) (lf 1319067) (lf 1319067)) (node (lf 1515577) (lf 9297996782744185028662) (lf 1515577) (lf 1515577)) (node (lf 16980336845) (lf 1022399588180606988) (lf 16980336845) (lf 16980336845)) (node (lf 113643491687329514818043960) (lf 1153022669609173012) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 88255274414891845003001860) (lf 1026938371845161046) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 3825606689) (lf 981886979388588090) (lf 3825606689) (lf 3825606689)) (node (lf 130307497435301) (lf 1022408385213284378) (lf 130307497435301) (lf 130307497435301)) (node (lf 3178773) (lf 846777895753285664) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1138823) (lf 3326247) (lf 8560262115688654241824) (lf 1138823)) (node (lf 127005875298467) (lf 1144034161180262490) (lf 127005875298467) (lf 127005875298467)) (node (lf 6778593349) (lf 981886981401952314) (lf 6778593349) (lf 6778593349)) (node (lf 66527500755045) (lf 1022421579755667488) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 13624270987) (lf 3440987) (lf 140751448539216) (lf 13624270987)) (node (lf 12819243175) (lf 9371783753541599313964) (lf 12819243175) (lf 12819243175)) (node (lf 12249124497688531386380) (lf 1035945568885194830) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 16175177901) (lf 127558584074344) (lf 16175177901) (lf 16175177901))) (node (node (lf 118207768879251) (lf 819749699107340332) (lf 118207768879251) (lf 118207768879251)) (node (lf 134702859493557) (lf 1008905279020580916) (lf 134702859493557) (lf 134702859493557)) (node (lf 5973401671) (lf 1035947769116541018) (lf 5973401671) (lf 5973401671)) (node (lf 1859795) (lf 7010456380421731205134) (lf 1859795) (lf 1859795))) (node (node (lf 4228128795) (lf 918836587491065914) (lf 4228128795) (lf 4228128795)) (node (lf 1531963) (lf 8043744286519220420662) (lf 1531963) (lf 1531963)) (node (lf 745559) (lf 1022405085873045518) (lf 745559) (lf 745559)) (node (lf 17249050813) (lf 7969714098252183502870) (lf 17249050813) (lf 17249050813)))) (node (node (node (lf 1220741) (lf 3424567) (lf 1153040262869221412) (lf 1220741)) (node (lf 12416524455) (lf 1144039658604183652) (lf 12416524455) (lf 12416524455)) (node (lf 127008023060679) (lf 9372026955618059157562) (lf 127008023060679) (lf 127008023060679)) (node (lf 132506789404841) (lf 1022431475628900388) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1171471) (lf 3359079) (lf 1171471) (lf 1171471)) (node (lf 1071961176731336846) (lf 963864886311043116) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 7449747535) (lf 1144037459110920270) (lf 7449747535) (lf 7449747535)) (node (lf 1974511) (lf 1022431477910601798) (lf 1974511) (lf 1974511))) (node (node (lf 3825475609) (lf 1135001672419213319) (lf 3825475609) (lf 3825475609)) (node (lf 65425170178103) (lf 9371927873127721943092) (lf 65425170178103) (lf 65425170178103)) (node (lf 1108004270018969750) (lf 9298194964217533874272) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 16980549813) (lf 972880883135217678) (lf 16980549813) (lf 16980549813))) (node (node (lf 516119) (lf 1008918475777507404) (lf 516119) (lf 516119)) (node (lf 139100906021045) (lf 1008906380142968886) (lf 139100906021045) (lf 139100906021045)) (node (lf 15101272225) (lf 1022405086275698708) (lf 15101272225) (lf 15101272225)) (node (lf 1157564759124345056) (lf 7010483408616565243930) (lf 1157564759124345056) (lf 1157564759124345056)))) (node (node (node (lf 335889) (lf 3506497) (lf 972880885416919088) (lf 335889)) (node (lf 11611234443) (lf 139646903238776) (lf 11611234443) (lf 11611234443)) (node (lf 7047094345) (lf 8855401037858544992332) (lf 7047094345) (lf 7047094345)) (node (lf 811083) (lf 103365904982064) (lf 811083) (lf 811083))) (node (node (lf 10805715087) (lf 3506545) (lf 10805715087) (lf 10805715087)) (node (lf 132503030833297) (lf 1035922480349102124) (lf 132503030833297) (lf 132503030833297)) (node (lf 132506252353741) (lf 981902374564741206) (lf 132506252353741) (lf 132506252353741)) (node (lf 141303419347153) (lf 5903624713299868942348) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 6107127819) (lf 98964972961844) (lf 6107127819) (lf 6107127819)) (node (lf 135802102669463) (lf 9372026952319524274228) (lf 135802102669463) (lf 135802102669463)) (node (lf 1008925627905540248) (lf 1080990362460094566) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 17114783959) (lf 6789122476433113088020) (lf 17114783959) (lf 17114783959))) (node (node (lf 11208532131) (lf 126452897726542) (lf 11208532131) (lf 11208532131)) (node (lf 4228341815) (lf 9372080996614564446262) (lf 4228341815) (lf 4228341815)) (node (lf 1859779) (lf 103364160151574) (lf 1859779) (lf 1859779)) (node (lf 3178761) (lf 1153035864151556122) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1646737) (lf 3178833) (lf 7969876246530466807864) (lf 1646737)) (node (lf 103915728511141) (lf 8264961094718503436332) (lf 103915728511141) (lf 103915728511141)) (node (lf 5167996939) (lf 8486529206778466173004) (lf 5167996939) (lf 5167996939)) (node (lf 1663147) (lf 1044959920468590648) (lf 1663147) (lf 1663147))) (node (node (lf 10403111059) (lf 3187075) (lf 10403111059) (lf 10403111059)) (node (lf 12282388627) (lf 7527109350565335220276) (lf 12282388627) (lf 12282388627)) (node (lf 14698602707) (lf 9372026971011221946454) (lf 14698602707) (lf 14698602707)) (node (lf 974947) (lf 882808890453426188) (lf 974947) (lf 974947))) (node (node (lf 12684845197) (lf 981884783385329718) (lf 12684845197) (lf 12684845197)) (node (lf 8120639543) (lf 8043699250522946633782) (lf 8120639543) (lf 8120639543)) (node (lf 1843405) (lf 1022408384273760268) (lf 1843405) (lf 1843405)) (node (lf 1007707) (lf 1153025968144105492) (lf 1007707) (lf 1007707))) (node (node (lf 125906229436579) (lf 117656804851798) (lf 125906229436579) (lf 125906229436579)) (node (lf 1441185969377509408) (lf 1080966172667134010) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 8707908163813707907236) (lf 124807187480602) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3293461) (lf 8560118000500578123808) (lf 3293461) (lf 3293461)))))) (node (node (node (node (node (lf 286725) (lf 3359011) (lf 140750106132512) (lf 286725)) (node (lf 8412526037914533249156) (lf 1008926169741606919) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13356277955) (lf 8265105217603160948794) (lf 13356277955) (lf 13356277955)) (node (lf 108203214782563847118798918) (lf 1022431474957811738) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1138699) (lf 3375445) (lf 1153049060304551992) (lf 1138699)) (node (lf 103915460010125) (lf 9297978762848117375020) (lf 103915460010125) (lf 103915460010125)) (node (lf 13758980291) (lf 8855473095452583051340) (lf 13758980291) (lf 13758980291)) (node (lf 7584194637) (lf 104466221916222) (lf 7584194637) (lf 7584194637))) (node (node (lf 7748434236364146507923) (lf 3441021) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 29140480991253) (lf 837768494790950964) (lf 29140480991253) (lf 29140480991253)) (node (lf 981902380672499858) (lf 8486511200076538052698) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 111830139851395718072385586) (lf 1153002877996924942) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1319061) (lf 1035927978913873974) (lf 1319061) (lf 1319061)) (node (lf 8120639529) (lf 9298077847537477845046) (lf 8120639529) (lf 8120639529)) (node (lf 6510305359) (lf 124807187365900) (lf 6510305359) (lf 6510305359)) (node (lf 2056379) (lf 6125012669280108625942) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1597579) (lf 3457325) (lf 846777896021721124) (lf 1597579)) (node (lf 3288670247) (lf 1144037459110920197) (lf 3288670247) (lf 3288670247)) (node (lf 918844288368394372) (lf 8855446063959214129210) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 62129454227529) (lf 1022435873407041568) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 42334217674763) (lf 3440993) (lf 1153035866970128452) (lf 42334217674763)) (node (lf 16040468623) (lf 8412634126500250615852) (lf 16040468623) (lf 16040468623)) (node (lf 13758980293) (lf 1008926169741606990) (lf 13758980293) (lf 13758980293)) (node (lf 16980484269) (lf 936853182742134846) (lf 16980484269) (lf 16980484269))) (node (node (lf 7896026202252887867526) (lf 94566926106668) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 134702859460773) (lf 1144013269854961716) (lf 134702859460773) (lf 134702859460773)) (node (lf 119311441748167) (lf 9372026973210245202010) (lf 119311441748167) (lf 119311441748167)) (node (lf 8389599349) (lf 7010483402019495477262) (lf 8389599349) (lf 8389599349))) (node (node (lf 4228128783) (lf 1026922978548154426) (lf 4228128783) (lf 4228128783)) (node (lf 11585104751532957843482) (lf 963870383869182006) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 712783) (lf 103363623280654) (lf 712783) (lf 712783)) (node (lf 141304358953151) (lf 7969822184643240591382) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 188423) (lf 3359035) (lf 1153022670817132582) (lf 188423)) (node (lf 12416589993) (lf 1144040758115811430) (lf 12416589993) (lf 12416589993)) (node (lf 1035945575462789254) (lf 981896874993238092) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1049465172316979368) (lf 1022418281623388198) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1140973581) (lf 3260777) (lf 1140973581) (lf 1140973581)) (node (lf 7583703085) (lf 8855419034664868462636) (lf 7583703085) (lf 7583703085)) (node (lf 53331750412365) (lf 1135033558256894030) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129856716849) (lf 1044959922079203408) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 12416393367) (lf 819754097288069172) (lf 12416393367) (lf 12416393367)) (node (lf 93694038668630720082395158) (lf 9298167918430513791028) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 66526963769431) (lf 1135030259722158176) (lf 66526963769431) (lf 66526963769431)) (node (lf 8121147495) (lf 1153030365788028942) (lf 8121147495) (lf 8121147495))) (node (node (lf 794657) (lf 1144026463994478597) (lf 794657) (lf 794657)) (node (lf 139100905971885) (lf 1026920778652483638) (lf 139100905971885) (lf 139100905971885)) (node (lf 123709622460577) (lf 124807187431444) (lf 123709622460577) (lf 123709622460577)) (node (lf 141304157569248) (lf 846777895350632474) (lf 141304157569248) (lf 141304157569248)))) (node (node (node (lf 79791760605869320014184452) (lf 3342661) (lf 1153035865627951152) (lf 79791760605869320014184452)) (node (lf 12550758539) (lf 810742496161595436) (lf 12550758539) (lf 12550758539)) (node (lf 15638012103) (lf 8412697194487219961932) (lf 15638012103) (lf 15638012103)) (node (lf 1958125) (lf 1044959919931719728) (lf 1958125) (lf 1958125))) (node (node (lf 11879587985) (lf 3506547) (lf 11879587985) (lf 11879587985)) (node (lf 3557187619) (lf 1144008871808794668) (lf 3557187619) (lf 3557187619)) (node (lf 1008921229187940496) (lf 8855446079352376918102) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 132506789224625) (lf 5903651734897633214476) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14698111123) (lf 1144013270325116980) (lf 14698111123) (lf 14698111123)) (node (lf 135801968320663) (lf 837769591484006454) (lf 135801968320663) (lf 135801968320663)) (node (lf 14698569931) (lf 1144046255204139120) (lf 14698569931) (lf 14698569931)) (node (lf 66528440295513) (lf 1153009475469443092) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1351717) (lf 138547525812302) (lf 1351717) (lf 1351717)) (node (lf 140200551866551) (lf 8412634134196832010298) (lf 140200551866551) (lf 140200551866551)) (node (lf 57731139018789) (lf 1022435872735952918) (lf 57731139018789) (lf 57731139018789)) (node (lf 3326217) (lf 7674584212968361459744) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 155659) (lf 3227941) (lf 1153029267484344352) (lf 155659)) (node (lf 10846928731713944436742) (lf 1035947770123173978) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 14161600707) (lf 963872582892437562) (lf 14161600707) (lf 14161600707)) (node (lf 135805189808295) (lf 1022408385615937568) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1812062219) (lf 3178841) (lf 972881985733853246) (lf 1812062219)) (node (lf 8707655931444491223180) (lf 7896044227642150830124) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14698504331) (lf 9298239989218691383372) (lf 14698504331) (lf 14698504331)) (node (lf 7315693613) (lf 124807724630084) (lf 7315693613) (lf 7315693613))) (node (node (lf 10182836929063844724740) (lf 3359103) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 11363716796102272647188) (lf 7896125296833490157620) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 5973254165) (lf 9371954915616207143002) (lf 5973254165) (lf 5973254165)) (node (lf 2007251) (lf 846759202847375374) (lf 2007251) (lf 2007251))) (node (node (lf 12684796045) (lf 100063611633671) (lf 12684796045) (lf 12684796045)) (node (lf 101717107974297) (lf 1008906378532208694) (lf 101717107974297) (lf 101717107974297)) (node (lf 8523620439) (lf 1022431474018287628) (lf 8523620439) (lf 8523620439)) (node (lf 208915598884980) (lf 7010456384819777716246) (lf 208915598884980) (lf 208915598884980)))) (node (node (node (lf 7158066364012550996100) (lf 3375413) (lf 8560118002699601379364) (lf 7158066364012550996100)) (node (lf 3825541157) (lf 1035953267547095140) (lf 3825541157) (lf 3825541157)) (node (lf 1026932878649892996) (lf 1026922977675739194) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 66528037642313) (lf 1022408385884373028) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 81000834017446539126980612) (lf 3539297) (lf 1153040265822011472) (lf 81000834017446539126980612)) (node (lf 12819161231) (lf 981879282807193644) (lf 12819161231) (lf 12819161231)) (node (lf 114912724033677) (lf 119854821228622) (lf 114912724033677) (lf 114912724033677)) (node (lf 8523751535) (lf 140752723623998) (lf 8523751535) (lf 8523751535))) (node (node (lf 1677910037) (lf 1026915281966759980) (lf 1677910037) (lf 1677910037)) (node (lf 9002857885867424759956) (lf 963869284357554228) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804250415255) (lf 8486529217773582450784) (lf 135804250415255) (lf 135804250415255)) (node (lf 8389566565) (lf 846767998940528654) (lf 8389566565) (lf 8389566565))) (node (node (lf 4228079639) (lf 1135009369605242938) (lf 4228079639) (lf 4228079639)) (node (lf 105015911276699) (lf 8486484158687564480566) (lf 105015911276699) (lf 105015911276699)) (node (lf 6510288977) (lf 1022425976594284558) (lf 6510288977) (lf 6510288977)) (node (lf 1153061709118619838) (lf 1153030366324899862) (lf 1153061709118619838) (lf 1153061709118619838)))) (node (node (node (lf 1237127) (lf 3506491) (lf 1153035864956862502) (lf 1237127)) (node (lf 3020251171) (lf 1135039056553410672) (lf 3020251171) (lf 3020251171)) (node (lf 5436416071) (lf 112158239735884) (lf 5436416071) (lf 5436416071)) (node (lf 893027) (lf 1022424878693253158) (lf 893027) (lf 893027))) (node (node (lf 2214731789) (lf 3457387) (lf 2214731789) (lf 2214731789)) (node (lf 11216124826914660876304) (lf 8412724198492798189612) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 62128917192781) (lf 1144046255204073550) (lf 62128917192781) (lf 62128917192781)) (node (lf 13577312605488510795824) (lf 140752723837016) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14563877013) (lf 963869285229969460) (lf 14563877013) (lf 14563877013)) (node (lf 105015777091763) (lf 1026919679140855860) (lf 105015777091763) (lf 105015777091763)) (node (lf 8120901657) (lf 9371981942711529554020) (lf 8120901657) (lf 8120901657)) (node (lf 8523800663) (lf 5903633724897170210836) (lf 8523800663) (lf 8523800663))) (node (node (lf 123156108083344) (lf 117656804573262) (lf 123156108083344) (lf 123156108083344)) (node (lf 1564735) (lf 1035927977907241014) (lf 1564735) (lf 1564735)) (node (lf 1859683) (lf 1022431474555158548) (lf 1859683) (lf 1859683)) (node (lf 3260675) (lf 855787293628678170) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1646727) (lf 3260743) (lf 891816092660973624) (lf 1646727)) (node (lf 24741897609229) (lf 810742498980167724) (lf 24741897609229) (lf 24741897609229)) (node (lf 14564335817) (lf 9298140910026889052236) (lf 14564335817) (lf 14564335817)) (node (lf 1941675) (lf 1022421581366280248) (lf 1941675) (lf 1941675))) (node (node (lf 1204243) (lf 3375481) (lf 1204243) (lf 1204243)) (node (lf 3959840787) (lf 7896026217641687826484) (lf 3959840787) (lf 3959840787)) (node (lf 8855446076609772716176) (lf 1026938370838528086) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 8892402629997261095088) (lf 1153009474932572172) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 981886983751221386) (lf 100064484245558) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 9076626847213796245654) (lf 8412553067204515938358) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101288653) (lf 124807724097604) (lf 15101288653) (lf 15101288653)) (node (lf 13872496543863466164312) (lf 7231952420594004721684) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 55528894341157) (lf 981902375571374166) (lf 55528894341157) (lf 55528894341157)) (node (lf 4228325425) (lf 9298077849736501100602) (lf 4228325425) (lf 4228325425)) (node (lf 130307766132901) (lf 1022405086678351898) (lf 130307766132901) (lf 130307766132901)) (node (lf 3260685) (lf 1153012774809681952) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211559) (lf 7969930276531855818784) (lf 77978150488493595035746308)) (node (lf 12282306727) (lf 1144034160575987717) (lf 12282306727) (lf 12282306727)) (node (lf 5167947843) (lf 8412697184591615311930) (lf 5167947843) (lf 5167947843)) (node (lf 9076870067985174806694) (lf 103364831240224) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 13624254603) (lf 3342681) (lf 140750643232836) (lf 13624254603)) (node (lf 11879669927) (lf 8486340038001930223660) (lf 11879669927) (lf 11879669927)) (node (lf 59928551661581) (lf 9372081008709192351820) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175177957) (lf 118759873077336) (lf 16175177957) (lf 16175177957))) (node (node (lf 1237015) (lf 3473791) (lf 1237015) (lf 1237015)) (node (lf 99517816152213) (lf 918833288083767348) (lf 99517816152213) (lf 99517816152213)) (node (lf 1531287650886516756) (lf 9298185953719744233562) (lf 1531287650886516756) (lf 1531287650886516756)) (node (lf 2023603) (lf 5903651735997144842254) (lf 2023603) (lf 2023603))) (node (node (lf 846764701211852940) (lf 1144014369836744758) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 833265998702641304) (lf 100063611830326) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1040481) (lf 1022398488803180558) (lf 1040481) (lf 1040481)) (node (lf 17249050869) (lf 6789122477532624715798) (lf 17249050869) (lf 17249050869)))) (node (node (node (lf 303109) (lf 3522869) (lf 1153025969217847332) (lf 303109)) (node (lf 7046897705) (lf 125353386246244) (lf 7046897705) (lf 7046897705)) (node (lf 98531217821732469624815622) (lf 9371981919621785370682) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108807751488355205487591464) (lf 124807187562532) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 13758505101) (lf 3457381) (lf 13758505101) (lf 13758505101)) (node (lf 1071961176731369638) (lf 1144008871808450604) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 8707800064226900869260) (lf 1080987063388209230) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8523735119) (lf 1022435875822960708) (lf 8523735119) (lf 8523735119))) (node (node (lf 2214797333) (lf 1080958477629521964) (lf 2214797333) (lf 2214797333)) (node (lf 1499191) (lf 8855419039062914973748) (lf 1499191) (lf 1499191)) (node (lf 972895731106496662) (lf 9371972933313251541088) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 7852564533) (lf 1153022669206519822) (lf 7852564533) (lf 7852564533))) (node (node (lf 516123) (lf 1144016568389681159) (lf 516123) (lf 516123)) (node (lf 9224227823600260169882) (lf 9371927874227233570870) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1585320401054597152) (lf 140752723230734) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 141304359002337) (lf 6493974574551758274586) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 335879) (lf 3408193) (lf 1153022671488221232) (lf 335879)) (node (lf 1417387) (lf 138547391594616) (lf 1417387) (lf 1417387)) (node (lf 5973286981) (lf 8265105227498765598796) (lf 5973286981) (lf 5973286981)) (node (lf 909411) (lf 1044959919260631078) (lf 909411) (lf 909411))) (node (node (lf 5436088337) (lf 3408241) (lf 5436088337) (lf 5436088337)) (node (lf 16174686377) (lf 9371954890327439704108) (lf 16174686377) (lf 16174686377)) (node (lf 101553901350691461298454544) (lf 8265123247394833252438) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 141303419363505) (lf 5903597691702104670220) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1269787) (lf 1035926879402246196) (lf 1269787) (lf 1269787)) (node (lf 135802505339063) (lf 9371981916323250487348) (lf 135802505339063) (lf 135802505339063)) (node (lf 1008925627905540248) (lf 1135032458745413732) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 7986667575) (lf 7231817312605183361044) (lf 7986667575) (lf 7986667575))) (node (node (lf 3422855203) (lf 119855827861582) (lf 3422855203) (lf 3422855203)) (node (lf 516151) (lf 9372026953419035902006) (lf 516151) (lf 516151)) (node (lf 811043) (lf 1022405086409916438) (lf 811043) (lf 811043)) (node (lf 3514795) (lf 7674701303260138422298) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1646725) (lf 3457357) (lf 140750106329144) (lf 1646725)) (node (lf 11068532857727317475340) (lf 819749695416352812) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 5302231115) (lf 1008918474770874444) (lf 5302231115) (lf 5302231115)) (node (lf 1859787) (lf 1022431476971077688) (lf 1859787) (lf 1859787))) (node (node (lf 3422773267) (lf 3473785) (lf 3422773267) (lf 3422773267)) (node (lf 12148170899) (lf 819754096281436212) (lf 12148170899) (lf 12148170899)) (node (lf 680003) (lf 9298194958719975735382) (lf 680003) (lf 680003)) (node (lf 974965) (lf 7231952416195958210572) (lf 974965) (lf 974965))) (node (node (lf 10403094669) (lf 981884780365135877) (lf 10403094669) (lf 10403094669)) (node (lf 3825655861) (lf 9371783759039157452854) (lf 3825655861) (lf 3825655861)) (node (lf 1794253) (lf 1022401787203895308) (lf 1794253) (lf 1794253)) (node (lf 13872496542763149099064) (lf 855787293226024980) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 99517145063587) (lf 1035945571099918422) (lf 99517145063587) (lf 99517145063587)) (node (lf 175926021652528) (lf 1008908577555464250) (lf 175926021652528) (lf 175926021652528)) (node (lf 134705543946405) (lf 1022413882771505178) (lf 134705543946405) (lf 134705543946405)) (node (lf 3195157) (lf 7010591498306157215776) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1204359) (lf 3162411) (lf 1153040262600785952) (lf 1204359)) (node (lf 15503646887) (lf 1080987064797626464) (lf 15503646887) (lf 15503646887)) (node (lf 6778626117) (lf 9298140900131284402234) (lf 6778626117) (lf 6778626117)) (node (lf 57731273498697) (lf 1130507970812559392) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 11476885643) (lf 3473755) (lf 140751985410136) (lf 11476885643)) (node (lf 11879637135) (lf 918828887218683948) (lf 11879637135) (lf 11879637135)) (node (lf 12249124496039062568972) (lf 1080981565829988430) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16980484325) (lf 17181409379) (lf 16980484325) (lf 16980484325))) (node (node (lf 118209782161559) (lf 819749699241558060) (lf 118209782161559) (lf 118209782161559)) (node (lf 101716973625493) (lf 1026919677798498356) (lf 101716973625493) (lf 101716973625493)) (node (lf 7986683991) (lf 9298194960918998990938) (lf 7986683991) (lf 7986683991)) (node (lf 1859763) (lf 1153006176531857422) (lf 1859763) (lf 1859763))) (node (node (lf 270363) (lf 102263641718842) (lf 270363) (lf 270363)) (node (lf 34638576115739) (lf 8265105215404137693238) (lf 34638576115739) (lf 34638576115739)) (node (lf 8523571279) (lf 1022407284896333838) (lf 8523571279) (lf 8523571279)) (node (lf 9445872513900345131196) (lf 1153009475603660822) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1351813) (lf 3522871) (lf 6789194543922755797030) (lf 1351813)) (node (lf 15637749927) (lf 1144039658134208519) (lf 15637749927) (lf 15637749927)) (node (lf 127008023044291) (lf 1135009369001230394) (lf 127008023044291) (lf 127008023044291)) (node (lf 132506789388489) (lf 1022435873675477028) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 9961593089371192508422) (lf 3457383) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1071961176328683662) (lf 9298122878036193493036) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 5436465167) (lf 1035953265466703950) (lf 5436465167) (lf 5436465167)) (node (lf 17114718439) (lf 1022435875957178438) (lf 17114718439) (lf 17114718439))) (node (node (lf 5972959257) (lf 1135001673158066220) (lf 5972959257) (lf 5972959257)) (node (lf 31339772698647) (lf 8412724202890844700724) (lf 31339772698647) (lf 31339772698647)) (node (lf 1108003719927611542) (lf 9371981940512506298464) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16443547829) (lf 1044938477173276686) (lf 16443547829) (lf 16443547829))) (node (node (lf 516111) (lf 1026932874152804428) (lf 516111) (lf 516111)) (node (lf 12685107373) (lf 9298167919530025418806) (lf 12685107373) (lf 12685107373)) (node (lf 17248821457) (lf 1022407285298987028) (lf 17248821457) (lf 17248821457)) (node (lf 141304291885296) (lf 7231844337501482516506) (lf 141304291885296) (lf 141304291885296)))) (node (node (node (lf 598033) (lf 3522881) (lf 140750106263600) (lf 598033)) (node (lf 1400995) (lf 139646433427463) (lf 1400995) (lf 1400995)) (node (lf 7047159881) (lf 963882478497087564) (lf 7047159881) (lf 7047159881)) (node (lf 811051) (lf 124807187660848) (lf 811051) (lf 811051))) (node (node (lf 11879456911) (lf 3359091) (lf 11879456911) (lf 11879456911)) (node (lf 1080961228892078224) (lf 9371981911925203976236) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 132505178579089) (lf 9298140915524447191126) (lf 132505178579089) (lf 132505178579089)) (node (lf 141303419347121) (lf 6789068428839538032652) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 6107389979) (lf 98964099989511) (lf 6107389979) (lf 6107389979)) (node (lf 105015642841239) (lf 1135006070466347060) (lf 105015642841239) (lf 105015642841239)) (node (lf 123159866572952) (lf 9372026979807314968678) (lf 123159866572952) (lf 123159866572952)) (node (lf 17114783927) (lf 846764700808249364) (lf 17114783927) (lf 17114783927))) (node (node (lf 11476967587) (lf 131950321729614) (lf 11476967587) (lf 11476967587)) (node (lf 69823216705591) (lf 918836583800078394) (lf 69823216705591) (lf 69823216705591)) (node (lf 1859747) (lf 124807187447830) (lf 1859747) (lf 1859747)) (node (lf 3211529) (lf 1153040262198132762) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1384601) (lf 3211601) (lf 1153029269094957112) (lf 1384601)) (node (lf 97318390243469) (lf 8412535047308448284716) (lf 97318390243469) (lf 97318390243469)) (node (lf 5302214723) (lf 8855464088253328293964) (lf 5302214723) (lf 5302214723)) (node (lf 9224444023323630321834) (lf 140749837197368) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 12013723795) (lf 3219847) (lf 12013723795) (lf 12013723795)) (node (lf 12550824099) (lf 837768491972378676) (lf 12550824099) (lf 12550824099)) (node (lf 14430134467) (lf 1135024762164019286) (lf 14430134467) (lf 14430134467)) (node (lf 974931) (lf 140750105968652) (lf 974931) (lf 974931))) (node (node (lf 1269901) (lf 1008906378532012037) (lf 1269901) (lf 1269901)) (node (lf 3825639465) (lf 8265060179407863906358) (lf 3825639465) (lf 3825639465)) (node (lf 2072801) (lf 1022413881831981068) (lf 2072801) (lf 2072801)) (node (lf 1007675) (lf 7969930269934786052116) (lf 1007675) (lf 1007675))) (node (node (lf 99517413531813) (lf 1135024762902249558) (lf 99517413531813) (lf 99517413531813)) (node (lf 175925618933792) (lf 102262635085882) (lf 175925618933792) (lf 175925618933792)) (node (lf 9003074083391570215076) (lf 1022421579353014298) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3326229) (lf 1153022670414479392) (lf 3326229) (lf 3326229)))))) (node (node (node (node (node (lf 90119) (lf 3424547) (lf 7674701306558673305632) (lf 90119)) (node (lf 8412526040113556504708) (lf 1008926172358901850) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13624713411) (lf 8412679170193105797178) (lf 13624713411) (lf 13624713411)) (node (lf 108203214782563847118798886) (lf 1022435873004388378) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1006739467) (lf 3424597) (lf 882809993186279486) (lf 1006739467)) (node (lf 130303739076749) (lf 9371765739143089799212) (lf 130303739076749) (lf 130303739076749)) (node (lf 14698520779) (lf 1035940072535146572) (lf 14698520779) (lf 14698520779)) (node (lf 7584194605) (lf 124807321976894) (lf 7584194605) (lf 7584194605))) (node (node (lf 1220629) (lf 3473789) (lf 1220629) (lf 1220629)) (node (lf 31339638464533) (lf 9297996781644673400884) (lf 31339638464533) (lf 31339638464533)) (node (lf 5973368901) (lf 8855446081551400173658) (lf 5973368901) (lf 5973368901)) (node (lf 2023669) (lf 5682272792713718054926) (lf 2023669) (lf 2023669))) (node (node (lf 12684894349) (lf 1080963975053443126) (lf 12684894349) (lf 12684894349)) (node (lf 8120639513) (lf 9371864823832450269238) (lf 8120639513) (lf 8120639513)) (node (lf 8523620443) (lf 1022421578413490188) (lf 8523620443) (lf 8523620443)) (node (lf 2072701) (lf 6493947550754970746902) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1335443) (lf 3522861) (lf 7231952429390097743908) (lf 1335443)) (node (lf 3825541159) (lf 1144037459580928096) (lf 3825541159) (lf 3825541159)) (node (lf 8412634141899923931268) (lf 1008908579166224442) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 62129454227497) (lf 1044959918857977888) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 42334217707533) (lf 3473761) (lf 1153040265016705092) (lf 42334217707533)) (node (lf 12819194023) (lf 9298077842039919706156) (lf 12819194023) (lf 12819194023)) (node (lf 112713566560397) (lf 1026940568519524430) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906480301) (lf 1022431477373730878) (lf 15906480301) (lf 15906480301))) (node (node (lf 963870386017198214) (lf 94567060324396) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 134702859460757) (lf 8043744285419708792884) (lf 134702859460757) (lf 134702859460757)) (node (lf 119311441748119) (lf 1135026961187274842) (lf 119311441748119) (lf 119311441748119)) (node (lf 8121131109) (lf 7674566188674247294990) (lf 8121131109) (lf 8121131109))) (node (node (lf 270351) (lf 1080966174076698682) (lf 270351) (lf 270351)) (node (lf 11585104749883086422042) (lf 9298122883533751631926) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1040471) (lf 124807187382286) (lf 1040471) (lf 1040471)) (node (lf 141304358887615) (lf 1153022669743390742) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 319495) (lf 3391803) (lf 855787294433984550) (lf 319495)) (node (lf 15637815465) (lf 1144040757645852679) (lf 15637815465) (lf 15637815465)) (node (lf 1035945575395639430) (lf 1008918473160114252) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1080992019110232232) (lf 103365233893414) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 2214731791) (lf 3309929) (lf 2214731791) (lf 2214731791)) (node (lf 62125695672337) (lf 981879284820557868) (lf 62125695672337) (lf 62125695672337)) (node (lf 62127843434573) (lf 1144040757645852750) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129454063665) (lf 140752723771472) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14563877015) (lf 837768495663366196) (lf 14563877015) (lf 14563877015)) (node (lf 93696104730989123407855654) (lf 9371954894725486215220) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8120967257) (lf 1144037459111116896) (lf 8120967257) (lf 8120967257)) (node (lf 8121147479) (lf 1153035863346249742) (lf 8121147479) (lf 8121147479))) (node (node (lf 6509830169) (lf 1144026464464650316) (lf 6509830169) (lf 6509830169)) (node (lf 16980091061) (lf 9298185933928534933558) (lf 16980091061) (lf 16980091061)) (node (lf 141302345441441) (lf 1022421578950361108) (lf 141302345441441) (lf 141302345441441)) (node (lf 3162371) (lf 7010591495007622332442) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1187975) (lf 3162439) (lf 1153040263674527792) (lf 1187975)) (node (lf 1417261) (lf 7896017206044386557996) (lf 1417261) (lf 1417261)) (node (lf 14027399365) (lf 8486484170782192386124) (lf 14027399365) (lf 14027399365)) (node (lf 1941731) (lf 140752723509296) (lf 1941731) (lf 1941731))) (node (node (lf 14027071633) (lf 3539315) (lf 14027071633) (lf 14027071633)) (node (lf 3959873587) (lf 9372080991117006307372) (lf 3959873587) (lf 3959873587)) (node (lf 1080978823225868432) (lf 1008923972329013334) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 141303419117745) (lf 6051252709085342334988) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 12550627467) (lf 1144013269854748679) (lf 12550627467) (lf 12550627467)) (node (lf 7010591510958326464662) (lf 7896044233139708969014) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14698569883) (lf 9372081028500401651824) (lf 14698569883) (lf 14698569883)) (node (lf 66528440295481) (lf 6789140490831622602772) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 55528357404707) (lf 139646903238734) (lf 55528357404707) (lf 55528357404707)) (node (lf 17114325179) (lf 8486421110491804434490) (lf 17114325179) (lf 17114325179)) (node (lf 107598678076773038304280644) (lf 1044959918186889238) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3178765) (lf 1153011675298037792) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 286731) (lf 3260709) (lf 7674737335355692335136) (lf 286731)) (node (lf 10847144904496058220550) (lf 119855693889626) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14161633475) (lf 9298122885732774887482) (lf 14161633475) (lf 14161633475)) (node (lf 9076870068535266394310) (lf 1022413883174158368) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 9597722763) (lf 3211609) (lf 1044939579771912254) (lf 9597722763)) (node (lf 8707709976289488486540) (lf 8043618180232095678508) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 981896882577490058) (lf 9372026965513663807564) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 8389501005) (lf 108864268427334) (lf 8389501005) (lf 8389501005))) (node (node (lf 12147925139) (lf 3383707) (lf 12147925139) (lf 12147925139)) (node (lf 101716973740197) (lf 8043699249423435006004) (lf 101716973740197) (lf 101716973740197)) (node (lf 1531287650886631492) (lf 8486529214475047567450) (lf 1531287650886631492) (lf 1531287650886631492)) (node (lf 2007219) (lf 7010438366023221690382) (lf 2007219) (lf 2007219))) (node (node (lf 1220749) (lf 1135007170581987382) (lf 1220749) (lf 1220749)) (node (lf 833265998702641304) (lf 1026920777310126134) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 794711) (lf 1022435872064864268) (lf 794711) (lf 794711)) (node (lf 208915598884972) (lf 1153006177068728342) (lf 208915598884972) (lf 208915598884972)))) (node (node (node (lf 1089541) (lf 3391797) (lf 1153022670682914852) (lf 1089541)) (node (lf 7046766629) (lf 1035953267681312868) (lf 7046766629) (lf 7046766629)) (node (lf 1630279) (lf 9298185936127558189114) (lf 1630279) (lf 1630279)) (node (lf 66528037642281) (lf 1022413883442593828) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 9887797121270329483268) (lf 3375461) (lf 1153049061915164752) (lf 9887797121270329483268)) (node (lf 16040386703) (lf 1008900880974069804) (lf 16040386703) (lf 16040386703)) (node (lf 14027432077) (lf 1135026961187029070) (lf 14027432077) (lf 14027432077)) (node (lf 7584211023) (lf 140754334236734) (lf 7584211023) (lf 7584211023))) (node (node (lf 2214797335) (lf 1035922481221517356) (lf 2214797335) (lf 2214797335)) (node (lf 9002839869819446395028) (lf 8265123228703135580212) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 118211661586583) (lf 8855464099248444571744) (lf 118211661586583) (lf 118211661586583)) (node (lf 1024117) (lf 7305658328797149446158) (lf 1024117) (lf 1024117))) (node (node (lf 221207) (lf 1135009369739460666) (lf 221207) (lf 221207)) (node (lf 9224227824150620029098) (lf 8855419040162426601526) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6510288929) (lf 1022431474152505358) (lf 6510288929) (lf 6510288929)) (node (lf 1153061709118554302) (lf 1153035863883120662) (lf 1153061709118554302) (lf 1153061709118554302)))) (node (node (node (lf 1368199) (lf 3522875) (lf 846777896827027504) (lf 1368199)) (node (lf 3959791659) (lf 1144046255673950320) (lf 3959791659) (lf 3959791659)) (node (lf 5973286983) (lf 1135019264605536332) (lf 5973286983) (lf 5973286983)) (node (lf 1007725) (lf 1022425978204897318) (lf 1007725) (lf 1007725))) (node (node (lf 3288473613) (lf 3506539) (lf 3288473613) (lf 3288473613)) (node (lf 11879686313) (lf 8855446056262632734764) (lf 11879686313) (lf 11879686313)) (node (lf 62127843418129) (lf 138546787582030) (lf 62127843418129) (lf 62127843418129)) (node (lf 13577312604388730732592) (lf 140754334449752) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 12416458905) (lf 981883683739484212) (lf 12416458905) (lf 12416458905)) (node (lf 101717107957911) (lf 9371972909123995729972) (lf 101717107957911) (lf 101717107957911)) (node (lf 103972048137830297584074776) (lf 1080989262948466788) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 8523800631) (lf 6789077440436839301140) (lf 8523800631) (lf 8523800631))) (node (node (lf 1335331) (lf 119852807864325) (lf 1335331) (lf 1335331)) (node (lf 4228341815) (lf 9371981917422762115126) (lf 4228341815) (lf 4228341815)) (node (lf 827491) (lf 1022435872601735188) (lf 827491) (lf 827491)) (node (lf 3293443) (lf 936852086921494554) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1187973) (lf 3293511) (lf 936852088934760504) (lf 1187973)) (node (lf 26941055082509) (lf 9297969755648862617644) (lf 26941055082509) (lf 26941055082509)) (node (lf 15638077641) (lf 9371927886321861476428) (lf 15638077641) (lf 15638077641)) (node (lf 1958115) (lf 882806688678707256) (lf 1958115) (lf 1958115))) (node (node (lf 1543675923) (lf 3408249) (lf 1543675923) (lf 1543675923)) (node (lf 12282405043) (lf 8043600170231632674868) (lf 12282405043) (lf 12282405043)) (node (lf 1728595) (lf 9298185951520720978006) (lf 1728595) (lf 1728595)) (node (lf 9445818464107209818288) (lf 6789140486433576091660) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 10805797013) (lf 100064618463286) (lf 10805797013) (lf 10805797013)) (node (lf 9076653869361651826838) (lf 8486340043499488362550) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16980386011) (lf 1022395190134030348) (lf 16980386011) (lf 16980386011)) (node (lf 13872496543863466164280) (lf 7674674278363839266836) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 88253503491431971867082756) (lf 1008923973201428566) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4228325409) (lf 9371864826031473524794) (lf 4228325409) (lf 4228325409)) (node (lf 134705812644005) (lf 1130491477735243802) (lf 134705812644005) (lf 134705812644005)) (node (lf 3326221) (lf 846773497706709024) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1138821) (lf 3227943) (lf 8560226086891635212320) (lf 1138821)) (node (lf 12282290339) (lf 1144034161046044762) (lf 12282290339) (lf 12282290339)) (node (lf 6778560579) (lf 8486484160886587736122) (lf 6778560579) (lf 6778560579)) (node (lf 1908841) (lf 124807187529760) (lf 1908841) (lf 1908841))) (node (node (lf 10403045515) (lf 3359067) (lf 140750777450566) (lf 10403045515)) (node (lf 12819243179) (lf 8855274919476792344620) (lf 12819243179) (lf 12819243179)) (node (lf 12249124497688531386436) (lf 981902372551442510) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16980517101) (lf 124809066807384) (lf 16980517101) (lf 16980517101))) (node (node (lf 5838921751) (lf 3539327) (lf 5838921751) (lf 5838921751)) (node (lf 103916265447589) (lf 9371864822732938641460) (lf 103916265447589) (lf 103916265447589)) (node (lf 1761367) (lf 9371972930014716657754) (lf 1761367) (lf 1761367)) (node (lf 2056419) (lf 6789095451536813932558) (lf 2056419) (lf 2056419))) (node (node (lf 2214813719) (lf 1144014369366392839) (lf 2214813719) (lf 2214813719)) (node (lf 101717040758936) (lf 1135007169977630774) (lf 101717040758936) (lf 101717040758936)) (node (lf 6107619407) (lf 1022399588314824718) (lf 6107619407) (lf 6107619407)) (node (lf 141304224719037) (lf 846764700942467094) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 565253) (lf 3359031) (lf 7969876235535350530084) (lf 565253)) (node (lf 11342766245) (lf 1135032459349426276) (lf 11342766245) (lf 11342766245)) (node (lf 98531217821735768226848774) (lf 1080966173204283450) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 132506789404901) (lf 1022421580024102948) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 13758734477) (lf 3506533) (lf 13758734477) (lf 13758734477)) (node (lf 1071953479747289230) (lf 8265105209906579554348) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 5436465223) (lf 123153356161102) (lf 5436465223) (lf 5436465223)) (node (lf 16175194343) (lf 1044959921273897028) (lf 16175194343) (lf 16175194343))) (node (node (lf 3825410069) (lf 94566926450732) (lf 3825410069) (lf 3825410069)) (node (lf 31339772796967) (lf 981883682867068980) (lf 31339772796967) (lf 31339772796967)) (node (lf 1108004270019068054) (lf 8855473106447699329120) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 958517) (lf 855787292823371790) (lf 958517) (lf 958517))) (node (node (lf 4228046863) (lf 112159246368844) (lf 4228046863) (lf 4228046863)) (node (lf 103916399665325) (lf 8412724203990356328502) (lf 103916399665325) (lf 103916399665325)) (node (lf 15101272273) (lf 1022399588717477908) (lf 15101272273) (lf 15101272273)) (node (lf 141304358904033) (lf 6789122479731647971354) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 204805) (lf 3440961) (lf 855787295105073200) (lf 204805)) (node (lf 11611234467) (lf 138546787581959) (lf 11611234467) (lf 11611234467)) (node (lf 7047028805) (lf 8412679180088710447180) (lf 7047028805) (lf 7047028805)) (node (lf 909387) (lf 140752723427366) (lf 909387) (lf 909387))) (node (node (lf 5436219409) (lf 3457393) (lf 5436219409) (lf 5436219409)) (node (lf 16174686353) (lf 1026915281094344748) (lf 16174686353) (lf 16174686353)) (node (lf 101553901350691461164236816) (lf 8486484176279750525014) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 132507191877809) (lf 846754804666581004) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 3959644179) (lf 1080962875541815348) (lf 3959644179) (lf 3959644179)) (node (lf 101717107859607) (lf 1080962874669400116) (lf 101717107859607) (lf 101717107859607)) (node (lf 123159866687640) (lf 1144039658134372452) (lf 123159866687640) (lf 123159866687640)) (node (lf 113039213253971785714155574) (lf 1153006176934510612) (lf 113039213253971785714155574) (lf 113039213253971785714155574))) (node (node (lf 2886000675) (lf 123154228576334) (lf 2886000675) (lf 2886000675)) (node (lf 8523341879) (lf 1135007169977974838) (lf 8523341879) (lf 8523341879)) (node (lf 1876195) (lf 1022407285433204758) (lf 1876195) (lf 1876195)) (node (lf 3547567) (lf 1153025968546758682) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1253521) (lf 3490125) (lf 7674701319752812838968) (lf 1253521)) (node (lf 97318390292645) (lf 7896026213243641315372) (lf 97318390292645) (lf 97318390292645)) (node (lf 5167996995) (lf 9298167931624653324364) (lf 5167996995) (lf 5167996995)) (node (lf 1859755) (lf 972878681226281016) (lf 1859755) (lf 1859755))) (node (node (lf 10134659219) (lf 3506553) (lf 10134659219) (lf 10134659219)) (node (lf 12550856883) (lf 9297978767246163886132) (lf 12550856883) (lf 12550856883)) (node (lf 679955) (lf 1080981566367072342) (lf 679955) (lf 679955)) (node (lf 958547) (lf 1153022669072302092) (lf 958547) (lf 958547))) (node (node (lf 12684845205) (lf 981884783251111990) (lf 12684845205) (lf 12684845205)) (node (lf 66524279136309) (lf 918834384776822838) (lf 66524279136309) (lf 66524279136309)) (node (lf 2072795) (lf 1022405085738827788) (lf 2072795) (lf 2072795)) (node (lf 1024123) (lf 882808890990297108) (lf 1024123) (lf 1024123))) (node (node (lf 99517413499043) (lf 1080981567373705302) (lf 99517413499043) (lf 99517413499043)) (node (lf 175926021652512) (lf 1026922976333381690) (lf 175926021652512) (lf 175926021652512)) (node (lf 9003074085041039229124) (lf 828747000475746330) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3227925) (lf 7674674284960909033504) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 1597575) (lf 3244331) (lf 1153049058693939232) (lf 1597575)) (node (lf 8486322021408760414342) (lf 1080987064931844192) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 97926681079912863791333380) (lf 9371927876426256826426) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66528037642343) (lf 1022424878290599968) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 13624369291) (lf 3490139) (lf 140753059151976) (lf 13624369291)) (node (lf 16040468647) (lf 7896125292435443646508) (lf 16040468647) (lf 16040468647)) (node (lf 12249124497688531337228) (lf 117655797940302) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 15906676941) (lf 17181728956) (lf 15906676941) (lf 15906676941))) (node (node (lf 118209782145171) (lf 837764097616855084) (lf 118209782145171) (lf 118209782145171)) (node (lf 134702591025317) (lf 1035926877187457076) (lf 134702591025317) (lf 134702591025317)) (node (lf 5973401623) (lf 9371981937213971415130) (lf 5973401623) (lf 5973401623)) (node (lf 1728691) (lf 6125039686479826386958) (lf 1728691) (lf 1728691))) (node (node (lf 2214780943) (lf 963872583764852794) (lf 2214780943) (lf 2214780943)) (node (lf 32439015923739) (lf 8412679167994082541622) (lf 32439015923739) (lf 32439015923739)) (node (lf 745551) (lf 1022408384407977998) (lf 745551) (lf 745551)) (node (lf 2089087) (lf 1153012774138593302) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1613957) (lf 3178809) (lf 8560081975002093977638) (lf 1613957)) (node (lf 11879653541) (lf 1144039658738401380) (lf 11879653541) (lf 11879653541)) (node (lf 963880284776317062) (lf 1144016568390189114) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1080992019110461640) (lf 1044959919126413348) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 9731956875) (lf 3178857) (lf 9731956875) (lf 9731956875)) (node (lf 1450033) (lf 8265123224305089069100) (lf 1450033) (lf 1450033)) (node (lf 5302181903) (lf 125352379449422) (lf 5302181903) (lf 5302181903)) (node (lf 1958119) (lf 1044959921408114758) (lf 1958119) (lf 1958119))) (node (node (lf 5973155865) (lf 1144008871808172037) (lf 5973155865) (lf 5973155865)) (node (lf 65424767508519) (lf 8486511179185817124916) (lf 65424767508519) (lf 65424767508519)) (node (lf 1777753) (lf 1080987063925211232) (lf 1777753) (lf 1777753)) (node (lf 138554908639412) (lf 140750105985038) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 1318945) (lf 1080976069681348684) (lf 1318945) (lf 1318945)) (node (lf 139100906021037) (lf 9371954895824997842998) (lf 139100906021037) (lf 139100906021037)) (node (lf 15101206689) (lf 1022413882368851988) (lf 15101206689) (lf 15101206689)) (node (lf 141304291885280) (lf 7969714100451206758426) (lf 141304291885280) (lf 141304291885280)))) (node (node (node (lf 335897) (lf 3547567) (lf 1153025970023153712) (lf 335897)) (node (lf 1532075) (lf 1144052852273938439) (lf 1532075) (lf 1532075)) (node (lf 13490512069) (lf 9298122895628379537484) (lf 13490512069) (lf 13490512069)) (node (lf 1007659) (lf 1022424879364341808) (lf 1007659) (lf 1007659))) (node (node (lf 14026940559) (lf 3391859) (lf 14026940559) (lf 14026940559)) (node (lf 1466419) (lf 9298239971626505338924) (lf 1466419) (lf 1466419)) (node (lf 132506252353737) (lf 9371927891819419615318) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507057660081) (lf 7231790286609372577804) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 50031738707987) (lf 1135006071070359604) (lf 50031738707987) (lf 50031738707987)) (node (lf 100617327796375) (lf 1144013269855305780) (lf 100617327796375) (lf 100617327796375)) (node (lf 1794139) (lf 1144040757646000230) (lf 1794139) (lf 1794139)) (node (lf 16577781975) (lf 7231844334202947633172) (lf 16577781975) (lf 16577781975))) (node (node (lf 12013838499) (lf 131950455947342) (lf 12013838499) (lf 12013838499)) (node (lf 8523341883) (lf 7896125300132025040954) (lf 8523341883) (lf 8523341883)) (node (lf 1876069) (lf 1022424877619511318) (lf 1876069) (lf 1876069)) (node (lf 3227913) (lf 1153049058291286042) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1646745) (lf 3244369) (lf 7969930289725995352120) (lf 1646745)) (node (lf 130304007577765) (lf 8486322023603420708908) (lf 130304007577765) (lf 130304007577765)) (node (lf 6107553867) (lf 1026932873280389196) (lf 6107553867) (lf 6107553867)) (node (lf 1941613) (lf 140752723574840) (lf 1941613) (lf 1941613))) (node (node (lf 14161207443) (lf 3375485) (lf 14161207443) (lf 14161207443)) (node (lf 12550824083) (lf 7896044232040197341236) (lf 12550824083) (lf 12550824083)) (node (lf 14430134419) (lf 1144031961552978006) (lf 14430134419) (lf 14430134419)) (node (lf 974899) (lf 7969876222341210996748) (lf 974899) (lf 974899))) (node (node (lf 1548443) (lf 1008906378532012039) (lf 1548443) (lf 1548443)) (node (lf 3825639449) (lf 8412634131997808754742) (lf 3825639449) (lf 3825639449)) (node (lf 2072781) (lf 828739303894351884) (lf 2072781) (lf 2072781)) (node (lf 2072827) (lf 1153035863748902932) (lf 2072827) (lf 2072827))) (node (node (lf 125906229502117) (lf 1144031962157006934) (lf 125906229502117) (lf 125906229502117)) (node (lf 1597507) (lf 1135009369000886330) (lf 1597507) (lf 1597507)) (node (lf 1892455) (lf 1130507970409906202) (lf 1892455) (lf 1892455)) (node (lf 3162391) (lf 855787294031331360) (lf 3162391) (lf 3162391)))))) (node (node (node (node (node (lf 155655) (lf 3178789) (lf 7969849211738563002400) (lf 155655)) (node (lf 8412526040113757855876) (lf 1026940570734198874) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 14161584323) (lf 8486466146488078221370) (lf 14161584323) (lf 14161584323)) (node (lf 135805324288167) (lf 140754333941786) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1812045835) (lf 3473749) (lf 891817192441036862) (lf 1812045835)) (node (lf 6936768500368374268044) (lf 7527109346167288709164) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 13758980235) (lf 9371981929517390020684) (lf 13758980235) (lf 13758980235)) (node (lf 8389501029) (lf 138001461510206) (lf 8389501029) (lf 8389501029))) (node (node (lf 3556941843) (lf 3506557) (lf 3556941843) (lf 3556941843)) (node (lf 11363716797751741530148) (lf 9371783757939645825076) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 5973368853) (lf 1008926171352268890) (lf 5973368853) (lf 5973368853)) (node (lf 2056437) (lf 5903633721598635327502) (lf 2056437) (lf 2056437))) (node (node (lf 1319053) (lf 1080963975187660854) (lf 1319053) (lf 1319053)) (node (lf 94300641405253634983526424) (lf 963870381587415094) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 794715) (lf 1022424876948422668) (lf 794715) (lf 794715)) (node (lf 1711436586065756268) (lf 6789095455934860443670) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 1597587) (lf 3244337) (lf 7674674287159932289060) (lf 1597587)) (node (lf 7046766631) (lf 1144037459110920199) (lf 7046766631) (lf 7046766631)) (node (lf 1026930679425286276) (lf 9298167921729048674362) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 66527500738633) (lf 140752723378208) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 9887652990688889487364) (lf 3490145) (lf 1153035867104346182) (lf 9887652990688889487364)) (node (lf 11476983951) (lf 9371864818334892130348) (lf 11476983951) (lf 11476983951)) (node (lf 13758980237) (lf 1035947767908483150) (lf 13758980237) (lf 13758980237)) (node (lf 1957999) (lf 1022435875420307518) (lf 1957999) (lf 1957999))) (node (node (lf 963870385950048390) (lf 963864887183458348) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 6936804533563976614036) (lf 8265105214304626065460) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804250415303) (lf 1144034160576233562) (lf 135804250415303) (lf 135804250415303)) (node (lf 991349) (lf 7969714093854136991758) (lf 991349) (lf 991349))) (node (node (lf 516129) (lf 1080966174210916410) (lf 516129) (lf 516129)) (node (lf 94905178124557991190806554) (lf 8265123229802647207990) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1040463) (lf 1022421578547707918) (lf 1040463) (lf 1040463)) (node (lf 1153061709118619886) (lf 855787293360242710) (lf 1153061709118619886) (lf 1153061709118619886)))) (node (node (node (lf 581639) (lf 3440955) (lf 1044938478783889446) (lf 581639)) (node (lf 15637881001) (lf 1135039056419192944) (lf 15637881001) (lf 15637881001)) (node (lf 1646665) (lf 1026932871938031692) (lf 1646665) (lf 1646665)) (node (lf 1080992018976014504) (lf 124807187578918) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 3288473615) (lf 3342697) (lf 3288473615) (lf 3288473615)) (node (lf 7583703081) (lf 9298140892434703007788) (lf 7583703081) (lf 7583703081)) (node (lf 62128917192783) (lf 131949449314382) (lf 62128917192783) (lf 62128917192783)) (node (lf 13577312605488510992464) (lf 1044959922616074328) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10805780629) (lf 918833288956182580) (lf 10805780629) (lf 10805780629)) (node (lf 93696104730989123407855638) (lf 8486529193584326639668) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510288921) (lf 9372081019704308629600) (lf 6510288921) (lf 6510288921)) (node (lf 8121147447) (lf 1153040261392826382) (lf 8121147447) (lf 8121147447))) (node (node (lf 15100813465) (lf 1144026463994478599) (lf 15100813465) (lf 15100813465)) (node (lf 16980091053) (lf 9371972910223507357750) (lf 16980091053) (lf 16980091053)) (node (lf 141302345375905) (lf 1022424877485293588) (lf 141302345375905) (lf 141302345375905)) (node (lf 3195139) (lf 7969822186842263846938) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1253511) (lf 3211591) (lf 855787295641944120) (lf 1253511)) (node (lf 26941055131685) (lf 8043591158634331406380) (lf 26941055131685) (lf 26941055131685)) (node (lf 14564270277) (lf 8855419052257054507084) (lf 14564270277) (lf 14564270277)) (node (lf 2056429) (lf 103366441852984) (lf 2056429) (lf 2056429))) (node (node (lf 14027202705) (lf 3252619) (lf 14027202705) (lf 14027202705)) (node (lf 3691405347) (lf 6863008549512073887796) (lf 3691405347) (lf 3691405347)) (node (lf 1080987069898653840) (lf 9298167937122211463254) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 9445818464107210014928) (lf 6789122472035066576908) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 14698111115) (lf 837769595174993974) (lf 14698111115) (lf 14698111115)) (node (lf 9076653869361651925158) (lf 8043618185729653817398) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14698504347) (lf 1144052852273938552) (lf 14698504347) (lf 14698504347)) (node (lf 66528440164409) (lf 1153018271562596372) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 55528357437477) (lf 139646433083399) (lf 55528357437477) (lf 55528357437477)) (node (lf 17114325175) (lf 8855355991966666555450) (lf 17114325175) (lf 17114325175)) (node (lf 107598678076773038304280612) (lf 140752723296278) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3195149) (lf 6789149504627947126816) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 548875) (lf 3309861) (lf 7969885240535582031904) (lf 548875)) (node (lf 88859811120682653817520134) (lf 119855828107354) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8338874188302428700867) (lf 9371909862027747311674) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9076870068535266394278) (lf 828750299010629664) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 10403029131) (lf 3277145) (lf 140750240579646) (lf 10403029131)) (node (lf 8707709974640019669132) (lf 8264979109117012951084) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1679437) (lf 1135019264605880396) (lf 1679437) (lf 1679437)) (node (lf 8389500973) (lf 114361826566224) (lf 8389500973) (lf 8389500973))) (node (node (lf 12147957909) (lf 3408255) (lf 12147957909) (lf 12147957909)) (node (lf 101716973740181) (lf 8265060178308352278580) (lf 101716973740181) (lf 101716973740181)) (node (lf 1531287650886631444) (lf 8855464095949909688410) (lf 1531287650886631444) (lf 1531287650886631444)) (node (lf 2023651) (lf 7969669057857863204878) (lf 2023651) (lf 2023651))) (node (node (lf 1548437) (lf 1135007170716205110) (lf 1548437) (lf 1548437)) (node (lf 101717040857256) (lf 1035927976699084854) (lf 101717040857256) (lf 101717040857256)) (node (lf 8523620431) (lf 1044959917515800588) (lf 8523620431) (lf 8523620431)) (node (lf 1711436586065756268) (lf 6125039690877872898070) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 106501) (lf 3424565) (lf 855787294299766820) (lf 106501)) (node (lf 3825606697) (lf 1080989263820882020) (lf 3825606697) (lf 3825606697)) (node (lf 56630687948871) (lf 9371972912422530613306) (lf 56630687948871) (lf 56630687948871)) (node (lf 108807456308923179341512744) (lf 1022418281489170468) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 11610988683) (lf 3391845) (lf 1153049062452035672) (lf 11610988683)) (node (lf 16040583311) (lf 1026915279751987244) (lf 16040583311) (lf 16040583311)) (node (lf 13758931085) (lf 1144034160575987790) (lf 13758931085) (lf 13758931085)) (node (lf 8523735143) (lf 1022425980218163268) (lf 8523735143) (lf 8523735143))) (node (node (lf 3825410071) (lf 1080958477495304236) (lf 3825410071) (lf 3825410071)) (node (lf 9002857884217955877012) (lf 8412697181293080428596) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804116066455) (lf 1026943868396666976) (lf 135804116066455) (lf 135804116066455)) (node (lf 8389566517) (lf 1153018271159943182) (lf 8389566517) (lf 8389566517))) (node (node (lf 4228079631) (lf 1144016568389681157) (lf 4228079631) (lf 4228079631)) (node (lf 9224227824150619963546) (lf 981884782378696758) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6510223393) (lf 1022435872199081998) (lf 6510223393) (lf 6510223393)) (node (lf 1148555360443678910) (lf 1153040261929697302) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 1630343) (lf 3350935) (lf 7231952435987167510576) (lf 1630343)) (node (lf 3959775267) (lf 1144046255808168048) (lf 3959775267) (lf 3959775267)) (node (lf 7047028807) (lf 1144026463994495052) (lf 7047028807) (lf 7047028807)) (node (lf 893003) (lf 1022431475763118118) (lf 893003) (lf 893003))) (node (node (lf 5435957261) (lf 3285391) (lf 5435957261) (lf 5435957261)) (node (lf 11879686289) (lf 1008900882584829996) (lf 11879686289) (lf 11879686289)) (node (lf 101553310987325458780586000) (lf 139646433427534) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 141303419363561) (lf 140753059471464) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 14563942553) (lf 1026919680013271092) (lf 14563942553) (lf 14563942553)) (node (lf 105015777091751) (lf 8855473082258443518004) (lf 105015777091751) (lf 105015777091751)) (node (lf 123709622509769) (lf 9298240002412830916708) (lf 123709622509769) (lf 123709622509769)) (node (lf 7986798679) (lf 7969669061156398088212) (lf 7986798679) (lf 7986798679))) (node (node (lf 2617548835) (lf 119855693643854) (lf 2617548835) (lf 2617548835)) (node (lf 516155) (lf 1080963974181027894) (lf 516155) (lf 516155)) (node (lf 843875) (lf 1044959918052671508) (lf 843875) (lf 843875)) (node (lf 3326211) (lf 972880883940524058) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1253509) (lf 3342663) (lf 972880885953790008) (lf 1253509)) (node (lf 11068532859376786292772) (lf 9371756731943835041836) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 15638143177) (lf 8412724216084984234060) (lf 15638143177) (lf 15638143177)) (node (lf 1958091) (lf 1022424879901212728) (lf 1958091) (lf 1958091))) (node (node (lf 1812111379) (lf 3424633) (lf 1812111379) (lf 1812111379)) (node (lf 12550840499) (lf 8264961099116549947444) (lf 12550840499) (lf 12550840499)) (node (lf 712787) (lf 9371972927815693402198) (lf 712787) (lf 712787)) (node (lf 9445818464106941382832) (lf 1153018271025725452) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 12684894363) (lf 963870384741597238) (lf 12684894363) (lf 12684894363)) (node (lf 9076653868811560468630) (lf 837769594302578742) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1843419) (lf 1022398488668962828) (lf 1843419) (lf 1843419)) (node (lf 13872496543863466033208) (lf 7969822183543728963604) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 88255274378863047984037892) (lf 1008923973335646294) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4228259873) (lf 963872580610670650) (lf 4228259873) (lf 4228259873)) (node (lf 128108474179749) (lf 1022407285701640218) (lf 128108474179749) (lf 128108474179749)) (node (lf 3162383) (lf 1153018272367902752) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1204357) (lf 3309863) (lf 1153035864554209312) (lf 1204357)) (node (lf 15503515811) (lf 1144034160575987719) (lf 15503515811) (lf 15503515811)) (node (lf 5167980613) (lf 8855419042361449857082) (lf 5167980613) (lf 5167980613)) (node (lf 62129454243941) (lf 138001327063072) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 11476787339) (lf 3391835) (lf 972891881338503248) (lf 11476787339)) (node (lf 11879669903) (lf 9297996777246626889772) (lf 11879669903) (lf 11879669903)) (node (lf 100344827885064449117683724) (lf 1008923970718318670) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16175177933) (lf 127555966140515) (lf 16175177933) (lf 16175177933))) (node (node (lf 84023517546404981246148614) (lf 810742499852582956) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 103916265447573) (lf 981883680853704756) (lf 103916265447573) (lf 103916265447573)) (node (lf 48934106587159) (lf 8855473103149164445786) (lf 48934106587159) (lf 48934106587159)) (node (lf 2056403) (lf 846761401870663694) (lf 2056403) (lf 2056403))) (node (node (lf 2214813711) (lf 1144014369970962486) (lf 2214813711) (lf 2214813711)) (node (lf 101716906541208) (lf 1144014369366589494) (lf 101716906541208) (lf 101716906541208)) (node (lf 8523571287) (lf 1022401787338113038) (lf 8523571287) (lf 8523571287)) (node (lf 17249050861) (lf 7010483406417541988374) (lf 17249050861) (lf 17249050861)))) (node (node (node (lf 1155205) (lf 3408183) (lf 8560172045895129923620) (lf 1155205)) (node (lf 11879653543) (lf 1144039658134208517) (lf 11879653543) (lf 11879653543)) (node (lf 98531217821735768159698950) (lf 9298239979323086733370) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 132506789404873) (lf 1022424878559035428) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 7527046280383705464964) (lf 3539301) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1071961176731369614) (lf 8855401020266358947884) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 44535523106831) (lf 1135030259721961550) (lf 44535523106831) (lf 44535523106831)) (node (lf 17114734831) (lf 140752723673156) (lf 17114734831) (lf 17114734831))) (node (node (lf 5972893717) (lf 1135001673023848492) (lf 5972893717) (lf 5972893717)) (node (lf 34638441930791) (lf 9298140896832749518900) (lf 34638441930791) (lf 34638441930791)) (node (lf 9076770979996205891734) (lf 1035951067651424352) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16980549861) (lf 936852086116188174) (lf 16980549861) (lf 16980549861))) (node (node (lf 188431) (lf 963882479503720524) (lf 188431) (lf 188431)) (node (lf 12685107381) (lf 8855446061760190873654) (lf 12685107381) (lf 12685107381)) (node (lf 17248821465) (lf 1022401787740766228) (lf 17248821465) (lf 17248821465)) (node (lf 141304224686305) (lf 846764701210902554) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 204817) (lf 3473729) (lf 936852088397889584) (lf 204817)) (node (lf 12550774955) (lf 138547525812344) (lf 12550774955) (lf 12550774955)) (node (lf 5973352521) (lf 8486466156383682871372) (lf 5973352521) (lf 5973352521)) (node (lf 909355) (lf 1022418282294476848) (lf 909355) (lf 909355))) (node (node (lf 9731956877) (lf 3482023) (lf 9731956877) (lf 9731956877)) (node (lf 132503030833321) (lf 9371972904725949218860) (lf 132503030833321) (lf 132503030833321)) (node (lf 132505178579145) (lf 8855419057754612645974) (lf 132505178579145) (lf 132505178579145)) (node (lf 141303419347177) (lf 7674485122781442850828) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 3959644171) (lf 98964099989509) (lf 3959644171) (lf 3959644171)) (node (lf 135802102669479) (lf 9298239976024551850036) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311374549144) (lf 9372081021903331885156) (lf 119311374549144) (lf 119311374549144)) (node (lf 17114783975) (lf 6051252713483388846100) (lf 17114783975) (lf 17114783975))) (node (node (lf 87650737709102135901454371) (lf 123154362794062) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 1040447) (lf 1144014369366933558) (lf 1040447) (lf 1040447)) (node (lf 1892579) (lf 1022408384944848918) (lf 1892579) (lf 1892579)) (node (lf 3383707) (lf 1153029267081691162) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1384593) (lf 3457359) (lf 1153025970560024632) (lf 1384593)) (node (lf 95119232770189) (lf 8043600165833586163756) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107537483) (lf 9371954907919625748556) (lf 6107537483) (lf 6107537483)) (node (lf 2056395) (lf 1022435875017654328) (lf 2056395) (lf 2056395))) (node (node (lf 10403094675) (lf 3539321) (lf 10403094675) (lf 10403094675)) (node (lf 12282388643) (lf 9371765743541136310324) (lf 12282388643) (lf 12282388643)) (node (lf 6107619411) (lf 9298239994716249522262) (lf 6107619411) (lf 6107619411)) (node (lf 958515) (lf 855787292689154060) (lf 958515) (lf 958515))) (node (node (lf 1269909) (lf 981884780365135879) (lf 1269909) (lf 1269909)) (node (lf 3825655833) (lf 7896125297933001785398) (lf 3825655833) (lf 3825655833)) (node (lf 16980385997) (lf 1022407284762116108) (lf 16980385997) (lf 16980385997)) (node (lf 1040507) (lf 140750106034196) (lf 1040507) (lf 1040507))) (node (node (lf 125905692565667) (lf 117656670634070) (lf 125905692565667) (lf 125905692565667)) (node (lf 175926021586976) (lf 1035930175722340410) (lf 175926021586976) (lf 175926021586976)) (node (lf 9003074085041039229092) (lf 103364428587034) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3277077) (lf 7969822190140798730272) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1204363) (lf 3375405) (lf 6789194542823244169252) (lf 1204363)) (node (lf 1384489) (lf 123154228772960) (lf 1384489) (lf 1384489)) (node (lf 125907840311491) (lf 8412724206189379584058) (lf 125907840311491) (lf 125907840311491)) (node (lf 62129454243913) (lf 1022425977802244128) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 7453250302387237781643) (lf 3539291) (lf 7969930293024530235454) (lf 7453250302387237781643)) (node (lf 12819243151) (lf 8043699245025388494892) (lf 12819243151) (lf 12819243151)) (node (lf 114912724082885) (lf 1135024762163740750) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906676909) (lf 17181925564) (lf 15906676909) (lf 15906676909))) (node (node (lf 819738705199775878) (lf 837764097751072812) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 134702591025301) (lf 98964100202548) (lf 134702591025301) (lf 134702591025301)) (node (lf 48934106488855) (lf 1080983765390327898) (lf 48934106488855) (lf 48934106488855)) (node (lf 9224480056518695862450) (lf 6789122473134578204686) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 4228128791) (lf 981886982274367546) (lf 4228128791) (lf 4228128791)) (node (lf 11585104751532957909034) (lf 8486466144289054965814) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1040475) (lf 1022413881966198798) (lf 1040475) (lf 1040475)) (node (lf 8523735103) (lf 1153018271696814102) (lf 8523735103) (lf 8523735103)))) (node (node (node (lf 1105927) (lf 3277113) (lf 1153018272770555942) (lf 1105927)) (node (lf 12416524453) (lf 1080990363332509798) (lf 12416524453) (lf 12416524453)) (node (lf 1035937878814244998) (lf 9372080998813587701818) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1080992019110461608) (lf 140752723410980) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 79174434898054) (lf 3211625) (lf 79174434898054) (lf 79174434898054)) (node (lf 3288703017) (lf 8412697176895033917484) (lf 3288703017) (lf 3288703017)) (node (lf 100949364581849158054887438) (lf 1135032458745249870) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 2089199) (lf 140752723689542) (lf 2089199) (lf 2089199))) (node (node (lf 10268893333) (lf 1144008871808172039) (lf 10268893333) (lf 10268893333)) (node (lf 34638307581975) (lf 8855446060660679245876) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510288983) (lf 9298240000213807661152) (lf 6510288983) (lf 6510288983)) (node (lf 2023543) (lf 1153025967741452302) (lf 2023543) (lf 2023543))) (node (node (lf 270361) (lf 112159112495180) (lf 270361) (lf 270361)) (node (lf 16980091067) (lf 8486529194683838267446) (lf 16980091067) (lf 16980091067)) (node (lf 17248821409) (lf 1022418280415428628) (lf 17248821409) (lf 17248821409)) (node (lf 1157564759124345056) (lf 1153009475872096282) (lf 1157564759124345056) (lf 1157564759124345056)))) (node (node (node (lf 598041) (lf 3490115) (lf 7969876242132420296752) (lf 598041)) (node (lf 1400971) (lf 1144052852877934716) (lf 1400971) (lf 1400971)) (node (lf 14027399367) (lf 9371909871923351961676) (lf 14027399367) (lf 14027399367)) (node (lf 614443) (lf 1022431476434206768) (lf 614443) (lf 614443))) (node (node (lf 11879456909) (lf 3424627) (lf 11879456909) (lf 11879456909)) (node (lf 3691421747) (lf 9372026947921477763116) (lf 3691421747) (lf 3691421747)) (node (lf 132506252353681) (lf 8412724221582542372950) (lf 132506252353681) (lf 132506252353681)) (node (lf 141303419314385) (lf 5682272791614206427148) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 50031738707979) (lf 1135006071204577332) (lf 50031738707979) (lf 50031738707979)) (node (lf 105015642742935) (lf 9372080995515052818484) (lf 105015642742935) (lf 105015642742935)) (node (lf 6107586587) (lf 9372081023002843512934) (lf 6107586587) (lf 6107586587)) (node (lf 16577781943) (lf 7674566191972782178324) (lf 16577781943) (lf 16577781943))) (node (node (lf 12013854883) (lf 8926462030) (lf 12013854883) (lf 12013854883)) (node (lf 8523341879) (lf 8043699252721969889338) (lf 8523341879) (lf 8523341879)) (node (lf 59930430971941) (lf 1022425977131155478) (lf 59930430971941) (lf 59930430971941)) (node (lf 3260681) (lf 846766900636844064) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1646761) (lf 3260753) (lf 1153035866164822072) (lf 1646761)) (node (lf 103915728511117) (lf 8855256905078282829868) (lf 103915728511117) (lf 103915728511117)) (node (lf 5302214667) (lf 9298185946023162839116) (lf 5302214667) (lf 5302214667)) (node (lf 7584194661) (lf 140749837393976) (lf 7584194661) (lf 7584194661))) (node (node (lf 12013756563) (lf 3391869) (lf 12013756563) (lf 12013756563)) (node (lf 1482805) (lf 8043618184630142189620) (lf 1482805) (lf 1482805)) (node (lf 14698569923) (lf 9372081014206750490710) (lf 14698569923) (lf 14698569923)) (node (lf 811059) (lf 1153040261258608652) (lf 811059) (lf 811059))) (node (node (lf 10805747853) (lf 1026920779524898870) (lf 10805747853) (lf 10805747853)) (node (lf 8120639541) (lf 8486421108292781178934) (lf 8120639541) (lf 8120639541)) (node (lf 138553499271372) (lf 1022418279878557708) (lf 138553499271372) (lf 138553499271372)) (node (lf 2089211) (lf 1153049057888632852) (lf 2089211) (lf 2089211))) (node (node (lf 6641602578041397330052) (lf 1008926169741606917) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4765294659) (lf 1144016568389845050) (lf 4765294659) (lf 4765294659)) (node (lf 65427989127207) (lf 1022424877887946778) (lf 65427989127207) (lf 65427989127207)) (node (lf 3211543) (lf 936852087324147744) (lf 3211543) (lf 3211543)))))))
set_option maxRecDepth 524288 in
private def p35924 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa32504c4110a19281e5048a070101456e03181ef228320243ed51238fba239c43e480b91ce202a88cca39147a020285dc19105152c4e85d83f294d70544040495b8b36327a4abc24d0745242e16888c98d720ada460c22903d922ee07281cb00fa13a21c8c3bb072121ce17e82fb22991e863bf86bf22b51e36426885d113d1a86126824f03d9199e07181ca892f461c3d440a38146459458140a381462d6c3508b13092e11cc58f449781462d6c3518a6b049a1a6c5a585cd0d422c4c34a8b550ef619f458f86ad098a1984464890d115a21c446886cb0e62106c2f4826d092d18ce07380808a8f217442640a38c6629ac3338b5d0f1a23f4486890b014621cc59a85470dfa0f448d145478d322d5435591a6814718cc535869916aa199c5ae86a50f1a23f4486890b120623c446f86ab0d3e2d2c39580a30f42151a439c59b163d1e862768b4b0b9a2c4c3bd895909f213fc59584290e96106c3d08703073615947eb478f91ae22ea333c63314d6028c33386630f4e1c443ad8af305ca460c595873f0f5a0f2c34f8b4b0e561dec33e86690f1e437c47e84f7121a2cd442191a50ad118ce3bd867d2282210c319911916b91ee63bd83db224518ce12680a30cce198c8cd8af30eb64562051d19d16ba028c2a3c59f1669028e3cb919d16b6028c53586990ade1ee2279c90b108607963bb87a10dfa0e7a051d19d16ba4594581824d0f1a240c4788885120a235c43988b30cfa256c4ab872d2352195432986ab0d5e1acc5aa86970d262c4c5a5841b092a17942f4849b019e116411681e5014618cc46088c511ce228443e87e10f9a134c03185470a1a13cc27a8012a35323f44868843233a2d748b28b030eee46a437e83dd073d46a6485919d16ba459458191a78eee0f443d0519da33a1e5c5ad519da2ca2c0c8ce8b350cce198c8d38af307ce42c28a0c90d2281469e3bd82e507b2468c27684f916561d4c39690dea34b054c1d051a38ef619a4333856902a61e341d091a189ce23f28cfc6c9057a0aca8ced16516061e5c5ad878d21cf23f444ac90d10862254873519b8ef60f3489150e78ef60f3c0ad91950742197c873478d8ef619f43c6519981ce13ac8cbc07f05b546561e790bca28323f48a05193885e180a8c8c0db017d463e1218396a31b11a404047df8fbe018a8c5c78307ca1eb28c4c6090c851f5e3eb881ea30f1c4c1d648cb919619828c2c6b70f4d460e3ac87a6a29f1e0c38e82fb05fa453c2b448ff8ade2cd23e8c7d111fd460626286caa2ff1f5c8bec8fd0f1145ee12e867aa2f3054c8ba5177a29a19ea8bac78304ba0f9435f87af0e260eca8b9c78304ba0f9435f83ad0e261eba8b8c25d077645be35280b5051945b64868894a2d71adc3d6516987ee229e47f890110a51f4e3e988a6a2cf0f943de455581f2049a2a8c55100fa15528b2d1651656168c58f51658f06449c59a84f922ca19bc0b48568a2cb44645ae875922c71e0c1f287ae8a7322543eb88d10d9514ce29c87110a651e1e3bb8787225245863bb87490d5e1e828afc68d0f231cb43c8515d8f621ea28adc3e50f5145661f387a8a2af08ec11a85f6a2ab1f5c4648660a183175438682f52182001411d85f6a2a71a641688288913b1f4c44e48979202225a8a8c48b229f1224015514d890e120c015514b8e3e452604e840d020200aa8a3c2c30d91451630b8604a28717642ed802aa2831cb43c4513f91ae21ca89ec6c9227723fc48088d2a27342e446851378d4a43f289ac6ab22671ddc3d0513185861b2a897c5d50e6e1a6c2fb512d84ba0ada895c0b5051544a6889890aa24f167458f5125816a0a3a891c2e5073d44860a2811ea23f1a0488ec7750f0d446e0a88396a233169c58f511789f214ea88ac8952227243447e511181ea04423efc8cf0fbd443e17c871f01fa0da2886c403087d0cc601d823503b2080a193c3270e1a0cc2885c2ef0759442608f8761024142ce1768368a0271d7c859500f8e261c74298500da01a403c2259012a02b405480c84592025405622d84572029403622684572019441e01c8149010144160ec820103fe1cec195510383b20802880d0fd0cf61e040b550ff846e08d414450fd8f06095c33d50f184a643c287dc22304623fa287cc04d0472020287bc6bf07d143d612986a521e7121433d50f18d7a0ad2877c04f08c60202876d01d0d8a405a875c27f05b5202647d8808800b08d4002400f829a072a002c04d03b20872000c00f000a0004874c06308621f64432c8f910c9439e3808560a1cb095c147817b0761438e3be869b0e6e1e6a870c46d0101437e86e878f11fa1f5c42188db073e196c38150dd8c961944381839f21b7237c4788846a1b321d433087d31199139e486884289c3138403c84e6a16b42d42b450d7a10a3bdc2489088a1931734399868b219143561b983f4a1a70bbc19745f58baa17d2868c7610e3d216e0f182bd04dd1f563ea885aa19f056c1d350cd8e5e1a3c3c450c787421bdc86350cb921e21164808844a19307ac2f450c7874619443c450c588d219121c8c257075d0e3e1c8807b071d430e391868d0f11430617a82fb043942fe394837f0edd42f63bc815b074542ee42890b9921a242a85bc68f0f1942d627f8501005542ce2eb86bd0436184a858c75b0f5d18fe03a807b05b518f631e807f0c7d) (ReplayFast.packedGroup 6 0xec2918c2470c8948be1db83b0a45b090c1c6522b8fb6205c105522984ba0eb2913c61912af1a244ab522583fa0ca2911d11522394886347911ca43f106c29f84ef0e62143290ec1170ffa1f3a8e5c7370be946f604a9190a347025405f51938d7e460a8aec6bf0f5945662f291258a1a222445a51058d1a4472875c591172143961228080a1bb08f410350cf848a1902863c027023d430607c811ea16f1c9c2a2876aa16b14cc29884fd023d255e20d85e4921b091432249018f8a1f3a47dc5410ed523e601791ca91e31dd48de48ef8f064392474c77521bd239e3c090b491cb00ec882464d8c9a4372471c775218d23863a79192892f1dfc24b48db8ef6433a46bc77f22b1235612191a28d4300cc35048cf8ef6255a460c033118123363ba90b69197013486048c78d4a4492461c77f22b922e606f90ea87471dec1d145e58b9a1792085c0310215180e2e7860283df00cc0f741f1806607c20f6c03303d9107601a841c815700bc05540a7805e029a054c02f015102b601780ac822f010c08b40bb808202ea106c0450419083e022820e841701141054211808a0842219c047086510c60238430886f011c21b4435808e10d2302c5cf0c0922be48088ae9007243440147e1921a1f82454c90d117120d648688348f97233c3e5480d919e20323f5c8cf0fd521fe46788c290d7233c43f4869919e21aa3e4c8e70f91205647388148feb239c3fa485d91ce21a241dc85d107520ce42e8832904b2174412440191521002444c8a9111121d64548874918b235c46548b191ae23520ebc8f103ad228647888ee905f23c4417488591e22212431c8f11161213e42788629127213c4634881909e224a437c84f1101217e427886e8eab22843aa48299142231240ec8a11051205e4508816901f228440747c791f61f1a128c8f904a11f1647c87c4902323e4408475591d21d52381c8e50e05206e4718702900b2384381480391b61c0a330c8cd0cc1100642f840084a3206c12847e3903a09420ebc80503ad1f8640181d680c71f8c03147db8fc2018a3ecc7db00c51f3e3ec806280271f3c00947cb8f96004a3e6c7cd00251f263e480128f8f1f1c009521b88361a24398849b01420a3c0f185e8a28b1aa42e79144873f1dec1cf43a78ef60e9a1d0c77b07410e963bd83a4a1871dd486145618ef215822f3c5cd0bcd17a62e685e8a403013c90051ff809247fa890c04b2241471e3bf91c6a32301248c851c58bae47121c8c7830721242e129890aa2d71dfc8b551858efe46128c5c6bf2315460e3bf9182a213012c88451578baa455a888c03922214436027910c8aab012c2aa510b8f06442a881c23522050876026821c8883013c2204445809e111221fc04f087d10f6027843c8887013c22147ab8efe1eaa3d4c77f0f511eb63bf87ac8f4f1dfc3d347af8efe1eba858c77f2161080601d820087671e0c1d945698f0215a20f0c5db03c1103e2ec840e8c27175c309412180960482091c04b0245049e0258126824b012c09240bf809202fa05bc037016d044601c8110823f012c08f45f78baa17da308c5d70c21183e2eb860e8c1b175c30641ff807607fa103c03b040d080e01d8202840b00ec1024425807a1092211c03d084510a601e8428884f00f4213442b807a10aa1d6c78307590ebe3c183ae87631e0c1d850cd8eea43322fcc5d50bf117ee2ea85fa8f371df43cd52038092480a8fac77523e9475e34c91d6a433070c7f747c58f8a004a90bc0990cf54856031810b0fe61f6a909cf49032e3f72908c4410bb2102c38f520f8e3e040c04f520d8cea098c130920b8e3e482627d84fd0055027e33a8673013e450a903d00320e60fc482d5205881a123400f8502a40703748ff5201881210fa8ffc099017d47f614a829306cd47ee12e83e1056d47e6024804d056947de34581eb04dd47d63bc87771a5147ce0278532a3bf477c2c785851959477e65b859b1a1145fe025804d06dd2136426885d23bd210e3ba917e89e71dd427947d78fae210a8bec72b0d0e1dd48be51f18e561a1c88e51ef8c2a0af437451ed9062208e46b8822a3d70f5448c51e98386389a889c03900761e2e6e18e33060a39a23c4c7750f1513ce3c4911309e521de46b8876a3cf0f5c3c3517fa2fe210a8f2c9090faa0fca291c5230e3d478e10482b2a3bb07ac8ee51e185c20c1a8efc91522c1477634585cd0e660b7c1b985e723b70c1c459c8b311ae20c28ecc24d2335475e01b803b05a2094c14551d5916223c441051d385be0dcc1a251d18ce21bb286dd0db0e05473e0f58e32a39b088472951b5a36a018a8e5c063236a02b28e4c6b904ba0f8415d51c78d6e1ea28e2c6b50c1d470e2738850a383235c45947dd91ce1f7403151bf89a6448e8918062a283018c8a081eca37b1cac34385cd065a078c2f38789237722c44788902a373050c04047fd91f21ff28d1c14d2345237648088dd0e051fce47d87f2a36f018c05391b58fce1f6a8d9d1b30b02160c2c28ca0a36746cc65c859519d146ce2cb859b192d46c665185a119a546be66e8589195d46b62c5858f192946ae26f8080907323c441c51a98e66237e47888df0e0520b6480882c8fdf23e43f751a787d20aca4add1a712b6336a8d3c5970b4232b243dc87b0fcf23ec3f351a5829e468e0718080a33b039404051878162)) (q (ReplayFast.packedGroup 6 0x4eee3ae860ca7730bd41d651478d0a451a1cec65b073a23729dbc6b723054ed63b4850ca5134ccc16f9288a4b3496421184030a614ece8e0889aa7634eb424d53af8bca12549d6c87511694eae1208206a75311a421553a785be200a9d2c5351072044c1a353a386f20f348ec93a1a3860fca9cfc77f0eb64e76176871ea7370b0c1f95399849a0e7a9cbc24707294e0e15e9382a70b4e1448948d383fa1a7c14448af915e234a9cad32712214e4e31093918bce4e343b6538f8c4217929c6c8af11d94e2e07281caa7130bcc086832aa70f185c2f2538591621b22940c25725014e0e0f18288a52f1a7c94b5139a2721b1a9c0c12326ff03f407d871ea6a305149a844b18cc619bc25944a78962129c33d537d85f609841d8537b8c0208329bcc02f019e1f3a9b3c31b02214a1623786430bf6191490cc6930c8543a62db85b50dd942b639d85fa9003217c400481d8d761eba311c7db103a0b2a30fc0450066073c30f820d1022201c3e7862303dd40469958806917722ec8c992570d8216a48569011038643a480b90ed0b56406c9428644a1d3464c46b88bb0386404436090e900ea03740929218a1d316a42745011a15a22ec80881c3202e43b42d5846f20354046223807f00fa42b416482c7117611ac22f84650b22235c1ca936707e2406c808900b26f204f402383ff006a43a29b3d3671ff54de680d851920214dde03f9302a433486479453758386406a9b6c0e709d54a1603d8552a43306dc7cd50ad9176464c85687ad03863ca40d881b71f7e3e6c46b85548f5b1afc14f87aca15b22ec90c5063829e072a45dc8bb24ae16a4942818902e2418c0e58141215a16ac7ed81ad1f5d42b67ec81ad1f59418e360807900ee038c32290ad20c61b1484c5285a32616a42a850af829e4a149b650ada15a16ac85753738c7e072a831d0650b56418a9b8c6a525654dbe03e81caa6db053c2ac48bb8b521b0445d536b89ce4da642883f48c3f00cc30f861722b54d9e2d69080a6cb1a0489e5363889e1f729b0d0d5114e4d7e340935d8e5e44729adc75f0d7a086c307436d8cd219e4144436586da1c4c1b253598b6a156a995c8110419035e06b932a81ff03fc38f41dd83ba080a9abc5ed04054d562f78646a6a7042c00580a6a6a314a4090534f86b20d3438f534d8fd2029a9a5c5ef084d4d262548422a68f07c49a2c20f1022201a3fcc80f0ff14d0e04680d7017d079685c84e703c94d0638d870f06d54cfe3bd86f9118a212448981e48df31be437f933da266432e865839ea677095c91983bb05de0bec146828f267308f4101513da27a447299bc32f266b08fc100533385be0dcc183533181c6003a8c6c03d23194cbe22b85b101a646fa996c5ef08554cae04680b6a65313e429a532791421db2992d0970b5e4002991c7250e821db447988eb238242e42f293218c9244ca98fc80311d54c7617288e8a63746ec2f2531986a60d3c8e2531782920c5c1cb531588ae3b0a989c149065d4c4675d8e510c023b1a987c35102494c366a286191a654c2e03b8075072d4c261a8814307294c1e393873516b94c169048534a60701f41ca53019142244297fc1cf03d94bf613d8200a5f700f401b84b2a5ef486c69652db84ae4bdc96d52f98f060bd486852f78e1a0ec2972c2f525c94bd60a08124a5e720bc18452f18e720ee4177879b0cd60ec296fc3d325bd4bbe2618c589dcf0c1477352ed84ba4a9a975c7230f114ba634492aca5cf0b841d052e587c24b4a971c47709354b860a983b0a5bf04543a992d0892f0f9424b52dd84ba0eba96dc6a3077a1e6a96cc2f507c24a7296bc7570f414b5607c8120a5a709741d952d186e60b7c1a3529d84ba4a72967c25707760eb25f3cbf909862f9a966c75b07c61ea2965c67107654b260f587330bcd4b1e16f88dea58b1cb43c452c38e721e6a46bc75b0d7e235a960c74311bd4afe33d821522994af6328911ca577094c14652b984a60ada95bc5d5256b1cec38f52b384a619ea958c15b07494abe0f58306a2c71afc8b152ad883617a2955c1fd065d4aa61db82ef24c14a9e1db910aa54b0de43b743a9a0120ea47df52258e764892906d20d07614a8e2eb92a18eba1c7a94fc73b0be94a761d9817d07594a6e046802aa53304fc08f529783fa17da94ac5cf0ea2237a949c17707614a4640188fca51f01fc03d855aa51b0b941d0528b828a0492944c8330e05125e35f825d092d452e3d287a3229643f2943c14f0ab64a1603c81caa50705341ca528183fa231a93fc7d311e949f603a84eaa4f70bbc1955279974249de3ac87aea4670eec91952758282047a939c6bf0f5d49c60fe869f0bf549be03a855aa4db193c88e526b9142211a934c3710edd499e277850ca4cb0ea41f4526385de1c7a930c25d0761134689184d0a4bf1f4488e525d84ae442a92dc1f5051149662038422a4af1d5c35d87a6a4ab44a488e52538d7a1832928c1dd03fd493e4448906a49b0b84925d11d249346841d052478d1214fc39884ef0836143424a9245a27e221a875d017202212dc7944b91972215bc8754b91972216745d650eba1d62eda921c3bf07d1428e261841b21454906470876b115223aa210c69d084217d291fc89d1035472e34d91caa47b1f44476523b81f248e60a1811ea46f05442ad52358e4a18643b6523384ae) (q (ReplayFast.packedGroup 6 0x100c22e8422a987033c24880a8a983021c05454bf889610c2a5ec14f01b2072aa5dd37f024152e61ad83610e3d0d4e07a812086970d4c1a5871ea96f1d6c3d554b5848e0e5aa59c46b0b8615629b1c04726c552c600b801b010152be00a801901010c7618e830d0e3d52b622584b5099d4d4e3f39352a95701d403c855aa953101421254a7895e108aa52c2470c850446088830f063e1c7a048c091012619eaa51c5ef08494d2e234934a85f708d417d54a1828a4b52a4fc46b0b8213aaa4ec723223907961e8824d03c92c4e3a683d506e62c4c899549b880e10a2a4cc297054619eaa4bc0ef060a042a055c26d0155525603a807d09d21a5c271535588d24d52a49c5ed066152460e7948f808a48aaa46c817041d522e07c9120a91308840e781f0a90f091c11f85f6a1c3039c8705485806a114c3ef548387da3a12a40d0ff05320da410e547f9cb60fc4734547d8b5a3b1aa3dc095228551be70285b11c05322633a8c88a8bf012c0269340a6db012415d5153977a0f346144d2d8b6239da644c28f28ce0a325a4c6c51c41124e6dc81371c4500fe01f86a3078e15ec33a8b4919120a342498e14991305ec0c38dea969300fc1e38b49030e38525a4cb49007e1a8c1e3857b0cea0a346ba8493a662124a5a4c1530d460f1c2bd867501420a3c146946709260c6c998819289271a8c33a83c7051a0a3ca3387090e3600fc19581831c2900fe2ea86a30e120f1c2be85d9085215ec2ba867528da1e6c2eb826528de51e45a4828f28ce124c0bb831b021a3a646fc8e8b1b0639a401a8455019651ac09c82330fd21f74022803f1c8e0a6c04f41c58fd207143ee4493837a1c6c38481930656054c2494539853e36a2249c5d70baa51e474c8dc31b060b442ea85d908523a2c15e85d71906124c29c8c791a5612442a28e911d2a11ac9b645398baa17642148e8b190618746968c7b0a8a124474a8e9102a211ac2ad4493990617542eb8d491a2231f46a685090d5211dc2b08491092614e2641c5d71906106c6448c858c2e3212641c6210c32106c6414b498bae17543518709078e1e6ca3794790afa1764214867528da1c6c0bd80af031a09ec197915328be39a4a318e991d162d1c2f18e32968f17542eb8b47169618745a4545f8e321c6c121839700ce050c0819142a2a70f1ca37827b0cea454aa2dd45b1d6a114476151cda8be473471e54798dc218f2a37c5d50d461c241e3857d0bb210a42bd867528da19b438c871b0bae0a34144817b015e0634a3a946f28520904195864300d601f48a1839502060d441595473827604cc6e6546fa8de51caa3bc50b1ced51d633a946d0e321c6c2ea85d70bb61c2402690ff043a0cc48a1832b06aa040aa39d4530bae176c74c8e5b1cd237e46e18e8b0462034411f9413026603bc22a82ff02161fdc3ef80450086391c6ed947186aa0872a37c71b0baa176c38483710656080c03f807b0ab6370c745850b1d2951b601d8037051d51ae0659469810e029aa33c5d50bb64ce2a32c14b0ab52d5606a80c71b592d465aa8b50a8c7370c1828e32a8c33a442d88e94a6270e3c9898394a8bf08b41138e2aa8bb00d40198e36a8b7116422a8eb0a283073c8a05301a6024582a2cc0cb01a6362aa2bc7dd0fb21fa49a9c7f326a551562578428a8a700c401a8dc6a84b50946dc54518636504aa27cec30b623b1aa26c6c50c4539067208e630446394a720c231044e3902a25d4491c4616ac71054498b5e16b476054479b9a16c46e5544582a211842ad54439b92147c6da544180fa01fc1cb4dc59b8a142c7504b558c2e2d52a1fc44b0fb150f61bc8aeea87717542eb82470c8601f41cb54138baa176ca094d359a5a34ac3108d349a5b186430e8d2ca873139c41554378bc63872a1ac0470086377aa19c14328631c3c38c85d70bb210fc29b542f9d9e50b676587691cf950ae237864296230dfc58854298baa176c1208202a2b31a2420d9158a84f3adc2858ecaa84b38742858e22a84717542ec8426a8433b2c76285b11c4d507e19d8dd2a83b38f46e783051cf1506e73c83f11cc5506671785e31cdd505e07084e2a82b20443e74c978b4e325aa09c23f040546c63ce91b3236150467138e7d07e23992a07c2d10dd150363d89184a8171afc858540988da1b8ca03c0e709d150160b381630055500e355874122654a5e39d9296a313118c8c4540186620bec9ffc69f0be94ff62858f46a31308ec8c44a318ed2178c51853fb8806109a9fcc1450a5211842ab452f8a5a14bc38f5111847208721d6c13f22210bee0ec81fe84c30bec13083aca7ef1a7420f85faa7eb1a94147538f8e4a4e3a9f9c6dd0daa19ea8a7c71d229d098e33c826104c6239a9f8c3e321614fbe20d93aea7db091c0a68396a7d71d3489953e98f624eda9f3c69527cb0ee496146f191d61dba377c6f10cc61bba9f1c69709b21b9a470c5cf11c14f860a08120a7bf44542b053dda44244ec8a353dba23a48f43b5461f845a187a9ecc19b1f85490635685cf0c3a49029ebc14302494f5645488fca7a7241445886c6a7a314f429a514f8ad2122c8a753cf89f214c29e6c547122a44ca9e5c7b10f354e46345837f03d64e429e4d38d0bcd4f1e30b86a9228d4f169c6876aa78744cc32b839ea78320bc45088df0612141c3b753bf858609ba9dec37f23c1) (ReplayFast.packedGroup 6 0x5cc1474fb38eda1d0c6af4f919f6606b47c855d58d222312ae9d5c92b693c9e7cc81b71e4d574679081b71f29573e07c94f2880b101424655cd834206947854f099e123e4c0db8f1e9e1306840d28f08ab973ed40d68f92a4bb0ed492e55c9a2ea571e0be9172a3031ab48c055c580ee01d41ca55c38c3a1b22ac6d58d16b60dcc5ea558d86f2563296ec3e525b94b4e1f292d2a7671cc420d93b32b7f13c4adf55c1a38244fc90d53938cfe4e4aadfc4770ac13da67b4906f0a1641a2adec747263e55c2addc67f0c424e3cadcc8af0d9156de40188acab6b15ec3dd53b3a76617a2ad9c4050cf556c62028428ab5f090c1ca55ab8e6219fc31084f1083611dcad585e4ab5b53dc5c255aba76615820fcc1f9005553de1f094f6ab531014211469d8d3a1584238867aab4f2ce41bf8d26ab4b1d142a0876eab4718540f185f6ab37566c5ae837317ad5686027843b005504860a28120ab3f091416d559d8c3a352aacdc37f06f22bdaaccc4f10ac1140e07382da881b103428155978566464415d559585f6181c2fb500fa01e448429d536d809a4db2138c68504e1564e3bc84f111b95646aa2876d2b1b0dfc57a515784ae1a7c40e86bf22c61c14ac682b3000a455cac7c5f7218a17eaac6c69f04f217dc2fd890d88d22432ac5c3950659562615d80db05b549063939240ab0f098c8a783b2a7d70f549f55585848e118c32355838d321bb292dc25524b5560617681f52aed55fe10d875f26b60d9c30a83710ed955f612e910aaaf71ae416886990dd20a2430a81e32ae555e63a690b909ce44cc32b919aaaef096c10a81e0aaeb47c447e84e721721cac343924b07461bf432b9132aae71a1c39585e6aae31884aa251518e3a0bcc8a88568aadf1d04391885310a24c863e890b926424472ab6c3f5032a0d0aaa2c7472a8955ae01d8071007201bc1ca8326aad34c4c194556784ba0bbc10b956583ea0782ab1c2ef24655566aac911caac31a64aafc257051155763109395a72a500a461c69511861c143cd53858d5619fca0186212709556e0f5954d28724ef2aacd1a12335545612986a90c2e45142f386c90412078c15e95150565467e35e935b043618548cf5557a23a23f427383d10e9a466c32b9254aa7723f432b953aaaab095c9dc555384a61a6433d53398d4a4fd499c828c904b20944845255a4aa44ca8d5c4dd235555361709398aa930dd43a3876ca41b1e0c90646778cee5532a7ec6812a9104460a48110a8eb1994a3a53918e664e42997c13b265d484602792108f731d343dc425987820962933c72d24cd197634094fc873b19741ce5285848e4a1237cc6530df1239611a88e4a7d71aac9f5519d80964672a4bc135292d02ae06680aaa56b175495a537b844e4dea940c3b7250148d63a1923483af174c0eb47e18ba61f82aa8c4670aad10062e88400aa67037ca99552d828a54b2a6ac24129a95476120951ca6af09049ab54b3829e52ca1a9c13f06a54d561209354a94711a4a5154d38476534aa53c467294d4bfe11092fea71f19fc9c74c898cca32229b3c14926cd238635888e0a5b70ef496d52fd847a4bf2987c143261d230e35b88c29173090c45c53fb88ba4feaaa7c467284520763ab881ca4e31cec93853cd88be4802886c45d2219440e01d91028f730f6c9e687b8aa9b03fc04e816aaa970f8c9dc551385e6544a439d14d10e605841d85549a4aa4faaaa3c84b113a1582aa2c3790ed94ef639493bcaa874dc4252828aaa830b448b8553f8f62438aa9ec2d1257554ee273839ea7ef18ec21042598e7607f446393f704b2095401582f3021a0cba961c3c325854cf6a62860c8c931924328933caa731d7c309553788de156a535c24314d554d635e8610aa6708f413d82daaa6308f40ff552f88da1b8c1228646aa5b14ac091552b91ba20dc1a2552988ae03543e7552788d6155aa6ac46929a9549602181310fb94a7e0ff929f0401548e03f80790d720b6aa90c1cf03dd0ab612f82ad242d547e06e91a2a65b11a4996551d8bde080aa8dc13d0fb9546634c86eaaa2f0aa433d55158cc619c4144410181c20402870c24521c1026e04e809b0cf5544e178802aaa2300a4100550f81ba138aa86c6970cf5542e3468477092946760a0919caa131d648e352638f06498aa83c37f23e248f491a5505a46643f4a81c16502c2450aa80c473092953fe2a2876f0df61432a7ec2c3244244ee89d86caa9f717642eb87190e1e14c4a7cc45f087d0ae615c8ca10b3a337215cc5a30b3232ba158c2b90ce20ac29fec5cf0d524552619cb73202630ca7a0c84525193c0e7a093fd1e0553de17a9228a70f19fc9c354f581b2468a920c74f0a824902a79c14306a2047aa78c7df111e1532a77c7e7298112ae34985f6820312ac05b40ff820203faa75c08529d553b603d8077039553ae06180a884ef09dc33d54bf896a52faa74c1cf0415539e01a84510fbd53962358080a9c7118404054e190be018aa6fc48f0151537636084e0a9b7021c06791b52985536600f80be852316e40a7855a850f0a1c33582909003045c4008432a9af1d7c32154d58bde190aa69c609043953460a88394a99f11a421354cd81b202fa9ffc1ff27fe080aa65c151299311bc2ab443d88c610f2a63c8650866145409252b585da4ad2218c02707fa048428a8430a98b)))) (q (q (ReplayFast.packedGroup 6 0x355c20d86892bd2094c2f2828d116a028443a92e28c9b1a6415e8bd90e8e0b941e6864d0d72094ca8c828911a618540f18d572792551291fd23f15c958be1bf83cd18fe0fca85ec3cf2179206e2868889103557ae348872703d6106c9de88b30bd13d0646d87bb2ba65864b0d82e106fe1c9c7a092598c6a3ecc6af8ae111d93d0627888db0f761ae434c95d32c32586c170837f0ef61c9caf5935b2a32357c2e084dd0b9e2b8438188ed106656949de8cff03c61d8492c85f895eb2f643a3838f05c20dfc3bd8ae5079247647338af4906b23b44758835068e06547a0562da63e5692b15c4f90e3d58a61e783a287370fac3b688ed112e564c1cd95beac4f1a4c35c935b0dd617d46af84c10822173c24a8cd110e21ac48aa56258e4e106cb11d5e90bca225445655e98c2a1864af45621a17a324a912c3c10e7649c494b81fd25564894a438469050e02c4883561f832a0fd2b0ecb5f0f6e2d62b0dcc3f0f6e30e2b0cc8db0d8256d2b0bc2f9005523ee39388faac2b093413791ed2779584e0ad95aaac1b4d6c68e55a58e4e5692570c72715c1582e35693c0ac130c243b9850b2a01581620d938ea46317dc2fd96052461581e10d8366ac0b531480956038ebe086c1b55585a6b656148095601a15a0cb4affc411020a144247dc74511f557ce03d8646aacb1a140f586212726179c37e91daa783131436353a18d5a188433f841b098a4e3c457c8af0d8d4a26129916ea18b0bb493892972be64894a43875f218948fe1e78c8fa74255321d3c3a7108e158432c88de986f18fcad74c3182b62f461d395be97071854aa24b578e9e237a57acb21108d0e76423839d233524369389297121a550a570c5cf0e86564a541d32f092929b630a929694af0bc4ab24a498d761d5c30748dbaba6236c3d98a490f6a295c61d8d6116b62b841e782c32a9a139c42883f32bf6563252bc7b314920f245368a570ef60f3c1708a832a9a4b9c41d960495070dfc3da87b3108e139c42883f32bf60dfc1c78e6716421d1c54182c317a1295e5368a490f660dfc52b83d32c01295e3da87b3186e2a5c16183c907e6215445095fb071e2dc452b904c94db1ecc52487b516ae29b458282c3274657ec57a4a498f6629245c14bd5879a31fc1f982c905c21c9c618439d879a31fc1f982c919161d1c170877b0e4e196c1ce8703251220dc476883317a9322e1708727079a31fc94683f3108e0b24618c82f107222849de8bd5861204246184a499492322a1d3c77b1132227c46f85470cb60e9a524c7b31492056c5ea883b2bf61ecc91f483b85c20dfc1e787270e8e31fc1fa8195068e20dc41d8845105a23dc8cd83090ede141c1ce4c7f8e8e0b841bf877b10aa214c59088450cb6466a590c727278129261e787270f6a1ecc590837f05c24b9c42384e7105e20e44508851277a0c241f983f501a257ec114810900660dfc393826518fe29245c886230e8e551422d876e98ff042439382651862582491f4c318e8e551430f91d296432c845eac56f166d2c862ce8b2094a3119c21148db8f66574c52888db170715bcb058d2491b757ec3da87b311b615bcaff8c1a94af1c9c35f95450c2a187461887570c1e0a643d74a518f6a1eccae98b8318fe3584afd877f0d7e094c52b8a5314aa354c3bd8bd50ade0b94692815b14a1295612c8adc94a3294452a85a92c0615e46475603883619fc39885cd09e211dc2b0889b1132470489f888511be179424a850d0a221d4c3128459099a04dca784c7faba657ec63f55f984b257ca63fcb830af2094c35f87b50f661dfc2b78c7eaacb0954ab24b838f6a1ecc3bf86bf04a657ec1e08c3b0e4e30dc4d689ab16e22e0c1bc874704b2231c61681e32725550e1298add0d4a094c2ea927103fa550a63fc77b15ba31fa5c1d60d15bb175434f92712b6657c246dc8db0ad62b74b048bb095bb0f3c17283790e8e2e0c56e91d9108e139c41c8851068e06841fa4b839a9e15ac563859d1561236e1e788db15062e0c12690bd247f15bc5d848db91b615bcb0348db8ade236a6a7c2c32745236e6a793a3158e056c46d4d4f85862a94563815b2c05322e3d995f90f6657fa63fcc8b17a22ec40ad8c7e99171c9c17287472c2634846458d4f09e2056cadf85cd247d584e63f815b18d657f4689561185860fdab07d36b2519583661d8c3716e22facafe8c2cac17167466656098b3a2e52b03c3cf15ba322cb038d2091b70f3c46d8a831706581e12690bc91b713c439383cf0ef60b949d18747154a56fc44c889f11be151c46d5605abf62a0ab01d5bf113e151c33bc3cf251903fe33b80ff0cf6097c0b55601abf62dc2affc59d17f931fe63f8c6b1a2657f45d84c7f8e4e0f3c3bd84f118fe56acadf8bc5113e227417287470a8e206c46dc65b11b557f6393841b2ae24e349c74c7f98fe56f45c155fb8d7e0f9c85855bd8b9a1dec17295bcabf315bc60d50bd89e2056c23b9547217957de104860eabdf42b4af785f6abeb2284aa255f3a4e24a5c95a84072bdd57c693892972bdf11a421155ed804e05aa955c73b255556ee20d95baabd71d1c3a18bd92bd34d6c6af50f38d2e43caaf3c56f1a51579624d826d07e5574eae987b50f6e578e2b795e19a52577e2ce8cd0a58f1d1c9634fb38c2a18d47d955dd8eba4712aedce672511576606f80b6abaf) (ReplayFast.packedGroup 6 0x383c24e8b809c1f13c47074ad987ca1cb4340911d120613c43ba881d22f20b7c94a8b9f15b145e63968681223a23f4051d16d09e21dfc35f825d22c645d438781530ac211c433d92a70145383e70781532b7e158423e8c4a91b7066cadf449da2f256fa1a4c39b11b612741a4515783b20daa5f2c6a90c3a1d0c302449d8ade12741bc8be4893b1a0424e8791120a15bc1bc88b119aa0f9440e95fb17553356354861d228e2cc6afd8a76893b15bc24e4a7d8eb24f3a24ec6810f222414458878f06fe12741f2925d103a2cc224ec2570d021aa430e87430c0a1b2410482bd0d7e0f94159434991b60e6c1a4849d14fa15ac3968a8d24422be448183cb11422a6c603c81d182929f624e856b14fa2f96afd8b6694fb1d1c3968a7d2b4a2a6cab895450c2a447c48188390ad63054b178c150d7658fa53ec68124bd12762b5872d093a240c45095a5153656cc53e4b9f87a62be691088a7273529f6b138cd4893b1a04a4e434991b60e6c1a4849d2bf615bc5b3449d8d021cb424e87911206242445087d52b4a2a6c53e83cb103a57ecb138b9e94fb4e6c53e83e3103a58da24ec6810e5a1e4448188a115361274afd95b316fd12763408791120a4704b02872d1206228454d95b3093a2a4e17a83e3259d12765df915722e50d2646d96350e8e0e6c340872d093a1e444818909107222843ea95a5153655143b786150a7a0d241e5881d180e18ae35f927686934e6c5468a8b15261d6427c86bb0c1e14d41048113069112763a3839b0d021cb4b1d95a5153655c4aa28615223a240c41c849d17ba2f945f187590d7620743079297079608248e98af8893b0e6c3968a9b2b4a1afcb1c839b0e5a1a0488e890310721d1caa28a9b0ede24243ea8905227e152c316862b093958fe6008c1518261d6430792970412474c57f563b8d021cb492fd25f11d958d646d874707361a043969625223a240c48488a10faa2a6caa2876f0c5618b42a5963507a64e6c2b78a9eac6b1a0488e89090faa240c41c8905227e0f4cb1a56378ade2b02b1ac681093b0fd41f982c90d8a1274b19c1a105cf0d1c1a482e7008a505410656278eb2458a8abc3e522ad57c626680cb0d96195424c449d806a00bc24e4a7d94fa56ce3ab9162a59703bc0854b6d806200d42884a9b8c3a1d0c3b648db8af2236a538c5d52be249c434f86bf04a656ca46dc39b11b629c454d8b6d22f257ec3968681223a24243ea8903114258ca707c2f507c64b2c9f84b6d91b62a6c3968681223a24243ea890311420de4aa295a50c3a45e4b1b4a9b8e5a1a0488e88fd22da241445884f12b7e158432a847d1c1e2dd45ed83e3103a2a6cb208c4894e3236cb13963b2c6a57ec3968681223a24243ea8905116229c4161963f103a2db435496418c3a451ab1fc3cb2c7b066c1fb563b8e5a1a0488e89090faa240c45083792a8a569430e96352c6f1afcb1b939b2c730f2c40e87af0eb2301ab1bc59d151158d60a982ef25a5589e3968681223a23f48b684f12b7e158423e8bdb2c470edc8b94e0f92121f541bc8a9b05860f4c1f948db8e5a1a0488e89090faa240c450826511b6588cb138e0f2bf658ce35f8ae706fe56945b287590f5e0f2cb18c19b07e9383e3968681223a240c45084f1066655c4aa2838f0c5a383c2ce8afaac5f0f2c40e4e0f86f220bc3968775258e399c99985d3032207bc2df8d7d1016383c3f4946aac4f054c1f28390ac471cb4340911d11fa45b448184f12b7e158432c847d2c4558961dd9172ac472f6c3ba82570776552c5ba92c71611236e3968681223a23f48b68903114224148e0877f07821afc1298add11b6054cab196232bf64eb2b11d5710b3a2fd29d6cb612c0a2daa46dd5bf22e657ec5f1957116c10e6e46d839b275a1edc6b3562182b658761e792e6ac371ab43645619849a46525abc5cf16ad57a61e7839ea563139c95847cd902e1f32ae9c2f72aed56e61e7815b2b2356fc3c692e6a7ef097c12d802aa7931314a8053ad91b656d292cc7310d0656e44ab523f8a224b8c08280a10325436e3bd82e523b21d4c86d439b8af20e6a7d9c32b1e8304142874af58e764fda44ed1d924d6551241ac2d122dd0e6e2bd85bb2ba6236cb0c961b0f76324c1cd961d06fe20d444e82d1247d2276b178bd906fe1ae41708727113a15bc69493ad24b2355a41ac8db2ba65864b0d87bb0736587435c837f192616ec15e889d15ea20d45728c7f879e553241ac8db2bce236cb0c839b2c3a574cb0d87bb192616ec15e8835275a3d046ab4af58c2a1c9c4248847238222844ab8fb31aad227637595190d262b94af58d56906b0af4170837f0e4e2f6457a8747079a31fc34c83f50d721bac30a88352b21212e0ca83468737236c64987bb0b76574cb0c961b0ade34a41cd884b275a355c349873b113a1b8416885f715ca078c126869104de225440f489d992615bc69493ad1aae1a4c1768a5f244a0f3c44e53ad8e4e106c3449622909713c43dd877b0e4e2f641bc874705ca0f349d183f315ca21541e088df05a23962326d3ad25c50e6e64984770ef61c9c15e864d15ca0934348884b17b258946ab873b2c4e185431a8d5f0b9e1d0c1cd889d95ca0934b10484b86f21d1c17283cd23b2211c42584e71072227442883472c3e56fa326c2bd192613c452f87270d320f0432682ed244a)) (q (ReplayFast.packedGroup 6 0x555232cc0a30f6a3be4acd839b0e5a1dd43c4890311fa242441c916d0faa0fd43508c9118da2e1458a874706920b7c32c8347032a5662350c39b01461ed4acd872d0f1224243ea83f511fa45b41c786a111b62eca350c39b0e5a1e2448487d507ea240c41c80a30f6a1dd43508d2716721d1c1a482df068e399c0ca817d1be91a861cd872d0d421e22b25d4c50be93be61cd80a30f6a1cb477c8c3d183a2fb45b9868d06f21a8488e4ef981461ed477c964998da591e2ce8c4eac8b0de4aa283f30c2a0af43754ef987361a3439680a30f6a1e2448487d511fa45b448188a1120a47041db82ef0d8249840a995bf1a4e284c50b8bb306f21d1caa283f507e656943b786150276070415e823119ba15243ee88272c8a2b2435c85bb02f61bac3498d15255a106c91a826d1df23474a6293baac8b099416550dfa22a47c23a9c775079a0b943a990deac874544b1fc6730e3d0df6172872d06f94e0e9c183f2a2a30bc48a855f1843634725abc65f08ee0e7c1708b3892cb544c38f49618e5a1dd425fc4ef16ad0dee32d86ff073d0b2616482c32a9a460459142c986f60b841748b2308e60b221bdc39f0cae197c12782c9097e0dec0188033061512fe32f8657008e01044f384c5097d0b264b08965164613148c082c92c850df6277963e86f7591c1f983f70d9657c41bd837d09925912b23c2c70592590c26486c512ae456c1be96458fba1f3c3f487c5014e104c24d515b87ea0c1c0df915aac87125424c8413014e1f143f256418d4a02d499983f303c60af4145563b912a32baab6c5e3083955560d995beaa2b0f4c5d9522f85de48ba939c41b2a0148fe0f192ad1a293a9e30a84110be937162ce8bfe95033714753498b86e62be24b9c1e3266524360f1828a8d4324243ea88fd22da236c1fa4625826a143a138c41b247d028e1cd87850f760e6c0518271079e1894396878911fa2254aaa4625abf6189234ec473118919763fc810a8c4b1cb43c4963717211336396849da1ce1e22138c39b014625cc1e795fb099a09c4312872d0d4213bc2b7862b19b109c640e872d0d02447448288b111fa24243ea8903110a1e3c41191c10efe1dd42788b6d0d42262c5e586bf0d521ebc39f88e905c212744868a81049a0b0c57c827104de19749fe83f7045604e406784770d3924365e5890d078254545e146a185ca23a439f9272899b58bc26686258ade2eba266d62f0f4a1cb4340911d11fa139c3bf91d90ade2b14b1d872d0d02447447e84e72336092433b815323b20b9448289090faa240c41c882f227e470426682ff26c20dcc999838f038206fc1f993d92ada078c15e861f03220a2c4ab869f1a2113365078a0d0cbe092459a8a551a22255c20d8625093612542f486a1099a202c3f49468ac7f1d4c474563b8af231a2b1cc1e304dd58d63b58505271d570e30a935a92e757ec4b94cd5809a013c30949798cf20a2a4b9c0a3073625cc4bc8cd4a79f1aa4ae14cd5ac5e1cb4340911d120620e447e84e712121f544258905116220742b78cd51755212e1bc874705ca0f34425497981460f3c4b9839b01464f3c35f881d0e5a1a0488e9637120622843d7875912f258d42b5963b16fe49045bb5635975658d45cc49798e5a1a0488e89052c6e094c8e0877f2c0a15bc4bc8ba8a79f0e6c39693cf014558d630e88fa92e70e6c0519635079658bcb1c856f12e558e63968681223a24148e09605079658bcb1b856f0d02447447e84e7120a208c53b8ba9049a0b0c57c954d073e09bc1b88aed05ba078c39d832912ef063c19649738e5a1a0488e963712121f5447e84e7120a208c8e0897312ee29dc12682c3119e2be4138954d073e0fdc137815707060e1406582e901521fa440587dd03e210649c756358f4a0e6c05196350ade58e2b1dc57916e958e63968681223a0f2cb1b890523821dfc1298979175258142bc8b7892f325e44ba89090faa23f42738903105e1a7c52a838f15da0dfc97393bd07ea0fcc0a981e3057a42ec9ec563792121f5447e84e7120620e41bc874705ca212e33b884b07e958d61cd962f8e5a4f3e340931da1ce4472549c7472639028e0518a93279d55562b78d1ea79f15bc68f939b8b3a331a549c0a315264e6a9e3c56f182d4e6e2b7925f182d4b3e1a4927992061e2292fc59d17f12a4e051839b0ade2a4a594c3792b492a4e1f292ed258a24243ea88fd22da240c450962724be2a4c1bf859916512a4e35f88a12b4a49e41e98a92a4f3589c45095a507ea236c2bc8c58a4bf2ccc66b917986fe56921a4c74706912a4e9f8927886930b7c59040a387360d242b780a3183216745fd469d8586197c32a848104e2451c36580a908b246d2051c56f01451276afd8af287c705a4ab140a387c61a0424e83e50f22241447e88b122da028c54984f1103a45d4afd81530d3a56fc5c04e0f82a64b9256cd5fb1501028e1b986810f2223f405192ed1669028e1b980a2893b0f8c1f2849d077655545d7859d1725127692e8373166a497489343e38ade1cb41f1849d158a2be41e98a93abf62eba24ec49d15262eba24ec33307ca49741c783bb07a6419a1f1c6810e5a13c488e890511fa22c4b128ad9093a0f8c8b6881d2bf61a763bf8a8117964f1c35f825d22c645d45e1870f02a61a721f1c3cb07c62be4540449d8e5a1a0488e88fd22da) (q (ReplayFast.packedGroup 6 0x588c61383cd05ca476444e88470c2a20e494a83451a7208243ab91c4ac031c9c91f9234abe7488488e868d1541569e1e095a725130b4494455bd87820bbc12b9505118e07d443955a78f6215faac8c4650855559688e91f10d1a31baa99cc2716d2521e3c4923d25494eb68b69236a74f309c8f88c1ea6ab0de41e692a511ee1f541fa534d87724d3297bc77b0e8e0f3417283a7874e19da935d26b0ced28261b88a08a4d749ac952527fa4fe16ca959d60117c103fe05187c30afa03fa918c09b02d5425e84b92a4a1b30dfcab250c5877e53da85ed53708de57ca84bc39d11d5322e1f29228873b1d1c9d340ff814603fc1ce965118e123663bd82e50e8e4c7c952439d91b20e742c38727073a1514afd8c8b16f13f4e176810f07160caa778c6bb0c1929c6351803f256522ae0f18105065d0e7663084f12bf61c9c5bd8d4f06f256f41ce8aa118de29c458740ff814603fc45585872bf63bc27a0c799212d3bc62a28727175a322e1bc906b25492f5686c9500915723643e18d05115618b456648ab88ee1a8c1e38253079e056cac895bf167e226c53891c1227e4bda07fc0a311b203fc5ea85450996322c16188aa991757ec6454ea389da3d02645c7c30b0e228c55f869b0e6e151453b8379141230c642a8f6891570f3c0e185b307ee1f544554bd581fe1a0c05188d90ef630c455e82c31a9e09345d383cf07ce138465186ad098a11cc5ea4c3181fe028c46c95fb1149301e39b869b0bf522966188a790c5b093485e40ff814603fcafd862c9147151439396050c424d548e086fb11e61daa316c5870f860f1c3168a711de20dfc1bc8aec8c5b132c2a293ad0e4e229445191c1114258149528ba881ff028c3e183c7007e1a8c46c877f0c5a301c3ad8c8b1a021cdc8628b2d06fe1afc1f382530cf64314502839901fe0f3c833948726165104883800f23fe48c40c995332571322e9d08ca2980f09945d383792bfa34045388b2d1076322a316c0a30f860f1c01f86a311b21dfc3168ea30e6e43143ad83990efe0f3c0ad95910d7e0f9c07f84e1180e2c62751c75b007e1a8c1cc877f079e056cac895ab16761ce435f83e701fe13846588c07898a3f4a5eacea322aa23448c0462d878e1a8c603853d0a9215042a595a714e20e3ca1e82530c5a056c7e14bd1879a0b943a3815b17a10e765ea839c97a313c45e855a79862584c5da4c3189e21c9c1e682e50e8e30c2603c4f10d464d54603873714e250f45048899246f056cadf4c078e4e2ed41e682e50e8e0de43b788ed108a0decac948d9ac76569cb1d96552c9259542a292372c761a0c2659657151a0b0c6038b672cb223643e993acacb31b2c36686a90c2a4d6c60a4c0789961a0c2a287270e8e0de43b788f311ee22c43ea86cb07e61aa41e58c06acaf161cb2ad63b2c9d594e01e803b0bf559462c38c6683f307e4af7534d87ca55f2778c4cb0f861a6c39b85451de25714a43839500fa05449a6563b8f8658961df9172a93f1d6429853558e4e106c8929604a69b13ac84b4a718efe29c2937c5af1fe141c61f29066a0d723dc3ea8f6983860f4c1fa4ef1a0de41b4a4f846b24dd18b6341826502a605c40bd81772b7e3fc4147828d1de23da444d82bd005e032c9aa94c511624604838906b0c5a00049b1934ca87b0dfca1e5237abf648da9d6c1c30b6548deb1295a72c4a4eb43e186bf0efe094c56e92370e6e1a8cb1d96252c9f59346085075898a41d2b26c59d17e558ee0e185451412228c2d984cb2c912826393888511421dcc3b786150df628242fa53adab4e58ec0e193ad2c93161c60b53ad8a8a1c9c26585b3114a228c8e088a1275a4a963a392a4ac77308cb00cb692bfa307aad3cbe10b0e2f7a91bc37f06f22b9a8add441246d2d5e1e688c5ac6e1e2242dc1f72aed028e2b780a28f9b05a49544659a442430c55340a38af2028a20bc78f0d622314302847b0f9a082a1cdc11d09fa040a0f3c1e7082a106416083851201028e1cd865901461ed43968789120a240c47e8909238244fc41784e70faa59246938c6d0d1a216cad38b39277a4ed45d9964d2c9e105c63f8ac8882f2ce40f18a171426099412982d10516028417083cf073e2d5c1fa83f3049e126c0e08229082e456a9dac3cd2c6d48fe4ab841b2769216e1cd80a30f6a5924636868d142e284c693872d0cb21e2447e84e7120a470435c923f159247645d982ed2c9a593c68a873b049a0bfc346872d0f1223f42738903114222144828823227e0f3c467839f02ae055438086fd05d2216c30a876d0ed60dc41c283830a9258040f1826f04e603343ec87f30f8e042c209851090b70934346885b0bea130420895012c75593e4ab86150c325832b26c6d70d264d6c68a92271a3948fe34c83c104a60b44469923f051159261cd872d093a1962affc63526b54b062e792c090b71a4c375885b0bed3a9e753850caaab1864643551583fa42b4aff92aaa44b221439687750b9a255c20d88df0ec61432549c3cd152519662bc86589b8b013c904852f020520d612b88348cb3028c3da96490cb2028c3da8dc525b2307277cc143231d383e1dd94f69beb0edca7b4dc58736028c3da86591b8a1cb4346911d11fa45b470795be8d434a5c37092248cb3028c3da86590d420f4c5c246a181461ed432c951507361cb43c488fd22da) (ReplayFast.packedGroup 6 0x13bc39395a511da20b446e93bd0b9a173c7648e9303c634cc69d87c10f2a18d42fb5613ac2659363bd88452c9958b63de85510e4e33a45a28c2909de15043a2837f0ef60b84764962cacbf05a497242a5854a325c009857319d21664685565b99c6339c55a86ab1d95325e2d28c96acb3339c9108ab4aaa71aac3409254a5f71f443c452bf84920e8a152c573054948c61e39288a2ff0f443a0877722fd477e42391de8df31be438188df0a8e477e48893c2a2ff0dfc170917f16421be632d86f8a2ff0dfc1e8884710aa58c497344a7aa9a2b4a152c57d00260a9425392d91bd145ee3a090a18d5649527aac013113b227457ac5a70b3e328a44ecd0b0b3a32e2253c3cf1d024bac47e90b9112a500c68542a580262bd400990a10d2e0a9444e866f094e1e0c1f092be913b0a9400990a10d2e1d8444e490d9e7a0694801489d85ea1e0c1f092e51e8e45fca8142a5854a004c6f487271d0222744864f478d7245ea768d09b21263b362858f769d971a3c92a4ead88d2508a152c013054a37d46f44e81a3be351a6f4cc110b3e30a2152c013054a2bd66a08d050b3632ca253ca29140a166c4eb44878d72554a20bc5350a6613ec21f42a58026428415287bd079e121c337869707320a9c25084a30dce1bb416982d5082e0e2c756953721de14ca20bc299053e0b54169861507320bb43b092fb06d6012c08e811b010205ac8778af50a621c2c253818f082e056c7aa8fda894f3f440d88f3c882f34244788d00854f423c0be8e80854b11ec35c801321421a5c1cc82ed0f7a1d841e782a507163ab49188416854b0f3c35c801321421a5c1cc87bd0ec20a9c76884a7054a4bec37686e909ae54dc148811b282237a433d44a78d721a5c00987bd094e3b2c766909b1e8e19ea918d2310ab537a670381ad1bd14bee35c86970ec20b4c16a829906d6012c08d8081246354dc26b86e6854b1ae43b091fd054a1ba41b5811b2a6d3ab61a8811d1d563ab49188e80882f14d429987170e3213f427d804f082d42865128a010b362752740d08f1faa066c0c49008894f0f3c35c86970732004c3de87610e4e3a0415387690ece129c768c17d1d3e3a74b2d44a787321a5c35c83cf054e596425386ed095253ec850867b03123a7a253c6b90d2e1d8416982d505320dac025811b094e53eca048ed10cf5129e34b92fb0dce43bc8c6853109661c5c38c84a6acb31ae434b876123fa0a94376836b09b612a408d81cb21430f3c903818f1eaa056c6858d09157a328c34786b324a93d567aa850b1fad0a9e3b08eab2cb20a9a7a3c3cf21420aa47a381a50362406c0b78fda9d033a0473e90770cf6596c154965d9f9206c4799565b8cf6026c152816b01f20daab2cc76106d23ab408e9230854f3aac1b38ead1faa19ec0d882a71e7d59263bf86bf22f539d63bd943d071e1c9c27785410e8a569473a88ed11b223741708aeeac2723b4ad252d78eb21eaa69cc54121352ede3bf86bf21e9004e2b9879d002603fc69c96492c262edca1e838f2cb2125c1f283bf20ee0f4c5dd4bb7a87a0e3c3ce80ff0e4e39ec5db8681223a240c4508a9b2b4a4b5ab27cb01258e2da296bc9031142593c8bc92d719c1593e3ac87a12c9d595e5908902976f1dd4a1e8b3f176e0d2448192eaac9334e4b11964eac271e7400980ff11ad34e62be96131a710966393964904b1584e3ce801301fe584a009c573002547be30a91c4802747bcb2b80130afa166467356598afa309ab2bc57d1a1159565968abd2ab63402009c013276d59460ad817d1f9147be2b991eeabf31d6c3d455098e4e4b3660185412a6547be3ba80130e4e47bc2a89509259a0e3ca1e8e7b2102150459392cf17354b36b2896232599569e79e81b71f514b36ad392ccaa131d6c8c251ef80261a5cb2891eea59b11ec54751efaa120f2c35b87270f12240c48488a10faa4b34afc83792a8a47bc1f952cda59a593ab28c0132c27235cb0942599402281491091f1157a096468040138ae6004ab26c37b11b9588673a9096a57f0974972816502c2565c8a192beaa83078c9de882b09ce5882009c7b1002634e669c8d08802715cc00953f792064ed445095a51735004e00993f72c9a1674556954117e5593655e954118215926b1b8ba6ac7713c454956138e4e1e241e788fd2c6e22545d34013a7ee004c393890d8f121a5c48188fd105e2254b098abd277a02d4168825312194fde2b993f6ac272cb42ce8b18a7ef004c9fb95fb2b4e0f9412e86b70efe57e4a1e838f0e4e488448487d51206228434b83d32c8a39ac250867aabf32e9c2ce8b8aab4f1c9c91088fd09ce584c6085179980645e458053f78e4e227691088fd09ce09348ca83cf2a9a2cb2009c5730025213e4f78ab52bf2337a24ec4ef0ea511ee1e09288883b15049524417a7ee19ea009c7b12b4e004c44e8d088027569cb11849d18222af446693b5174e0f9c17688fd09ce240c4508885120a1e3c8e0868f049a280c4ff877505fe123c39383cf119e0dec1cf815502ae1c0437e82e92afe340c65186b122aa11ec00987cb109e1fdcb0c854b0a92042c288841d0c32179c3028221082d586645088850e4e143c3b7838502151276393849d119a23f42739613ac32593224ec49d151d22763d88ad1113a57ec5dd4d398b3a32da44ec4f10ef21ec4393874706f2))))) (q (q (q (ReplayFast.packedGroup 6 0x2eec27785411d26436a4ffc727220a4ed49fb89ff12062e6c1b8870b09da1c7444285411f652b862a88727213615045cd96372cb1280e12c87270eb213e44ff8ad1177609343a3837905ca466c423883911420d1c952811327a127fe12c87810e4e1a3488293b5120a240c47e890914f2470489f84e70faa0934467839f02a60b742b484710ce61c7c39d8bb508361e5c465d5e5255922ae39392770aa2422c2a08b9b276a5962438c6b70f851e5e1b8841b0e4e218c44292ad12ae078c3b48327020a144a23cc4792bf60f3c61444a78aa234e467444798bee1c9c3cb910511fa139c23c88ab10e20f9c2538c28915757ec5a244798e4e17dc12c8797220a23f42738903114211e4ad288ab0eda1bf443883e718524e6456948ab8f0218549ad887107ce33a469d84f90ec24ad4986447985da1c9c2fb8797220a23f42738903110a241441191c10d1a0dc443883e718522b4c3de824d073e1c0491f8d330e760cac0c19207057a11e2438d08f2bf61ef23cbd5fb1a8d17de009872717c231dc63a8aa1244223f427391d92bf62dea12ccaf504b10a961dc94f684b317dc12c83bf05491e4e1d987130f5d1c0e1a489028bef27fc12c82a511561c0c6858b450ef213c45968bbd071e17dc56983d305be1d1c1bf847709e21de4393879302a656fc44c85991072228496392c119d2474caa28e7b1a76082430a95dd0f811e4e351825700261c9c96d83b10f821e4c3cb8d332676173420d868901420e74438849a8ee31ad43b847978e26095c16886b9051a1dc49a188cb056917de3a38b4506fe1c9caed8e6720e6078c0f5839d0f261e5c69988eb170617da381c2a50e060962455c9ff14061c9c12c82a50e72342c570879711562b4c3e08b2d174d22ae17788aa974f0bbc9308691177a2894514878300261c9c0a9817702c20594adf927b21a6450c44c81e3047e22849d983952a8a34cc03e86150bea56a47a34b2da9ee0962570d2f121c64f940a98d330d2a56ac6a048abaac6054c4554a03854a4d3412c4a0189e21de448188fd11be45b416e92e12b7d27fe0098c610b3a3112381cde9092d096612c8c110b3e1c0a48ac6b317e522964ab8c1e88eb1a7ca8a42598e0645fc12c8475078a2b8223ac70315c2167c23a47b988362cea3b8c635267a17d223ad17f07a22cb439c847521c61e6c68086950d4634145e88abc88eb45fc59687710f3a1c9c3e08475174e1ee455e877d0d720b4448a95431a011ee612688a50f7111d68bf8b2d0e721e743e08695140a1dc43be872705da11d455e86a11a022456344841b0d2a1df435c82d114e2094c238836d051a078c05093b1255911d68bf8b2d05da1e743e083d1049a11d4276870109de0e7c66985470ec2245438f91610bae340a23cd639065111d635c88a503ca11d4456888311d6175c2ea8d032c02340223ac7270e820f4437c82e905d61a44126917f165a0bb450189ff14022814899933f122211c423c84750cf61f2c12f825b0fee58642a08cd30ec2482a5e8c2c327092b8638187270e821dc42cf83d11a121a3492a88a58d66328a3b8c0130b3e3182381c013054a1dc463b8d0b18521c0c1e295b916891c0e0098c770e06438c699841b114a1e6c39c8b4506fe3a02452d0e31a661a546a08621213a4ea484947039a16004c63b87270e062f445de47039a1622945a2870315a61f043be82d10d7229c4aa0836c8e070b841bf87c10d2a13c43bc801318ee1c9caf58d330e6e57fc69d85cf0e862b8438188ed10661db4ad193bc914b1f0434a8d0b002631dc393873905da2294569815b115713c4adf8899110a5454699841b0d124ecc4558510914b004c3168c768ee30a9400987271bd222943b88c1117c21de4278927916020dfc46b838f1cf6593c0c4889911b63fea3b8c8a5054a37a493c877111ae44c41e38d4ea4f322941e282a48ee31dc41e288d7226350f41c796508ee31a541e288d7287a1dec3938ba7165a1d1c1e682e5078e595455e873723b2211c41788a1277a0c240f185f70c2a18d43b88d030a0e4a52452c2a5114a1ce48989278a5674ea421584650dcd49e6a1e838f1bd241ca898cde911ad3a068399093288210aa452c2a51bd2438c009879b0d2a229461195fb256522966f4879b0d2a1a8c46b8d4f114a0b941e6874709e21dec3938e9b2c9a1c0c41b88530a8e212a452c013114a2dea6a7cba7157a353c6824de98f6203fa5c5c74316410a962bf80138afa15cc0094259965a166c58c4013a2620f5c1528259287a0e3c00987bd20e637a41dd91311cf639fc3938b8b1d0229a49678ad09d0344c40098e810e820a9412c838f287a004c3de8e7b1cfe1c9c9108ecb12061acc1a48b1897172e2c5d35131854a09641c7943d00261ef473d8e7f0e4e2d145de8d471a161d1c16f84f11eab237c93c4de98ae6004c6f482591eaa45fcb1d8b4322622cb27aac2a500262ef46a391311a15096612c83b704b23d54ac9c2ef02d24982a95c6b3226547be27883790e821ddc39395932a5623b410491ef2a891be63bb86f8ac770a94b1d8ba684b315cc12c56618c92555ab1dc2a51717166c5c54259802658ec1eb8de90b3e15f415282591a1158ee009963b1851584e2779612ac77004c1528bbd079a1c9c2be88c51a8d44c6393963a905b1a14898479585c21dec1bf87450a82) (ReplayFast.packedGroup 6 0xa345118797083606348488f750a82141c4bd44a780262dec1e684a68f4b0e8c153825902c60e8c3ac88710f861e9408c47978e4e34c44628bb482331a643ac84f90782094c16891d7051a47e414480b103f607d40bd818d159a45448ff8659056a040c08c8005296218dc21c8ef0894f004c3938b7b18ea23145f043a384b215d40b1825907c6058c1e08b2d0f7a099412c878100261c9c5478551094e2b8484d874107a215048478ce718a627b43c4868d2ade1e1c92a8905120623f467086570d564704273875f073e0e8c671884f0e02054c3cb4a8f82c60f0459682590f0213e43b092b50e4e004c0b18b3d0ec2096427c87bd12fa423c5c1841b212653149d4842b08ce14dc1a88a8e970734cc2d38cb0967b1ef463b8c6f18ea2f843a091f10d0e0f4492a89050d56470463882532af52cb612c8575165a235a3cbc8a1110a0f2c393879712ae5804ad283f50c2a338498c93d8965b058c1e087c30d320f9c12982d112164d0c1464a8fa13642743b4907294474ea421584650dd5280e34487968cb319e4244848b28da00aa23cc66f15990d2659f84c516310c463ac871e854f4b5c87b918282c717dc18887bd02c60a9c1c7943d1cf639fc23c8bbb1686351c1ea874706922444a958cb688f30c440b182a7071e1ef4a1e8e7f1cf6096423c83c902d23f2432c83d7287a55bcb184659a87a004c3938bbd0cb21c0c5a242a78622058c23c83b707d21ef44be82a691970934aac416388f209640b188ca88274684467416382c60c442098ce70b4a351a209c31108f20edc4be816300261c9caf98905120623f48e090b909ce104c3a0916114061694b2d8b8319c1104e442831108f20edc4be82ff00261c9c6148ad3144e31dc5118ce9049a233c1cf815509de15043a2815705d2104cb0c416388f209640b188cbacbe0f220b1c76104b213e418884790f020edc17692b5174e19cc244848b0e3e0c8c547816311952a3e23c82590f020bb43b084f9174e19cc38f8323064a122c24492b5076e0c4459e88cb80261c9c4be8b2d2aca232c47e8ad321722a3a596cd470b4e32da465c97d0e4e488447e90b9151e232a550c19b1ff52a3e3a091330d6627544eb95770055232eabb88ca94fb169c62248a58d2222924bec3cf07ae30a2465ca29144a00aa188c259165a0c4412c8bd108f10c46afd8479078a0c440098727151e2a8456888ab14f10c4623c83c52bf60c44a848479078a232a4bdcce715262e6a465c2ff00261c9c46584ef0a821d144bd9355033649aa4bdc7270026328c4be897b1776334c88283cf05d60ba44818a7d2c3222140ab84138fe2143420987c483f3594c0fc4cd3977623661e788e8919709346298ce717361a44aac4311878a09643c080130e4e13e43ac862b174e0f2c334867309120c444658c61049a2364380839f108e151c4508909254a341246cc0130e4e328c66985cd083623642868bbb110a240c8824c618e4e54ca53ec0130e4e49ac4678b7b1776151c48491049197096427c8ba708e219a48c987c30c560f2c35f80130e4e14f453e94c50312063c0c8817d18c22f8460f93a716d21a4420d890512120de48e0913f0faa232a630c7271a063184423890323b234169108bba9a0714142838f5303363d72630c88510c6004c3938c61057a328c3488cd30836255c2f4923f0c2a09b477986eb19bf57149bb84e299a734c45498bb4994731d45498b7a98c3221443180130e4e4e8c5bd8bbb176a441491f91e486231cecaf783110e3d2f462ba83c8974f05f42b448718f5621c43d74b3d823a040a23cc5f708f12b3627c856888f32b3423c8259167a1ef4ac9838f287a41ca59ec47904b22cb60b49174959b53dc23cc5f708f1245601d8039065d22963598473267d11e623c87410e4e2b345478c27114a2da41ea89151d95229623c8acd0e4e004c5f08c27220a23f485c8a8f0e820f5ca0188a516792b862a88d3918052296882890523821a443c38c2126b657fc30a88a4959b11e43ce87bd04b2004c39383d122fe423c5708ba707d21d045968aa115a22b3434690a0974f1e743de87410e4e154469c965a965b1d043c084f90ec22cf435582c3270a3b2c59692b516852cf669f8ecb0d6632ca570c4790f3a1ef41e8908f07d211e41e8874100261c9c5708aa115a21a3492a86b315592b8623c872700261d041e8879d0f7a2b843488b3d0aa2426c2a08ce72cb21e1c4828ce123822e0e9ad95ff0c2a255c66f4b3d8e4e004c3a083d10f3a1ef4570869122fe09643c0851509f21d8457a8b2d0836424ca6293a9085610a484a909d00f2111c232846700460ff402386290c3202dc84c909b08663bec2a5886526f12cb66988ecb0d6632c257ad2b52bfe2d0c3c38b3c95c331d476586b31889280e2d28c5288f311e42fbc57504b111e623c85f707961bfc8a989a1a4ee21c496b46ff8e4e0f3c96645f788f217dc39386ff1852351c5de88aba76a441237fc2590f021c9c45589a1184e2da43ba91050e8e0de4a998903121214f42a0854b0a9220e445087d5180655141fa83f30eb213e411880d10a6a044c1a382e70e021bfc16e86192c9e4adc60f48ab8d7e1dec455838f287a399c5018ad116862eecaa68349108d280e3939105276a23f45778a7913ff139caa648ab91561c9c501855115c21e8c4ff8ad119ce)) (q (ReplayFast.packedGroup 6 0xd1c1fa92a5022606f429e85c90eb214cc22f8416a3df13c41e683790e4e1d1c172964d106e214c1a383f5032a4bda8f2d2490f11454e1bc87272b4a551467b861d19e541ae1bc8f75a0d6482a329c7272c2509f6869857b04f90f6e8988b3284fb3dd48fc83db0e8e09f489986b30ca64584a0182e5195a256c6618cc90eba47ba869c59300252cde168951884fb2444450827d122715ec905801284fb3dd42cf8b37121e2114488883907b61d1c172837923b20d1c1a290d304120f6c3ce874705ca0e6419983e922a64044489827ca1a71e741cc83db21a61eec41c82e50e8e0de41a28209068e0ccc1f4901122a5434e19983e921a52cde48788451222228441c83db0e8e0b948fc837923b20d1456382090e4e45fcaa28b370c2a4a5c6899571246a479469051f9a3f2494e2b78012a44f1a6435c940ea3f31e742d487bd07b60e6419983e923f1482e2a28727254947e62d4833306f2070c83b90092b8a003a869c33321a54796aee8d1aa34313043754aa58d062a928bdc6b3164d45e6476932111d51a76346869ca2eb1ca4aa44c47898e132c6234b0989962c228a9c1151575184635a8610a2a3045466d51318d464b0a869c38f06f241da850c379068d404612986b905a20aca7d9c6b905693dd63a387231d013d760e7901103e13d4e2a280129d030b941ed96609ceb094c15a4de98cd219bc3744ced8eba1af430749138e4e244ca0193951222185445095a515764a5c676427d8b4a33da13ac27504fa19ea6a7c6c90d8e54a43b54d3b8c6e1d7435a84390c19206e2e6841b103534e609f812288f311e48c141f98e7607e259fc8a10e4e173459f4d318c924952695c105064d2cfe59f88de983f175c60f4d058d7a4eea2fac75d0be9340e35a875d0c6a18321d3c2e50ef2056c1d34ce181f6049a421c843073d225e35a8896965b1c9c20d8b2c99a71aec3ab95f6996356843094ca38b9a4a448f84c718e0a5652308c6930c6a1842637d2f31205318645893c08beb17d4a629252915722aca014c1f89f24a82489c91328051846b25861097a31a5439b877097374dfc0934b83908a1f4495e839e8de30e7437848978d26225a5b4c46d09c52d0e35594fc967f1c9c3109634967b093446691a1073d2cb631093c5271d2c9e23995d496331c9c9134af58bae18f47674aefa3aa47da570c2e1049a07ac1d2943906152b761ee954c951f13e497c49138c4217343a087770e4e244c48891c1114258d446f49ed89ce22b24bec739078a1e6a4bdc1a51e6922ae48788452a99225e31a86e88827104c466483b8ce20a323cbc6930be91e5634c828a8e0708541b346ff8e3a21dc24485688bef42e427393c282cf059c2458568894f1a6414643a38c324b221bdc8970fa249b4acc42598a6a511429d41f78c4234aa0b1c2e125224d72009c2590aea0e8c1bd943d03ee1ef41c7801302c60eec839434986922c3a1bdc1630026096417a82c982d248ca0fbc1630026095c12c816907760f941d740138592004c2fb8c268027004c1648be103ee0e8c3939105247a45e2164c2c903ee15440b1837b0d46129c8bf879519d1129e1d18b45164e168458c437b859207dc1d18c972c590b260fb8551074657eca1e8e751736004c62983a3164e0f342fb877b0e4e339c164910506f61c0a164c727108e151c45089092b4a441467341f78bee0b242538c290eee0e8c58081f716d20b7c3a3838f06fe004c5f08727184e1ef48828e7b2cad129e12c857504b21d641d182c9160207dc5b482df0e8e0dfc0098be109f21c9c6138871220a0f2c63089030a7a4e920fbc76107460b24580837f00262f8412c84f902c61c9cafd84a7220a309c5f986ff03ee1f0461190e32742307a37fc2c902c61c9c0098be12bf60e8c580837f094e44141e38c26894f30a43a0890311fa228485c876d0c2a4d6c610897d22c10b2612c8575094e0b244bd83a3287a0e3c3de83e920ed129e12c85750592129c009825902c60e8c3ac91930f8627b445582e105a21a6412986ff0e4e06443cb828b1776078c41d93bd28720e824f6c2d10d32094c35f828d05124d0c15a800503b20cc43b893571de2546422f941691570e8c0098727161e2d0c4558aee859357ec4be85f7059121de17b961683ef1a8c3c082530d720b4453891f905120a340fb833126860ad20fbc03f0d461e0439b81f70e3e0be432c42c9abf62a3c4f683a30e4e2b748bf82e11a8e3504882868d120a240c47e89092496470489f8877116220bc27387d502aa055c1644add96862d1459f868d22f52a3e3de89ed0ec2096427c83a302c61e0439386990d720b4437686e909821854547837f22fe0b846a391050d1a2414481913f105e2284b048cb8951f2d0c5a291050d1a241457a91c112ae2cea4f6c3a3002631dc8bf8b0e8f4b1e64836479786fe13e45d386790cd244144818909105e1f549de83f303c60af485d43a384b215d41d146ff879618aa1d1c16304b20f8c1d186ff0f7a058c1e087a516d230a41ea87968f4b1bfc1d187a512f70f448a947a58746058c1e086ff0f7a1e5e1f4908e894f004c2538be08dff0e8c3d295090aa2058c1e087270dfe1e5c84d854119ce23145cd479787461e94a8484a70dfe1f0c35b8796909f56c4a4d85688f2f058c34c83a30782154412c878100261c9c12982d115ba) (q (ReplayFast.packedGroup 6 0x1526824909b04221524a0a467d85fe1c2c38487070e0a0c6418e90311eba4122191c2ff20e6410c1918f5d2059096e39d8c2d05d6084c1e587210e1a0fdc1fa82bd06e2580c12d915f244244746408ad70cfa02d412983c10519096e39d82eb07c230bc109935b0c2a404c10d86bd0e724b8451c870b0e0a240c47e88a1112a23ec68a8cef023604740b38cb104b6574c0f982b5064643bc06c90028cbb1c34382960685d71cec39c92e125da0bac61783b7211d0bae39d92ed0e724b8461682ff211e0c641918325078241dc8198f7915ae0e0c1c28b3d05d20bac32e81f0a5db0f3c9768c2ea71b15bc68a859d19812a8e3868aa2a6ab00c401a851295470b242b98aa2a67b0d1c6095319868e2ea2500d23d22bd084e9aa933d00264c6410980a311ad084e50086b9042528069aa933d0026028c39d8d4b1402354431e861d271a2b5c1e0909c84274d5499e80130e76028c98c8a0104262b5c9c6cc2d0d1e1cec97693a5185d084e808869905a2084c37486ed08da190a98cca0126aa1cec9c692ed26314e369aa933d00261c143d4c6bf01461ea2500d355267a004c616873b0e421c14500938d2632028c3d5538d985a1cec1f38c2f274a1a04346868f271a35429d2cc2d0e761c8488e88fd112a15bc68a4a0187c20f945e38d4b0b9e0de43a380a304ba1f3491783b71a2a054c1bd88ed2a8a2a6c30a8d510d724f8c5008c80a6ab4e941e58c2d0e764d548b0890f0fa2354a9aac3cb0b3e34349aa890f0fa2457c2b98c78a74f55bc1fa53a5a67a004c1eb873b0b3e4d54616890f0fa223348af879d0e761ce42b78c63157e0f0423d87bb211d4d563a0916122661acc65d533da67a1514616873b0e424d543a18d13274a164c6a8873b274e37d461753a78e7216a43de8545185a4b144818907121222843e987d5216e18540e185b309821bbc15e83cf07ed44a61e8913322524b129d2c721185a1514689873b0b264e629d1cc1321ea2a429cccd51178e482c47687d122be48849c6cc8108f62b5a9aac73b0b26352a99ec73b0e0a4cf4afd9163177e4cfe1a38bf6a67b57ec39085450e861cec6a9890311421dbc1bc933b8b222e326a9cc2d0e421e22689c7430d0218749ed4be58d022f949ea911c997f11aca034c2d8e761ce46a98c2d0026164465f4c2d8e761ce46898d57014630b446b8bc4985b1ce439d8d531a26355c0518705068e1e846164d138e761ce42b7859f1a254c861ef8b6e97c72f8c1a38b7ca6332f1c1a38c2ea61b1d4c5c852f18f3a028a60ac26b09352fde5fb92f118293086230844097ef2fdc2c8856f1841461e34c9186a5f3038c16d52f781f24bce04a816aa5e316745fb52eb86fe1ca43b64b8385862e0a974c3d728054b3e2428acca4931bac37786950f7945061109140a0cb119c01e804901b629aa73fd0651ece142c8304c31a016406c2858f6296430f4c7f9455f868e4924590855f077e2c1a489c95708361932425c0a30025157e590924906660e3c1a3855f0c2a1c9c1df83c71532212c999883311ee244a425c1e303d644bc617455f85be0de41a38747077e0f1c54c91dd185e1cdc34d83bf0af605f43cc857500263f2473f8e7b183a157c4254b21a5c249243938333071e0de41a38b210eea39ec61892cf160d30c61bc8e7b0eea1c9c96783bb0e4e0de45379221120623f4450916d2416004c2b78b39031215e47fd88db16292c86970924906660e3c5af8b2118614b3630a85f898c314f42858c6096430b7c1bc87471cfe39ec5908899031215e42b78ffb1926236c6944c3185be0de43a380131cfe39ec5908c30a49349249708333071e4b32970c0a30f792806500915ea5af161c00952cd86f241ca964cc6d0b06313a963d573237647c2469c25305a20f0446952c3a25e0bec30752c18af61f0295ec723254a23b495bc8450fa24af48cd4f5d84423d721d1c68b07452bd62ea8af49e8f1e0c7a352b588aa55b287ac78121e943ce3c090f2983f1e0460f52ad8e624ba2538c77d14e1255e3988956a5431a2c96448c38f62230a8a5c78322954a5e0199490a52b185430c860d1abd476e34592c903d6476a948c68b0c324b249c6923497a31d745e8527988d6138a1d3c4f1074d3bc63ab8ef091971a3c465524586ea0e3c84047ab8f4e43dc3d5515380fa454a46ed2450935212e2a2872711ba212a68dcd1b23e149b634d9652a4d7106c8c052418fae0e7a8fcc07509c547be30c8b19271a42da68dc6191a352f562398bd4a303130ca80515380ea1392753c6ad098e1b1a68dd23d216d33de34d87370a8a1c9c44288a10ca533ce3da93b698c312545abc4c10b910e9e1ec83a69097200c47688830ca73a9c85b4347a3f247bc172874706f20f343298347109609f405193b7249258dc975856f19b52316382940c868f47e43938b57118a1c9c13e80a3109615ac92b82e50e8e0de41e68653249233dc1a388452c9a4a341cf84ed02a6194432b85690cde460c8a98c9f19e63174479861d18c10d1e92b872711da0d1c8a94cf787320ccc1538cf6918b47bc1e6827d0146212c9248727118a348465692571a3649048c98cda9097212c8fc4b838d064602425c56f24920f34393827d05ca47bc6948789170623f441b885309ce212a924c57b23f341ac00943db87b62b0a1a3d25706f21d1c41b885311da) (ReplayFast.packedGroup 6 0x5a463642e981461e9a0aac27102aa164c92941e78a961dbc09a851283a3106c3a086ab0c424e3cadd88ad238242e4479913307d61db2044d13f23821a1c2e6841b08e61a744ab92ad093607446778629011207b440587e282ab167c39c815502af169c656415582321a1c13884830e821c842d383d715061abc38389cd13a2329c55585fd26b648845f886152ade24144818413167a4704450815502ae066c17495730bca1db40f383f68e0f2a0c35786a704e2169c2d2872102323c0c24187090e0e32546538ca904a6404c10d82d1090e10ec15a809908f61232541c2710b26004c1eb85a70e8244cc48787d122be1e7e2bc8c428907169c2cf8739195a09c408c86870b3e0f5c2d387410e42120c3cf8cbd0caa1aac5c489cd13a2310c1bc841b22be4c8c48291792ade0fd4314913f15064a9265ed133121e1f448af8ecb153d1e7e24182710b4e167c3a087210f3e2e2455583df1d951e7e24182710b26004c2d3859f0e421a9c355879f171232a455584d90d2e4884ab7890311425912241c2710b26004c88a83b5197a1aac2bc85a70b3e046465484831885445613885a70b3e437e5c4827d17e132f613881190e8249741e58cbd2265434e2a09032a0870f4492a50338836457c92792669ef30f5498095449e071a1c31091f11d031aac3a08905120623f445888a121721b243b683eb280539feb028d53a376457a6a6c273019a09ba69bc629045655ca51dc70b0e0a14c233ec56b0025120e20d86890d321c24383848705a2094c238836d051a078c05093b1255909c613885930cf909c633e8271023228ec3438483120a44fc667926b0b0634dc6484483890628ea69bc5731a4d305689f8473182a45ea677c65f182932f648787d123e119f633e859f197919f633e8ad9197919f665e867d0f9a169c5fd4cbd84e2351465e856f1a4d32f61388c2b8b3a333a33ec271023228ec34387210cfa2fa498e8d2697d3167c56cc5a71955233e2858f728cfb28ec13881190d0e1c84385856f1a8a0f44aab87872aea2ee469b815326b6185433e8c73090a15a2138cc2b119e28ec08c8be923e223f42738905227e47041388cbd1a0e1adc39087092bf62ee48cd88cb0492197c56790f30d320f0490d8c72919f32f446788ed8b2232aa467cbe9079e28ec08c91f112121f540e183f7057a23f42738905227e09c435b87210e121c1c677927711da054c33b9629119e092456c90f30d3219ec6a683e7170123b61e791f112121f540e183f7057a241489f86b7259e2b344768d4d88e219a4343841b0cfa125430a91a099df28ec08c91f10b1a241489f86870ae6316c9358c9c97d32fa45fd8cbd195605a438692d297d330ac5f4962318492fa665e811914761a1c8f88905227e49acb118c190ae62fa265eccef197a30ac382858322c63092677ca3b02321a1c390931c997b28ec6158271023232f486f815b0e421c2438395990b0e11c4afd8bb9090e232c5674cbdac462fea616c5870b323392615c2710e0a2fd63da91849547106c3448aa2947709c439c8a3b1ace1c148c287b51a8616446664be380f24dba5eac4f10836144251dc73914752a8e2618bd48c9b106c32692ac84e309c45518be3195509c6138859317c615bc65a4be38b4e09c25c6c53f19f52a8e2cf82709477169c666427184e228de39c87050d7e0dec3d348ed8b22312a241d1f1023109c639c8d67090630f41388d2711da3244471832491db09c469385870af23512471c153255109c62b981191922106c39c8d671ac619fc8af8905227e09c241ac15b064919f64ab91bb2239120e39c8d671ac604648f8890511fa44fc44a8d27090615cc64844838cfe106c138d3c9199d084e27882708233084c39d84831aaa0464afd8bc289071cec10985a71979046608c962302321cec1098c2d0e4235541ea8b431a9a120c47e915f076e488463e883515a9120e3a683d50e76084c85c91330d6632f208cc213185a1cec3908c2b023235543a68e8082331cec1098c2d0e4230ac4658ad5079a0ccc39c879d1aa623f435f837d19d6225468882a702320dee05187c285d71ae4879425ba56e214c7b4421384b6434c12d8c2d04261cec390870d0e121c1435e8cd505d609741bd915f0bfa0edcab583b10ade05940b084830b3e488455f44838d7a559c2cf802b18c6120c89b45fd87c253dc18c865c86f7096c2cf825b05d623f485c825d0e820dec359913307964a9a1bdc73b0f9a3292175c25b0e76084c1758d530e821c84386890311fa228485c957f079644cc359859f0ade3292175c25b0e821cec1bd86b305d623f485c83d722650bae12d8c2d0e760dec2cd82130d7a1c84384915f24422f8c9d1856b2631096e109825b05d6152600980a324ad0bae175873b0a9216445fa4549868e1cec12d8213103a0f9c99d437b97ea0d1c5c642eb84b61c148b1425b8e76096c3908c2d05d6004c5e3920b11da1f443c8868127310bae39d938c84b71cec17583cb185a1c8412d885310a21f448af922119022b5c1bd81532ac615cc61788951a290dee39087d12442457c42288e3185e2a8c1bd8d14864b56fc191d11522bd096e39d821305d61ce49708333079628dc51d85fd185a1c3410d901307c24fec617825b038206fc33e960306464fe41c183f10a920c941e08e7f15ae0a7c20981971e05)))) (q (q (ReplayFast.packedGroup 6 0x4648f882eb02aa18a407986051a82164466540f384e2074c3a386fd0df6180c314811901e61c8447e916d04ce10e421d83190d5a195c08c868702aa1c846628b970bfa19745ff83cb108510e62b586ad02aa10e45cb4267920a22c408c868704ce18a413880f31d4e15e4009426784e2074c37d80f3120622844428905116247040aa811905fe1c8423f89e70d0e1b2436380d52ae608a42f28419006609ac3ee887d099e1514133447f8a9618943b942678d0e1b2436380d52ae608a42f284190066539c3ed87f7101e451c0f6850f0022042a0e9c62902321a1c0798721120a47042f28415083255cc01982711206228445888fd04d61dd40aa85cd05fe1dac3b690b70a96141469b8ca303a61f8c3c793650d8e035423f88a90ed63d4c2b5826688ff55cc0e98d370066001c3ed880f228e07b2133c76b0a961dd4133859d142d099e36380d50066353c3ed87c5101e11fc0f6826722a922a626789e722451e3e48188a101e609c439095450f1d1f8e138890311421c84079876b1ea618a417586048f1f0bac48291c102321a1c07987210bca180c138890311421dac2828f530c5223f48b681550c0a1ab45cb856b08731ab432a8155195e10e42fe856102b62ffa302c1550fc5180e17581550c061aa43588cca8c071c843ba811904e2240c45080f3120a470434387430bca1dac2828ca30a961c1c00992350c52106447d88b10f1e0bac0aa8605066a180c36387e38ad6120a301c2710e8603cc482878f0c0610b4302890311421c843b5853d0232470491a8d372ae605543858705252e03549b2853119f118a608c868701e61c8448291c10bca1064ab98903114222c43c7826b0eea0bac0aa8271191a02f464387430d52451491a876b167e1b2436383350442152c06a929685d703cc08c862904d6046431482eb22f91c1e3a18d1a85d722a4138815505d602f46438743023218a407987210e0e317c8f8890311421dac29e8a3b085a180c3588c4e8e0f238462746298e7205541388721023203cc1758c9309ea004c306d5e70e720554aef44f592ae47044798545216e1bec8ac42eb8ae603cc0aa81190e721c8427a8d290d0e18a40aa873909ea34a417580f304e20464390860d08221c1c18f80128e0f19e434b84d9052513d627a82708d3b1a1c314d31b23e118362bc843b9ea6004c3438791120a240c8e08885114255cc85b877303c61bec1b88d2b0a1d0bae38482eb0e72055421d95e089eb15e496b443b8af2046407991f112062284384815504e2004c85b8743087643cc35a8591198910ee138801302aa0c7a149c191096509ae6a9895683cf57d448140f384e20464310815501e60a4c21d8c8d03ce332a079c1550e420bfc08c8271052613d421d869d017a1a1c3ba86290c4e1734278841b22be0c944828903238244fc44292ad244a542c9718bd50a1a2db407980cf010e04dc306810b0fee1fac4f380a7097209ac593469d8c52186431382ff190e2914520860d883613c4343915f064a241448191c1227e2214912950b25c62f5428680f3019e04dc90a44f5823209c430c815509ea3314149811904e218640aa843b09ea079c64344f589ea15bc149843b017a05540f38cae89eb1cec38286b50c2a18349fd843b017a0464149868704e21c8420d80130f22240c44288a129fe280c3f1817d03123f5c0cd900a887713d435c82710c2a10ec27a8293023247c448387d30d3a1c1a3f1c7390f791c1e34b93e30dce004c7a984c10b651a760aa873925c113d608c82710c42055427a4513a47a482a21dc43b04e2070c009443b823209c43108155087613d62b984839a461674665443b887618540aa86b501464f8a21dc573023209c430c8155087334742ce8cc485271ce424187bd04e2055439c848300260a4c694858319a10a4e0aa873919a209c40aa87390906004c39d8705023210ec9fd86211aca185430c8d5f238a1ad427a843905261b9c34b90a319250a4e13881550e723d4c08c873b0e120a4c37486990d2e525457291031926505c2ad841b1dfa417c13690348527039c271829321e513d60aa87390b1233fa241c73902aa578a239c59d1a5110ee30c86211aca357c35a929483cf0464343827123e2241489f926b002615bc13881190d0e47c4482913f24e611cc20d849b019e4704956803312ae18a43138903114222140aa82ff0e4210ec29e850d0a261bec27884f503ce285c90a443b82321a1c13891f1120a44fc93984c124d6004c0aa873925c2172408c81550e724b8420d873b0e161c140c482b90a624fec849431f8b0e164465740bd8a92055405e8c5f04e2120c5f68347170a046439c8c930d0e4d6c30a88fb247a527205ec1550a9209c42418bed068e2e1408c873919261a1c4e289c925c2527448289032382228421d81190d0e09c4390870d0e0a4d6c30a85e52ae6078cae980bd2c060dc418c831f1d9a1dca05ed35b0c72404c231821b0d6a046c08e808119620b5405e825f056910ee08c81550e721524649868704e2120c5f6949d120a470434e8c6d068e2e144e289c90e761c343858c8d0c4255cc0f186bd2b0a404c9ad821b2ba6580c21d8463023a00ac323825f091601dc122856923460ad234ec69d0a930554138854904e2120c2c895fb17b60d1c5ba4483a55256cc0aa84832b661a760aa96468907) (q (ReplayFast.packedGroup 6 0x1aec3ab8cd49437019c03585569407484c80e49d18d021c8c740949c81e703cc85247a98e9a0f548e9479f8e8647ba131c7a90f3e15bc13149c98096013c29d426384c6164c2d38cb291f71c4c807426382d229345278263245e23ec9728b9091f7157c314479f8f3e1ea62b78c230b222fe23cfc3e50f3e1ea40b488fa938b16ac80247a98f5216442d1856f19c51ea63d4858d19351ea62b78a1b143a1ea23cfc79f1812168c5fc479f8eb22fe43cf8591184525c607a929892cb013ca7149618b0e164c69347a982d2561a314c6290f52358a40dc731103523ee566866f24ed18a647d86292736347c2d485750f8523ee31486bf2306163467a48f382864b52477c1c30de918a623e856f1a3e167c31447b38af611f2314c62919ea11f42b785991a3d18a63148c352c4e358a314cd6308fa1ecc5e783e70c511ece1e7847d1ac61ecc6b080a308fa15bc68f815b251a211c17283330732495c15388ef1ab11ece199847d0ade347c1cc87b3054e166467a48ef92c233d23d4c5a7198d18a63ad879d0c511e7e3ce87a88c531ea46b1456188be110223ec5611a0e15cc23e44f78e5a556223ec4f70c52350c23e8c2518e61a343cf8b4126ba2ee448487d50e5e0b841ec924b03361bd23cfc6291a8631cc346847d184a1e7c0a984f717720b941ec88e18e5a492a27bd5fb09ed1f8e05e87810ce6122c4b2479f943e28842b08d0709ee13fc67285a319691e3e3c0963f0ad113fe05e878109f21d64b218acc84330864a9c427189fe140433482708e0f175c2ea86428de7457c8dd92ac89e709341e884f30de61bdc86546f3a2661bcc27947058d2a25f232ec2470725125e120820088fb1c143c792dd0f1e19743838bb90e0a125c23e8acf076e2d041c782df06e60efc6a1825d07ca1afc7f990cd1206242441c87d507e60af47e2819523c60d0a3c7c79f0f1e0edc5a0478f8e0e2ee4382847d159e0bfc1b9838f0fc61ef43c788a983363f223f1c3bf0f3f19743838bb90e0a49841778b41071e0dcc7e1819b1fe119763838bb90e0a11f456781bd0f3e35149548b410cba1e3e3c78d428f3f1c1c5dc84970f3e350c1df962316820e3c1b990708f3f06f43838bb908fa2b3c3c7962316811e3e37a8739914e4332383d2e50e0b15840b48d068df702f4197832b047e4a0a363cfa9033a3cf224bc49707ae57ec6a2449787a62ee223ec4971a5e1b1c6a183bd08fa2d0412b857d0df6552ca9f8bb9071e0dcc1e983e51a7a31cc65a84e120e91bee6a286c71a8619762ba865c8d8f383c1dd8bb90f0a11f45a0838f06e60f4c83886c6892f0eec24b46f587a6435224bc49709ef13dc6a246c78f7a41ca24bc2572a962ee423e8b4106e61ccc1e984970c52350c3e1869923e2240c484882f0faa4e0c99946298aea341c2b0c59d196913de2d38cb488fb13dc63992811a5e15f41f18d071a86558c0a991f111fa18a48b6856108fa32d227bc2ef09ee0b24683462991fa42e43148d3d24ba0f2c1da82ef0df644d46458d4489ef18a469e925d0796558c0a980bd08ee1b1c33286a30d3e350c697872b23e223f48b6856109da13dc9318ce50ec21d645dc8b431a891b1e1da86291a7a1a0cab1815305de23bc0f181fd276634ba047c08f005518a637a8d450d8e18a41f18d0718e6558c0a98c2d23061ec41928d428deb0f8c32e46c785de1adc6a282c90cbb167c68346298d32288450f95bc8c071e04b1545498d821f02287c7010df61bd41e886491a6254ec88e44d19ea6351429f8cfc88ff02f401d803906590e168d991ae870702f4038803b007201bcac54271891612140fc41198b5e427a079c799212102f605e859907060e142b98271017a15043a281190e721c84079847f20663124383925288ff330c6268619278a2c62079c271017a15043a280f302321ce43828549165a40cc6648bf508750e1613880bd070a10ee2c68012870b0e0c39c8cad04e202f42a08119070640cc3cf43838b4602f2133c5cd154505567998fa5033a3fea05ec0f3017a1c148c280bd0c06143c07982710e0a05545d087a1068e30220aac0f30e0a1e8415340bd82aa028c08c82670d0e180c28782710e42004c7a991f1120a240c4838909238222143e987d508fe4d5405e843b068e25c40e183cf0b660fd41fb859107060e1406a84d0887702f408c826704e247c448188a11ea6143c07982710e421c14952916316c902f608c826704e2004c8f88903114203cc39c87050c521afc8b1862b07961f0c90582710026143c05e859116c502f608c8271002647c447e84e712062214482913f0e0e3d4c34387210e12197405e841b24d610ec2868701167a0f0453940bd817a2dfa32ed2cf21e6054c95f462984ce143c13880130b0e09c4009811923e2240c450920b0c4b16445c442678a1e055413887390146004c13386250b222e52312c27100261ce41a3860d8b222ff2302cba5068e3032301c6c101e6055451b45fd808a45022b5c7b5238d143eafd80f289a31344311923f0e022cf223fc4190c4e179221dd1f112062284442841b140653fa21cc3cf0e8e0b941bc961f21410c66352912a85d747648e18f6884cf588c07941d38d3254f2079c1d302aa03cc39c860c83a70554079873903a634a496b827083a715cc08c873905d605540798d6504e2324c9d08cd081e7) (ReplayFast.packedGroup 6 0x175433285d70bb601e403b82010c8625dc69786eb01c2137c26d80e5084a2b5c69981c31d7d10962ea85d900f210942ed803f00ee08042eb8d531a822d641f89419261634c41e28e329a63178c6ad4d2f85aa2b7a4bbc0790bae175403b864302ea00fc56f866d0cca3b2c6978ad712ee038c0738e250dce1edc6988d3292ef19b433289769d9701e42eb85d500ee190c0ba803f15be19b43328ae31d9625de37589771cc53b2e03c85d70baa01dc321817515be19b433280e301ce389437387b71a6211f2697c0790bae175403b864302ea2b7c33686651a5e038c0738e250dce1edc0098d3180f2175c2ea80770c8652aca274d2f8e4a01e42eb85d500ee190c0ba803f15be19b433286eb1cc6137c26d8977154e13d456949778baa176c03b80e1040234ba147c189284105d6970817512ee3b3a0bac28f02ea2b7c2ea85d7048e190c765846f1a6251e40c68dd09a63091c5ba866d0cca34c2765c5d50bae091c7eb4adb8baa175c5718ad71d962b6a698d2e10dd90a3e2ed85d502ea4b646988389051e080418a81d315bd0a3e0ba92d91a620e244bb85d50bae0a3c77e93171d32190c5ba84692009403e6c18e8b09223a42802c6730cca12cc2ea85d71c66360c7458e9109222a9c1368e5b1fe751e474e4efd82ea25dc77e92e10bae1c247f992851d9d3fce2ea85d708ce52947674efda5b205d4698838912ee17542eb8efd1f8a1ef47678fd788d2190a7e2c5d50bb215e42144efda5c23742765cecb23e13b3638787190e361c54384920f05360a7c1b7428fa5b234c433a866507820a3a6e8d4271ba134c60ba897715be19d43329413287634c41e48e989d9748f491a4ebf9aea38341368e089ac7080418a828c82eb358c0ba92e128213aae3a195069d03063c6394e659bde37cc1368d7282eb25dc56f81751cc9322e057828e82eb2b7c1688c8b28be1c6c38492d9079211fc1968175021a062c659809e9ac7322c56f8d6305a23a04753816f25c93a9e38d8709079206041964e8195be358c4bb8e659d321b8474e4d6395be19b433292e10dda358c2de870f0cda19d438d836b0282072c06c82b49ac719b42ea86650bae1bb4374846d0476190a645c97715be322ca3394290cda19946b14c8b95be17542ed8c8b047a0b441004c8b8e361c24732832b12ee19d42ea86650bb63a6464584969ccb25dc56f866d0baa19942ed8c490782125c6b1c6e90f7a506c712866d0cca1ba42e386ea97f300ec33a8665051a07ec070808096b338b42f18e5c9487175c2ec8529088125de30a8adf12ee353a51cd503076525de51c89770baa355430a8a4325c250ba521c5d512ee2b7c30a8a391a8605145218b5905aa44625acc66d0cca11ac5ac4a4385a62b7a4bbcadf1ab20b4c2eb89771aba2b7c30a8a3914863564a2f8d4317f219b433292e10dce32d4a1680e7027e53925fccc4925c23a724bbca391ab2350c2eb8a4328be185456f866d0e3619943848d6312ee519c624823d065604fc8d58b59a5c21b9a4bbcb591c6628e46ac8adf0e361c244bb8a390bae290ca2f950325c92d6651c861928be1c6c38481e317f22d642eb8a430cda19cc38d85d50cca2d4c0f5950515c52fe60f18a391ab218646a1945f15be1c6c3848bf912ef0b444bb83c897f3078c2eb8a430cea1c6c2ea86650e120ca47348b5303d6518c57180f517f20a3a6b1c61908fa28e46ac8d430f7a358c0e181411c4d358e33391e89ab3356456f4a439486186452c4d61aaaa32426adc26d1b0d356630a8d4f8cca19b46a74d5395c6186456d4a398c2a199456f866d1472353e97086e894734b8451c8adf0c2a199433686e71d3a312471f85e31d6e28f6232942294732b7c30a86650cda4b8437385d50bae352c51c8ebf0c0239541a7835505363aac6f381b51b6528e62ea8a3d1472039c121870f0e361c542eb870908be4464535943324213516a8183b09a871c3c38d836905324d026a0d4371c1134f6a308e149a6f19d43328d3185a20a2a697ce3d04da363a695c3051c75331e35486ad19892b7e6958adf0146331a695c7c11a35347e6de850b1cb9346e2ea85d70c7a338e6718ade9a2738fc732826d1b21341e71f8e7d060a374267ac5d50bae01e403b864099df1aa49ee4cc795ea175c6634ce582e20ec2671c5d71d9e331e66186210c2e3572661c5d50bae56746aa4cbd8d8a399265ac71b0e120cb42ea85d71d9e38fc73e8dd1060a2d4a659c70f0e360a7c14d8366996303d404f4c8b851a05fc639d47f1c2931262ea85db04f22ee611e8200969338945a48e0c96b30edc1944adf8baa175c56f863d17712b7e5ac8ba105fe17546a885db007e2b7c10281eb186b1e647194c25849a0b841f883ed248247da5accb59184a30d45dc83c517412ee62ea8d510bae2ee46ad4c358baa175c31e4c2d85c21ccc12681eb23ee47b41834c258baa35442eb8d5b0c52186431e8e9897f302bc8a14bcf81f251ea5dcc629174b18647674ba181461efa5bfd4ab08d613a25bac46d0e0d2d4e5ae8b4d0c322d4a59fc6b923f52cb623591ab0ab52c9e9938902959f3f94775826d1fdd2a8e009847c95071a3ca4e4a4f98de4472526c87721a1291634687230c3a4f4c8824a419e8a12f48534a3b8e46344a51bc6150f2d28863e8915e943b1d6427c89c88aa701ac03385528d77))) (q (ReplayFast.packedGroup 6 0x79c2eb8bcd0baa2f1c2f28ba517ad17964b18d1b0dc618540ba85d503ce2f1c395868718923a1415e8991132a190c73e8e3f1caa47c4762822b039e241448491c10faa17941fb84510272034c915496382ea175c0f38bcd0baa2f1c47886151d962f6434391f1120a22c44b182bd0dc23f5c5e949638cea19940ba85d503ce2f1c7658bd911e218544b191f1120a4704ab981e3217605d42ea81e7178e3b2c5ec88f10c2a258c8f88905238255cc0f186430e361c245428d4f25422bdc19681811d013b2e478803f03ce05d454289630c2a175c5e685d5178e2f5c3a193911bcd353e3708cf492c723c40ba81e70baa2f1c321871b0bb61c246a78bd9007e2a1424b832912c5353e30a81750bae2f342ea8bc70e564b1c0f18d4f057a1b845e986a926c923c60ba85d703ce2f342ea8bc711e22b6e30c8bd691e305d40f385d5178e23c45ec803f150a3a6456d8e3d03d6379e1e28af695b700fc2ea85db189208141dc8ada91e305d40f385d5178e3a648f88905238255cc0f1818f02ea17545e386430e361c24a0e88f115ed353e0ba85d5178e190c33a871b0cca1c241448329150a258e8e78af683cf353c0ba81e71d0a258c62486430e361c2473e8e552b360cec19689711bcd3a162eb85db046e0872735c14f0ccd393e77e8e109a9f028c72787bc83cf05d46a78ecd07d2258c0f383b71ab3157c5ae4d4f9c9e3562671cdd30352366256dc6750cda175c00291a683cf393c4b186430baa176c17f8e8503ce355c61f83bb040a3b2c57241e783ce393c56d8d4f0f752b6e33686650dd2338a0f3ce6b12c60eec17f94290c2a1cbc32185d506e638bc56d81eb2442079c6aa50058072176c2ec809501ee00aa766c66d0cea0acc4f68ea89d0b0e64735c3730c8605d41f48e6a9c9f258c1e286431c9e39ac4b18175248533d667a959e9c9f05d4acd49ed8bae176c11d821c92c73a143218e691c9e40144b1911313d9258e0ba86431d9a39a4727896313d93b3638d8e690bae1c24766500582ea0fa2658c71b0baa176c384847f06520cac97e8cb09c9f012c0268e4e9faf1aa43644efda83e382a766c329065600144b88e4e9d970dcc0f58e2e9c9f376c19d8e469ab7356c75c4d419a82387a321c64302ea4ddca114dbb9b76116c22c8ec09b774c547634d5b9d8618047274d419c1618047124977891e10a2321c64302ea35044bb4d5188aa116c7594b4d9c6e5224725497792ee2d349704d41862e0e3a69ec5d70bb64442699c5d70bb210fa5a6c7990c8525de69e8dd08c872d3432181750cda199469989771a81351671d850b1b752e866c38b599b1a142c6b749779a8a05d438d85d50bb61c241c787bd007e4cdc5d08d450f7a05d41c7814906360634ad78b5912ed35165a68d450f6e4b826a2cd33169a190c0ba866d0cca350637495af02923742699cb4d0c8605d4336866502a2350469981510cda19942e095af0dd535060a88175072a01fc2ad4d3d82a22d3432181750cda1994699d5af0dd12e865a6864302ea19b43328ecf174205441ca95af00fe1bac698c5c10ab52e863218e990c863ad4763818f17412fe6332867528da19b404082d92a322fe41444ba18a16373a5a6c5db0baa2d3411f8201007e504c18a8ba11d392d365a692c10f762d3268fc2430a05330e7678eb70bc638fa65acd411c492d3632185d51d9e3adc71f85e31986354256fcd1f1cc127b633a871b1a89190e2eb8175048e1754981864289eb2e14648834717d9109695089ed2a9905d60ba8adf0cca1c2469984250f36062465a442595be05d46998d31084a356c27a846f2a6e01ec38344f5884a34cc6ad85d515be1b7c0ba8d31154600fc2ed84970f3215f427a81831a7913d638d85d50e120cbc983943b0f162d345ae84f51629356e0ba87991d3134ce2128175007e2b7c2ea8bb91a661edc3708aa31ab62b8c56b872509ea15f45534d5b9c7a17547658d5b1aaa07ac5ae4d5b954617546ad8b4d0a8a0dfc763915b1cf1356e0f58d5a9d970f1474c4d5b8e4a13d42be8b149a6710940ba857d1a65352e2378b529a6705d469985751a95354e39884f49a9717642ea8429154619940ba87090f3600fc4be83bf260e3adc2eb8d4b083632445538c87162a1d0c9c84d4b8b9617542eb8d4b1aaa34546178b4d0e861de427882e1263e42da699c57b02e934c63db866d0cca32d42de86ec996b19b433286e90dda504461ac24716e92d4e1228706884b05d42128adf186a32d43db86e516a534be0e18aa296a7061c01f8bb90e3617542eb870903220634551832f16a61e2c8ad8d3c996b199438481910f3530d60ba803f084a2ee456f86650e1230d4372879b12fa05f40c78cb5231e050c033806f1d9932d630a8cb4986b05d42ea85d9186a15f42144c358ce6175433285d7096630d46b08c80986b05d456f86150cca19b43738799201d2ee62ea85db177110960ba8adf0c2a199433686e9084a1e645acc5d70baa17642be8d610852106c745442582ea2b7c30a86650cda1ba43db871b0baa1c246aa8d33084a2d643cc8187031a31cc197915b0a8a3a52212c5d502ea2b7c30a86650cda1ba43db8425007e176c100820500f608fc0e583c518e52d6633686650c2a2b7c0ba86e912ef30d401f85d515ae25dc3cc8d8292ef09b43cc8e5a884b05d401f8adf0cda) (q (ReplayFast.packedGroup 6 0x41401885d50bae176c2ec83051c6e3a2c3fd8203285208141418e5d00fe3ad41328d87019a51a43f49363087d178630d81131cde0fb41f88ea11cba0a640018e4a8b8317542eb821f046608bc75a8e5d0dc611b432045398d124eba089c113067b05f4745433785160f220bcc5c71d6d044e29c8dff02f2361c08985c10fce51ac13285e11cba090c07382db0dca3ada0bcc1851c3a37fc9a18a42822700c40898e4b008a172c19b8e5d0446265470e81331d621ffc19e862304ca17847458d870ce61994149817901ae37fc521c1971b51265619b8e5d0b82172c3f38bbd0bc251a40b88dfe8bc317542ed826504da4cd471b4337866e14e62f08e1c866f0cdc6d481a31d4214e40cb8ddd2b9e37fa41ec0ef15b50cde0898e4b0b9620f419e85e11c3a04cc71b8221053e3a8419b8333067e37744c8c1432b5d20f602482430b821f9c2ea85db0076504c10092fd05fe09946c3935328d204ac6ff8bcf1bb917860c48e8a8b973ac406780d31799044e19e8eb1022603540648e5d053636a219ec4471079044e19e8d3d06aa3774076812b02260ccc01885cb24390cf669e834f1d420d546ee85e11cba0a6c19e45e18baa08a471b8331062a3a2a2e0c66d0cea178469e8355069e17046ee8ea1056e067c0d58e1d29ea37fa21fc43f1d5d2206223870f0e361c542eb87091d661134a188994907b17542eb883c8bc317846ee81ad034237fc30dce1d02de3a2a2f0c5e10c3639722f0c1430bc2392c02280310cda19d42eb85d9057a088c15a811f003e22044c8807901b2037421f8e1d1d623abc099943e9323050c2f086750cda0af415a94d9023d220606080be907b5294a2d47ff8baa175c36086c50c7a3ad230dc1432b5e17867258045102600c4387866d0baa19942ed83330bc2012c1a881430f5e3adc3ff8eb50c36089c10886011d5e082c0e78e370076504c11f8201062a00fc3dd87bd17f246ac2308eb10dd63acc97e81371b0e033c3ec47ff8cda3adc33a85d50bae51e415945e186661ffc6ee812b01da045c2e5c5150bae176428e85211d6630847574539836e14e22e0c2430bae176c10e829906aa0a6c7508ddd067b06d46d44335808a089c3ec4113808a010c72583551bb9000e75b8003025204e409e8e1d1d66171433340038226000c19a8225008a17542ed833717724bf41328d87005e1f643e787e71022082c00680a6866f011471b945d039e48aa001c00306660cec4b88ddc866b17542eb84471d6e2d4c2238eb528b6354407386e50b8213a2001c0031c3a0dc43fd83370676377419e83351b8e38dc18281cf0e361c24196813528a6089410480451ad6172c08983791d6e20f43ec87dd0f9e4504404887d102209945a6820d1a9e1a2c75a86010c2e1784757888108be11847588eb30b624cbc5a094f109aa13bc0518c15100922062eb85d90882290c28a8eb30b5a53c241ec5d50bae111c30d8b531d69186e2238d51089e0dde5218eae80070dc43fd8337067637746e38e37060a073c09a9453044a082402280e31a36005c00d80eb0282072c1bb810b0fe21fdc408880d041a2d3408980030fbe438430d8eb48ff71c6c3848c490656519a19bcdc7026a514c1128209008a38dc0e783050416204c4088809107a2d341c38113066e1f3c3138eb484ff03b490a400381c6044c13f800286ef0cdc75a87691d66171475b43378baa175ca3c8eb680073ac41128045070e20f441f88110416000c0e787df1c6e516c225803b047a43bc757427f81c60894022833b06ee346c6ee8017003603ac07a8dc728a6042c3fb87df088e4394a2d4113844a016c02b8ba51c6e073c6458e5d19ea044c70e88111322082c6ee8333066e0de468d81411d4203d407c86671b8e37fc2d481250a2a525c3fd88810a9a3acc14f85c31b5203247584113822636a406180c91b0e3ac413f8ce29a370ccc19d92751bb9338e67a8e1d01823adc2e386e526e509fe13f8e8a822733d470e8807022620f45d28e3700ae089414f8ea1066e0e1c74583050302371a089cba51c6e0dfc08992ff1bba0b0472e8ce31c3a33d61f680c50a723a82671c0c106e217540a08ce31b520324758952f1d6a1da40e585c31d65338e0a085d50cce4d0c6c380cf1d6254bc2e185c7285d2e965d28e5d191703440668bcd977a38720c2c1851d152e966248e8a82270dc4104811326820de41bf8e37169a4bfc1608e5d038238745d28eb1019e2ef60c38d86974b17542eb952f1d6a18643108eb70dca2f225a9c2450dc2190256dc1330215265e1f88e5c932b48447574991844a0cec1054963818a03446cf48f18cea19946454643a90639a22f2c23b16e90a3e30c86170c51079e6718195032e36520bac1e707a605d42f292e082eb05d42f281e7079619b433a828f1d0a0aec4cb85d5178e190c38d87091a360b445428bb91cfa38fc74e83ed03d6389c57b8ea7065a40141d945e5851e190c01f85e51a9e39f433287090f36079c1f681891c4d17962f2828f007e2ee40ba8a850baa2f1c71e81eb1bce3a622f2c1750bae2f342ea8adb178d0a3e0ba85d7179a17545e381e70c860a3c56d8e7907d6398a147c1e7079605d4336867513da0aca0f3c64312c6079ca0881891d39079e4b18e9d12c6079c0ba85e517b200fc4788cf50dc615ec5de8b5308de0a3a2f2c96302ea) (ReplayFast.packedGroup 6 0x32c6bd4b47a5520fa25a0c047008a39323f7c7ef00052c7697887ba963704ec4cac1391ced0da6387871b0bae176c10e82ab06d124c62e387f18dca1f0a21fc7990f8502ee2eb8b47132a0a3c3108b4e815702ac21f80030b7e1fc2055c0bb000617542ec8d99299e28f47128b1b1c1208b40198049007a175c2ed8e2108b224c4aa78e231682383458e80d50156202ca928dd301ea450c0468ebf16a608e4a384b539c164bfc5a8c2ff075902ae0898deb0fd217542ec9455085235d4247808701552d067108b41019e35d4046919096832c6c704829b1c16073c498954f1c46044c7128e2108b208b40198049007a176c2ec8b411aea023401580f51ba604c4a478333067638440a495ae9683382c0228deb1c4a388422c8e09045a00cc2ea85d9010e2d043ec87e71693537c2144b41aa9e388c09e81311c22374c1d683171c2924c67128e2108b236e45a68d75019e24c45a08135026e38448328e2296832c6c704829b1c16073c0228e25045a00cc01e85d50bb21f643f38b411bd625dca604b418536382c0248bcf1ba6523c19fc33f053e3862498ce21169a35d40678db91c4a116458d8e09045a00cc024803d0cda19d43328b490dd63afc145893116822f3c6e9812b0baa17644bb88f8968324c46ba8db91bd651a43f487dd026e2d025a6c5d90baa51525a0d54f1c452c767088e250ed22c7258dce25163638441198a3d1c4211642ea85db0bb2553c711813d0ed22c7497e8bb91aea099421493fb019e123c70f804711f12c76336866516921bac3144b1b9c4a28f471085d50bb6176411f941328a2080417f83151b72553c711813728aa00c413284590cea19946ba828d019e4d4c19a829b1c1510fe05d843f1c4d2b6e1239106887f000c6d98fc5087d26562eb8b51168d10fe06c936f284502ee00185d701764434a118465087d1ff61e082008177000c2ea80bb0ffa4fec70f442d8fd6029a0dac5d527f63ae205dc003017626540c18ead147a3b0c227842d0cda02e433a8adb1d4a2c6c58e82bb1d0a0d540da8de0963b02e43368675056d2c6e7528e7316360fac72f4b1b9ce6372c761871b0baa175c38487fb1c720cb41828b1d1636186458f4adb9b961c6c2eb870915b60a646ad8b411ce61fec71c832d060a2c725a0c0e30baa17642148579001d2b6e0188ec3008202e472f8b550462553c76081370fba1fa4521c5d50bb210a424784af29d6362a4f6c141039522062ea85d71101265e226951a932b28f471048818dc6433a3ffc3551a7902ee00187fd019217542ec8429091e12bc6ba8085015202ec3f247fd800617542ec84290af21fc65f194228fdf17542ec842881771fbc05d469d8d0e1cac3c346419d9e32f476245e18baa4fea2e5d1ad23611706395869c8ac3158428c851d1bbd158675d85211bc511060a092d4800f012c07c8006887f12ec25e8eb886ef31ac0ad8bea830b061423e433d80924a6a141c46b28c906162ea85d71a6905e607a9142822f1b7c31e411380924012082c5d70bb21582001c0031b8e04140018dc702ee066c6ff410583063872047cf530a99000e00181131cde0414117822b1cba1fec71b400382f2044c73781350006377407681171b0e061408585cb011d06160898e6f0baa176c17f83051c6e3a2c1418204822f000c6ee80ed008605e475881131cde04d408280310baa176c067808f02160bfc1828e370ff650a41028e5d1d6a516c21f408f81da010c75881131cde04d401885d70bb21fc43fb87fd0fbe111ca2d844b1d5e110428a811706660cec4f68e4a8007044c73783770fee000c71b9497067a37fa003c5db0bb200dc047400382f23ac40018185022639bc09a80071b520ddc3fb81050e361c242e082ff0656042c077817d1bfd170608981050ff639740208e6f026a00c42ea85db2852081475a843f84ca5132003c1791d62000c1bb87f7030a012c0898e6f026a00c42ea85db087e39740038e3700762f3c6ff80ef02160bfc1989429040a3a2c7258eb504ca0a0c19a8d870fce186a003c3770fee10fc72e81791d62000c0c2804b022639bc09a8031060a525c0858dff000e00445e787d9006e20246c3826d03d910fe02581131cde04d408287fb1c6e0c14a4b810b1bfe03ac5e7806f1966047a001c1131cde03540648e5d1b52000c21f437782f2172c1bb443f8536392a1bbc1791d6206140898e6f026a00c433686650fbe011c02280411d5e392c6d4837708c2118c7598eb505361da472e86eb0d8a18a21bbc03102f23ac40c281131cde04d43ef80471a663aba0c2c44708ae112c1bb8eb282f3044c7378135020a00c438d87090b8217846ff80ef02f20bfc196810b0ff61fdc72e81851b52010406387df07e2387475b80e50b8e072c0a781411101061608981050e361c240bc832d0ff639741958e6f0baa176c06e83f11c3a3adc2e381cb078201ec1004179822639bc0bc8e1d132e05e470e81131cde10fc0c28da8887f0fb414f8ea0830b05e470e85e1032e37fa0bcc1131cde03940c280031c963a146a1814102f2072a0c2c6411c6e17846ff80ef022639bc09a843f02161fdc3f58e5d030a361c136861a8c8317846ff80ef022639bc09a843f02161fdc3f581050baa176c3fd82051cba099430d8d8705063a2a30dc087019a029a21fc5e11bfe044c73785c1026a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x168600085d50bae35142d093110bc23b1a2d0c0010a163d4ca218ba2815716840da80cf000e38840a784e5015517862f18bbe8b430304272906308d613940da80cd000e030470684e90dca389a272c007099e16f42dd8e26899f06d406180cf1bc236b406081ad2346380a0e7c45f286106d66b880c1035a06dc6b991a31ad905e65ac8000815703040e540078196031400394591ada02ac6b8951f032a35ca055c0cb000e02aca2c81131b1e03146b6829b1af2045c6c48601036a01245e78178836b00042ea85d7007628ac2f18d7682f3032c0038d73000e032c05580c51ada0a7c0cc8d84800f034c00381911d21001e05580c502f206d414c8da7039e001c0cc8d96839f369c0cf8d94836b03140bc81b5022e36ac00080ab022636c42ed85d525fa366c2f18d9d0c02073c12185db0baa4bf433686750e361c246d986e51172347c989803f05760f9c3dd41cf9b5e36c42ea85d71b421da46a441b5818a05e408b8dab000202ac0898db10bb6175497e8d9b0bc600dc06085d708d6073c6ca81b51b3a18045168a6b1a86368419d8bbe839f11ac00080c502f2045c6d583ff0156044c6d885db0baa4bf46cd85e3006e016c060870f0bae012c0a28a6b0102368411b8d9d0c0232ec0e28861256a123ca0b84e517ea21b40ba85a1086507160e7805b00b2205c4078829041e52241ba8630836b01347428a6b1a8505e604691910155045e2eb85d929f1044e23688808157258c9a18b4e810717542eb81168007112c3ef40018006553c0018ead000628f405581bd0baa176c0898001043e05e476380830462504c1008e61062a00fc97e81c503a616a43e1942082f3000c2ea85d928aa00040bc8227022602ac0da80ab000205e41168113043e08c42f08003147a06f42ea85db0ffe133c2d494210b6238e41008c49007e074c3e145e18cea175433285db1c5a358ca0944cf9a7a0d3c0558003038a38d40cf8dd4838b17542ed82011892074c7e28184836b06d47208dd7033a067c6ce829f1c9106d63ff8e410ffe47346248e4682f30004089817928260c5474c41798156473469e834f06aa3aa40cf8de481073b1c1168e3a8003044c0018a3d1b7602ac01e85d50bb200047608ec701a606d4041945528a2508c2148d8d02ee01e403f848f1c0a0654a608de30fda05e4437818f11e2135436086c505b63982041c00116923aec0558003147a3b040698ec70baa1764a398dcd00624d8c3f48429091e12bc0418d8c836b000c2ea93fb02260dc40da8997000236340558003147a3b040698dbb0fe61fbc24784cf1c0a0714a6044cf800628f4055817d28c100060008003147a51240554369a9de1f62000c0030baa17644bb8003147a02ac2ea85d90bc2000c51e8dbb02260da45a480010fe602ac09d8371163606d44cb84cf0fb2018c3f3886f2982290c6e481771c01290e51e8b4d28a2508c521817700f201fc26a84b71bde365c36086c51be60b6c14d82650c3e37c25a6cdcb1b6e135425b86c51b2646f46de44cf8fe602ac09d8371132e018c43784ce9637000c51e8dbb02262d243f980ab027617542ec80310fb2018c3f3886f01065154267c003147a362ca568d888107000ca6080a929d6020ca118079017e365c0be8da480031fcc055813b06e2000c51e803d0baa1764a11842900d612bca2c89970fb2018c3f3886f099e3ae46c594c11c0602a4a7580011b5a147c5e78de0932f00c4019802f16aa35ba3f9cb410ffe50d22f0d45528b10da600185d527f602ac0018a3d1d86034c09d8dbb0baa176475e8047036a363c01787d90fce508c2148079091e02a4a758083017e36c20dacb4d0005044e00185d50bb206d4089836928aa363a1b4c003036a044c0558a3d0baa176421484af1b1a362c6bf87690b6215e423e41b58e1e19d438d85d50cca175c2ed821f06d208c4119822d044e395c7178e430406080462487fb009a0a6c0da948086d3087c2ea85d70bb639e411782250456398c7298e3d009a087414d820318921fec6a181b582ee32c2089c1b501562c6c0018a3d1b76044c7638ec31cf202ac065802f000617542ec942308524fec03c807f091e3af4023899711f221f4a0d826509aa1b0416d4113800628f40898e73036a02ac065802f163636ec2f08e71008e4d8c43e85d50bb2508c214807900fe123c47c84d504ca0b0c36082db1cad044e0da80ab019600bc58d80030baa17641b487f31b9a10a49fd848f1d764d8c3f481129487372c0bb8e028fe71da423e8fc500050da60da80ab1636000c51e8dbb0bc20da43b48fc508f90da61b48eba836b02ac58d8003147a36ec2ea944f16a6511c0da8e7706d24fec75d4369846602ac065802f0006011c9b187e9005e1f643f985d50bb61764a11842900fe123c05488f90016099408582011a5506d60558003147a513c065802f0e1e2c6c01e87190bae16c47398769046606d45a48eb926c61fa429f8a43284636b4035807f179e0da429b8d5b19e12d262f08002836b02ac0018a3d019651bc0da8087005e17542ec93630fd22d225a9c0ab019600bc58d8003147a17542ec842927f6123c0bb946f010e02a43f48b5326c63aec2d88eb896a72d4c1198d2c974b091c8c64113815253ac0438daf022638125aacd7728a235fa5a9c233045a39cca288e3882f3012c0bc4b4f81a2) (ReplayFast.packedGroup 6 0xdc01d894f122e251c12991d70d4a0a2c1de8955057a0e4c4a2433d8706147c0e880f3002a0cfc1dc83c3123a2484495827d067a24641b888b8870707440798015006e00ec01e8a53138224dc12991d727ea1a941458a47057a0e0c4ae9271076a28d44d5839387a24e121c1c01503a224dc8eb803704a603cc4e086a500760a2c52386ab057a01bc036807100e62c4c0da898c83a30744529806f00da01c40398383036a264a1c1c1d1070625741db833e870700540e880f31382294c3ce806f007200f403882ff06fe0e5c1c98f7120f6142473d8382872715e43de4383802a1c9c3bb850b212e4b644c641d181e607441c9807100de0e0c17f839703d600ec2bb837f204515de01d837f0f3240b21c1c383072715f44df438387060cfc2be894687070054037806d00e201cc2be89470772266413e81b512d10cf600a87250e8224541c182dd07a2477c450876f0aee3d4a0e8c51f01e615f44dd40f38726147c00a806f00da01c403980f30aea167c50340f3922a005401b803b01e626240e8893504a6475c314833d0d460a2c1e186ab057a2c4c4ac41d181e6245420d807100de0e5401d803d03a221844ac81eb2049074601c803b110103ce20d807100de24541ca801500da03cc0e8885104ca0b6c1bc8037007600f48128ef304da413a0e8c73103a22612428c3472bfa26941de892e81e7106c038806f122a0e5401e807323ae2144079891890a301c40378915072a00e401d885111030f141934851883601c40378395007a01cc428894101e70de483d87b70ab63d4c0794851807600f40f5884b20491bc62678934872701c4037806d00e606d45298727002a1d043bb806f007200dc01e8071131a264c4e7895d072622044ed88511de63b6c6be85090a161bc24edc0150f3a01bc039855b1ea61ef4840485194a6264c4e7888100e201bc1c9895d131a276c00a877713ca2144248803913ee3db42dd8f7093ef1c9c284850b2c41214652987270eee00e401e8f6b20f239b42839069073a0eec428893704da26a24f2c03d0b6e16d483d849120fd276e529806f007200ec01e807100e624544c989cf072622044ed8f65204a142c248902926b2409a4edc06f006e00ec038839311023bb24eac37505be0c1a4e7c2ef070526c60f592c69247276c8eb892293530f541bc83f28bf71a4c2fd499f8b9a46a24ced1d7145d265e340879092df06b4783433f867e55aa4b1c1c31ff52186425895906e62622425c37906fe250224ec72d09391e4e3968752802b01bc036807100e61e4c00a81b510c110ee09c8f6e802b1e4c4b18015109610ea2b6c57309c510ee3c98963132e005200bc7592651005635f8017002a235c21d89a9131205ac1ec918313ee1634551856d133d10ee46b86bf230626c400b801502d615bc21d49638f26258c46b89cf12de26a44c4847d232627dc1ec899d133f0df4529499d8ada1664506496f939e235c03780730026464c2ab899d068e25ba4cec99d0ade16644cf496f92ce25bc2a08fdb0ade056c4ba49cf80de01cc2d4855b0b5201bc0368039007a072c0e18c30936325bc1a3899c93473ef42858f5092c7258c4cbc0a3143e16444ef49638f26212e42591d70f621ed400995fb1326258c2c8896a92c70d1c48e920b247a2332425c793109626941a395fb1309212e425879312c5264e4c683471355258e03780730b52156cafd89630c42264c4cb83471346147c4d5499792fe147c4c649938b5225de3c287c292c715142d487c30b5201bc036807100e6147c32381cb0386406248ac07100de01b403981b491730bb423f43bd877a0cf2426c8eb0a12200a3c9c8b9109a1afc1f2825d02fa1e4a478c903119922e68b9884c910326344ae837514a5213696c899314b221342af4861932629641a389b0909b29644c98383068e0bbc4d84773a47a1dca2f0c73122b1079e57792a0836b079c0da80810ade1782400c761017a0bb430147ef883643222f0d5fb0bc2169c2c989d48bc327942c88a248b431a043c3451f8e6e49b2272c84d2a99133e1e3833c867f02f41768914867b094c351946c83cf06d404095fb03ce167c2d389ce83cf28542ce89e4836b57ec0f389e92bf6079c0da433b809a012433c866f0575079e0f385a50b4e272a0f3c04f00961d8429d84f9039f167c2d389d2836b013c025859d0b4628644fe8761222d051e3fc9496820b1a249f740ab800210446e8405780ae063402b817b00ae001c38c871b020602ac082818700ad04160f38dea80b7388c02d8db8815700dc2ed85d90679016e285800080af001c0008411036a033405580571c1a060c56f405789ca06d406180070182051c02b83331d0a003c6e98d99067e382a02bc14709ca06d406180070182015c14d800f1b31015e0a384cf022602ac0e7810509ca001c02b805b00b20304000833b001e388c7058d411c3e0ffc28f8433100221b4008948c8677051c27280070182003c6e94147899e044c05581cf020a13940038d431d0a051c19d85e11c210cee6a18e850226073c082833b030616822f0c5d71c4638946a0876917950cee0c187fa828f350c7428e4f028e199a0e7c70f0e32073c29b41479a863a14089807d028e50c43fd81050b420cec0008de30a1636d219dc33b000217546a2850b1ea6373ca2185e319d50cee73b833b1ca1)) (q (ReplayFast.packedGroup 6 0x277e03e927c93b7440c4e08004939f0904123832c933f0b844cf49c18c6a1e5a4dfc7310e6a2d2a4dec31503fd26ee121823f050d26ae01780cd0fbd26a606794c0934b0bb4194499d806204cc06887ce933308f4194499388be543a34fc47727be4412329c5450ca5024604880b6876b11b427541fd876a558c12b82ef25561a7c0fe95d6931b181c00249898e6607ac6128c2d23c20fbc4ff882a8843039ca04842109d116861eb85a091bb00bc01a84770d0623744c043a78ea20e9a4c2c5ef1fc926062788b6c92ff0c2c8f6827292eb1cb42788b6d110e44fc01780350d1a4b8a4b5c0cd044646d430d4015802a2cb227fc01509fd1f8e00a87e292cb00544b24969802a293243bc01510ed1bfe00a86fe92cf00546e2495d802a56824acc01514a9255600a91aa92a300548ce4873802a21ca4a7c0152a25253600a8a6a92970054a024949802a43824a3c015229d251600a920c928300549824937802a482249ac015229524be00a920e813f005404f492d802a4522495c0152349235600a88d4925300548a64927802a450a473c01511cd248e00a90f892430054877402b802a00aa040c0150101027604e848c86231dfc18847178e321c4438b870b173518ce00a846b0c6503fe3ce80fe8007011c00143c3829a0f0a47dc71d11f517f601985fc923b1a2493943858b520e12174c79d05d11d1e3a390a0874f1cb41d347778e561dda48cc73117a9244e34489128c9b1a2432649178e462f9248ac689276503b609580ec91bf0884a74403d8f6200f21cdc2f9073522e605e8fd2910302f493d4861817a498a428c0bd2711213605e939e865302f4194432f817a0cba195c0bd06551cf605e873c909702f49ab47a98e4a48fa3bbc77519451a8634986a08ee31ccc57046598cd219623b7c6930ee11cee39490d88de31a149df439d8e520e72364c723152519f639293928cc31cecaf746478e824e52304c3d52af117b664180008aef00542378245234903b6076810a8ae3101ca67451f8c124842284c0bd2925141e1aa92388007034c001437589220dd2282c505201206ec7944505834e069479f44cf8fa22114170935d0ca20e7a23fc0150cea28e2173c1c305cd1096033806503950d6e1ad871e865b02f419643c3a616072a1dec015221e45da04bd203017e13a427180970d7254321dcc5b70f790da60178368843308fc38f831d26ae17b432394a50d6a08621d1c02f019e1f6a1cac14b2aa10e4e9e693f287071d043a48d1886eb032ca604345806200bc76c433f914220e43a3837522ea0d1430a8cd283cf1ccc12681e723b60fac212433d849a57a2173d54d06fe4daa0e8c0bd05e60cba079c4cb098a2fca044c6a3050e0a340ed820280e7005402591b880e31cb4911959880df0dfc841406d8e664aba01ec6950d6e1ba201dc8890cc100e620d90a4806f1d0492a402d883643348dd90c8802b01bc036807100e606d401680f3006e00540e880390076259c12688cd120a022401e8968811317343bb917b12d500f64b5859b0b1e19f44ba403b807200b401b801501e6074412e89cf128243340f589050de647044b483a32542260431085d70d7a261487989750b3625aa01cc1d106f2074401680f3002a47c448188a10eee1d0401b85cd007617743918785246a1dbcad2803911be0b7401e847f0e7a25444a58c1f129a166c4a4403d80de01c41ca403980de00e401e80710a0e14141ca8f6a807743341ba82df2cad00b6037806d00e201cc0da801501e6074401b8723244224243ea8903114220e43478741005a022401d837907aa551495289a90f0e0fd422d813b04620b0431782e71126010c031403b807600f44bf89850d2617e4856861510961db2044c07100de0e5400a80f303a200dc391922111fa42e413287850f3a01b436086ab05864fac3dd82db03ca414c4b389cf109500de07981d10e46005401b808913a2185430e892d26b62464104c3d51685022601b801501e60744391806f00da00ec01e807100e624bc0448209125617e430a8635125a3de40da8918841301bc036807100e606d407986870b9a00dc00a81d10e461d043bb8919068e0de448e89cf122e0b7cb2b911c811300dc497801501e607443bb86930d2e0cf4490915f21a609ac4828903124e185430c8839125a4d6c6768919124608241a386b30f52022201bc01501e607443c2879d00de00f4038807323ae1eec19f80370d4a1a7c4de833d0c8e106c1358619147e4d6c1ca898506f241ea01bd1d7067e00543ce80f30f0a1eec12981d10e461d043bb806f00da00dc01d807100e60a2c15e8383067a47c448487d5135206d44c2438380de00e401d803d00e217e49388615072e25541bf8f710eda39ec83d902d0606213219fc253002a03cc0e887230e8201bc0368037007600f403880730d561a0419f828b057a447c92a8905036a22c436486150c4217e41ea897e867f475c00a80f303a21c8c03880730d4a1a7c3238f03002a03cc0e889bb22be274447e861d217228ac9f5935b12fd0cf64ce892a83a300542d389de81e707441c186f101e607441c1833d067e147c1c983bd12560ee449081d1070600542b889290b36248a1dcc37f0e5200543a0806f00da01c4039955d036a47aa1c9c38301e6074419e833f0726133c48e4393a2fe005219fc51f002a) (q (ReplayFast.packedGroup 6 0x356e2c3859101fe32aa5bfc6c116fd0d6e9bf835a887704cc21d4aaf82a62aba516c593145933c63ac82e8969f04cc5a74a47844254824dec23f137911fe38d847e926b050433344ff943a13fa1deca470779084e344821287570eac49a4967804a259a1b4c0cb06d1293e3978a4e948b1aa452248738cf221ca650ccb9098a31da642ce290336381a5f3c19b034e37f244ec89d15c3164c18f422d95c208b254cca99068e2a123d6cbe70f590b3e17d925106cd0b3616782cd0101307e06280cb1da9305650a820696b33b8c0d68ee0948329047df81ad1f3529060cd8d5a8f5b321463e4461994211846b6817706a61eb46508461029635b492b86c119e2549c0bb8353182911866508b5908c115666b18fd888c311842ac817b183e32843d6c7ad0351156660f84610d82156465092570d8205ec6788c148ab312b42ac47d78fae290260fc18708c3307c2304d498e5e35aa230cca116b211846b68ca10f5a35160d48d3582fa334eae695d088c31b042ac8460992f094c5ca446199422d642304b5582fa481a230cca124ae1b046788ca11ada118403c91a3182911866b68ca124ae1b042308b55028a52849459551296e0d4464b835f19a633c46968d35026635146a44b559942495c3608cf119422d546b6c5b9215d156623585b50ab135ae340913b223d358e0d88f449ab706847c64c8b99163e42363c6c72005307e2bc855096ab34b45aa8c1f0d8a2fae5f590169a8b351416383f11dea41ec5a18fc89a8b351481f4d518e121c6c38c892e9a9f08948234a0383ee280a60acd2d147206545e78c150d8a3ec269acd351ecd15664ef85589a6b3dfc3628f7c835306a469a8f1b033a3e326a4cd2d1472065c7a24d45808a325c777906120a63f041128b429a7309049284d35832e06547884d339ec60fc47b84c15982a3f02696d0ed1fdd10fe2db843e9a570fac7f64a158656285419341038e361c640814d1f929e0caa68dc0f51a7133d623395a8996301fc658407980f201d42ab4cf188de1914658c07b0aad32869788550969b05145a64c8b834232c2116cc8b1942407c116905099d709145264b0996123ffa66ac321051531e6985884d2b8920ee331883a97cf188430e8c7895af2f9c56b446188c2110a663c37317252eee3558cc6972b1afc15a42859776131c5ca4277850a09da4bcc66912f12c26584906c9847308c7ad4aa599aa3d7a342c6810d0a2a92671c68127a64d7a66acff5060a3f8a669c047008a01047964c97806200d40178edc83bb4ffc0ee8c9696130fb48444ad795ae3d2c0978f5886931b041a484c71611322e6508c8a997b01140218f8e9977008caf64cb5996a3afc4574927a87a11f2081c103124d32ce0d28f049963066c7c24ca383363e1a5f3c13317cd32861188229045e2b848154c8b95c2322a64bc5db0e3d2b8610f940115c1322e11582332041320e02288f8988f20240f84c2d809a08dc0404c259dce3b92611cff1060a3f7a610c0d913d9307e7f78f2f033a3e7a60acfef032a3e7a565c0cf01863d1221dca6b087507de3608acb03ee11f256bc135026604ac7c94ad595ae2b52526c04914992fe687b951697e72fcc5fc80cf01923b4a5fccee901863c925f9c0cb01a6031476b41a99f7e3ca40d48f9a97d73d140ce8fac97cf04e40968f4c83ef18740fb4acb95961884623410188ca04025f2c1c7039202025f1c6810e4644f2080c0e102011af635e8cd497ab3e947e481a91e652f3e7ec9017032a3eb25a9c13316a52f3612f921705692ef63ae800496db050c1aa812296b3235c9454a3f84da28fa5aacfb1033a3d225a9c13702563e625a7c12d02763d3a080d4af02012d3607c81229697066c6db44eb81c213aa5a4cc1d079a2eca5a1c45129b52cb6332867309650d6e1ad811e862702f4189871e8be717cc2154b1b84f65762577c04500823c72570cae115de08c4111904095df2b8481d822720a12b861128233045e40f256bc22704663f9a56acfe9044a3fe2565c6290996131c62547738e460dfc3b9949c957f3c847db81a91f290d6e292835a955f066c4b7caaf036225ba557cf13036e3e02549ceff092242923ebc4bb096a3d0a175c37905d51bc612691d90fae1bc2548c7b1226129ee22d82330ed253c20edc1db03fd29ae09b813b027a3d6252cc03128ad29560ec829d009a11a42f7910304ea24a4a544a53a6fe4f820b1c77502c5194e3938652843b07ac8fb91d52559077e0ef821c949b036c0404a47809601341b242678d5a099a521c04d04760202459c06d1166432251fc5e3115d28f60798be7184503ce0798be1098e2f6a51ccfc11fb21b147ee4a358b5e16b48554a2f8cd6198c9b64a2d8b2216346504a2b8b26325a2e5c5b524f10e168d985cb070a342a512caff05be2d9a50fc2a9240619ea457ca1f0ade2afc457859f15ad287e4578ad71596163c5574a1585e20802457c8af142a4bc45654a158b222aba3e8c1c30dea1f444294a0da6d64b9a503d0e70f2127de7d692f5202d22be8c588ae8fa31f4496249e585c20e7a3f1c4890fc522be54895fb14f60d1c56a41e785c2079a366c68309961b3243ac4f108ee106c9568649116a16ac43a84948c93106c89292ac8c130a3c457938685770f543a682e50c12192447e879084371af412e83e104364b94acb80950575) (ReplayFast.packedGroup 6 0x19941458001082217546da4de7853e190a6f2c00107e2378ea3b8dbe947f28fc72d450384861b94281496b800200d474a8df91b92360c7198e5b1c8e114c136804512d50c5600084110e1e1c6438a85d50e1208fc18a81dc947f00042ea8d831c6628fc74c4cbf9d2a142c6e147f3800e000420887f3197e378647c8ba09bbf000401a87f3197e1f643f38179015a0da47324ddd800e38340668d749bb753ec1c24dc78002104433986651b8d37568b7857e9ba7000420886650bb608fc94f4dd1800e388406a8e0c866f19d43329413066d373e00085d5136e106c4f84cbf997e00026e6c3ad1b9738546fc81951bb5372670a813b1d2917f671985fd1c8d2a060008411150136f62bc80d6932b36f44ca8e229aef000422884531d811ffe3878715009a0a6c3ff8d50892751cc24948df808a000401a87d90fb61f9c40b820b11be003471c94c31aed371e3cc89a89b8b09041944dbd827a04ec7084dbb808a010c6eb4db98452088c7154db78d2a4f2a6daccc31a2622ba571c66d0cca2b8c374470780d601a43834ae3986a1bb254cca9915c533d635b8cf496d312145b44db38eb642ca6d6cbd7079a30f26d3cf89033a3c5a256c4ad282d33d637792190dd932fe22484531d75328667a8cbf19423fda6c9c76106d525964b285349af3364c60e4af5a1c602222c1cd8f124e160c16a40bb95ea341c05d4d4fa95628d2663c66b23a12da65898b691bd12d4e1198d4e894b129420245278e821d342934b4f9b5a4c924a0d42904ed04c65a78130897712ec8df47498a66013c4a045278e922f2a291c5270a450b566d382d5198d2bb65768b3494d700c40198f5682632d4c6bc81311e9510ee21d8a6b1b6533d609d8cf48e8f1d1c5ff4db39fee04d409c8f6094df29bc534858514cd36c602280411e5536be08b8b2c984b309476c4dad8b5a16ac7ff4dab8aa2406a6d4caeb06f22caa6d3c2d5163d368663384c31951367e3cc8ffe89c316a42708c9b202d36761b9837f174517de3a0837f05c20f442fb93689b370f341b9960e9b333d048554c9b9b3231042658c9a9b33131c9774aed95fe0d1c5764bab868e2eaa6cbc5811b1f363c576837916691a7e0a9869e9b1f0dfc6c74d958c4222ba5cccb99068e33626c9cd27068e2eca6c7cb3506e62eba6c6ccab068e2e22302c60519f5362e1a38b768a2f0f3428b4a6d94da30ba6c4c14327012e5e1ea8b668a2f1c8c28b4747999e0d1c5cb451785ca4af43a992b70a2e20dc3a34d878812027219fc2df067d2f8e30e8be282c71cbc0b14d85894215626bfc6b905a2560a6becfb7035a3e526bdcd031f7206e47c04d79969e2d4c7b04b9b817a32cc5cd4b2d800210445964b8d8a8a2e324efc9df2715305660a831d040d35ce20194a283ff08fc0ff4d718e362ee41974d2b8a8a14fc5954cbb910232ec68f439793760a1c18d8396946b35c451a8d2a9ae328d480d44198c4e10642e04d6f88ca56a26b6d2030dba5262046c08d042a00aa007c0e5001d358e176832a876b039c37183b4907720eca8c4d2d8cd619c43754d2b8b56405a681c1ad03663e5a674c2ff18462c6e58d827b004254c265ccffd1a563fc2515c197032a3c2a512ca2b19d2168c65c4285850a2892275c46d09d533d6098813d1f2532fe09c812d1f45108621084e0996702f49ce46098d521822650c12f1f3103a605880e898fb19ac15a4bcf8b9a1dec17095b72191267e3bd899e97770f3c5b944f38d1e13ca5c7c4db09ae02025bfc07d23f1024607080908ab31b442ac4b138cd219bc3764185830a2bd2588c001082238fc72a8d071986522256bcbb3068e307213ecbdf04fa2de2530c3311a060012501c30504da2982342cb1118f90b9e1e782e6812f037404b45f982a2463a2acc6d90cf512c67d58fb10c023e7221fc46f08d61baa1cdc46f08d61bba1adc00108aa112475e4345879e133c42986f485ab0de41bf8ae8859b0b4c16a80808527161c2c88ca881671a5c26d80b309621bb2142c2e505c22bb20fbc28503ee00fc65041f7850a19cc3328ad70002104414985d50bae1b043e18ec503ee2bd2142c285068a1b041e38bce8547036c8ff9498850b1b043e18ad705460e6c27c8781068a39ac0b38b43232219a43378cf523063514282804b0a5605141ad87e30e4205f41a28e6b1a8a14a4295850516fe2eec3eb814500960af42ac843f06922c4c16683bb07c21a1414291e7171d0b361a28e6b059a0f2423782790bf2280a1cdc57f05471b043e1919302fa0d140c486c107360a7c06d82a323fe2f9c9b88bce873706242828345031205f40c78d45028a012c64282a1052a0a64696870d194209e41dd937103c20fa41cd892899430d14627c6c1179f18fca5591970ab510fe21f8ca1098e313a5bfc2a10532184a5a1c4f9174d2b5e3608cbf06892abe14a82a10cf50b3616683c8947306c479149a9852615fa1a2c189068910fe2658ca0868b05f421f8191147211bca3286c12a6e42f40a8814516fe2f3c1a284cb15450d16697834487ff0ffc224843292df2abc4b781a11965261688183c106610d1656b8345202e3fbc7b18ffb1dd63efc7cd89a9045e010c3f48b430fea402ca4b89849a5b14ac6428d2c94732dfc21f817d031228e221fc6c1087d2f9e5f38ded0366386a696c35b0a0928e6696819b1471)))) (q (q (ReplayFast.packedGroup 6 0x1fec74e893100ad02ae02d80070002027c38787190e361c240898b2d02e21e3c2bf4007800e19d4332805b051a043400386750cca016c14680010e3617542ed8497065e02ac04193ed140502ae003871b0cea199402d828d0bb6175424b832f0bae18f4000809f0e1e1c643848ae302e21e3c320405b830e0002003c1890003027c02d8001000e00fc5dc8d7101561e2c2be81970f7102ae01f8d710a06061202bcb2d0bc5001e04f805b03ba000474e87f1165a1762000c09f00b6045c00084110e1e19b433987190e36175462480ab065a2e9c00387990f4e05d46618d071676161459740078ce61c645d3805b18921c6c055832d00ae027c08b83c908fe0a6400385fd1b8d001e00080351c4e3b3c72a8b11000e36fc22a8809066902ae02b805b013e077408b870f0e3605f432187ff01560f141c78ef906dd02ae387866d0f5e1ef42f685310155015e02d8c4903ba027c02b82050bfa34dc05d4205813e00fc3398719174e000420886651351015e01f826500b631240ee809f0e1e19cc38c871b0e2a175c3848205174e05f41e087ff0bf23be4a2091cd0926015c12c8dbb0afe4844247835b11f21fcc6ba4205878250ea0eec191013e2a8c0cbc1c31c2906168c7815101b9045e6a5811301bb512c551405b8cea19940cb805b01ba0a34086c205147d037602d8c7300b6065c04f870f0e3219d438d870902f61e3c06e87ad04090376332805b0cda065c06e86eb0e360cbc04f9441095903760c2805b0e360cbc04f87c12bf60e3a02dc10d0baa065c4c28e410ffa03740c8817d0ce61c645d3809f030a1e642bf928f091e26546d7835b1682016c000841115462e842d683691c0904360c2809f0f321ef408680dd0e1e1c6c19688de821b03740c886730e322e9c3328197013e06143cc800108221c3c33a87150baa1c2413283c105160774198822d1bba0004208857f251e123c4ca8daf06b62d046f040dd8cca19b40cb809f030a1e643e186eb0e1e1ef443880dd06a24c2438c93d7022e4a3ca4f40dd8e1e1c64332866d032e027c0c287990f861bac0be81910e2a354408b853b01ba19d418a828b0f7a0dd41db8673174e15fc2a8848f09ae04321bac66d07924fc41c74197832e1a142ed85d50cea1994146849706e91a160cb809f0e1e1c6433a871b0baa176c384817b0f1e1a1424b87ad807e3752342c19706eb31cc38d8374832f0614041809f0ce61c645d38dc6830b3a740c28191032e50420c2c09f030a19cc38c871b186a2dd44e78241174e0644320c6750cca0a2c336870f0f4e341c6898a6e830b19b433286ed030a3b142d78e268bfb1b943f8803f0afa4662281c6650e12140a2f1c00108221c6c2ea83290bc6403c3428e688bdb090c33686750cca1b9cac44503807e140c3cd453181ce11ac4a6433788de5192102c71b0baa176c6e1820482f3378c000410d9bba124c00084110cea17543328315066e0a2c65a8ddf043e3904040838b1a79027e04f810d0b76063c74e410d813e16d42dd80aa813f0434596866d013e16dc00085d50cca175c0bc8d4b0dce3b3c7628d910bda12443d64179821a19b404f85b70b7219948748e9d2822175c2ea85fc821b027c2db81911d3902ee38d832d0175027e04f81038b7e060c055409f8a6205e40bb818f020635dc0008641125e265451882651912043404f829b129626f47108d751c16033c2488c82937b040c0bc818f02ee14c449789bd14631c6c5dc83291b9926f6644810d1bce027a497c149231e3854086809f053e066c0d38dfa8c83175c2ea8ff28a6305e40c7810302ee373429886410f77514463946418cca19b43758c7a8a6319d4332828d0e1e1c6438d85d50bae176c24b8329294a118c29883531b9505e60bc8cbf00010dd6197943a82f31904624817d020615ec38d85d50bae02aca3c87bb065a2c7416883c908fe0a644a5837502f2016a1bac0010baa01147298e431c5628c47284179800e124c6bb8001006a1f645a587e702f2142c76083751c09237e8b183c88f7719042bd810302fa02ac3dd87b502ea190c02d83d7033637ea321c2430e1e1c6438d87150e12190a3ddc2430e1e19b438c871b0e2a1c243dd87af0c874c2414f892e8c83040c2bd864100b600042088de515bd19063208da50cda19942ed89bd0c8617542eb94a526ee0004208942511be0d3c54083ef15bd237e336867505660ccc0008411284a0d446e884931aee00042088adf1b72237c0d08dd69b4b19b433a866507820a2ca1486438dd62c72320c66d0baa19942eb86ed0c8217f631e8197862a36d2081c5791aee06440c6817b1b4a065c38d85d50bb64bf41978265015e040c77c878b0c860a642fe4da58af206440c6817b1b4a065e06b81969b87374c1954da58cea19940578289020651d4639866d0cea08fc98482b2832f38546fc81971b4931ee5968001082217542eb900f0bc63a643d6c7ad18f517f66e48e15000e17f2320c66d0baa19942eb86ed0c7a1904a1786289b0715846e74a038e360cac6448b2d0002104472d8dc31c66360c8078a031cd137ae596857e8bc7000471985e31d31252e4a58233044e390a4a5ce79044a394a321c6431c291ee600085d50f722c3a2ecc5db0bb215fc4a581928ffb0004208870f0e321c542ea85db0e121ff40ee4dbf826604e46df4db58cea) (ReplayFast.packedGroup 6 0x220491c95c523461b1a0efc59f07ae15e42b7815905761cb41ea82c101270eec12b878305a2121c0e9956102f64aa4919870d03a60b4435c86992686024c73a833121fe27040ef42c18ade1cb43a0857906b6447447e90b922661acc5c487410ade1cb42bc835b223a23f485c91330d6624243ea890310721e1c8bc8aab139a55141bc92a508b6152c1f983f5057e0b04b1943d598d22ebc882874d07aa23f485c91330d6632aa15dc5790ade167c30282bb0e821c6c35985388e3f2eac5fb471ba26644a4487871594422f7a1eec3dd26411a7e346868718c518161e88b96883b121c901890a86b71a3c3468a9e84b34cfc6ae415982b20d6c20e92f111ae15ec2b7857904b22ec48a88cdb1a4a15041bc8faf27ae420220ec1592bf60d6c0ac879d083a028c5c8856f0af2319c12c8cd708be18a220ec1590f3a15ec1bd835b02b215bc2bc82590e5a447c48188a123160da42d18b891956107464a45399b1a2fc21adc15906b657ec3ce85790a72028c12c45398f3a028c2bd918b0b32181223ac5990b3a327a1adc15925e205648c9835b11ae2e4431483470b32462c604445f94022ca21adc57911ae09648c5872d06b6447c47e88950b322f721adc32502b6166492b85c918162fdc2608a4484b31d6492b85c922a642d422f94f9218e105a104c5990b3a0d6a0acc57b0ade056410481571a510826ada825902b215bc10483f78b4e32a2104c25902b215bc104872d07ed08262b7872d223e23f485c820925b24ba45d743f78b4e0fdc1e581b3034e06e42828fbf25ee3e6a1fbd11f11fa42e4a018caa84b3028c2b7815904b215e4636915f120a22c43468d231af2349c2e484c1148a34749ad86152c1632ba12cc1590ade15e46368d231a4e39fc68a825925b22eca12cc72d07a6157c1bc81fd15f22b220acd5b502b107561db869e82b3167c38d85790af61c540ac8d65192630fc27892370c5a56e444c8ae516be22141e082ed04b21c9c29c84751aad05660ac8c8d2c5e2fb20acc9750d1a11dc199873107ee02f417683250b32054c0ad8159148232146078c3d094a075461943f78d1a11dc38f868d08ee2c1c9af8325120a24240a9819b036644fc3ea8a4120360fdc8048351075a3184699465f82b61cb4170911d00e223f432f92b08e6330e438fc15b00e11c6e2cf92d90e2b15e438a96468e330eec55347158af6577c3468477064a457c0a9819b120a290480d913f12e231847b1469f817a0bbc268894509da1a7a29cc72708ee106c3108b570a711c3e39b875f0edd1c262af9545017a28da383c25d095905e62d281788507169c1414685aa3e3512157c2af0bd900060008d848a470004291467b8002362233ac001182919ce00094b88ce300046b6431380020c4a336c0011735024600080908ab300042ac4665800232ca324c001155d190e00094ba8c83000463c4277800209da301c00117f117f60008bcc8bdb000450f45e58002294a2f1c00114a90e4e0008392877b00041de4275800209d204bc001012d086600082188bb700049a7431180020c422ecc0011001175e00089688bab0004301458380023d1a2b0c001151d154e00089668137000404d453180025922297c00121e9140e0008bb689ab000487944878002121a156c001055913460008860863b000418e434b80020d2a088c001022112b600093f2894b0004297449f80024dfa24bc00110990eae00083aa8927000487e44918002440223fc0010cf50e9e000871e86eb1a3c3468aa686d32e64600435b99322e1c1d38bee866f04743a443358cd619c43734127824e049400f8075017d0aee5d782bb18310c5635c8b368047008c014848911cd0a2e4ad828a8547348c2cc8cf88523268c7dd428d8d32094c1688cd503a50a2e67f85991a510a0e2d28c9483ab1c8c88f89031142241445888fd0d021dd4354861d1476245c52293cf15364ff49ee813d008a08940ea82512a5109662cf8d66845b000415142139e4e06940d08f0e840b4d6c5fb41dd86f218a20cbc35f1ce906166be819b03423e22055c0ab1af606847c541798b4e32720bac741164d045e0d38d7a8227044c0d981a703763c4a089c11314723ee2089c19b034a3c62086c00129720fa2003c451000d040e6ce8da8811b012404640dd8e662f3a05dc5a909a102ae0cd8d028127024c252409f893e35ba041c7310425016e398887480af1cc4324403f82824e2a003c491019e530c43d84d48003000403580070522001c01f8425000100fe08180078002001c383804f009a012c38787190baa175c4e485530ac227e44f789f113e61864a3e8d40800f0004027804b0e1e1c642bc89c91436360a000c6650e12027c0008007031e060c01f879b1c2a17f455185af1d2100fe38d87090e321c3c00081770f1e001c04f803f05061fc4387866d0f4e376a01fc001031a015a003c00103060004003818d00b5001e0038001013e19943848337031e1e6c04180dc800f00040c1803f0002001c02dc18f0f7619d4332828d147d00fe0038057010600fa02bc71b0e121c64387800102ee1e3c04f8dea807f001c33a86650002063c14685db0baa125c2eb863d02ee027c33686ed0bca0a0c4b54007831a000604f8001000e015c2ba8189007e4cc46b886671cd605040bc8d430b05015e0038001013e016c05581892662)) (q (ReplayFast.packedGroup 6 0x67425b8faa8b1727e42cb8a0e8b13198c63e41cf839e4bc40e7804900961624212896f0b16571c4cd458b809601244b789d7003600641cc816b143a16344e54589839e16742c88a05143a168c4f741cf8b16073c2ca858900ce01ac3fd87f913f91fee2c4858b0ff6163c4f747fb8ff616260e7858b0b121ffc2db84a68fff166c4fe4589839e16542c541cf8b16073c2d4806700d61fe42c7858913f9073e551856f039e28622c5c58b13ae1ff63fe856f13a51ff64f4855d039d162e4f4858b0b521fee033806b0ff3156c25347f3945216444f4458b8b16272a3f8cf530a7e27e23ddc049009625ba3dcc6b309e511ce2d384728f6740240cd8fd48f5b572c0d08ca28f370de41b987148f3349bc836478f87e6229c861478b8db611fa3c3c3cd191d1dbe1c785431b2e42023afc0bd129e0e9a131c2630b02305a049c5b70125124e2498328897f1cd425f47478d320b4473a81d905111c6e28483a68e2b1c6c38a912711fd1c5623e871502a6164c5ae87470e63151c48492c48e2b11f438a859316b91c5623e9127166a1cc423c87148e8f459458187310cee235c579471b96b61c6c3d947318e622cd43a3874d8b0e11f23a3c731166a1cfe2cf80a28e631c6c38fc56f08f91c6e2c88b1e8e2b16345954709836606b47d346c79f8606b47d046a595920b9c60e464991523fea295c8450679127e24f852b251515c607c9274862717bc2b88312822303d4091952d022106a63248f3d009605f40d4464983123cf2259c6c125f1128e07687f9118112860a5835312e203d41d691090a4a1992248d5cf240d04462928110884311b4521441f883e3fbc0c4905a854354b4150441f883e06847cf441f8336069c7e0905d01f253cc0de8b54854314941d340d7a406121c06b4261883e008412b83bb26fa108435282a1092215e4324826122e21b1c25184a12322231c0ec8d2f09651b262d785ad20f912ce8b88935016a15f421094f3091e09948b38aef1ec63bac8058feb202e3fec2288225026a12ca363c3bb22e2107c130937d004246442bc857d02e24a241f287bf1a8919261dd817726f904f609e8a7a89672b2c47c42a18776107c8b882a104c1107e20f842185fa0584919441f877621cc8b886a50f06107c3248390883f02d41dd8257267215e443991710d4a1e0c0b2802b2512192420f922909661c3421046b59ab22bda316c6950f6225f22b5c3cf1839152e1d9816f277114e61a38628893f127c890446b88d634c227ac68f2442209413744a7809647ca249c18f065911d63548be2888703fc45d4439a582438a217c57b0b162a8a19fc3d3067d0536620814d0ade167462843df8e461d04aa943d5880e2942175c72f0f120f7c3a68903121220e43ea92d1034243520a6cc53029a164c62f414d885e2f741ea82eb18ba0f140a683e71b16316a175c42f17ba0f546298439153a316c17595fb16ed10e635f83cf0efe26dc1e08253029a25641f38c5516ee1a1c39582e5256e492c41b88530872316a217d62307ab314c1ea8c5d085e317c58595fb0fa22dda217c5a718810f565858c5318b60f5462f842f17ba110c1e382e71539110e2178bdd029a0f9c6c5442f877e0f940a643d598a615d42c28c50829b05342218c5b08ea316484787b518a6070c7fe842f07a911d63ce84612116423c0518f52885f0dc40de8c5b0886230c62e872307ea4bec429414d98b62c2c1bf8443085e05340e18c5320ce0e3c3ad856b18b211840ac4443879e0f4c5ee94f716ed10be7fe814d98b62c2c1bf9067071e510498583c3029a52d43ad89230ad642345248c590c3a315a1ead06710a20de49f08db316ed0df60e1961086d31ad431a92c286b70f4463643319b42132c2638c4285730b843978c6f26bd077691082c322d1055e2ce859f199d025604a88d70ade0a0a04ac157012a118465894d125160cc45c881dd05710cc692b8cb10b6a4a2c8b582a3053e0b0669a896e812b055c2b78cb129a24a2c5208d45057205dc0be80951976566c2cf8d8e85733fec0d08fa485470e6c67a41178546167c2d28cd68157045c055428385720a0c2cf82b8857705ec253408382ae056404187b519e615bc2bd8475231608265d88d25068e306a0abc15901061ed492b815683bf02f4ab4415782b2020c3da8cf3041213748b58443079615bc0ab918b06d214e40ef8541215210bc38f420982b2082404142598d32124a0efcbaf06fa3062049c1590106024c679856f0af611d40ef42098f6a17220efccdb0b4632b2049c1590106024c3da8cf324ae055e8c58208812715e42b787b519e6462c396828506d22bb42778093175e2d9c3a288d881270f4c96f837d0e2a20da041c56f0af6020caf0859f0af615bc0ab808383be0aec2b7857b02b215e497082c104b2024c27a8083106a2dca160c37504b20b045c28a8508ee18b403888e316e50b06b238259064a054c95482c084b30e3cacd8c2b0abe2e14550832481070f0405e84f10e5a13d423b868d04b21b2488e8325120a240c0a9913f110a22840418a6d2a89096627a868d0d321cb46d68c3d05ca457c4748843120a1cfc3a8824904b257043b78d5485831cb427a87471532457c482890311fa44fc45084e70b9247642608c3d2a1624742088709185d0aee0ef856f1766349c6bc80a30abe4aa41db817702c2) (q (ReplayFast.packedGroup 6 0x22436083c70d46027c8e583b509d64aea15dc58704050ac62bd82a78b262a8a12ac38f1b1e41a210ac0890d820f1c21c40898af6022455142038af62a8a044c3db0d72022206bc16b0a6102c65bf938a811302241ed922701120f6c2d487b1246202c403f807705ae138c92440b187b6162c04487b10b521df405880d705a2107492440d7a4621ec41e386a30efa094c53882d10512492406b809f0e8e39d48e58203069e0aea058c3db078e074a007d331001e4922044c58b07b616a41e386a30bae1b840448551250e54dc0a2814b0ec222e40a88255016208540c9425584aa0bdc8ab8288816302bc05a85510ec24a3c3be816b0162009c153870d0a7653144ae8409285625042fd42a7878e1a8c3be83a706d61cdc425918914460db420740b182d61d843be82a705620dac39b9189202650aa044c3db0bae162c058808884ef0bb405e83530c860d6419540b18dc21a8c17683c724b622e42ba80bd0f621df415d840b065e074c2d480b1015e09dc20b834b02d60e1220bd1ff1215102e0c683968577358c0c681d281130f6c2c585d70f621b8431982bb011108561e3817b03a5022604485750c8902261e38761081601fc31d8463011214dc057871d02d608541b5440b8ec214cc29a857d0e3a0dac20b918885771b843d885a9078e1a8c3be83c328824c2c19d85750576064c2be80af0c8a1d8429985350e92102c12a8659891a11fa322c5a90709105e3878761082d0aee1e38253057518ce1ed85d70dc2162c2d486331842065c95c46338bae0f6c36f83c7169d18063648ff70b563fd22ebc3db0bae11b46bf45d78b520b442eb857d09c6560a2ebd131078e01dc16c80b115e9162e2ba858a8b433d4c61e458b87b60f1c57087b115220e3c16881d3030e481a2bbcbb30abe349a0fdc38903f626922b6c77d0cca3a8c6b145318ec21992295c53f19b10f6e2be8575078e14ac31485870b52099463380ff038644c487183db1a1e0dfc20d8d530f3e185468b8ef1298a41ec1e1900a8a57161c2ba85931a4507761e781c306fa077442986f70a5514863d888d684b71c8c12d44f5849a13d228ec1c3079e0fd4267885286fb0f3c1be42598d720bbc05e94f704ba1e0c34c825905a2074caaf925b01024d0c1d38bbd0569096e1bc825a8a3305141d544f78b7e16dc0ac401980321d7a130c01904c1075600c81d4812b006404a40238032008a274c019197512de00c8b8e859b006416644b18032347a253c01917c9109600c8ba487570064319438d803215da19dc01915b5005600c801485b700643f14271803209c2158c0190bad0a9e00c887683f300640fc42818032196213cc0190dfd084e00c86a0839f00644aa41cb803225220dac019128d06a600c918c833b00644a2416b803224da08cc0190755020600c892c80d70064495406980322352033c0191251019600c910680570064015404f80320202026c5ad0231012e0d08f2280931adc23f401b891a12b200cc01b00960064027804d0a661694024404d803206742da859f0b262812024c0190b3e27aa00ec5bb1a89006e0ce806500d615bc2b64019803a028c3f9833b003a028c0da87b5033a019c0328049009601a455181cb00321fc4109401980ce01943da81cb0036006450e804c80d3019c235404d82d61eea00ec53103520cec00e857b00ce006c00c804b00d20ac416d88d7071a01342b7898f135a257c5088373232605ac4fd815b022a3e1a026c01d11ae01344c389a7232627d428b8628809b15ec00e82b105b60f240ce84c111ae01a4033838d054e073c0268049192d073e35d804b057a0a0413c81cf084a27cc4a98373022a3e92212c6bb00d21aa45f18d6b0e421cacac78a3285b70f0446b806500d20b6c2128a4b0ff224ea212c06500d20b6c2128987134e24cc8ec854712122a0c3144425809a0124340841f05862e5448f891b049213da158c0490096569a0e7c9871306250c3548d48803b15bc0e7819d09b21dfc00d8019003a12340b58707009a01241f282b0839f0674024804b0b7a25ba0d4c1a90092012c6a241a98a6206742e184a713fa013c02581a90a3214747d541a9809206a4298819d0096170c0db8fae83230a240c88978836b0674032806b09d106760338065039e12c42c581b5033a27a20dac58b036a14844e9858513ad06d62b981b50b16164c4dc41b58b16073c25b8645084a148434186ab00ce0194027804d00d201ac4eb84cb2096429c2d082bd0d96234485c93eb036a25b22d0c6ab009a012487882b113b20f2c8b08601227114860e78520884b162c0e784b70c8a019403482db083e0b0c21289248b17073c25b84b10c8a1fec2c5804f00921f5c4f4458b8ade013c02685a10ffa1af4a9a875d0c2a27442c545a18e5a16823feca0b0b3627623fdc57b0ade297c508859b13c51fe6161841e833b072c0ce46458a422772258c4b7039e12c2298c06700ca012402581cb1a891096212819c8963148435d89d900d201ac322804f009a012402581a9036e12c2290c04f00921f5a19dc3e5067628bc29844b7839e012402787d7096e148467987fc8a43013c02487d713c2019c00e806b1396155c2bc85410b9226d421190ab030e2a4a25bc04f00921f5c4f08067009e012c035855b1ea614cc7d790a90a42272a0cec049009e43ac0d4804b17d6) (ReplayFast.packedGroup 6 0x29639985cd120a20148af82df17b1016e1dd82570112106c344847709e2185439985cd0ef2221c4418885238244fcae0916d12064ab497186630d3256fc0f180a102a60a1c919839105ba1c4c17a88030532183c02d86170ea22f4a02dd15f1abd014eb2383db005a02240298c3f001226bc13289b30209014e016800907b61ccc02d85df00a623f40f4820680b7014c01688ad255a45f40448c9280a70f6c01693ad0112324c343865e805b00241ed87330b9a1de402984f1005a271c4e18aa717da1a2c0f582e1049a029408391f71a9a09cc11880dd00b602a408487e906161dc440a8831105605748e084e7100617a4aa684150f921f841a08210820f0b840f584f10e662084417899f060e1d9464840dd849a0b840f5868b09e21ccc3ee87cf0fd2204406e8107043a09cc410881f10c620bc4cf84e7060e0e94aa6815f067208442f481d7082a1f12108c5ff0421087602d80a881bb093417081eb0d161ccc3b8897f02be02a2052c6271921016e043848106d900b602984f100120f6c399841b00b616a412881eb005a1fbc3268057116a00bc0528889078e15ec61f8a5d05c20374459851b14f507a6adc83da80b707a434481eb00b60874614405380a609a464983bf1922157cad64269954e0f6c0f580090c2a1ccc8668903105e4ccc5c2935b1ac1014e029825187b6002449e893f020a2b94125c57b03d3161c569410588361a2423b8733223a0c944828903238244fc44292ad0936542c1e381e9010e116406791b680a71a241ed8733005a07ac3f7805b122a22dc0a988332666080c9728bd880130024029867f07b61ccc08288ad11fa4a845538207811244746494105801213c402983db0b9a1de40828bed19220e741038b85192626c47078aa6840f022439d8aa6820b19fc082865f1925041604481e7154d00262cc877907b6014c27889130bc21ccc23b8105019e255c456916d2b7e22d44448919078e021c45b87d50a7a237436082071ea6056413494690fca1f9c91b81b300121bf4181824a801306f422b867f0e661734401876707f21b0c16391550fb20024128426987b6014c39d82068417082c40b83a284970c0433e42078ef213c448985e10e6611dc08280cf0996115c4ab88ad22da56fc45a888912320f1c20d8107010e131446e85cd0a9a222c44688650fce029c125880305c6081c21a840113ce1f12103c957115a19fc103424b92ae153444888ad0cfe47743aa82078d524ff4134925880a7081c02983db0e6615ec64986870496324488e837f1206293c45086fd25d5092e1ed8c930d0e092c28585c084971dcc648420780a6161c63b405389e20f6c39985cd0ef211dc20d86891226255c2f08105115a22d422b85ab22da2224adf8919078e021c0838053144e103c4478599011d014e1ed8957116a222448984f10e660f1c43189030bc211dc08285ab08ae033c0178053040e43342bd8a5d0b3a46fa103c957122622b48b695bf09e21ccc2f08477020a16ac22b80cf040d014e1ed8957122622b48b695bf09e2178423b8733020a16ac22b80cf00a6081ea3487ed10de102a029c7790b9a13c423b841b0d12244c1ed8733020a255c45688b50bc2115c2d5888922da56fc0438919020e014c207888f03d2087c1e3886312061304067802f0bba099486682070b3a134c43c824b22aa1a9c1da857b1ace0e0446d8416876b4ea466883b51995092e10f8265040e014c12587c50b32236c1fe854d08520e0420bcfe1204a40dc0e394b4881f033c017886b0fd6134c05384b9096a4554200824b0f95102e2ce84d287b7167459143c789e2106c48c81370a190ed605186950dcd087612682e108361fbc10e88b3115a0fac4ff436d89e2093417095470749098e0448ac4822b14d438e8d928027004c08a860d04c508562ba836a822b123c08a87b1042a28f4afd82630b222fec5b1920b0386151493f436b8f6203fa009c21506d6004c10a847d06d70dac861859112062284afd920b16c50dae2c88bfa85af13e40b3801884c72a8c10ac79d0146045616b8215022a168c5fe41158aea045410a851511ae15ec2a88aa311761dbc3828262822b045416b857b1875045610a8bfb11ae2dbc28a848f08fa130c08a81c313ee2dfc9c581251f350b5e3c282d70ade2a8c2c6821485af0b5c1b58c1885af0b5c1b5c59904290b5e10a88d716ce117c60d4215a3260b5c10a88d7181a302c5b28c030aa215141b583c5248a2bf21b5d0e3180a228c60488c51b6d0b5e10a91930af6303210ad15f11ae08548c98b6507a6302c1bc87231206242445087d5254a14f404181bd07e9085610a9193181508568c988d716ca300c28990c281130854351857b01121b0416b87c112f90b5e10a86a3011215d42bd86c11546356c4be4255869e269210ac21504aa0f1c8b942558af60a9c10a82550af60b5c96d959b071e2a8c0b8896285af022436092c084ab431410ac0890d820f1c15d82150af62a8c2be857504aa438c07f8c691832132c35f8a7105ae070c1e78d9f21120f0c1f38d8f0f490d662a88cd90a7e366212ac2bb0aea15f41e382150af62a8c04486c1069631a468889bf0d06132c20d86090d7e346453884712b620414ae18254869715d43608442842b15ec15d82b10aea0d2c10a8d14869702242ba8d0b0afa31b44518d2685af))))) (q (q (q (ReplayFast.packedGroup 6 0x164722804500aa3a4c19980510ba6173c1078811102e030411f80fd1cb20404747845726f21f6c6c080c92686368a080c46501ce01ca07ec063018208fc19985d30b9e0164722820f102203646e0803100c23a241a88e83008a015474980512a523a3c232895107de384a060c3330ba6173c02c8e45041e204c40480611d12018c0a180551d2617347188a4704ca030422b845b1d1e3a5c0e582471cb204041368d8081830ccc2e985cf00b239141078813101217347188a4700c60d3406c832f1032224c40b8dc1006201847448143008a01443ed80c1084a3a5c31782c51df2396206cc06300b2391419985d30b9e173407a83ad26ce0bfc7188221268d018603180591c8a03646e080f500c208849b38e3081b3015404bc50b1d25018e02a8e9300c6370404b80cb8a163a2204bce6700b2391411283330ba6173c10788131012018c6e0808d1c62358c02a8e931032224c02f8e9708d217bca8e8029084d02362e985cd060a07c2031c0551d26399c19985d30b9e01647228225041e2064449805f1d2e35a40308e89075a11a44d28313048217bca6b40618666174c2e780591c8a083c408804500aa3a4c028803508a61f3c0c1818d1c26032c6c0405f8b9e17343b4823308b618c202cc35f1d060d54733835d00aa3a4c19980510b9e173402c8e970ed208cc22d8631112620a4420838707da0fac17f8e131cb20eb40a080e3046e370402783051c62239413d8d810a163a2422e84651d1a3a3c02383a280b30d7c74183551cce04a4030811d0236072c74780590a5a13ec746805f0192033c6d1808d1b01016602a8e9300c2046c0e58e8f08ae145402c823b06be3a0c1aa8e6706c60d746b485d30ba2173c2e68531074e0eb42848dc11c620c140f8880710ca10cc74683ed1242038c709406186be3a0c1aa8e6706c60d7402a8e931ad201841d386650a120eb47188dc1060a0fb47098e9b1a5616fc551406186c60d746b4870b01fa018402f8e8d08c6147a030c3631ad2018474780d30bca384a030c23b08da254470980c50536368a02fc0551d261134023805906aa399c0288d690ba6173402f8e890bc6269471883ad006637043ec8305188d017e02a8e93089a011c19980510ba2173c01a948500c620fc42f84330a82142c1c38b511b81016611d83551cce0d8c1af835d1ad20164030805f045608bc38580fd1c6239640ec85e3053a3a2406c8097059e08042f591fd077a11fc138920481b31c2c02a8e931ad217442e78515094a046c74681cb08663a3c43284b50b5621e428584d3154637040c186c102b1025e13a8281081901560a28055012e39141aa8e6700be08cc29294c91d2d025e02a8d69044a088411380971cce38c474b87610a4a14a41a6846f0431025e11282271cce532c74b4055826a025c19985d30b9e0364722820f1022204c02280551b8200c42e894a11bee03bc3e380871b02384c6e08031028a01440908027294e3a24a938e8f01a611443e74135812e0ccc2e985cf01b23914107881910be01542e885150a523a34a5f84371d1e12f46d193432a3e064a04bc3330ba6173c06c8e45041e206442f8d690ba204d428a852900ba3a3474b94bf086e11bc74784bd0b86025c6d141358666174c2e780d91c8a083c409804500aa370401885d1088237dc077812f8f8e021c0c38d8081b30d7c74180d91c2604bc2208df71d36171461081af1b4504be06c8e1306be3a0c1aa8e6700aa370401880510ba2173c28a85291d1a011c0978e89089210cc43287cf018216e4831412f88ce0444094c3eb1cb1044611b806a81e314a4746804700a2017422794e081b30d7c741835507da399a02fcd69044a08cc1158e451d2e38c41ae83630e3501762e885cf0a2a14a4746844f086501566b484a080a3174c2e7805d00a2384c0998139025a37047338dd900be0ccc1aa83ad1c8a4d1402a405f80a2384c0968dd90266370409c8e6702763a4c0948d6902210146028805f1cce04d40978dc112e2376202fc1831b8204ac6ec81371d2601446b4805f017a127a02fc051071d01562e985cd00a901460288e93026e060c6e0405585fe0c6c06c405186660154028805d0ba617442e7805f1bb204ac6e0817f1c8a083c409816d01e105fe02f8dd9025e399c0958dc1069e3a0c0b681ab1bed03c66fb80f10f8e021c0bf8d8081b307c4718405f86660154028805d0ba617442e780d91b46017c07580f901ea37dc6e0808b026a1f1c733881306aa083c722405f8666017c02e81291ad2174c2e885cf27c24d4488485150a4a3a34332843310da205c107821081b3017c02e81291ad217442e780d929b24f849a891090a2a14947468665086621b440b8207042339141aa8e67075a04d46e042078ba6173c10641e983d206c40d68f0c83d33c640db8f8a83af233c842415f8c2a12aa0aec4d10cca0fa2084c7f7001a10b2083c72907a20dfc323410587a2093445240dda5d648f4861405b801215e402d40a585a2094c3ca405b8aba2272029c0a30f8100b6972815300e100262ce802d00a60224b23800905ea48cc0a995bf06463342004c3db0e66591c278841b001200b4029805b0a1a14441dd8257011211dc3bc80dd0c421d8c05291c12b824ab434c83030eee359206ec02d011233441ed87332c8e0024016805300b626041328a5b0209) (ReplayFast.packedGroup 6 0x2f43c185310ac203c408081f30135040625b81cf0afd03c63c1853105de0ec4885825503c2026e0b2816a800b1e0c12e84ad05de0ec435c847f2a3e162407e800503bd00063c1825d0db21b9436882ef0762442c05f85ed0002073c07e82b480031b4436c809b0ab21b7c000856709c60274202807f02ee00a494f832e817f097417783b1017e01ec00a878329ee077c002810f01e21ae419581432a3e0ad41c9853281e31ae4676951f0dc60ad2002d4f705de0ec4885829903b2001444b8259040102fe03a807d05de02f43c186d10dca1b64078814901c60cbc12e83b1013602fc15a81d9000a05ac95140f1821e220200ac2ef01e20cac0a8832f047e0052078c14b002a0bbc07e814b01e21ae412e82b52a3e498207ec239046a0ca2078c3ab01df090c4cc40e586560cbc11f94d081c70e241c5804e81c3010c018827e81bf0f2cafc40db84be17f415682b681b30bdc38140d783d206e40dd81b31e09035658e87c281a713dc3df40cf864e0cbc17694d080931dfc024404d809a2714803400980123202012c01f004a1d8419b40cb8ec20672063c3c9004d0306309843d0c1d025e9d495910ddd024e3b08114811f1e0416b408d8cd20642045c72913a901ae2df809280c705241cb40618e3a1c4c4b288fa80bf1c247e581b91f11015608f812509fa03ec188403faba6035a013c03f2006009c0d08fa8807f009c7d4817100a9009e0139003121a069c0cd908f1fa20a7c248402783063ddc02f909b007e426422b85ab00c205c47e88ed10af2061ca628efb212a033c25a80270fd221f4a3484d3036606c48478f3d05860a7c82d4027807e426402f909b08ae531484a84b5008e04dc018814110ba1fd43ee84312596009c21182ff2881018602f803f213642642d58aa2807f16f401f405f8b7205c47e881b1297a3cf202cc35300b225c202ed3430325009e839822b004e40c202cc5310759009e8398e9f044a08bc119904920b6009c84e4055835a3f42028c357131900d607c8506806709042f795112695009e9a580270bc5000e0018dd9006606847094033806605c46fb4033800606b46ec400380aa01ac02a803300063a242e792f50a2a00d443383ff1d1a14a404b403580aa00cc2b88df701de000c74480350ba617442858e930a523a34023812e8067384c02a80331d26522c0cd8df6806701544b88dc10196000e02e8e8f00a2000c2d78e128007000c6fb805512e237040198e591ad2050497a9275004e009400f80591d2e017c0318e6709622034a8e87f700c1016602a92f500a225c46e080310066396402e8e8f01aa08c407885ab1d25014602a897100ba3a3c0198e590b9e173402c814125ea49d4028887f101a018c74b823108b21b143174063803e00940138dc11ad2017c73384b1045e0234a8e8e3080a3015402c9275003e009401392f50282000c6fb89711b8235a43fb80511d2e017c73384b12a3a0186a4b8e3080bf13f432e81d1063a1d74a6a4051911e015402c92f50a2a25c46e080310066396402e8e8f01aa0144118845901e23a4c04785bf1d3501660018df700aa25c46e080331cb2384c02c87f7107a0fc417f838f1ccd016602e8e8f00aa174443480592516145429494bf1d19016643480551c26017474780331cb217442e78e9308ae016474683f10866399c28a93d680b3000c02a8971298a12bc0c9400380aa25c46e080310066396402e8e8f01aa01442b8923b291615547098e671d2614542d8822f08ae0164448888f101e20a400187df011a017c74680451c623a5c72281d929a5017602a805d1d26119489080272691017623280331cb20184709805d0116050c031408b80aa25c402790c101c2064a031c3f11ccd017610f807b00ee018470984650066396402a85d30ba2430408f812512e237dc00f80eb01f6370402e80311cce10944918e971c8a116c02280bf133a368c04587c480c311940198e5900aa01442e985d1028225442b880e5043e37dc97a927512e2007c07580fb1b8200c402e8e67084a248c74b8e4508b6011405f8da3018e022c480405d9b82087c2e785cd00ba3a5c12084211c6239141828f5c80bb370400f851508ca35a42e885cf08b6017c45e88bf10ca2024219808d1d1a38c42a984a90be500ce02a803308ca018473380631c2605044a881cb043e08f474b8e3100ba3a4c02f88bf10120234035c9711b81017602e94b280c700cc03080631ccd017607381450a32072c616821f047a3a5c722805d1c610186121810080b314f40288083011d00ce74780611c2600cc74985b100b1018e1f68e83053e018a02cc05501062a8a019c0611c2601647338e8f028a119c0198e9719d6018e0d28da280670514069805500a2174c2e8823308b200cc718823d009e293406f8da31b0201040179379010a03c43e280eb024500ce1198055006603c45a68d1b1bee37040a3808c80c30164733805500c23a4c233838d00d6044474b8b53047a3914718928b00bb00cc2e785cd00ba03c40e2886c80c3038c0a080591cce3a3c2e985cf00c230b40278e45043e091474b805f265622f2030c457028201542e885cf08d2117474b8e8d00be531c45e40599322015602c8e4500c6050c1a88e8300c23a2402a821f044e088c74b8e590352038c06d8e130346368a02ac0d91b8200c40308e8900c6)) (q (ReplayFast.packedGroup 6 0x15d40838960825715d4083812b17a234640d187b11a4d04ae1708107035d037e2ba8107007a438c1df818f0312306417081af0aea041c0958849227e31a434880df0822460465540df8aea041c0958847105e00f439a80890af6472c603863b03c60bec69c80df22b6156c8f081451b26363a095d1d915ba2ebc46b8d2681bf093439a8849108e208c417826f23c20fc461840cb941215b200cc01909fa07e204bc2ef017a060c0b880cb0255015e2c38aa28073080c21785810afa037c2ba820f0072037c02b80890aea025c6888ac518d218a4265921f248e221c32a88b11059025e2bd82150f81015e2ba87b118da345459c8d27078a1d140fb8c1d0ef6015a01cc0df0a2a02242ba857b03ea07cc10886950e0a025c5978b0d03e2154401c42118a2a15d446b81110e2a2ccc1c78d8f0a86118484041f381be07ca107c2ff007907d606f8575022200f459c4111878a009a06fc575041e349c0fa820f042215f410c85750e6a13bc17082ff0ef60224562821d0d6e044468c85cf097e436c4238baf01be553210ec57518d20224562862911ae085c5d7421985c202242ba82190aea349a10cc7b1158a06be0d78628842315f428a820f042202242ba857b0a7e2b14693871518d215443d883c50c52132c16183592332416210bc24d0586466c378884903c622c489786150d99084634d897d0e29083e28a857b0a86083c8718189038636aa107c57506d6145410741f58a2a15d40fa8207077e438c1b5820f8aea15ec1c24207820e1a6c2ba8c1d15fe0dac4be41f58aea3064b128d2680af1c942a184ef243e206c02b888905ba07d20fbc7250a860f1417784ef243e015c44481f583c623d4934832883e70bfc2ba803c826f32e409b83ed07e241520f8c5750af63d4c29541eb8b1a161c66c41118e6e1a6c08841e9945a28920f3c3cf07a6004c5b041e187a60f5c5dd41df93421ef20e8c605169106d616481690369072e397910512121f542c888ef1725046605e925d0232558a0e2c6c101a906be19e91c306f906ae1b9878682230da46388610820f15ec551810705fe15ec08883c30af60bfc8ad8f530386085480d4111820e08540e1837f0af63fec9438f532101041e0e1811105fe15ec1df8f53020e4a1c1bf83c320dd041e2bd8f5305fe0dfc083411181120442083c57b020e3fc2088c5930b0e15d43524107a2b64002037c15b079e283201ec03d00de30646098107183a15ec1bf81ab01121a543d886b7151a04440f5902d1ea6456c81c41078af630441bf874101122a34948939117ee18549ad8605050a01b4417883310aa23dc1fa85ad217d01be2bd82a70af62a8c862857707ca15ec1c78d8f077e0224461806f026e15f4198819080df0efc04488c30af653b497c92dd29ea050201ec10700de079c30a803d038a4d6c0d78d190346349a0e2c2e11b1e2ebc036943923b106be30a852126b60a3c68c403d820e01bc0f38615131207ac34583992ab61cecb0a86190bee0f3415e81ad007a2eb49ad8d16835b583456b406f873201ba083c3990af6041a037c06f165d06ae60c8aff1826305c39d80891519025e959842b2a46025a0d4cced1a0a085c4ae41a387a21392083c06f04c602241bf83cf157a070c2fb83f515922154450923515820cfc598406f982634440378d0105ce06a2037cd1118260f3c03792f10f6e34546878107115602240d1406f9826344499e917f00de235c68a41a9811222ba0d1cac31b2a2b120cec473195a167c66841918c7e46648c783e50cce2c220c6cfff23323fb20c3c5bf0b6e020a0bfc5712916020a0b6c7610ba905461788a5703ea0ca411c81de828f0edc0b6812a82831afc8964139abf6155209bccb920ce0fbc8264135825e3c540d28fb4825f06c40cd8f1e82570bbc37d41298c522a541a38a7e82471494298411d81ea0a8468d411583ee1542088d3ab21ba1ba2080c1a11dbd03be2c38c6881c309f463440bf96d215a2037c06f175202fc99d8bb480df01bc0708bc680df01bc5e080ef173a33cc2c38bb4817f03bc5ce806f178233cc05f8bc681df16345da85990ade2ea2037c0ef176a03840518bc302022f1439180e1178e1b0492b8bbf0c7a187467788af00de043e1e0802680df2f0c578838f00dd0406077857b176903be0708bc702022f145e180ef115e043cb128b6a821f070c2d4837d10b215f43e98b7d1ea6132c2d940ef81de04060708bc7117616a4360897681e31f0401340ef81122f12070c0bf0b3e2ea205fc5930ade2ed204fc5af0b563d8204ec6cf0dae11fa002c0050002172451a8aa28137013c19d8dc4801f04ac0704005800a0bbc0008cc707621bbc0bb832b139e003a002c00505de0974949400585de4984002957c801f53dca68400585de0cacae7829f1a89000601380050db20004007888106a6334c00ad2030b05003e2dd96230f7a15f466f9623054a1ef2002c6df0da2588c17785c70306003c195400180020bbc12e825907610006177825d0762442c05f8015017a1e0c00084db000a15642b38d87013a14cc27d86732181001612e800109be136c9f382ef076205a42bf4001817e0bbc000809b000a027c19481df2b5e091c6f4409f8002026c00282ef04ba0ec405f951f0d724f9c17783b1017a027c4ed82b501de05a4080409ba7ce0bbc12e83b1017e) (q (ReplayFast.packedGroup 6 0x19c564806d016b0eec052c1df0117028c013406d831e1cbc60e806d0492194432b808b1a464d7c4828903121222c445087d51a4e35e41bf8a9b1a3a06b48cf861507961dcc1fa851d0a7a06f40ac8d0a81171b0460e806d049e194417080671592063c3978a13142e349c1bf949d1206242441787d5277a0c240f180a5016a31b4045878f07ea034411481330596188c413880b083207ba045cc1d00da019c5648d27031e1944a4e890306fe0b846bc865b045e0f2c8088b8b2be101b660e818f0e5e15ac4f2854712121e22033c25111fa139c0338c7f1839019e1288903105e09940458bb305be0dcc0368d1500ce0582045d4f70776086c68e83b7167209540c78ac9011620bc4784255831e34547558d26811753dc1db8b390776019c0454161831e348c564872f17660dcc5cf408b831e348c56482c31a4e11d468e821b02c1019e564818f0d26349c54189031142022c033816185fe15da033c6930b064b94aff95d302ca058468e80670e86101496692ea81172b240c78d271506240c450837f0e5e0bfc0f182fb01160c1c5d986fd25d6185435c85832392480c11a86e684a343340c7424b8312009a0abc1571a4d077e1158026809706dc02540038006077a0cec003033908260018208848b000c145424180062e3211dc003077108e60018376846f000c1bd423580064b82119c0032b1908be00191f48457000c3de42278006355a112c00316e108860018c9e843f000c666421d800633ea10cc0031a7d085e0018d08842b000c606421180063492107c0031835081e0018cda8407000c6a3420180062f620fcc003184d07de0018ce683eb000c63a41f3800632da0f8c003199107960018cd0838b000c64941af80062b920d1c003127106460018cac831f000c694418d800634820b5c0030791058e001857e827f000c626412b800631aa088c003158d04160018aba8203000c55840ff80062b4207ec003152d03d6001873c81b301140218cbd03363e0a069cb590336040204cc0cd236d01765d381670ace09e201fc0030156044c5f380ff00ba04140c980f5027e0d4c884810701a601641d6871d03a600fc06c8367134a05ac07e82010d260ab201fc6b906aa0c6c01f809904be1e2c15941078f66069c0d98fbe807f22e401f8276820b4d0c089405d8226017405540ff822602aca05805d92e2017206ac00301a9039624e814c81bf1634551856f01be1d1406d82e10eea13bc39a80ff01ca037c3a280db05c213bc9ae8163120623f432d88a109ce0e7cad281d10b2e566a072c0df068e15043a2858d1546036c277851525e2039406d873509de037c3a282e10eea03fe3258f5481cb495c170935d02c623f432d85cf1d92139c1cf8461079645ac5e440df8b1a2a8c06d84ef0e6a037c97892570ea613bc5e585cf0e9e058c34685791701037e06d82e109de1cd406f8bd70e960f7437c40df81b613bc39a875281b71c5406f834715d2036c2d18aea81bf036c57e85a315f5036e00187150e4e036c7a980df160a521c57340df8e2a036c55183470b222ba206dc71501be036c070c75925e21eaa06fc59f15da15bc15340db960e0d1c57b40c7818e29e42b78a7714e6036c2cd8a8481b7031c53c856f14ee036c2cc8a7481b7031c53c80cba5e2464a063c59114e5025e00181c481131dfc4b781130e2e1e8c336403d8006031a01cd02f20aa09b477b4003807a00e42bd8aa327d2000c2ba82928007025c0838003011215d410185871589025e04b8003011215d42bd8a670b0e29a204bc6c102220aec01e8003011215d407f8ac4807300f40018039011215ec55a8097156e0d2c55c40978006022401c803d0f621c145328107157100f62bd8aa3007a161401e8003011215d42bd8593157900f600185750112092c56440038afa000a01dc6b3162d000e2bd8aa3057600e42ba803d078a025c0018cd9004e0dac06f4003878a038487180e50256000c2c98206800703841e290e301ca15ec3e08bd1025615d43be8347000631b41ad8b7918ca0e0c8b08531122213b467b400381c20f1487180e50af61f045e88575000600ec68e86b1195d00ee2ba810500331abc6534003849a03841e290e301ca15ec3e08bd102561a6c05e8575000635e43028bab0a4e07948b0888311d6243c32988450e020e7a001c691049a1c9c2bd8f53078a1a6c05e877d0ec214c427d86610032078c001826f1042221406540038ec21a441e28003049a1dec393857b1ea61df415e86b904be036c2fe847f069e11c401d856c825715d4634812b1831039634d85750efa18b41b58c69183218a4348824d0586085c5d7853109f619840f1826f1046215c1be40e1878a15d4070862d01ca004c5ef40e58aea1dec126802706d631a4688862904ce32aa070c5750efa063407284ed0a6203820c6cc1d0b1e2fc2070cd7901c204146c640e58aea0394634812b9a4e041465540e58aea03942c98c6c81cb164c2bd8f530aea34542f0879f0c2a06b204bc039057615ec551803d0aea025c158934d1a4d025e01e8575269a025c06fc59319b9025e2bd83c5012e3d4c17790c5255205dc07281c3200100f62ba803d0e2a2c942c98b390eb20dac3d088d715d900f604485750af6041c01e8cd918d21cdc06f812b18320efc0c78db70c520b0c26581c30322415c4ef818c831f) (ReplayFast.packedGroup 6 0x57c92f4047807e07bc08b403f954615bc023803f0905011e551859f0ade0fda021c15b0cbe0b84328864f074a1e34acc403f81962a8a01cc039031a16740f840398ade08642c881f0802300447fe81bb1e4100d604f8f7b0b5a3d7a019c095048900460d3897a801f1f7c3fb92cb0521002e38e805c800f039c6a740038006002c0ac8006800704dc00383d7004e00fc47980a30005002e0d38007800e34bc7fe40079ffa41540138ef7001604dc003806b0b7616dc19990892116115c09d800f025200e415f82fb03fe41140e680450415003e9859441137601cc0d08fa6800f002c09b800f0b523bdc01385bb09ee16dc84486c10af2422ca208011210a075c0038177010e3f2a008d08908465314014908703fe12d401c8100801f009c09b82870af216ec27b85b71076422c996806303ad002e0059054801b0904551400b85fe3ff409b80d11dee009c0078fa70016003401c902f00220c3c7b984a3021203b2008ce87017a0cbc00880992112114422b844b210a422c8438523072900461978149088e02f404d908d01aa113c22a84ab210e4fec842400d888e08fc00682650066026407180d529a21b7c023400d85fe0c6c7b980ed0fee1fac77b80d1015a029c30d848f010a3f2c79a951f2112435c22c844b211a35cc843400b825a010c0138ef71d0e034405e82ff001a0c6c186800b1ee608c415f822301da423482287f700a21fac06a83a7015a1b7c24790d7080e528a006cef7007240bc114800c801f009c09b80eb00220a1c01c80350252003a01ac143006a0bb4179811e806b111c0a18e87017a0cbc05490890132026c071908d023a00d2054c4570896422c9fc9086802304dc7fe802701d63a1c05e823f06360c34008800b088e02a4039925d01324224074819308ae4bdc845856f0245002e18d8f7302663bdc068800b04ca0032075c1430462088c846904506aa4e5a054c23f088e01cc019809981aa137c36f94ab008f423401ac45b211500ce844845908a2423401990848017002c01340119d0e011c0229087208a12941aa81d92222182c33d400f9ffa009c06882ff026e026401c831b1ee6003c7d3800b008a411401a81928017034417f831b1ee6003c7d38133047e3bdc01780bd133a26ac3ee88110fee1fa408580eb00160044054848f0346422c0eb8033298a4234843937b208a440c1aa81d922222db42f885f48347123c0a18e8708d6534486b83d50bb5026677b80d1034606fc006c02f05fe02643ed8a59001a203c7b981ed063640ba0abc56f02ad098e2b7806684bf0a6c1b242598bf2172212ac189012907ae2b7819c83570b0c0d5418b957e28ac6d34129831607ac09480c70b222aca0f5c18b0252031c569856f0251062e09485a70b2615bc55641298252062c12a8066831704a42cf859d156504a6094818b03d6167455641eb8b0e062a094c18b25e207ac0af88d702521a042ce8a07151107ae679818b03d6166455441eb8b3a062e12c80c7abf657240f780c7031607bc06395c903d613fc0a992c511fa16442738677151107ae2b980c703de070cae4859103d60d14531418b8b1a2a2c12d818a84b357ec063825914ce2b1412f8abd25e2462c01e425f86e63dd212cc0c72c462a341a38ac484ab169c5554251800a051c95442478b4e310a117c79d0505087616c918683df15bc55141eb80262a1a091c0bd093e048c2a841d182a613fa0d6d0cd0e2905e60bc818b83d62e8c0d681530316302c10e81ef1572074406a86b708260f2c85841ef843a1cc40e880d503d62e8c0d6877f03de1c5424b95810102121a0f7c1ad02a6062cb0e8c0a83d706b40a9818b18160874398867683a3062c60588d717460b940d68153043a1cb41e691e4835b06b4978847d0b2232720d6c18b1816087401381ad07822ae41e788d717460b9459e41ad8e2a062c605821d11ae2e8c1c7810311520d120c5c1ad03d6062a0d6c18b02d206b40e183e52c464b749728ba3071e040c0c48b20835b33f42c9818b88fa057c0bcc17919f90606978915c8037136400d4161848e4a0a0afc0b325e21e820acc1b91f2900161db800481671c4c1f2929c80db01b45ef859d17b501b62b78be10b222f6a033c23500da30740598bb305ca07440c780671672009c1e08b3d159102ce0ac806d00ce2ce401383c11592057c15e86b91a4e058437481ad0d26345430c80b282c3019c59c818f004e0f045648d271506240c450872302be0af417681590c2a02cc68a95ff1a3a1d0c3b5876d0a7a0dc41f8816129aa0cb40c58181159d0586013815900ce2ce405e85fb0642092c61840b380ce2ce40c7802707822b246938a83120a4704391815f057a1a3c0ac85c10bce10440f180b304d631b2059c6b905da1a5c05986ed0926135c071415f82c234740338b3905da349c0ac806d183a019c59c80bd031e1c8c541874309ea240c0f188a103de0dc491a876d02be34520f7c18f0e4601b460e84f503c6019c2498b3882c301b460e824d031e1a3c0338b3905da056446689051206208c450826f03c6124c1b8838b1a4e569420f8cdd1a760b320acc18f00da30740338b391a461a043968053132e009c48283c111622b2446582c31766056468e935b0c2a586c6574159831e019c59c8d2300a6009c1e08ac9058611d4693406d80ce2ce41db80a480cf)))) (q (q (ReplayFast.packedGroup 6 0x1afc0bc8cf10e9900be11580970005003e0af800f030600d400781c7035a4bc40e781710312020438986fb2b5e4bd40174035801e06b497881cf0b7a05c40c480810e26021c37d92f502c200be06386c68047056c0098238802f047408b804e801f06b497880030102020c945800f002e03dc9798d44802f4bc40408083001e06b4945818112de052c14f81f10aad003e0d692f10102020c94592570302003c4b7829f196216d4120400f835a4bc404080832516073c389817d196201e4a68832b018e468c78440038ade57ec0718003002e016455180490efe003c27f8acd018e0e3c334804d0c020abc097400f81c6000c00b80590ae62a8c024800f12de4c3c0928b7f146a180404480c6801f038c001801700b22a8c02483e501c6016401182ab001e11143ab80c0801f049c0718059055603649a180d3005e0a7c64580cd055215cc3bf81c300ea1c7438887a70ac6084c301809d201a034487d884f006a0e3c17f8b4f062e04c4007403583861eb465080c705fe124c5a78321001f003c01a407581c6016414f856923fe017490186410f46180416d80c680b349dc85880ab024e044a026cfc70b5a3ed200bc189002e14040c184f927c21c7402695fb0df5013600183c302a21b1a00bc003154601242b4848b090a02c4a6680171f9e06c479c40178b563f340d88f368007038c00b90b102661ebc0598171154601242b9817b02fa079c00180a70099005e0b88049002e038c3bf80590f4e159c551817d19a60aa41098b4e80b3012400b87a315461a1451a40178272012400b805900ea57ec8604059816e012400b80f901c649dc27c949f07ce047c03e8059091606a490040598092005c07c80e324ee0f9c08f807b016e27b4ae784f90efe0164a4f8759154605240be808f018e15cc3008993015d023e05e808f016a100c0ec40b781c6012400b84f9230627b4551810b0ace2e9c5a74049825a1544a5580b72a6e05140a78049159a47fc4b7404982fa03b40719277019e01241548cd2819f47fc66940b7816e159c3bf812d0aa21d640a080b7028e4a1c27c928f1546084c024817701a2035433a80cf22361e640a8d5fb018d051e2a88567168502de94380e3028205642a884f9295613fc56685cb23fe25bc1d680b72b92099c0b540b782ce064c13380b68283154433c9287168619ac0718551251e52ac0a081ff012a013c0a280e324ee1dfc1578cd282831544071829524ed04b607191830aa1046683381b91f4102d60be8a14814308bc05140818eb604b202ed2030445012e0cc804b1e1a06947cb400180ba558c1dd82570002018caa580d5028e054408c800480030eec0d3805d2ac605941f183bb000213a40b9823e80030eec02e800103fa095c88595630f0653dc054814903a6099c0a89377010252940ae93430c0e00e202ec257077606ec10e80d5014201748ff804880bb06ec05080a900b902be79881a5036e3fc493a8fa0814306d405a8be9014202d42cf81bb077653dc0e980af015205043c18149036a095c10e82610b4a081c8ff848d007210240f740a1816a1d040dd83bb03961c9c8af89031142241489f868d0f0605240e994f708e20284063876d0c2a099c2608498839702d40da8261077653dc2cf8b0d05d62de20ddc3bb034f025c013419f87d20d7c01c41998096069c0dd8f06831f080c2c3818e810b099401e92d90396031c13282c3083e02b4916803d00c60f5c1e98201010a24243ea83fb033e06647d290c11f91072e13282c3083e02b4916803d00c6031c83b829f24ca5972081c0130a0601b206fc09711ad031e13680df018e0f2c0c089270c56163408140df85aa16746c740c785aa09b406380b304d20ba42c88926818f1e6c136823301b60dfc5b780df05c2040c59e80e1018e249c0e58503170109b6acd85a705a909a603180e280733ecc01c40638d82018a00dc01b007100160028038843b087401c425184a200e2133c315007100060008038813b027401c4049809200e205fc0bf007103c636080f0802b005401c4245866a00e2029c6c100a509061518038847f0a3401c42378d82326a118c671007108a6696803884472c4c01c4219919200e2109c5590071082e166803883ff10fc01c41f1873600e20f7ca61007107b659f803883b31e5c01c41d7a44e00e20e9c1d30071073e5fa8038839b234c01c41ad99e600e20d1c21300710686aff8038832f11ec01c418d8d8230da0acc4d50071052624380388287073c01c4141aac200e209dd1c9007104de4858038826745ac01c412da30a00e2091c6350071047631c8038822f18dc01c410b8dbe00e2084c6dd0071040636d803881db1b5c01c40eb8daa00e2074c6d30071039e35c803881c71adc01c40d58d3200e2068c693007102b6360863e81530b4401c40a78dca00e204fc4df0071026e16980388133137401c40958dd600e2046c6e70071021e3778038810b2a0c0d640738e5e262a031c0d52315012e0dc804a80c319e4046405d87ca0502028c19707d1011e08f8060807f0bd42a540398072164c01f8237004d00fe01c8593046e062401c803f008e0a4c0e1817d0ae611e42704047807216442c98cca807f163401cc047154601440af93c7007e2a8c0c084ef00721cb41f3930c807f2a8c0af8181007e30241f385391721014601c84cd1546) (q (ReplayFast.packedGroup 6 0x5140f8855a800b000c0168573045600bc6a2850500022a8c51a8b7f006a15a405f867900ee067c98480050c9207b406340358f021c2c38884f90c8500be001802d0456000401a829f00ba00bc2b484f903d100be0178aa2806b2a8c083802fa346547c6a7402d80062272007c22b00070004007802f006a00b40008003008641ac10840438b0e00d6000800f154500b6000800f154600d4b118043005a1c5201ac0010006164402180351955010e02b8001001e3d4c3919486806b13345fd402d8fa2015a015c04b2942044a009c16b0102064a006c18919c90006000800d0025000600980010b3e0f5c1ef8ad8802700043ce85a70b2606742b781f2801b00041eb83df0b261c7a000c02b001a015c1998063002606042b792f1000202f40168049006a0de402182c3083e02b40c6829f00aa05540b78bd4808704a407e402d801a004c97880268057003400992f1021e0002009c00d009a2a8a006c00d0002004c07883c102520edc46689090faa1524161841f00f62a8c627837d0b424dd2009c00100260f040d340138af2003409482c3001215bc006868100ce11dc3c8890900e21f54029400d801a004c00484c503c9004e009848f0015004e101800d098e0792006c01304060004015800d0f9a0c7a015c02b002715e42b7806700020024006868308ee4aa40a995bf113644fc45884950836089c0fe81af17060792005c57900110006005805707a6000400982e5005a1a04021872f26be133c1b9936100e64934aac8903106e214c15c81bf0382065409482490cae093c41783f300620d0c96891e1057a0b1c022875103c6187c106831919c6204400484c90f9d010e02b833301b500b6005805700260ccc000800d00b2036c02b81ab06e61afc01681c31ed2366c037885502a620e496f8043020a4b3c08840438a5e16440c8402d8d7e03fc016852f042d00b62ce81f28027002c02b83330002004c016856f01c2083c2cc8214805b004c0fc8587009e083a009c0570026002401680431602164457d40438ade2bec2ce8afe805b0f4c397935f06e601cc4818909025220bc3ea82532c81002e000802d00162ffc2ce8262805b00b400584cd04c500b600580010af20032005c00100160034015c573031d002e000854901e2002c1f4802382fa0624083400b8002002c0048023168a30a4021857300cd008e0048573063d002e34080010a9200f40788791120e1f4c0118067154604540e184cb0b6602ec00584f902da2d0c012816701ea122442d802a80471a043c888fd112a161c6144001800200b409480970045014e0d9963c805b018c0298001035e008e0428026801b002401184cb0b5200342a481c329ba092c80b4023801a07ac101400d804653740118061005a01d4230800d012e42aa030c023005a018410b858d040d0186011802d0b32161c0fb4023abf6008c2b78208804715bc011800903020f2c009805705ca018444f85470741018691b8008805b025c8c94009801200b40fa8591027d00b6004809d038a003c031856f0256015c19980e10b320532004c0090ade018404e802d162a01e4036800902d231dc9728b85036a23bc39c8aa6805b01e403687cd0013027403c806d014a0024045809d014601e40368061013a009c04287188013018404e8c6d014a32440578061013a01e40368001154e23341ba8009005902be03c806d013a022e1db808a805b24243ea807900da018404e8b15005a1bd46408b851d56086c643400980c2027403c806d00020dd40de80af001200b6030809d01ce01e4036825d0f06034423f84710abe00b45c240af80f201b404e80a300090296030809d259231da03cc061013a324403c8b1506fe147463b856f099a31b203cc061013a01e455383c1014901e6030809d19220d1c5c28723049a488447e84e7232a31b42ec814d0ade018404e858d18ed01863968061001e000c3c4890311422a8c02b920b01dd0186031806d00ae0ccc03080e101c90186031806d00ae0b941e7868100c2054c470406182c601d405786ad00c601b402b82e506660f3c058872d132e2cf46b5890302520af44178079029a2b3427f8b0f12e6018203cc4ef00f102c62c880af815e018c0368057066615bc070814d0a2e00d2057c06300da015c622825b1895027604e856f0b3e091a04ec59314f9023e6de8192811b04041164089810644843d6408186a6062a03ec22b011901eea7684b280eb15cc03a407983ea1e4c5bd4075805e000c55184cb098e04fc396806301e60b941ec858d0fa2479411b81d10691014607380a900a204da02cc56f0091015e02b802f0ade003c03192f111ae01241124057805e4bc401380cb04a900be551802f0b0e57ec312402f800600bc45d8aa2809f000c031802f020600f2024c04900ae013c2ce85990441013e02b8063009d015e02484cd00ae57ec2d18b9880af00d42668347171201241f38035192a150440e8a3b194d012606580570091013e06f8208809300d41a380492bf62e22024c0cb0b222a8a01ac0350092032c23e40498b0e23b201ac035009a11f201ac063009230640c083cb25e2013c0bc8035004e0f0438a84cf106e235c96f8bae809f012401a806318322b1402781dd08f9013e5628063183200d497888d7175e1cb4465404d812e22ea024c59902f100d610f82110b2a) (ReplayFast.packedGroup 5 0x13c005802f003900b6000800d004a013c0058229000200b410c404f804a0bfc98591a30002002c02782ff001a099c972816b005e0612027c0052a3e16ec000800d25ca002c17f803d83ae00f2023c00500ca129c04740258002011c005804f00aa547c0438051000a15bc00692d925e6009402640558016011c027802f001a0bfc0558055030a0f840b540558002001413385bb03ad013e006829f04bd011e02382c0809300040544047800a011c006856f0b7205c406b829901260132023c00b058200be00280010b7a16fc043400d800a000401782ff018e0e3c005806b010e0914024818902e200341d7805920ed0036002800102e207240e38043053e003404d8bd505fa011c6704049800a000417f838f018e002c017806b010e0914024804f04ce00f2027c005011204d43d680fb053e0eca024c001000a0bfc035802f0016021c063838f02fa05fc669829f023100be00285bd0b6a020a005c00500160174002800b0ade2fa2005c00b00c20012005c00506fe18540178055001500be00280010ade0bfc02d804f0092048c2ce802e80931d0c2ce8048809f001430a80dd001500ce2bc8004802f003c2cf85a7162d003e030804f0b3e061c000805b001e0f5c03682ed1172005c0fd81a30286344434e80331a31005e0078df500c5003e00b812900da061ca7b800e802f0004036818711721c8c02d80d5032e07ec05481cd04a6002434f81430512087413381e3002e1bcc8f38d0c80db013c2cf83c102520edc031800f80b6003c036801980021c8c3a0868f20861ee400c81a121bd003e02d800f00db169c5f8400f8e461d0434790430f72006486f8ca5001e4d6a033c723244223f485c89052382016c03386b300324d6c86f406780b61d0489984f30c0a081458c8c1280c7016c60c8ac50f7232aa02ac72302ea430a007c61504d600242bc800e80331acc00c40398b520012017c03900aa00ba019c26704a6087400b4003800600ca030c00303d50176001815680b7000c03340598006078202bc00303390156001805a80a7000c35a4051800608ea027c0030469013600182828093000c662404580062ffa021c00307d100e60018cae806b000c591402f80063302016c34f0071001e17f803c800b000c002818903bd0016001802d0f0208ac000802f0a0a351400281690aca014408680bd00790016001822b005e35140168aa30ae600145bf814514690016001802d04562a8c00280070ae600bc6a28505000200d42b486690cde010c51a84e300fe4c24324804506c20f8416d8051007901160018b47018d010e001953724f201f2002c003045600bc6a28001000a))) (q (ReplayFast.packedGroup 4 0x33a40cd8f16800705f40bd80030a2a3c047988f210072002c0188c1f1e723cec6d8813c80230044002856f003e1e0c97b8be6803f000400282ff075a15bc006800b0462099c96c92f702d6023a00dc0b900360046089817d0021006e17f804900361e0c0b581a51c2d006e002800d002a0d7c024857905fe0eb42b78013003a007c0d280050002012421d800b05fe2b5400d85c9202a04040748025047a54c40ed802900421962012c0390002010453584bb1549006e000804907960bfc053801b184606c41d4816a80370004002823d2a62076c01480210035007e002800101720bfc1d68579003a003406480c50186000c08d801f163608f40a18bf2803f0004552801f1849000e002856f0005007e08480eb0121004e0028001002a0514009854f0415004e0028015028a003417f92d50242007c2bc9191005601241f095d90025007617f8ef8802b00040028015003a009400682ff231e071c025834f009204ec0b58cd2802b000400a800b04ce001400e8025053e005400682ff053600b40b5856f00be05c497982f906de1d84001c00301420012016c001000a0a5c14f800d05fe1e0c01f808d04b100560028001004a007412182ff013e0264084802d2a3e0054054816b008d00b60008005003a009404c8069014e351200ec005005a) (q (ReplayFast.packedGroup 3 0x60008003009a015c01980090ec2016c396910511fa22540ea859d0089000e001800d00b6167401a400d8b4e0032005c0050006003c38a872d01460f5c005859f0075000600180050002003c00b805280030004013801104a2031c1c7818902fa1922008c04300450036001859f162d002e3468036800f2b6402d4003800200142bc80090ade002c0018007010e003407392d904ce0254068800500ae1cfc094806700c5001e002800105fe003400585bb25b200f2001c003000202a4002800d0b7e4b640034003802a007400682ff00260eb400d801106be0a7c006804905fe000c00f92d902d5007e00285790326) (ReplayFast.packedGroup 1 0x50ade015c01980090d1a002c001800107ae167c0138791076e0f0448289030252470444280070b4e2fc4287841303364e9c3d480191949)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35924 : (runProg 6 (evenMask 217) (s35924,get4 s35924 0) p35924).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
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
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z238 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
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
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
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
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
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
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [2] 0 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4341 := (m.poolC true [26, 47] [1] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4523 := (m.poolC true [38, 44] [2] 0 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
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
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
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
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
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
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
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
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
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
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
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
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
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
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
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
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  intro h15 h30 h32 h42 h47 h64 h78 h87 h96 h103 h106 h110 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u23 := (R u87 Z1129 87)
  have u46 := (R u110 Z2348 110)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s35924 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3430,(R Z7448 u30 30),(R u1 Z4 1)⟩,⟨Z913,Z4622,Z913,Z913⟩,⟨Z1680,Z5551,Z1680,Z1680⟩,⟨Z2623,Z6266,Z2623,Z2623⟩⟩,⟨⟨(R u68 Z174 68),Z3696,(R Z7726 u64 64),(R u68 Z174 68)⟩,⟨Z1117,(R Z5099 u124 124),Z1117,Z1117⟩,⟨(R u53 Z1891 53),Z5697,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2755 53),(R Z6532 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z431 65),Z3875,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1291,Z5333,Z1291,Z1291⟩,⟨(R u121 Z2128 121),Z5817,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2928 57),(R Z6891 u30 30),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u78 Z690 78),Z4350,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1409,(R Z5451 u124 124),Z1409,Z1409⟩,⟨(R u47 Z2402 47),(R Z5989 u30 30),(R u47 Z2402 47),(R u47 Z2402 47)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7173,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3530,Z7510,(R u65 Z29 65)⟩,⟨(R u4 Z973 4),(R Z4664 u124 124),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1750,Z5567,Z1750,Z1750⟩,⟨Z2677,Z6326,Z2677,Z2677⟩⟩,⟨⟨Z228,Z3756,(R Z7790 u64 64),Z228⟩,⟨(R u87 Z1164 87),Z5131,(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨(R u110 Z1952 110),(R Z5724 u103 103),(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨(R u117 Z2787 117),Z6570,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R Z541 u79 79),Z4142,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1331,(R Z5371 u103 103),Z1331,Z1331⟩,⟨(R u47 Z2207 47),Z5833,(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨Z2946,(R Z6936 u30 30),Z2946,Z2946⟩⟩,⟨⟨(R u47 (R u15 Z712 15) 47),Z4393,(R u47 (R u15 Z712 15) 47),(R u47 (R u15 Z712 15) 47)⟩,⟨(R Z1470 u30 30),Z5477,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u47 Z2418 47),Z6058,(R u47 Z2418 47),(R u47 Z2418 47)⟩,⟨(R Z3233 u64 64),(R Z7238 u30 30),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3587,Z7586,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1012 68),Z4705,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1815,(R Z5654 u103 103),Z1815,Z1815⟩,⟨Z2715,Z6402,Z2715,Z2715⟩⟩,⟨⟨Z334,Z3795,Z334,Z334⟩,⟨(R u32 Z1196 32),Z5167,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2030,(R Z5742 u103 103),Z2030,Z2030⟩,⟨Z2859,Z6654,Z2859,Z2859⟩⟩,⟨⟨(R u68 Z577 68),Z4254,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1359,(R Z5400 u124 124),Z1359,Z1359⟩,⟨(R u42 Z2245 42),Z5849,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R u57 Z3000 57),(R Z7015 u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z4506,(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R u78 Z1543 78),Z5495,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2497,(R Z6129 u30 30),Z2497,Z2497⟩,⟨(R (R Z3315 u96 96) u124 124),(R Z7342 u64 64),(R (R Z3315 u96 96) u124 124),(R (R Z3315 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3639,(R Z7666 u64 64),(R u4 Z157 4)⟩,⟨(R u117 Z1067 117),Z5076,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1853 68),Z5680,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2736 53),Z6474,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z373 68),Z3839,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u57 Z1242 57),(R Z5190 u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2077 u103 103),Z5797,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨Z2903,Z6749,Z2903,Z2903⟩⟩,⟨⟨(R u78 Z631 78),Z4309,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1386,Z5419,Z1386,Z1386⟩,⟨(R Z2320 u46 46),(R Z5869 u124 124),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u121 Z3041 121),Z7077,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨Z859,(R (R Z4544 u103 103) u124 124),Z859,Z859⟩,⟨(R u87 Z1590 87),Z5525,(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨Z2575,Z6210,Z2575,Z2575⟩,⟨Z3357,Z7403,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3489,(R Z7460 u64 64),(R u1 Z10 1)⟩,⟨Z917,Z4628,Z917,Z917⟩,⟨(R u65 Z1698 65),Z5555,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2649,Z6294,Z2649,Z2649⟩⟩,⟨⟨(R u1 Z181 1),Z3713,(R Z7735 u30 30),(R u1 Z181 1)⟩,⟨Z1124,(R Z5104 u103 103),Z1124,Z1124⟩,⟨(R u117 Z1914 117),(R Z5702 u124 124),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2759 53),(R Z6537 u30 30),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u42 Z456 42),Z3879,(R u42 Z456 42),(R u42 Z456 42)⟩,⟨(R Z1311 u30 30),(R Z5352 u103 103),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R u42 Z2145 42),Z5821,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u121 Z2932 121),Z6906,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u110 (R u78 Z694 78) 110),(R Z4358 u124 124),(R u110 (R u78 Z694 78) 110),(R u110 (R u78 Z694 78) 110)⟩,⟨Z1422,(R Z5456 u103 103),Z1422,Z1422⟩,⟨(R u47 Z2406 47),Z6002,(R u47 Z2406 47),(R u47 Z2406 47)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7178 u30 30),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3550,Z7517,(R u65 Z33 65)⟩,⟨(R u4 Z982 4),Z4672,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1763 u106 106),Z5571,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2681,(R Z6348 u64 64),Z2681,Z2681⟩⟩,⟨⟨(R Z250 u14 14),Z3763,(R Z7826 u64 64),(R Z250 u14 14)⟩,⟨(R u87 Z1169 87),(R Z5139 u103 103),(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨(R u110 Z1961 110),(R Z5728 u103 103),(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨(R u53 Z2807 53),Z6594,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z546,Z4158,Z546,Z546⟩,⟨Z1336,Z5386,Z1336,Z1336⟩,⟨Z2224,Z5837,Z2224,Z2224⟩,⟨(R u57 Z2950 57),(R Z6945 u64 64),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u15 Z716 15),(R Z4410 u124 124),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1476,Z5482,Z1476,Z1476⟩,⟨Z2454,Z6070,Z2454,Z2454⟩,⟨Z3259,(R (R Z7256 u30 30) u64 64),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3594,(R (R Z7596 u30 30) u64 64),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1023,Z4715,Z1023,Z1023⟩,⟨(R u4 Z1822 4),(R Z5658 u103 103),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2721 53),Z6414,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u4 Z341 4),Z3801,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u32 Z1202 32),Z5171,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2042,(R Z5748 u103 103),Z2042,Z2042⟩,⟨(R Z2881 u64 64),(R Z6685 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4270 u103 103),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1366,Z5404,Z1366,Z1366⟩,⟨(R u42 Z2256 42),(R Z5854 u124 124),(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨(R u57 Z3010 57),(R Z7036 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u78 Z799 78),Z4512,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R Z1548 u96 96),Z5499,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R Z2505 u111 111),Z6142,(R Z2505 u111 111),(R Z2505 u111 111)⟩,⟨Z3321,(R Z7352 u64 64),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3645,(R Z7689 u30 30),(R u68 Z162 68)⟩,⟨Z1079,Z5081,Z1079,Z1079⟩,⟨(R u68 Z1860 68),(R Z5684 u124 124),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2740 117),(R Z6494 u30 30),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z384,Z3856,Z384,Z384⟩,⟨(R u57 Z1253 57),(R Z5316 u103 103),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2081 u103 103),Z5801,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨Z2907,Z6787,Z2907,Z2907⟩⟩,⟨⟨(R u78 Z635 78),Z4322,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1390,Z5424,Z1390,Z1390⟩,⟨(R Z2347 u111 111),(R Z5914 u30 30),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3072,(R Z7118 u30 30),Z3072,Z3072⟩⟩,⟨⟨Z879,(R Z4552 u103 103),Z879,Z879⟩,⟨(R (R Z1602 u79 79) u96 96),(R Z5529 u124 124),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2585,(R Z6232 u64 64),Z2585,Z2585⟩,⟨Z3375,Z7421,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3498,(R Z7473 u64 64),(R u1 Z15 1)⟩,⟨(R Z942 u23 23),Z4644,(R Z942 u23 23),(R Z942 u23 23)⟩,⟨Z1712,Z5559,Z1712,Z1712⟩,⟨Z2662,Z6306,Z2662,Z2662⟩⟩,⟨⟨(R u65 Z207 65),Z3730,(R Z7743 u30 30),(R u65 Z207 65)⟩,⟨Z1128,Z5109,Z1128,Z1128⟩,⟨Z1937,(R Z5706 u124 124),Z1937,Z1937⟩,⟨(R u53 Z2763 53),(R Z6546 u30 30),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z490 u106 106),Z3883,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1319,Z5357,Z1319,Z1319⟩,⟨(R (R u42 Z2161 42) u46 46),(R Z5825 u124 124),(R (R u42 Z2161 42) u46 46),(R (R u42 Z2161 42) u46 46)⟩,⟨(R u121 Z2937 121),(R Z6916 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u110 (R u78 Z698 78) 110),Z4365,(R u110 (R u78 Z698 78) 110),(R u110 (R u78 Z698 78) 110)⟩,⟨(R (R Z1443 u96 96) u124 124),(R Z5460 u103 103),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨(R u47 (R u15 Z2410 15) 47),(R Z6026 u64 64),(R u47 (R u15 Z2410 15) 47),(R u47 (R u15 Z2410 15) 47)⟩,⟨(R (R (R Z3184 u30 30) u46 46) u64 64),Z7190,(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R (R Z3184 u30 30) u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3568,(R (R Z7530 u30 30) u64 64),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z989 4),(R Z4683 u124 124),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1787,Z5579,Z1787,Z1787⟩,⟨Z2690,(R Z6361 u30 30),Z2690,Z2690⟩⟩,⟨⟨(R u78 Z268 78),Z3778,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R u87 Z1176 87),(R Z5146 u103 103),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R u110 Z1970 110),(R Z5732 u103 103),(R u110 Z1970 110),(R u110 Z1970 110)⟩,⟨(R u53 Z2818 53),Z6606,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z555 4),Z4175,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1340,Z5392,Z1340,Z1340⟩,⟨(R Z2236 u111 111),Z5841,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u57 (R u42 Z2954 42) 57),(R Z6982 u30 30),(R u57 (R u42 Z2954 42) 57),(R u57 (R u42 Z2954 42) 57)⟩⟩,⟨⟨(R u47 (R u15 Z720 15) 47),Z4418,(R u47 (R u15 Z720 15) 47),(R u47 (R u15 Z720 15) 47)⟩,⟨Z1498,Z5486,Z1498,Z1498⟩,⟨Z2472,Z6094,Z2472,Z2472⟩,⟨Z3292,(R Z7292 u64 64),Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3614,Z7641,(R u4 Z145 4)⟩,⟨(R Z1044 u23 23),(R Z4721 u124 124),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R u4 Z1831 4),Z5672,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2725 53),Z6430,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z351 4),Z3826,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u87 Z1212 87),Z5176,(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z2053,(R Z5752 u103 103),Z2053,Z2053⟩,⟨Z2893,(R Z6712 u64 64),Z2893,Z2893⟩⟩,⟨⟨(R u68 Z592 68),Z4294,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1373,(R Z5409 u124 124),Z1373,Z1373⟩,⟨(R (R Z2289 u106 106) u124 124),Z5859,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R u57 Z3014 57),Z7053,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u1 Z817 1),(R Z4523 u103 103),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u32 Z1557 32),Z5504,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6166 u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3331,(R (R Z7361 u30 30) u64 64),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3671,(R Z7695 u30 30),(R u68 Z166 68)⟩,⟨(R Z1100 u30 30),Z5088,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1871,Z5689,Z1871,Z1871⟩,⟨(R u117 Z2745 117),Z6506,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u1 Z398 1),Z3861,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1270 121),Z5321,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 (R u42 Z2089 42) 57),(R Z5808 u124 124),(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨Z2911,(R Z6829 u30 30),Z2911,Z2911⟩⟩,⟨⟨(R u110 (R u78 Z682 78) 110),Z4335,(R u110 (R u78 Z682 78) 110),(R u110 (R u78 Z682 78) 110)⟩,⟨Z1394,Z5429,Z1394,Z1394⟩,⟨(R u110 Z2382 110),Z5962,(R u110 Z2382 110),(R u110 Z2382 110)⟩,⟨Z3076,(R Z7127 u64 64),Z3076,Z3076⟩⟩,⟨⟨Z888,Z4600,Z888,Z888⟩,⟨(R u32 Z1623 32),(R Z5534 u103 103),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2605,Z6242,Z2605,Z2605⟩,⟨Z3412,(R Z7434 u30 30),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3506,Z7481,(R u65 Z24 65)⟩,⟨Z958,Z4648,Z958,Z958⟩,⟨(R u42 Z1726 42),(R Z5563 u124 124),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨Z2668,Z6314,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z214 65),Z3737,(R (R Z7758 u30 30) u64 64),(R u65 Z214 65)⟩,⟨(R u87 Z1160 87),Z5114,(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨(R Z1948 u46 46),(R Z5720 u103 103),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2783 117),(R Z6562 u30 30),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z523,Z4130,Z523,Z523⟩,⟨Z1327,(R Z5366 u103 103),Z1327,Z1327⟩,⟨(R u47 Z2194 47),(R Z5829 u124 124),(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨(R u121 Z2942 121),Z6923,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u15 Z708 15),Z4374,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1447,Z5473,Z1447,Z1447⟩,⟨(R u47 (R u15 Z2414 15) 47),Z6042,(R u47 (R u15 Z2414 15) 47),(R u47 (R u15 Z2414 15) 47)⟩,⟨(R u110 Z3200 110),Z7197,(R u110 Z3200 110),(R u110 Z3200 110)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3575,(R Z7560 u64 64),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1004 68),Z4690,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1799,Z5583,Z1799,Z1799⟩,⟨Z2699,Z6378,Z2699,Z2699⟩⟩,⟨⟨Z281,Z3784,Z281,Z281⟩,⟨(R u87 Z1180 87),(R Z5162 u124 124),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u47 Z1985 47),(R Z5737 u103 103),(R u47 Z1985 47),(R u47 Z1985 47)⟩,⟨(R u117 (R u87 Z2836 87) 117),Z6630,(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩⟩,⟨⟨(R u4 Z563 4),Z4183,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1348,Z5396,Z1348,Z1348⟩,⟨(R Z2240 u111 111),Z5845,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u121 Z2979 121),(R Z6996 u30 30),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u47 (R u15 Z724 15) 47),Z4488,(R u47 (R u15 Z724 15) 47),(R u47 (R u15 Z724 15) 47)⟩,⟨Z1533,(R Z5491 u124 124),Z1533,Z1533⟩,⟨(R u110 Z2493 110),Z6110,(R u110 Z2493 110),(R u110 Z2493 110)⟩,⟨(R Z3311 u124 124),Z7298,(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3618,(R Z7647 u30 30),(R u4 Z153 4)⟩,⟨(R u117 Z1059 117),(R Z4726 u124 124),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u4 Z1837 4),Z5676,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2731 53),(R Z6453 u30 30),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u68 Z365 68),Z3831,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1224,(R Z5184 u124 124),Z1224,Z1224⟩,⟨Z2070,(R Z5793 u124 124),Z2070,Z2070⟩,⟨Z2899,Z6733,Z2899,Z2899⟩⟩,⟨⟨(R u15 Z614 15),(R Z4302 u124 124),(R u15 Z614 15),(R u15 Z614 15)⟩,⟨Z1377,Z5414,Z1377,Z1377⟩,⟨(R Z2293 u124 124),(R Z5863 u124 124),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R u121 Z3037 121),Z7071,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4536 u103 103),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u15 Z1565 15),Z5508,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6193 u30 30),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3351,(R Z7387 u64 64),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3689,Z7707,(R u68 Z170 68)⟩,⟨Z1113,Z5095,Z1113,Z1113⟩,⟨(R u53 Z1881 53),Z5693,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u117 Z2751 117),Z6526,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z424 65),Z3866,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1277 121),Z5328,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2121 121),Z5813,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2920 57),(R Z6840 u30 30),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u78 Z686 78),Z4340,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u32 Z1401 32),Z5446,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u110 (R u78 Z2389 78) 110),Z5978,(R u110 (R u78 Z2389 78) 110),(R u110 (R u78 Z2389 78) 110)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7144 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z899,(R Z4612 u124 124),Z899,Z899⟩,⟨(R (R u32 Z1631 32) u64 64),(R Z5538 u103 103),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2609,(R Z6254 u30 30),Z2609,Z2609⟩,⟨Z3418,Z7442,Z3418,Z3418⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3477,(R (R Z7452 u30 30) u64 64),(R u1 Z6 1)⟩,⟨Z914,Z4623,Z914,Z914⟩,⟨(R u65 Z1689 65),Z5552,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2634,Z6270,Z2634,Z2634⟩⟩,⟨⟨Z175,Z3707,(R Z7732 u64 64),Z175⟩,⟨Z1119,Z5100,Z1119,Z1119⟩,⟨(R u117 Z1903 117),Z5698,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2756 53),(R Z6533 u30 30),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z436,Z3876,Z436,Z436⟩,⟨Z1296,(R Z5337 u124 124),Z1296,Z1296⟩,⟨(R Z2131 u106 106),Z5818,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z2929 57),(R Z6900 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u110 (R u78 Z691 78) 110),Z4352,(R u110 (R u78 Z691 78) 110),(R u110 (R u78 Z691 78) 110)⟩,⟨(R u32 Z1412 32),Z5452,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u47 Z2403 47),(R Z5990 u30 30),(R u47 Z2403 47),(R u47 Z2403 47)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7175,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3531,(R Z7512 u30 30),(R u65 Z30 65)⟩,⟨(R u4 Z976 4),Z4669,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1760 u106 106),Z5568,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2678,Z6330,Z2678,Z2678⟩⟩,⟨⟨Z238,Z3760,(R Z7807 u64 64),Z238⟩,⟨(R u87 Z1165 87),Z5132,(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨(R u110 Z1955 110),(R Z5725 u103 103),(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨(R u117 Z2788 117),Z6577,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z543,(R Z4146 u103 103),Z543,Z543⟩,⟨Z1332,(R Z5372 u103 103),Z1332,Z1332⟩,⟨Z2217,Z5834,Z2217,Z2217⟩,⟨(R u57 Z2947 57),Z6937,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u15 Z713 15),Z4398,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R Z1471 u30 30),(R Z5478 u124 124),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u47 (R u15 Z2419 15) 47),(R Z6061 u30 30),(R u47 (R u15 Z2419 15) 47),(R u47 (R u15 Z2419 15) 47)⟩,⟨Z3244,Z7243,Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3589,(R Z7587 u64 64),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1013 68),Z4706,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z1816 u103 103),(R Z5655 u103 103),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R Z2716 u124 124),Z6406,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u4 Z335 4),Z3797,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u32 Z1197 32),Z5168,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2032,(R Z5745 u103 103),Z2032,Z2032⟩,⟨Z2869,Z6666,Z2869,Z2869⟩⟩,⟨⟨(R u68 Z580 68),Z4256,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1362,Z5401,Z1362,Z1362⟩,⟨Z2248,(R Z5850 u124 124),Z2248,Z2248⟩,⟨(R u57 Z3001 57),(R Z7021 u64 64),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),Z4509,(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨Z1544,(R Z5496 u124 124),Z1544,Z1544⟩,⟨Z2498,(R Z6130 u30 30),Z2498,Z2498⟩,⟨(R (R Z3316 u96 96) u124 124),(R Z7343 u30 30),(R (R Z3316 u96 96) u124 124),(R (R Z3316 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3641,(R Z7677 u64 64),(R u4 Z158 4)⟩,⟨(R u117 Z1069 117),(R Z5077 u103 103),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u68 Z1854 68),Z5681,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2737 117),Z6486,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z377 68),Z3840,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u57 Z1244 57),(R Z5191 u124 124),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2078 u103 103),Z5798,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨Z2904,Z6764,Z2904,Z2904⟩⟩,⟨⟨(R u78 Z632 78),Z4310,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1387,(R Z5420 u103 103),Z1387,Z1387⟩,⟨(R u110 Z2326 110),(R Z5870 u124 124),(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨Z3060,(R Z7081 u64 64),Z3060,Z3060⟩⟩,⟨⟨Z864,(R Z4548 u103 103),Z864,Z864⟩,⟨Z1592,Z5526,Z1592,Z1592⟩,⟨Z2576,Z6214,Z2576,Z2576⟩,⟨Z3359,Z7405,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3491,(R Z7467 u64 64),(R u1 Z12 1)⟩,⟨(R Z938 u23 23),Z4632,(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R u65 Z1700 65),(R Z5556 u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2659,Z6298,Z2659,Z2659⟩⟩,⟨⟨(R u1 Z186 1),Z3725,(R Z7736 u30 30),(R u1 Z186 1)⟩,⟨Z1125,Z5106,Z1125,Z1125⟩,⟨(R u117 Z1917 117),Z5703,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2760 53),(R Z6538 u30 30),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R Z461 u14 14),Z3880,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R Z1313 u30 30),Z5354,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R u42 Z2151 42),Z5822,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u121 Z2933 121),(R Z6907 u30 30),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u78 Z695 78),(R Z4359 u124 124),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1423,(R Z5457 u103 103),Z1423,Z1423⟩,⟨(R u47 Z2407 47),Z6006,(R u47 Z2407 47),(R u47 Z2407 47)⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),Z7179,(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3563,Z7520,(R u65 Z34 65)⟩,⟨(R u4 Z984 4),Z4674,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1764 u106 106),(R Z5574 u124 124),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2683,Z6350,Z2683,Z2683⟩⟩,⟨⟨Z251,Z3764,(R Z7836 u64 64),Z251⟩,⟨(R u87 Z1172 87),(R Z5140 u103 103),(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z1963,(R (R Z5729 u103 103) u124 124),Z1963,Z1963⟩,⟨(R u53 Z2808 53),(R Z6598 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z548 4),Z4166,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1337,(R Z5387 u124 124),Z1337,Z1337⟩,⟨Z2225,Z5838,Z2225,Z2225⟩,⟨(R u57 Z2951 57),(R Z6961 u30 30),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u15 Z717 15),Z4414,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1485,Z5483,Z1485,Z1485⟩,⟨(R u47 Z2459 47),Z6074,(R u47 Z2459 47),(R u47 Z2459 47)⟩,⟨(R Z3260 u111 111),(R Z7277 u64 64),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3595,(R Z7622 u64 64),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1030 53),Z4716,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u4 Z1825 4),(R (R Z5660 u103 103) u124 124),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2722 53),Z6418,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u4 Z345 4),Z3806,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1205 u23 23),Z5172,(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨Z2044,(R Z5749 u103 103),Z2044,Z2044⟩,⟨(R Z2883 u64 64),(R Z6686 u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z587 68),Z4278,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1368,(R Z5405 u124 124),Z1368,Z1368⟩,⟨(R u42 Z2258 42),Z5856,(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨(R u57 Z3011 57),Z7038,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R Z4520 u103 103),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1553,(R Z5500 u124 124),Z1553,Z1553⟩,⟨Z2507,Z6146,Z2507,Z2507⟩,⟨Z3323,(R Z7353 u30 30),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3647,(R Z7690 u30 30),(R u68 Z163 68)⟩,⟨Z1082,(R Z5085 u124 124),Z1082,Z1082⟩,⟨(R u68 Z1862 68),Z5685,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2741 117),Z6498,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z387,Z3858,Z387,Z387⟩,⟨(R u57 Z1254 57),Z5318,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2082,(R Z5804 u124 124),Z2082,Z2082⟩,⟨Z2908,(R Z6792 u64 64),Z2908,Z2908⟩⟩,⟨⟨(R Z651 u79 79),(R Z4326 u103 103),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1391,Z5425,Z1391,Z1391⟩,⟨(R u110 Z2376 110),Z5923,(R u110 Z2376 110),(R u110 Z2376 110)⟩,⟨(R Z3073 u64 64),Z7120,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z882,Z4592,Z882,Z882⟩,⟨(R u32 Z1611 32),Z5530,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2599,Z6234,Z2599,Z2599⟩,⟨Z3376,(R Z7422 u64 64),Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3500,Z7474,(R u1 Z18 1)⟩,⟨(R u87 Z948 87),Z4645,(R u87 Z948 87),(R u87 Z948 87)⟩,⟨(R u42 Z1717 42),Z5560,(R u42 Z1717 42),(R u42 Z1717 42)⟩,⟨Z2665,(R Z6309 u30 30),Z2665,Z2665⟩⟩,⟨⟨(R u65 Z208 65),Z3732,(R (R Z7747 u30 30) u64 64),(R u65 Z208 65)⟩,⟨(R u87 Z1156 87),Z5110,(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨Z1943,Z5707,Z1943,Z1943⟩,⟨(R u117 Z2780 117),(R Z6549 u30 30),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z493,Z3884,Z493,Z493⟩,⟨Z1322,(R Z5360 u124 124),Z1322,Z1322⟩,⟨(R (R u42 Z2162 42) u46 46),Z5826,(R (R u42 Z2162 42) u46 46),(R (R u42 Z2162 42) u46 46)⟩,⟨(R u121 Z2938 121),Z6917,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u78 Z699 78),Z4366,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R Z1444 u124 124),(R (R Z5461 u103 103) u124 124),(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨(R u47 (R u15 Z2411 15) 47),Z6030,(R u47 (R u15 Z2411 15) 47),(R u47 (R u15 Z2411 15) 47)⟩,⟨(R u110 Z3196 110),Z7191,(R u110 Z3196 110),(R u110 Z3196 110)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3570,(R Z7538 u64 64),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z990 4),(R Z4684 u124 124),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1789,Z5580,Z1789,Z1789⟩,⟨Z2691,(R Z6362 u30 30),Z2691,Z2691⟩⟩,⟨⟨(R u78 Z269 78),Z3780,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R u87 Z1177 87),(R Z5147 u103 103),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1973,(R Z5734 u103 103),Z1973,Z1973⟩,⟨(R u53 Z2820 53),Z6610,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z557 4),Z4176,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1341,Z5393,Z1341,Z1341⟩,⟨(R Z2237 u111 111),Z5842,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u57 Z2955 57),(R Z6991 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u47 (R u15 Z721 15) 47),Z4419,(R u47 (R u15 Z721 15) 47),(R u47 (R u15 Z721 15) 47)⟩,⟨Z1499,Z5487,Z1499,Z1499⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6098 u64 64),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3293,Z7295,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3615,(R Z7642 u64 64),(R u4 Z146 4)⟩,⟨(R u117 (R u87 Z1053 87) 117),(R Z4722 u124 124),(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨(R u4 Z1833 4),Z5673,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2726 53),Z6442,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u4 Z352 4),Z3827,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u87 Z1215 87),Z5177,(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨Z2055,Z5789,Z2055,Z2055⟩,⟨Z2894,Z6716,Z2894,Z2894⟩⟩,⟨⟨Z599,Z4296,Z599,Z599⟩,⟨Z1374,Z5411,Z1374,Z1374⟩,⟨(R Z2290 u106 106),(R Z5860 u124 124),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u57 Z3015 57),Z7060,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u1 Z819 1),(R Z4524 u103 103),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u32 (R u15 Z1559 15) 32),Z5505,(R u32 (R u15 Z1559 15) 32),(R u32 (R u15 Z1559 15) 32)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6174,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3337,Z7364,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3675,(R (R Z7696 u30 30) u64 64),(R u68 Z167 68)⟩,⟨(R Z1101 u30 30),(R Z5091 u103 103),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u53 Z1874 53),(R Z5690 u124 124),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2747 117),Z6510,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u1 Z404 1),Z3862,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u121 Z1271 121),(R Z5324 u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 (R u42 Z2091 42) 57),Z5809,(R u57 (R u42 Z2091 42) 57),(R u57 (R u42 Z2091 42) 57)⟩,⟨(R u57 Z2914 57),Z6831,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u78 Z683 78),Z4337,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u32 Z1395 32),Z5430,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u110 (R u78 Z2383 78) 110),Z5966,(R u110 (R u78 Z2383 78) 110),(R u110 (R u78 Z2383 78) 110)⟩,⟨(R Z3078 u64 64),(R Z7128 u30 30),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z892,Z4604,Z892,Z892⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R Z5535 u103 103),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨Z2606,Z6246,Z2606,Z2606⟩,⟨Z3413,Z7435,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3517,(R Z7482 u64 64),(R u65 Z25 65)⟩,⟨(R u87 Z961 87),Z4658,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R u42 Z1729 42),Z5564,(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨Z2669,Z6316,Z2669,Z2669⟩⟩,⟨⟨(R u65 Z218 65),Z3738,(R (R Z7762 u30 30) u64 64),(R u65 Z218 65)⟩,⟨(R u87 Z1161 87),(R Z5127 u103 103),(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨(R Z1949 u46 46),(R Z5721 u103 103),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2784 117),(R (R Z6565 u30 30) u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z529,Z4132,Z529,Z529⟩,⟨Z1328,(R Z5367 u103 103),Z1328,Z1328⟩,⟨(R u47 Z2195 47),Z5830,(R u47 Z2195 47),(R u47 Z2195 47)⟩,⟨(R u121 Z2943 121),(R Z6931 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u47 (R u15 Z709 15) 47),(R Z4380 u103 103),(R u47 (R u15 Z709 15) 47),(R u47 (R u15 Z709 15) 47)⟩,⟨Z1459,Z5474,Z1459,Z1459⟩,⟨(R u47 Z2415 47),Z6046,(R u47 Z2415 47),(R u47 Z2415 47)⟩,⟨Z3206,(R Z7201 u64 64),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3579,Z7567,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1006 68),Z4691,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1805,(R Z5584 u124 124),Z1805,Z1805⟩,⟨Z2704,Z6382,Z2704,Z2704⟩⟩,⟨⟨(R Z304 u23 23),Z3789,(R Z304 u23 23),(R Z304 u23 23)⟩,⟨(R u87 Z1181 87),Z5163,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u47 Z1986 47),(R Z5738 u103 103),(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R u117 Z2843 117),Z6634,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z564 4),Z4184,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1349,Z5397,Z1349,Z1349⟩,⟨(R Z2241 u111 111),Z5846,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u121 Z2981 121),(R Z6999 u30 30),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u47 (R u15 Z725 15) 47),Z4490,(R u47 (R u15 Z725 15) 47),(R u47 (R u15 Z725 15) 47)⟩,⟨(R u78 Z1534 78),Z5492,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R u110 Z2494 110),Z6114,(R u110 Z2494 110),(R u110 Z2494 110)⟩,⟨(R (R Z3312 u96 96) u124 124),Z7299,(R (R Z3312 u96 96) u124 124),(R (R Z3312 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3619,(R (R Z7651 u30 30) u64 64),(R u4 Z154 4)⟩,⟨(R u117 (R u87 Z1062 87) 117),(R Z4727 u124 124),(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨(R u4 Z1838 4),(R Z5677 u124 124),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2732 53),(R Z6454 u30 30),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3833,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1234 u96 96),Z5186,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2072,Z5794,Z2072,Z2072⟩,⟨Z2900,Z6737,Z2900,Z2900⟩⟩,⟨⟨(R u15 Z615 15),(R Z4303 u124 124),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1379,(R Z5415 u124 124),Z1379,Z1379⟩,⟨(R (R Z2294 u106 106) u124 124),Z5865,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨(R u121 Z3038 121),(R Z7072 u30 30),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4538 u103 103),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1566,(R Z5521 u103 103),Z1566,Z1566⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6194 u30 30),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3352,(R Z7391 u64 64),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3690,(R Z7711 u64 64),(R u68 Z171 68)⟩,⟨Z1114,Z5096,Z1114,Z1114⟩,⟨(R u53 Z1883 53),Z5694,(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u117 Z2752 117),(R Z6529 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z427 65),Z3868,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1279 121),(R Z5329 u103 103),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2123 121),(R Z5814 u124 124),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2921 57),(R (R Z6847 u30 30) u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u110 (R u78 Z687 78) 110),Z4341,(R u110 (R u78 Z687 78) 110),(R u110 (R u78 Z687 78) 110)⟩,⟨(R u32 Z1405 32),Z5447,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R u110 (R u78 Z2390 78) 110),Z5982,(R u110 (R u78 Z2390 78) 110),(R u110 (R u78 Z2390 78) 110)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7158,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z901,Z4616,Z901,Z901⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R Z5539 u103 103) u124 124),(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨Z2611,Z6258,Z2611,Z2611⟩,⟨Z3420,(R Z7443 u64 64),Z3420,Z3420⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3481,Z7455,(R u1 Z8 1)⟩,⟨Z915,Z4624,Z915,Z915⟩,⟨(R u65 Z1692 65),Z5553,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2635,Z6274,Z2635,Z2635⟩⟩,⟨⟨(R u1 Z176 1),Z3710,(R Z7733 u30 30),(R u1 Z176 1)⟩,⟨Z1121,Z5101,Z1121,Z1121⟩,⟨(R u117 Z1905 117),(R Z5699 u124 124),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2757 53),(R Z6534 u30 30),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z440,Z3877,Z440,Z440⟩,⟨Z1302,Z5338,Z1302,Z1302⟩,⟨(R u42 Z2138 42),Z5819,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u121 Z2930 121),Z6901,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u78 Z692 78),Z4354,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u32 Z1413 32),Z5453,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u47 Z2404 47),Z5994,(R u47 Z2404 47),(R u47 Z2404 47)⟩,⟨Z3158,Z7176,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3534,Z7514,(R u65 Z31 65)⟩,⟨(R u4 Z978 4),Z4670,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1761,(R Z5569 u124 124),Z1761,Z1761⟩,⟨Z2679,Z6342,Z2679,Z2679⟩⟩,⟨⟨Z244,Z3761,(R Z7811 u64 64),Z244⟩,⟨(R u87 Z1166 87),Z5136,(R u87 Z1166 87),(R u87 Z1166 87)⟩,⟨Z1957,(R Z5726 u103 103),Z1957,Z1957⟩,⟨(R u117 Z2789 117),Z6578,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R Z544 u79 79),(R Z4148 u103 103),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1333,Z5382,Z1333,Z1333⟩,⟨Z2219,(R Z5835 u124 124),Z2219,Z2219⟩,⟨(R u57 Z2948 57),Z6940,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u47 (R u15 Z714 15) 47),Z4406,(R u47 (R u15 Z714 15) 47),(R u47 (R u15 Z714 15) 47)⟩,⟨(R Z1472 u30 30),Z5479,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u47 (R u15 Z2420 15) 47),(R Z6062 u30 30),(R u47 (R u15 Z2420 15) 47),(R u47 (R u15 Z2420 15) 47)⟩,⟨Z3246,(R Z7247 u64 64),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3591,(R Z7588 u30 30),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1015 68),Z4707,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z1817 u103 103),(R Z5656 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2717 u124 124),(R Z6409 u30 30),(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R u4 Z339 4),Z3799,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1198,(R Z5169 u124 124),Z1198,Z1198⟩,⟨Z2033,(R Z5746 u103 103),Z2033,Z2033⟩,⟨Z2878,(R Z6670 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R u68 Z581 68),Z4258,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1363,Z5402,Z1363,Z1363⟩,⟨(R u42 Z2254 42),(R Z5851 u124 124),(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R u57 Z3002 57),(R Z7026 u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u32 Z777 32),Z4510,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u78 Z1545 78),Z5497,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2499,Z6134,Z2499,Z2499⟩,⟨Z3317,Z7344,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3642,(R Z7681 u64 64),(R u68 Z160 68)⟩,⟨Z1076,Z5079,Z1076,Z1076⟩,⟨(R u68 Z1857 68),Z5682,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2738 117),(R Z6490 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z378 68),Z3841,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u57 Z1248 57),Z5192,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2079 u103 103),(R Z5799 u124 124),(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨Z2905,Z6779,Z2905,Z2905⟩⟩,⟨⟨(R u78 Z633 78),Z4311,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1388,Z5422,Z1388,Z1388⟩,⟨(R u110 Z2328 110),Z5871,(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨Z3061,Z7084,Z3061,Z3061⟩⟩,⟨⟨Z871,(R Z4550 u103 103),Z871,Z871⟩,⟨(R u87 Z1594 87),Z5527,(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨Z2581,Z6226,Z2581,Z2581⟩,⟨Z3372,(R Z7410 u64 64),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3493,Z7468,(R u1 Z13 1)⟩,⟨(R Z940 u23 23),(R Z4638 u124 124),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u65 Z1703 65),Z5557,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2660,Z6302,Z2660,Z2660⟩⟩,⟨⟨(R u65 Z202 65),Z3726,(R Z7739 u30 30),(R u65 Z202 65)⟩,⟨Z1126,Z5107,Z1126,Z1126⟩,⟨(R Z1919 u103 103),Z5704,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u53 Z2761 53),(R Z6541 u30 30),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u78 Z472 78),Z3881,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1316,Z5355,Z1316,Z1316⟩,⟨(R (R u42 Z2157 42) u46 46),Z5823,(R (R u42 Z2157 42) u46 46),(R (R u42 Z2157 42) u46 46)⟩,⟨(R u121 Z2934 121),Z6908,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u110 (R u78 Z696 78) 110),Z4362,(R u110 (R u78 Z696 78) 110),(R u110 (R u78 Z696 78) 110)⟩,⟨(R Z1441 u96 96),(R Z5458 u103 103),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R u47 (R u15 Z2408 15) 47),Z6010,(R u47 (R u15 Z2408 15) 47),(R u47 (R u15 Z2408 15) 47)⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),(R Z7187 u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3564,(R Z7521 u64 64),Z35⟩,⟨(R u4 Z986 4),Z4676,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1765,Z5575,Z1765,Z1765⟩,⟨Z2684,Z6354,Z2684,Z2684⟩⟩,⟨⟨(R Z254 u14 14),Z3775,(R Z7842 u64 64),(R Z254 u14 14)⟩,⟨(R u87 Z1174 87),(R Z5141 u103 103),(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨(R u110 Z1965 110),(R Z5730 u103 103),(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨(R u53 Z2809 53),(R Z6600 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z551 4),Z4170,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1338,Z5390,Z1338,Z1338⟩,⟨Z2230,Z5839,Z2230,Z2230⟩,⟨(R u57 (R u42 Z2952 42) 57),Z6964,(R u57 (R u42 Z2952 42) 57),(R u57 (R u42 Z2952 42) 57)⟩⟩,⟨⟨(R u47 (R u15 Z718 15) 47),Z4416,(R u47 (R u15 Z718 15) 47),(R u47 (R u15 Z718 15) 47)⟩,⟨Z1495,Z5484,Z1495,Z1495⟩,⟨(R u47 Z2461 47),Z6078,(R u47 Z2461 47),(R u47 Z2461 47)⟩,⟨(R Z3261 u111 111),(R Z7282 u64 64),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3596,(R Z7633 u30 30),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1032 53),Z4718,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1827 4),(R Z5661 u103 103),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2723 53),Z6422,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u4 Z346 4),Z3808,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u87 Z1209 87),Z5174,(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨Z2046,(R (R Z5750 u103 103) u124 124),Z2046,Z2046⟩,⟨(R Z2885 u64 64),(R Z6688 u64 64),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u68 Z589 68),Z4282,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1370,Z5407,Z1370,Z1370⟩,⟨Z2267,(R Z5857 u124 124),Z2267,Z2267⟩,⟨(R u57 Z3012 57),Z7042,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z811,(R Z4521 u103 103),Z811,Z811⟩,⟨(R u32 Z1554 32),Z5502,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6150,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3325,(R Z7356 u30 30),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3649,(R Z7691 u30 30),(R u68 Z164 68)⟩,⟨Z1088,Z5086,Z1088,Z1088⟩,⟨(R u68 Z1863 68),Z5686,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2742 117),Z6501,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u1 Z389 1),Z3859,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1265 121),Z5319,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2083,Z5805,Z2083,Z2083⟩,⟨Z2909,Z6795,Z2909,Z2909⟩⟩,⟨⟨(R u78 Z679 78),(R Z4328 u103 103),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1392,Z5426,Z1392,Z1392⟩,⟨(R u110 Z2377 110),Z5954,(R u110 Z2377 110),(R u110 Z2377 110)⟩,⟨(R Z3074 u64 64),Z7122,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z885,Z4594,Z885,Z885⟩,⟨(R u32 Z1612 32),Z5531,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2601,Z6236,Z2601,Z2601⟩,⟨Z3380,(R Z7424 u30 30),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3501,Z7477,(R u65 Z20 65)⟩,⟨(R u87 Z954 87),Z4646,(R u87 Z954 87),(R u87 Z954 87)⟩,⟨(R u42 Z1720 42),Z5561,(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨Z2666,(R Z6310 u30 30),Z2666,Z2666⟩⟩,⟨⟨(R u65 Z212 65),Z3733,(R (R Z7753 u30 30) u64 64),(R u65 Z212 65)⟩,⟨(R u87 Z1157 87),Z5111,(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨(R Z1945 u46 46),(R Z5717 u103 103),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2781 117),(R Z6550 u30 30),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u15 Z512 15),Z3886,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1325,Z5362,Z1325,Z1325⟩,⟨Z2189,Z5827,Z2189,Z2189⟩,⟨(R u121 Z2939 121),Z6921,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u15 Z706 15),Z4367,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R (R Z1445 u96 96) u124 124),(R Z5462 u103 103),(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨(R u47 Z2412 47),Z6034,(R u47 Z2412 47),(R u47 Z2412 47)⟩,⟨Z3197,(R Z7192 u30 30),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3572,Z7541,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z999 68),Z4686,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1790,(R Z5581 u124 124),Z1790,Z1790⟩,⟨Z2693,Z6366,Z2693,Z2693⟩⟩,⟨⟨(R u78 Z274 78),Z3782,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R u87 Z1178 87),Z5158,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u47 Z1982 47),(R (R Z5735 u103 103) u124 124),(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R u117 Z2833 117),Z6622,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4178 u124 124),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1343,(R Z5394 u124 124),Z1343,Z1343⟩,⟨(R Z2238 u111 111),Z5843,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u57 (R u42 Z2956 42) 57),(R Z6992 u30 30),(R u57 (R u42 Z2956 42) 57),(R u57 (R u42 Z2956 42) 57)⟩⟩,⟨⟨(R u15 Z722 15),(R Z4472 u103 103),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1531,Z5488,Z1531,Z1531⟩,⟨(R u110 Z2491 110),Z6102,(R u110 Z2491 110),(R u110 Z2491 110)⟩,⟨Z3298,Z7296,Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3616,(R Z7643 u30 30),(R u4 Z149 4)⟩,⟨(R u117 Z1056 117),(R Z4723 u124 124),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u4 Z1834 4),Z5674,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2728 53),(R Z6446 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3829,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u87 Z1218 87),(R Z5180 u124 124),(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨Z2056,Z5791,Z2056,Z2056⟩,⟨Z2895,(R Z6721 u30 30),Z2895,Z2895⟩⟩,⟨⟨(R u15 Z611 15),Z4298,(R u15 Z611 15),(R u15 Z611 15)⟩,⟨Z1375,(R Z5412 u124 124),Z1375,Z1375⟩,⟨(R (R Z2291 u106 106) u124 124),(R Z5861 u124 124),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨Z3024,(R Z7067 u64 64),Z3024,Z3024⟩⟩,⟨⟨(R u1 Z823 1),(R Z4526 u103 103),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u32 Z1560 32),(R Z5506 u124 124),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6178,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3339,(R Z7369 u64 64),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3677,Z7699,(R u68 Z168 68)⟩,⟨Z1103,Z5093,Z1103,Z1103⟩,⟨(R u53 Z1877 53),Z5691,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u117 Z2748 117),Z6513,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z415 65),Z3863,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1274 121),Z5325,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 (R u42 Z2093 42) 57),(R Z5811 u124 124),(R u57 (R u42 Z2093 42) 57),(R u57 (R u42 Z2093 42) 57)⟩,⟨(R u57 Z2917 57),(R Z6838 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u78 Z684 78),Z4338,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1398,(R Z5443 u103 103),Z1398,Z1398⟩,⟨(R u110 (R u78 Z2384 78) 110),Z5970,(R u110 (R u78 Z2384 78) 110),(R u110 (R u78 Z2384 78) 110)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7129 u30 30),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z895,Z4608,Z895,Z895⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),(R Z5536 u103 103),(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨Z2607,Z6249,Z2607,Z2607⟩,⟨Z3415,Z7438,Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3521,(R Z7488 u64 64),(R u65 Z27 65)⟩,⟨Z967,Z4660,Z967,Z967⟩,⟨Z1735,Z5565,Z1735,Z1735⟩,⟨Z2671,Z6318,Z2671,Z2671⟩⟩,⟨⟨(R u65 Z219 65),Z3739,(R (R Z7768 u30 30) u64 64),(R u65 Z219 65)⟩,⟨(R u87 Z1162 87),Z5129,(R u87 Z1162 87),(R u87 Z1162 87)⟩,⟨(R Z1950 u46 46),(R (R Z5722 u103 103) u124 124),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 Z2785 117),(R (R Z6566 u30 30) u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z535,Z4134,Z535,Z535⟩,⟨Z1329,(R Z5368 u103 103),Z1329,Z1329⟩,⟨(R u47 Z2196 47),Z5831,(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨(R u121 Z2944 121),Z6933,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u15 Z710 15),Z4386,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1464,Z5475,Z1464,Z1464⟩,⟨(R u47 (R u15 Z2416 15) 47),Z6050,(R u47 (R u15 Z2416 15) 47),(R u47 (R u15 Z2416 15) 47)⟩,⟨Z3211,(R Z7226 u64 64),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3581,Z7576,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1008 68),Z4692,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1813 u103 103),(R Z5585 u124 124),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R Z2713 u124 124),Z6394,(R Z2713 u124 124),(R Z2713 u124 124)⟩⟩,⟨⟨(R u87 Z310 87),Z3793,(R u87 Z310 87),(R u87 Z310 87)⟩,⟨Z1182,Z5165,Z1182,Z1182⟩,⟨(R u47 Z1995 47),(R (R Z5740 u103 103) u124 124),(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R u117 (R u87 Z2845 87) 117),Z6646,(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩,⟨⟨(R u4 Z566 4),Z4185,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1350,Z5398,Z1350,Z1350⟩,⟨Z2242,(R Z5847 u124 124),Z2242,Z2242⟩,⟨(R (R Z2998 u106 106) u124 124),(R (R Z7000 u30 30) u64 64),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨Z758,Z4498,Z758,Z758⟩,⟨Z1535,Z5493,Z1535,Z1535⟩,⟨(R u110 Z2495 110),Z6122,(R u110 Z2495 110),(R u110 Z2495 110)⟩,⟨(R (R Z3313 u96 96) u124 124),Z7302,(R (R Z3313 u96 96) u124 124),(R (R Z3313 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3620,(R Z7659 u64 64),(R u4 Z155 4)⟩,⟨(R u117 (R u87 Z1064 87) 117),Z4731,(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨(R u68 Z1848 68),Z5678,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2734 53),Z6462,(R u53 Z2734 53),(R u53 Z2734 53)⟩⟩,⟨⟨(R u68 Z367 68),Z3835,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1235,Z5188,Z1235,Z1235⟩,⟨Z2073,Z5795,Z2073,Z2073⟩,⟨Z2901,Z6740,Z2901,Z2901⟩⟩,⟨⟨Z618,Z4306,Z618,Z618⟩,⟨Z1381,(R Z5416 u124 124),Z1381,Z1381⟩,⟨Z2295,(R Z5867 u124 124),Z2295,Z2295⟩,⟨(R u121 Z3039 121),Z7074,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4540 u103 103),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u15 Z1569 15),Z5523,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2560,Z6202,Z2560,Z2560⟩,⟨Z3353,(R Z7397 u64 64),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3691,Z7718,(R u68 Z172 68)⟩,⟨Z1115,Z5097,Z1115,Z1115⟩,⟨(R u53 Z1885 53),(R Z5695 u124 124),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2753,(R Z6530 u64 64),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z428 65),Z3873,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1280 121),Z5331,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2125 121),(R Z5815 u124 124),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2922 57),Z6858,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u110 (R u78 Z688 78) 110),Z4343,(R u110 (R u78 Z688 78) 110),(R u110 (R u78 Z688 78) 110)⟩,⟨(R u32 Z1406 32),Z5448,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u110 (R u78 Z2394 78) 110),Z5985,(R u110 (R u78 Z2394 78) 110),(R u110 (R u78 Z2394 78) 110)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7162 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z908,Z4620,Z908,Z908⟩,⟨Z1659,(R Z5540 u103 103),Z1659,Z1659⟩,⟨Z2613,Z6260,Z2613,Z2613⟩,⟨Z3422,(R Z7444 u30 30),Z3422,Z3422⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3488,Z7456,(R u1 Z9 1)⟩,⟨Z916,Z4626,Z916,Z916⟩,⟨(R u65 Z1694 65),Z5554,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2648,(R Z6292 u64 64),Z2648,Z2648⟩⟩,⟨⟨(R u1 Z180 1),Z3712,(R Z7734 u30 30),(R u1 Z180 1)⟩,⟨Z1123,Z5103,Z1123,Z1123⟩,⟨(R u117 Z1907 117),Z5701,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2758 53),(R Z6536 u30 30),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u42 Z450 42),Z3878,(R u42 Z450 42),(R u42 Z450 42)⟩,⟨(R Z1310 u30 30),Z5339,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R u42 Z2140 42),(R Z5820 u124 124),(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u121 Z2931 121),Z6902,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u110 (R u78 Z693 78) 110),Z4356,(R u110 (R u78 Z693 78) 110),(R u110 (R u78 Z693 78) 110)⟩,⟨Z1418,(R Z5455 u103 103),Z1418,Z1418⟩,⟨(R u47 (R u15 Z2405 15) 47),Z5998,(R u47 (R u15 Z2405 15) 47),(R u47 (R u15 Z2405 15) 47)⟩,⟨(R (R Z3179 u46 46) u64 64),Z7177,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3547,Z7516,(R u65 Z32 65)⟩,⟨(R u4 Z980 4),Z4671,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1762 u106 106),Z5570,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2680,(R Z6346 u64 64),Z2680,Z2680⟩⟩,⟨⟨(R Z249 u14 14),Z3762,(R Z7822 u64 64),(R Z249 u14 14)⟩,⟨(R u87 Z1167 87),Z5137,(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨(R u110 Z1959 110),(R Z5727 u103 103),(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨Z2806,Z6582,Z2806,Z2806⟩⟩,⟨⟨(R Z545 u79 79),Z4154,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1335,Z5383,Z1335,Z1335⟩,⟨Z2223,(R Z5836 u124 124),Z2223,Z2223⟩,⟨(R u57 (R u42 Z2949 42) 57),Z6941,(R u57 (R u42 Z2949 42) 57),(R u57 (R u42 Z2949 42) 57)⟩⟩,⟨⟨(R u47 (R u15 Z715 15) 47),Z4408,(R u47 (R u15 Z715 15) 47),(R u47 (R u15 Z715 15) 47)⟩,⟨Z1473,Z5481,Z1473,Z1473⟩,⟨(R u47 (R u15 Z2421 15) 47),Z6066,(R u47 (R u15 Z2421 15) 47),(R u47 (R u15 Z2421 15) 47)⟩,⟨(R Z3258 u111 111),(R Z7248 u30 30),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3593,(R Z7595 u30 30),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1016 68),Z4714,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1818,(R Z5657 u103 103),Z1818,Z1818⟩,⟨(R Z2718 u124 124),(R Z6410 u30 30),(R Z2718 u124 124),(R Z2718 u124 124)⟩⟩,⟨⟨(R u4 Z340 4),Z3800,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u32 Z1200 32),Z5170,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2038,(R (R Z5747 u103 103) u124 124),Z2038,Z2038⟩,⟨(R Z2880 u64 64),Z6682,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z583 68),Z4266,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1364,Z5403,Z1364,Z1364⟩,⟨(R u42 Z2255 42),Z5852,(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨(R u57 Z3003 57),(R Z7030 u64 64),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u78 Z797 78),Z4511,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u78 Z1546 78),Z5498,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2500,Z6138,Z2500,Z2500⟩,⟨Z3319,Z7348,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3644,(R Z7688 u30 30),(R u68 Z161 68)⟩,⟨Z1077,Z5080,Z1077,Z1077⟩,⟨(R u68 Z1859 68),Z5683,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2739 117),(R Z6493 u30 30),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z379 68),Z3854,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u57 Z1250 57),Z5313,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2080 u103 103),Z5800,(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨Z2906,Z6782,Z2906,Z2906⟩⟩,⟨⟨(R u78 Z634 78),Z4314,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1389,Z5423,Z1389,Z1389⟩,⟨(R u110 Z2330 110),(R Z5872 u124 124),(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨Z3062,(R Z7117 u64 64),Z3062,Z3062⟩⟩,⟨⟨Z877,(R Z4551 u103 103),Z877,Z877⟩,⟨(R u87 Z1597 87),Z5528,(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨Z2582,(R Z6230 u64 64),Z2582,Z2582⟩,⟨Z3373,Z7412,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3495,Z7469,(R u1 Z14 1)⟩,⟨Z941,(R Z4640 u124 124),Z941,Z941⟩,⟨Z1706,Z5558,Z1706,Z1706⟩,⟨Z2661,Z6305,Z2661,Z2661⟩⟩,⟨⟨(R u65 Z206 65),Z3729,(R (R Z7740 u30 30) u64 64),(R u65 Z206 65)⟩,⟨Z1127,Z5108,Z1127,Z1127⟩,⟨Z1924,(R Z5705 u124 124),Z1924,Z1924⟩,⟨(R u53 Z2762 53),(R Z6545 u30 30),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u78 Z478 78),Z3882,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1317,Z5356,Z1317,Z1317⟩,⟨(R (R u42 Z2159 42) u46 46),Z5824,(R (R u42 Z2159 42) u46 46),(R (R u42 Z2159 42) u46 46)⟩,⟨(R u121 Z2936 121),Z6912,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u110 (R u78 Z697 78) 110),Z4364,(R u110 (R u78 Z697 78) 110),(R u110 (R u78 Z697 78) 110)⟩,⟨(R (R Z1442 u96 96) u124 124),(R Z5459 u103 103),(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨(R u47 Z2409 47),Z6022,(R u47 Z2409 47),(R u47 Z2409 47)⟩,⟨(R (R Z3183 u30 30) u46 46),Z7189,(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3566,(R Z7522 u30 30),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z987 4),Z4678,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1782,Z5576,Z1782,Z1782⟩,⟨Z2689,Z6358,Z2689,Z2689⟩⟩,⟨⟨(R u78 Z262 78),Z3776,(R Z7848 u64 64),(R u78 Z262 78)⟩,⟨(R u87 Z1175 87),(R Z5142 u103 103),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R u110 Z1968 110),(R Z5731 u103 103),(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R u53 Z2817 53),Z6602,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z554 4),Z4174,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1339,Z5391,Z1339,Z1339⟩,⟨Z2235,(R Z5840 u124 124),Z2235,Z2235⟩,⟨(R u57 Z2953 57),(R Z6981 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u15 Z719 15),Z4417,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z1497,(R Z5485 u124 124),Z1497,Z1497⟩,⟨(R u47 Z2463 47),Z6082,(R u47 Z2463 47),(R u47 Z2463 47)⟩,⟨(R Z3263 u111 111),(R Z7286 u64 64),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3613,Z7635,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1041 53),Z4720,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u4 Z1828 4),(R Z5662 u103 103),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2724 53),Z6426,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z347 4),Z3823,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u87 Z1211 87),(R Z5175 u124 124),(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨Z2052,(R (R Z5751 u103 103) u124 124),Z2052,Z2052⟩,⟨Z2890,(R Z6710 u64 64),Z2890,Z2890⟩⟩,⟨⟨(R u68 Z590 68),Z4290,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1372,Z5408,Z1372,Z1372⟩,⟨Z2273,Z5858,Z2273,Z2273⟩,⟨(R u57 Z3013 57),Z7048,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4522 u103 103),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u32 (R u15 Z1556 15) 32),(R Z5503 u124 124),(R u32 (R u15 Z1556 15) 32),(R u32 (R u15 Z1556 15) 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6162,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3327,(R Z7357 u30 30),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3651,(R Z7692 u30 30),(R u68 Z165 68)⟩,⟨(R Z1098 u30 30),Z5087,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u68 Z1864 68),Z5687,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2744 117),Z6502,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u1 Z392 1),Z3860,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1268 121),Z5320,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 (R u42 Z2086 42) 57),Z5806,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨Z2910,(R Z6828 u64 64),Z2910,Z2910⟩⟩,⟨⟨(R u78 Z681 78),Z4334,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1393,(R Z5428 u124 124),Z1393,Z1393⟩,⟨(R u110 (R u78 Z2378 78) 110),Z5958,(R u110 (R u78 Z2378 78) 110),(R u110 (R u78 Z2378 78) 110)⟩,⟨(R Z3075 u64 64),Z7123,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z887,Z4596,Z887,Z887⟩,⟨(R u32 Z1614 32),(R Z5533 u103 103),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2602,Z6238,Z2602,Z2602⟩,⟨Z3382,(R Z7433 u64 64),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3505,(R Z7478 u64 64),(R u65 Z21 65)⟩,⟨(R u87 Z956 87),Z4647,(R u87 Z956 87),(R u87 Z956 87)⟩,⟨(R u42 Z1723 42),Z5562,(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨Z2667,(R Z6312 u30 30),Z2667,Z2667⟩⟩,⟨⟨(R u65 Z213 65),Z3735,(R Z7754 u30 30),(R u65 Z213 65)⟩,⟨(R u87 Z1158 87),Z5113,(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨Z1947,(R Z5718 u103 103),Z1947,Z1947⟩,⟨(R u117 Z2782 117),(R Z6561 u30 30),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z517,Z4126,Z517,Z517⟩,⟨Z1326,(R Z5365 u103 103),Z1326,Z1326⟩,⟨Z2193,Z5828,Z2193,Z2193⟩,⟨(R u121 Z2940 121),(R Z6922 u30 30),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u15 Z707 15),Z4368,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z5463 u103 103),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R u47 Z2413 47),Z6038,(R u47 Z2413 47),(R u47 Z2413 47)⟩,⟨(R u110 Z3198 110),Z7193,(R u110 Z3198 110),(R u110 Z3198 110)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3574,Z7544,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1002 68),Z4689,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1791,Z5582,Z1791,Z1791⟩,⟨Z2698,Z6370,Z2698,Z2698⟩⟩,⟨⟨Z277,Z3783,Z277,Z277⟩,⟨(R u87 Z1179 87),Z5161,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1984,(R Z5736 u103 103),Z1984,Z1984⟩,⟨(R u117 Z2834 117),(R Z6626 u64 64),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z561 4),Z4182,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1346,Z5395,Z1346,Z1346⟩,⟨Z2239,(R Z5844 u124 124),Z2239,Z2239⟩,⟨(R u121 Z2977 121),(R Z6995 u30 30),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u47 (R u15 Z723 15) 47),Z4480,(R u47 (R u15 Z723 15) 47),(R u47 (R u15 Z723 15) 47)⟩,⟨(R u78 Z1532 78),Z5490,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u110 Z2492 110),Z6106,(R u110 Z2492 110),(R u110 Z2492 110)⟩,⟨Z3304,(R Z7297 u30 30),Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3617,(R Z7646 u30 30),(R u4 Z152 4)⟩,⟨(R u117 Z1058 117),(R Z4724 u124 124),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u4 Z1836 4),Z5675,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2729 53),Z6450,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3830,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1221,Z5182,Z1221,Z1221⟩,⟨Z2068,Z5792,Z2068,Z2068⟩,⟨Z2896,Z6725,Z2896,Z2896⟩⟩,⟨⟨(R u15 Z613 15),(R Z4301 u124 124),(R u15 Z613 15),(R u15 Z613 15)⟩,⟨Z1376,Z5413,Z1376,Z1376⟩,⟨(R (R Z2292 u106 106) u124 124),Z5862,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R u121 Z3036 121),Z7068,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z833,(R Z4528 u103 103),Z833,Z833⟩,⟨(R u32 (R u15 Z1563 15) 32),(R Z5507 u124 124),(R u32 (R u15 Z1563 15) 32),(R u32 (R u15 Z1563 15) 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6182,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3341,(R Z7376 u64 64),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3684,(R Z7704 u64 64),(R u68 Z169 68)⟩,⟨Z1108,Z5094,Z1108,Z1108⟩,⟨(R u53 Z1879 53),Z5692,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2749 117),Z6514,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z418 65),Z3864,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1276 121),Z5326,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2095 57),Z5812,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2918 57),(R Z6839 u30 30),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u110 (R u78 Z685 78) 110),Z4339,(R u110 (R u78 Z685 78) 110),(R u110 (R u78 Z685 78) 110)⟩,⟨(R u32 Z1400 32),Z5445,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u110 Z2388 110),Z5974,(R u110 Z2388 110),(R u110 Z2388 110)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7136 u30 30) u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z897,(R Z4610 u124 124),Z897,Z897⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R Z5537 u103 103),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨Z2608,(R Z6253 u30 30),Z2608,Z2608⟩,⟨Z3417,Z7439,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3527,Z7501,(R u65 Z28 65)⟩,⟨Z970,(R Z4662 u124 124),Z970,Z970⟩,⟨Z1744,Z5566,Z1744,Z1744⟩,⟨Z2672,Z6322,Z2672,Z2672⟩⟩,⟨⟨Z225,Z3741,Z7782,Z225⟩,⟨(R u87 Z1163 87),Z5130,(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z1951,(R Z5723 u103 103),Z1951,Z1951⟩,⟨(R u117 Z2786 117),(R (R Z6568 u30 30) u64 64),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R Z540 u79 79),Z4136,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1330,(R (R Z5370 u103 103) u124 124),Z1330,Z1330⟩,⟨Z2198,(R Z5832 u124 124),Z2198,Z2198⟩,⟨(R u121 Z2945 121),Z6935,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u15 Z711 15),Z4390,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R Z1469 u30 30),Z5476,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u47 (R u15 Z2417 15) 47),Z6054,(R u47 (R u15 Z2417 15) 47),(R u47 (R u15 Z2417 15) 47)⟩,⟨(R u47 Z3231 47),(R Z7237 u64 64),(R u47 Z3231 47),(R u47 Z3231 47)⟩⟩⟩,⟨⟨⟨Z88,Z3585,(R Z7577 u64 64),Z88⟩,⟨(R u68 Z1010 68),Z4694,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1814 u103 103),Z5586,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R Z2714 u124 124),(R Z6398 u64 64),(R Z2714 u124 124),(R Z2714 u124 124)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z3794,(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨(R u32 Z1193 32),Z5166,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2000,(R Z5741 u103 103),Z2000,Z2000⟩,⟨(R u117 (R u87 Z2847 87) 117),(R Z6650 u64 64),(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩⟩,⟨⟨(R u68 Z574 68),Z4187,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1358,Z5399,Z1358,Z1358⟩,⟨(R u42 Z2243 42),Z5848,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨Z2999,(R Z7008 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R Z4502 u124 124),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R u78 Z1536 78),Z5494,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u110 Z2496 110),Z6126,(R u110 Z2496 110),(R u110 Z2496 110)⟩,⟨(R Z3314 u96 96),(R Z7306 u64 64),(R Z3314 u96 96),(R Z3314 u96 96)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3629,Z7662,(R u4 Z156 4)⟩,⟨(R u117 (R u87 Z1065 87) 117),Z4732,(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨(R u68 Z1851 68),Z5679,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2735 53),Z6470,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3837,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u57 Z1239 57),Z5189,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2076,Z5796,Z2076,Z2076⟩,⟨Z2902,Z6748,Z2902,Z2902⟩⟩,⟨⟨Z619,Z4308,Z619,Z619⟩,⟨Z1384,Z5417,Z1384,Z1384⟩,⟨(R u47 Z2308 47),Z5868,(R u47 Z2308 47),(R u47 Z2308 47)⟩,⟨(R u121 Z3040 121),Z7076,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4542 u103 103) u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u15 Z1572 15),Z5524,(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2573,Z6206,Z2573,Z2573⟩,⟨Z3355,(R Z7401 u30 30),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3692,(R Z7722 u64 64),(R u68 Z173 68)⟩,⟨Z1116,Z5098,Z1116,Z1116⟩,⟨(R u53 Z1887 53),Z5696,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u53 Z2754 53),(R Z6531 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z430 65),Z3874,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1288,Z5332,Z1288,Z1288⟩,⟨(R u121 Z2126 121),Z5816,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2927 57),(R Z6877 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u78 Z689 78),Z4346,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u32 Z1407 32),Z5449,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u110 (R Z2395 u106 106) 110),Z5986,(R u110 (R Z2395 u106 106) 110),(R u110 (R Z2395 u106 106) 110)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7172 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z911,Z4621,Z911,Z911⟩,⟨(R u1 Z1663 1),(R Z5541 u103 103),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2622,Z6262,Z2622,Z2622⟩,⟨Z3424,(R Z7447 u30 30),Z3424,Z3424⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35924 ok35924)
